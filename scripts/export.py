"""Export the two checked modules using the pinned Lean binary and Palomar targets."""

import hashlib
import os
from pathlib import Path
import subprocess
import sys
import time

from check import (AX, ROOT, TARGETS, audit, dependency_roots, digest, fingerprint, load_json,
                   object_manifest, read, require)

PALOMAR = Path("/opt/palomar/PalomarSubmission")
sys.path.insert(0, str(PALOMAR))
from scripts.submission_contract import load_formalization_metadata
from scripts.verify_submission import (comparator_export_targets, load_comparator_config, manifest_packages,
                                       primitive_targets, repository_license_file, verify_export)


def kernel_inputs(prefix):
    config = load_comparator_config(ROOT / "comparator.json")
    require(config == load_json("comparator.json") == dict(
        challenge_module="Challenge", solution_module="Solution", theorem_names=TARGETS,
        permitted_axioms=AX), "Unexpected comparison")
    load_formalization_metadata(ROOT / "formalization.yaml")
    require(repository_license_file(ROOT) == ROOT / "LICENSE", "Unrecognized license")
    require(len(manifest_packages(ROOT)) == len(load_json("lake-manifest.json")["packages"]),
            "Unrecognized dependency")
    targets = comparator_export_targets(config, primitive_targets(prefix))
    print("Palomar metadata, license, dependency list and target list accepted.", flush=True)
    print("Export roots:", " ".join(targets), flush=True)
    return targets


def compiler_output(graph, inputs):
    """Accept only the product of the last complete, matching, single-pass verification."""
    jobs = [d for d in (ROOT / ".lake").glob("verify-*") if d.is_dir() and not d.is_symlink()]
    require(jobs, "Run scripts/verify.sh first")
    work = max(jobs, key=lambda d: d.stat().st_mtime_ns)
    require(read(work / "sources.sha256") == inputs, "Build inputs changed")
    lib = work / "lib"
    require(lib.is_dir() and not lib.is_symlink(), "Missing verified object directory")
    objects = object_manifest(lib, graph)
    require(read(work / "objects.sha256") == objects, "Build artifacts changed")
    print("Verified inputs and objects in", work.name, flush=True)
    print("inputs-sha256     ", digest(inputs), flush=True)
    print("build-sha256      ", digest(objects), flush=True)
    return lib, objects


def exporter(prefix, lib):
    """Expose just one completed project library, Lake dependencies and system libraries, read-only."""
    # Lake also lists search paths for optional packages that have no compiled modules.
    deps = [Path(d).resolve(strict=True) for d in dependency_roots() if Path(d).is_dir()]
    require(all(d == prefix / "lib/lean" or d.is_relative_to(ROOT / ".lake/packages")
                for d in deps), "Unexpected dependency path")
    sandbox = ["/opt/palomar/bin/bwrap", "--unshare-all", "--die-with-parent", "--new-session",
               "--dev", "/dev", "--proc", "/proc", "--tmpfs", "/tmp", "--chdir", "/tmp",
               "--clearenv", "--setenv", "LEAN_PATH", os.pathsep.join(map(str, [lib, *deps])),
               "--setenv", "PATH", str(prefix / "bin"),
               "--setenv", "LEAN_ABORT_ON_PANIC", "1"]
    for name in ("LEAN_NUM_THREADS", "OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
        sandbox += ["--setenv", name, "1"]
    for d in ["/usr", "/lib", "/lib64", prefix, lib, *(p for p in deps if p != prefix / "lib/lean")]:
        sandbox += ["--ro-bind", str(d), str(d)]
    return [*sandbox, "--", str(prefix / "bin/leanexport")]


def main(out):
    require(out.is_dir() and out.resolve().parent == ROOT / ".lake/audit", "Bad export path")
    graph, _, files = audit()
    inputs = fingerprint(files)
    lib, objects = compiler_output(graph, inputs)
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()).resolve()
    targets = kernel_inputs(prefix)
    cmd = exporter(prefix, lib)
    rows = []
    for name in ("Challenge", "Solution"):
        start = time.monotonic()
        path = out / (name + ".export")
        with path.open("xb") as handle:
            subprocess.run([*cmd, name, "--", *targets], check=True, stdin=subprocess.DEVNULL,
                           env={}, stdout=handle)
        verify_export(path)
        with path.open("rb") as handle:
            sha = hashlib.file_digest(handle, "sha256").hexdigest()
        rows.append(f"{sha}  {path.name}\n")
        print(f"{name} export {path.stat().st_size} bytes, {time.monotonic()-start:.1f} seconds, "
              f"sha256 {sha}", flush=True)
    require(fingerprint(files) == inputs and object_manifest(lib, graph) == objects,
            "Inputs or objects changed during export")
    with (out / "exports.sha256").open("x", encoding="utf-8") as handle:
        handle.writelines(rows)


if __name__ == "__main__":
    require(len(sys.argv) == 2, "Use scripts/compare.sh")
    main(Path(sys.argv[1]))
