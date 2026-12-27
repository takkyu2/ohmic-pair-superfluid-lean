#!/usr/bin/env python3
"""Build and audit the proof once, or verify the research input manifest offline."""

from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import hashlib
import heapq
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
os.chdir(ROOT)
JOBS = int(os.environ.get("JOBS", "4"))
AX = ["propext", "Classical.choice", "Quot.sound"]
REV = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
TARGETS = [
    "Ohmic.Results.oscillator",
    "Ohmic.Results.continuum",
    "Ohmic.Results.oscillator_weight",
    "Ohmic.Results.paths_criterion",
    "Ohmic.Results.differential",
    "Ohmic.Results.twisted_trace",
    "Ohmic.Results.all_twists",
    "Ohmic.Results.winding_response",
    "Ohmic.Results.small_repulsion",
    "Ohmic.Results.counterwinding",
    "Ohmic.Results.matched",
    "Ohmic.Results.thermal_binding",
    "Ohmic.Results.boson_core",
    "Ohmic.Results.hamiltonians",
    "Ohmic.Results.signed_spectrum",
    "Ohmic.Results.spectral_bounds",
    "Ohmic.Results.two_particle",
    "Ohmic.Results.pair_contact",
    "Ohmic.Results.square_pairs",
    "Ohmic.Results.laplace_moments",
    "Ohmic.Results.finite_hopping",
    "Ohmic.Results.certificates",
    "Ohmic.Results.canonical",
    "Ohmic.Results.quarter_filling",
    "Ohmic.Results.balanced",
    "Ohmic.Results.closed_canonical",
    "Ohmic.Results.high_temperature",
    "Ohmic.Results.pair_superfluid",
]
BAN = re.compile(r"\b(sorry|admit|axiom|axioms|native_decide|implemented_by|extern|sorryAx|"
                 r"ofReduceBool|ofReduceNat|unsafe|run_tac|run_cmd|elab|macro|opaque|partial|"
                 r"set_heartbeats|compiler_ignore|trustCompiler|debug_skipKernelTC)\b")


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def read(file):
    return Path(file).read_text(encoding="utf-8")


def imports(code):
    return re.findall(r"^(?:public )?import (\S+)", code, re.M)


def load_json(path):
    def unique(pairs):
        out = {}
        for key, value in pairs:
            require(key not in out, f"Duplicate key in {path}: {key}")
            out[key] = value
        return out
    return json.loads(read(path), object_pairs_hook=unique)


def check_metadata(cfg):
    """Check the Palomar person records and release metadata without a YAML dependency."""
    meta = load_json("formalization.yaml")
    project = meta["project"]
    person = {"name": "Kou Misaki", "github": "takkyu2", "orcid": "0009-0002-7439-7066"}
    require(meta["version"] == "v0.4" and project["license"] == "Apache-2.0"
            and project["authors"] == [person]
            and project["responsible_maintainers"] == [person]
            and 0 < len(project["name"]) <= 300
            and 0 < len(project["description"]) <= 10000, "Unexpected project metadata")
    require(meta["alignment"] == {"targets": cfg["theorem_names"]}, "Comparator target mismatch")
    methods = meta["automation"]["methods"]
    require(len(methods) == 1 and methods[0].get("method") == "agent"
            and methods[0].get("framework") == "OpenAI Codex",
            "Unexpected automation metadata")
    proof, *references = meta["sources"]
    require(proof["relationship"] == "adapts" and proof["type"] == "paper"
            and proof.get("authors") == [person],
            "Unexpected adapted source provenance")
    require(references and all(
        ref["relationship"] == "background" and ref["type"] == "paper"
        and ref["authors"] and all(isinstance(a, dict) and a.get("name") for a in ref["authors"])
        for ref in references), "Invalid background references")
    related = meta.get("related_formalizations", [])
    require(related and all(
        isinstance(r, dict) and isinstance(r.get("id"), str) and r["id"].startswith("https://")
        and isinstance(r.get("relationship"), str) and r["relationship"].strip()
        for r in related), "Invalid related_formalizations metadata")
    require(meta["review"]["status"] == "self-assessed", "Unexpected review status")
    status = meta["status"]
    require(status["sorry_count"] == status["sorry_in_definitions"] == 0 and status["axioms"] == AX,
            "Proof metadata mismatch")
    results = status["main_results"]
    require(len(results) == len(TARGETS), "Wrong number of main results")
    for result, name in zip(results, TARGETS):
        require(result["declaration"] == name and result["file"] == "Solution.lean"
                and result["comparator_config"] == "comparator.json"
                and result["sorry_count"] == 0 and result["axioms"] == AX
                and result["literature_dependencies"] == [], f"Result metadata mismatch for {name}")
    cff = read("CITATION.cff")
    require(f'title: "{project["name"]} (Lean 4 Formalization)"' in cff
            and 'repository-code: "https://github.com/takkyu2/ohmic-pair-superfluid-lean"' in cff
            and "license: Apache-2.0" in cff
            and f'https://orcid.org/{person["orcid"]}' in cff, "Citation metadata mismatch")


def release_files():
    for folder, subdirs, filenames in os.walk("."):
        subdirs[:] = sorted(d for d in subdirs if d not in (".lake", ".git", "__pycache__"))
        for d in subdirs:
            require(not Path(folder, d).is_symlink(), f"Directory symlink at {folder}/{d}")
        for name in sorted(filenames):
            if name in (".git", ".DS_Store"):
                continue
            path = Path(folder, name)
            require(path.is_file() and not path.is_symlink(), f"Unexpected file type at {path}")
            yield path


def audit(offline=False):
    require(1 <= JOBS <= 4, "Invalid number of workers")
    require(read("lean-toolchain").strip() == "leanprover/lean4:v4.36.0", "Unexpected toolchain")
    if not offline:
        version = subprocess.check_output(["lean", "--version"], text=True).strip()
        require(version.startswith("Lean (version 4.36.0,"), version)
        print(version, flush=True)
        require("commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" in version, "Unexpected Lean revision")
    require(hashlib.sha256(Path("lakefile.toml").read_bytes()).hexdigest() ==
            "ac7354b04ad93e6ebede0f9e7ee45e767308dd5e1e49806bab705e08539ba6ed",
            "Unexpected build settings")
    require(hashlib.sha256(Path("lake-manifest.json").read_bytes()).hexdigest() ==
            "c3d2dedc7b12ff3eeed1e20b63668367f708c9c690eb37e24eba2f17228ad317",
            "Unexpected package manifest")
    deps = load_json("lake-manifest.json")["packages"]
    require([(p["inputRev"], p["rev"]) for p in deps if p["name"] == "mathlib"] ==
            [("v4.36.0", REV)], "Unexpected Mathlib revision")
    if not offline:
        for dep in deps:
            root = Path(".lake/packages", dep["name"])
            actual = subprocess.check_output(["git", "--no-optional-locks", "-C", root, "rev-parse", "HEAD"], text=True)
            require(actual.strip() == dep["rev"], f"Wrong revision in {root}")
            subprocess.run(["git", "--no-optional-locks", "-C", root, "diff", "--quiet", "HEAD", "--"], check=True)
            extra = subprocess.check_output(["git", "--no-optional-locks", "-C", root, "ls-files", "--others",
                                             "--exclude-standard", "--", "*.lean"])
            require(not extra, f"Untracked Lean sources in {root}")
    cfg = load_json("comparator.json")
    require(cfg == dict(challenge_module="Challenge", solution_module="Solution",
                        theorem_names=TARGETS, permitted_axioms=AX), "Unexpected comparator config")
    spec = read("Challenge.lean")
    require(len(spec.splitlines()) <= 1000 and Path("Challenge.lean").stat().st_size <= 102400,
            "Challenge too large")
    require(spec.startswith("module\n\npublic import Mathlib\n\n") and imports(spec) == ["Mathlib"],
            "Unexpected challenge imports")
    solution = read("Solution.lean")
    inventory = ["Ohmic.Results." + t for t in re.findall(r"^theorem\s+(\w+)", solution, re.M)]
    require(inventory == TARGETS, "Invalid solution inventory")
    # Compare the statements byte for byte, including the section contexts.
    # Interface.lean checks the fully elaborated types and definition closure.
    section = "namespace Ohmic.Results\n"
    require(spec.count(section) == solution.count(section) == 1, "Bad public namespace")
    model, questions = spec.split(section)
    headers = re.sub(r" := by\n(?:[ \t].*(?:\n|$))+", " := by sorry\n",
                     solution.split(section)[1])
    require(questions == headers and questions.count(" := by sorry\n") == len(TARGETS)
            and "sorry" not in model, "The two lists of questions differ")
    require(re.findall(r"^#print axioms (\S+)$", read("Axioms.lean"), re.M) == inventory,
            "Update Axioms.lean")
    nodes = [Path("Challenge.lean"), Path("Solution.lean"), *sorted(Path("QXY").rglob("*.lean")),
             *sorted(Path("Ohmic").rglob("*.lean"))]
    files = [*nodes, Path("Axioms.lean"), Path("scripts/Interface.lean")]
    actual = set()
    total = 0
    sizes = {"comparator.json": 2**20, "lakefile.toml": 2**20, "lakefile.lean": 2**20,
             "LICENSE": 2**20, "formalization.yaml": 256 * 1024}
    require(Path("lakefile.toml").is_file() and not Path("lakefile.lean").exists(),
            "Expected only lakefile.toml")
    require(hashlib.sha256(Path("LICENSE").read_bytes()).hexdigest() ==
            "cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30",
            "Unexpected Apache-2.0 text")
    check_metadata(cfg)
    for path in release_files():
        size = path.stat().st_size
        if path.name in sizes or path.name.startswith("lakefile."):
            require(size <= sizes.get(path.name, 2**20), f"Oversized {path}")
        total += size
        if path.suffix == ".lean":
            actual.add(path)
    print(f"Project size {total} bytes, {len(actual)} Lean files.", flush=True)
    require(total <= 500 * 2**20, "Project exceeds repository limit")
    require(actual == set(files), "Unexpected or missing Lean source")
    graph = {}
    for p in files:
        code = read(p)
        require(not p.is_symlink() and code.startswith("module\n") and len(code.splitlines()) <= 10000,
                f"Module header, symlink or line limit: {p}")
        scan = re.sub(r"^#print axioms ", "", code, flags=re.M) if p == Path("Axioms.lean") else code
        if p == Path("Challenge.lean"):
            scan = scan.replace(" := by sorry\n", " := by\n")
        match = BAN.search(scan)
        require(not match, f"Prohibited token in {p}: {match and match[0]}")
        if p not in nodes:
            continue
        deps = imports(code)
        require(all(n == "Mathlib" or n.startswith(("Mathlib.", "QXY.", "Ohmic.")) for n in deps),
                f"Forbidden import in {p}")
        graph[p] = {Path(n.replace(".", "/") + ".lean") for n in deps if n.startswith(("QXY.", "Ohmic."))}
    visited = {Path("Challenge.lean")}
    stack = [Path("Solution.lean")]
    while stack:
        path = stack.pop()
        require(path in graph, f"Missing module {path}")
        if path not in visited:
            visited.add(path)
            stack.extend(graph[path])
    require(visited == set(graph), "Unreachable proof module")
    return graph, inventory, files


SUPPORT = tuple(map(Path, (
    ".github/workflows/palomar-preflight.yml", "CITATION.cff",
    "lean-toolchain", "lake-manifest.json", "lakefile.toml", "comparator.json",
    "LICENSE", "scripts/verify.sh", "scripts/check.py", "scripts/compare.sh",
    "scripts/export.py", "scripts/record.py", "formalization.yaml")))


def manifest(paths):
    """Hash the raw bytes of the verification inputs in path order."""
    return "".join(f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.as_posix()}\n"
                   for p in sorted(paths, key=lambda p: p.as_posix()))


def fingerprint(files):
    return manifest([*files, *SUPPORT])


def digest(rows):
    return hashlib.sha256(rows.encode("utf-8")).hexdigest()


def check_manifest():
    """Check the recorded inputs offline without requiring any Lean build artifacts."""
    graph, _, lean_list = audit(offline=True)
    files = set(release_files())
    lean = set(lean_list)
    require(set(SUPPORT) <= files, "Unexpected or missing verification inputs")
    extra = files - lean - set(SUPPORT) - {Path("README.md"), Path(".gitignore")}
    require(all(p.parts[0] == "docs" for p in extra), "Unexpected files outside docs")
    rows = fingerprint(lean)
    require(rows.encode("utf-8") == Path("docs/verification/sources.sha256").read_bytes(),
            "Verification inputs differ from the recorded manifest")
    print(f"Project: {len(files)} files, {sum(p.stat().st_size for p in files)} bytes")
    print(f"Lean files: {len(lean)} ({len(graph)} buildable). Verification inputs: {len(rows.splitlines())}.")
    print(f"lean-sha256        {digest(manifest(lean))}")
    print(f"inputs-sha256      {digest(rows)}")


def run(logs, job):
    label, args = job
    dest = logs / (label + ".log")
    dest.parent.mkdir(parents=True, exist_ok=True)
    with dest.open("xb") as output:
        p = subprocess.run(["lean", "-j1", "-DautoImplicit=false", "-Dpp.unicode.fun=true", *args],
                           stdout=output, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL)
    return label, p.returncode, dest


def report(result):
    label, status, path = result
    output = read(path)
    print(output, end="", flush=True)
    if label == "Challenge.lean":
        lines = read(label).splitlines()
        expected = [f"{label}:{i}:8: warning: declaration uses `sorry`"
                    for i, line in enumerate(lines, 1)
                    if line.startswith("theorem ") and "Ohmic.Results." + line.split()[1] in TARGETS]
        require(len(expected) == len(TARGETS), "Unexpected number of independent statements")
        require(status == 0 and output.splitlines() == expected, "Unexpected statement diagnostics")
    else:
        require(status == 0 and "warning:" not in output, f"{label} failed or warned (status {status})")
    return output


def batch(pool, logs, jobs):
    tasks = [pool.submit(run, logs, job) for job in jobs]
    return {job[0]: report(task.result()) for job, task in zip(jobs, tasks)}


def schedule(pool, logs, lib, graph):
    """Keep the longest chains moving. Check logs in a fixed topological order."""
    children = {p: [] for p in graph}
    remaining = {p: len(deps) for p, deps in graph.items()}
    for p, deps in graph.items():
        for d in deps:
            children[d].append(p)
    order = []
    pending = set(graph)
    while pending:
        ready = sorted(p for p in pending if not graph[p].intersection(pending))
        require(ready, "Cycle in project imports")
        order.extend(ready)
        pending.difference_update(ready)
    depth = {}
    for p in reversed(order):
        depth[p] = 1 + max((depth[c] for c in children[p]), default=0)
    print(f"Building {len(order)} modules, longest chain {max(depth.values())}.", flush=True)
    queue = [(-depth[p], p) for p in order if remaining[p] == 0]
    heapq.heapify(queue)
    running = {}
    results = {}
    index = 0
    while running or queue:
        while queue and len(running) < JOBS:
            _, p = heapq.heappop(queue)
            obj = (lib / p).with_suffix(".olean")
            obj.parent.mkdir(parents=True, exist_ok=True)
            job = (str(p), ["-o", str(obj), str(p)])
            running[pool.submit(run, logs, job)] = p
        finished, _ = wait(running, return_when=FIRST_COMPLETED)
        for task in sorted(finished, key=running.get):
            p = running.pop(task)
            results[p] = task.result()
            if results[p][1] != 0:
                report(results[p])
            for c in children[p]:
                remaining[c] -= 1
                if remaining[c] == 0:
                    heapq.heappush(queue, (-depth[c], c))
        while index < len(order) and order[index] in results:
            p = order[index]
            report(results.pop(p))
            index += 1
            print(f"[{index}/{len(order)}] Built {p}", flush=True)
    require(index == len(order), "Incomplete clean build")


def check_axioms(output, expected):
    found = []
    for line in re.sub(r",\n[ \t]+", ", ", output).splitlines():
        m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^]]+)\]", line)
        require(m and sorted("Classical.choice" if a == "choice" else a
                             for a in m[2].split(", ")) == sorted(AX),
                "Unexpected axiom report: " + line)
        found.append(m[1])
    require(found == expected, "Axiom order or coverage mismatch")


def object_manifest(lib, graph):
    """All artifacts generated by the pinned compiler, in a fresh output directory."""
    suffixes = (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig")
    objects = {(lib / p).with_suffix(suffix) for suffix in suffixes for p in graph}
    actual = set()
    for path in lib.rglob("*"):
        require(not path.is_symlink(), f"Unexpected symlink in build: {path}")
        if not path.is_dir():
            require(path.is_file(), f"Unexpected object type: {path}")
            actual.add(path)
    require(actual == objects, "Unexpected or missing build objects")
    return "".join(f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.relative_to(lib).as_posix()}\n"
                   for p in sorted(objects, key=lambda p: p.as_posix()))


def dependency_roots():
    lean_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], text=True).strip()
    roots = [p for p in lean_path.split(os.pathsep)
             if p and Path(p).resolve() != ROOT / ".lake/build/lib/lean"]
    for root in roots:
        for item in ("QXY", "Ohmic", "Solution.olean", "Challenge.olean"):
            require(not (Path(root) / item).exists(), f"Unexpected project artifacts in {root}")
    return roots


def build(work, graph, inventory):
    lib = work / "lib"
    lib.mkdir()
    logs = work / "logs"
    logs.mkdir()
    os.environ["LEAN_PATH"] = os.pathsep.join([str(lib.resolve()), *dependency_roots()])
    print(f"One build pass, at most {JOBS} workers, one Lean thread each", flush=True)
    with ThreadPoolExecutor(max_workers=JOBS) as pool:
        schedule(pool, logs, lib, graph)
        output = batch(pool, logs, [("axioms", ["Axioms.lean"])])
        check_axioms(output["axioms"], inventory)
        print(f"Checked axiom reports for {len(inventory)} public theorems.", flush=True)
        prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
        ext = "dylib" if sys.platform == "darwin" else "so"
        lake = prefix / "lib" / "lean" / f"libLake_shared.{ext}"
        modules = work / "modules.txt"
        modules.write_text("".join(".".join(p.with_suffix("").parts) + "\n"
                                   for p in sorted(graph) if p != Path("Challenge.lean")), encoding="utf-8")
        driver = Path("scripts/Interface.lean")
        batch(pool, logs, [("interface", [f"--load-dynlib={lake}", "--run",
                                         str(driver), "comparator.json", str(modules)])])


if __name__ == "__main__":
    if sys.argv[1:] == ["--manifest"]:
        check_manifest()
        raise SystemExit(0)
    if sys.argv[1:] == ["--audit"]:
        graph, _, files = audit(offline=True)
        print(f"Offline static audit passed for {len(graph)} buildable modules, {len(files)} Lean files.")
        raise SystemExit(0)
    require(len(sys.argv) == 1, "usage: scripts/check.py [--manifest | --audit]")
    start = time.monotonic()
    graph, inventory, files = audit(offline=False)
    inputs = fingerprint(files)
    print(f"Lean files: {len(files)}. Verification inputs: {len(inputs.splitlines())}.", flush=True)
    print(f"lean-sha256        {digest(manifest(files))}", flush=True)
    print(f"inputs-sha256      {digest(inputs)}", flush=True)
    work = Path(tempfile.mkdtemp(prefix="verify-", dir=".lake"))
    print("Build directory:", work, flush=True)
    (work / "sources.sha256").write_text(inputs, encoding="utf-8")
    build(work, graph, inventory)
    require(fingerprint(files) == inputs, "Verification inputs changed during build")
    objects = object_manifest(work / "lib", graph)
    print(f"build-sha256       {digest(objects)}", flush=True)
    with (work / "objects.sha256").open("x", encoding="utf-8") as handle:
        handle.write(objects)
    print(f"All local Lean checks passed in {time.monotonic() - start:.1f} seconds.", flush=True)
