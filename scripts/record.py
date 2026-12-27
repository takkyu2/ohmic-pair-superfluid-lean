#!/usr/bin/env python3
"""Run the build and judge once on Linux, collecting logs for a release."""

from datetime import datetime, timezone
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]


def process_sample(pid):
    """Sample just the monitored process and its descendants on the same host."""
    todo = [pid]
    seen = set()
    pss = rss = 0
    counts = {}
    while todo:
        current = todo.pop()
        if current in seen:
            continue
        seen.add(current)
        proc = Path("/proc", str(current))
        try:
            for task in (proc / "task").iterdir():
                try:
                    todo.extend(map(int, (task / "children").read_text().split()))
                except OSError:
                    pass  # A thread may exit between the directory and file reads.
            label = (proc / "comm").read_text().strip()
            counts[label] = 1 + counts.get(label, 0)
            for line in (proc / "smaps_rollup").read_text().splitlines():
                if line.startswith("Pss:"):
                    pss += int(line.split()[1])
                elif line.startswith("Rss:"):
                    rss += int(line.split()[1])
        except OSError:
            continue  # Short processes may exit before their memory is sampled.
    return pss, rss, counts


def run_step(output, name):
    started = datetime.now(timezone.utc).isoformat()
    start = time.monotonic()
    high_pss = high_rss = samples = 0
    first = {}
    last = {}
    maximum = {}
    seconds = 1
    cmd = ["/usr/bin/time", "-v", "-o", str(output / (name + ".time")),
           "scripts/" + name + ".sh"]
    print(" ".join(cmd), flush=True)
    with (output / (name + ".log")).open("xb") as handle:
        child = subprocess.Popen(cmd, stdin=subprocess.DEVNULL, stdout=handle, stderr=subprocess.STDOUT)
        while child.poll() is None:
            pss, rss, counts = process_sample(child.pid)
            samples += 1
            high_pss = max(high_pss, pss)
            high_rss = max(high_rss, rss)
            for program in ("lean", "leanexport", "con-ron", "leanchecker"):
                if counts.get(program):
                    now = round(time.monotonic() - start, 2)
                    if program not in first:
                        first[program] = now
                        print(f"{name} first sampled {program} at {now} s", flush=True)
                    last[program] = now
                    maximum[program] = max(maximum.get(program, 0), counts[program])
            try:
                child.wait(timeout=seconds)
            except subprocess.TimeoutExpired:
                continue
    result = dict(step=name, start_utc=started, exit_code=child.returncode,
                  seconds=round(time.monotonic() - start, 2), sampling_interval_s=seconds,
                  samples=samples, sampled_tree_peak_pss_KiB=high_pss, sampled_tree_peak_rss_KiB=high_rss,
                  sampled_max_processes=maximum, first_seen_s=first, last_seen_s=last)
    print(json.dumps(result), flush=True)
    with (output / (name + ".json")).open("x", encoding="utf-8") as handle:
        json.dump(result, handle, indent=2)
        handle.write("\n")
    if child.returncode != 0:
        raise SystemExit(f"{name} failed, see {output}")


def main():
    if sys.platform != "linux" or len(sys.argv) != 1:
        raise SystemExit("Use python3 -B scripts/record.py on the Linux build host")
    os.chdir(ROOT)
    os.environ.setdefault("VERIFY_JOBS", "4")
    os.environ.update(LEAN_NUM_THREADS="1", OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1",
                      MKL_NUM_THREADS="1", PYTHONHASHSEED="0", LC_ALL="C")
    base = ROOT / ".lake/audit"
    base.mkdir(parents=True, exist_ok=True)
    out = Path(tempfile.mkdtemp(prefix="run-", dir=base))
    print("Release records:", out, flush=True)
    run_step(out, "verify")
    builds = [line.split(": ", 1)[1] for line in (out / "verify.log").read_text().splitlines()
              if line.startswith("Build directory: ")]
    if len(builds) != 1:
        raise SystemExit("Expected one build directory")
    shutil.copyfile(Path(builds[0]) / "sources.sha256", out / "sources.sha256")
    run_step(out, "compare")
    print("Completed:", out, flush=True)


if __name__ == "__main__":
    main()
