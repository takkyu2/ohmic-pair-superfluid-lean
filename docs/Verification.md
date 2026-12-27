# Verification and Reproduction

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Proof guide](Proof.md) ·
[Module guide](Modules.md) · [Verify log](verification/verify.log) ·
[Compare log](verification/compare.log) ·
[Run log](verification/run.log) ·
[Palomar static log](verification/registry.log) ·
[Input manifest](verification/sources.sha256)

This document records the complete Linux x86-64 verification executed on
2026-12-27 UTC (`14:37:06` to `14:45:21` UTC) directly on the pruned standalone
repository together with `PalomarSubmission` static contract checks.

## Observed timings and resource usage

A single clean build and full local declaration audit
([`scripts/verify.sh`](../scripts/verify.sh), `VERIFY_JOBS=4`, one thread per
Lean worker, building all 613 buildable modules into an empty output directory
excluding any development `.lake/build/lib/lean` artifacts) was followed
immediately by isolated export and dual-kernel verification inside `bubblewrap`
([`scripts/compare.sh`](../scripts/compare.sh)).

| Run | Exit code | Wall time | GNU `time` max RSS | Peak process-tree RSS | Peak process-tree PSS |
| --- | ---: | ---: | ---: | ---: | ---: |
| [`verify.sh`](verification/verify.log) | 0 | 350.29 s | 7.212 GiB (`7,562,376` KiB) | 7.981 GiB (`8,368,216` KiB) | 6.986 GiB (`7,324,876` KiB) |
| [`compare.sh`](verification/compare.log) | 0 | 144.56 s | 1.048 GiB (`1,099,400` KiB) | 6.874 GiB (`7,208,224` KiB) | 6.160 GiB (`6,459,178` KiB) |

In the `compare.sh` run, isolated `leanexport` wrote `Challenge.export`
(`245,882,591` bytes, `9.9 s`) and `Solution.export` (`537,959,683` bytes,
`20.5 s`), verified against [exports.sha256](verification/exports.sha256) both
before and after comparison. `con-ron --jobs=2 --verified` accepted all
**65,173** exported declarations (including reachable Mathlib and Lean core
declarations) within the `52.05 s` to `63.10 s` sampling window, followed by
Lean's default kernel (`leanchecker`) accepting the solution within the
`64.10 s` to `143.35 s` sampling window, ending with `Your solution is okay!`.
Total combined wall time across both stages was `494.85 s`.

[`scripts/record.py`](../scripts/record.py) sampled only the launched process
and its descendants at `1 s` intervals via `/proc/<pid>/smaps_rollup`, writing
[verify.json](verification/verify.json), [verify.time](verification/verify.time),
[compare.json](verification/compare.json), [compare.time](verification/compare.time),
and [run.log](verification/run.log). Short sub-interval peaks can lie between
samples, and absolute host paths were replaced by `$PROJECT` in the saved logs.

## Direct standalone verification

The timed run above was executed directly on the standalone repository tree
(`615` `.lean` files, `57,098` physical lines, `lean-sha256`
`d47d1da7f3a235727066072401516a8895df5abbaed017b6122ab94f1b5d774f`,
`build-sha256`
`b4a90243b356e6646268d3f0c04a402fc87acea9b21c9a8f0af9058d8305764e` across
`3,065` clean build objects). Subsequent synchronization updated only the
repository title and prose summary counts in `README.md`, `CITATION.cff`,
`docs/`, and `formalization.yaml` (leaving all `615` `.lean` files and all
verification scripts byte-for-byte identical to the timed Linux run), verified
offline by `python3 -B scripts/check.py --manifest` and
`sha256sum -c docs/verification/sources.sha256`.

## Scope of verification checks

1. **Static source and metadata audit.**
   All 615 `.lean` files (`57,098` physical lines) begin with `module`, contain
   zero prohibited tokens (`sorry`, `admit`, `axiom`, `native_decide`,
   `implemented_by`, `extern`, `unsafe`, `opaque`, `partial`, etc., apart from
   the 28 public theorem placeholders in `Challenge.lean` and `#print axioms`
   in `Axioms.lean`), and stay well below Palomar's `10,000`-line per-file cap.
   [`Challenge.lean`](../Challenge.lean) has **999 physical lines** and
   **60,251 bytes** (within Palomar's `1,000`-line / `100` KiB limit),
   importing only `Mathlib`.
2. **Isolation of the independent specification.**
   [`Challenge.lean`](../Challenge.lean) elaborates all 500 model declarations
   (86 theorems and 381 definitions) cleanly with zero `sorry`, and states the
   28 comparison targets using one `by sorry` placeholder per public theorem
   (explicitly permitted by `PalomarSubmission/docs/comparator-declaration-closure.md`,
   lines 36–43). [`Solution.lean`](../Solution.lean) never imports
   `Challenge.lean`, and all 612 solution modules are sorry-free.
3. **Full local declaration and axiom audit.**
   [`Axioms.lean`](../Axioms.lean) confirmed that all 28 public targets depend
   solely on `[propext, Classical.choice, Quot.sound]`.
   [`scripts/Interface.lean`](../scripts/Interface.lean) loaded `Challenge` and
   `Solution` into separate environments forked from the same pinned Mathlib
   input, audited all **612** solution modules and all **9,309** local kernel
   declarations in `Solution` (including **7,003** theorems and **2,064**
   definitions, plus 6 recursive implementation helpers verified separately),
   audited all **500** model declarations in `Challenge`, and checked exact
   type and dependency agreement via `Lake.Check.compareAt` and
   `Lake.Check.checkAxioms`.
4. **Dual-kernel Lake Comparator replay.**
   [`scripts/export.py`](../scripts/export.py) and
   [`scripts/compare.sh`](../scripts/compare.sh) verify that
   [`comparator.json`](../comparator.json) omits `external_kernels`, validate
   the pinned `con-ron` SHA-256, run `leanexport` inside a network-isolated
   read-only `bubblewrap` sandbox on the 61 export roots (4 quotient primitives,
   28 comparison targets, 3 standard axioms, and 26 kernel constants), and run
   `lake comparator` with both `con-ron --jobs=2 --verified` and Lean's default
   kernel.

## Pinned environment and input fingerprints

| Item | Checked value |
| --- | --- |
| Linux verification host | x86-64 Linux, Python `3.12.3`, `bubblewrap`, GNU `time` ([tools.log](verification/tools.log)) |
| Lean | `leanprover/lean4:v4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Mathlib | `v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| Palomar `con-ron` (`v4.37.0-rc2`) SHA-256 | `ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de` |
| Apache-2.0 [`LICENSE`](../LICENSE) SHA-256 | `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30` |
| `lean-sha256` (615 Lean files, final standalone tree) | `d47d1da7f3a235727066072401516a8895df5abbaed017b6122ab94f1b5d774f` |
| `inputs-sha256` (628 verification inputs, final tree) | `00984898cb07fcce4018a80b46d84645c0c66f9ea50750eefd0daac811cafe30` |
| `build-sha256` (3,065 clean build objects, VM run) | `b4a90243b356e6646268d3f0c04a402fc87acea9b21c9a8f0af9058d8305764e` |
| Lean source inventory | 615 files (`57,098` lines), all starting with `module`, longest `Challenge.lean` (`999` lines, `60,251` bytes) |

Note on `verify.log`: compiling `Ohmic/ChaosInner.lean` emits a single
non-warning informational hint from `ring_nf` (exit code 0, zero errors, zero
warnings), preserved verbatim in [verify.log](verification/verify.log) (with
trailing spaces on two blank lines normalized for Git cleanliness).

## Reproducing the verification

To verify all 628 recorded input digests offline without invoking Lean:

```bash
python3 -B scripts/check.py --manifest
sha256sum -c --quiet docs/verification/sources.sha256
```

To reproduce the full clean single-pass build and dual-kernel comparison on a
Linux x86-64 host with `elan`, `bubblewrap`, Palomar's `con-ron`
(`/opt/palomar/bin/con-ron`), and `/opt/palomar/PalomarSubmission`:

```bash
set -euo pipefail
export PATH="$HOME/.elan/bin:/opt/palomar/bin:/usr/local/bin:$PATH"
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
export MKL_NUM_THREADS=1 PYTHONHASHSEED=0 GIT_OPTIONAL_LOCKS=0
lake exe cache get
VERIFY_JOBS=4 python3 -B scripts/record.py
```

`scripts/record.py` runs `scripts/verify.sh` once and then `scripts/compare.sh`
once, recording logs and resource profiles under `.lake/audit/run-...`. Hosted
Palomar runner timings, cold dependency downloads, and registry acceptance
decisions lie outside the scope of this local self-assessment.
