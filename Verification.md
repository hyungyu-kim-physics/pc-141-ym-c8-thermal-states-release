# Reproducing RC4

Linux, Bash, GNU coreutils, Python 3.10+ with assertions enabled, Lean 4.20.0 and Mathlib v4.20.0 with its matching dependencies. The recorded clean build used Linux and system Python with a fresh HOME, no project objects and an existing Mathlib binary cache. No claim of rebuilding Lean or Mathlib is made.

## Short path

Extract into an empty directory. No Git credentials are needed for the local test. Set PATH to the pinned Lean distribution and LEAN_PATH to the colon-separated **absolute** build paths of Mathlib and its dependencies. Omit all previous Wilson builds.

    lean --version
    sha256sum --quiet -c SHA256SUMS
    IR_WORKERS=4 bash verify.sh

The script checks the release, copies it to a temporary directory outside the source tree and deletes only this temporary copy on exit. A nonzero status means failure. To lower memory use set IR_WORKERS=1. A plain Lake build omits tests and auxiliary modules.

## Provisioning with elan and Lake

If no cache is installed, the following alternative requires network access. It was not used for the recorded run. The release includes the toolchain and tag specification under submission/lean.

    root="$PWD"
    deps=$(mktemp -d)
    cp submission/lean/{lakefile.toml,lean-toolchain} "$deps/"
    cd "$deps"
    lake update
    lake exe cache get
    lake env bash -c 'export LEAN_PATH=$(python3 -c "import os; print(os.pathsep.join(os.path.abspath(x) for x in os.environ[\"LEAN_PATH\"].split(os.pathsep) if x))"); cd "$1"; IR_WORKERS=4 bash verify.sh' _ "$root"

## What the tests establish

1. For a quick preflight run the following in a separate fresh copy. These checks exercise import structure, signs, endpoint and arithmetic estimates. They do not certify the infinite-volume argument.

       (cd submission && python3 -I source_check.py && python3 -I adversarial.py && for f in arithmetic/*.py; do python3 -I "$f" || exit 1; done)

2. The unchanged reproduce.sh compiles 71 modules, replays them, runs seven rejection controls, displays types, builds Window, and replays all 72. Expect 1,437 and 1,450 declarations respectively. Both passes exclude 543 unsafe or partial entries, including compiler-generated code. The adapted Lean kernel replay compares seven constructors and seven recursors. The safe dependency union is propext, Classical.choice and Quot.sound. Linter warnings remain visible.
3. RejectIR must fail exactly at lines 6, 8, 10, 12, 14, 18 and 20. The RC4 driver separately type-checks the fully stated implication and the conditional integral identity. RejectWindow must fail at lines 4, 6 and 8 for a missing budget, a missing on-site estimate and an incorrect coupling threshold. These tests show which arguments the displayed applications require. They do not prove logical independence.
4. Look for the final RC4 verification PASS and exit status zero. The appended examples are regression tests outside the 72-module proof count. Neither replay nor axiom collection substitutes for checking whether the Lean statement models the intended physics.

See [build output](evidence/build.log) and [interface output](evidence/window.log). The release uses Lean's own kernel. The human-readable review and code checks are internal AI work.
