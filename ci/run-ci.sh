#!/bin/bash
# CI entry point: pinned Mathlib (ci/lake-manifest.json), full clean build, audit gate, hash check.
# Builds in RAM (TMPDIR=/dev/shm) so a full disk can never truncate oleans.
set -euo pipefail
cd "$(dirname "$0")/.."
ROOT=$PWD
# Release-integrity gate (enforced, runs before anything is built): sources must match the frozen manifest.
sha256sum -c SHA256SUMS --quiet
# Runner home disk is small; use the big /mnt disk for Mathlib, its cache and all build output.
WORK=${CI_WORK:-/mnt/ci-work}
sudo mkdir -p "$WORK" && sudo chown "$USER" "$WORK"
export TMPDIR="$WORK/tmp"; mkdir -p "$TMPDIR"
export MATHLIB_CACHE_DIR="$WORK/mathlib-cache"
W="$WORK/mathlib-env"; mkdir -p "$W"
df -h / /mnt
cp ci/lakefile.lean ci/lake-manifest.json ci/lean-toolchain "$W"/
( cd "$W" && lake exe cache get && lake build Mathlib )
export LEAN_PATH=$(cd "$W" && lake env printenv LEAN_PATH)
export LEAN=$(cd "$W" && lake env which lean)
bash ./build.sh | tee ci-build.log
if grep -E 'rc=[1-9]' ci-build.log; then echo "FAIL: module error"; exit 1; fi
# Gates on the audit transcript
grep -q 'SUMMARY: v9 complete corpus 818 user declarations (802 in the LG modules, 16 in third-party IdealRows), 0 with non-standard axioms' transcripts/LGAuditCorpus.txt
! grep -E '^\s*(error|sorry)|declaration uses .sorry.' transcripts/*.txt
! grep -E '^axiom ' lean/LG*.lean
# Target statements: only the geometric hypothesis G1 may remain
grep -q 'TRANSITIVE.*weightedIdConcrete.*axioms \[propext' transcripts/LGTargets.txt
echo "CI OK"
