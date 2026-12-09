#!/bin/bash
# Verifier-owned checks for the v9 Schubert milestone. Run by the INDEPENDENT reviewer on a fresh copy.
# Usage: ANCHOR_SHA256=<digest of schubert-v9.zip obtained out-of-band from the owner> \
#        LEAN=<lean 4.32.0> LEAN_PATH=<Mathlib oleans> TMPDIR=<RAM disk or roomy dir> ./RUN-INDEPENDENT-CHECKS.sh <path/to/schubert-v9.zip> <workdir>
# Results are written to <workdir>/results/*.txt ; nothing here is trusted from the candidate's own transcripts.
set -u
ZIP=$1; W=$2; mkdir -p "$W/results"; R="$W/results"
echo "step1 anchor"; got=$(sha256sum "$ZIP" | cut -d' ' -f1); echo "zip sha256 $got" | tee $R/01-anchor.txt
[ "${ANCHOR_SHA256:-}" = "$got" ] && echo "ANCHORED" | tee -a $R/01-anchor.txt || echo "UNANCHORED (no or mismatching out-of-band digest)" | tee -a $R/01-anchor.txt
mkdir -p "$W/src" && (cd "$W/src" && unzip -q "$ZIP")
P=$(ls -d "$W"/src/*/ | head -1)
echo "step2 manifest"; (cd "$P" && sha256sum -c SHA256SUMS > $R/02-manifest.txt 2>&1; echo "manifest rc=$?" | tee -a $R/02-manifest.txt)
echo "step3 static scans (independent of candidate tooling)"
( cd "$P/lean" && grep -nE "native_decide|unsafe|implemented_by|@\[extern|\bsorry\b|\baxiom\b|\badmit\b|\bopaque\b|\bpartial\b|set_option|^\s*(macro|syntax|elab|notation)" $(ls *.lean | grep -v "^LGTargets\|Audit") > $R/03-scan.txt; echo "scan lines: $(wc -l < $R/03-scan.txt)" )
echo "step4 toolchain identity"; ${LEAN:-lean} --version | tee $R/04-lean.txt
echo "step5 clean build (candidate build.sh; REVIEWER should also read it first)"; (cd "$P" && ./build.sh > $R/05-build.txt 2>&1; echo "build rc=$?" | tee -a $R/05-build.txt)
echo "step6 compare declaration/axiom summary line"; grep -h "SUMMARY" "$P"/transcripts/LGAuditCorpus.txt | tee $R/06-summary.txt
echo "step7 the three target statements (compare by eye and with STATEMENTS.expected.txt)"; grep -h -A8 "=== DM3LG.weightedIdConcrete\|=== DM3LG.algCharW_proved\|=== DM3LG.theorem11a_geom_only" "$P"/transcripts/LGTargets.txt > $R/07-targets.txt; wc -l $R/07-targets.txt
echo done
