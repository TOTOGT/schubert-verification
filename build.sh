#!/bin/bash
# Clean build of the whole v9 corpus in explicit dependency order.
# Usage: LEAN=<path to lean 4.32.0> LEAN_PATH=<Mathlib oleans> ./build.sh
# Every module is compiled to a fresh temporary olean directory (nothing cached), transcripts/<M>.txt is written,
# and the script stops at the first failure (set -e). Audit modules are checked, not compiled to oleans.
set -e
LEAN=${LEAN:-lean}
B=$(mktemp -d); export LEAN_PATH="$LEAN_PATH:$B"
mkdir -p transcripts
cp third-party-unchanged/IdealRows.lean lean/IdealRows.lean   # Dan Hawkley's file, unchanged
cd lean
BUILD="IdealRows LGPathBijection LGTypeC LGRows LGAdmissible LGLowerSets LGLSEquiv LGConditional \
 LGDemazure LGDescent LGPoly LGPolyBridge LGBraidField LGBraid LGBraidC LGCoxeter LGZeroHecke \
 LGCharacter LGCanonical LGTele LGWeight LGEndpoint LGWeightId LGFidelity LGSigned LGDefect LGCosets \
 LGStringDefect LGWalk LGShapes LGWalkDichotomy \
 LGUnitWalk LGUnitString LGChain LGChainLong LGChainLong2 LGChainWeight \
 LGChainFamily LGChainFamily2 LGChainFamily3 LGChainSet LGChainShort LGChainLong3 \
 LGBridge1 LGBridge2 LGBridge3 LGBridge4 LGBridge5 LGBridge6 LGBridge7 LGBridge8 LGFinal LGNonVacuity"
CHECK="LGAudit LGDemazureAudit LGPolyAudit LGAuditAll LGAuditCorpus LGTargets"
for m in $BUILD; do $LEAN -o $B/$m.olean $m.lean > ../transcripts/$m.txt 2>&1; echo "$m rc=$?"; done
for m in $CHECK; do $LEAN $m.lean > ../transcripts/$m.txt 2>&1; echo "$m rc=$?"; done
rm IdealRows.lean
