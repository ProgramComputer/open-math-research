#!/usr/bin/env bash
# Run at the repository root with one unused output directory.
set -euo pipefail
mkdir "$1"
out="$(cd "$1" && pwd -P)"
release="$PWD/shared/lean/release-4.37.1"
cp topics/cell-average/lean/*.lean "$out/"
source "$release/environment.sh" "$out"
cd "$out"
# Export the separately written specification before building any of the proofs.
build() {
  local mod
  for mod in "$@"; do
    "$tools/lean" -DwarningAsError=true -s 64000 -o "$mod.olean" "$mod.lean" 2>&1 | tee -a build.log
  done
}
build OriginalOCAD CellQuestion OpenTest
"$tools/leanexport" OpenTest -- CellAverage.OpenReduction > statement.ndjson
build CellPoly TableCompact NodeTest PathTest
"$tools/leanexport" NodeTest -- CellAverage.IntersectionTest > intersection-statement.ndjson
"$tools/leanexport" PathTest -- CellAverage.PathTest > path-statement.ndjson
build Riemann MomentPositive CellTrace CompareOCAD
build CellRule Cubature CauchyRows ShiftMoments AreaDefinite
build Coefficients Mass Normalized NearMoments Dominates DenseWeights
build ClosedRule SwapRule Reduction
build FiniteRank SpanTest DualBasis CardinalRule Constraints Lead Sylvester
build Difference NodeDet Intersections MovingPoly MovingDet MovingJac LocalNode
build SimpleData RowPoly RowRootTest RowStartTest RowBridgeTest RowMaxTest FamilyTest
"$tools/leanexport" SimpleData -- CellAverage.RankTest > rank-statement.ndjson
"$tools/leanexport" RowRootTest -- CellAverage.OrthogonalRootTest > roots-statement.ndjson
"$tools/leanexport" RowStartTest -- CellAverage.RowStartTest > start-statement.ndjson
"$tools/leanexport" RowBridgeTest -- CellAverage.RowBridgeTest > bridge-statement.ndjson
"$tools/leanexport" RowMaxTest -- CellAverage.RowMaxTest > max-statement.ndjson
"$tools/leanexport" FamilyTest -- CellAverage.FamilyTest > family-statement.ndjson
build FirstJet ShiftFree SplitDegree JointNull SplitRank SimpleRows FullLayer SimpleRank
build RowFinite RowInterval RowOrthogonal RowRoots RowMoment RowCardinal RowPair
build RowStart RowSkew RowBridge RowMax RowAudit
build TailLogic NodeWeight SelectNodes CloseNode CloseAll OpenNodes Connected ContinueRule Family
build LegendreData ScaledTest AuxTest MaxTest BlockTest BlockPathTest MaxEndTest SpatialTest
"$tools/leanexport" LegendreData -- CellAverage.LegendreTest > tilted-statement.ndjson
"$tools/leanexport" ScaledTest -- CellAverage.ScaledTest > scaled-statement.ndjson
"$tools/leanexport" AuxTest -- CellAverage.AuxTest > aux-statement.ndjson
"$tools/leanexport" BlockTest -- CellAverage.ProductPosTest > product-statement.ndjson
"$tools/leanexport" BlockPathTest -- CellAverage.BlockPathTest > block-statement.ndjson
"$tools/leanexport" SpatialTest -- CellAverage.SpatialTest > spatial-statement.ndjson
build LegDegrees LegParity LegMoments Tilted DerTrial RowTrace Scaled
build MaxRate MaxCompact MaxVariation MaxAttain MaxContinuity MaxCorner MaxAlong
build BlockProject BlockRate BlockAttain BlockAlong ProductSchur ProductSlices ProductStrict
build BlockBound MaxSlices MaxOnlyX BlockPath BlockRange
build PairTensor Reproduce EdgeKernel CancelRow EvenAux AuxAnn
build NearRow NearAux InitialAux Bend Spatial
build WaveBound QKernelTest QRateTest SidesTest SidesBoundTest SideEndTest VerticalTest VSumTest
build InteriorTest EvenSideTest OddSideTest ObstructionTest
"$tools/leanexport" QKernelTest -- CellAverage.QKernelTest > q-kernel-statement.ndjson
"$tools/leanexport" QRateTest -- CellAverage.QRateTest > q-rate-statement.ndjson
"$tools/leanexport" SidesTest -- CellAverage.SidesTest > sides-statement.ndjson
"$tools/leanexport" SidesBoundTest -- CellAverage.SidesBoundTest > side-bounds-statement.ndjson
"$tools/leanexport" SideEndTest -- CellAverage.SideEndTest > side-end-statement.ndjson
"$tools/leanexport" VerticalTest -- CellAverage.VerticalTest > vertical-statement.ndjson
"$tools/leanexport" WaveBound -- CellAverage.WaveBound > wave-statement.ndjson
"$tools/leanexport" VSumTest -- CellAverage.VSumTest > vsum-statement.ndjson
"$tools/leanexport" InteriorTest -- CellAverage.InteriorTest > interior-statement.ndjson
"$tools/leanexport" EvenSideTest -- CellAverage.EvenSideTest > even-side-statement.ndjson
"$tools/leanexport" OddSideTest -- CellAverage.OddSideTest > odd-side-statement.ndjson
"$tools/leanexport" ObstructionTest -- CellAverage.ObstructionTest > obstruction-statement.ndjson
build QValue QReproduce QPair QKernel QIncrement QRate
build SideSum SideFraction Sides SidePole SideFactors SidesBound SideLast SideFirst SideEnd
build WaveEquation DerivRows ChangeRows RowVariation ScaleWave WaveEnergy WaveTaylor
build SeriesTail SeriesTerms FixedSign FiveSix ShortWave WaveInterval WaveLimit WaveResult
build VFormula VEvenCert VOddCert VStep VCompare VTelescope VSum VLower VWeight Vertical VerticalResult
build OddEdge OddLoss OddSide
build LegUpper LegStrict TiltedStrict EdgeValue BendSize BendUnit EvenSide Interior
build SmallRules Obstruction

audit() {
  local mod="$1" theorem="$2" spec="$3" prefix="$4"
  grep -Fxq "'$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" build.log
  "$tools/leanexport" "$mod" -- "$theorem" > "${prefix}solution.ndjson"
  python3 -I - "$prefix" <<'PYTHON' | tee "${prefix}statement.log"
from pathlib import Path
import hashlib, sys
prefix = sys.argv[1]
data = Path(prefix + "statement.ndjson").read_bytes()
with open(prefix + "solution.ndjson", "rb") as proof:
    if not data or proof.read(len(data)) != data:
        raise ValueError("Statement export differs from proof prefix")
print("Exact statement prefix", len(data), hashlib.sha256(data).hexdigest())
PYTHON
  "$tools/leanchecker" --from-export "${prefix}solution.ndjson" 2>&1 | tee "${prefix}leanchecker.log"
  grep -Fxq 'Lean default kernel accepts the solution' "${prefix}leanchecker.log"
  python3 -I "$release/check.py" "${prefix}solution.ndjson" "$theorem" "$spec" | tee "${prefix}summary.json"
  local count
  count="$(python3 -I - "${prefix}summary.json" <<'PYTHON'
import json, sys
r = json.load(open(sys.argv[1]))
if r["axioms"] != ["Classical.choice", "Quot.sound", "propext"]:
    raise SystemExit("Unexpected axiom")
if r["reachable_declarations"] != r["declaration_count"]:
    raise SystemExit("Extra declarations")
print(r["declaration_count"])
PYTHON
)"
  "$tools/nanoda_bin" "$release/nanoda.json" < "${prefix}solution.ndjson" 2>&1 | tee "${prefix}nanoda.log"
  grep -Fxq "Checked $count declarations with no errors" "${prefix}nanoda.log"
  "$tools/lean4lean" --import "${prefix}solution.ndjson" 2>&1 | tee "${prefix}lean4lean.log"
  grep -Eq '^checked [1-9][0-9]* declarations$' "${prefix}lean4lean.log"
  echo "PASS $theorem : $spec, Lean, Nanoda and Lean4Lean."
}
audit Reduction CellAverage.reduction CellAverage.OpenReduction ""
audit Intersections CellAverage.via_intersections CellAverage.IntersectionTest "intersection-"
audit ContinueRule CellAverage.via_path CellAverage.PathTest "path-"
audit SimpleRank CellAverage.simple_rank CellAverage.RankTest "rank-"
audit RowRoots CellAverage.via_orthogonality CellAverage.OrthogonalRootTest "roots-"
audit RowStart CellAverage.via_row_start CellAverage.RowStartTest "start-"
audit RowBridge CellAverage.via_row_bridge CellAverage.RowBridgeTest "bridge-"
audit RowMax CellAverage.via_row_max CellAverage.RowMaxTest "max-"
audit Family CellAverage.via_family CellAverage.FamilyTest "family-"
audit Tilted CellAverage.legendre_tilted CellAverage.LegendreTest "tilted-"
audit Scaled CellAverage.scaled_test CellAverage.ScaledTest "scaled-"
audit AuxAnn CellAverage.auxiliary CellAverage.AuxTest "aux-"
audit ProductStrict CellAverage.via_product_pos CellAverage.ProductPosTest "product-"
audit BlockPath CellAverage.via_block_path CellAverage.BlockPathTest "block-"
audit Spatial CellAverage.via_spatial CellAverage.SpatialTest "spatial-"
audit QKernel CellAverage.via_q_kernel CellAverage.QKernelTest "q-kernel-"
audit QRate CellAverage.via_q_rate CellAverage.QRateTest "q-rate-"
audit Sides CellAverage.via_sides CellAverage.SidesTest "sides-"
audit SidesBound CellAverage.via_sides_bound CellAverage.SidesBoundTest "side-bounds-"
audit SideEnd CellAverage.via_side_end CellAverage.SideEndTest "side-end-"
audit VerticalResult CellAverage.vertical CellAverage.VerticalTest "vertical-"
audit WaveResult CellAverage.wave_bound CellAverage.WaveBound "wave-"
audit VSum CellAverage.via_v_sum CellAverage.VSumTest "vsum-"
audit Interior CellAverage.via_interior CellAverage.InteriorTest "interior-"
audit EvenSide CellAverage.even_side CellAverage.EvenSideTest "even-side-"
audit OddSide CellAverage.odd_side CellAverage.OddSideTest "odd-side-"
audit Obstruction CellAverage.via_obstruction CellAverage.ObstructionTest "obstruction-"
