import LowerTwoCycleDomainProofK49
import LowerTwoCycleDomainProofK50
import LowerTwoCycleDomainProofK51
import LowerTwoCycleDomainProofK52
import LowerTwoCycleDomainProofK53
import LowerTwoCycleDomainProofK54
import LowerTwoCycleDomainProofK55
import LowerTwoCycleDomainProofK56
import LowerTwoCycleDomainProofK57
import LowerTwoCycleDomainProofK58
import LowerTwoCycleDomainProofK59
import LowerTwoCycleDomainProofK60
import LowerTwoCycleDomainProofK61
import LowerTwoCycleDomainProofK62
import LowerTwoCycleDomainProofK63
import LowerTwoCycleDomainProofK64
import LowerTwoCycleDomainProofK65
import LowerTwoCycleDomainProofK66
import LowerTwoCycleDomainProofK67
import LowerTwoCycleDomainProofK68
import LowerTwoCycleDomainProofK69
import LowerTwoCycleDomainProofK70
import LowerTwoCycleDomainProofK71
import LowerTwoCycleDomainProofK72
import LowerTwoCycleDomainProofK73
import LowerTwoCycleDomainProofK74
import LowerTwoCycleDomainProofK75
import LowerTwoCycleDomainProofK76
import LowerTwoCycleDomainProofK77
import LowerTwoCycleDomainProofK78
import LowerTwoCycleDomainProofK79
import LowerTwoCycleDomainProofK80
import LowerTwoCycleDomainProofK81
import LowerTwoCycleDomainProofK82
import LowerTwoCycleDomainProofK83
import LowerTwoCycleDomainProofK84
import LowerTwoCycleDomainProofK85
import LowerTwoCycleDomainProofK86
import LowerTwoCycleDomainProofK87
import LowerTwoCycleDomainProofK88
import LowerTwoCycleDomainProofK89
import LowerTwoCycleDomainProofK90
import LowerTwoCycleDomainProofK91
import LowerTwoCycleDomainProofK92
import LowerTwoCycleDomainProofK93
import LowerTwoCycleDomainProofK94
import LowerTwoCycleDomainProofK95
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

namespace RepositoryQuotientAudit
open LongCycles LongCycleFinite

theorem original_interlacing_two_cycle_144_through191 {n k : ℕ}
    (hn : 144 ≤ n) (hN : n ≤ 191) (hlo : 2*k ≤ n) (hhi : n+1 < 3*k) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  have hk : 49 ≤ k := by omega
  have hK : k ≤ 95 := by omega
  interval_cases k
  · exact LowerTwoCycleDomainCutoff49.original_pairs (n:=n) (by omega) (by omega)
  · exact LowerTwoCycleDomainCutoff50.original_pairs (n:=n) (by omega) (by omega)
  · exact LowerTwoCycleDomainCutoff51.original_pairs (n:=n) (by omega) (by omega)
  · exact LowerTwoCycleDomainCutoff52.original_pairs (n:=n) (by omega) (by omega)
  · exact LowerTwoCycleDomainCutoff53.original_pairs (n:=n) (by omega) (by omega)
  · exact LowerTwoCycleDomainCutoff54.original_pairs (n:=n) (by omega) (by omega)
  · exact LowerTwoCycleDomainCutoff55.original_pairs (n:=n) (by omega) (by omega)
  · exact LowerTwoCycleDomainCutoff56.original_pairs (n:=n) (by omega) (by omega)
  · exact LowerTwoCycleDomainCutoff57.original_pairs (n:=n) (by omega) (by omega)
  · exact LowerTwoCycleDomainCutoff58.original_pairs (n:=n) (by omega) (by omega)
  · exact LowerTwoCycleDomainCutoff59.original_pairs (n:=n) (by omega) (by omega)
  · exact LowerTwoCycleDomainCutoff60.original_pairs (n:=n) (by omega) (by omega)
  · exact LowerTwoCycleDomainCutoff61.original_pairs (n:=n) (by omega) (by omega)
  · exact LowerTwoCycleDomainCutoff62.original_pairs (n:=n) (by omega) (by omega)
  · exact LowerTwoCycleDomainCutoff63.original_pairs (n:=n) (by omega) (by omega)
  · exact LowerTwoCycleDomainCutoff64.original_pairs (n:=n) (by omega) (by omega)
  · exact LowerTwoCycleDomainCutoff65.original_pairs (n:=n) (by omega) (by omega)
  · exact LowerTwoCycleDomainCutoff66.original_pairs (n:=n) (by omega) (by omega)
  · exact LowerTwoCycleDomainCutoff67.original_pairs (n:=n) (by omega) (by omega)
  · exact LowerTwoCycleDomainCutoff68.original_pairs (n:=n) (by omega) (by omega)
  · exact LowerTwoCycleDomainCutoff69.original_pairs (n:=n) (by omega) (by omega)
  · exact LowerTwoCycleDomainCutoff70.original_pairs (n:=n) (by omega) (by omega)
  · exact LowerTwoCycleDomainCutoff71.original_pairs (n:=n) (by omega) (by omega)
  · exact LowerTwoCycleDomainCutoff72.original_pairs (n:=n) (by omega) (by omega)
  · exact LowerTwoCycleDomainCutoff73.original_pairs (n:=n) (by omega) (by omega)
  · exact LowerTwoCycleDomainCutoff74.original_pairs (n:=n) (by omega) (by omega)
  · exact LowerTwoCycleDomainCutoff75.original_pairs (n:=n) (by omega) (by omega)
  · exact LowerTwoCycleDomainCutoff76.original_pairs (n:=n) (by omega) (by omega)
  · exact LowerTwoCycleDomainCutoff77.original_pairs (n:=n) (by omega) (by omega)
  · exact LowerTwoCycleDomainCutoff78.original_pairs (n:=n) (by omega) (by omega)
  · exact LowerTwoCycleDomainCutoff79.original_pairs (n:=n) (by omega) (by omega)
  · exact LowerTwoCycleDomainCutoff80.original_pairs (n:=n) (by omega) (by omega)
  · exact LowerTwoCycleDomainCutoff81.original_pairs (n:=n) (by omega) (by omega)
  · exact LowerTwoCycleDomainCutoff82.original_pairs (n:=n) (by omega) (by omega)
  · exact LowerTwoCycleDomainCutoff83.original_pairs (n:=n) (by omega) (by omega)
  · exact LowerTwoCycleDomainCutoff84.original_pairs (n:=n) (by omega) (by omega)
  · exact LowerTwoCycleDomainCutoff85.original_pairs (n:=n) (by omega) (by omega)
  · exact LowerTwoCycleDomainCutoff86.original_pairs (n:=n) (by omega) (by omega)
  · exact LowerTwoCycleDomainCutoff87.original_pairs (n:=n) (by omega) (by omega)
  · exact LowerTwoCycleDomainCutoff88.original_pairs (n:=n) (by omega) (by omega)
  · exact LowerTwoCycleDomainCutoff89.original_pairs (n:=n) (by omega) (by omega)
  · exact LowerTwoCycleDomainCutoff90.original_pairs (n:=n) (by omega) (by omega)
  · exact LowerTwoCycleDomainCutoff91.original_pairs (n:=n) (by omega) (by omega)
  · exact LowerTwoCycleDomainCutoff92.original_pairs (n:=n) (by omega) (by omega)
  · exact LowerTwoCycleDomainCutoff93.original_pairs (n:=n) (by omega) (by omega)
  · exact LowerTwoCycleDomainCutoff94.original_pairs (n:=n) (by omega) (by omega)
  · exact LowerTwoCycleDomainCutoff95.original_pairs (n:=n) (by omega) (by omega)

#print axioms original_interlacing_two_cycle_144_through191
end RepositoryQuotientAudit
