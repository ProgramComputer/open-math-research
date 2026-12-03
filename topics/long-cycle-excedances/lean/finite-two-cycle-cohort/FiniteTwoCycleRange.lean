import FiniteTwoCycleDomainProofK65
import FiniteTwoCycleDomainProofK66
import FiniteTwoCycleDomainProofK67
import FiniteTwoCycleDomainProofK68
import FiniteTwoCycleDomainProofK69
import FiniteTwoCycleDomainProofK70
import FiniteTwoCycleDomainProofK71
import FiniteTwoCycleDomainProofK72
import FiniteTwoCycleDomainProofK73
import FiniteTwoCycleDomainProofK74
import FiniteTwoCycleDomainProofK75
import FiniteTwoCycleDomainProofK76
import FiniteTwoCycleDomainProofK77
import FiniteTwoCycleDomainProofK78
import FiniteTwoCycleDomainProofK79
import FiniteTwoCycleDomainProofK80
import FiniteTwoCycleDomainProofK81
import FiniteTwoCycleDomainProofK82
import FiniteTwoCycleDomainProofK83
import FiniteTwoCycleDomainProofK84
import FiniteTwoCycleDomainProofK85
import FiniteTwoCycleDomainProofK86
import FiniteTwoCycleDomainProofK87
import FiniteTwoCycleDomainProofK88
import FiniteTwoCycleDomainProofK89
import FiniteTwoCycleDomainProofK90
import FiniteTwoCycleDomainProofK91
import FiniteTwoCycleDomainProofK92
import FiniteTwoCycleDomainProofK93
import FiniteTwoCycleDomainProofK94
import FiniteTwoCycleDomainProofK95
import FiniteTwoCycleDomainProofK96
import FiniteTwoCycleDomainProofK97
import FiniteTwoCycleDomainProofK98
import FiniteTwoCycleDomainProofK99
import FiniteTwoCycleDomainProofK100
import FiniteTwoCycleDomainProofK101
import FiniteTwoCycleDomainProofK102
import FiniteTwoCycleDomainProofK103
import FiniteTwoCycleDomainProofK104
import FiniteTwoCycleDomainProofK105
import FiniteTwoCycleDomainProofK106
import FiniteTwoCycleDomainProofK107
import FiniteTwoCycleDomainProofK108
import FiniteTwoCycleDomainProofK109
import FiniteTwoCycleDomainProofK110
import FiniteTwoCycleDomainProofK111
import FiniteTwoCycleDomainProofK112
import FiniteTwoCycleDomainProofK113
import FiniteTwoCycleDomainProofK114
import FiniteTwoCycleDomainProofK115
import FiniteTwoCycleDomainProofK116
import FiniteTwoCycleDomainProofK117
import FiniteTwoCycleDomainProofK118
import FiniteTwoCycleDomainProofK119
import FiniteTwoCycleDomainProofK120
import FiniteTwoCycleDomainProofK121
import FiniteTwoCycleDomainProofK122
import FiniteTwoCycleDomainProofK123
import FiniteTwoCycleDomainProofK124
import FiniteTwoCycleDomainProofK125
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

namespace RepositoryQuotientAudit
open LongCycles LongCycleFinite

theorem original_interlacing_two_cycle_through250 {n k : ℕ}
    (hn : 192 ≤ n) (hN : n ≤ 250) (hlo : 2*k ≤ n) (hhi : n+1 < 3*k) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  have hk : 65 ≤ k := by omega
  have hK : k ≤ 125 := by omega
  interval_cases k
  · exact FiniteTwoCycleDomainCutoff65.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff66.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff67.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff68.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff69.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff70.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff71.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff72.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff73.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff74.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff75.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff76.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff77.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff78.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff79.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff80.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff81.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff82.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff83.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff84.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff85.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff86.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff87.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff88.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff89.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff90.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff91.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff92.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff93.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff94.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff95.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff96.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff97.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff98.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff99.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff100.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff101.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff102.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff103.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff104.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff105.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff106.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff107.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff108.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff109.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff110.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff111.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff112.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff113.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff114.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff115.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff116.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff117.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff118.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff119.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff120.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff121.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff122.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff123.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff124.original_pairs (n:=n) (by omega) (by omega)
  · exact FiniteTwoCycleDomainCutoff125.original_pairs (n:=n) (by omega) (by omega)

#print axioms original_interlacing_two_cycle_through250
end RepositoryQuotientAudit
