import HubSevenMasks
import HubSevenSound
import HubSevenCover

set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

noncomputable section
open Finset
namespace RC.Hub.Seven
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
open RC.Hub RC.Hub.Base

lemma orbits6_mem_of_scan {m : ℕ} (hm : m < 32768)
    (hd : degOk6 m = true) (hc : isCanon eperms6 m = true) (hr : reachOk6 m = true) :
    m ∈ orbits6 := by
  have hmem : ∀ (lo : ℕ) (sub : List ℕ),
      scanCanon degOk6 reachOk6 eperms6 lo 4096 sub = true →
      lo ≤ m → m < lo + 4096 → (∀ x ∈ sub, x ∈ orbits6) → m ∈ orbits6 := by
    intro lo sub hsc h1 h2 hsub
    exact hsub m (scanCanon_mem degOk6 reachOk6 eperms6 4096 lo sub hsc m h1 h2 hd hc hr)
  have hdiv : m / 4096 < 8 := by omega
  interval_cases hq : m / 4096
  · exact hmem 0 _ scan6_0 (by omega) (by omega) (by decide +kernel)
  · exact hmem 4096 _ scan6_1 (by omega) (by omega) (by decide +kernel)
  · exact hmem 8192 _ scan6_2 (by omega) (by omega) (by decide +kernel)
  · exact hmem 12288 _ scan6_3 (by omega) (by omega) (by decide +kernel)
  · exact hmem 16384 _ scan6_4 (by omega) (by omega) (by decide +kernel)
  · exact hmem 20480 _ scan6_5 (by omega) (by omega) (by decide +kernel)
  · exact hmem 24576 _ scan6_6 (by omega) (by omega) (by decide +kernel)
  · exact hmem 28672 _ scan6_7 (by omega) (by omega) (by decide +kernel)

lemma orbitsG0_mem_of_scan {m : ℕ} (hm : m < 32768)
    (hd : degOkG0 m = true) (hc : isCanon epermsG0 m = true) (hr : reachOkG0 m = true) :
    m ∈ orbitsG0 := by
  have hmem : ∀ (lo : ℕ) (sub : List ℕ),
      scanCanon degOkG0 reachOkG0 epermsG0 lo 4096 sub = true →
      lo ≤ m → m < lo + 4096 → (∀ x ∈ sub, x ∈ orbitsG0) → m ∈ orbitsG0 := by
    intro lo sub hsc h1 h2 hsub
    exact hsub m (scanCanon_mem degOkG0 reachOkG0 epermsG0 4096 lo sub hsc m h1 h2 hd hc hr)
  have hdiv : m / 4096 < 8 := by omega
  interval_cases hq : m / 4096
  · exact hmem 0 _ scanG0_0 (by omega) (by omega) (by decide +kernel)
  · exact hmem 4096 _ scanG0_1 (by omega) (by omega) (by decide +kernel)
  · exact hmem 8192 _ scanG0_2 (by omega) (by omega) (by decide +kernel)
  · exact hmem 12288 _ scanG0_3 (by omega) (by omega) (by decide +kernel)
  · exact hmem 16384 _ scanG0_4 (by omega) (by omega) (by decide +kernel)
  · exact hmem 20480 _ scanG0_5 (by omega) (by omega) (by decide +kernel)
  · exact hmem 24576 _ scanG0_6 (by omega) (by omega) (by decide +kernel)
  · exact hmem 28672 _ scanG0_7 (by omega) (by omega) (by decide +kernel)

end RC.Hub.Seven
