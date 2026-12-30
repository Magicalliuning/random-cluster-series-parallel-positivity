import HubSevenScan

namespace RC.Hub.Seven

theorem scan3_all : scanCanon degOk3 reachOk3 eperms3 0 1024 orbits3 = true := by decide +kernel

theorem eperms3_closed : eperms3.all (fun p => eperms3.all (fun q => (compEPerm p q) ∈ eperms3)) = true := by decide +kernel

theorem eperms6_closed : eperms6.all (fun p => eperms6.all (fun q => (compEPerm p q) ∈ eperms6)) = true := by decide +kernel

theorem epermsG0_closed : epermsG0.all (fun p => epermsG0.all (fun q => (compEPerm p q) ∈ epermsG0)) = true := by decide +kernel

end RC.Hub.Seven
