import HubSevenScan

namespace RC.Hub.Seven

theorem scanG0_4 : scanCanon degOkG0 reachOkG0 epermsG0 16384 4096 [] = true := by decide +kernel

theorem scanG0_5 : scanCanon degOkG0 reachOkG0 epermsG0 20480 4096 [] = true := by decide +kernel

theorem scanG0_6 : scanCanon degOkG0 reachOkG0 epermsG0 24576 4096 [] = true := by decide +kernel

theorem scanG0_7 : scanCanon degOkG0 reachOkG0 epermsG0 28672 4096 [28958, 28959, 28972, 28973, 28975, 28988, 28989, 28990, 28991, 29002, 29003, 29007, 29018, 29019, 29022, 29023, 29034, 29035, 29036, 29037, 29038, 29039, 29051, 29052, 29053, 29054, 29055, 29134, 29135, 29150, 29151, 29166, 29167, 29183, 29500, 29501, 29503, 29529, 29530, 29531, 29532, 29533, 29534, 29535, 29563, 29564, 29565, 29567, 29647, 29661, 29662, 29663, 29695, 30042, 30043, 30047, 30057, 30059, 30061, 30063, 30074, 30075, 30077, 30078, 30079, 30127, 30139, 30142, 30143, 30207, 30587, 30589, 30591, 30653, 30655, 30687, 30719, 32767] = true := by decide +kernel

end RC.Hub.Seven
