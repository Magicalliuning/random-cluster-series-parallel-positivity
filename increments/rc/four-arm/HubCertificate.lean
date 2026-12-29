import HubReflect
import HubData

noncomputable section
open Finset
namespace RC.Hub

theorem certificate {t : ℝ} {z : ℕ → ℝ} (ht : 0 ≤ t) (hz : ∀ i, 0 ≤ z i) :
    total t z false data ≤ total t z true data := by
  have h (a : Bool) : Realized limit t z (big a data) (perms.length * size a data)
      (total t z a data) :=
    aggregate_realized le_rfl perms (fun _ hp => hp) a data (cap_ok a)
  exact comparison mask_form (h true) (h false) (size_ok true) (size_ok false) lane_ok ht hz

end RC.Hub
