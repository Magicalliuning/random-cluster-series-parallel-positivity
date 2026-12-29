import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pi

/-!
The Protocol definitions below are by OpenAI, Apache-2.0.
Source: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/Protocol.lean
Selected the event, surprise and charge part. Adapted module header and
imports to Lean 4.33.1. No protocol inequality is assumed.
-/
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
namespace Protocol
variable {Ω O : Type*} {Y : O → Type*} [Fintype Ω] [LinearOrder O]

open Classical in
def event (p : Ω → ℝ) (P : Ω → Prop) : ℝ :=
  ∑ x, if P x then p x else 0

def surprise (p : Ω → ℝ) (y : Ω → ∀ o, Y o) (o : O) (x : Ω) : ℝ :=
  Real.log (event p fun z => ∀ j < o, y z j = y x j) -
  Real.log (event p fun z => ∀ j ≤ o, y z j = y x j)

/-- Entropy of output `o` conditioned on the preceding outputs. -/
def charge (p : Ω → ℝ) (y : Ω → ∀ o, Y o) (o : O) : ℝ :=
  ∑ x, p x * surprise p y o x

end Protocol
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
