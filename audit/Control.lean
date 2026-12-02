/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import QuantumMacWilliams

/-!
# Controls

Direct checks of the definitions, not using the theorems:

* `weyl_zero`: the error with label `0` is the identity matrix.
* `enumA_zero` and `enumB_zero`: the weight-0 coefficients are `A₀ = tr M₁ tr M₂` and
  `B₀ = tr(M₁ M₂)`. This fixes Rains' unnormalised convention.
* `weylSite_X`, `weylSite_Z`, `pauli_Y`: for `D = 2`, the Weyl labels `(1, 0)` and `(0, 1)` give
  `X` and `Z`, and `Y = i X Z`, entry by entry. This fixes the convention `XᵃZᵇ` and the phase
  `ω = −1`.
* `weight_single`: an error acting on one qudit only has weight `1`.
-/

open Matrix

namespace QuantumMacWilliams

variable {D n : ℕ} [NeZero D]

lemma weyl_zero : weyl (0 : ErrorLabel D n) = 1 := by
  ext u v
  simp only [weyl, Pi.zero_apply, weylSite_zero, kron, Matrix.one_apply]
  by_cases h : u = v
  · subst h
    simp
  · obtain ⟨i, hi⟩ : ∃ i, u i ≠ v i := Function.ne_iff.mp h
    rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

omit [NeZero D] in
lemma weight_eq_zero_iff (e : ErrorLabel D n) : weight e = 0 ↔ e = 0 := by
  simp only [weight, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
    true_implies, not_not]
  exact ⟨fun h => funext h, fun h i => by simp [h]⟩

lemma filter_weight_zero :
    Finset.univ.filter (fun e : ErrorLabel D n => weight e = 0) = {0} := by
  ext e
  simp [weight_eq_zero_iff]

theorem enumA_zero (M₁ M₂ : Matrix (Config D n) (Config D n) ℂ) :
    enumA M₁ M₂ 0 = M₁.trace * M₂.trace := by
  simp [enumA, filter_weight_zero, weyl_zero]

theorem enumB_zero (M₁ M₂ : Matrix (Config D n) (Config D n) ℂ) :
    enumB M₁ M₂ 0 = (M₁ * M₂).trace := by
  simp [enumB, filter_weight_zero, weyl_zero]

theorem weylSite_X (u v : ZMod 2) :
    weylSite ((1, 0) : ZMod 2 × ZMod 2) u v = if u = v then 0 else 1 := by
  have := pauliSite_eq 1 u v
  simp only [pauliPhase, pauliLabel] at this
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, one_mul] at this
  rw [← this]
  rfl

theorem weylSite_Z (u v : ZMod 2) :
    weylSite ((0, 1) : ZMod 2 × ZMod 2) u v = if u = v then (if u = 0 then 1 else -1) else 0 := by
  have := pauliSite_eq 3 u v
  simp only [pauliPhase, pauliLabel] at this
  simp at this
  rw [← this]
  rfl

theorem pauli_Y (u v : ZMod 2) :
    pauliSite 2 u v = Complex.I * weylSite ((1, 1) : ZMod 2 × ZMod 2) u v := by
  have := pauliSite_eq 2 u v
  simpa [pauliPhase, pauliLabel] using this

omit [NeZero D] in
theorem weight_single (i : Fin n) (c : ZMod D × ZMod D) (hc : c ≠ 0) :
    weight (Pi.single i c : ErrorLabel D n) = 1 := by
  rw [weight, Finset.card_eq_one]
  refine ⟨i, ?_⟩
  ext j
  by_cases h : j = i
  · subst h
    simp [hc]
  · simp [h]

end QuantumMacWilliams
