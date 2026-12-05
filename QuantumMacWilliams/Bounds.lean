/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import QuantumMacWilliams.Identity
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.Complex.Order

/-!
# The enumerators of a code: `K B_d ≥ A_d ≥ 0`

Rains, Theorem 16, summed over the supports of each weight `d` (the form of his Theorem 2, which
is the qubit case): if `P` is the orthogonal projector onto a quantum code of dimension
`K = tr P`, then `K B_d(P, P) ≥ A_d(P, P) ≥ 0` for every `d`. The inequalities are in the
partial order of `ℂ` (`ComplexOrder`), so they also say that `A_d(P, P)` and `K B_d(P, P)` are
real.

The proof is the Cauchy–Schwarz argument of Shor and Laflamme, error by error. For any matrix `E`,
put `R = P E† P`. Then `tr(E† P) = tr(P† R)` is the complex conjugate of `tr(E P)`,
`tr(E P E† P) = tr(R† R)`, and `tr P = tr(P† P)`, so Cauchy–Schwarz for the Frobenius inner product
gives `|tr(E P)|² ≤ tr P · tr(E P E† P)`. No property of the Weyl operators is used.
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder

namespace QuantumMacWilliams

variable {ι : Type*} [Fintype ι]

/-- `tr(A† A)` is the sum of the squared moduli of the entries of `A`. -/
lemma trace_conjTranspose_mul_self (A : Matrix ι ι ℂ) :
    (Aᴴ * A).trace = ((∑ i, ∑ j, ‖A j i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  push_cast
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

/-- Cauchy–Schwarz for the Frobenius inner product `⟨A, B⟩ = tr(A† B)`. -/
lemma norm_trace_conjTranspose_mul_sq_le (A B : Matrix ι ι ℂ) :
    ‖(Aᴴ * B).trace‖ ^ 2 ≤ (∑ i, ∑ j, ‖A j i‖ ^ 2) * (∑ i, ∑ j, ‖B j i‖ ^ 2) := by
  have htr : (Aᴴ * B).trace = ∑ k : ι × ι, star (A k.2 k.1) * B k.2 k.1 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Fintype.sum_prod_type]
  have hA : ∑ i, ∑ j, ‖A j i‖ ^ 2 = ∑ k : ι × ι, ‖A k.2 k.1‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
  have hB : ∑ i, ∑ j, ‖B j i‖ ^ 2 = ∑ k : ι × ι, ‖B k.2 k.1‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
  rw [htr, hA, hB]
  have hle : ‖∑ k : ι × ι, star (A k.2 k.1) * B k.2 k.1‖ ≤
      ∑ k : ι × ι, ‖A k.2 k.1‖ * ‖B k.2 k.1‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [norm_mul, norm_star]
  calc ‖∑ k : ι × ι, star (A k.2 k.1) * B k.2 k.1‖ ^ 2
      ≤ (∑ k : ι × ι, ‖A k.2 k.1‖ * ‖B k.2 k.1‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- The error-by-error inequality: for an orthogonal projector `P` and any matrix `E`,
`tr(E P) tr(E† P) = |tr(E P)|²`, `tr(E P E† P) = tr(R† R)` with `R = P E† P`, and
`|tr(E P)|² ≤ tr P · tr(R† R)`. -/
lemma term_bounds (P E : Matrix ι ι ℂ) (hP : IsStarProjection P) :
    (E * P).trace * (Eᴴ * P).trace = ((‖(E * P).trace‖ ^ 2 : ℝ) : ℂ) ∧
    (E * P * Eᴴ * P).trace = ((∑ i, ∑ j, ‖(P * Eᴴ * P) j i‖ ^ 2 : ℝ) : ℂ) ∧
    P.trace = ((∑ i, ∑ j, ‖P j i‖ ^ 2 : ℝ) : ℂ) ∧
    ‖(E * P).trace‖ ^ 2 ≤ (∑ i, ∑ j, ‖P j i‖ ^ 2) * (∑ i, ∑ j, ‖(P * Eᴴ * P) j i‖ ^ 2) := by
  have hsa : Pᴴ = P := hP.isSelfAdjoint
  have hid : P * P = P := hP.isIdempotentElem
  -- `tr(E† P)` is the conjugate of `tr(E P)`
  have hconj : (Eᴴ * P).trace = star (E * P).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hsa, Matrix.trace_mul_comm]
  -- `tr(E† P) = tr(P† R)`
  have hR : (Eᴴ * P).trace = (Pᴴ * (P * Eᴴ * P)).trace := by
    rw [hsa, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hid, Matrix.mul_assoc,
      Matrix.trace_mul_comm P (Eᴴ * P), Matrix.mul_assoc, hid]
  -- `tr(E P E† P) = tr(R† R)`
  have hRR : (E * P * Eᴴ * P).trace = ((P * Eᴴ * P)ᴴ * (P * Eᴴ * P)).trace := by
    calc (E * P * Eᴴ * P).trace = (P * (E * P * Eᴴ * P)).trace := by
          rw [Matrix.trace_mul_comm P, Matrix.mul_assoc (E * P * Eᴴ) P P, hid]
      _ = _ := by
          congr 1
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hsa,
            Matrix.mul_assoc]
          rw [← Matrix.mul_assoc P P (Eᴴ * P), hid]
  have hPP : P.trace = (Pᴴ * P).trace := by rw [hsa, hid]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hconj, Complex.star_def, Complex.mul_conj']
    push_cast
    rfl
  · rw [hRR, trace_conjTranspose_mul_self]
  · rw [hPP, trace_conjTranspose_mul_self]
  · have hnorm : ‖(E * P).trace‖ = ‖(Pᴴ * (P * Eᴴ * P)).trace‖ := by
      rw [← hR, hconj, norm_star]
    rw [hnorm]
    exact norm_trace_conjTranspose_mul_sq_le _ _

variable {D n : ℕ} [NeZero D]

/-- **Rains, Theorem 16**, summed over the supports of weight `d`. For the orthogonal projector
`P` onto a quantum code of dimension `K = tr P`, `0 ≤ A_d(P, P) ≤ K B_d(P, P)` for every `d`,
in the order of `ℂ`. -/
theorem enumA_nonneg_and_le (P : Matrix (Config D n) (Config D n) ℂ) (hP : IsStarProjection P)
    (d : ℕ) : 0 ≤ enumA P P d ∧ enumA P P d ≤ P.trace * enumB P P d := by
  set s := Finset.univ.filter (fun e : ErrorLabel D n => weight e = d)
  have hA : enumA P P d = ((∑ e ∈ s, ‖(weyl e * P).trace‖ ^ 2 : ℝ) : ℂ) := by
    rw [enumA, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun e _ => (term_bounds P (weyl e) hP).1
  have hB : enumB P P d =
      ((∑ e ∈ s, ∑ i, ∑ j, ‖(P * (weyl e)ᴴ * P) j i‖ ^ 2 : ℝ) : ℂ) := by
    rw [enumB, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun e _ => (term_bounds P (weyl e) hP).2.1
  have hK : P.trace = ((∑ i, ∑ j, ‖P j i‖ ^ 2 : ℝ) : ℂ) :=
    (term_bounds P (weyl 0) hP).2.2.1
  rw [hA, hB, hK, ← Complex.ofReal_mul]
  constructor
  · exact Complex.zero_le_real.mpr (Finset.sum_nonneg fun e _ => sq_nonneg _)
  · rw [Complex.real_le_real, Finset.mul_sum]
    exact Finset.sum_le_sum fun e _ => (term_bounds P (weyl e) hP).2.2.2

end QuantumMacWilliams
