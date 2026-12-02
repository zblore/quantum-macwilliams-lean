/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import QuantumMacWilliams.Bounds

/-!
# Qubits: the Pauli form and the identity of Shor and Laflamme

For qubits the usual error basis is the `4ⁿ` Pauli strings, built from `I`, `X`, `Y`, `Z`. These
are Hermitian, so Rains' enumerators read (Rains, Section 1; numbering of arXiv:quant-ph/9612015v1)

  `A_d(M₁, M₂) = Σ_{wt E = d} tr(E M₁) tr(E M₂)`,  `B_d(M₁, M₂) = Σ_{wt E = d} tr(E M₁ E M₂)`,

and Rains' Theorem 7 is `A(x, y) = B((x + 3 y)/2, (x − y)/2)`. Each Pauli string is a Weyl
operator times a phase (`Y = i X Z`), and the phases cancel in both enumerators, so this is the
case `D = 2` of `quantum_macwilliams`.

P. W. Shor and R. Laflamme, "Quantum analog of the MacWilliams identities for classical coding
theory", *Phys. Rev. Lett.* 78 (1997) 1600, arXiv:quant-ph/9610040, normalise the enumerators by
`tr O₁ tr O₂` and `tr(O₁ O₂)`, and write them as polynomials in one variable `z`. Their eq. (6),
`B(z) = (tr O₁ tr O₂ / (2ⁿ tr(O₁ O₂))) (1 + 3z)ⁿ A((1 − z)/(1 + 3z))`, is `shor_laflamme`.
-/

@[expose] public section

open Matrix Finset Complex
open scoped ComplexOrder

namespace QuantumMacWilliams

variable {n : ℕ}

/-! ### Pauli matrices as Weyl operators -/

/-- The Weyl label of each Pauli matrix: `I = X⁰Z⁰`, `X = X¹Z⁰`, `Y ∝ X¹Z¹`, `Z = X⁰Z¹`. -/
def pauliLabel : Fin 4 → ZMod 2 × ZMod 2 := ![(0, 0), (1, 0), (1, 1), (0, 1)]

/-- The phase: `Y = i X Z`, and the others have phase `1`. -/
def pauliPhase : Fin 4 → ℂ := ![1, 1, I, 1]

/-- The labels match the Pauli matrices with the Weyl labels one to one. -/
def pauliEquiv : Fin 4 ≃ ZMod 2 × ZMod 2 where
  toFun := pauliLabel
  invFun c := if c = (0, 0) then 0 else if c = (1, 0) then 1 else if c = (1, 1) then 2 else 3
  left_inv := by decide
  right_inv := by decide

lemma stdAddChar_one_two : (ZMod.stdAddChar (1 : ZMod 2) : ℂ) = -1 := by
  have h := ZMod.stdAddChar_coe (N := 2) 1
  push_cast at h
  rw [h]
  have : 2 * (Real.pi : ℂ) * I * 1 / 2 = Real.pi * I := by ring
  rw [this, Complex.exp_pi_mul_I]

lemma zmod_two_cases (u : ZMod 2) : u = 0 ∨ u = 1 := by
  fin_cases u
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma pauliSite_eq (k : Fin 4) (u v : ZMod 2) :
    pauliSite k u v = pauliPhase k * weylSite (pauliLabel k) u v := by
  have h0 : (ZMod.stdAddChar (0 : ZMod 2) : ℂ) = 1 := AddChar.map_zero_eq_one _
  rcases zmod_two_cases u with rfl | rfl <;> rcases zmod_two_cases v with rfl | rfl <;>
    fin_cases k <;> simp [pauliSite, pauliPhase, pauliLabel, weylSite, h0, stdAddChar_one_two] <;>
    decide

lemma star_pauliSite (k : Fin 4) (u v : ZMod 2) :
    star (pauliSite k v u) = pauliSite k u v := by
  rcases zmod_two_cases u with rfl | rfl <;> rcases zmod_two_cases v with rfl | rfl <;>
    fin_cases k <;> simp [pauliSite]

lemma pauliPhase_mul_star (k : Fin 4) : pauliPhase k * star (pauliPhase k) = 1 := by
  fin_cases k <;> simp [pauliPhase]

/-- A Pauli string is a phase times a Weyl operator. -/
lemma pauli_eq_smul (s : Fin n → Fin 4) :
    pauli s = (∏ i, pauliPhase (s i)) • weyl (pauliLabel ∘ s) := by
  ext u v
  simp only [pauli, weyl, Matrix.smul_apply, smul_eq_mul, Function.comp_apply, pauliSite_eq,
    Finset.prod_mul_distrib]

/-- Pauli strings are Hermitian. -/
lemma pauli_conjTranspose (s : Fin n → Fin 4) : (pauli s)ᴴ = pauli s := by
  ext u v
  simp only [Matrix.conjTranspose_apply, pauli, star_prod, star_pauliSite]

lemma pauliWeight_eq (s : Fin n → Fin 4) : pauliWeight s = weight (pauliLabel ∘ s) := by
  have h : ∀ k : Fin 4, pauliLabel k = 0 ↔ k = 0 := by decide
  simp only [pauliWeight, weight, Function.comp_apply, ne_eq, h]

lemma pauli_terms (s : Fin n → Fin 4) (M₁ M₂ : Matrix (Config 2 n) (Config 2 n) ℂ) :
    (pauli s * M₁).trace * (pauli s * M₂).trace =
      (weyl (pauliLabel ∘ s) * M₁).trace * ((weyl (pauliLabel ∘ s))ᴴ * M₂).trace ∧
    (pauli s * M₁ * pauli s * M₂).trace =
      (weyl (pauliLabel ∘ s) * M₁ * (weyl (pauliLabel ∘ s))ᴴ * M₂).trace := by
  set c := ∏ i, pauliPhase (s i)
  have hc : c * star c = 1 := by
    rw [star_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => pauliPhase_mul_star (s i)
  have hP : pauli s = c • weyl (pauliLabel ∘ s) := pauli_eq_smul s
  have hPh : pauli s = star c • (weyl (pauliLabel ∘ s))ᴴ := by
    rw [← pauli_conjTranspose, hP, Matrix.conjTranspose_smul]
  constructor
  · rw [show (pauli s * M₂).trace = ((pauli s)ᴴ * M₂).trace by rw [pauli_conjTranspose], hP,
      Matrix.conjTranspose_smul]
    simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    linear_combination ((weyl (pauliLabel ∘ s) * M₁).trace *
      ((weyl (pauliLabel ∘ s))ᴴ * M₂).trace) * hc
  · nth_rewrite 2 [hPh]
    rw [hP]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    rw [← mul_assoc, mul_comm (star c) c, hc, one_mul]

/-- The Pauli enumerators equal the Weyl ones with `D = 2`, coefficient by coefficient. -/
lemma pauliEnumA_eq (M₁ M₂ : Matrix (Config 2 n) (Config 2 n) ℂ) (d : ℕ) :
    pauliEnumA M₁ M₂ d = enumA M₁ M₂ d := by
  refine Finset.sum_equiv (Equiv.arrowCongr (Equiv.refl _) pauliEquiv) ?_ ?_
  · intro s
    simp [pauliWeight_eq, pauliEquiv, Equiv.arrowCongr, Function.comp_def]
  · intro s _
    exact (pauli_terms s M₁ M₂).1

lemma pauliEnumB_eq (M₁ M₂ : Matrix (Config 2 n) (Config 2 n) ℂ) (d : ℕ) :
    pauliEnumB M₁ M₂ d = enumB M₁ M₂ d := by
  refine Finset.sum_equiv (Equiv.arrowCongr (Equiv.refl _) pauliEquiv) ?_ ?_
  · intro s
    simp [pauliWeight_eq, pauliEquiv, Equiv.arrowCongr, Function.comp_def]
  · intro s _
    exact (pauli_terms s M₁ M₂).2

/-- The Pauli enumerator polynomials equal the Weyl ones with `D = 2`. -/
lemma pauliPolyA_eq (M₁ M₂ : Matrix (Config 2 n) (Config 2 n) ℂ) (x y : ℂ) :
    pauliPolyA M₁ M₂ x y = polyA M₁ M₂ x y := by
  simp only [pauliPolyA, polyA, pauliEnumA_eq]

lemma pauliPolyB_eq (M₁ M₂ : Matrix (Config 2 n) (Config 2 n) ℂ) (x y : ℂ) :
    pauliPolyB M₁ M₂ x y = polyB M₁ M₂ x y := by
  simp only [pauliPolyB, polyB, pauliEnumB_eq]

/-! ### The qubit identities -/

/-- **Rains, Theorem 7**: for any two operators on `n` qubits,
`A(x, y) = B((x + 3y)/2, (x − y)/2)`, with the Pauli enumerators. -/
theorem qubit_macwilliams (M₁ M₂ : Matrix (Config 2 n) (Config 2 n) ℂ) (x y : ℂ) :
    pauliPolyA M₁ M₂ x y = pauliPolyB M₁ M₂ ((x + 3 * y) / 2) ((x - y) / 2) := by
  rw [pauliPolyA_eq, pauliPolyB_eq, quantum_macwilliams]
  norm_num

/-- **Rains, Theorem 2.** For the orthogonal projector `P` onto an `n`-qubit code of dimension
`K = tr P`, `0 ≤ A_d(P, P) ≤ K B_d(P, P)` for every `d`, with the Pauli enumerators, in the order
of `ℂ`. -/
theorem pauliEnumA_nonneg_and_le (P : Matrix (Config 2 n) (Config 2 n) ℂ)
    (hP : IsStarProjection P) (d : ℕ) :
    0 ≤ pauliEnumA P P d ∧ pauliEnumA P P d ≤ P.trace * pauliEnumB P P d := by
  rw [pauliEnumA_eq, pauliEnumB_eq]
  exact enumA_nonneg_and_le P hP d

/-- The inverse qubit form: `2ⁿ B(x, y) = A(x + 3y, x − y)`. -/
theorem qubit_macwilliams_inverse (M₁ M₂ : Matrix (Config 2 n) (Config 2 n) ℂ) (x y : ℂ) :
    2 ^ n * pauliPolyB M₁ M₂ x y = pauliPolyA M₁ M₂ (x + 3 * y) (x - y) := by
  rw [pauliPolyA_eq, pauliPolyB_eq]
  have h := quantum_macwilliams_inverse (D := 2) M₁ M₂ x y
  norm_num at h
  exact h

/-- **Shor and Laflamme, eq. (6).** With `A(z) = Σ_d A_d z^d` and `B(z) = Σ_d B_d z^d` the
normalised enumerators, `B(z) = (tr O₁ tr O₂ / (2ⁿ tr(O₁ O₂))) (1 + 3z)ⁿ A((1 − z)/(1 + 3z))`,
wherever the normalisations are nonzero and `1 + 3z ≠ 0`. -/
theorem shor_laflamme (O₁ O₂ : Matrix (Config 2 n) (Config 2 n) ℂ)
    (h₁ : O₁.trace * O₂.trace ≠ 0) (h₂ : (O₁ * O₂).trace ≠ 0) (z : ℂ) (hz : 1 + 3 * z ≠ 0) :
    ∑ d ∈ Finset.range (n + 1), slB O₁ O₂ d * z ^ d =
      O₁.trace * O₂.trace / (2 ^ n * (O₁ * O₂).trace) * (1 + 3 * z) ^ n *
        ∑ d ∈ Finset.range (n + 1), slA O₁ O₂ d * ((1 - z) / (1 + 3 * z)) ^ d := by
  have hinv := qubit_macwilliams_inverse O₁ O₂ 1 z
  have hB : pauliPolyB O₁ O₂ 1 z = ∑ d ∈ Finset.range (n + 1), pauliEnumB O₁ O₂ d * z ^ d := by
    simp [pauliPolyB]
  have hA : pauliPolyA O₁ O₂ (1 + 3 * z) (1 - z) = (1 + 3 * z) ^ n *
      ∑ d ∈ Finset.range (n + 1), pauliEnumA O₁ O₂ d * ((1 - z) / (1 + 3 * z)) ^ d := by
    rw [pauliPolyA, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdn : d ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    rw [div_pow, ← pow_sub_mul_pow (1 + 3 * z) hdn]
    field_simp
  simp only [slA, slB, ← Finset.sum_div, div_mul_eq_mul_div]
  rw [hB, hA] at hinv
  have h2 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp
  rw [mul_assoc (O₁.trace * O₂.trace), mul_div_cancel_left₀ _ h₁]
  linear_combination hinv

end QuantumMacWilliams
