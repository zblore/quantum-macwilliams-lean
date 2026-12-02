/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.Complex.Order

/-!
# Definitions: Weyl errors and the quantum weight enumerators

The setting of E. M. Rains, "Quantum weight enumerators", *IEEE Trans. Inf. Theory* 44 (1998)
1388–1394, arXiv:quant-ph/9612015, Sections 1 and 3 (section and theorem numbers here are those
of the arXiv version, v1), with the Weyl operators `XᵃZᵇ` as the orthogonal error basis.

The system is `n` qudits of local dimension `D`. The computational basis is labelled by
`Fin n → ZMod D`, and operators are complex matrices indexed by it. An error is a tensor product
`E = X^{a₁}Z^{b₁} ⊗ ⋯ ⊗ X^{aₙ}Z^{bₙ}`, labelled by `e : Fin n → ZMod D × ZMod D` with
`e i = (aᵢ, bᵢ)`. Its weight is the number of sites where it is not the identity.

For any two operators `M₁`, `M₂`, the enumerators are

  `A_d(M₁, M₂) = Σ_{wt E = d} tr(E M₁) tr(E† M₂)`,  `B_d(M₁, M₂) = Σ_{wt E = d} tr(E M₁ E† M₂)`,

and the enumerator polynomials are `A(x, y) = Σ_d A_d x^{n-d} y^d`, likewise `B`.
-/

@[expose] public section

open Matrix

namespace QuantumMacWilliams

/-- The computational-basis labels of `n` qudits of dimension `D`. -/
abbrev Config (D n : ℕ) := Fin n → ZMod D

/-- An error label: `e i = (aᵢ, bᵢ)` stands for `X^{aᵢ} Z^{bᵢ}` on qudit `i`. -/
abbrev ErrorLabel (D n : ℕ) := Fin n → ZMod D × ZMod D

variable {D n : ℕ} [NeZero D]

/-- The one-qudit Weyl operator `XᵃZᵇ`, where `X|v⟩ = |v + 1⟩` and `Z|v⟩ = ω^v |v⟩` with
`ω = e^{2πi/D}` (`ZMod.stdAddChar`). Its `(u, v)` entry is `ω^{b v}` if `u = v + a`, else `0`. -/
noncomputable def weylSite (c : ZMod D × ZMod D) : Matrix (ZMod D) (ZMod D) ℂ :=
  fun u v => if u = v + c.1 then ZMod.stdAddChar (c.2 * v) else 0

/-- The `n`-qudit Weyl operator `X^{a₁}Z^{b₁} ⊗ ⋯ ⊗ X^{aₙ}Z^{bₙ}`. The entries of a tensor
product are the products of the entries of its factors. -/
noncomputable def weyl (e : ErrorLabel D n) : Matrix (Config D n) (Config D n) ℂ :=
  fun u v => ∏ i, weylSite (e i) (u i) (v i)

/-- The weight of an error: the number of qudits on which it is not the identity. -/
def weight (e : ErrorLabel D n) : ℕ := (Finset.univ.filter fun i => e i ≠ 0).card

/-- Rains' enumerator `A_d(M₁, M₂) = Σ_{wt E = d} tr(E M₁) tr(E† M₂)`. -/
noncomputable def enumA (M₁ M₂ : Matrix (Config D n) (Config D n) ℂ) (d : ℕ) : ℂ :=
  ∑ e ∈ Finset.univ.filter (fun e : ErrorLabel D n => weight e = d),
    (weyl e * M₁).trace * ((weyl e)ᴴ * M₂).trace

/-- Rains' enumerator `B_d(M₁, M₂) = Σ_{wt E = d} tr(E M₁ E† M₂)`. -/
noncomputable def enumB (M₁ M₂ : Matrix (Config D n) (Config D n) ℂ) (d : ℕ) : ℂ :=
  ∑ e ∈ Finset.univ.filter (fun e : ErrorLabel D n => weight e = d),
    (weyl e * M₁ * (weyl e)ᴴ * M₂).trace

/-- The enumerator polynomial `A(x, y) = Σ_{d = 0}^{n} A_d x^{n-d} y^d`, evaluated at `(x, y)`. -/
noncomputable def polyA (M₁ M₂ : Matrix (Config D n) (Config D n) ℂ) (x y : ℂ) : ℂ :=
  ∑ d ∈ Finset.range (n + 1), enumA M₁ M₂ d * x ^ (n - d) * y ^ d

/-- The enumerator polynomial `B(x, y) = Σ_{d = 0}^{n} B_d x^{n-d} y^d`, evaluated at `(x, y)`. -/
noncomputable def polyB (M₁ M₂ : Matrix (Config D n) (Config D n) ℂ) (x y : ℂ) : ℂ :=
  ∑ d ∈ Finset.range (n + 1), enumB M₁ M₂ d * x ^ (n - d) * y ^ d

/-! ### Qubits: Pauli strings and the normalisation of Shor and Laflamme -/

/-- The one-qubit Pauli matrices on the basis `{|0⟩, |1⟩}`, labelled `0 = I`, `1 = X`, `2 = Y`,
`3 = Z`: `X = [[0, 1], [1, 0]]`, `Y = [[0, −i], [i, 0]]`, `Z = [[1, 0], [0, −1]]`. -/
def pauliSite : Fin 4 → Matrix (ZMod 2) (ZMod 2) ℂ
  | 0 => fun u v => if u = v then 1 else 0
  | 1 => fun u v => if u = v then 0 else 1
  | 2 => fun u v => if u = v then 0 else if u = 0 then -Complex.I else Complex.I
  | 3 => fun u v => if u = v then (if u = 0 then 1 else -1) else 0

/-- The Pauli string `σ_{s₁} ⊗ ⋯ ⊗ σ_{sₙ}` on `n` qubits. -/
def pauli (s : Fin n → Fin 4) : Matrix (Config 2 n) (Config 2 n) ℂ :=
  fun u v => ∏ i, pauliSite (s i) (u i) (v i)

/-- The weight of a Pauli string: the number of qubits on which it is not `I`. -/
def pauliWeight (s : Fin n → Fin 4) : ℕ := (Finset.univ.filter fun i => s i ≠ 0).card

/-- Rains' `A_d(M₁, M₂) = Σ_{wt E = d} tr(E M₁) tr(E M₂)` over the Pauli strings. -/
noncomputable def pauliEnumA (M₁ M₂ : Matrix (Config 2 n) (Config 2 n) ℂ) (d : ℕ) : ℂ :=
  ∑ s ∈ Finset.univ.filter (fun s : Fin n → Fin 4 => pauliWeight s = d),
    (pauli s * M₁).trace * (pauli s * M₂).trace

/-- Rains' `B_d(M₁, M₂) = Σ_{wt E = d} tr(E M₁ E M₂)` over the Pauli strings. -/
noncomputable def pauliEnumB (M₁ M₂ : Matrix (Config 2 n) (Config 2 n) ℂ) (d : ℕ) : ℂ :=
  ∑ s ∈ Finset.univ.filter (fun s : Fin n → Fin 4 => pauliWeight s = d),
    (pauli s * M₁ * pauli s * M₂).trace

/-- `A(x, y) = Σ_d A_d x^{n-d} y^d` for the Pauli enumerators. -/
noncomputable def pauliPolyA (M₁ M₂ : Matrix (Config 2 n) (Config 2 n) ℂ) (x y : ℂ) : ℂ :=
  ∑ d ∈ Finset.range (n + 1), pauliEnumA M₁ M₂ d * x ^ (n - d) * y ^ d

/-- `B(x, y) = Σ_d B_d x^{n-d} y^d` for the Pauli enumerators. -/
noncomputable def pauliPolyB (M₁ M₂ : Matrix (Config 2 n) (Config 2 n) ℂ) (x y : ℂ) : ℂ :=
  ∑ d ∈ Finset.range (n + 1), pauliEnumB M₁ M₂ d * x ^ (n - d) * y ^ d

/-- Shor and Laflamme's normalised enumerator `A_d = (tr O₁ tr O₂)⁻¹ Σ_{wt E = d} tr(E O₁) tr(E O₂)`
(their eq. (3); Pauli strings are Hermitian, so `E† = E`). -/
noncomputable def slA (O₁ O₂ : Matrix (Config 2 n) (Config 2 n) ℂ) (d : ℕ) : ℂ :=
  pauliEnumA O₁ O₂ d / (O₁.trace * O₂.trace)

/-- Shor and Laflamme's normalised enumerator `B_d = (tr O₁O₂)⁻¹ Σ_{wt E = d} tr(E O₁ E O₂)`
(their eq. (4)). -/
noncomputable def slB (O₁ O₂ : Matrix (Config 2 n) (Config 2 n) ℂ) (d : ℕ) : ℂ :=
  pauliEnumB O₁ O₂ d / (O₁ * O₂).trace

end QuantumMacWilliams
