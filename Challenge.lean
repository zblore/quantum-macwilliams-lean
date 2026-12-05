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
# The quantum MacWilliams identity: the statements

E. M. Rains, "Quantum weight enumerators", *IEEE Trans. Inf. Theory* 44 (1998) 1388–1394,
arXiv:quant-ph/9612015 (theorem numbers of the arXiv version, v1), and P. W. Shor and
R. Laflamme, "Quantum analog of the MacWilliams identities for classical coding theory",
*Phys. Rev. Lett.* 78 (1997) 1600–1602, arXiv:quant-ph/9610040.

The system is `n` qudits of local dimension `D`, with basis labels `Fin n → ZMod D`. The errors
are the `D²ⁿ` Weyl operators `E = X^{a₁}Z^{b₁} ⊗ ⋯ ⊗ X^{aₙ}Z^{bₙ}`; the weight of `E` is the
number of qudits where it is not the identity. For any two operators `M₁`, `M₂` (complex
matrices), Rains' enumerators are

  `A_d = Σ_{wt E = d} tr(E M₁) tr(E† M₂)`,  `B_d = Σ_{wt E = d} tr(E M₁ E† M₂)`,

with `A(x, y) = Σ_d A_d x^{n-d} y^d` and likewise `B(x, y)`. The statements:

* `quantum_macwilliams` (Rains, Theorem 18): `A(x, y) = B((x + (D² − 1) y)/D, (x − y)/D)` for
  all complex `x`, `y`;
* `quantum_macwilliams_inverse`: `Dⁿ B(x, y) = A(x + (D² − 1) y, x − y)`;
* `enumA_nonneg_and_le` (Rains, Theorem 16, summed over the supports of weight `d`): for the
  orthogonal projector `P` onto a code of dimension `K = tr P`, `0 ≤ A_d(P, P) ≤ K B_d(P, P)`
  for every `d`. The order is Mathlib's `ComplexOrder`, so this also says that `A_d(P, P)` and
  `K B_d(P, P)` are real;
* `qubit_macwilliams` (Rains, Theorem 7): for qubits with the `4ⁿ` Pauli strings, which are
  Hermitian, `A_d = Σ tr(E M₁) tr(E M₂)`, `B_d = Σ tr(E M₁ E M₂)`, and
  `A(x, y) = B((x + 3y)/2, (x − y)/2)`;
* `pauliEnumA_nonneg_and_le` (Rains, Theorem 2): the same inequality for qubits, with the Pauli
  enumerators;
* `qubit_macwilliams_inverse`: `2ⁿ B(x, y) = A(x + 3y, x − y)` for the Pauli enumerators;
* `shor_laflamme` (Shor–Laflamme, eq. (6)): with their normalised enumerators
  `A_d / (tr O₁ tr O₂)` and `B_d / tr(O₁ O₂)` as polynomials `A(z)`, `B(z)` in one variable,
  `B(z) = (tr O₁ tr O₂ / (2ⁿ tr(O₁ O₂))) (1 + 3z)ⁿ A((1 − z)/(1 + 3z))` when the normalisations
  are nonzero and `1 + 3z ≠ 0`.

The definitions are those of `QuantumMacWilliams/Defs.lean`, verbatim.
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

open Matrix
open scoped ComplexOrder

namespace QuantumMacWilliams

variable {D n : ℕ} [NeZero D]

/-- **The quantum MacWilliams identity** (Rains, Theorem 18), for any two operators on `n`
qudits of local dimension `D`: `A(x, y) = B((x + (D² − 1) y) / D, (x − y) / D)`. -/
theorem quantum_macwilliams (M₁ M₂ : Matrix (Config D n) (Config D n) ℂ) (x y : ℂ) :
    polyA M₁ M₂ x y = polyB M₁ M₂ ((x + ((D : ℂ) ^ 2 - 1) * y) / D) ((x - y) / D) := by
  sorry

/-- **The inverse form**: `Dⁿ B(x, y) = A(x + (D² − 1) y, x − y)`. -/
theorem quantum_macwilliams_inverse (M₁ M₂ : Matrix (Config D n) (Config D n) ℂ) (x y : ℂ) :
    (D : ℂ) ^ n * polyB M₁ M₂ x y = polyA M₁ M₂ (x + ((D : ℂ) ^ 2 - 1) * y) (x - y) := by
  sorry

/-- **Rains, Theorem 16**, summed over the supports of weight `d`. For the orthogonal projector
`P` onto a quantum code of dimension `K = tr P`, `0 ≤ A_d(P, P) ≤ K B_d(P, P)` for every `d`,
in the order of `ℂ`. -/
theorem enumA_nonneg_and_le (P : Matrix (Config D n) (Config D n) ℂ) (hP : IsStarProjection P)
    (d : ℕ) : 0 ≤ enumA P P d ∧ enumA P P d ≤ P.trace * enumB P P d := by
  sorry

/-- **Rains, Theorem 7**: for any two operators on `n` qubits,
`A(x, y) = B((x + 3y)/2, (x − y)/2)`, with the Pauli enumerators. -/
theorem qubit_macwilliams (M₁ M₂ : Matrix (Config 2 n) (Config 2 n) ℂ) (x y : ℂ) :
    pauliPolyA M₁ M₂ x y = pauliPolyB M₁ M₂ ((x + 3 * y) / 2) ((x - y) / 2) := by
  sorry

/-- **Rains, Theorem 2.** For the orthogonal projector `P` onto an `n`-qubit code of dimension
`K = tr P`, `0 ≤ A_d(P, P) ≤ K B_d(P, P)` for every `d`, with the Pauli enumerators, in the order
of `ℂ`. -/
theorem pauliEnumA_nonneg_and_le (P : Matrix (Config 2 n) (Config 2 n) ℂ)
    (hP : IsStarProjection P) (d : ℕ) :
    0 ≤ pauliEnumA P P d ∧ pauliEnumA P P d ≤ P.trace * pauliEnumB P P d := by
  sorry

/-- The inverse qubit form: `2ⁿ B(x, y) = A(x + 3y, x − y)`. -/
theorem qubit_macwilliams_inverse (M₁ M₂ : Matrix (Config 2 n) (Config 2 n) ℂ) (x y : ℂ) :
    2 ^ n * pauliPolyB M₁ M₂ x y = pauliPolyA M₁ M₂ (x + 3 * y) (x - y) := by
  sorry

/-- **Shor and Laflamme, eq. (6).** With `A(z) = Σ_d A_d z^d` and `B(z) = Σ_d B_d z^d` the
normalised enumerators, `B(z) = (tr O₁ tr O₂ / (2ⁿ tr(O₁ O₂))) (1 + 3z)ⁿ A((1 − z)/(1 + 3z))`,
wherever the normalisations are nonzero and `1 + 3z ≠ 0`. -/
theorem shor_laflamme (O₁ O₂ : Matrix (Config 2 n) (Config 2 n) ℂ)
    (h₁ : O₁.trace * O₂.trace ≠ 0) (h₂ : (O₁ * O₂).trace ≠ 0) (z : ℂ) (hz : 1 + 3 * z ≠ 0) :
    ∑ d ∈ Finset.range (n + 1), slB O₁ O₂ d * z ^ d =
      O₁.trace * O₂.trace / (2 ^ n * (O₁ * O₂).trace) * (1 + 3 * z) ^ n *
        ∑ d ∈ Finset.range (n + 1), slA O₁ O₂ d * ((1 - z) / (1 + 3 * z)) ^ d := by
  sorry

end QuantumMacWilliams
