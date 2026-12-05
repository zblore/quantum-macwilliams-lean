# The quantum MacWilliams identity, in Lean

A Lean 4 proof of the quantum MacWilliams identity of Shor–Laflamme and Rains, for qudits of any local dimension.

Take `n` qudits of local dimension `D ≥ 1`, and use the `D²ⁿ` Weyl operators `E = X^{a₁}Z^{b₁} ⊗ ⋯ ⊗ X^{aₙ}Z^{bₙ}` as the errors. The weight of `E` is the number of qudits where it isn't the identity. For any two operators `M₁` and `M₂`, Rains' weight enumerators are

  A_d = Σ_{wt E = d} tr(E M₁) tr(E† M₂),  B_d = Σ_{wt E = d} tr(E M₁ E† M₂),

with A(x, y) = Σ_d A_d x^{n−d} y^d and likewise B(x, y). The proof gives:

- **`quantum_macwilliams`** (Rains, Theorem 18): A(x, y) = B((x + (D² − 1)y)/D, (x − y)/D), for all complex x and y.
- **`quantum_macwilliams_inverse`**: Dⁿ B(x, y) = A(x + (D² − 1)y, x − y).
- **`enumA_nonneg_and_le`** (Rains, Theorem 16, summed over the supports of each weight d): for the orthogonal projector P onto a code of dimension K = tr P, 0 ≤ A_d(P, P) ≤ K B_d(P, P) for every d. The order is Mathlib's order on ℂ, so this also says that A_d(P, P) and K B_d(P, P) are real. Rains' further clause, A_S = B_S when K = 1, is not formalised.
- **`qubit_macwilliams`** (Rains, Theorem 7): for qubits with the 4ⁿ Pauli strings, A(x, y) = B((x + 3y)/2, (x − y)/2). The Pauli strings are Hermitian, so here A_d = Σ tr(E M₁) tr(E M₂) and B_d = Σ tr(E M₁ E M₂).
- **`pauliEnumA_nonneg_and_le`** (Rains, Theorem 2): the same inequality for qubits, with the Pauli enumerators.
- **`qubit_macwilliams_inverse`**: 2ⁿ B(x, y) = A(x + 3y, x − y), for the Pauli enumerators.
- **`shor_laflamme`** (Shor–Laflamme, eq. (6)): with their normalised enumerators A_d / (tr O₁ tr O₂) and B_d / tr(O₁O₂), written as polynomials A(z) and B(z), B(z) = (tr O₁ tr O₂ / (2ⁿ tr(O₁O₂))) (1 + 3z)ⁿ A((1 − z)/(1 + 3z)), when the normalisations are nonzero and 1 + 3z ≠ 0.

Shor and Laflamme proved the qubit identity in 1997, and Rains gave the general form in 1998. The theorems are classical and I claim no priority.

## Sources

- P. W. Shor and R. Laflamme, "Quantum analog of the MacWilliams identities for classical coding theory", *Phys. Rev. Lett.* 78 (1997) 1600–1602, [doi:10.1103/PhysRevLett.78.1600](https://doi.org/10.1103/PhysRevLett.78.1600), [arXiv:quant-ph/9610040](https://arxiv.org/abs/quant-ph/9610040).
- E. M. Rains, "Quantum weight enumerators", *IEEE Trans. Inf. Theory* 44 (1998) 1388–1394, [doi:10.1109/18.681316](https://doi.org/10.1109/18.681316), [arXiv:quant-ph/9612015](https://arxiv.org/abs/quant-ph/9612015).

I read both from their arXiv sources, and the section and theorem numbers here are those of the arXiv version of Rains' paper (v1): the qubit A and B are defined in its Section 1, the general ones (for any local dimension) in Section 3, and Theorems 16 to 18 are in Section 3. Two notes:

- Rains states Theorem 18 for the enumerators "associated with a quantum code", but his proof uses nothing about the code. Theorem 7 is stated for any two operators, and so is the Lean statement here.
- The worked two-qubit example in Shor and Laflamme has misprints: α₁₁, printed −2·2ⁿ, should be +2·2ⁿ, and α₁₂, printed 2ⁿ, should be −2·2ⁿ (their eqs. (11)–(13) and the general formula, eq. (14), are right); and the prefactor of their eq. (9) doesn't match the 2ⁿ of eq. (14). In their five-qubit example, "k = 2" should be k = 1 (one encoded qubit, tr P = 2), which is what their factors 1/16 and 1/8 use. None of this affects their eq. (6), which is what `shor_laflamme` states.

## Other formal work

I know of no other formal proof of the general identity, in Lean or another proof assistant. The nearest work I found:

- [`cmbant/reasoner`](https://github.com/cmbant/reasoner/blob/020507b001985215722e5e07d90582ff61398248/FormalResearch/NQubit/Shadow/Basic.lean) (4 Nov 2026) proves Rains' shadow inequality for an n-qubit pure state (`shadow_nonneg`), and [purity identities for its reduced states](https://github.com/cmbant/reasoner/blob/020507b001985215722e5e07d90582ff61398248/FormalResearch/NQubit/Reduced/Purity.lean) (`cutPuritySum_eq`, `cutPuritySum_compl`). Together those two amount to the identity for one pure n-qubit state, where B equals A, though it isn't stated there in that form. Its weight-enumerator results have no B enumerator, and none is about arbitrary pairs of operators, codes or qudits.
- [`FawadHa1der/theorem-atlas`](https://github.com/FawadHa1der/theorem-atlas/blob/4583781fb432261a98c4b88e688ce0c6746e649f/CommonGround/Verification/TheoremAtlasQuantumStabilizerLaflammeFiveQubitSingletonNoCloningAndMacWilliamsBridge.lean) (15 Nov 2026) checks the identity for particular codes, such as the five-qubit code.
- [`facebookresearch/atlas-lean`](https://github.com/facebookresearch/atlas-lean/blob/878c1b68c6166ab36fbb0f9fd84236d3b2c1f19d/blueprint/roadmap/QuantumInformation/quantum-error-correction/bounds-on-quantum-codes/quantum-macwilliams-identity.md) lists the Shor–Laflamme identity as a planned page of its roadmap, with no Lean proof linked at that commit (4 Dec 2026).
- The classical MacWilliams identity is in Lean in [TauCeti](https://github.com/TauCetiProject/TauCeti/blob/15a322d8e1ac9657578c0abc731ce496cae099d1/TauCeti/InformationTheory/Coding/MacWilliams/Basic.lean) (`Submodule.natCard_mul_weightEnumerator_euclideanDual`) and in [qatlib](https://github.com/quantum-atlas-ai/qatlib/blob/93adf0b6c772cbd59b1197a7b3b9135548edb82f/Qatlib/Papers/PottsPartEval07/ExactRecovery/MacWilliams.lean) (`macWilliams_weightEnum`). The quantum identity doesn't follow from it directly.

I haven't compiled any of these. This proof is independent of all of them.

## The proof

No partial traces are needed. Weight each error by w(E) = x^{n − wt E} y^{wt E}, a product over the qudits of x (where E is the identity) or y (where it isn't).

1. **One qudit** (`sum_site_kernel`, `QuantumMacWilliams/Identity.lean`). The Weyl operators form a complete basis: Σ_{a,b} (XᵃZᵇ)_{uv} conj((XᵃZᵇ)_{qp}) = D δ_{uq} δ_{vp}, a character sum over ZMod D. So Σ_{a,b} w (XᵃZᵇ)_{uv} conj((XᵃZᵇ)_{qp}) = (x − y) δ_{uv} δ_{qp} + D y δ_{uq} δ_{vp}.
2. **All qudits** (`sum_kernel`). The sum over all errors factorises over the qudits, so the n-qudit kernel is the product of the one-qudit kernels.
3. **Contract** (`polyA_eq_contraction`, `polyB_eq_contraction`). Expanding the traces gives A(x, y) = G(x − y, Dy) and B(x, y) = G(Dy, x − y) for one and the same contraction G(α, β). The substitution in the theorem turns (Dy', x' − y') into (x − y, Dy). G is homogeneous of degree n, which gives the inverse form.
4. **The code inequality** (`QuantumMacWilliams/Bounds.lean`; the qubit form, `pauliEnumA_nonneg_and_le`, is in `Pauli.lean`). This is the Cauchy–Schwarz argument of Shor and Laflamme, error by error. With R = P E† P, tr(E† P) is the conjugate of tr(E P) and equals tr(P† R), tr(E P E† P) = tr(R† R), and tr P = tr(P† P), so |tr(E P)|² ≤ tr P · tr(E P E† P). It uses nothing about the Weyl operators.
5. **Qubits** (`QuantumMacWilliams/Pauli.lean`). Each Pauli string is a Weyl operator times a phase (Y = iXZ), and the phases cancel in both enumerators, so the Pauli enumerators equal the Weyl ones with D = 2, coefficient by coefficient. So the qubit results are the case D = 2, and eq. (6) of Shor and Laflamme follows from the inverse form by algebra.

`checks/numerical_check.py` is a separate floating-point check of the same identities, on random operators for D = 2 to 5. It also checks numerically that Rains' basis-free enumerators, by partial traces, agree with the sums over errors used here, through his Theorems 4 and 15; that agreement isn't proved in Lean. The script isn't part of the proof.

## Files

- `Challenge.lean` states the seven theorems, ending in `sorry`. It imports only Mathlib, and a plain `lake build` prints its seven `sorry` warnings, as expected.
- `QuantumMacWilliams/Defs.lean`: the definitions, as in `Challenge.lean`, with the same imports.
- `QuantumMacWilliams/Identity.lean`: `quantum_macwilliams` and `quantum_macwilliams_inverse`.
- `QuantumMacWilliams/Bounds.lean`: `enumA_nonneg_and_le`.
- `QuantumMacWilliams/Pauli.lean`: `qubit_macwilliams`, `pauliEnumA_nonneg_and_le`, `qubit_macwilliams_inverse` and `shor_laflamme`. `Solution.lean` re-exports all seven.
- `audit/Axioms.lean` checks that each theorem uses only `propext`, `Classical.choice` and `Quot.sound`. `audit/Control.lean` checks the definitions directly: the label-0 error is the identity, A₀ = tr M₁ tr M₂ and B₀ = tr(M₁M₂), for D = 2 the Weyl labels give X and Z, with Y = iXZ, an error on one qudit has weight 1, and for every D each Weyl operator is unitary. It also shows that the hypotheses of the code inequalities and of `shor_laflamme` can be met (P = 1; O₁ = O₂ = 1, z = 0).
- `comparator.json` configures Lean's comparator, which checks that `Solution` proves exactly the statements of `Challenge`; `scripts/verify-comparator.sh` runs it, and `.github/workflows/` holds CI and the Palomar preflight.
- `checks/numerical_check.py`: the floating-point check above.

## Building

Lean `v4.35.0-rc3` and Mathlib `5e0c4e5239cb0a2d86d68a884bf52cfd963fce22`.

```
lake exe cache get
lake build
lake env lean audit/Axioms.lean
lake env lean audit/Control.lean
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
python3 scripts/validate-schema.py v0.4.schema.json
```

`validate-formalization.rb` comes from Palomar's template and checks only the version, the licence, the description and leftover template values. `validate-schema.py` checks `formalization.yaml` against the full published schema, [`v0.4.schema.json`](https://github.com/mathlib-initiative/formalization.yaml/blob/99c678e569c7c4c0772db297c5ddd5e4c9b6322e/schema/v0.4.schema.json), which you download first; it needs `jsonschema` and `PyYAML`. CI runs both.

## How it was made

I drafted the Lean with Claude Code; see `formalization.yaml`.

## Licence

Apache 2.0.
