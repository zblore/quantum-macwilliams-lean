/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import QuantumMacWilliams.Defs

/-!
# The quantum MacWilliams identity

Rains, Theorem 18: `A(x, y) = B((x + (D² − 1) y) / D, (x − y) / D)`, for any two operators.

The proof needs no partial traces. Weight each error by `w(E) = x^{n - wt E} y^{wt E}`, a product
over the qudits of `x` (identity there) or `y` (not). Then

1. **One qudit.** Completeness of the Weyl basis, a character sum over `ZMod D`, gives
   `Σ_{a,b} w (XᵃZᵇ)_{uv} conj (XᵃZᵇ)_{qp} = (x − y) δ_{uv} δ_{qp} + D y δ_{uq} δ_{vp}`.
2. **All qudits.** The sum over errors factorises over the qudits, so the kernel
   `Σ_E w(E) E_{uv} conj E_{qp}` is the product of the one-qudit kernels.
3. **Contract.** Expanding the traces, `A(x, y) = G(x − y, D y)` and `B(x, y) = G(D y, x − y)` for
   one and the same contraction `G(α, β)`. The substitution of the theorem turns
   `(D y', x' − y')` into `(x − y, D y)`.

`G` is homogeneous of degree `n`, which also gives the inverse form
`Dⁿ B(x, y) = A(x + (D² − 1) y, x − y)`.
-/

@[expose] public section

open Matrix Finset

namespace QuantumMacWilliams

variable {D n : ℕ} [NeZero D]

/-- The Kronecker delta, as a complex number. -/
def kron {α : Type*} [DecidableEq α] (a b : α) : ℂ := if a = b then 1 else 0

lemma kron_comm {α : Type*} [DecidableEq α] (a b : α) : kron a b = kron b a := by
  simp only [kron, eq_comm]

/-! ### Step 1: one qudit -/

lemma weylSite_zero (u v : ZMod D) : weylSite (0 : ZMod D × ZMod D) u v = kron u v := by
  simp [weylSite, kron]

/-- Completeness of the one-qudit Weyl basis:
`Σ_{a,b} (XᵃZᵇ)_{uv} conj (XᵃZᵇ)_{qp} = D δ_{uq} δ_{vp}`. -/
lemma sum_weylSite_mul_star (u v q p : ZMod D) :
    ∑ c : ZMod D × ZMod D, weylSite c u v * star (weylSite c q p) =
      D * (kron u q * kron v p) := by
  have hstar : ∀ t : ZMod D, star (ZMod.stdAddChar t) = ZMod.stdAddChar (-t) := by
    intro t
    rw [AddChar.map_neg_eq_conj]
    rfl
  have hterm : ∀ a b : ZMod D,
      weylSite (a, b) u v * star (weylSite (a, b) q p) =
        if a = u - v then
          (if q = p + a then ZMod.stdAddChar (b * (v - p)) else 0) else 0 := by
    intro a b
    simp only [weylSite]
    by_cases ha : a = u - v
    · subst ha
      have hu : u = v + (u - v) := by ring
      rw [ite_eq_left_of_eq_true _ _ (eq_true hu), ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      by_cases hq : q = p + (u - v)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hq), ite_eq_left_of_eq_true _ _ (eq_true hq), hstar, ← AddChar.map_add_eq_mul]
        congr 1
        ring
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hq), ite_eq_right_of_eq_false _ _ (eq_false hq), star_zero, mul_zero]
    · have hu : ¬ u = v + a := by
        intro h
        exact ha (by rw [h]; ring)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hu), ite_eq_right_of_eq_false _ _ (eq_false ha), zero_mul]
  rw [Fintype.sum_prod_type]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_ite_eq' Finset.univ (u - v), Finset.mem_univ, ite_true]
  by_cases hq : q = p + (u - v)
  · simp_rw [ite_eq_left_of_eq_true _ _ (eq_true hq)]
    have hsum := AddChar.sum_mulShift (ψ := (ZMod.stdAddChar : AddChar (ZMod D) ℂ))
      (v - p) (ZMod.isPrimitive_stdAddChar D)
    rw [hsum, ZMod.card]
    by_cases hv : v = p
    · subst hv
      have huq : u = q := by rw [hq]; ring
      simp [kron, huq]
    · have hvp : v - p ≠ 0 := sub_ne_zero.mpr hv
      simp [kron, hvp, hv]
  · simp_rw [ite_eq_right_of_eq_false _ _ (eq_false hq), Finset.sum_const_zero]
    by_cases hv : v = p
    · subst hv
      have huq : u ≠ q := by
        intro h
        exact hq (by rw [h]; ring)
      simp [kron, huq]
    · simp [kron, hv]

/-- The one-qudit kernel. -/
lemma sum_site_kernel (x y : ℂ) (u v q p : ZMod D) :
    ∑ c : ZMod D × ZMod D,
        (if c = 0 then x else y) * (weylSite c u v * star (weylSite c q p)) =
      (x - y) * (kron u v * kron q p) + D * y * (kron u q * kron v p) := by
  have hsplit : ∀ c : ZMod D × ZMod D,
      (if c = 0 then x else y) * (weylSite c u v * star (weylSite c q p)) =
        y * (weylSite c u v * star (weylSite c q p)) +
          (if c = 0 then (x - y) * (weylSite c u v * star (weylSite c q p)) else 0) := by
    intro c
    split_ifs <;> ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_weylSite_mul_star,
    Finset.sum_ite_eq' Finset.univ (0 : ZMod D × ZMod D)]
  simp only [Finset.mem_univ, ite_true, weylSite_zero]
  have hk : star (kron q p) = kron q p := by
    unfold kron
    split_ifs <;> simp
  rw [hk]
  ring

/-! ### Step 2: all qudits -/

omit [NeZero D] in
/-- `x^{n - wt e} y^{wt e}` is the product over the qudits of `x` or `y`. -/
lemma prod_weight (x y : ℂ) (e : ErrorLabel D n) :
    ∏ i, (if e i = 0 then x else y) = x ^ (n - weight e) * y ^ weight e := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hcard := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (fun i => e i = 0)
  simp only [Finset.card_univ, Fintype.card_fin] at hcard
  have hw : weight e = (Finset.univ.filter fun i => ¬ e i = 0).card := rfl
  rw [hw]
  congr 2
  omega

/-- The `n`-qudit kernel: `Σ_E x^{n - wt E} y^{wt E} E_{uv} conj E_{qp}` is the product of the
one-qudit kernels. -/
lemma sum_kernel (x y : ℂ) (u v q p : Config D n) :
    ∑ e : ErrorLabel D n, x ^ (n - weight e) * y ^ weight e * (weyl e u v * star (weyl e q p)) =
      ∏ i, ((x - y) * (kron (u i) (v i) * kron (q i) (p i)) +
        D * y * (kron (u i) (q i) * kron (v i) (p i))) := by
  have hterm : ∀ e : ErrorLabel D n,
      x ^ (n - weight e) * y ^ weight e * (weyl e u v * star (weyl e q p)) =
        ∏ i, ((if e i = 0 then x else y) *
          (weylSite (e i) (u i) (v i) * star (weylSite (e i) (q i) (p i)))) := by
    intro e
    rw [← prod_weight, weyl, weyl, star_prod, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun i c => (if c = 0 then x else y) *
    (weylSite c (u i) (v i) * star (weylSite c (q i) (p i))))]
  simp_rw [sum_site_kernel]

/-! ### Step 3: contract -/

/-- The contraction `G(α, β) = Σ_{u,p,v,q} Πᵢ (α δ_{uv} δ_{qp} + β δ_{uq} δ_{vp}) (M₁)_{vu} (M₂)_{qp}`,
with the deltas taken qudit by qudit. -/
noncomputable def contraction (M₁ M₂ : Matrix (Config D n) (Config D n) ℂ) (α β : ℂ) : ℂ :=
  ∑ u, ∑ p, ∑ v, ∑ q, (∏ i, (α * (kron (u i) (v i) * kron (q i) (p i)) +
    β * (kron (u i) (q i) * kron (v i) (p i)))) * (M₁ v u * M₂ q p)

/-- The polynomial `A(x, y)` as a sum over all errors. -/
lemma polyA_eq_sum (M₁ M₂ : Matrix (Config D n) (Config D n) ℂ) (x y : ℂ) :
    polyA M₁ M₂ x y = ∑ e : ErrorLabel D n, x ^ (n - weight e) * y ^ weight e *
      ((weyl e * M₁).trace * ((weyl e)ᴴ * M₂).trace) := by
  have hmaps : ∀ e ∈ (Finset.univ : Finset (ErrorLabel D n)), weight e ∈ Finset.range (n + 1) := by
    intro e _
    rw [Finset.mem_range, Nat.lt_succ_iff]
    calc weight e ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
      _ = n := by simp
  rw [polyA, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [enumA, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [(Finset.mem_filter.mp he).2]
  ring

/-- The polynomial `B(x, y)` as a sum over all errors. -/
lemma polyB_eq_sum (M₁ M₂ : Matrix (Config D n) (Config D n) ℂ) (x y : ℂ) :
    polyB M₁ M₂ x y = ∑ e : ErrorLabel D n, x ^ (n - weight e) * y ^ weight e *
      (weyl e * M₁ * (weyl e)ᴴ * M₂).trace := by
  have hmaps : ∀ e ∈ (Finset.univ : Finset (ErrorLabel D n)), weight e ∈ Finset.range (n + 1) := by
    intro e _
    rw [Finset.mem_range, Nat.lt_succ_iff]
    calc weight e ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
      _ = n := by simp
  rw [polyB, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [enumB, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [(Finset.mem_filter.mp he).2]
  ring

lemma polyA_eq_contraction (M₁ M₂ : Matrix (Config D n) (Config D n) ℂ) (x y : ℂ) :
    polyA M₁ M₂ x y = contraction M₁ M₂ (x - y) (D * y) := by
  rw [polyA_eq_sum]
  have hexp : ∀ e : ErrorLabel D n,
      (weyl e * M₁).trace * ((weyl e)ᴴ * M₂).trace =
        ∑ u, ∑ p, ∑ v, ∑ q, (weyl e u v * star (weyl e q p)) * (M₁ v u * M₂ q p) := by
    intro e
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun p _ =>
      Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun q _ => ?_
    ring
  simp_rw [hexp, Finset.mul_sum]
  rw [contraction, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← sum_kernel, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

lemma polyB_eq_contraction (M₁ M₂ : Matrix (Config D n) (Config D n) ℂ) (x y : ℂ) :
    polyB M₁ M₂ x y = contraction M₁ M₂ (D * y) (x - y) := by
  rw [polyB_eq_sum]
  have hexp : ∀ e : ErrorLabel D n,
      (weyl e * M₁ * (weyl e)ᴴ * M₂).trace =
        ∑ p, ∑ q, ∑ u, ∑ v, (weyl e p v * star (weyl e q u)) * (M₁ v u * M₂ q p) := by
    intro e
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    ring
  simp_rw [hexp, Finset.mul_sum]
  -- move the sum over errors innermost
  rw [Finset.sum_comm]
  have hin : ∀ p : Config D n,
      ∑ e : ErrorLabel D n, ∑ q, ∑ u, ∑ v, x ^ (n - weight e) * y ^ weight e *
          ((weyl e p v * star (weyl e q u)) * (M₁ v u * M₂ q p)) =
        ∑ q, ∑ u, ∑ v, (∏ i, ((x - y) * (kron (p i) (v i) * kron (q i) (u i)) +
          D * y * (kron (p i) (q i) * kron (v i) (u i)))) * (M₁ v u * M₂ q p) := by
    intro p
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← sum_kernel, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    ring
  simp_rw [hin]
  -- reorder `Σ_p Σ_q Σ_u Σ_v` as `Σ_u Σ_p Σ_v Σ_q`
  rw [contraction]
  calc _ = ∑ p : Config D n, ∑ u : Config D n, ∑ v : Config D n, ∑ q : Config D n,
        (∏ i, ((x - y) * (kron (p i) (v i) * kron (q i) (u i)) +
          D * y * (kron (p i) (q i) * kron (v i) (u i)))) * (M₁ v u * M₂ q p) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun p _ =>
          Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun q _ => ?_
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [kron_comm (p i) (v i), kron_comm (q i) (u i), kron_comm (p i) (q i),
          kron_comm (v i) (u i)]
        ring

/-- **The quantum MacWilliams identity** (Rains, Theorem 18), for any two operators on `n`
qudits of local dimension `D`: `A(x, y) = B((x + (D² − 1) y) / D, (x − y) / D)`. -/
theorem quantum_macwilliams (M₁ M₂ : Matrix (Config D n) (Config D n) ℂ) (x y : ℂ) :
    polyA M₁ M₂ x y = polyB M₁ M₂ ((x + ((D : ℂ) ^ 2 - 1) * y) / D) ((x - y) / D) := by
  have hD : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D)
  rw [polyA_eq_contraction, polyB_eq_contraction]
  congr 1
  · field_simp
  · field_simp
    ring

/-- The contraction is homogeneous of degree `n`. -/
lemma contraction_smul (M₁ M₂ : Matrix (Config D n) (Config D n) ℂ) (c α β : ℂ) :
    contraction M₁ M₂ (c * α) (c * β) = c ^ n * contraction M₁ M₂ α β := by
  simp only [contraction, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun p _ =>
    Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun q _ => ?_
  have h : ∏ i : Fin n, (c * α * (kron (u i) (v i) * kron (q i) (p i)) +
      c * β * (kron (u i) (q i) * kron (v i) (p i))) =
      c ^ n * ∏ i : Fin n, (α * (kron (u i) (v i) * kron (q i) (p i)) +
        β * (kron (u i) (q i) * kron (v i) (p i))) := by
    have hc : c ^ n = ∏ _i : Fin n, c := by simp
    rw [hc, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by ring
  rw [h]
  ring

/-- **The inverse form**: `Dⁿ B(x, y) = A(x + (D² − 1) y, x − y)`. -/
theorem quantum_macwilliams_inverse (M₁ M₂ : Matrix (Config D n) (Config D n) ℂ) (x y : ℂ) :
    (D : ℂ) ^ n * polyB M₁ M₂ x y = polyA M₁ M₂ (x + ((D : ℂ) ^ 2 - 1) * y) (x - y) := by
  rw [polyA_eq_contraction, polyB_eq_contraction, ← contraction_smul]
  congr 1
  ring

end QuantumMacWilliams
