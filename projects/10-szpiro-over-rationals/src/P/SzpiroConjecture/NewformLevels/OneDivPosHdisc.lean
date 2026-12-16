module
public import P.SzpiroConjecture.NewformLevels.ComputableMaxCondition

@[expose] public section

namespace Corollaries

open Real WeierstrassCurve

section Abstract

variable {G : Type*} [AddCommGroup G] (H : G → ℝ)

private lemma addIdentity_475
    (hH : ∀ x y, H (x + y) + H (x - y) = 2 * H x + 2 * H y) (x y z : G) :
    H (x + y + z) + H x + H y + H z = H (x + y) + H (y + z) + H (x + z) := by
  have hA := hH (x + y) z
  have hC := hH x (y - z)
  have hD := hH (x + z) y
  have hE := hH y z
  rw [show x + (y - z) = x + y - z by abel, show x - (y - z) = x + z - y by abel] at hC
  rw [show x + z + y = x + y + z by abel] at hD
  linarith

private lemma addIdentity_546
    (hH : ∀ x y, H (x + y) + H (x - y) = 2 * H x + 2 * H y) :
    ∃ F : G →+ G →+ ℝ, (∀ x y, F x y = (H (x + y) - H x - H y) / 2) ∧ ∀ x, F x x = H x := by
  have h3 := addIdentity_475 H hH
  let F : G →+ G →+ ℝ := AddMonoidHom.mk'
    (fun x => AddMonoidHom.mk' (fun y => (H (x + y) - H x - H y) / 2) (fun a b => by
      have := h3 x a b
      rw [← add_assoc]
      linarith))
    (fun a b => by
      ext y
      have := h3 a b y
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]
      linarith)
  refine ⟨F, fun x y => rfl, fun x => ?_⟩
  have h0 := hH 0 0
  have hx := hH x x
  rw [add_zero, sub_zero] at h0
  rw [sub_self] at hx
  change (H (x + x) - H x - H x) / 2 = H x
  linarith

private lemma sumIdentity_401 (F : G →+ G →+ ℝ) {k : ℕ} (P : Fin k → G) (v : Fin k → ℤ) :
    F (∑ i, v i • P i) (∑ i, v i • P i) = ∑ i, ∑ j, F (P i) (P j) * v i * v j := by
  simp only [map_sum, map_zsmul, AddMonoidHom.finsetSum_apply, AddMonoidHom.coe_smul,
    Pi.smul_apply, zsmul_eq_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end Abstract

private lemma oneLeMax_6 (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    1 ≤ maxInProof_4 (W.map (Int.castRingHom ℂ)) := by
  unfold maxInProof_4
  rw [map_c₄, map_c₆, eq_intCast, eq_intCast, Complex.norm_intCast, Complex.norm_intCast]
  by_cases h4 : W.c₄ = 0
  · have h6Impl : W.c₆ ≠ 0 := by
      intro h6Impl
      apply hΔ
      have := W.c_relation
      rw [h4, h6Impl] at this
      linarith
    have : (1 : ℝ) ≤ |(W.c₆ : ℝ)| := by exact_mod_cast Int.one_le_abs h6Impl
    exact le_max_of_le_right (one_le_pow₀ this)
  · have : (1 : ℝ) ≤ |(W.c₄ : ℝ)| := by exact_mod_cast Int.one_le_abs h4
    exact le_max_of_le_left (one_le_pow₀ this)

private lemma valuePos_59 (A B : ℤ) : 0 < logCurveHeight A B :=
  Real.log_pos (lt_max_of_lt_right (by norm_num))

private lemma notIsOfFinAddOrder {G : Type*} [AddCommGroup G] {k : ℕ} {P : Fin k → G}
    (hP : LinearIndependent ℤ P) {v : Fin k → ℤ} (hvImpl : v ≠ 0) :
    ¬ IsOfFinAddOrder (∑ i, v i • P i) := by
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  rintro ⟨n, hn, hS⟩
  apply hvImpl
  have h1 : ∑ i, ((n : ℤ) * v i) • P i = 0 := by
    simp only [mul_smul, ← Finset.smul_sum, natCast_zsmul, hS]
  funext i
  have := Fintype.linearIndependent_iff.1 hP _ h1 i
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (by exact_mod_cast h) hn.ne'
  · exact h

theorem oneDivPosHdisc : CorollariesCondition_122 := by
  intro d s hSM hconvInProof argumentInProof_11 argumentInProof_32 k W hΔ hminImpl P hP
  obtain ⟨hd, hL⟩ := argumentInProof_11
  have hd0Impl : (0 : ℝ) < d := one_div_pos.1 hd
  obtain ⟨A, B, e, hdisc, hred, hsize, hFinrankIdentity⟩ := hSM W hΔ hminImpl
  have hH : ∀ x y, filterLimUnder (e (x + y)) + filterLimUnder (e (x - y)) =
      2 * filterLimUnder (e x) + 2 * filterLimUnder (e y) := by
    intro x y
    rw [map_add, map_sub]
    exact hconvInProof A B hdisc _ _
  obtain ⟨F, hF, hdiag⟩ := addIdentity_546 (fun x => filterLimUnder (e x)) hH
  let matrixInProof_20 : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => F (P i) (P j)
  have hreg : canonicalHeightsPoly (W.baseChange ℚ) P = matrixInProof_20.det := by
    unfold canonicalHeightsPoly
    congr 1
    ext i j
    simp only [Matrix.of_apply, matrixInProof_20, hF, hFinrankIdentity]
  have hsymm : matrixInProof_20.IsSymm := Matrix.IsSymm.ext fun i j => by
    simp only [Matrix.of_apply, matrixInProof_20, hF, add_comm (P j) (P i)]
    ring
  set μ := 1 / (d : ℝ) * logCurveHeight A B with fractionalIdeal_5
  have hμ : 0 < μ := mul_pos hd (valuePos_59 A B)
  have hlowImpl : ∀ v : Fin k → ℤ, v ≠ 0 → μ ≤ ∑ i, ∑ j, matrixInProof_20 i j * v i * v j := by
    intro v hvImpl
    have hnt : ¬ IsOfFinAddOrder (e (∑ i, v i • P i)) := by
      rw [← addOrderOf_pos_iff, AddEquiv.addOrderOf_eq, addOrderOf_pos_iff]
      exact notIsOfFinAddOrder hP hvImpl
    have h1 := hL A B hdisc hred _ hnt
    rw [← hdiag, sumIdentity_401] at h1
    exact h1
  obtain ⟨U, hU⟩ := argumentInProof_32 k matrixInProof_20 μ hsymm hμ hlowImpl
  have mulLeAdd : ∀ l, (fun i => (U : Matrix (Fin k) (Fin k) ℤ) l i) ≠ 0 := by
    intro l hl
    have h := congrFun (congrFun (Units.mul_inv U) l) l
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    simp only [funext_iff, Pi.zero_apply] at hl
    simp [hl] at h
  have hprodImpl : μ ^ k ≤ ∏ l, ∑ i, ∑ j, matrixInProof_20 i j * (U : Matrix (Fin k) (Fin k) ℤ) l i *
      (U : Matrix (Fin k) (Fin k) ℤ) l j := by
    have := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin k => μ)
      (fun _ _ => hμ.le) (fun l _ => hlowImpl _ (mulLeAdd l))
    simpa using this
  set m := k * (k - 1) / 2
  have hdetImpl : μ ^ k ≤ (4 / 3) ^ m * matrixInProof_20.det := hprodImpl.trans hU
  have hdet0 : 0 ≤ matrixInProof_20.det := by
    have h1 : 0 < (4 / 3 : ℝ) ^ m * matrixInProof_20.det := (pow_pos hμ k).trans_le hdetImpl
    exact (pos_of_mul_pos_right h1 (by positivity)).le
  have differentiableOnEqExp : 0 ≤ log (maxInProof_4 (W.map (Int.castRingHom ℂ))) :=
    Real.log_nonneg (oneLeMax_6 W hΔ)
  have hsμ : log (maxInProof_4 (W.map (Int.castRingHom ℂ))) ≤ (d : ℝ) * s * μ := by
    rw [fractionalIdeal_5, ← mul_assoc, mul_assoc (d : ℝ), mul_comm (s : ℝ), ← mul_assoc,
      mul_one_div_cancel hd0Impl.ne', one_mul]
    exact hsize
  have hpowImpl : log (maxInProof_4 (W.map (Int.castRingHom ℂ))) ^ k ≤ ((d : ℝ) * s) ^ k * μ ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ differentiableOnEqExp hsμ k
  have idealInProof_69 : (4 / 3 : ℝ) ^ m ≤ 2 ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
  rw [hreg]
  unfold corollariesInProof_130
  push_cast
  calc log (maxInProof_4 (W.map (Int.castRingHom ℂ))) ^ k ≤ ((d : ℝ) * s) ^ k * μ ^ k := hpowImpl
    _ ≤ ((d : ℝ) * s) ^ k * ((4 / 3) ^ m * matrixInProof_20.det) :=
        mul_le_mul_of_nonneg_left hdetImpl (by positivity)
    _ ≤ ((d : ℝ) * s) ^ k * (2 ^ m * matrixInProof_20.det) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right idealInProof_69 hdet0) (by positivity)
    _ = 2 ^ m * ((d : ℝ) * s) ^ k * matrixInProof_20.det := by ring

end Corollaries
