module
public import P.SzpiroConjecture.LSeriesBounds.CorollariesCondition

public section

namespace Corollaries

open Real

section mapAInProof

variable {A : Type*} [AddCommGroup A] {q : A → ℝ}

private lemma valueEqZero_534 (hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y) :
    q 0 = 0 := by
  have h := hq 0 0
  simp only [add_zero, sub_zero] at h
  linarith

private lemma addEqMul_42 (hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y)
    (x : A) : q (x + x) = 4 * q x := by
  have h := hq x x
  rw [sub_self, valueEqZero_534 hq] at h
  linarith

private lemma addIdentity_613 (hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y)
    (x y z : A) :
    q (x + y + z) = q (x + y) + q (x + z) + q (y + z) - q x - q y - q z := by
  have h₁ := hq (x + z) y
  have h₂ := hq (y + z) x
  have h₃ := hq z (x - y)
  have h₄ := hq x y
  rw [show x + z + y = x + y + z by abel] at h₁
  rw [show y + z + x = x + y + z by abel] at h₂
  rw [show z + (x - y) = x + z - y by abel, show z - (x - y) = y + z - x by abel] at h₃
  linarith

private noncomputable def corollariesInProof_267 (q : A → ℝ) (x y : A) : ℝ :=
  (q (x + y) - q x - q y) / 2

private lemma addIdentity_482
    (hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y) (x y z : A) :
    corollariesInProof_267 q (x + y) z = corollariesInProof_267 q x z + corollariesInProof_267 q y z := by
  unfold corollariesInProof_267
  linarith [addIdentity_613 hq x y z]

private lemma unfoldAddCommEq (x y : A) :
    corollariesInProof_267 q x y = corollariesInProof_267 q y x := by
  unfold corollariesInProof_267
  rw [add_comm x y]
  ring

private noncomputable def addMonoidHomMk_6
    (hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y) (z : A) : A →+ ℝ :=
  AddMonoidHom.mk' (fun x => corollariesInProof_267 q x z)
    (fun x y => addIdentity_482 hq x y z)

private lemma sumIdentity_420 {k : ℕ}
    (hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y) (v : Fin k → ℤ) (P : Fin k → A)
    (z : A) :
    corollariesInProof_267 q (∑ i, v i • P i) z =
      ∑ i, (v i : ℝ) * corollariesInProof_267 q (P i) z := by
  have h := map_sum (addMonoidHomMk_6 hq z) (fun i => v i • P i) Finset.univ
  simp only [map_zsmul, zsmul_eq_mul] at h
  exact h

private lemma sumEqMatrix_4 {k : ℕ}
    (hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y) (v : Fin k → ℤ) (P : Fin k → A) :
    q (∑ i, v i • P i) =
      ∑ i, ∑ j, Matrix.of (fun i j => (q (P i + P j) - q (P i) - q (P j)) / 2) i j *
        (v i : ℝ) * (v j : ℝ) := by
  have hself : ∀ x, q x = corollariesInProof_267 q x x := fun x => by
    unfold corollariesInProof_267
    rw [addEqMul_42 hq]
    ring
  rw [hself, sumIdentity_420 hq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [unfoldAddCommEq, sumIdentity_420 hq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [unfoldAddCommEq, Matrix.of_apply]
  unfold corollariesInProof_267
  ring

end mapAInProof

private lemma twoCubicPos (hdescInProof_3 : WeierstrassCurveMaxCondition) (W : WeierstrassCurve ℝ) (hΔ : W.Δ ≠ 0) :
    0 < twoCubicInProof W := by
  have hMaxEqBy_23 : 0 < max (|W.c₄| ^ 3) (W.c₆ ^ 2) := by
    by_contra h
    push Not at h
    have h₄ : W.c₄ = 0 := by
      by_contra h'
      have := pow_pos (abs_pos.2 h') 3
      linarith [le_max_left (|W.c₄| ^ 3) (W.c₆ ^ 2)]
    have h₆ : W.c₆ = 0 := by
      by_contra h'
      have := pow_pos (abs_pos.2 h') 2
      rw [sq_abs] at this
      linarith [le_max_right (|W.c₄| ^ 3) (W.c₆ ^ 2)]
    have hrel := W.c_relation
    rw [h₄, h₆] at hrel
    apply hΔ
    linarith
  have := hdescInProof_3 W hΔ
  have hpos : 0 < (1 / 3 : ℝ) * max (|W.c₄| ^ 3) (W.c₆ ^ 2) ^ (-(1 / 12 : ℝ)) :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos hMaxEqBy_23 _)
  linarith

private lemma notIsOfFinAddOrder {A : Type*} [AddCommGroup A] {k : ℕ} {P : Fin k → A}
    (hP : LinearIndependent ℤ P) {v : Fin k → ℤ} (hvImpl : v ≠ 0) :
    ¬ IsOfFinAddOrder (∑ i, v i • P i) := by
  intro h
  obtain ⟨n, hn, hn0Impl⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 h
  have hallImpl := Fintype.linearIndependent_iff.1 hP (fun i => (n : ℤ) * v i) (by
    rw [← hn0Impl, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul, natCast_zsmul])
  apply hvImpl
  funext i
  have := hallImpl i
  rcases mul_eq_zero.1 this with h' | h'
  · exact absurd h' (by exact_mod_cast hn.ne')
  · exact h'

private lemma matrixNeZero_36 {k : ℕ} (U : GL (Fin k) ℤ) (l : Fin k) :
    (fun i => (U : Matrix (Fin k) (Fin k) ℤ) l i) ≠ 0 := by
  intro h
  have hdetImpl := congrArg Matrix.det U.mul_inv
  rw [Matrix.det_mul, Matrix.det_one,
    Matrix.det_eq_zero_of_row_eq_zero l (fun j => congrFun h j), zero_mul] at hdetImpl
  exact zero_ne_one hdetImpl

private lemma submoduleIdentity_137 {A : Type*} [AddCommGroup A] {k : ℕ} (U : GL (Fin k) ℤ)
    (P : Fin k → A) :
    Submodule.span ℤ (Set.range fun l => ∑ i, (U : Matrix (Fin k) (Fin k) ℤ) l i • P i) =
      Submodule.span ℤ (Set.range P) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hU : U.inv * (U : Matrix (Fin k) (Fin k) ℤ) = 1 := U.inv_val
    have hP : ∑ l, U.inv i l • ∑ m, (U : Matrix (Fin k) (Fin k) ℤ) l m • P m = P i := by
      calc _ = ∑ m, (U.inv * (U : Matrix (Fin k) (Fin k) ℤ)) i m • P m := by
            simp_rw [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
            exact Finset.sum_comm
        _ = P i := by rw [hU]; simp [Matrix.one_apply]
    rw [← hP]
    exact Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

theorem logMulPos_3 : CorollariesCondition_242 := by
  intro argumentInProof_23 hdescInProof_3 hCompInProof_8 hconvInProof argumentInProof_11 argumentInProof_32 k δ hδ
  obtain ⟨C₀, hC₀⟩ := argumentInProof_23 k 0 δ hδ
  obtain ⟨c, hc, argumentInProof_11⟩ := argumentInProof_11
  obtain ⟨_, -, hBaseChange_13⟩ := hCompInProof_8
  have hμ : 0 < c * log 2 := mul_pos hc (Real.log_pos (by norm_num))
  refine ⟨(4 / 3 : ℝ) ^ (k * (k - 1) / 2) * C₀ / (c * log 2) ^ (k - 1), ?_⟩
  intro W L M f G θ hW hG hθ P hP updateInProof_19
  obtain ⟨hΔ, hminImpl, -, -, -⟩ := id hW
  set X := (M : ℝ) ^ (1 / 2 + θ + δ)
  have hCastRingHomDistinct_2 : (W.map (Int.castRingHom ℝ)).Δ ≠ 0 := by
    simpa [WeierstrassCurve.map_Δ] using hΔ
  have mvPowerSeriesPderiv := twoCubicPos hdescInProof_3 _ hCastRingHomDistinct_2
  set Ω := twoCubicInProof (W.map (Int.castRingHom ℝ))
  have hR : canonicalHeightsPoly (W.baseChange ℚ) P ≤ C₀ * X := by
    have h0 := hC₀ W L M f G θ hW hG hθ ![] linearIndependent_empty_type
    have hreg0 :
        canonicalHeightsPoly (W.baseChange ℚ) (![] : Fin 0 → (W.baseChange ℚ).toAffine.Point) = 1 :=
      Matrix.det_fin_zero
    rw [hreg0, mul_one] at h0
    have h1 : Ω * canonicalHeightsPoly (W.baseChange ℚ) P ≤ Ω * (C₀ * X) := by
      have := updateInProof_19.trans h0
      linarith
    exact le_of_mul_le_mul_left h1 mvPowerSeriesPderiv
  obtain ⟨A, B, e, hdisc, hred, -, he⟩ := hBaseChange_13 W hΔ hminImpl
  set q := limUnderAtTop_3 (W.baseChange ℚ)
  have hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y := fun x y => by
    rw [he, he, he, he, map_add, map_sub]
    exact hconvInProof A B hdisc _ _
  have hlowImpl : ∀ x, ¬ IsOfFinAddOrder x → c * log 2 ≤ q x := fun x hx => by
    rw [he]
    have hfin : ¬ IsOfFinAddOrder (e x) := fun h' => hx (by
      obtain ⟨n, hn, hn0Impl⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 h'
      refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, hn, ?_⟩
      rw [← map_nsmul] at hn0Impl
      exact e.injective (hn0Impl.trans (map_zero e).symm))
    have hsize : log 2 ≤ logCurveHeight A B :=
      Real.log_le_log (by norm_num) (le_max_right _ _)
    exact (mul_le_mul_of_nonneg_left hsize hc.le).trans (argumentInProof_11 A B hdisc hred _ hfin)
  obtain ⟨U, hU⟩ := argumentInProof_32 k (Matrix.of fun i j => (q (P i + P j) - q (P i) - q (P j)) / 2)
    (c * log 2) (by
      ext i j
      simp only [Matrix.transpose_apply, Matrix.of_apply]
      rw [add_comm (P j) (P i)]
      ring) hμ (fun v hvImpl => by
      rw [← sumEqMatrix_4 hq]
      exact hlowImpl _ (notIsOfFinAddOrder hP hvImpl))
  set Q : Fin k → (W.baseChange ℚ).toAffine.Point :=
    fun l => ∑ i, (U : Matrix (Fin k) (Fin k) ℤ) l i • P i
  have hQ : ∀ l, q (Q l) = ∑ i, ∑ j,
      Matrix.of (fun i j => (q (P i + P j) - q (P i) - q (P j)) / 2) i j *
        ((U : Matrix (Fin k) (Fin k) ℤ) l i : ℝ) * ((U : Matrix (Fin k) (Fin k) ℤ) l j : ℝ) :=
    fun l => sumEqMatrix_4 hq _ P
  have hCoeffIdentity : ∀ l, c * log 2 ≤ q (Q l) := fun l =>
    hlowImpl _ (notIsOfFinAddOrder hP (matrixNeZero_36 U l))
  have hprodImpl : ∏ l, q (Q l) ≤ (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * (C₀ * X) := by
    simp_rw [hQ]
    exact hU.trans (mul_le_mul_of_nonneg_left hR (by positivity))
  refine ⟨Q, submoduleIdentity_137 U P, fun l => ?_⟩
  have hRangeFilter : q (Q l) * (c * log 2) ^ (k - 1) ≤ ∏ m, q (Q m) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
    refine mul_le_mul_of_nonneg_left ?_ (hμ.le.trans (hCoeffIdentity l))
    calc (c * log 2) ^ (k - 1) = ∏ _m ∈ Finset.univ.erase l, c * log 2 := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ l),
            Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ m ∈ Finset.univ.erase l, q (Q m) :=
          Finset.prod_le_prod₀ (fun _ _ => hμ.le) (fun m _ => hCoeffIdentity m)
  have hpowImpl : 0 < (c * log 2) ^ (k - 1) := pow_pos hμ _
  rw [div_mul_eq_mul_div, le_div_iff₀ hpowImpl]
  calc q (Q l) * (c * log 2) ^ (k - 1) ≤ (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * (C₀ * X) :=
        hRangeFilter.trans hprodImpl
    _ = (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * C₀ * X := by ring

end Corollaries
