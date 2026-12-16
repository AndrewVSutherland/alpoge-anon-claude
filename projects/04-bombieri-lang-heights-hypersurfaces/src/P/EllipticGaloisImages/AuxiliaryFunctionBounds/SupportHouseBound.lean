module
public import P.EllipticGaloisImages.AuxiliaryFunctionBounds.LogBound
public import P.EllipticGaloisImages.AuxiliaryFunctionBounds.SupportHouseLeMax

@[expose] public section

open UpperHalfPlane Complex
open scoped MatrixGroups Manifold

noncomputable section

namespace UpperHalfPlane

private lemma valueEqZero_541 : upperHalfPlane_2.re = 0 := by
  simp [upperHalfPlane_2, UpperHalfPlane.re]

private lemma upperHalfPlaneEq : upperHalfPlane_2.im = 3 / 2 := by
  simp [upperHalfPlane_2, UpperHalfPlane.im]

private lemma distBound_257 {ζ : ℍ} (hreImpl : |ζ.re| ≤ 1 / 2) (himImpl : 1 / 2 ≤ ζ.im)
    (hOneBound_46 : ζ.im ≤ 1) : dist ζ upperHalfPlane_2 ≤ 9 / 5 := by
  have hAbsReLeNormIdentity : ζ.re ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg ζ.re, sq_abs ζ.re]
  have hc : Real.cosh (dist ζ upperHalfPlane_2) ≤ 11 / 6 := by
    rw [cosh_dist', valueEqZero_541, upperHalfPlaneEq, div_le_iff₀ (by nlinarith)]
    nlinarith [mul_nonneg (sub_nonneg.2 himImpl) (sub_nonneg.2 hOneBound_46)]
  have hb : 11 / 6 < Real.cosh (9 / 5) := by
    rw [Real.cosh_eq]
    have h1 := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 5)
    have h2 := Real.exp_pos (-(9 / 5))
    nlinarith
  by_contra h
  have h' : |(9 / 5 : ℝ)| < |dist ζ upperHalfPlane_2| := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 9 / 5), abs_of_nonneg dist_nonneg]
    exact not_le.1 h
  have := Real.cosh_lt_cosh.2 h'
  linarith

private lemma isCompactBound_6 : IsCompact {ζ : ℍ | |ζ.re| ≤ 1 / 2 ∧ 1 / 2 ≤ ζ.im ∧ ζ.im ≤ 1} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le (continuous_abs.comp continuous_re) continuous_const).inter
      ((isClosed_le continuous_const continuous_im).inter
          (isClosed_le continuous_im continuous_const))
  · refine (Metric.isBounded_closedBall (x := upperHalfPlane_2) (r := 9 / 5)).subset fun ζ hζ ↦ ?_
    exact Metric.mem_closedBall.2 (distBound_257 hζ.1 hζ.2.1 hζ.2.2)

private lemma maxLeExp_10 {z ζ : ℍ} {ρ : ℝ} (hz : 1 / 2 ≤ z.im) (hz' : z.im ≤ 1)
    (hd : dist ζ z < ρ) : max ζ.im ζ.im⁻¹ ≤ 2 * Real.exp ρ := by
  have he : Real.exp (dist ζ z) ≤ Real.exp ρ := Real.exp_le_exp.2 hd.le
  have h1 := im_le_im_mul_exp_dist ζ z
  have h2 := im_le_im_mul_exp_dist z ζ
  rw [dist_comm] at h2
  have hpos := ζ.im_pos
  have hep := Real.exp_pos ρ
  have hed := Real.exp_pos (dist ζ z)
  refine max_le ?_ ?_
  · nlinarith [mul_le_mul_of_nonneg_left he z.im_pos.le]
  · apply inv_le_of_inv_le₀ (by positivity)
    rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left he hpos.le]

private lemma maxLeExp_4 {C k y : ℝ} (hC : 0 < C) (hk : 0 ≤ k) (hy : 0 < y) :
    C * max y y⁻¹ ^ k ≤ Real.exp (Real.log C + k * |Real.log y|) := by
  have hm : max y y⁻¹ ≤ Real.exp |Real.log y| := by
    refine max_le ?_ ?_
    · calc y = Real.exp (Real.log y) := (Real.exp_log hy).symm
        _ ≤ _ := Real.exp_le_exp.2 (le_abs_self _)
    · calc y⁻¹ = Real.exp (-Real.log y) := by rw [Real.exp_neg, Real.exp_log hy]
        _ ≤ _ := Real.exp_le_exp.2 (neg_le_abs _)
  have hmpos : 0 < max y y⁻¹ := lt_max_of_lt_left hy
  calc C * max y y⁻¹ ^ k ≤ C * Real.exp |Real.log y| ^ k := by
        gcongr
    _ = Real.exp (Real.log C + k * |Real.log y|) := by
      rw [Real.exp_add, Real.exp_log hC, ← Real.exp_mul, mul_comm |Real.log y| k]

theorem supportHouseBound_39 {G : Type*} [Group G] [Fintype G]
    (π : SL(2, ℤ) →* G) (F : G → ℍ → ℂ) {k T : ℝ} {M : ℕ}
    (hF : ∀ g, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (F g)) (hbdd : ∀ g, IsBoundedAtImInfty (F g))
    (hk : 0 ≤ k) (hT : 1 ≤ T) (hM : 0 < M)
    (hequiv : ∀ g (γ : SL(2, ℤ)) z, supportHouse_2 k (F g) (γ • z) = supportHouse_2 k (F (g * π γ)) z)
    (hcountImpl : ∀ h : G, ∃ t : Finset SL(2, ℤ), M ≤ t.card ∧
      ∀ γ ∈ t, π γ = h ∧ ∀ i j, |(γ i j : ℝ)| ≤ T) :
    ∃ w ∈ Metric.ball upperHalfPlane_2 (1 / 5), ∀ g (ζ : ℍ), supportHouse_2 k (F g) ζ ^ Fintype.card G ≤
      (∏ g', supportHouse_2 k (F g') w) *
        Real.exp (Fintype.card G *
            (k * |Real.log ζ.im| + expLog_4 k T M (Fintype.card G))) := by
  classical
  have hK := isCompactBound_6
  have hI : (⟨I, by simp⟩ : ℍ) ∈ {ζ : ℍ | |ζ.re| ≤ 1 / 2 ∧ 1 / 2 ≤ ζ.im ∧ ζ.im ≤ 1} := by
    refine ⟨?_, ?_, ?_⟩ <;> norm_num [UpperHalfPlane.re, UpperHalfPlane.im]
  have hmax : ∀ g, ∃ x ∈ {ζ : ℍ | |ζ.re| ≤ 1 / 2 ∧ 1 / 2 ≤ ζ.im ∧ ζ.im ≤ 1},
      IsMaxOn (fun ζ ↦ ‖F g ζ‖) {ζ : ℍ | |ζ.re| ≤ 1 / 2 ∧ 1 / 2 ≤ ζ.im ∧ ζ.im ≤ 1} x :=
    fun g ↦ hK.exists_isMaxOn ⟨_, hI⟩ (continuous_norm.comp (hF g).continuous).continuousOn
  choose logDetEqMax sinhInProof_4 sinhInProof_2 using hmax
  obtain ⟨g₀, -, hg₀⟩ := Finset.exists_max_image Finset.univ (fun g ↦ ‖F g (logDetEqMax g)‖)
    ⟨1, Finset.mem_univ _⟩
  obtain ⟨hCardIdentity_37, hCongrDeriv, hSinh⟩ := sinhInProof_4 g₀
  have hC : ∀ g (ζ : ℍ), |ζ.re| ≤ 1 / 2 → 1 / 2 ≤ ζ.im → ζ.im ≤ 1 → ‖F g ζ‖ ≤ ‖F g₀ (logDetEqMax g₀)‖ :=
    fun g ζ h1 h2 h3 ↦ (isMaxOn_iff.1 (sinhInProof_2 g) ζ ⟨h1, h2, h3⟩).trans (hg₀ g (Finset.mem_univ _))
  have prodMulDistribHprod := supportHouseLeMax_2 π F hk hF hbdd hequiv hC
  rcases (norm_nonneg (F g₀ (logDetEqMax g₀))).eq_or_lt with h0 | hCPos
  · refine ⟨upperHalfPlane_2, Metric.mem_ball_self (by norm_num), fun g ζ ↦ ?_⟩
    have hle : supportHouse_2 k (F g) ζ ≤ 0 := by simpa [← h0] using prodMulDistribHprod g ζ
    have hgeImpl : 0 ≤ supportHouse_2 k (F g) ζ :=
      mul_nonneg (norm_nonneg _) (Real.rpow_nonneg ζ.im_pos.le k)
    rw [le_antisymm hle hgeImpl, zero_pow Fintype.card_pos.ne']
    refine mul_nonneg (Finset.prod_nonneg fun g' _ ↦ ?_) (Real.exp_pos _).le
    exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (UpperHalfPlane.im_pos _).le k)
  set z := logDetEqMax g₀ with ratFunc_83
  set C := ‖F g₀ z‖ with hCdef
  have hz0Impl : F g₀ z ≠ 0 := norm_pos_iff.1 hCPos
  have hLogBound_37 : 0 ≤ Real.log T := Real.log_nonneg hT
  have hLogIdentity_3 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLogEqLogNonneg_9 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  set ρ := 2 * Real.log T + 4 with hMaxSqrtEqMax
  have hρ : 0 < ρ := by linarith
  set S := Real.log C + k * (ρ + Real.log 2) with hSdef
  have hS : ∀ ζ ∈ Metric.ball z ρ, supportHouse_2 k (F g₀) ζ ≤ Real.exp S := by
    intro ζ hζ
    have hm := maxLeExp_10 hCongrDeriv hSinh (Metric.mem_ball.1 hζ)
    have hmpos : 0 < max ζ.im ζ.im⁻¹ := lt_max_of_lt_left ζ.im_pos
    refine (prodMulDistribHprod g₀ ζ).trans ?_
    calc C * max ζ.im ζ.im⁻¹ ^ k ≤ C * (2 * Real.exp ρ) ^ k := by gcongr
      _ = Real.exp S := by
        rw [Real.rpow_def_of_pos (by positivity), Real.log_mul two_ne_zero (Real.exp_pos ρ).ne',
          Real.log_exp, hSdef, Real.exp_add, Real.exp_log hCPos]
        congr 2
        ring
  clear_value S
  have hNatDegreeEqHcount : ∀ h : G, ∃ t : Finset SL(2, ℤ), M ≤ t.card ∧
      ∀ γ ∈ t, π γ = h ∧ dist z (γ • upperHalfPlane_2) + 1 / 5 ≤ ρ := by
    intro h
    obtain ⟨t, htMImpl, ht⟩ := hcountImpl h
    refine ⟨t, htMImpl, fun γ hγ ↦ ⟨(ht γ hγ).1, ?_⟩⟩
    have h1 := distBound_257 hCardIdentity_37 hCongrDeriv hSinh
    have h2 := distLeLog_12 hT (ht γ hγ).2
    have h3 := dist_triangle z upperHalfPlane_2 (γ • upperHalfPlane_2)
    linarith
  obtain ⟨w, hw, hw0, hsum⟩ :=
    logBound_456 π F hF hk hρ hM hequiv hz0Impl hS hNatDegreeEqHcount
  have hn : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hMPos : (0 : ℝ) < M := by exact_mod_cast hM
  have hA : S - Real.log (supportHouse_2 k (F g₀) z) ≤ k * (ρ + 2 * Real.log 2) := by
    have differentiableOnEqExp : Real.log (supportHouse_2 k (F g₀) z) = Real.log C + k * Real.log z.im := by
      rw [supportHouse_2, Real.log_mul hCPos.ne' (Real.rpow_pos_of_pos z.im_pos k).ne',
        Real.log_rpow z.im_pos]
    have hNormStrictBound : -Real.log 2 ≤ Real.log z.im := by
      rw [← Real.log_inv]
      exact Real.log_le_log (by norm_num) (by linarith)
    rw [differentiableOnEqExp, hSdef]
    nlinarith
  have hCoshEqBy : Real.log (Real.cosh (ρ / 2)) ≤ ρ / 2 := by
    rw [Real.log_le_iff_le_exp (Real.cosh_pos _), Real.cosh_eq]
    have : Real.exp (-(ρ / 2)) ≤ Real.exp (ρ / 2) := Real.exp_le_exp.2 (by linarith)
    linarith
  have hExpIdentity_45 : Real.exp ρ = Real.exp 4 * T ^ 2 := by
    have h2 : Real.exp (2 * Real.log T) = T ^ 2 := by
      rw [← Real.log_rpow (by linarith), Real.exp_log (by positivity)]
      norm_num
    rw [hMaxSqrtEqMax, Real.exp_add, h2, mul_comm]
  have hSinhEqBy : Real.sinh (ρ / 2) ^ 2 ≤ Real.exp ρ / 4 := by
    have h0 : 0 ≤ Real.sinh (ρ / 2) := Real.sinh_nonneg_iff.2 (by linarith)
    have h1 : Real.sinh (ρ / 2) ≤ Real.exp (ρ / 2) / 2 := by
      rw [Real.sinh_eq]
      linarith [Real.exp_pos (-(ρ / 2))]
    have h2 : Real.exp ρ = Real.exp (ρ / 2) ^ 2 := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    nlinarith
  have hSinhEqBy_2 : 1 / 100 ≤ Real.sinh (1 / 10) ^ 2 := by
    have := Real.self_le_sinh_iff.2 (by norm_num : (0 : ℝ) ≤ 1 / 10)
    nlinarith
  have hpi := Real.pi_pos
  have hL : S - Real.log (supportHouse_2 k (F g₀) z) + 2 * k * Real.log (Real.cosh (ρ / 2)) ≤
      2 * k * (2 * Real.log T + 5) := by
    nlinarith [mul_le_mul_of_nonneg_left hCoshEqBy hk]
  have hV : 4 * Real.pi * Real.sinh (ρ / 2) ^ 2 ≤ Real.pi * (Real.exp 4 * T ^ 2) := by
    rw [← hExpIdentity_45]
    nlinarith
  have hD : Real.pi / 25 ≤ 4 * Real.pi * Real.sinh (1 / 10) ^ 2 := by nlinarith
  have hL0Impl : 0 ≤ 2 * k * (2 * Real.log T + 5) := by positivity
  have hbound : ∑ g, (S - Real.log (supportHouse_2 k (F g) w)) ≤
      (Fintype.card G : ℝ) * expLog_4 k T M (Fintype.card G) := by
    refine hsum.trans ?_
    calc _ ≤ 2 * (2 * k * (2 * Real.log T + 5)) * (Real.pi * (Real.exp 4 * T ^ 2)) /
          (M * (Real.pi / 25)) := by
          apply div_le_div₀ (by positivity) _ (by positivity) (by gcongr)
          exact mul_le_mul (by linarith) hV (by positivity) (by positivity)
      _ = _ := by
          unfold expLog_4
          field_simp
          ring
  have spanUniv_33 : S ≤ (Fintype.card G : ℝ)⁻¹ * ∑ g', Real.log (supportHouse_2 k (F g') w) +
      expLog_4 k T M (Fintype.card G) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hbound
    have key : (S - expLog_4 k T M (Fintype.card G)) * Fintype.card G ≤
        ∑ g', Real.log (supportHouse_2 k (F g') w) := by linarith
    have := (le_div_iff₀ hn).2 key
    rw [inv_mul_eq_div]
    linarith
  have hCS : Real.log C ≤ S := by
    rw [hSdef]
    nlinarith [mul_nonneg hk (by linarith : 0 ≤ ρ + Real.log 2)]
  have hPosIffNeZeroIdentity : ∀ g', 0 < supportHouse_2 k (F g') w := fun g' ↦
    mul_pos (norm_pos_iff.2 (hw0 g')) (Real.rpow_pos_of_pos w.im_pos k)
  have hprodImpl : ∏ g', supportHouse_2 k (F g') w
      = Real.exp (∑ g', Real.log (supportHouse_2 k (F g') w)) := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun g' _ ↦ (Real.exp_log (hPosIffNeZeroIdentity g')).symm
  refine ⟨w, hw, fun g ζ ↦ ?_⟩
  have h1 : supportHouse_2 k (F g) ζ ≤ Real.exp (S + k * |Real.log ζ.im|) :=
    (prodMulDistribHprod g ζ).trans
        ((maxLeExp_4 hCPos hk ζ.im_pos).trans (Real.exp_le_exp.2 (by linarith)))
  have hgeImpl : 0 ≤ supportHouse_2 k (F g) ζ :=
    mul_nonneg (norm_nonneg _) (Real.rpow_nonneg ζ.im_pos.le k)
  calc supportHouse_2 k (F g) ζ ^ Fintype.card G
      ≤ Real.exp (S + k * |Real.log ζ.im|) ^ Fintype.card G :=
        pow_le_pow_left₀ hgeImpl h1 _
    _ = Real.exp (Fintype.card G * (S + k * |Real.log ζ.im|)) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp (∑ g', Real.log (supportHouse_2 k (F g') w) +
          Fintype.card G * (k * |Real.log ζ.im| + expLog_4 k T M (Fintype.card G))) := by
        rw [Real.exp_le_exp]
        have key : (Fintype.card G : ℝ) * ((Fintype.card G : ℝ)⁻¹ *
            ∑ g', Real.log (supportHouse_2 k (F g') w))
                = ∑ g', Real.log (supportHouse_2 k (F g') w) := by
          rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
        have := mul_le_mul_of_nonneg_left spanUniv_33 hn.le
        linarith
    _ = _ := by rw [Real.exp_add, hprodImpl]

end UpperHalfPlane

