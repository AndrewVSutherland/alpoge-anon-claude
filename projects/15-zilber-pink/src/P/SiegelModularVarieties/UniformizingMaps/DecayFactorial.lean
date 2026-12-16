import Mathlib
import P.SiegelModularVarieties.UniformizingMaps.Shift
import P.SiegelModularVarieties.UniformizingMaps.ContainsSpecialLinear
import P.SiegelModularVarieties.EtaleCoordinates.SymHC
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.UniformizingMaps.submoduleInProof_31
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition
variable {G g r : ℕ}

theorem mulBoundInProof_455 {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) {c t : ℝ} (h : ∀ i j, |Y⁻¹ i j| ≤ c) (ht : g * c < t)
    (h0 : 0 < t) (m : Fin g → ℝ) : m ⬝ᵥ m ≤ t * (m ⬝ᵥ Y *ᵥ m) := by
  have hs : Yᵀ = Y := hY.1
  have a1 := mvPolynomialEqAdjoin (S := -Y⁻¹) (IsSymm.neg hY.inv.1) (fun i j => by rw [Matrix.neg_apply, abs_neg]; exact h i j) ht
  have a2 := ((hY.inv.posSemidef.conjTranspose_mul_mul_same (t • Y - 1)).add a1.posSemidef).dotProduct_mulVec_nonneg m
  rw [conjTranspose_eq_transpose_of_trivial, show (t • Y - 1)ᵀ * Y⁻¹ * (t • Y - 1) + (-Y⁻¹ + t • 1) = t • (t • Y - 1) by
    simp only [transpose_sub, transpose_smul, transpose_one, hs, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, mul_nonsing_inv _ hY.det_pos.ne'.isUnit,
      nonsing_inv_mul _ hY.det_pos.ne'.isUnit]
    module, star_trivial, smul_mulVec, dotProduct_smul, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul,
    one_mulVec] at a2
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_right a2 h0 |> fun h => h)

theorem memSym : MatrixIsPreconnectedCondition_3 := by
  rintro maxLeMaxRightMap k3 g r m _ U H β ⟨hβ, mvPowerSeriesPderiv, C₂, h2⟩
  obtain ⟨C₁, h1⟩ := H.matrixEqFinitePlace
  have hm := fun u hu => H.mem _ (mvPowerSeriesPderiv (x := u) hu)
  obtain ⟨C, hC0Impl, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ HsInProof, ∀ i j, |(ssImpl (sym (β u)) i j).im| ≤ C * (1 + u.im) := by
    have analyticAtInProof : 0 ≤ Real.log (2 + |C₂|) := Real.log_nonneg (by linarith [abs_nonneg C₂])
    refine ⟨|C₁| * (Real.log (2 + |C₂|) + |C₂|), by positivity, fun u hu i j => (h1 _ (mvPowerSeriesPderiv hu) i j).trans ?_⟩
    have h0 : 0 < u.im := hu
    rw [mul_assoc]
    refine mul_le_mul (le_abs_self _) ?_ (Real.log_nonneg (by linarith [norm_nonneg (U.x (β u))])) (abs_nonneg _)
    have a1 : 1 ≤ Real.exp (|C₂| * u.im) := Real.one_le_exp (by positivity)
    have a2 := (h2 u hu).trans (mul_le_mul (le_abs_self _) (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right (le_abs_self C₂) h0.le)) (Real.exp_pos _).le (abs_nonneg _))
    have a3 := Real.log_le_log (x := 2 + ‖U.x (β u)‖) (y := (2 + |C₂|) * Real.exp (|C₂| * u.im)) (by positivity) (by linarith)
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at a3
    nlinarith [mul_nonneg analyticAtInProof h0.le, abs_nonneg C₂]
  obtain ⟨N, w, a1, a2⟩ := shift maxLeMaxRightMap hβ hm hC
  obtain ⟨C', hC'⟩ := k3 _ _ a1 fun u hu => (a2 u hu).1
  have hs : ∀ u ∈ HsInProof, isTranscendenceBasisEqTrdeg (rankLeMinpoly (sym (β u))) ∈ submoduleInProof_11 g := fun u hu =>
    show sym _ ∈ pNeEval g from (symIdentity_2 (symIsSymm _)).symm ▸ (hm u hu).2
  obtain ⟨C'', hC''⟩ := k3 g (fun u => isTranscendenceBasisEqTrdeg (rankLeMinpoly (sym (β u)))) (fun u hu => (analyticAtGtSym_3 _).comp (hβ u hu)) hs
  obtain ⟨K, k1Impl, k2Impl, k4, k5, k6⟩ : ∃ K : ℝ, 1 ≤ K ∧ 2 * C ≤ K ∧ |C'| * 5 + |N| * 3 * ‖w‖ ≤ K ∧ |C''| * 5 ≤ K ∧
      g * (|C''| * 5) < K := by
    have b1Impl : 0 ≤ |C'| * 5 + |N| * 3 * ‖w‖ := by positivity
    have b2Impl : 0 ≤ |C''| * 5 := by positivity
    have b3Impl : 0 ≤ g * (|C''| * 5) := by positivity
    refine ⟨1 + 2 * C + (|C'| * 5 + |N| * 3 * ‖w‖) + |C''| * 5 + g * (|C''| * 5), ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  refine ⟨K, k1Impl, fun u hx hy => ?_⟩
  have h0 : 0 < u.im := by linarith
  have hu : u ∈ HsInProof := h0
  have b1Impl : u.im ≤ Real.exp (K * u.im) := by nlinarith [Real.add_one_le_exp (K * u.im)]
  have b0Impl := Real.exp_pos (K * u.im)
  have b2Impl : zilberPinkHeightsIdentity u ≤ 5 * Real.exp (K * u.im) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left b1Impl (by norm_num))
    rw [zilberPinkHeightsIdentity, div_le_iff₀ h0, Complex.sq_norm, normSq_apply]
    simp only [add_re, I_re, add_zero, add_im, I_im]
    nlinarith [abs_le.1 hx]
  have b3Impl : ‖u + I‖ ≤ 3 * Real.exp (K * u.im) := by
    have := norm_add_le u I
    have := norm_le_abs_re_add_abs_im u
    rw [norm_I, abs_of_pos h0] at *
    linarith
  have b4Impl : ∀ c : ℝ, c * zilberPinkHeightsIdentity u ≤ |c| * 5 * Real.exp (K * u.im) := fun c => by
    rw [mul_assoc]; exact mul_le_mul (le_abs_self c) b2Impl (valueNonneg_23 hu) (abs_nonneg c)
  refine ⟨⟨fun p => ((hC'' u hu).1 p).trans ((b4Impl _).trans (mul_le_mul_of_nonneg_right k5 b0Impl.le)),
    mulBoundInProof_455 (hs u hu).2 (fun i j => ((hC'' u hu).2 (.inr i) (.inl j)).trans (b4Impl _)) ?_ (by positivity)⟩,
    fun p => le_trans ?_ (mul_le_mul_of_nonneg_right k4 b0Impl.le), fun i j => ?_⟩
  · rw [← mul_assoc]; exact mul_lt_mul_of_pos_right k6 b0Impl
  · have c1 := ((hC' u hu).1 p).trans (b4Impl _)
    have c2 := norm_sub_le ((β u + (N * (u + I)) • w) p) (N * (u + I) * w p)
    have c3Impl := mul_le_mul (mul_le_mul_of_nonneg_left b3Impl (abs_nonneg N)) (norm_le_pi_norm w p) (norm_nonneg _) (by positivity)
    rw [show (β u + (N * (u + I)) • w) p - N * (u + I) * w p = β u p from add_sub_cancel_right _ _, norm_mul, norm_mul,
      norm_real, Real.norm_eq_abs] at c2
    linarith
  · refine (Real.exp_le_exp.2 ((hC u hu i j).trans (?_ : _ ≤ K * u.im))).trans (le_mul_of_one_le_left b0Impl.le k1Impl)
    nlinarith [mul_nonneg hC0Impl (sub_nonneg.2 hy), mul_nonneg (sub_nonneg.2 k2Impl) h0.le]

theorem natDegreeIdentity (τ : Pt g) : (fromRows τ (1 : Pt g))ᴴ * (Matrix.J (Fin g) ℂ * fromRows τ (1 : Pt g)) = τ - τᴴ := by
  rw [Matrix.J, fromBlocks_mul_fromRows, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
  simp [sub_eq_neg_add]
theorem addIdentity_165 (γ : submoduleAddSubmonoid g) {τ τ' D : Pt g} (hτ' : τ'.IsSymm)
    (h : castMatrix ℂ γ * fromRows τ (1 : Pt g) = fromRows τ' (1 : Pt g) * D) (j : Fin g) : (τ j j).im =
      (fun i => (D i j).re) ⬝ᵥ τ'.map im *ᵥ (fun i => (D i j).re) + (fun i => (D i j).im) ⬝ᵥ τ'.map im *ᵥ fun i => (D i j).im := by
  have e1 : (castMatrix ℂ γ)ᴴ * Matrix.J (Fin g) ℂ * castMatrix ℂ γ = Matrix.J (Fin g) ℂ := by
    have hJImpl : (Matrix.J (Fin g) ℤ).map (Int.castRingHom ℂ) = Matrix.J (Fin g) ℂ := by
      ext (i | i) (j | j) <;> simp [Matrix.J, Matrix.one_apply]
    have := congrArg (·.map (Int.castRingHom ℂ)) (SymplecticGroup.mem_iff'.1 γ.2)
    simp only [Matrix.map_mul, hJImpl] at this
    rw [show (castMatrix ℂ γ)ᴴ = γ.1ᵀ.map (Int.castRingHom ℂ) by ext i j; simp [castMatrix]]
    exact this
  have e2 : τ - τᴴ = Dᴴ * ((τ' - τ'ᴴ) * D) := by
    rw [← natDegreeIdentity, ← natDegreeIdentity, ← e1, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ (castMatrix ℂ γ)ᴴ, ← conjTranspose_mul, h, e1,
      conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have e3Impl := congrArg (fun A : Pt g => (A j j).im) e2
  simp only [Matrix.mul_apply, Finset.mul_sum, im_sum, Matrix.sub_apply, conjTranspose_apply, sub_im, star_def, conj_im,
    sub_neg_eq_add] at e3Impl
  refine mul_left_cancel₀ two_ne_zero ?_
  rw [two_mul (τ j j).im, e3Impl]
  simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib, map_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [hτ'.apply i k]
  simp only [mul_im, mul_re, sub_re, sub_im, conj_re, conj_im]
  ring

theorem decayFactorial : SubmoduleMatrixExpCondition := by
  intro a2 j2Impl exactsSubmoduleIdentity g M 𝒯 hL
  obtain ⟨-, -, -, hNeInProof, -, -, hPowEqMatrix, -⟩ := a2 g M 𝒯 hL
  obtain ⟨-, -, c', c, η, hc, hcc, -, hred, -, hB⟩ := hL
  obtain ⟨C, δ, hδ, hdec⟩ := hB.decay
  refine ⟨1 + g.factorial * c⁻¹ ^ g / δ ^ 2, g, fun v hvImpl X hX hs => ?_⟩
  obtain ⟨γ, hγ⟩ := hred _ hvImpl
  replace hγ := mulLeMulOfNonnegRightAbsNonneg hc hcc hγ
  obtain ⟨-, e1, e2, -⟩ := (exactsSubmoduleIdentity g v).2 γ ((j2Impl g).2.2.2 γ v hvImpl).1
  rw [e1] at e2
  have b1Impl : ∀ (m : Fin g → ℝ) (i), c ^ 2 * m i ^ 2 ≤ m ⬝ᵥ (arithmeticActionImpl γ.1 (sym v)).map im *ᵥ m := fun m i => by
    refine le_trans ?_ (hγ.2.2.2.1 m)
    rw [sq c, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (hγ.2.1 i) (sq_nonneg _)).trans (Finset.single_le_sum
      (f := fun i => (arithmeticActionImpl γ.1 (sym v) i i).im * m i ^ 2) (fun k _ => mul_nonneg (hc.le.trans (hγ.2.1 k)) (sq_nonneg _))
      (Finset.mem_univ i))) hc.le
  have b2Impl : ∀ i j, ‖den γ.1 (sym v) i j‖ ≤ c⁻¹ * X := fun i j => by
    have a1 := (add_le_add (b1Impl _ i) (b1Impl _ i)).trans_eq (addIdentity_165 γ hγ.1.1 e2 j).symm
    have a2 := (im_le_norm _).trans (hs.1 (ixImpl j j))
    rw [← symIdentity_31 v j j] at a2
    rw [le_inv_mul_iff₀ hc]
    refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
    rw [mul_pow, Complex.sq_norm, normSq_apply]
    nlinarith
  have b3Impl : ‖(den γ.1 (sym v)).det‖ ≤ g.factorial * (c⁻¹ * X) ^ g := by
    have := Matrix.det_le (abv := NormedField.toAbsoluteValue ℂ) b2Impl
    rwa [Fintype.card_fin, nsmul_eq_mul] at this
  obtain ⟨⟨i, hi⟩, -⟩ := hdec _ hγ
  have b4Impl := pow_le_pow_left₀ hδ.le (hi.trans (norm_le_pi_norm _ i)) 2
  rw [hPowEqMatrix γ _ hvImpl] at b4Impl
  have pointSubmoduleLePow := norm_pos_iff.2 (hNeInProof _ hvImpl)
  have phiInProof : ‖spanBound M (sym v)‖⁻¹ ^ 2 ≤ g.factorial * c⁻¹ ^ g / δ ^ 2 * X ^ g := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), inv_pow, inv_mul_le_iff₀' (by positivity), mul_assoc _ _ (X ^ g),
      ← mul_pow]
    exact b4Impl.trans (mul_le_mul_of_nonneg_right b3Impl (by positivity))
  have phiInProof_2 := one_le_pow₀ hX (n := g)
  nlinarith [sq_nonneg (‖spanBound M (sym v)‖⁻¹ - 1), inv_pos.2 pointSubmoduleLePow]

end OptimalSubvarieties.UniformizingMaps.submoduleInProof_31
