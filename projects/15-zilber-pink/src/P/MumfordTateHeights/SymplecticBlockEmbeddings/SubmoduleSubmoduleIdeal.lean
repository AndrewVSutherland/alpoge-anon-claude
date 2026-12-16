import P.MumfordTateHeights.SymplecticBlockEmbeddings.InlInr

set_option autoImplicit false
open PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory (submoduleInProof_35 inlInr_2 adjoinMembership mulLePow_21 powBoundInProof_201 mvPolynomialGt_2 mvPolynomialGt)
variable {R₀ : ℕ} (B₀ : PureShimuraBounds.ContainsSpecialLinearImpl R₀)

section

set_option autoImplicit false
noncomputable section
namespace PureShimura.R
open Matrix SiegelModularVarieties
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ}
theorem matrixMatrixIdentity_8 {κ : Type} [Fintype κ] [DecidableEq κ] {c C : ℝ} (H : PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.cardSubMembership κ c C) : PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.mulBoundSubmodule κ c C := by
  intro Q A P P' χ ν e w d s h0 t
  have e1 : matrixInProof_33 P * matrixInProof_33 P' = 1 := by rw [← matrixIdentity_141, e]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have e2 : ∀ X, matrixInProof_33 P * (matrixInProof_33 P' * X) = X := fun X => by rw [← mul_assoc, e1, one_mul]
  have e3Impl : ∀ X, (matrixInProof_33 P')ᵀ * ((matrixInProof_33 P)ᵀ * X) = X := fun X => by rw [← mul_assoc, ← transpose_mul, e1, transpose_one, one_mul]
  have u : IsUnit ((matrixInProof_33 P)ᵀ * Q * matrixInProof_33 P).det := by
    have := isUnit_det_of_right_inverse e1
    rw [det_mul, det_mul, det_transpose]; exact (this.mul d.isUnit).mul this
  have s' : (matrixInProof_33 (P' * A * P))ᵀ * ((matrixInProof_33 P)ᵀ * Q * matrixInProof_33 P) = (matrixInProof_33 P)ᵀ * Q * matrixInProof_33 P * matrixInProof_33 (P' * A * P) := by
    simp only [matrixIdentity_141, transpose_mul, mul_assoc, e2, e3Impl]
    rw [← mul_assoc _ Q, s, mul_assoc]
  refine H _ χ ν {P' * A * P} w h0 (fun _ h => ?_) _ rfl (Submodule.subset_span ⟨_, rfl, ?_⟩)
  · rw [h, s', trace_mul_comm, mul_assoc _ _ (matrixInProof_33 (P' * A * P)), nonsing_inv_mul_cancel_left _ _ u]
    simp only [matrixIdentity_141, mul_assoc, e2]
    rwa [trace_mul_comm, mul_assoc, mul_assoc, e1, mul_one]
  · rw [mul_assoc _⁻¹, s', nonsing_inv_mul_cancel_left _ _ u]
end PureShimura.R
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura.SymplecticEmbeddings
open Matrix Complex SiegelModularVarieties SiegelModularVarieties.MumfordTateBounds IntermediateField
variable {g : ℕ}
open ThetaFunctions in
theorem subalgebraSubmoduleMatrix_6 (l2Impl : TendstoFilterCondition) (a4Impl : CoreConditionRingEquivCondition) (d : StdIntermediateFieldCondition) (c2 : ThetaFunctions.MatrixIntermediateFieldCondition) {g M : ℕ} {c₁ : ℝ} {𝒯 : _} (hM : 0 < M) (modelInProof : 4 ∣ M) (B : Base g M c₁ 𝒯)
    (a1 : FromBlocksMetricCondition g M) : ∀ (τ : Pt g) k σ, subalgebraInProof M k τ → submoduleMatrix_2 k σ → ∃ u, SrcTgtCoreConditionToRData σ τ τ u ∧ SiegelModularVarieties.CoreCondition M (u M) 1 := by
  intro τ k σ hk hσ
  obtain ⟨τ', u, mk, l, hu, hl⟩ := a1 σ τ hk.1
  have z : IsPrimitiveRoot (ex (1 / (2 * M ^ 2))) (2 * M ^ 2) := by
    exact_mod_cast isPrimitiveRoot (n := 2 * M ^ 2) (by positivity)
  rw [hσ _ (aMemAlgebraicClosure hM hk.2.2.1 ((z.pow_eq_one_iff_dvd _).2 ⟨4, by ring⟩)), powIdentity_37] at hl
  have dl := (z.zpow_eq_one_iff_dvd (l - 1)).1 (by
    rw [zpow_sub_one₀ (z.ne_zero (by positivity)), ← hl, mul_inv_cancel₀ (z.ne_zero (by positivity))])
  have u1 : SiegelModularVarieties.CoreCondition (2 * M ^ 2) (u (2 * M ^ 2)) 1 := by
    rw [hu, ← fromBlocks_one]
    rintro (i | i) (j | j)
    · exact (dl.mul_right ((1 : Matrix _ _ ℤ) i j)).trans (dvd_of_eq (sub_one_mul _ _))
    all_goals simp [-fromBlocks_one]
  obtain ⟨κ, padicAlgCl_21, h⟩ := mk.val
  replace h : ∀ c, σ (spanBound M τ c) = κ * spanBound M τ' c := fun c => by
    have p := (c2 _ _ _ _ ((d g).2 τ' mk.tgt).1).1 M hM 0
    rw [depEqAlgHom] at p
    rw [spanBoundEqFinrankIdentity d hk.1, spanBoundEqFinrankIdentity d mk.tgt, ← finrankIdentityIdentity_9 d hk.1, h M _ (by positivity) dvd_rfl, finrankIdentityIdentity_9 d mk.tgt, ← p, ← p]
    obtain ⟨m, hm⟩ := ThetaFunctions.matrixIff.1 u1
    congr 2
    ext i
    rw [hm, add_mulVec, smul_mulVec, one_mulVec, polynomialIdentity, polynomialIdentity, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
      Int.cast_mul, Int.cast_natCast (2 * M ^ 2), ZMod.natCast_self, zero_mul, add_zero]
  obtain ⟨T, hT, powerSeries⟩ := B.aevalIdentity_3 τ hk.1
  obtain ⟨c₀, hc⟩ := Finset.card_pos.1 (B.card T hT ▸ (by positivity) : 0 < T.card)
  have n0 := Finset.prod_ne_zero_iff.1 powerSeries c₀ hc
  have n1 := (map_ne_zero σ).2 n0
  obtain ⟨γ, hγ, rfl⟩ := B.sep τ' mk.tgt τ hk.1 ⟨κ * spanBound M τ c₀ / σ (spanBound M τ c₀), div_ne_zero (mul_ne_zero padicAlgCl_21 n0) n1, funext fun c => by
    have := hσ _ (hk.2.2.2 c₀ c)
    rw [matrixIdentity_3, map_div₀, h c, div_eq_div_iff n1 n0] at this
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -this⟩
  have hImpIdentity := (B.idealIdentity_2 γ hγ).imp (coreCondition (modelInProof.mul_left 2)) (coreCondition (modelInProof.mul_left 2))
  have mulLePow : M ∣ 2 * M ^ 2 := (dvd_pow_self M two_ne_zero).mul_left 2
  have u4 := (coreConditionIff.1 (mk.zModIdentity M _ (by positivity) mulLePow)).trans (coreConditionIff.1 (coreCondition mulLePow u1))
  have m1 := (a4Impl g).1 σ _ _ _ _ _ _ mk ((a4Impl g).2 γ τ' mk.tgt hImpIdentity)
  obtain e | e := (B.idealIdentity_2 γ hγ).imp (coreCondition (Dvd.intro_left 2 rfl)) (coreCondition (Dvd.intro_left 2 rfl))
  · exact ⟨_, m1, by simpa only [coreConditionIff, map_mul, u4, map_one, mul_one] using e⟩
  · have prodEqMul := (a4Impl g).2 ⟨-1, SymplecticGroup.neg_mem (one_mem _)⟩ _ hk.1 (.inr (coreConditionIff.2 rfl))
    rw [(l2Impl g).1 (Subtype.val (⟨-1, _⟩ : submoduleAddSubmonoid g)), show derivationInProof (-1 : matrixSymplecticGroup g ℤ) = -1 from (matrixMapApplyEq _).trans (congrArg _ matrixEqOne_17),
      ((l2Impl g).2.2.1 _).2] at prodEqMul
    exact ⟨_, (a4Impl g).1 σ _ _ _ _ _ _ m1 prodEqMul, by
      simp only [coreConditionIff, map_mul, u4, coreConditionIff.1 e, map_one, map_neg, mul_one, neg_mul_neg]⟩
end PureShimura.SymplecticEmbeddings
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura.SymplecticEmbeddings.FactPrimeTwoIntroLeftTheory
open Matrix
open SiegelModularVarieties (matrixSymplecticGroup Pt idealMvPowerSeries_2 ex derivationInProof)
theorem submoduleIdeal_3 {g M : ℕ} (hM : 0 < M) (d3 : 3 ∣ M) (H : SiegelModularVarieties.FromBlocksMetricCondition g M) : PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.submoduleIdeal_2 g (ex (1 / (2 * M ^ 2))) := by
  have n0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  refine ⟨IsIntegral.of_pow (n := 2 * M ^ 2) (by positivity) ?_, fun σ s τ t => ?_⟩
  · have : ((2 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I * (1 / (2 * M ^ 2))) = 2 * Real.pi * Complex.I := by
      push_cast; field_simp
    rw [ex, ← Complex.exp_nat_mul, this, Complex.exp_two_pi_mul_I]; exact isIntegral_one
  obtain ⟨τ', v, m, k, e1, e2⟩ := H σ τ t
  rw [s, ex, ex, Complex.exp_eq_exp_iff_exists_int] at e2
  obtain ⟨j, e2⟩ := e2
  have e3Impl : (1 : ℂ) = k + j * (2 * M ^ 2) := by
    have := mul_left_cancel₀ Complex.two_pi_I_ne_zero
      (e2.trans (show _ = 2 * Real.pi * Complex.I * (k / (2 * M ^ 2) + j) by ring))
    field_simp at this; linear_combination this
  have e4 : (1 : ℤ) = k + j * (2 * M ^ 2) := by exact_mod_cast e3Impl
  refine ⟨τ', v, m, fun a b => ?_⟩
  have c := m.zModIdentity 3 (2 * M ^ 2) (by positivity) (Dvd.dvd.mul_left (dvd_pow d3 two_ne_zero) 2) a b
  obtain ⟨r, rfl⟩ := d3
  have d : (3 : ℤ) ∣ k - 1 := ⟨-(j * 6 * r ^ 2), by push_cast at e4; linear_combination -e4⟩
  have : ((3 : ℕ) : ℤ) ∣ (fromBlocks (k • 1) 0 0 1 - 1 : matrixSymplecticGroup g ℤ) a b := by
    rcases a with a | a <;> rcases b with b | b
    · by_cases h : a = b
      · subst h; simpa only [Matrix.sub_apply, fromBlocks_apply₁₁, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, Nat.cast_ofNat] using d
      · simp only [Matrix.sub_apply, fromBlocks_apply₁₁, Matrix.smul_apply, one_apply_ne h, one_apply_ne (Sum.inl_injective.ne h), smul_zero, sub_zero, dvd_zero]
    all_goals simp [one_apply]
  rw [e1] at c
  simpa only [Matrix.sub_apply, sub_add_sub_cancel] using dvd_add c this
end PureShimura.SymplecticEmbeddings.FactPrimeTwoIntroLeftTheory
end
end
include B₀
section

set_option autoImplicit false
noncomputable section
namespace PureShimura.SymplecticEmbeddings
open Matrix SiegelModularVarieties SiegelModularVarieties.ThetaGaloisAction
open scoped Kronecker
variable {g : ℕ}
theorem submoduleInProof_449 (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (s3Impl : NumberFieldIndepConditionCondition) {g : ℕ} (z₀ : PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.subringMvPolynomial g R₀) : submoduleInProof_35 20 R₀ (PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.SubmoduleSubsemiringDepCondition g) := by
  obtain ⟨c₀, c₁, c₂, C, ⟨c0, red⟩, ⟨c1, s4Impl⟩, ⟨c2, s1⟩, mulBoundInProof, hA⟩ := z₀.red
  have c3Impl := lt_min c1 c2
  replace mulBoundInProof := PureShimura.R.matrixMatrixIdentity_8 mulBoundInProof
  have io := z₀.io
  obtain ⟨A, hA, constantSizeCInProof⟩ : ∃ A : ℕ, C ≤ A ∧ A ≤ R₀ := ⟨_, hA, le_rfl⟩
  obtain ⟨c, hc, cbImpl⟩ : ∃ c, (∀ x : ℕ, ((2 * (A * (x * (x * Fintype.card (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g)) + 1)) + 1) ^ Fintype.card (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g)) ^
      Fintype.card (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) ≤ (x + 2) ^ c) ∧ c ≤ PureShimuraBounds.A 20 R₀ :=
    ⟨_, fun x => powBoundInProof_201 (powBoundInProof_201 (adjoinMembership (mulLePow_21 (mvPolynomialGt 2) (mulLePow_21 (mvPolynomialGt A) (adjoinMembership (mulLePow_21 mvPolynomialGt_2 (mulLePow_21 mvPolynomialGt_2 (mvPolynomialGt _))) (mvPolynomialGt 1)))) (mvPolynomialGt 1)) _) _, by
      rw [Fintype.card_prod]; exact (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | with_reducible (first | apply PureShimuraBounds.ValInvImpTheory.ad B₀ | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity B₀ | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule B₀ | apply PureShimuraBounds.ValInvImpTheory.traceEqZero B₀ | apply PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.valuationBound_13) | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport B₀ (by decide))⟩
  refine ⟨c, cbImpl, fun δ d0 τ₁ h₁ => ?_⟩
  obtain ⟨γ₁, r₁⟩ := red τ₁ h₁
  suffices H : submonoidEnd_2 _ fun τ => MatrixIsSymmHermiteHermiteData c₀ τ ∧ DetToRCondition δ (SiegelModularVarieties.arithmeticActionImpl γ₁.1 τ₁) τ by
    obtain ⟨F, a, b⟩ := H
    exact ⟨F, a.trans (hc δ), fun τ₂ h₂ i => (red τ₂ h₂).imp fun γ r => b _ ⟨r, i.arithmeticActionImpl l2Impl h₁ h₂ _ _⟩⟩
  generalize SiegelModularVarieties.arithmeticActionImpl γ₁.1 τ₁ = τ₁ at r₁
  generalize hX : A * (δ * (δ * Fintype.card (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g)) + 1) = X
  have : ∀ τ, MatrixIsSymmHermiteHermiteData c₀ τ ∧ DetToRCondition δ τ₁ τ → ∃ M : Matrix (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) ℤ, (∀ p q, M p q ∈ Finset.Icc (-X : ℤ) X) ∧
      (∀ T w, matrixInProof_33 M *ᵥ w = morGt T → T * ofRealIdentity τ₁ = ofRealIdentity τ * T) ∧ ∃ φ w, IsUnit φ ∧ matrixInProof_33 M *ᵥ w = morGt φ := by
    rintro τ ⟨r, 𝔞, ⟨φ₀, a, u⟩, b, e⟩
    choose φ e1 e2 e3Impl using fun q : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g => e (idealEqTop (single q.1 q.2 1)) (matrixAddMem _)
    choose Z hZImpl using fun q => (e2 q).ex
    obtain ⟨P, hP⟩ : ∃ P : Matrix (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) ℝ, P = Matrix.of fun p q => morGt (matrixInProof_10 ℝ (φ q)) p := ⟨_, rfl⟩
    have m1 : matrixInProof_33 (Matrix.of fun p q : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g => Z q p.1 p.2) = (δ : ℝ) • P := by
      ext p q
      simpa [matrixInProof_33, idealEqTop, hP, morGt] using congrArg (Rat.cast : ℚ → ℝ) (congrFun (congrFun (hZImpl q) p.1) p.2)
    have p1 := ((l1 g).1 _ r₁.1).2.2.1
    have w := ((s3Impl _ (idealMvPowerSeries_2 g) _ _ _ c3Impl ((s3Impl _ (idealMvPowerSeries_2 g) _ _ _ c1 (s4Impl τ r).1).1 _ c3Impl (min_le_left _ _))).2 _ _
      ((s3Impl _ (idealMvPowerSeries_2 g) _ _ _ c2 (s1 _ _ (s4Impl τ₁ r₁).1).2).1 _ c3Impl (min_le_right _ _))).1
    have morMvPolynomialGt := ((l1 g).1 _ r.1).2.2.1.kronecker p1.inv
    have k : ∀ ψ ∈ 𝔞, morGt (matrixInProof_10 ℝ ψ) ᵥ* (matrixInProof_17 τ ⊗ₖ (matrixInProof_17 τ₁)⁻¹ * P) = morGt (matrixInProof_10 ℝ ψ) ᵥ* (matrixInProof_17 τ ⊗ₖ (matrixInProof_17 τ₁)⁻¹) := fun ψ m => funext fun q => by
      have := morGtEqTrace p1 (matrixIdentity_244 l1 r₁.1 r.1 (b ψ m))
      rw [hP]
      refine (this (matrixInProof_10 ℝ (φ q))).trans ?_
      rw [← matrixIdentity_181, ← map_mul, matrixEqTrace_3, e3Impl q ψ m, ← matrixEqTrace_3, map_mul, matrixIdentity_181, ← this,
        show morGt (matrixInProof_10 ℝ (idealEqTop (single q.1 q.2 1))) = Pi.single q 1 by
          ext p
          by_cases o : q = p
          · subst o; simp [morGt, idealEqTop]
          · have n : ¬(q.1 = p.1 ∧ q.2 = p.2) := fun k => o (Prod.ext k.1 k.2)
            simp [morGt, idealEqTop, single_apply, n, Pi.single_eq_of_ne' o], mulVec_single_one]
      rfl
    generalize matrixInProof_17 τ ⊗ₖ (matrixInProof_17 τ₁)⁻¹ = G at w morMvPolynomialGt k
    have s : Gᵀ = G := morMvPolynomialGt.1
    have k1Impl : Pᵀ * (G * P) = Pᵀ * G := Matrix.ext fun p q => by
      have := congrFun (k _ (e1 p)) q
      rw [hP] at this ⊢; exact this
    have k2Impl : Pᵀ * G = G * P := by
      have := congrArg transpose k1Impl
      rwa [transpose_mul, transpose_mul, transpose_transpose, s, mul_assoc, k1Impl, transpose_mul, s, transpose_transpose] at this
    obtain ⟨j, j1Impl, j2Impl⟩ := PureShimura.R.cardEqK (morMvPolynomialGt.isUnit.mul_left_cancel (by rw [← mul_assoc, ← k2Impl, mul_assoc, k1Impl]) : P * P = P)
    have k3 : P * P = P := morMvPolynomialGt.isUnit.mul_left_cancel (by rw [← mul_assoc, ← k2Impl, mul_assoc, k1Impl])
    have d1 : (δ : ℝ) ≠ 0 := by positivity
    refine ⟨Matrix.of fun p q => Z q p.1 p.2, fun p q => Finset.mem_Icc.2 (abs_le.1 ?_), fun T v h => ?_, _,
      (δ : ℝ)⁻¹ • morGt (matrixInProof_10 ℝ φ₀), u.map (matrixInProof_10 ℝ), ?_⟩
    · have := mulBoundInProof G _ 1 1 _ (δ * (δ * Fintype.card (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g)) + 1) (one_mul 1) (by simpa [matrixInProof_33] using w) morMvPolynomialGt.det_pos.ne'
        (by rw [m1, transpose_smul, smul_mul_assoc, k2Impl, mul_smul_comm]) (by positivity) (by
          rw [m1, smul_mul_assoc, mul_smul_comm, k3, trace_smul, trace_smul, j2Impl, smul_eq_mul, smul_eq_mul]
          refine le_trans ?_ (le_add_of_nonneg_right zero_le_one); gcongr) p q
      rw [one_mul, mul_one] at this
      rw [← hX]
      exact_mod_cast this.trans (mul_le_mul_of_nonneg_right hA (by positivity))
    · have : T = ∑ q, (δ * v q) • matrixInProof_10 ℝ (φ q) := Matrix.ext fun a b => (congrFun h (a, b)).symm.trans (by
        simp only [m1, hP, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, of_apply, morGt, smul_eq_mul, mul_right_comm])
      simp only [this, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, b _ (e1 _)]
    · rw [m1, smul_mulVec, mulVec_smul, smul_inv_smul₀ d1]
      have := k φ₀ a
      rw [← k2Impl, ← vecMul_vecMul, vecMul_transpose] at this
      exact vecMul_injective_of_isUnit morMvPolynomialGt.isUnit this
  choose! f f1 f2 f3Impl using this
  refine injectiveInProof_29 (submonoidEndCard fun _ => submonoidEndCard fun _ => ⟨Finset.Icc (-X : ℤ) X, by rw [Int.card_Icc]; omega, fun _ => id⟩) f f1
    fun τ τ' a b e => (l1 g).2.1 a.1.1 b.1.1 ?_
  obtain ⟨φ, w, u, k⟩ := f3Impl τ a
  exact u.mul_right_cancel ((f2 τ a φ w k).symm.trans (f2 τ' b φ w (e ▸ k)))
end PureShimura.SymplecticEmbeddings
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura.SymplecticEmbeddings
open Matrix Complex SiegelModularVarieties SiegelModularVarieties.MumfordTateBounds IntermediateField
variable {g : ℕ}
open SiegelModularVarieties.MumfordTateBounds.T in
theorem submoduleSubmoduleElim_3 (h2 : TendstoFilterCondition) (d1 : StdIntermediateFieldCondition) (f1 : ThetaFunctions.hcoordEach) {M : ℕ} {c : ℝ} {𝒯 : _} (b : Base g M c 𝒯) (hM : 0 < M) (m₀ : M ≤ R₀)
    (io : Fintype.card (idealMvPowerSeries_2 g) ≤ R₀) : submoduleInProof_35 9 R₀ (PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.submoduleElim_6 g M) := by
  classical
  have MvPolynomialCondition_2 : 0 < 8 * M ^ 2 := by positivity
  let F := (Finset.univ : Finset (toLexInProof g M → toLexInProof g M)) ×ˢ
    Fintype.piFinset fun _ : toLexInProof g M => Polynomial.nthRootsFinset (8 * M ^ 2) (1 : ℂ)
  refine ⟨F.card, by
    simp only [F, Finset.card_product, Finset.card_univ, Fintype.card_piFinset, Finset.prod_const, Fintype.card_fun,
      Fintype.card_fin, (isPrimitiveRoot_2 hM).card_nthRootsFinset]
    exact (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | with_reducible (first | apply PureShimuraBounds.ValInvImpTheory.ad B₀ | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity B₀ | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule B₀ | apply PureShimuraBounds.ValInvImpTheory.traceEqZero B₀ | apply PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.valuationBound_13) | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport B₀ (by decide)), fun τ k S hk hζ H => ?_⟩
  obtain ⟨_, _, -, m, -⟩ := H (RingEquiv.refl ℂ) fun _ _ => rfl
  obtain ⟨k₁, a1, a2, a3, a4Impl⟩ := f1 k (toLexInProof g M × toLexInProof g M) (fun p => matrixIdentity_3 M p.1 τ p.2) ((F ×ˢ S).image
    fun w p => w.1.2 p.2 * spanBound M w.2 (w.1.1 p.2) / (w.1.2 p.1 * spanBound M w.2 (w.1.1 p.1))) fun σ hσ => by
      obtain ⟨τ', u, γ, m, hS⟩ := H σ hσ
      obtain ⟨κ, padicAlgCl_21, v⟩ := m.val
      obtain ⟨π, ζ, z1Impl, -, z2Impl⟩ := b.mono γ
      obtain ⟨s, s1, s2⟩ := z2Impl τ' m.tgt
      have s0 : s ≠ 0 := fun h => (((h2 g).2.1 γ).2 τ' m.tgt).1 (pow_eq_zero_iff MvPolynomialCondition_2.ne' |>.1 (by
        rw [← s1, h, zero_pow (by positivity)]))
      choose f ξ x1 x2Impl using fun c : toLexInProof g M => shift d1 hM m.tgt (u (2 * M ^ 2) *ᵥ fun i => (c i : ℕ))
      have k : ∀ c, σ (spanBound M τ c) = κ / s * (ξ c / ζ (f c) * spanBound M (SiegelModularVarieties.arithmeticActionImpl γ.1 τ') (π (f c))) := fun c => by
        have := v M _ (by positivity) dvd_rfl fun i => (c i : ℕ)
        have z0 : ζ (f c) ≠ 0 := fun h => by simpa [h, hM.ne'] using z1Impl (f c)
        rw [x2Impl] at this
        rw [s2, show σ (spanBound M τ c) = _ from this]
        field_simp
      refine Finset.mem_image.2 ⟨((fun c => π (f c), fun c => ξ c / ζ (f c)), SiegelModularVarieties.arithmeticActionImpl γ.1 τ'),
        Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Fintype.mem_piFinset.2 fun c =>
          (Polynomial.mem_nthRootsFinset MvPolynomialCondition_2 _).2 (by rw [div_pow, x1, z1Impl, div_one])⟩, hS⟩,
        funext fun p => ?_⟩
      rw [matrixIdentity_3, map_div₀, k, k, mul_div_mul_left _ _ (div_ne_zero padicAlgCl_21 s0)]
  exact ⟨k₁, a2, ⟨m.src, a1, a2 hζ, fun c₀ c => a4Impl (c₀, c)⟩, a3.trans (Nat.mul_le_mul_left _
    (Finset.card_image_le.trans (Finset.card_product _ _).le))⟩
end PureShimura.SymplecticEmbeddings
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura.SymplecticEmbeddings
open Matrix Complex SiegelModularVarieties SiegelModularVarieties.MumfordTateBounds IntermediateField
variable {g : ℕ}
theorem submoduleSubmoduleElim (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (dbImpl : StdIntermediateFieldCondition) (c2 : ThetaFunctions.MatrixIntermediateFieldCondition) (f1 : ThetaFunctions.hcoordEach) {g : ℕ} (z₀ : PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.subringMvPolynomial g R₀) : submoduleInProof_35 10 R₀ (PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.submoduleElim_3 g) := by
  obtain ⟨M, m₀, hM, d, ⟨_, 𝒯, b⟩, a1, -⟩ := z₀.subMembership
  have d3 : 3 ∣ M := dvd_trans ⟨4, rfl⟩ d
  have continuousLinearMapInProof := subalgebraSubmoduleMatrix_6 l2Impl (ThetaGaloisAction.srcTgt l1 l2Impl) dbImpl c2 hM (dvd_trans ⟨3, rfl⟩ d) b a1
  obtain ⟨C, cbImpl, univPiFinset⟩ := submoduleSubmoduleElim_3 B₀ l2Impl dbImpl f1 b hM m₀ z₀.io
  have existsEqNegOfNatSmul : IsIntegral ℚ _ := ((isPrimitiveRoot_2 hM).isIntegral (by positivity)).tower_top
  have := adjoin.finiteDimensional existsEqNegOfNatSmul
  refine ⟨Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C, PureShimuraBounds.ValInvImpTheory.evalGtIdentity B₀ ((PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.finrankIdentity (isPrimitiveRoot_2 hM) (by positivity)).trans (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | with_reducible (first | apply PureShimuraBounds.ValInvImpTheory.ad B₀ | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity B₀ | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule B₀ | apply PureShimuraBounds.ValInvImpTheory.traceEqZero B₀ | apply PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.valuationBound_13) | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport B₀ (by decide))) cbImpl,
    fun k τ S f h => ?_⟩
  obtain ⟨k₁, a, b, c⟩ := univPiFinset τ (ℚ⟮ex (1 / (8 * M ^ 2))⟯ ⊔ k) S inferInstance (le_sup_left (b := k) (mem_adjoin_simple_self _ _))
    fun σ s => h σ fun a m => s a (le_sup_right (b := k) m)
  refine ⟨k₁, le_sup_right.trans a, b.2.1, c.trans ?_, fun σ s => ?_⟩
  · exact (Nat.mul_le_mul_right _ (finrank_sup_le _ k)).trans (le_of_eq (by ring))
  · obtain ⟨v, x, y⟩ := continuousLinearMapInProof τ k₁ σ b s
    exact ⟨v, x, coreConditionIff.2 ((coreConditionIff.1 (x.zModIdentity 3 M hM d3)).trans (coreConditionIff.1 (coreCondition d3 y)))⟩
end PureShimura.SymplecticEmbeddings
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura.SymplecticEmbeddings
open Matrix Complex SiegelModularVarieties SiegelModularVarieties.ThetaGaloisAction IntermediateField
open SiegelModularVarieties.MumfordTateBounds (snocLast subalgebraInProof ArithmeticActionSpanBoundCondition dvdMulRightDvdMulLeftGt isPrimitiveRoot_2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem subalgebraLeFinrank {g M : ℕ} (hM : 0 < M) (m₀ : M ≤ R₀) (univPiFinset : submoduleInProof_35 9 R₀ (PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.submoduleElim_6 g M)) : submoduleInProof_35 10 R₀ fun C => ∀ (k : snocLast) (τ : Pt g),
    FiniteDimensional ℚ k → (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ArithmeticActionCondition_5 σ τ) →
      ∃ k₁, subalgebraInProof M k₁ τ ∧ Module.finrank ℚ k₁ ≤ C * Module.finrank ℚ k := by
  obtain ⟨C, cbImpl, univPiFinset⟩ := univPiFinset
  have existsEqNegOfNatSmul : IsIntegral ℚ _ := ((isPrimitiveRoot_2 hM).isIntegral (by positivity)).tower_top
  have := adjoin.finiteDimensional existsEqNegOfNatSmul
  refine ⟨Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C, PureShimuraBounds.ValInvImpTheory.evalGtIdentity B₀ ((PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.finrankIdentity (isPrimitiveRoot_2 hM) (by positivity)).trans (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | with_reducible (first | apply PureShimuraBounds.ValInvImpTheory.ad B₀ | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity B₀ | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule B₀ | apply PureShimuraBounds.ValInvImpTheory.traceEqZero B₀ | apply PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.valuationBound_13) | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport B₀ (by decide))) cbImpl,
    fun k τ f h => ?_⟩
  obtain ⟨k₁, -, a, b⟩ := univPiFinset τ (ℚ⟮ex (1 / (8 * M ^ 2))⟯ ⊔ k) {τ} inferInstance (le_sup_left (b := k) (mem_adjoin_simple_self _ _))
    fun σ s => by
      obtain ⟨τ', u, γ, x, y⟩ := h σ fun a m => s a (le_sup_right (b := k) m)
      exact ⟨τ', u, γ, x, Finset.mem_singleton.2 y⟩
  refine ⟨k₁, a, b.trans ?_⟩
  rw [Finset.card_singleton, mul_one, mul_right_comm]
  exact Nat.mul_le_mul_right _ (finrank_sup_le _ _)
end PureShimura.SymplecticEmbeddings
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura.SymplecticEmbeddings
open Matrix Complex SiegelModularVarieties SiegelModularVarieties.ThetaGaloisAction IntermediateField
open SiegelModularVarieties.MumfordTateBounds (snocLast subalgebraInProof ArithmeticActionSpanBoundCondition dvdMulRightDvdMulLeftGt isPrimitiveRoot_2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem castBound (l2Impl : TendstoFilterCondition) (logLeMul : ModelSequenceOfBlowupsCondition) (dimInProof_3 : LieSubmoduleSubmoduleCondition) (dimInProof_2 : LieValuationPrimesCondition) (dimInProof_5 : LieSubmoduleSubmoduleCondition_3) (dbImpl : MumfordTateBounds.StdIntermediateFieldCondition) (f1 : ThetaFunctions.hcoordEach) {g : ℕ} (z₀ : PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.subringMvPolynomial g R₀) :
    submoduleInProof_35 25 R₀ (PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.submoduleDen g) := by
  obtain ⟨M, m₀, hM, -, ⟨_, 𝒯, bbImpl⟩, -, a, a₀, b, b₀, cbImpl⟩ := z₀.subMembership
  obtain ⟨C, c₀, dg⟩ := subalgebraLeFinrank B₀ hM m₀ (submoduleSubmoduleElim_3 B₀ l2Impl dbImpl f1 bbImpl hM m₀ z₀.io)
  obtain ⟨e, e₀, colLeSpan⟩ := z₀.colLeSpan
  obtain ⟨c, hc, c₁⟩ : ∃ c, (∀ x : ℕ, ((a * (C * x) ^ b + 2) ^ e + 2) ^ e ≤ (x + 2) ^ c) ∧ c ≤ PureShimuraBounds.A 25 R₀ :=
    ⟨_, fun x => powBoundInProof_201 (adjoinMembership (powBoundInProof_201 (adjoinMembership (mulLePow_21 (mvPolynomialGt a) (powBoundInProof_201 (mulLePow_21 (mvPolynomialGt C) mvPolynomialGt_2) b)) (mvPolynomialGt 2)) e) (mvPolynomialGt 2)) e, (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | with_reducible (first | apply PureShimuraBounds.ValInvImpTheory.ad B₀ | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity B₀ | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule B₀ | apply PureShimuraBounds.ValInvImpTheory.traceEqZero B₀ | apply PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.valuationBound_13) | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport B₀ (by decide))⟩
  refine ⟨c, c₁, fun k τ 𝔩 f s t m => ?_⟩
  obtain ⟨k₁, i, d⟩ := dg k τ f s
  obtain ⟨𝔥, N, h1, h2, h3, h4⟩ := cbImpl _ τ i.1 (finrankInProof_11 i)
  obtain ⟨m1, prodEqMul⟩ := (logLeMul g).2.2.2.2 τ i.1
  have n1 := ((dimInProof_5 g τ).2.1 _ h1).1
  have n2Impl := ((dimInProof_5 g τ).2.1 _ m1).1
  have mono : ∀ {x y : Lie g}, x ≤ y → submoduleSubmodule x τ ⊆ submoduleSubmodule y τ := fun l _ p =>
    ⟨p.1, Submodule.span_mono (Set.image_mono l) p.2⟩
  have w : submoduleSubmodule (SiegelModularVarieties.subDep τ) τ = submoduleSubmodule 𝔥 τ := ((((dimInProof_3 g _ τ n2Impl).2.2.2.1 _ n1).2 (mono (prodEqMul _ h1.2.2))).2 h2.le)
  obtain ⟨hPowBoundOneBound, oneMemPow, powBoundInProof, oneBound, mulBoundInProof_4⟩ := (dimInProof_2 g 𝔥 τ).1 n1
  obtain ⟨-, p1, p2⟩ := (dimInProof_2 g hPowBoundOneBound τ).2 powBoundInProof
  obtain ⟨-, q1Impl, q2Impl⟩ := (dimInProof_2 g 𝔩 τ).2 t
  obtain ⟨N₁, r1, r2⟩ := colLeSpan 𝔥 hPowBoundOneBound τ N n1 powBoundInProof.1 oneMemPow mulBoundInProof_4 p1 h3
  obtain ⟨N₂, addBound, zMod_4⟩ := colLeSpan hPowBoundOneBound 𝔩 τ N₁ powBoundInProof.1 t.1 (q2Impl _ τ powBoundInProof.1 (by rw [oneBound, ← w]; exact mono m))
    ((p2 _ τ n2Impl (by rw [oneBound, w])).trans (prodEqMul _ (((logLeMul g).2.2.1 𝔩 _).2 t.1.2.2))) q1Impl r2
  refine ⟨N₂, addBound.trans (le_trans ?_ (hc _)), zMod_4⟩
  gcongr
  refine r1.trans ?_
  gcongr
  refine h4.trans ?_
  gcongr
end PureShimura.SymplecticEmbeddings
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura.SymplecticEmbeddings
open Matrix Complex SiegelModularVarieties SiegelModularVarieties.ThetaGaloisAction
open SiegelModularVarieties.MumfordTateBounds (snocLast ArithmeticActionSpanBoundCondition StdIntermediateFieldCondition wEqZero dvdMulRightDvdMulLeftGt)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ} (k : snocLast) (τ : Pt g) {N N' : ℕ}
variable {k τ}
theorem submoduleSubmoduleElim_2 (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (logLeMul : ModelSequenceOfBlowupsCondition) (addBound_3 : LieSubmoduleCondition) (dimInProof_3 : LieSubmoduleSubmoduleCondition) (dimInProof_2 : LieValuationPrimesCondition) (dimInProof_5 : LieSubmoduleSubmoduleCondition_3) (mulVecLinArithmeticAction : SymplecticGroupSubDepCondition) (a1 : FromBlocksUCondition) (dbImpl : StdIntermediateFieldCondition)
    (c2 : ThetaFunctions.MatrixIntermediateFieldCondition) (f1 : ThetaFunctions.hcoordEach) {g : ℕ} (z₀ : PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.subringMvPolynomial g R₀) (z₁ : PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.subringMvPolynomial (subgroupInProof_4 g) R₀) : submoduleInProof_35 30 R₀ (PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.submoduleElim_5 g) := by
  obtain ⟨c, c₀, d1⟩ := castBound B₀ l2Impl logLeMul dimInProof_3 dimInProof_2 dimInProof_5 dbImpl f1 z₀
  obtain ⟨e, e₀, d2⟩ := castBound B₀ l2Impl logLeMul dimInProof_3 dimInProof_2 dimInProof_5 dbImpl f1 z₁
  obtain ⟨C, C₀, d3⟩ := submoduleSubmoduleElim B₀ l1 l2Impl dbImpl c2 f1 z₀
  obtain ⟨c', hc, c₁⟩ : ∃ c, (∀ x : ℕ, (C * x + 2) ^ e ≤ (x + 2) ^ c) ∧ c ≤ PureShimuraBounds.A 29 R₀ :=
    ⟨_, fun x => powBoundInProof_201 (adjoinMembership (mulLePow_21 (mvPolynomialGt C) mvPolynomialGt_2) (mvPolynomialGt 2)) e, (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | with_reducible (first | apply PureShimuraBounds.ValInvImpTheory.ad B₀ | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity B₀ | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule B₀ | apply PureShimuraBounds.ValInvImpTheory.traceEqZero B₀ | apply PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.valuationBound_13) | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport B₀ (by decide))⟩
  refine ⟨c' + c, (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | with_reducible (first | apply PureShimuraBounds.ValInvImpTheory.ad B₀ | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity B₀ | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule B₀ | apply PureShimuraBounds.ValInvImpTheory.traceEqZero B₀ | apply PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.valuationBound_13) | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport B₀ (by decide)), fun k τ 𝔩 ⟨f, o⟩ t m => ?_⟩
  have sf : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ArithmeticActionCondition_5 σ τ := fun σ s => by
    obtain ⟨v, hvImpl⟩ := o σ s
    exact ⟨τ, v, 1, hvImpl, by rw [(l2Impl g).1, show derivationInProof (1 : submoduleAddSubmonoid g).1 = 1 from matrixEqOne_17, ((l2Impl g).2.2.1 τ).1]⟩
  obtain ⟨n, n1, n0, n2Impl⟩ := d1 k τ 𝔩 f sf t m
  obtain ⟨k', k1Impl, k2Impl, k3, o'⟩ := d3 k τ {τ} f fun σ s => by simpa only [Finset.mem_singleton, ArithmeticActionCondition_5] using sf σ s
  rw [Finset.card_singleton, mul_one] at k3
  obtain ⟨b, b0Impl, b1Impl, b2Impl⟩ : ∃ b, 0 < b ∧ b ≤ (Module.finrank ℚ k + 2) ^ c' ∧
      ∀ N, 0 < N → ∀ A, derivationInProof A ∈ 𝔩 → b • A ∈ submoduleMvPowerSeries k τ N := by
    by_contra! hn
    choose! F subfieldInProof_4 A hA hF using hn
    have p : 0 < ∏ b ∈ Finset.Icc 1 ((Module.finrank ℚ k + 2) ^ c'), F b :=
      Finset.prod_pos fun b h => subfieldInProof_4 b (Finset.mem_Icc.1 h).1 (Finset.mem_Icc.1 h).2
    obtain ⟨b, b0Impl, b1Impl, b2Impl⟩ := polynomialIdentity_2 l1 l2Impl logLeMul addBound_3 mulVecLinArithmeticAction a1 k1Impl (fun τ 𝔩 => d2 k' τ 𝔩 k2Impl) o' t m p
    replace b1Impl := b1Impl.trans ((Nat.pow_le_pow_left (Nat.add_le_add_right k3 2) e).trans (hc _))
    exact hF b b0Impl b1Impl (xMembershipActionLe p (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.2 ⟨b0Impl, b1Impl⟩)) (b2Impl _ (hA b b0Impl b1Impl)))
  refine ⟨b * n, by rw [pow_add]; exact Nat.mul_le_mul b1Impl n1, ⟨by positivity, fun A => ?_⟩, fun A a N h0 =>
    existsAddSubgroupClosure l1 l2Impl t.1.1 ?_⟩
  · obtain ⟨B, p, q⟩ := n2Impl (b • A)
    refine ⟨B, p, fun Y y => ?_⟩
    rw [← q Y y, show derivationInProof (b • A) = _ from mapApplyMatrixEq_2 b A, smul_smul, Nat.cast_mul, mul_comm (b : ℚ)]; rfl
  · rw [mul_comm, mul_smul]; exact nsmul_mem (b2Impl N h0 A a) _
end PureShimura.SymplecticEmbeddings
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura.SymplecticEmbeddings.FactPrimeTwoIntroLeftTheory
open Matrix BinaryPolynomialImpl Filter Topology IntermediateField
open SiegelModularVarieties (matrixSymplecticGroup Pt idealMvPowerSeries_2 ofRealIdentity derivationInProof)
theorem submoduleSubmoduleIdeal (a3 : SiegelModularVarieties.CoreConditionToRCondition) (univPiFinset : AdelicGaloisAction.ArithmeticActionSpanBoundCondition) (coeffIffRange : CoreConditionCondition) (matrixInProof_26 : AdelicGaloisAction.ValuationPrimesExpSymCondition) (algebraMapEqSingle : SubfieldSubringCondition_2) (S : EvenAevalIdentityValuationData) (D : Dt) {g : ℕ} (z₀ : PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.subringMvPolynomial g R₀) :
    submoduleInProof_35 9 R₀ (PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.submoduleIdeal S D g) := by
  obtain ⟨M, m₀, hM, d₀, -, a1, -⟩ := z₀.subMembership
  obtain ⟨ζ, ⟨existsEqNegOfNatSmul, mk⟩, z₁⟩ : ∃ ζ, PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.submoduleIdeal_2 g ζ ∧ Module.finrank ℚ ℚ⟮ζ⟯ ≤ 2 * M ^ 2 := ⟨_, submoduleIdeal_3 hM (dvd_trans ⟨4, rfl⟩ d₀) a1,
    PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.finrankIdentity (by exact_mod_cast SiegelModularVarieties.MumfordTateBounds.isPrimitiveRoot (n := 2 * M ^ 2) (by positivity)) (by positivity)⟩
  obtain ⟨_, algebraMapEqSingle⟩ := algebraMapEqSingle D g
  have := adjoin.finiteDimensional existsEqNegOfNatSmul
  refine ⟨Module.finrank ℚ ℚ⟮ζ⟯, z₁.trans (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | with_reducible (first | apply PureShimuraBounds.ValInvImpTheory.ad B₀ | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity B₀ | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule B₀ | apply PureShimuraBounds.ValInvImpTheory.traceEqZero B₀ | apply PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory.valuationBound_13) | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport B₀ (by decide)), fun y U ρ τ i un k hk => ?_⟩
  have := hk.2.1
  refine ⟨ℚ⟮ζ⟯ ⊔ k, le_sup_right, inferInstance, finrank_sup_le _ k, fun σ s => ?_⟩
  obtain ⟨u, mu⟩ := (univPiFinset D _ k y hk).2.1 σ fun a m => s a (le_sup_right (b := k) m)
  obtain ⟨τ', v, mv, c3Impl⟩ := mk σ (s _ (le_sup_left (b := k) (mem_adjoin_simple_self _ _))) τ un.re.2.1
  obtain ⟨U', ρ', re, caImpl, d, p, H⟩ := coeffIffRange S D g U ρ σ y y u τ τ' v un.re mu mv c3Impl
  obtain ⟨u', mu', valuationEqOne_8⟩ := (S.C D).inv _ _ _ _ mu
  obtain ⟨⟨v', hCardEqBy_5, lieLeNorm⟩, en⟩ := a3 g σ τ τ' v mv
  choose V Vleft Vright _ using fun (l : ℕ) (_ : Fact l.Prime) => subringMatrixMembership l mv.zModIdentity hCardEqBy_5.zModIdentity lieLeNorm
  choose w w1Impl w2Impl submoduleExpSym using fun (l : ℕ) (_ : Fact l.Prime) =>
    subringMatrixMembership l ((S.C D).wf _ _ _ _ mu).2.2.2.1 ((S.C D).wf _ _ _ _ mu').2.2.2.1 valuationEqOne_8
  have c1 := matrixInProof_26 _ _ _ _ _ _ mu un.re.1
  have c2 := matrixInProof_26 _ _ _ _ _ _ mu' un.re.1
  have f := Nat.fact_prime_two
  have le : U ≤ U' := fun x m => xMemU_2 (K := ℚ_[2]) (by
    have := aevalIff_3 (w2Impl 2 f) caImpl _ (aevalIff_3 (submoduleExpSym 2 f) c2 _ (Submodule.subset_span ⟨x, m, rfl⟩))
    rwa [mulVec_mulVec, Units.mul_inv, one_mulVec] at this)
  obtain ⟨γ, hγ⟩ := totalDegreeEqAeval (V 2 f)
  have k : ∀ b ∈ rulesImpl U ρ i, (∀ l h, (V l h).1 * matrixInProof_10 _ b = matrixInProof_10 _ (γ.1 * b * γ⁻¹.1) * (V l h).1) ∧
      matrixInProof_10 ℝ (γ.1 * b * γ⁻¹.1) * ofRealIdentity τ' = ofRealIdentity τ' * matrixInProof_10 ℝ (γ.1 * b * γ⁻¹.1) := fun b m => by
    obtain ⟨b', k1Impl, k2Impl⟩ := en b ((algebraMapEqSingle y U ρ τ i un).cBImpl b m).1.symm
    rw [hγ b b' (prodEqZero (Vright 2 f) k1Impl)]
    exact ⟨fun l h => prodEqZero (Vright l h) k1Impl, k2Impl.symm⟩
  refine ⟨⟨τ', ρ', γ, fun l h => V l h, fun l h => w l h, ⟨un.re.1, re.2.1, re.2.2.1.mono le,
    fun x m => ⟨(re.2.2.2.1 x (le m)).1, fun x' m' => (re.2.2.2.1 x (le m)).2 x' (le m')⟩,
    re.2.2.2.2.imp fun r h => ⟨h.1, fun x m => h.2 x (Submodule.span_mono (Set.image_mono le) m)⟩⟩,
    fun b m => ⟨(k b m).2, (hγ _ _ ?_).symm⟩, fun l h => ⟨Vleft l h, w1Impl l h⟩, fun l h b m => (k b m).1 l h,
    fun l h x m => ⟨⟨aevalIff_3 (w2Impl l h) c1 x m, aevalIff_3 (submoduleExpSym l h) c2 x m⟩, valuationLtOne_9 (w2Impl l h) (Vright l h) caImpl p H x m⟩⟩, v, mv⟩
  have e : ringHomEqSupport (V 2 f)⁻¹.1 * ringHomEqSupport (V 2 f).1 = 1 := by rw [← totalDegreeLeC, Units.mul_inv, singleEqDiagonal_2]
  rw [matrixIdentity_181, matrixIdentity_181, ← one_mul ((V 2 f).1 * _), ← one_mul (ringHomEqSupport _ * (V 2 f).1), ← e, mul_assoc, mul_assoc, ← mul_assoc (ringHomEqSupport (V 2 f).1),
    cenImpl mv (Vright 2 f), ← mul_assoc (ringHomEqSupport (V 2 f).1), mulIdentity_222 ((k b m).1 2 f) rfl rfl, mul_assoc]
end PureShimura.SymplecticEmbeddings.FactPrimeTwoIntroLeftTheory
end
end
