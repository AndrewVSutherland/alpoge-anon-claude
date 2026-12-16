module

public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.EntropyEstimates.ScaleWindowEstimates.IdealInclusion
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxProfiles.RationalPointProperty.IsRatLeDist
public import P.ResidueBoxProfiles.RationalPointProperty.DistEqCone
public import P.ResidueGeometry.SplittingSteps.FinitePlaceEqFinrank
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.ExactModel
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Isomorphic

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.RpowMulNatCastRevTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

private theorem rationalPointFam_4 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type}
    [∀ α, Fintype (Γ α)] {S δ : ℝ} (hS : 100 ≤ S) (hSBound_5 : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) (ω : TotalDegreeRegularCondition)
    (hΛ : S ^ 70 ≤ ω.Λ) (hN : (Fintype.card σ : ℝ) ≤ S) {F : ∀ α, FamImpl w (Γ α)} {R D o : ℝ}
    (hRS : R ≤ S) (hDS : D ≤ S) (h : ∀ α, FamilyOperations.RationalPointInProof (F α) R D o) :
    FamilyOperations.RationalPointInProof (FamImpl.productSubmodules F) (Fintype.card σ * R + δ)
      (Fintype.card σ * D + 2 * 10 ^ 5 * Fintype.card σ * (Fintype.card σ * R + 1) * Real.log S)
      (Fintype.card σ * o + δ) := by
  intro X hX
  have singleInProof_50 : ∀ α, IsUniformLocal fun o => X o α := fun α =>
    ((iffCardSubmoduleIndep (E := fun α o => X o α)).1 hX).1 α
  have h' : ∀ α, ∃ v, IsRat w.d v R D ∧ dist v ((F α).Y fun o => X o α) ≤ o := fun α => h α _ (singleInProof_50 α)
  choose u hu hdu using h'
  obtain ⟨v, hvImpl, hRangeNotMem, -⟩ := isRatLeDist_2 w.bGt ω hS hSBound_5 hδ₁ Finset.univ
    (by rw [Finset.card_univ]; exact hN) (u := u) (R := fun _ => R) (B := fun _ => D)
    (fun i _ => hu i) (fun _ _ => hRS) (fun _ _ => hDS) hΛ
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hvImpl hRangeNotMem
  refine ⟨v, hvImpl, ?_⟩
  have hsum : dist (boxSum Finset.univ u) (boxSum Finset.univ fun α => (F α).Y fun o => X o α) ≤
      Fintype.card σ * o := by
    refine (distBound_7 _ _ _).trans ?_
    calc ∑ α, dist (u α) ((F α).Y fun o => X o α) ≤ ∑ _α : σ, o := Finset.sum_le_sum fun α _ => hdu α
      _ = Fintype.card σ * o := by simp
  have htriImpl := dist_triangle v (boxSum Finset.univ u) (boxSum Finset.univ fun α => (F α).Y fun o => X o α)
  show dist v (boxSum Finset.univ fun α => (F α).Y fun o => X o α) ≤ Fintype.card σ * o + δ
  linarith

private theorem rationalPointGtFam_2 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ Γ : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Γ] {Q : σ → ℕ} [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α))
    (wt : σ → ℝ≥0) (K : ℝ) (hK : 1 ≤ K) (hN : (Fintype.card σ : ℝ) ≤ K) (hwt : ∀ α, (wt α : ℝ) ≤ K)
    (c : ℝ≥0) (hc : (c : ℝ) ≤ 4) (g : Γ → ∀ α, ZMod (Q α)) (hg : SubmoduleCondition_3 g)
    (hG : 10 ^ 12 ≤ sc.G) (hKG : 100 * K ^ 3 ≤ sc.G) (hΛ : sc.G ^ 2240 ≤ sc.ω.Λ) :
    FamilyOperations.RationalPointInProof (FamImpl.smul c (FamilyOperations.comapSubmodule g hg (FamImpl.productSubmodules fun α => FamImpl.smul (wt α) (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)))
      (sc.G ^ 2) (sc.G ^ 20) (9 * K ^ 2 * (sc.e + (sc.G ^ 2)⁻¹)) := by
  set G := sc.G with hGdef
  set δ : ℝ := (G ^ 2)⁻¹ with hAddIdentity_8
  have hG1Impl : 1 ≤ G := by linarith
  have hG0Impl : 0 < G := by linarith
  have inlInr : 0 ≤ (Fintype.card σ : ℝ) := Nat.cast_nonneg _
  have he0 : 0 < sc.e := sc.valuePos
  have hValueNonneg : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hG1Impl)
  have hL0Impl : 0 ≤ Real.log (G ^ 16) := Real.log_nonneg (one_le_pow₀ hG1Impl)
  have hL : Real.log (G ^ 16) ≤ 16 * G := by
    rw [Real.log_pow]; push_cast; linarith [Real.log_le_sub_one_of_pos hG0Impl]
  have hKInclusion : K ^ 2 ≤ K ^ 3 := by nlinarith
  have hK2 : 100 * K ^ 2 ≤ G := by linarith
  have hMulNonneg_7 : K ≤ G := by nlinarith
  have hpowImpl : ∀ a b : ℕ, a ≤ b → G ^ a ≤ G ^ b := fun a b h => pow_le_pow_right₀ hG1Impl h
  have hstepImpl : ∀ a b : ℕ, a < b → 10 ^ 12 * G ^ a ≤ G ^ b := fun a b h =>
    calc 10 ^ 12 * G ^ a ≤ G * G ^ a := mul_le_mul_of_nonneg_right hG (by positivity)
      _ = G ^ (a + 1) := by ring
      _ ≤ G ^ b := hpowImpl _ _ h
  have hG2Impl : G ≤ G ^ 2 := by simpa using hpowImpl 1 2 (by norm_num)
  have hPowEqOneLePow_76 : 1 ≤ G ^ 2 := one_le_pow₀ hG1Impl
  have hPowEqLeSelfPow_18 : G ≤ G ^ 16 := by simpa using hpowImpl 1 16 (by norm_num)
  have hr : FamilyOperations.ElimBoundHRData (G ^ 16) (G ^ 2) δ :=
    { hPowLeS := by linarith
      hPowBound_6 := (by linarith : (10 : ℝ) ^ 9 ≤ G).trans hG2Impl
      hSBound := hpowImpl 2 16 (by norm_num)
      hPowLeS_2 := by  rw [← pow_mul]
      hLe_9 := le_of_eq (one_div _)
      hOneBound := hδ1
      elimBound := ⟨sc.ω, by rw [← pow_mul]; exact (hpowImpl _ _ (by norm_num)).trans hΛ⟩ }
  have mDifferentiableAt : G ≤ G ^ 16 / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num)]
    have := hstepImpl 1 16 (by norm_num)
    simp only [pow_one] at this
    linarith
  have h1 : ∀ α, FamilyOperations.RationalPointInProof (FamImpl.smul (wt α) (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (K * G + 1)
      (K * G + (G ^ 2) ^ 6 * Real.log (G ^ 16)) (K * sc.e + δ) := by
    intro α
    have hw := hwt α
    refine FamilyOperations.rationalPoint (FamilyOperations.rationalPointSmul hr (wt α) (by linarith) hG2Impl mDifferentiableAt
      (fun X hX => (J α).toNeZeroSubmoduleZModDigitsData.approx X hX)) ?_ ?_ ?_
    · have := mul_le_mul_of_nonneg_right hw hG0Impl.le; linarith
    · have := mul_le_mul_of_nonneg_right hw hG0Impl.le; linarith
    · have := mul_le_mul_of_nonneg_right hw he0.le; linarith
  have logMax_19 : (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ 16 * G ^ 13 :=
    calc (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ (G ^ 2) ^ 6 * (16 * G) := mul_le_mul_of_nonneg_left hL (by positivity)
      _ = 16 * G ^ 13 := by ring
  have hPowIdentity_543 : K * G ≤ G ^ 2 := by nlinarith
  have hR1 : K * G + 1 ≤ G ^ 16 := by linarith [hstepImpl 2 16 (by norm_num)]
  have hD1 : K * G + (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ G ^ 16 := by
    linarith [hstepImpl 2 16 (by norm_num), hstepImpl 13 16 (by norm_num)]
  have h2 := rationalPointFam_4 (S := G ^ 16) (δ := δ) hr.hPowLeS
    (by rw [one_div]; exact inv_anti₀ (by positivity) (hpowImpl 2 16 (by norm_num))) hδ1 sc.ω
    (by rw [← pow_mul]; exact (hpowImpl _ _ (by norm_num)).trans hΛ) (by linarith) hR1 hD1 h1
  have h3 := FamilyOperations.rationalPointComapSubmodule hg h2

  have hK0 : 0 ≤ K := by linarith
  have hMulEqMulNonneg_23 : 0 ≤ K * G := mul_nonneg hK0 hG0Impl.le
  have hFinrankEqBy_3 : 10 ^ 12 * G ≤ G ^ 2 := by simpa using hstepImpl 1 2 (by norm_num)
  have hPowEqHstep_2 : (10 : ℝ) ^ 12 ≤ G ^ 2 := by simpa using hstepImpl 0 2 (by norm_num)
  have hPowEqMulLeMulOfNonnegRight_13 : 100 * (K ^ 2 * G) ≤ G ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hK2 hG0Impl.le]
  have realInProof_33 : (Fintype.card σ : ℝ) * (K * G + 1) ≤ K * (K * G + 1) := mul_le_mul_of_nonneg_right hN (by linarith)
  have hR2Impl : (Fintype.card σ : ℝ) * (K * G + 1) + δ ≤ G ^ 2 / 100 + G + 1 := by linarith
  have hCardIdentity_99 : (Fintype.card σ : ℝ) * (K * G + 1) + δ ≤ G ^ 2 := by linarith
  have hSumNonnegIdentity_19 : 0 ≤ (G ^ 2) ^ 6 * Real.log (G ^ 16) := mul_nonneg (by positivity) hL0Impl
  have hA : (Fintype.card σ : ℝ) * (K * G + (G ^ 2) ^ 6 * Real.log (G ^ 16)) ≤ K * (K * G + 16 * G ^ 13) :=
    mul_le_mul hN (by linarith) (by linarith) hK0
  have hCardEqBy_42 : 0 ≤ (Fintype.card σ : ℝ) * (K * G + 1) + 1 := by
    have := mul_nonneg inlInr (by linarith : (0 : ℝ) ≤ K * G + 1); linarith
  have hB0 : (Fintype.card σ : ℝ) * (K * G + 1) + 1 ≤ G ^ 2 := by linarith
  have hB : 2 * 10 ^ 5 * (Fintype.card σ : ℝ) * ((Fintype.card σ : ℝ) * (K * G + 1) + 1) * Real.log (G ^ 16) ≤ 2 * 10 ^ 5 * K * G ^ 2 * (16 * G) :=
    mul_le_mul (mul_le_mul (by linarith) hB0 hCardEqBy_42 (mul_nonneg (by norm_num) hK0)) hL hL0Impl
      (mul_nonneg (mul_nonneg (by norm_num) hK0) (by positivity))
  have hPowEqBy_478 : K * G ^ 13 ≤ G ^ 14 := by
    have := mul_le_mul_of_nonneg_right hMulNonneg_7 (by positivity : (0 : ℝ) ≤ G ^ 13); linarith
  have hPowEqBy_782 : K * G ^ 3 ≤ G ^ 4 := by
    have := mul_le_mul_of_nonneg_right hMulNonneg_7 (by positivity : (0 : ℝ) ≤ G ^ 3); linarith
  have hD2Impl : (Fintype.card σ : ℝ) * (K * G + (G ^ 2) ^ 6 * Real.log (G ^ 16)) + 2 * 10 ^ 5 * (Fintype.card σ : ℝ) * ((Fintype.card σ : ℝ) * (K * G + 1) + 1) * Real.log (G ^ 16) ≤
      G ^ 16 / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num)]
    linarith [hstepImpl 14 16 (by norm_num), hstepImpl 4 14 (by norm_num), hstepImpl 2 14 (by norm_num)]
  have hCardNonneg : 0 ≤ (Fintype.card σ : ℝ) * (K * G + (G ^ 2) ^ 6 * Real.log (G ^ 16)) + 2 * 10 ^ 5 * (Fintype.card σ : ℝ) * ((Fintype.card σ : ℝ) * (K * G + 1) + 1) * Real.log (G ^ 16) := by
    have := mul_nonneg inlInr (by linarith : (0 : ℝ) ≤ K * G + (G ^ 2) ^ 6 * Real.log (G ^ 16))
    have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 * 10 ^ 5) inlInr) hCardEqBy_42) hL0Impl
    linarith
  have h4 := FamilyOperations.rationalPointSmul hr c (by linarith) hCardIdentity_99 hD2Impl h3
  refine FamilyOperations.rationalPoint h4 ?_ ?_ ?_
  · have := mul_nonneg inlInr (by linarith : (0 : ℝ) ≤ K * G + 1)
    have := mul_le_mul_of_nonneg_right hc (by linarith : (0 : ℝ) ≤ (Fintype.card σ : ℝ) * (K * G + 1) + δ)
    linarith
  · have := mul_le_mul_of_nonneg_right hc hCardNonneg
    linarith [hstepImpl 16 20 (by norm_num), hstepImpl 13 20 (by norm_num)]
  · have hSqrtEqMulNonneg_3 : 0 ≤ K * sc.e + δ := by have := mul_nonneg hK0 he0.le; linarith
    have hO : (Fintype.card σ : ℝ) * (K    * sc.e + δ) ≤ K * (K * sc.e + δ) := mul_le_mul_of_nonneg_right hN hSqrtEqMulNonneg_3
    have hO1 : 0 ≤ (Fintype.card σ : ℝ) * (K * sc.e + δ) + δ := by have := mul_nonneg inlInr hSqrtEqMulNonneg_3; linarith
    have := mul_le_mul_of_nonneg_right     hc hO1
    have hPowIdentity_199 : K ≤ K ^ 2 := by nlinarith
    have h1K : 1 ≤ K ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right     hPowIdentity_199 hValueNonneg.le
    have := mul_le_mul_of_nonneg_right     h1K hValueNonneg.le
    have := mul_nonneg (by positivity :    (0 : ℝ) ≤ K ^ 2) he0.le
    linarith

theorem rationalPointGe : ∃ c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), padicAlgCl c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ κ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (ϖ : ℝ≥0) (R : ℕ), sc.T ≤ ϖ → (ϖ : ℝ) ≤ g.β * sc.T → (ϖ : ℝ) * sc.G ^ 2 ≤ R →
      (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], UnivFilterCondition_2 ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (J : ∀ i, w.AtTopMeasureCondition sc (Q i) a) (v : SpecAlgebraicClosureCarrier),
      FamilyOperations.RationalPointInProof (FamImpl.smul (padicIntDistinct v) (famInProof_7 (κ := κ) J v)) (R / ϖ) (sc.G ^ 20) (ResidueFamilyEstimates.oneInProof sc 2) := by
  refine ⟨3000, ?_⟩
  intro w sc g hE Θ hΘ hPowBound_3 κ m hm hMBound_6 hLe_51 ϖ R hByIdentity_8 _ hR _ Q _ _ _ a J v
  have hT : 100 ≤ sc.T := sc.tEqLeSelfPowLe
  have hIndepGt : sc.T ≤ sc.G := sc.maxBound
  have hT0Impl : 0 < sc.T := by linarith
  have hOneStrictBound_2 : 1 ≤ Θ := by linarith
  have hPowEqHc : ∀ k : ℕ, k ≤ 3000 → Θ ^ k ≤ sc.G := fun k hk =>
    ((pow_le_pow_right₀ hOneStrictBound_2 hk).trans hPowBound_3).trans hIndepGt
  set K : ℝ := 2 * Θ ^ 2 with hLogIdentity_4
  have hK1 : 1 ≤ K := by nlinarith
  have hG : 10 ^ 12 ≤ sc.G := by
    have h6Impl : (100 : ℝ) ^ 6 ≤ Θ ^ 6 := pow_le_pow_left₀ (by norm_num) hΘ 6
    have := hPowEqHc 6 (by norm_num)
    norm_num at h6Impl ⊢
    linarith
  have hKG : 100 * K ^ 3 ≤ sc.G := by
    have hTBound_3 : 800 ≤ Θ ^ 2 := by nlinarith
    calc 100 * K ^ 3 = 800 * Θ ^ 6 := by rw [hLogIdentity_4]; ring
      _ ≤ Θ ^ 2 * Θ ^ 6 := mul_le_mul_of_nonneg_right hTBound_3 (by positivity)
      _ = Θ ^ 8 := by ring
      _ ≤ sc.G := hPowEqHc 8 (by norm_num)
  have hG1Impl : 1 ≤ sc.G := by linarith
  have hΛ : sc.G ^ 2240 ≤ sc.ω.Λ := (pow_le_pow_right₀ hG1Impl (by norm_num)).trans hE.hPowBound
  have hcard : (Fintype.card (matrixInProof_2 κ m) : ℝ) ≤ K := by
    have e : (Fintype.card (matrixInProof_2 κ m) : ℝ) = (κ : ℝ) * ((m : ℝ) + 1) := by
      simp [matrixInProof_2, Fintype.card_prod, Fintype.card_fin]
    rw [e, hLogIdentity_4]
    have := mul_le_mul hLe_51 (by linarith : (m : ℝ) + 1 ≤ Θ + 1) (by positivity) (by linarith)
    nlinarith
  have hwt : ∀ α : matrixInProof_2 κ m, ((((m : ℝ≥0) - (α.2 : ℕ)) : ℝ≥0) : ℝ) ≤ K := by
    intro α
    have h1 : ((m : ℝ≥0) - (α.2 : ℕ)) ≤ (m : ℝ≥0) := tsub_le_self
    have h2 : ((((m : ℝ≥0) - (α.2 : ℕ)) : ℝ≥0) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1
    nlinarith
  have algebraMapInProof_149 : (padicIntDistinct v : ℝ) ≤ 4 := by cases v <;> norm_num [padicIntDistinct]
  have key : FamilyOperations.RationalPointInProof (FamImpl.smul (padicIntDistinct v) (famInProof_7 (κ := κ) J v)) (sc.G ^ 2) (sc.G ^ 20)
      (9 * K ^ 2 * (sc.e + (sc.G ^ 2)⁻¹)) := by
    cases v with
    | none =>
      exact rationalPointGtFam_2 (Γ := AffineHeightSubfieldCondition (κ := κ) Q) (fun α : matrixInProof_2 κ m => J (Fin.rev α.2)) _ K hK1 hcard hwt _
        algebraMapInProof_149 matrixZMod_12 (cardOfBijectiveCardCongrGt bijectiveMatrixZMod) hG hKG hΛ
    | some b =>
      exact rationalPointGtFam_2 (Γ := AffineHeightSubfieldCondition (κ := κ) Q) (fun α : matrixInProof_2 κ m => J α.2) _ K hK1 hcard hwt _
        algebraMapInProof_149 (existsEquivPerm b) (cardOfBijectiveCardCongrGt (bijectiveInProof b)) hG hKG hΛ
  have hValueNeZero_16 : (0 : ℝ) < ϖ := by linarith
  have emptyInProof_10 : sc.G ^ 2 ≤ (R : ℝ) / ϖ := by
    rw [le_div_iff₀ hValueNeZero_16]; linarith
  have he : sc.e ≤ 1 / sc.T := sc.addLeLog
  have hTBound_4 : (sc.G ^ 2)⁻¹ ≤ 1 / sc.T := by
    rw [one_div]; exact inv_anti₀ hT0Impl (by nlinarith)
  have hsum : 9 * K ^ 2 * (sc.e + (sc.G ^ 2)⁻¹) ≤ 72 * Θ ^ 4 / sc.T := by
    have h1 : sc.e + (sc.G ^ 2)⁻¹ ≤ 2 / sc.T := by
      rw [show (2 : ℝ) / sc.T = 1 / sc.T + 1 / sc.T by ring]; linarith
    calc 9 * K ^ 2 * (sc.e + (sc.G ^ 2)⁻¹) ≤ 9 * K ^ 2 * (2 / sc.T) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 72 * Θ ^ 4 / sc.T := by rw [hLogIdentity_4]; ring
  have hErrBound : 72 * Θ ^ 4 / sc.T ≤ ResidueFamilyEstimates.oneInProof sc 2 := by
    unfold ResidueFamilyEstimates.oneInProof
    set y : ℝ := sc.T ^ ((1 / 3 : ℝ) ^ 2) with hy
    have hy0 : 0 < y := Real.rpow_pos_of_pos hT0Impl _
    have hPowEqBy_35 : y ^ 9 = sc.T := by
      rw [hy, ← Real.rpow_mul_natCast hT0Impl.le]; norm_num
    have hSubfieldIdentity_9 : Θ ≤ y := by
      have h9Impl : Θ ^ 9 ≤ y ^ 9 := by rw [hPowEqBy_35]; exact (pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)).trans hPowBound_3
      exact (pow_le_pow_iff_left₀ (by linarith) hy0.le (by norm_num)).1 h9Impl
    rw [Real.rpow_neg hT0Impl.le, ← hy, div_le_iff₀ hT0Impl, ← hPowEqBy_35]
    have h8Impl : Θ ^ 8 ≤ y ^ 8 := pow_le_pow_left₀ (by linarith) hSubfieldIdentity_9 8
    have h4 : 72 * Θ ^ 4 ≤ Θ ^ 8 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hΘ 4]
    calc 72 * Θ ^ 4 ≤ y ^ 8 := h4.trans h8Impl
      _ = y⁻¹ * y ^ 9 := by rw [show y ^ 9 = y * y ^ 8 by ring, ← mul_assoc, inv_mul_cancel₀ hy0.ne', one_mul]
  exact FamilyOperations.rationalPoint key emptyInProof_10 le_rfl (hsum.trans hErrBound)

end ArtinLSeries.Filter.RpowMulNatCastRevTheory
