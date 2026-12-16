module

public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.EntropyEstimates.ScaleWindowEstimates.SubmoduleMatrix
public import P.EntropyEstimates.ScaleWindowEstimates.FactorialLeExp
public import P.EntropyEstimates.ScaleWindowEstimates.ExpMulPos
public import P.EntropyEstimates.ScaleWindowEstimates.ExistsTopBound
public import P.EntropyEstimates.ScaleWindowEstimates.LogLeMax
public import P.LogMeasureWeights.WeightFamilyBounds.DistEqFinrankZMod

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.PowLeOfLeOneInvAntiTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

theorem polynomialNeNum (hH : NeZeroMeasurableConditionCondition) (c₁ : ℕ) : ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), padicAlgCl c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl hMap : ℕ),
      PairFilterLogUpdateCommData C c sc g ε Θ r κ m N ϖ i₀ kl hMap →
    ∀ 𝓔 : Finset (matrixInProof_2 κ m → ℤ), Function.Injective (matrixInProof_47 𝓔 N) →
    ∀ qInProof : ℝ, (∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ qInProof) → Real.log qInProof ≤ Θ ^ 2 →
    ∀ matrixInProof_958 : Fin (m + 1) → ℕ, (∀ i, Real.log (matrixInProof_958 i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∃ (Q₂ : Fin (m + 1) → ℕ) (_ : ∀ i, NeZero (Q₂ i)) (K : ∀ α : matrixInProof_2 κ m, FamImpl w (ZMod (Q₂ α.2))),
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, qInProof * sc.T ^ c ≤ Q i) → (∀ i, Q i ≤ matrixInProof_958 i) →
    ∀ J : ∀ α : matrixInProof_2 κ m, w.AtTopMeasureCondition sc (Q α.2) (icoIndicator_2 g i₀ kl hMap α),
    ∀ (B : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q) (X : MixedSampleSpace → CoeffEvalCondition 𝓔 N) (D : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q₂),
      IsUniformLocal (fun o => (B o, X o, D o)) →
      dist ((FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y (fun o => zMod_19 1 (B o) (X o)) ⊞₂
          entropyFiltration w.A.toGaussianGeometry D)
        ((FamImpl.productSubmodules K).Y (fun o => zMod_19 1 (fun α => D o α + (((B o α).val : ℕ) : ZMod (Q₂ α.2))) (X o)) ⊞₂
          entropyFiltration w.A.toGaussianGeometry D) ≤ (sc.T ^ c₁)⁻¹ := by

  classical
  obtain ⟨algebraMapInProof, hL⟩ := PowLeOfLeOneCeilPosTheory.existsTopBound hH (c₁ + 2)
  refine ⟨0, algebraMapInProof + 4 * c₁ + 40, ?_⟩
  intro C c _ hc w sc g hE ε Θ r κ m N _ ϖ i₀ kl hMap hS 𝓔 _ qInProof matrixInProof_955 _ matrixInProof_958 isMaximalInProof_12
  obtain ⟨hR, hbig, -, -⟩ := hE
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hβ : 1 ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans hR.2.2.2.1
  have hAlgebraMapLeT : algebraMapInProof ≤ c := by omega
  have injectiveAlgebraMap_25 : ParWidthFactorialBoundTestData algebraMapInProof sc g := ParWidthFactorialBoundTestData.mono hAlgebraMapLeT hR
  have hAlgebraMapIdentity_254 : (g.β * sc.T) ^ algebraMapInProof ≤ sc.G :=
    (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hβ coefficientNormInProof) hAlgebraMapLeT).trans hbig
  have hPowEqHc_2 : sc.T ^ (1 / 1000 : ℝ) / 2 ≤ sc.T / 2 := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      simpa using Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
    linarith
  have hNeZeroEqLtOfLtOfLe : ∀ i, NeZero (max (matrixInProof_958 i) 1) := fun i => ⟨(Nat.lt_of_lt_of_le Nat.one_pos (le_max_right _ _)).ne'⟩
  have logInProof_153 : ∀ i, Real.log ((max (matrixInProof_958 i) 1 : ℕ) : ℝ) ≤ sc.T / 2 := by
    intro i
    rcases le_total (matrixInProof_958 i) 1 with h | h
    · rw [max_eq_right h, Nat.cast_one, Real.log_one]; linarith
    · rw [max_eq_left h]; exact (isMaximalInProof_12 i).trans hPowEqHc_2
  have hex := fun i => @hL w sc g injectiveAlgebraMap_25 hAlgebraMapIdentity_254 (max (matrixInProof_958 i) 1) (hNeZeroEqLtOfLtOfLe i) (logInProof_153 i)
  choose hG he Q₂ hQ₂ h4 hLogLePow_20 sinInProof_4 using hex
  haveI : ∀ i, NeZero (Q₂ i) := hQ₂
  haveI : ∀ α : matrixInProof_2 κ m, NeZero (Q₂ α.2) := fun α => hQ₂ α.2
  set sc' : UltrafilterTendstoAtTopRepData := ArtinLSeries.InvAntiPowLeOfLeOneTheory.ScLeOneTheory.existsTop sc (c₁ + 2) (hG 0) (he 0) with hScIdentity_6
  have hst : ∀ α : matrixInProof_2 κ m, MeasurableCondition sc.n (icoIndicator_2 g i₀ kl hMap α) := fun α =>
    ZeroFreeHalfPlane.Cone.CoeMaxCoeMinTheory.measurableCondition_4 (ArtinLSeries.HgoalCoprimeOneLeftTheory.measurableCondition_44 g i₀ kl hMap α) (hS.hMLeR.trans hS.r_le_n)
  have hon : ∀ α : matrixInProof_2 κ m, g.LamCondition (icoIndicator_2 g i₀ kl hMap α) := fun α =>
    ArtinLSeries.HgoalCoprimeOneLeftTheory.artinLSeriesFilter_7 i₀ kl hMap hS.hAddBound_4 α
  have hle : ∀ α : matrixInProof_2 κ m, ∀ j μ, icoIndicator_2 g i₀ kl hMap α j μ ≤ 1 := fun α j μ =>
    ArtinLSeries.Filter.RpowLeRpowRLeTheory.oneBound_103 i₀ kl hMap α j μ
  have hEqInProof_41 : ∀ α : matrixInProof_2 κ m, Nonempty (w.AtTopMeasureCondition sc' (Q₂ α.2) (icoIndicator_2 g i₀ kl hMap α)) := fun α =>
    sinInProof_4 α.2 (icoIndicator_2 g i₀ kl hMap α) (hst α) (hon α) (hle α)
  have J₂ : ∀ α : matrixInProof_2 κ m, w.AtTopMeasureCondition sc' (Q₂ α.2) (icoIndicator_2 g i₀ kl hMap α) := fun α => (hEqInProof_41 α).some
  refine ⟨Q₂, hQ₂, fun α => (J₂ α).toNeZeroSubmoduleZModDigitsData.toFamImpl, ?_⟩
  intro Q _ hQ hleInProof J B X D hU
  have hJ' : ∀ α : matrixInProof_2 κ m, ∃ J' : w.AtTopMeasureCondition sc' (Q α.2) (icoIndicator_2 g i₀ kl hMap α), J'.Y = (J α).Y := fun α =>
    ZeroFreeHalfPlane.PairMemDomUpperData.AtTopMeasureCondition.tendstoDistinct w (J α) (sc' := sc') rfl rfl rfl rfl (by show sc.T ≤ 4 * sc.T; linarith)
      (by show sc.e ≤ ((4 * sc.T) ^ (c₁ + 2 + 1))⁻¹; linarith [sc.valuePos, he 0]) le_rfl le_rfl (J α).hat
  choose J' hHJIdentity using hJ'
  have isPreconnectedInProof_12 : (0 : ℝ) < sc.T ^ c := by positivity
  set t : ℝ := (sc.T ^ c)⁻¹ with ht
  have hQPos : ∀ i, (0 : ℝ) < Q i := fun i => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q i))
  have hQMembership : ∀ i, qInProof / Q i ≤ t := by
    intro i
    rw [div_le_iff₀ (hQPos i), ht]
    calc qInProof = qInProof * sc.T ^ c * (sc.T ^ c)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ isPreconnectedInProof_12.ne', mul_one]
      _ ≤ Q i * (sc.T ^ c)⁻¹ := mul_le_mul_of_nonneg_right  (hQ i) (inv_nonneg.2 isPreconnectedInProof_12.le)
      _ = (sc.T ^ c)⁻¹ * Q i := mul_comm _ _
  have hc3 : 3 ≤ c := by omega
  have hPowEqLeTrans_92 : (4 : ℝ) ≤ sc.T ^ c := le_trans (by linarith) (le_self_pow₀ coefficientNormInProof (by omega))
  have idealMembershipAddBound : t ≤ 1 / 4 := by rw [ht, one_div]; exact inv_anti₀ (by norm_num) hPowEqLeTrans_92
  have matrixInProof_965 : ∀ α : matrixInProof_2 κ m, 4 * (Q α.2 : ℝ) ≤ sc'.τ * Q₂ α.2 := by
    intro α
    have h1 : (Q α.2 : ℝ) ≤ ((max (matrixInProof_958 α.2) 1 : ℕ) : ℝ) := by
      exact_mod_cast (hleInProof α.2).trans (le_max_left _ _)
    calc 4 * (Q α.2 : ℝ) ≤ 4 * ((max (matrixInProof_958 α.2) 1 : ℕ) : ℝ) := by linarith
      _ ≤ sc.τ * Q₂ α.2 := h4 α.2
  have hcard : ∀ α : matrixInProof_2 κ m, (Q₂ α.2 : ℝ) ≤ Real.exp sc'.T := by
    intro α
    have hpos : (0 : ℝ) < Q₂ α.2 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q₂ α.2))
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.2 (by show Real.log (Q₂ α.2) ≤ 4 * sc.T; linarith [hLogLePow_20 α.2])
  have hU' : IsUniformLocal (pairVariables D (pairVariables B X)) :=
    IsUniformLocal.comp hU (f := fun p : AffineHeightSubfieldCondition (κ := κ) Q × CoeffEvalCondition 𝓔 N × AffineHeightSubfieldCondition (κ := κ) Q₂ => (p.2.2, (p.1, p.2.1)))
      (uniqueApplySymmApply
        { toFun := fun p => (p.2.2, (p.1, p.2.1)), invFun := fun q => (q.2.1, q.2.2, q.1),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl })
  have htwImpl := ArtinLSeries.HgoalCoprimeOneLeftTheory.submoduleMatrix_148 J' (Q₂ := fun α : matrixInProof_2 κ m => Q₂ α.2) J₂ matrixInProof_965 hcard matrixInProof_955 hQMembership idealMembershipAddBound B X D hU'
  have hL1Impl : (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y (fun o => zMod_19 1 (B o) (X o)) =
      (FamImpl.productSubmodules fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y (fun o => zMod_19 1 (B o) (X o)) := by
    show FamImpl.spanUniv_5 _ _ = FamImpl.spanUniv_5 _ _
    unfold FamImpl.spanUniv_5
    congr 1
    funext α
    exact congrFun (hHJIdentity α).symm _
  have hR1 : (fun o => zMod_19 1 (fun α => D o α + (((B o α).val : ℕ) : ZMod (Q₂ α.2))) (X o)) =
      (fun o α => D o α + (((B o α).val : ℕ) : ZMod (Q₂ α.2)) +
        ((matrixInProof_47 𝓔 N (X o) α : ℤ) : ZMod (Q₂ α.2))) := by
    funext o α
    simp [zMod_19]
  rw [hL1Impl, hR1]
  refine htwImpl.trans ?_
  have hΘ : (100 : ℝ) ≤ Θ := hS.leTransLe
  have hPowEqLeTrans : Θ ^ 3 ≤ sc.T := (pow_le_pow_right₀ (by linarith) hc3).trans hS.hPowBound_7
  have hM : (Fintype.card (matrixInProof_2 κ m) : ℝ) ≤ sc.T := by
    have hcardImpl : (Fintype.card (matrixInProof_2 κ m) : ℝ) = (κ : ℝ) * (m + 1) := by
      simp [matrixInProof_2, Fintype.card_prod, Fintype.card_fin]
    rw [hcardImpl]
    have hm : (m : ℝ) ≤ Θ := (Nat.cast_le.2 hS.hMLeR).trans hS.r_le
    have hk : (κ : ℝ) ≤ Θ := hS.realInProof_6
    have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul hk (by linarith) (by positivity) (by linarith)
    nlinarith
  have hCardLeG : sc.τ ≤ t := by
    have he1 : sc.e ≤ 1 := sc.addLeLog.trans (by rw [div_le_one hT0Impl]; exact coefficientNormInProof)
    have h1 : sc.e / sc.T ≤ sc.e := div_le_self sc.valuePos.le coefficientNormInProof
    have h2 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T :=
      pow_le_of_le_one (div_nonneg sc.valuePos.le hT0Impl.le) (h1.trans he1) (by norm_num)
    exact sc.hPowBound_2.trans (h2.trans (h1.trans hR.1.1))
  have hf := BinEntropyPowLeOfLeOneTheory.mulLePow_16 hT (b := c₁ + 2) (c := c) (by omega) (inv_nonneg.2 isPreconnectedInProof_12.le) le_rfl
    sc.valuePos_2.le hCardLeG
  have rEqZero : 0 ≤ binEntropyBound (2 * t + 2 * sc.τ) (4 * sc.T) := Real.sqrt_nonneg _
  exact BinEntropyPowLeOfLeOneTheory.logLeMax hT (Nat.cast_nonneg _) hM c₁ rEqZero hf

end ArtinLSeries.Filter.PowLeOfLeOneInvAntiTheory
