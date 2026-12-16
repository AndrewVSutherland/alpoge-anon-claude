module

public import P.ResidueBoxFamilies.OrderReduction.OrderReductionHypotheses
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxFamilies.OrderReduction.PadicAlgCl
public import P.ResidueBoxFamilies.OrderReduction.LamEqMul
public import P.ResidueBoxFamilies.OrderReduction.NeZeroBound
public import P.ResidueBoxFamilies.UniformVariables.ComapSubmoduleGtFamBox
public import P.ResidueBoxFamilies.OrderReduction.ExistsLamOrderReductionHypotheses
public import P.ResidueBoxFamilies.OrderReduction.LogLePow
public import P.ResidueBoxFamilies.BoxPlaceSplittings.ZModGtBox
public import P.ResidueBoxProfiles.RationalPointProperty.CoeffConditionGtCard
public import P.ResidueBoxFamilies.OrderReduction.PowBound
public import P.ResidueBoxFamilies.OrderReduction.SqrtLeAdd
public import P.ResidueBoxFamilies.OrderReduction.BoxIsEmptyElim
public import P.ResidueBoxFamilies.UniformVariables.ProdEqMulProdSdiffSingletonOfMemRpowNonneg
public import P.ResidueBoxFamilies.RationalPointProperty.ZsAct
public import P.ResidueBoxFamilies.UniformVariables.ActGt

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxShearEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

theorem existsNeZeroMatrix_6 : ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
    {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : InjectiveElimCondition Pl rInProof_4 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ}
    [∀ α, NeZero (e.matrixInProof_10 a q α)] {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0} {wi : ℤ} {R' : ℕ} {o' δ : ℝ}
    (hH : OrderReductionHypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t),
    padicAlgCl c Θ sc h η (Fintype.card σ) → sc.T ^ c ≤ (t : ℝ) → (m : ℝ) ≤ Θ →
    NumberFieldFinrankCondition_9 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc → AlgNumberFieldDegPadicValNatData a ν Hn wi → (∀ α, Real.log (q α) ≤ z) →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → lo + 60 * Real.log sc.T + Real.log Hn ≤ U →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    (∀ α, Real.log (q α) + Real.log Hn + 50 * Real.log sc.T ≤ U) →
    ∀ y : FamImpl w (Box q), (∀ v, CoeffCondition_3 (e.famBox_2 (ν v) y) (R' / t) o') →
      ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η (matrixInProof_118 A f)) y lo U δ →
        ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η (matrixInProof_148 e h η lam A f)) (e.famBox_7 hH.inj wi t R' hH.completionIdentityGt y) lo
          (U - Real.log Hn - 20 * Real.log sc.T) (δ + 100 * o' + 2 * o₁ sc + 100 / t + Θ * Real.sqrt η) := by
  obtain ⟨c₁, primeInProof_32⟩ := HNcardCoeUnitOfCoprimeTheory.existsLamOrderReductionHypotheses
  obtain ⟨c₂, hTuImpl⟩ := HRRTheory.logLePow_34
  refine ⟨2 * (c₁ + c₂) + 10, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl rInProof_4 _ _ _ _ e f A q _ a _ k ν Hn J ϖ lam t wi R' o' δ hH hE htc hMBound_6 hS
    hptImpl hqz cardInProof_128 hlo hUT hLogLeU y hlab hab
  classical
  haveI : Fintype rInProof_4 := Fintype.ofInjective (fun i => e (Sum.inr i)) (e.injective.comp Sum.inr_injective)
  intro Q' _ hQ' hIcoInclusion J'
  rcases isEmpty_or_nonempty σ with valuationCondition_93 | hHahnSeriesDistinct
  · have h0 := IsEmptyElimIsEmptyTheory.actInProof_11 (w := w) (FamImpl.productSubmodules fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl)
      (e.famBox_7 hH.inj wi t R' hH.completionIdentityGt y)
    rw [Fintype.card_eq_zero, Nat.cast_zero, Real.sqrt_zero, mul_zero]
    exact h0
  have hT : ResidueFamilyEstimates.TendstoNhdsCondition sc := hE.subfieldIdentity_2
  have hT2Impl : (2 : ℝ) ≤ sc.T := le_trans (le_trans (by norm_num : (2 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) hT.1
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hLogBound_37 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hLogLePow_14 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hE.hCardLePow
  have hLogEqBy_11 : (3 : ℝ) ≤ sc.lo := by
    have hh1Impl : (1 : ℝ) ≤ h := (one_le_pow₀ coefficientNormInProof).trans hE.maxBound
    have hhT : (3 : ℝ) ≤ h * sc.T := by nlinarith [sc.tEqLeSelfPowLe]
    exact hhT.trans ((le_self_pow₀ (by linarith) (by omega)).trans hE.mulBoundInProof_2)
  obtain ⟨hCoeffMemExpBound, hPowBound_174, -, -, -, -⟩ := MaxCasesThinTheory.powBoundInProof_745 (c' := c₁) (by omega) hE htc hH.wLeV
  obtain ⟨-, -, cardInProof_135, he₂, hLeTransIdentity_27, ht1Impl⟩ := MaxCasesThinTheory.powBoundInProof_745 (c' := c₂) (by omega) hE htc hH.wLeV
  have ht0Impl : 0 < t := hH.valuePos_5
  have hk0Impl : 0 < k := by have := hH.powLeCur; omega
  have hHn : 1 ≤ Hn := by
    have h1 := hH.nodes ⟨0, hk0Impl⟩
    exact le_trans (by exact_mod_cast h1.1) h1.2
  obtain ⟨Q₀, hNodes_6, hNodes_7, hToNNReal, hNodes_10, hNodes_9, hNodes_8, hNodes_11, hCompletionIdentityPos⟩ :=
    PosIffNeZeroHQTheory.neZeroBound hH.completionIdentityGt hH.leSupMemUnivLe hHn hT2Impl hLogLeU Q' hQ' hIcoInclusion
  have hLogIdentity_216 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [(hNodes_9 α).2]
  have logMatrix : ∀ α, Real.log (e.matrixInProof_10 a Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [(hNodes_11 α).2]
  have J₀ : ∀ α, w.AtTopMeasureCondition sc (Q₀ α) (ofApply h η (matrixInProof_118 A f) α) := fun α =>
    Classical.choice ((hS _ (hH.ok α)).1 (Q₀ α) (hNodes_9 α).1 (by linarith [(hNodes_9 α).2]))
  have J₀' : ∀ α, w.AtTopMeasureCondition sc (e.matrixInProof_10 a Q₀ α) (ofApply h η (matrixInProof_148 e h η lam A f) α) := fun α =>
    Classical.choice ((hS _ (lamInProof_21 hH α)).1 (e.matrixInProof_10 a Q₀ α) (hNodes_11 α).1 (by linarith [(hNodes_11 α).2]))
  have famZMod_32 : ∀ π, w.AtTopMeasureCondition sc (Q₀ (e.lo π)) (ofApply h η (matrixInProof_148 e h η lam A f) (e.lo π)) := fun π =>
    Classical.choice ((hS _ (lamInProof_21 hH (e.lo π))).1 (Q₀ (e.lo π)) (hNodes_9 (e.lo π)).1
      (by linarith [(hNodes_9 (e.lo π)).2]))
  have h0 := hab Q₀ hNodes_10 hNodes_9 J₀
  have hMulEqBy_33 : ∀ v π, ν v * (q (e.lo π) : ℤ) ≤ q (e.up π) := by
    intro v π
    have h1 := (hH.nodes v).2
    have h2 := hH.completionIdentity π
    have h3 := hH.powBoundInProof_9
    have hq0Impl : (0 : ℝ) ≤ q (e.lo π) := by positivity
    have h5 : (ν v : ℝ) * q (e.lo π) ≤ Hn * q (e.lo π) := mul_le_mul_of_nonneg_right h1 hq0Impl
    have h6Impl : 0 ≤ Hn * q (e.lo π) * (J - 1) :=
      mul_nonneg (mul_nonneg (by linarith) hq0Impl) (by linarith)
    have h4 : (ν v : ℝ) * q (e.lo π) ≤ q (e.up π) := by linarith
    exact_mod_cast h4
  have realInProof_32 : ∀ v, 0 ≤ ν v := fun v => le_trans zero_le_one (hH.nodes v).1
  have hNodes_3 := fun v => BoxBijectiveTheory.comapSubmoduleGtFamBox hT hLogLePow_14 (realInProof_32 v) (hMulEqBy_33 v) hNodes_10 hLogIdentity_216 J₀ y h0 (e := e)
  have hcp : GcdCondition ν ((a : ℤ) * wi + 1, (a : ℤ)) :=
    ⟨Int.isCoprime_iff_gcd_eq_one.mp ⟨1, -wi, by ring⟩, fun v hvImpl => hptImpl.2.2 v (by
      have h5 : (a : ℤ) * wi + 1 - ν v * a = 0 := hvImpl
      linear_combination h5)⟩
  set subringInProof_71 : ℕ := ⌈(Fintype.card σ : ℝ) * ((t : ℝ) * (2 * sc.G + 1) + 4)⌉₊ with subringCard_8
  have hHasFDerivAtIdentity : (Fintype.card σ : ℝ) * ((t : ℝ) * (2 * sc.G + 1) + 4) ≤ subringInProof_71 := Nat.le_ceil _
  have hG0Impl : 0 ≤ sc.G := by linarith [sc.tEqLeSelfPowLe, sc.maxBound]
  have hCardEqBy_119 : (Fintype.card σ : ℝ) * ((t : ℝ) * sc.G + 2) ≤ subringInProof_71 := by
    refine le_trans ?_ hHasFDerivAtIdentity
    have hSubtypeDistinct_3 : (0 : ℝ) ≤ t := t.2
    have hM0Impl : (0 : ℝ) ≤ Fintype.card σ := by positivity
    apply mul_le_mul_of_nonneg_left _ hM0Impl
    nlinarith
  have hPolynomialMembership := actInProof_7 hH.inj hcp hk0Impl ht0Impl (R := subringInProof_71) (R' := R') hNodes_3
    (fun v => fun X hX => (ApproxBoxTheory.coeffConditionGtCard J₀ _ (e.submoduleCondition_3 (ν v)) ht0Impl hCardEqBy_119 X hX).imp
      fun u hu => ⟨hu.1, hu.2.trans (le_max_right _ _)⟩)
    (fun v => fun X hX => (hlab v X hX).imp fun u hu => ⟨hu.1, hu.2.trans (le_max_left o' _)⟩)
  have hInrIdentity_5 : ∀ i, ofApply h η (matrixInProof_148 e h η lam A f) (e (Sum.inr i)) =
      ofApply h η (matrixInProof_118 A f) (e (Sum.inr i)) := by
    intro i
    show (matrixInProof_148 e h η lam A f (e (Sum.inr i))).of_applyInProof h η = (matrixInProof_118 A f (e (Sum.inr i))).of_applyInProof h η
    congr 1
    funext j k
    simp only [matrixInProof_148, InjectiveElimCondition.matrixInProof_254, Equiv.symm_apply_apply]
  have valuationAlgebraMap_5 := hTuImpl e hToNNReal hH.leSupMemUnivLe hT hLogLePow_14 hH.inj hH.powLeCur (hH.submoduleMatrixBound.trans (Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num))) hH.nodes wi hptImpl.1 hptImpl.2.1 hptImpl.2.2 hH.hLogLePow_7
    hCompletionIdentityPos t ht1Impl cardInProof_135 subringInProof_71 hHasFDerivAtIdentity hInrIdentity_5 J₀ J₀' famZMod_32 (Θ * Real.sqrt η / 2)
    (primeInProof_32 hH hCoeffMemExpBound hMBound_6 hPowBound_174 hptImpl) he₂
  have fIdentity := BoxStTheory.zModGtBox hH.completionIdentityGt hToNNReal hH.leSupMemUnivLe hT hLogEqBy_11 hLogLePow_14 hptImpl.1 hptImpl.2.1 hHn hH.completionIdentity hH.powBoundInProof_9 hCompletionIdentityPos hNodes_10 hLogIdentity_216 logMatrix
    hH.inj ht1Impl subringInProof_71 R' J₀ J₀' famZMod_32 _ hPolynomialMembership valuationAlgebraMap_5
  have hMPos : (0 : ℝ) < Real.sqrt (Fintype.card σ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  have hActIdentity_10 := actInProof fIdentity (div_mul_cancel₀ _ hMPos.ne').ge
  have hq4 : ∀ α, (e.matrixInProof_10 a q α : ℝ) * sc.T ^ 4 ≤ Q' α := fun α => by
    have h6Impl := hQ' α
    have h7 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
    have h8Impl : (0 : ℝ) ≤ e.matrixInProof_10 a q α := by positivity
    nlinarith
  have hfin := ResidueFamilyEstimates.actInProof_5 hT hLogLePow_14 (e.famBox_7 hH.inj wi t R' hH.completionIdentityGt y) logMatrix J₀' hActIdentity_10 hq4 hNodes_8 J'
  have hPowBound_76 : 2 * Fintype.card Pl ≤ Fintype.card σ := by
    have h9Impl := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h9Impl
    omega
  refine actInProof hfin (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have hx : 0 ≤ Θ * Real.sqrt η := mul_nonneg (le_trans hLogBound_37 hE.logBound_22) (Real.sqrt_nonneg _)
  have ho' : 0 ≤ o' := by
    obtain ⟨E, -, -, squarefreeInProof_10, -⟩ := finsuppIdentity (Box q) ∅
    obtain ⟨u, -, hu⟩ := hlab ⟨0, hk0Impl⟩ E squarefreeInProof_10
    exact le_trans dist_nonneg hu
  exact DivAddHoTheory.sqrtLeAdd hT (Fintype.card_pos) hPowBound_76 hLogLePow_14 hLeTransIdentity_27 ho' hx

end ArtinLSeries.BoxShearEstimates
