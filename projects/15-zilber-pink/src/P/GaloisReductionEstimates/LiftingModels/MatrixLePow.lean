module
public import P.GaloisPrimeEstimates.WitnessUpdates.AlgebraicNumbersIdentity
public import P.GaloisReductionEstimates.LiftingModels.PowIdentity
public import P.GaloisReductionEstimates.LiftingModels.ResTop
public import P.GaloisReductionEstimates.LiftingModels.TopToExt
public import P.GaloisReductionEstimates.LiftingModels.HuMove
public import P.Framework.PrimePowerFiltrations.EquivariantRules.GeneralPosition
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MoveMulUnionComm
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize
public import P.Framework.GaussianModelRealization.PartitionPaths.HIDependsOn
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.GaloisReductionEstimates.LiftingModels.EqvPiFinTwoEquiv
public import P.Framework.PointHyperplaneModels.ModelAxioms.HzBox
public import P.GaloisReductionEstimates.LiftingModels.Height

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.quantitativeInProof_30.NegLeTEqTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem spanInProof_4 {K : Type} [Field K] {W : GaussianGeometry K} {Ξ hyInProof_2 : W.M.F} (powerSeriesCoeff_13 : L2Filtration.IsOpposite Ξ hyInProof_2) {ι : Type}
    (s : Finset ι) {u : ι → W.M.F} (h : ∀ i ∈ s, L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 (u i)) : L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 (boxSum s u) := by
  apply L2Filtration.IsOpposite.comapBoundHA powerSeriesCoeff_13
  have h₁ := matrixBound_2 Ξ s u
  have h₂ := matrixBound_2 hyInProof_2 s u
  have h₀ : ∑ i ∈ s, (conePairing Ξ (u i) + conePairing hyInProof_2 (u i)) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [matrixIdentity Ξ, matrixIdentity hyInProof_2]; exact L2Filtration.IsOpposite.evalIffAeval powerSeriesCoeff_13 (h i hi)
  rw [Finset.sum_add_distrib] at h₀
  rw [matrixIdentity (boxSum s u) Ξ, matrixIdentity (boxSum s u) hyInProof_2]
  linarith

theorem matrixIdentity_265 {K : Type} [Field K] {W : GaussianGeometry K} {Ξ hyInProof_2 : W.M.F} (powerSeriesCoeff_13 : L2Filtration.IsOpposite Ξ hyInProof_2) {ι : Type}
    (s : Finset ι) {u : ι → W.M.F} (h : ∀ i ∈ s, L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 (u i)) :
    conePairing Ξ (boxSum s u) = ∑ i ∈ s, conePairing Ξ (u i) := by
  have h₁ := matrixBound_2 Ξ s u
  have h₂ := matrixBound_2 hyInProof_2 s u
  have h₀ : ∑ i ∈ s, (conePairing Ξ (u i) + conePairing hyInProof_2 (u i)) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [matrixIdentity Ξ, matrixIdentity hyInProof_2]; exact L2Filtration.IsOpposite.evalIffAeval powerSeriesCoeff_13 (h i hi)
  rw [Finset.sum_add_distrib] at h₀
  have hb : conePairing (boxSum s u) Ξ + conePairing (boxSum s u) hyInProof_2 = 0 := L2Filtration.IsOpposite.evalIffAeval powerSeriesCoeff_13 (spanInProof_4 powerSeriesCoeff_13 s h)
  rw [matrixIdentity (boxSum s u) Ξ, matrixIdentity (boxSum s u) hyInProof_2] at hb
  linarith

theorem topEqMatrix_3 (w : PairMemDomUpperData L) {sc : UltrafilterTendstoAtTopRepData} {ν : Type} [Fintype ν] [DecidableEq ν] {AlgebraicNumbersImpl : ν → ℕ}
    [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {o : ℝ} (Λ : w.FamImpl sc ν AlgebraicNumbersImpl a o)
    {X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)} (hU : ∀ γ, IsUniformLocal (X γ)) (z : ν) {B : FamElimInrDepNilData} (hB : B.Is (X z))
    (hoff : B.LocSetoidCondition (fun o (γ : {γ // γ ≠ z}) => X γ.1 o)) :
    L2Filtration.PairingsCancelOnSteps (B.top w.W) (B.existsCharZeroIsAlgClosed w.W) (Λ.mvPolynomialEqAeval X) ∧ conePairing (B.existsCharZeroIsAlgClosed w.W) (Λ.mvPolynomialEqAeval X) = conePairing (B.existsCharZeroIsAlgClosed w.W) (Λ.part z (X z)) := by
  classical
  haveI : w.W.IsDense := w.isDense
  have ihInProof_2 : L2Filtration.IsOpposite (B.top w.W) (B.existsCharZeroIsAlgClosed w.W) := topInProof_6 w.toSubmoduleMaskElimMaskData B
  have nonnegativeLeMax : ∀ γ, L2Filtration.PairingsCancelOnSteps (B.top w.W) (B.existsCharZeroIsAlgClosed w.W) (Λ.part γ (X γ)) ∧
      (γ ≠ z → conePairing (B.existsCharZeroIsAlgClosed w.W) (Λ.part γ (X γ)) = 0) := by
    intro γ
    by_cases hγ : γ = z
    · subst hγ
      exact ⟨topInProof_7 w.toSubmoduleMaskElimMaskData B (LevelLift.subringInProof_29 hB (Λ.fix _ _ (hU _))), fun h => absurd rfl h⟩
    · have hfix : ResidueGeometry.IsFixedByStabilizer (fun o (γ' : {γ // γ ≠ z}) => X γ'.1 o) (Λ.part γ (X γ)) :=
        (Λ.fix _ _ (hU _)).mono fun o o' h => congrFun h ⟨γ, hγ⟩
      have hk := topEqMatrix w.toSubmoduleMaskElimMaskData B (Λ.topInProof_2 _ _ (hU _)) (hfix.existsMvPolynomialAeval hoff)
      exact ⟨hk.1, fun _ => hk.2.2⟩
  have hk : L2Filtration.PairingsCancelOnSteps (B.top w.W) (B.existsCharZeroIsAlgClosed w.W) (Λ.mvPolynomialEqAeval X) := spanInProof_4 ihInProof_2 _ fun γ _ => (nonnegativeLeMax γ).1
  refine ⟨hk, ?_⟩
  have hip := matrixIdentity_265 (L2Filtration.IsOpposite.symm ihInProof_2) Finset.univ (u := fun γ => Λ.part γ (X γ))
    fun γ _ => L2Filtration.PairingsCancelOnSteps.symm (nonnegativeLeMax γ).1
  simp only [PairMemDomUpperData.FamImpl.mvPolynomialEqAeval]
  rw [hip, Finset.sum_eq_single z (fun γ _ hγ => (nonnegativeLeMax γ).2 hγ) (fun h => absurd (Finset.mem_univ z) h)]

theorem finrankIdentityGt (w : PairMemDomUpperData L) (p : valuationSubringInProof L) {Γ : Type} {Z : MixedSampleSpace → Γ} {B : FamElimInrDepNilData} (hB : B.Is Z) {y : w.W.M.F}
    (hk : L2Filtration.PairingsCancelOnSteps (B.top w.W) (B.existsCharZeroIsAlgClosed w.W) y) :
    L2Filtration.PairingsCancelOnSteps (w.resInProof p (B.top w.W)) (w.resInProof p (B.existsCharZeroIsAlgClosed w.W)) (w.resInProof p y) ∧
      conePairing (w.resInProof p y) (w.resInProof p (B.existsCharZeroIsAlgClosed w.W)) = conePairing y (B.existsCharZeroIsAlgClosed w.W) := by
  have ihInProof_2 : L2Filtration.IsOpposite (B.top w.W) (B.existsCharZeroIsAlgClosed w.W) := topInProof_6 w.toSubmoduleMaskElimMaskData B
  have htop : entropyFiltration w.W Z = B.top w.W := by
    simp only [entropyFiltration, FamElimInrDepNilData.top]
    rw [show Setoid.ker Z = B.existsArithmeticAbelianHeights from hB]
  have hpu : QuantitativeCondition w.toSubmoduleMaskElimMaskData (B.top w.W) := htop ▸ setoidKer_2 (h := w.toSubmoduleMaskElimMaskData) (FamElimInrDepNilData.Is.detLog hB)
  have hr := resTop w.toSubmoduleMaskElimMaskData p B 1
  simp only [one_smul] at hr
  refine ⟨(resEqMatrix w.toSubmoduleMaskElimMaskData p hpu (renamingConditionSubmodule B) ihInProof_2 ihInProof_2 hk hr).1, ?_⟩
  exact (resEqMatrix w.toSubmoduleMaskElimMaskData p (renamingConditionSubmodule B) hpu (L2Filtration.IsOpposite.symm ihInProof_2) (L2Filtration.IsOpposite.symm ihInProof_2) (L2Filtration.PairingsCancelOnSteps.symm hk)
    (L2Filtration.IsOpposite.symm hr)).2.1

theorem existsSubmoduleIndepEquiv {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ γ, Fintype (Γ γ)]
    {X : ∀ γ, MixedSampleSpace → Γ γ} (hX : IsUniformLocal (fun o γ => X γ o)) (z : ν) :
    ∃ B : FamElimInrDepNilData, B.Is (X z) ∧ B.LocSetoidCondition (fun o (γ : {γ // γ ≠ z}) => X γ.1 o) := by
  have hu : IsUniformLocal (pairVariables (X z) (fun o (γ : {γ // γ ≠ z}) => X γ.1 o)) :=
    ExportDependsOnTheory.submoduleIndep hX (Equiv.piSplitAt z Γ)
  obtain ⟨hUNotMemP, -, qParamInProof_5⟩ := indepIff.mp hu
  exact IsUniformLocal.rangeIdentity hUNotMemP qParamInProof_5

theorem rangeIoiIdentity_5 (sc : UltrafilterTendstoAtTopRepData) {κ ν : Type} (pos : κ → ν) (σ : L ≃ₐ[ℚ] L) (SubmoduleMemPtsCondition : κ → ℕ → ℝ → ℝ≥0)
    (γ : ν) : PairMemDomUpperData.rangeIoi_11 sc (PairMemDomUpperData.extendPos pos σ SubmoduleMemPtsCondition) γ = rangeIoi_2 sc.n (Function.extend pos SubmoduleMemPtsCondition 0 γ) := by
  unfold PairMemDomUpperData.rangeIoi_11
  rw [Finset.sum_eq_single σ]
  · simp [PairMemDomUpperData.extendPos]
  · intro τ' _ h
    simp [PairMemDomUpperData.extendPos, h, rangeIoi_2]
  · intro h
    exact absurd (Finset.mem_univ σ) h

theorem injectiveUpdate_3 {κ ν : Type} [DecidableEq κ] {pos : κ → ν} (hpos : Function.Injective pos) (α₀ : κ)
    {y : ν} (hy : y ∉ Set.range pos) : Function.Injective (Function.update pos α₀ y) := by
  intro a b h
  by_cases ha : a = α₀ <;> by_cases hb : b = α₀
  · rw [ha, hb]
  · simp [Function.update_apply, ha, hb] at h
    exact absurd ⟨b, h.symm⟩ hy
  · simp [Function.update_apply, ha, hb] at h
    exact absurd ⟨a, h⟩ hy
  · simp [Function.update_apply, ha, hb] at h
    exact hpos h

theorem powBoundInProof_561 {realInProof T : ℝ} (hT : T = realInProof ^ 30) (coefficientNormInProof : 1 ≤ realInProof) : (T ^ 5)⁻¹ ≤ realInProof ^ (-145 : ℤ) := by
  have h1 : (T ^ 5)⁻¹ = realInProof ^ (-150 : ℤ) := by
    rw [hT, ← pow_mul, zpow_neg]
    norm_cast
  rw [h1]
  exact zpow_le_zpow_right₀ coefficientNormInProof (by norm_num)

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.quantitativeInProof_30.NegLeTEqTheory

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisNeZeroTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace quantitativeInProof_30

variable {w : PairMemDomUpperData L} {c cF : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {realInProof : ℝ} {σ : L ≃ₐ[ℚ] L} {p : valuationSubringInProof L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {AlgebraicNumbersImpl : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {bindInProof : ℝ} {Λ : w.FamImpl sc ν AlgebraicNumbersImpl a bindInProof}
  {X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : ValuationSubringAlgebraicNumbersNe_3 K AlgebraicNumbersImpl a bindInProof Λ X x y lo hi pos α₀ lo' hi'} {hLEquiv : L ≃ₐ[ℚ] L} (Bd : ValuationSubringAlgebraicNumbersNe_2 I hLEquiv)

theorem NegLeTEqTheory.resIdentity_36 (z : ν) (hz : K.NumberFieldCloseLogHeightSetupData (AlgebraicNumbersImpl z)) (mvPolynomialEval_44 : IsUniformLocal (X z)) {B : FamElimInrDepNilData} (hB : B.Is (X z)) :
    entropyFiltration (w.A.res p.1.P) (X z) = w.resInProof p (B.top w.W) ∧ radius (B.top w.W) ^ 2 ≤ sc.T ^ 2 := by
  have coefficientNormInProof : (1 : ℝ) ≤ realInProof := by linarith [K.hRealBound]
  have htop : entropyFiltration w.W (X z) = B.top w.W := by
    simp only [entropyFiltration, FamElimInrDepNilData.top]
    rw [show Setoid.ker (X z) = B.existsArithmeticAbelianHeights from hB]
  refine ⟨?_, ?_⟩
  · rw [← htop]
    exact (resIdentity_4 w.toSubmoduleMaskElimMaskData p (FamElimInrDepNilData.Is.detLog hB)).symm
  · rw [← htop, radius_sq_entropyFiltration_eq_entropy (W := w.W) mvPolynomialEval_44.1, mvPolynomialEval_44.H]
    have hcard : (Fintype.card (expIdentity w.D (AlgebraicNumbersImpl z)) : ℝ) = (AlgebraicNumbersImpl z : ℝ) ^ Fintype.card w.D := by
      simp [expIdentity, Fintype.card_fun, ZMod.card]
    rw [hcard, Real.log_pow]
    have hs := hz.2.2.2
    have relIndexInProof_2 : realInProof ≤ realInProof ^ (30 * 2) := le_self_pow₀ coefficientNormInProof (by norm_num)
    rw [K.T_eq, ← pow_mul]
    linarith

theorem matrixLePow_12 : conePairing (w.resInProof p (Bd.singleInProof Bd.D.c₀)) (Bd.D.repEqZero Bd.D.divisorsImage.X) ≤ Bd.D.rangeIoiDivisorsImage + realInProof ^ (-145 : ℤ) := by
  classical
  have hX : Bd.D.divisorsImage.X = X x := Bd.hD.2.2.1
  have hU : ∀ γ, IsUniformLocal (X γ) := (iffCardSubmoduleIndep.1 I.valuationIdentity_2).1
  have coefficientNormInProof : (1 : ℝ) ≤ realInProof := by linarith [K.hRealBound]
  obtain ⟨TrdegSubmoduleCondition, hBX, hRangeGt⟩ := NegLeTEqTheory.existsSubmoduleIndepEquiv I.valuationIdentity_2 x
  obtain ⟨kX, iX⟩ := NegLeTEqTheory.topEqMatrix_3 w Λ hU x hBX hRangeGt
  have matrixZModIdentity_4 := NegLeTEqTheory.finrankIdentityGt w p hBX kX
  have ihInProof_2 : L2Filtration.IsOpposite (w.resInProof p (TrdegSubmoduleCondition.top w.W)) (w.resInProof p (TrdegSubmoduleCondition.existsCharZeroIsAlgClosed w.W)) := by
    have hr := resTop w.toSubmoduleMaskElimMaskData p TrdegSubmoduleCondition 1
    simp only [one_smul] at hr
    exact hr
  obtain ⟨modelInProof_49, sqrtLog_7⟩ := NegLeTEqTheory.resIdentity_36 (K := K) x I.algebraicNumbers_4 (hU x) hBX
  have hDivisorsImageEqRes : Bd.D.repEqZero Bd.D.divisorsImage.X = w.resInProof p (TrdegSubmoduleCondition.top w.W) := by
    show entropyFiltration (w.A.res p.1.P) Bd.D.divisorsImage.X = _
    rw [hX]
    exact modelInProof_49
  have hm : Bd.D.rangeIoiDivisorsImage = PairMemDomUpperData.rangeIoi_11 sc a x := by
    simp only [NeZeroAlgebraicNumbersCurData.rangeIoiDivisorsImage]
    exact IsGaloisNeZeroTheory.rangeIoiIdentity_2 Bd.hD
  have hBindLeSubmoduleZMod : bindInProof ≤ realInProof ^ (-145 : ℤ) := I.hBindLePow.trans (NegLeTEqTheory.powBoundInProof_561 K.T_eq coefficientNormInProof)
  have hparImpl : conePairing (w.resInProof p (Λ.mvPolynomialEqAeval X)) (w.resInProof p (TrdegSubmoduleCondition.top w.W)) + conePairing (w.resInProof p (Λ.mvPolynomialEqAeval X)) (w.resInProof p (TrdegSubmoduleCondition.existsCharZeroIsAlgClosed w.W))
      = 0 := L2Filtration.IsOpposite.evalIffAeval ihInProof_2 matrixZModIdentity_4.1
  have hneg := Λ.neg_le x (X x) (hU x) TrdegSubmoduleCondition sqrtLog_7
  have e1 : conePairing (w.resInProof p (Λ.mvPolynomialEqAeval X)) (w.resInProof p (TrdegSubmoduleCondition.existsCharZeroIsAlgClosed w.W)) = conePairing (Λ.part x (X x)) (TrdegSubmoduleCondition.existsCharZeroIsAlgClosed w.W) := by
    rw [matrixZModIdentity_4.2, matrixIdentity, iX, matrixIdentity]
  rw [hDivisorsImageEqRes, Bd.singleIdentity_19, hm]
  linarith

theorem matrixLePow_13 : conePairing (w.resInProof p Bd.u') (Bd.D.repEqZero Bd.D.Y) ≤ Bd.E.rangeIoiDivisorsImage + realInProof ^ (-145 : ℤ) := by
  classical
  have hY : Bd.D.Y = X y := Bd.hD.2.2.2.2.2.1
  have hU : ∀ γ, IsUniformLocal (X γ) := (iffCardSubmoduleIndep.1 I.valuationIdentity_2).1
  have coefficientNormInProof : (1 : ℝ) ≤ realInProof := by linarith [K.hRealBound]
  obtain ⟨matrixInProof_129, matrixInProof_88, hMatrixValuationIdentity⟩ := NegLeTEqTheory.existsSubmoduleIndepEquiv I.valuationIdentity_2 y
  obtain ⟨kY, iY⟩ := NegLeTEqTheory.topEqMatrix_3 w Bd.famAlgebraicNumbers hU y matrixInProof_88 hMatrixValuationIdentity
  have cardInProof_8 := NegLeTEqTheory.finrankIdentityGt w p matrixInProof_88 kY
  have ihInProof_2 : L2Filtration.IsOpposite (w.resInProof p (matrixInProof_129.top w.W)) (w.resInProof p (matrixInProof_129.existsCharZeroIsAlgClosed w.W)) := by
    have hr := resTop w.toSubmoduleMaskElimMaskData p matrixInProof_129 1
    simp only [one_smul] at hr
    exact hr
  obtain ⟨modelInProof_49, sqrtLog_7⟩ := NegLeTEqTheory.resIdentity_36 (K := K) y I.algebraicNumbers (hU y) matrixInProof_88
  have hDivisorsImageEqRes : Bd.D.repEqZero Bd.D.Y = w.resInProof p (matrixInProof_129.top w.W) := by
    show entropyFiltration (w.A.res p.1.P) Bd.D.Y = _
    rw [hY]
    exact modelInProof_49
  have hinj := NegLeTEqTheory.injectiveUpdate_3 I.aEqB_7 α₀ I.hYNotMemRange
  have fIdentity := hinj.extend_apply (quantitativeInProof_7 K) 0 α₀
  rw [Function.update_self] at fIdentity
  have subringIdentity_57 : PairMemDomUpperData.rangeIoi_11 sc (PairMemDomUpperData.extendPos (Function.update pos α₀ y) σ (quantitativeInProof_7 K)) y =
      rangeIoi_2 sc.n (quantitativeInProof_7 K α₀) := by
    rw [NegLeTEqTheory.rangeIoiIdentity_5, fIdentity]
  have hE : Bd.E.rangeIoiDivisorsImage = rangeIoi_2 sc.n (quantitativeInProof_7 K α₀) := by
    simp only [NeZeroAlgebraicNumbersCurData.rangeIoiDivisorsImage]
    rw [IsGaloisNeZeroTheory.rangeIoiIdentity_2 Bd.hE, NegLeTEqTheory.rangeIoiIdentity_5, ← I.hPosEqX, I.aEqB_7.extend_apply]
  have hLeTransIdentity_29 : (sc.T ^ 5)⁻¹ ≤ realInProof ^ (-145 : ℤ) := NegLeTEqTheory.powBoundInProof_561 K.T_eq coefficientNormInProof
  have hu' : Bd.u' = Bd.famAlgebraicNumbers.mvPolynomialEqAeval X := rfl
  have hparImpl : conePairing (w.resInProof p (Bd.famAlgebraicNumbers.mvPolynomialEqAeval X)) (w.resInProof p (matrixInProof_129.top w.W)) +
      conePairing (w.resInProof p (Bd.famAlgebraicNumbers.mvPolynomialEqAeval X)) (w.resInProof p (matrixInProof_129.existsCharZeroIsAlgClosed w.W)) = 0 := L2Filtration.IsOpposite.evalIffAeval ihInProof_2 cardInProof_8.1
  have hneg := Bd.famAlgebraicNumbers.neg_le y (X y) (hU y) matrixInProof_129 sqrtLog_7
  rw [subringIdentity_57] at hneg
  have e1 : conePairing (w.resInProof p (Bd.famAlgebraicNumbers.mvPolynomialEqAeval X)) (w.resInProof p (matrixInProof_129.existsCharZeroIsAlgClosed w.W)) = conePairing (Bd.famAlgebraicNumbers.part y (X y)) (matrixInProof_129.existsCharZeroIsAlgClosed w.W) := by
    rw [cardInProof_8.2, matrixIdentity, iY, matrixIdentity]
  rw [hDivisorsImageEqRes, hu', hE]
  linarith

end quantitativeInProof_30

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
