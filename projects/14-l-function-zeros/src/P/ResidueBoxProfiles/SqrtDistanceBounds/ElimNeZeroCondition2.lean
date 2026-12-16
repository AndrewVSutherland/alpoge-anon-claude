module
public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueBoxProfiles.RampProfileBounds.ExistsNeZeroLogCondition
public import P.ResidueBoxProfiles.RationalPointProperty.Chart
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
public import P.ResidueBoxProfiles.RationalPointProperty.RationalPointSetoid
public import P.ResidueBoxProfiles.SqrtDistanceBounds.DistLeSqrt
public import P.ResidueBoxProfiles.RampProfileBounds.NeZeroCondition5

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory.EnvBoxTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones ArtinLSeries.CutOutInWeightImpl

def ElimNeZeroCondition_11 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U envInProof US zc : ℝ} {FixMemMvPolynomialSymplecticGroup Q realInProof_114 Q₂ elimInProof_9 : ℕ} [NeZero FixMemMvPolynomialSymplecticGroup] [NeZero Q] [NeZero realInProof_114] [NeZero Q₂] [NeZero elimInProof_9],
    PowBoundAddBoundLamSqLeData h η β r k₀ → ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc 0 0 0 0 0 →
    4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 * Q ≤ FixMemMvPolynomialSymplecticGroup → 4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 * Q₂ ≤ realInProof_114 →
    10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → h * sc.T ^ 2 * Q ≤ Q₂ →
    envInProof ≤ Real.log FixMemMvPolynomialSymplecticGroup → Real.log FixMemMvPolynomialSymplecticGroup ≤ US → envInProof ≤ Real.log realInProof_114 → Real.log realInProof_114 + 10 * Real.log sc.T ≤ US →
    ∀ J : ∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc FixMemMvPolynomialSymplecticGroup ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η), ∀ J₂ : ∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc realInProof_114 ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η),
      ∀ (v : Fin 3) (A : MixedSampleSpace → BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q₂) (B' : MixedSampleSpace → BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q)
          (Z : MixedSampleSpace → BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => elimInProof_9), IsUniformLocal (fun o => (A o, (B' o, Z o))) →
          dist (((setoidInProof (some (onePointZMod_3 v)) Q₂ (FamImpl.productSubmodules fun x => (J₂ x).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y A) ⊞₂ ((setoidInProof (some (onePointZMod_3 v)) Q (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y (fun o => zMod_2 (B' o) (Z o)))) (((setoidInProof (some (onePointZMod_3 v)) Q₂ (FamImpl.productSubmodules fun x => (J₂ x).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y A) ⊞₂ ((setoidInProof (some (onePointZMod_3 v)) Q₂ (FamImpl.productSubmodules fun x => (J₂ x).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y (fun o => zMod_2 (A o) (zMod_2 (B' o) (Z o))))) ≤ C * ResidueFamilyEstimates.oneInProof sc 5 * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ)

set_option maxHeartbeats 800000 in
theorem mvPolynomialDvdAeval : ElimNeZeroCondition_11 := by
  obtain ⟨toXInProof, hK⟩ := ArtinLSeries.CutOutInWeightImpl.matrixInProof_102.logBound_118
  obtain ⟨countablePolynomial, CP, hP⟩ := MulNonposIffHPosTheory.envSubfieldIdentity
  refine ⟨max toXInProof countablePolynomial, 4 + |CP|, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U envInProof US zc FixMemMvPolynomialSymplecticGroup Q realInProof_114 Q₂ elimInProof_9 _ _ _ _ _ hN hR hOneLeMul_3 elimInProof_179 hY hAddBound_19 hl hLLeU hl₂ elimInProof_184
    J J₂ v A B' Z hU
  have hRK := hR.mono (le_max_left toXInProof countablePolynomial)
  have hRP := hR.mono (le_max_right toXInProof countablePolynomial)
  have hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc := hR.env.subfieldIdentity_2
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hscImpl.1
  have hLogBound_37 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hLogIdentity_355 : Real.log realInProof_114 ≤ US := by linarith
  set B : MixedSampleSpace → BoxShearEstimates.Box (fun _ : SubringOrderExponentTestData Φ β r => Q) := fun o => zMod_2 (B' o) (Z o) with hBdefImpl
  have hAB : IsUniformLocal fun o => (A o, B o) := by
    let e : (BoxShearEstimates.Box (fun _ : SubringOrderExponentTestData Φ β r => Q₂)) × ((BoxShearEstimates.Box (fun _ : SubringOrderExponentTestData Φ β r => Q)) ×
        (BoxShearEstimates.Box (fun _ : SubringOrderExponentTestData Φ β r => elimInProof_9))) ≃
        ((BoxShearEstimates.Box (fun _ : SubringOrderExponentTestData Φ β r => Q₂)) × (BoxShearEstimates.Box (fun _ : SubringOrderExponentTestData Φ β r => Q))) ×
          (BoxShearEstimates.Box (fun _ : SubringOrderExponentTestData Φ β r => elimInProof_9)) :=
      { toFun := fun p => ((p.1, zMod_2 p.2.1 p.2.2), p.2.2)
        invFun := fun p => (p.1.1, (fun α => p.1.2 α - ((p.2 α).val : ZMod Q), p.2))
        left_inv := fun p => Prod.ext rfl (Prod.ext (funext fun α => by simp [zMod_2]) rfl)
        right_inv := fun p => Prod.ext (Prod.ext rfl (funext fun α => by simp [zMod_2])) rfl }
    have h2 : IsUniformLocal fun o => ((A o, B o), Z o) := IsUniformLocal.comp hU (ResidueGeometry.uniqueApplySymmApply e)
    exact ((indepIff (E := fun o => (A o, B o)) (E' := Z)).1 h2).1
  have hA : IsUniformLocal A := ((indepIff (E := A) (E' := B)).1 hAB).1
  have hB : IsUniformLocal B := ((indepIff (E := A) (E' := B)).1 hAB).2.1
  have hAB' : IsUniformLocal fun o => zMod_2 (A o) (B o) :=
    addGt_25 hAB (fun b : BoxShearEstimates.Box (fun _ : SubringOrderExponentTestData Φ β r => Q) => fun α => ((b α).val : ZMod Q₂))
  by_cases hM0Impl : Fintype.card (SubringOrderExponentTestData Φ β r) = 0
  · haveI : IsEmpty (SubringOrderExponentTestData Φ β r) := Fintype.card_eq_zero_iff.mp hM0Impl
    rw [BoxNeZeroTheory.valueEqZero_581 _ A hA, BoxNeZeroTheory.valueEqZero_581 _ B hB,
      BoxNeZeroTheory.valueEqZero_581 _ _ hAB', dist_self]
    simp [hM0Impl]
  have hM1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hM0Impl)
  obtain ⟨labOfApply, hMatrixConditionGt⟩ := hK hN hRK hl hLLeU J
  obtain ⟨hBox_24, hBox_26⟩ := hK hN hRK hl₂ hLogIdentity_355 J₂
  clear hK
  have hρ : ((artinLSeriesCutOutInWeight_2 β r : ℝ≥0) : ℝ) ≠ 0 := by
    have : artinLSeriesCutOutInWeight_2 β r ≠ 0 := by
      unfold artinLSeriesCutOutInWeight_2
      have := hN.hOneLeR
      omega
    exact_mod_cast this
  have valuationAlgebraMap_5 : ∀ {q hNeZero_2 : ℕ} [NeZero q] [NeZero hNeZero_2]
      (hMatrixIdentity_15 : ∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc hNeZero_2 ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η))
      (artinLSeriesCutOutInWeight_11 : ∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc hNeZero_2 (ArtinLSeries.CutOutInWeightImpl.matrixInProof_102.dotProductInProof h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))),
      FamilyOperations.CondSuccCondition (FamImpl.smul (artinLSeriesCutOutInWeight_2 β r : ℝ≥0) (FamImpl.productSubmodules fun x => (hMatrixIdentity_15 x).toNeZeroSubmoduleZModDigitsData.toFamImpl)) (ShiftedCoefficientFamilies.famZMod (2 * r : ℝ≥0) artinLSeriesCutOutInWeight_11)
          ((artinLSeriesCutOutInWeight_2 β r : ℝ) * ResidueFamilyEstimates.oneInProof sc 1 * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r))) →
        FamilyOperations.CondSuccCondition (setoidInProof (Φ := Φ) (β := β) (r := r) (some (onePointZMod_3 v)) q (FamImpl.productSubmodules fun x => (hMatrixIdentity_15 x).toNeZeroSubmoduleZModDigitsData.toFamImpl))
          (FamImpl.smul ((artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹)
            (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : SubringOrderExponentTestData Φ β r => q) (some (onePointZMod_3 v)) (2 * r : ℝ≥0) (ShiftedCoefficientFamilies.famZMod (2 * r : ℝ≥0) artinLSeriesCutOutInWeight_11)))
          (ResidueFamilyEstimates.oneInProof sc 1 * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r))) := by
    intro q hNeZero_2 _ _ hMatrixIdentity_15 artinLSeriesCutOutInWeight_11 hJq X hX
    have hn := FamilyOperations.CondSuccCondition.smul ((artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹)
      (ShiftedCoefficientFamilies.evalIdentity_33 (q' := fun _ : SubringOrderExponentTestData Φ β r => q) (some (onePointZMod_3 v)) (2 * r : ℝ≥0) hJq)
    have hLeTransIdentity_4 : (artinLSeriesCutOutInWeight_2 β r : ℝ) ≠ 0 := by exact_mod_cast hρ
    refine (hn X hX).trans (le_of_eq ?_)
    rw [NNReal.coe_inv, NNReal.coe_natCast, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hLeTransIdentity_4, one_mul]
  have hS := hP hN hRP hOneLeMul_3 elimInProof_179 hY hAddBound_19 hl hLLeU hl₂ hLogIdentity_355 labOfApply hBox_24 v A B hAB
  clear hP
  set realInProof_142 : ℝ≥0 := (artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹ with integrableInProof_22
  set x₂ := (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : SubringOrderExponentTestData Φ β r => Q₂) (some (onePointZMod_3 v)) (2 * r : ℝ≥0) (ShiftedCoefficientFamilies.famZMod (2 * r : ℝ≥0) hBox_24)).Y A
  set y₁ := (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : SubringOrderExponentTestData Φ β r => Q) (some (onePointZMod_3 v)) (2 * r : ℝ≥0) (ShiftedCoefficientFamilies.famZMod (2 * r : ℝ≥0) labOfApply)).Y B
  set y₂ := (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : SubringOrderExponentTestData Φ β r => Q₂) (some (onePointZMod_3 v)) (2 * r : ℝ≥0)
    (ShiftedCoefficientFamilies.famZMod (2 * r : ℝ≥0) hBox_24)).Y (fun o => zMod_2 (A o) (B o))
  have algebraMapInProof_148 : (realInProof_142 : ℝ) ≤ 1 := by
    rw [integrableInProof_22, NNReal.coe_inv]
    refine inv_le_one_of_one_le₀ ?_
    have : 1 ≤ artinLSeriesCutOutInWeight_2 β r := by
      unfold artinLSeriesCutOutInWeight_2
      have := hN.hOneLeR
      omega
    exact_mod_cast this
  have hmid : dist (realInProof_142 • x₂ ⊞₂ realInProof_142 • y₁) (realInProof_142 • x₂ ⊞₂ realInProof_142 • y₂) ≤ |CP| * ResidueFamilyEstimates.oneInProof sc 5 := by
    rw [← RadialMetricAction.boxIdentity, ← RadialMetricAction.boxIdentity, RadialMetricAction.dist_smul_eq_mul]
    have h0 : 0 ≤ dist (x₂ ⊞₂ y₁) (x₂ ⊞₂ y₂) := dist_nonneg
    calc (realInProof_142 : ℝ) * dist (x₂ ⊞₂ y₁) (x₂ ⊞₂ y₂) ≤ 1 * dist (x₂ ⊞₂ y₁) (x₂ ⊞₂ y₂) :=
          mul_le_mul_of_nonneg_right algebraMapInProof_148 h0
      _ ≤ CP * ResidueFamilyEstimates.oneInProof sc 5 := by rw [one_mul]; exact hS
      _ ≤ |CP| * ResidueFamilyEstimates.oneInProof sc 5 :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (by linarith) _)
  have hSqrtIdentity_7 : ResidueFamilyEstimates.oneInProof sc 1 ≤ ResidueFamilyEstimates.oneInProof sc 5 := by
    unfold ResidueFamilyEstimates.oneInProof
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hExpIdentity_6 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 5 := Real.rpow_nonneg (by linarith) _
  set M := Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) with hM
  set a := (setoidInProof (Φ := Φ) (β := β) (r := r) (some (onePointZMod_3 v)) Q₂ (FamImpl.productSubmodules fun x => (J₂ x).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y A
    with ha
  set b := (setoidInProof (Φ := Φ) (β := β) (r := r) (some (onePointZMod_3 v)) Q (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y B
    with hb
  set c := (setoidInProof (Φ := Φ) (β := β) (r := r) (some (onePointZMod_3 v)) Q₂ (FamImpl.productSubmodules fun x => (J₂ x).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y
    (fun o => zMod_2 (A o) (B o)) with hc
  have n₁ : dist b (realInProof_142 • y₁) ≤ ResidueFamilyEstimates.oneInProof sc 1 * M := valuationAlgebraMap_5 J labOfApply hMatrixConditionGt B hB
  have n₂ : dist a (realInProof_142 • x₂) ≤ ResidueFamilyEstimates.oneInProof sc 1 * M := valuationAlgebraMap_5 J₂ hBox_24 hBox_26 A hA
  have n₃ : dist c (realInProof_142 • y₂) ≤ ResidueFamilyEstimates.oneInProof sc 1 * M := valuationAlgebraMap_5 J₂ hBox_24 hBox_26 _ hAB'
  have coreInProof_94 : ResidueFamilyEstimates.oneInProof sc 1 * M ≤ ResidueFamilyEstimates.oneInProof sc 5 * M := mul_le_mul_of_nonneg_right hSqrtIdentity_7 (Real.sqrt_nonneg _)
  have fullCondition : |CP| * ResidueFamilyEstimates.oneInProof sc 5 ≤ |CP| * (ResidueFamilyEstimates.oneInProof sc 5 * M) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hExpIdentity_6 hM1) (abs_nonneg _)
  have hsplit : (4 + |CP|) * ResidueFamilyEstimates.oneInProof sc 5 * M = 4 * (ResidueFamilyEstimates.oneInProof sc 5 * M) + |CP| * (ResidueFamilyEstimates.oneInProof sc 5 * M) := by ring
  calc dist (a ⊞₂ b) (a ⊞₂ c)
      ≤ dist (a ⊞₂ b) (realInProof_142 • x₂ ⊞₂ realInProof_142 • y₁) + dist (realInProof_142 • x₂ ⊞₂ realInProof_142 • y₁) (realInProof_142 • x₂ ⊞₂ realInProof_142 • y₂) +
          dist (realInProof_142 • x₂ ⊞₂ realInProof_142 • y₂) (a ⊞₂ c) := dist_triangle4 _ _ _ _
    _ ≤ (dist a (realInProof_142 • x₂) + dist b (realInProof_142 • y₁)) + |CP| * ResidueFamilyEstimates.oneInProof sc 5 +
          (dist (realInProof_142 • x₂) a + dist (realInProof_142 • y₂) c) :=
        add_le_add_three (RadialMetricAction.distBound _ _ _ _) hmid (RadialMetricAction.distBound _ _ _ _)
    _ ≤ (4 + |CP|) * ResidueFamilyEstimates.oneInProof sc 5 * M := by
        rw [dist_comm (realInProof_142 • x₂) a, dist_comm (realInProof_142 • y₂) c, hsplit]
        linarith

end ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory.EnvBoxTheory_2
