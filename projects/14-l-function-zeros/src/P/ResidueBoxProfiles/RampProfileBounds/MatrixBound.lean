module

public import P.ResidueBoxProfiles.RampProfileBounds.DotProduct
public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueBoxProfiles.RampProfileBounds.ExistsNeZeroLogCondition
public import P.ResidueBoxProfiles.RampProfileBounds.HrUnfold
public import P.ResidueBoxProfiles.RampProfileBounds.CoeffCondition
public import P.GaloisReductionEstimates.EquivariantFamilies.FoldrToList
public import P.ResidueBoxProfiles.RationalPointProperty.Chart
public import P.ResidueBoxProfiles.ShiftedFamilyCores.MulVec
public import P.ResidueBoxProfiles.RampProfileBounds.PowBound2
public import P.ResidueBoxProfiles.RampProfileBounds.FamGt
public import P.RationalPointApproximation.FamilyOperations.PointsHy
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.matrixInProof_102.CardLeOfSurjectiveHPosTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem valuationStrictBound_3 {Γ : Type} [Fintype Γ] {y y' y'' : FamImpl w Γ} {e e' : ℝ} (h : CondSuccCondition y y' e)
    (h' : CondSuccCondition y' y'' e') : CondSuccCondition y y'' (e + e') := fun X hX =>
  (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem existsEqAddOfLeIterateAddApplySubset {Γ : Type} [Fintype Γ] {y y' : FamImpl w Γ} {e e' : ℝ} (h : CondSuccCondition y y' e) (he : e ≤ e') :
    CondSuccCondition y y' e' := fun X hX => (h X hX).trans he

theorem spanIdentity_3 {σ : Type} (c : ℝ≥0) (s : Finset σ) (x : σ → w.A.M.F) :
    c • boxSum s x = boxSum s fun k => c • x k := by
  show c • (s.toList.map x).foldr (· ⊞₂ ·) 0 = (s.toList.map fun k => c • x k).foldr (· ⊞₂ ·) 0
  induction s.toList with
  | nil => exact RadialMetricAction.valueEqZero_10 c
  | cons i l ih =>
    show c • (x i ⊞₂ (l.map x).foldr (· ⊞₂ ·) 0) = c • x i ⊞₂ (l.map fun k => c • x k).foldr (· ⊞₂ ·) 0
    rw [RadialMetricAction.boxIdentity, ih]

theorem famGt_9 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)] {Γ' : Type}
    [Fintype Γ'] (c : ℝ≥0) (f : Γ' → ∀ α, Γ α) (hf : SubmoduleCondition_3 f) (G : ∀ α, FamImpl w (Γ α)) :
    CondSuccCondition (FamImpl.smul c (comapSubmodule f hf (FamImpl.productSubmodules G))) (comapSubmodule f hf (FamImpl.productSubmodules fun α => FamImpl.smul c (G α))) 0 := by
  intro X _
  show dist (c • boxSum Finset.univ fun α => (G α).Y fun o => f (X o) α)
    (boxSum Finset.univ fun α => c • (G α).Y fun o => f (X o) α) ≤ 0
  rw [spanIdentity_3, dist_self]

theorem comapSubmoduleGt_6 {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ) (f : Γ' → Γ) (hf : SubmoduleCondition_3 f) (z : Fin k → FamImpl w Γ) :
    CondSuccCondition (FamilyOperations.aevalEqAlgebraMap hν pt t R fun v => comapSubmodule f hf (z v)) (comapSubmodule f hf (FamilyOperations.aevalEqAlgebraMap hν pt t R z)) 0 := by
  intro X _
  exact (dist_self _).le

end ArtinLSeries.CutOutInWeightImpl.matrixInProof_102.CardLeOfSurjectiveHPosTheory

namespace ArtinLSeries.CutOutInWeightImpl.matrixInProof_102

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones ArtinLSeries.CutOutInWeightImpl

theorem matrixBound_112 : ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U envInProof US zc : ℝ} {FixMemMvPolynomialSymplecticGroup Q : ℕ} [NeZero FixMemMvPolynomialSymplecticGroup] [NeZero Q] {R₀ : ℕ},
    PowBoundAddBoundLamSqLeData h η β r k₀ → ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc 0 0 0 0 0 → LogCondition_3 β r sc envInProof US FixMemMvPolynomialSymplecticGroup Q →
    artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ (J : ∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc FixMemMvPolynomialSymplecticGroup ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η))
      (labOfApply : ∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc FixMemMvPolynomialSymplecticGroup (dotProductInProof h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))),
      CondSuccCondition (FamImpl.smul (artinLSeriesCutOutInWeight_2 β r : ℝ≥0) (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl)) (ShiftedCoefficientFamilies.famZMod (2 * r : ℝ≥0) labOfApply)
          ((artinLSeriesCutOutInWeight_2 β r : ℝ) * ResidueFamilyEstimates.oneInProof sc 1 * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r))) →
        CondSuccCondition (famBox_3 h Q R₀ (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl))
          (FamilyOperations.comapSubmodule (boxInProof_5 β r Φ Q) (FamilyOperations.uniqueApplySymmApply _)
            (FamImpl.productSubmodules fun α => detEqFromCols h η β r k₀ Q labOfApply α)) (ResidueFamilyEstimates.oneInProof sc 6) := by
  obtain ⟨subringInProof_20, hJcImpl⟩ := existsNeZeroLogCondition_3
  refine ⟨max subringInProof_20 1, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U envInProof US zc FixMemMvPolynomialSymplecticGroup Q _ _ R₀ hN hR hS hR₀ envInProof_2 J labOfApply hJImpl
  obtain ⟨-, -, -, hCoeffConditionFam⟩ := hJcImpl hN (hR.mono (le_max_left subringInProof_20 1)) hS J
  have hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc := hR.env.subfieldIdentity_2
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hscImpl.1
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have algebraMapInProof_151 : (2 : ℝ) ≤ (artinLSeriesCutOutInWeight_2 β r : ℝ) := by
    have : 2 ≤ artinLSeriesCutOutInWeight_2 β r := by unfold artinLSeriesCutOutInWeight_2; have := hN.hOneLeR; omega
    exact_mod_cast this
  have intermediateFieldInProof_131 : sc.T ≤ h := by
    have h1 : sc.T ^ (max subringInProof_20 1) ≤ h := hR.env.maxBound
    have h2 : sc.T ≤ sc.T ^ (max subringInProof_20 1) := le_self_pow₀ coefficientNormInProof (by omega)
    linarith
  have ht0Impl : 0 ≤ artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r := by unfold artinLSeriesCutOutInWeight_3; have := hN.h_pos; positivity
  have htrImpl : ((Real.toNNReal (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) : ℝ≥0) : ℝ) = artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r := Real.coe_toNNReal _ ht0Impl
  have tendstoFilter_6 : sc.T ≤ ((Real.toNNReal (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) : ℝ≥0) : ℝ) := by
    rw [htrImpl]; unfold artinLSeriesCutOutInWeight_3; nlinarith
  have htposImpl : (0 : ℝ≥0) < Real.toNNReal (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) := by
    have : (0 : ℝ) < ((Real.toNNReal (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) : ℝ≥0) : ℝ) := by linarith
    exact_mod_cast this
  set t : ℝ≥0 := Real.toNNReal (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) with htdef
  have normAddLe : (0 : ℝ) < (t : ℝ) := by exact_mod_cast htposImpl
  have hG₀ : sc.G ^ 2 ≤ (R₀ : ℝ) / t := by
    rw [le_div_iff₀ normAddLe, htrImpl]; nlinarith [sq_nonneg sc.G]
  have hGK : sc.G ^ 2 ≤ (artinLSeriesCutOutInWeight_6 h β r sc : ℝ) / t := by
    rw [le_div_iff₀ normAddLe, htrImpl]
    have hc := Nat.le_ceil (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r * sc.G ^ 2)
    have : (artinLSeriesCutOutInWeight_6 h β r sc : ℝ) = (⌈artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r * sc.G ^ 2⌉₊ : ℝ) + 2 := by
      unfold artinLSeriesCutOutInWeight_6; push_cast; ring
    rw [this]; nlinarith
  set M : ℕ := Fintype.card (SubringOrderExponentTestData Φ β r) with hMdefImpl
  have lieInProof_141 : (M : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hR.env.hCardLePow
  have hK1 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow coefficientNormInProof (by norm_num)
  have hMBound_8 : Fintype.card (Φ × Fin (r + 1)) ≤ M :=
    Fintype.card_le_of_surjective Prod.fst fun a => ⟨(a, 0), rfl⟩
  have hz : ∀ (v : Fin 3) (α : Φ × Fin (r + 1)), CoeffCondition_3 (FamImpl.smul ((artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹)
      (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : Unit × Fin (artinLSeriesCutOutInWeight β r + 1) => Q) (some (onePointZMod_3 v)) (2 * r : ℝ≥0)
        (ShiftedCoefficientFamilies.famZMod (Q := fun _ : Unit × Fin (artinLSeriesCutOutInWeight β r + 1) => FixMemMvPolynomialSymplecticGroup) (2 * r : ℝ≥0) fun b => labOfApply (α, b.2))))
      ((artinLSeriesCutOutInWeight_6 h β r sc : ℝ) / t) (ResidueFamilyEstimates.oneInProof sc 5) := by
    intro v α
    haveI : Nonempty Φ := ⟨α.1⟩
    have hFilterIdentity_3 : artinLSeriesCutOutInWeight β r + 2 * r + 1 ≤ M := by
      have e : M = Fintype.card Φ * (r + 1) * (artinLSeriesCutOutInWeight β r + 1) := by
        rw [hMdefImpl]; simp only [SubringOrderExponentTestData, Fintype.card_prod, Fintype.card_fin]
      have h1 : 1 ≤ Fintype.card Φ := Fintype.card_pos
      have h2 : 1 ≤ artinLSeriesCutOutInWeight β r := Nat.ceil_pos.2 (by have := hN.hValuePos; have := hN.hOneLeR; positivity)
      rw [e]
      calc artinLSeriesCutOutInWeight β r + 2 * r + 1 ≤ (r + 1) * (artinLSeriesCutOutInWeight β r + 1) := by
            nlinarith [Nat.le_mul_of_pos_right r h2]
        _ ≤ Fintype.card Φ * (r + 1) * (artinLSeriesCutOutInWeight β r + 1) := by
            rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ h1
    have hUnivEqHcard : ((artinLSeriesCutOutInWeight β r : ℝ) + 2 * r + 1) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      have : ((artinLSeriesCutOutInWeight β r : ℝ) + 2 * r + 1) ≤ (M : ℝ) := by exact_mod_cast hFilterIdentity_3
      linarith
    have hvImpl : ∀ u : ℤ, some (onePointZMod_3 v) = some u → |u| ≤ 2 := by
      intro u hu
      fin_cases v <;> simp [onePointZMod_3] at hu <;> subst hu <;> norm_num
    have hIsLocalizationEqMvPolynomial : (((artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by
      have : (1 : ℝ≥0) ≤ (artinLSeriesCutOutInWeight_2 β r : ℝ≥0) := by
        have : (2 : ℝ≥0) ≤ (artinLSeriesCutOutInWeight_2 β r : ℝ≥0) := by exact_mod_cast algebraMapInProof_151
        exact le_trans (by norm_num) this
      exact_mod_cast inv_le_one_of_one_le₀ this
    have hρ : (((artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) + (artinLSeriesCutOutInWeight β r : ℕ) + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      push_cast at hIsLocalizationEqMvPolynomial ⊢
      linarith
    have hQ' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q := by
      have hs := hS.2.2.2.2
      have hAlgebraMapIdentity_16 : 0 ≤ sc.τ * Q := mul_nonneg sc.valuePos_2.le (Nat.cast_nonneg _)
      rcases le_or_gt 0 (10 * sc.Y ^ sc.n) with ha | ha
      · nlinarith
      · nlinarith
    have hAddBound_19 : (Q : ℝ) ≤ FixMemMvPolynomialSymplecticGroup := by
      have hs := hS.1
      have hAevalGtElim : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
      have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ artinLSeriesCutOutInWeight β r := one_le_pow₀ (by norm_num)
      have h5 : (1 : ℝ) ≤ (artinLSeriesCutOutInWeight β r + 1 : ℝ) := by linarith [(Nat.cast_nonneg (artinLSeriesCutOutInWeight β r) : (0 : ℝ) ≤ _)]
      have h6Impl : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ coefficientNormInProof
      have h7 : (1 : ℝ) ≤ (4 : ℝ) ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h4 h5) h6Impl
      nlinarith
    have differentiableOnEqExp : Real.log FixMemMvPolynomialSymplecticGroup + Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by
      have hQPos : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
      have := Real.log_le_log hQPos hAddBound_19
      linarith [hS.2.2.2.1]
    have hnm : (Fintype.card (Unit × Fin (artinLSeriesCutOutInWeight β r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul, Nat.cast_add, Nat.cast_one]
      have : (0 : ℝ) ≤ 2 * r := by positivity
      linarith
    exact CutOutInWeightImpl.MeasureTheoryMonoTheory.coeffCondition_4
      (ShiftedCoefficientFamilies.coeffConditionFam (Q := fun _ : Unit × Fin (artinLSeriesCutOutInWeight β r + 1) => FixMemMvPolynomialSymplecticGroup)
        (Q' := fun _ : Unit × Fin (artinLSeriesCutOutInWeight β r + 1) => Q) hscImpl (some (onePointZMod_3 v)) hvImpl (2 * r : ℝ≥0)
        ((artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹) hρ (fun b => labOfApply (α, b.2)) (fun _ => hQ') (fun _ => differentiableOnEqExp) hnm) hGK
  have hValueNeZero_21 : ∀ i : Fin 3, CondSuccCondition (setoidInProof (Φ := Φ) (β := β) (r := r) (some (onePointZMod_3 i)) Q
      (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl))
      (comapSubmodule (boxInProof_5 β r Φ Q) (FamilyOperations.uniqueApplySymmApply _) (FamImpl.productSubmodules fun α =>
        FamImpl.smul ((artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹)
          (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : Unit × Fin (artinLSeriesCutOutInWeight β r + 1) => Q) (some (onePointZMod_3 i)) (2 * r : ℝ≥0)
            (ShiftedCoefficientFamilies.famZMod (Q := fun _ : Unit × Fin (artinLSeriesCutOutInWeight β r + 1) => FixMemMvPolynomialSymplecticGroup) (2 * r : ℝ≥0) fun b => labOfApply (α, b.2)))))
      (ResidueFamilyEstimates.oneInProof sc 1 * Real.sqrt M) := by
    intro i
    have e1 := CondSuccCondition.smul ((artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹)
      (ShiftedCoefficientFamilies.evalIdentity_33 (q' := fun _ : SubringOrderExponentTestData Φ β r => Q) (some (onePointZMod_3 i)) (2 * r : ℝ≥0) hJImpl)
    have e2 := ShiftedCoefficientFamilies.evalIdentity_33 (q' := fun _ : SubringOrderExponentTestData Φ β r => Q) (some (onePointZMod_3 i)) (2 * r : ℝ≥0)
      (FullImpl.FoldrToListTheory.famGt_3 (q := fun _ : SubringOrderExponentTestData Φ β r => FixMemMvPolynomialSymplecticGroup)
        (fun x => FamImpl.smul (((artinLSeriesCutOutInWeight β r - (x.2 : ℕ) : ℕ) : ℝ≥0) + 2 * r) (labOfApply x).toNeZeroSubmoduleZModDigitsData.toFamImpl))
    have e3Impl := ShiftedCoefficientFamilies.evalIdentityGt (q := fun _ : SubringOrderExponentTestData Φ β r => FixMemMvPolynomialSymplecticGroup) (q' := fun _ : SubringOrderExponentTestData Φ β r => Q)
      (some (onePointZMod_3 i)) (2 * r : ℝ≥0) (fun α => FamImpl.productSubmodules fun b : Unit × Fin (artinLSeriesCutOutInWeight β r + 1) =>
        FamImpl.smul (((artinLSeriesCutOutInWeight β r - (b.2 : ℕ) : ℕ) : ℝ≥0) + 2 * r) (labOfApply (α, b.2)).toNeZeroSubmoduleZModDigitsData.toFamImpl)
    have e4 := CondSuccCondition.smul ((artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹) (CardLeOfSurjectiveHPosTheory.valuationStrictBound_3 e2 e3Impl)
    have e5 := CardLeOfSurjectiveHPosTheory.famGt_9 ((artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹) _
      (FamilyOperations.uniqueApplySymmApply (ShiftedCoefficientFamilies.boxInProof_5 fun _ : SubringOrderExponentTestData Φ β r => Q))
      (fun α => ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : Unit × Fin (artinLSeriesCutOutInWeight β r + 1) => Q) (some (onePointZMod_3 i)) (2 * r : ℝ≥0)
        (ShiftedCoefficientFamilies.famZMod (Q := fun _ : Unit × Fin (artinLSeriesCutOutInWeight β r + 1) => FixMemMvPolynomialSymplecticGroup) (2 * r : ℝ≥0) fun b => labOfApply (α, b.2)))
    refine CardLeOfSurjectiveHPosTheory.existsEqAddOfLeIterateAddApplySubset (CardLeOfSurjectiveHPosTheory.valuationStrictBound_3 (CardLeOfSurjectiveHPosTheory.valuationStrictBound_3 e1 e4) e5) ?_
    have kInProof : (0 : ℝ) < (artinLSeriesCutOutInWeight_2 β r : ℝ) := by linarith
    push_cast
    field_simp
    simp
  have c1 := pointsInProof_2 injectiveInProof_13 gcdCondition (by norm_num) htposImpl
    (le_max_left R₀ (Fintype.card (Φ × Fin (r + 1)) * artinLSeriesCutOutInWeight_6 h β r sc))
    (fun i => setoidInProof (Φ := Φ) (β := β) (r := r) (some (onePointZMod_3 i)) Q (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl))
    (o := 2 * ResidueFamilyEstimates.oneInProof sc 5) fun i => CutOutInWeightImpl.MeasureTheoryMonoTheory.coeffCondition_4 (hCoeffConditionFam i) hG₀
  have c2 := CondSuccCondition.aevalEqAlgebraMap injectiveInProof_13 gcdCondition (by norm_num) htposImpl
    (max R₀ (Fintype.card (Φ × Fin (r + 1)) * artinLSeriesCutOutInWeight_6 h β r sc)) hValueNeZero_21
  have c3Impl := CardLeOfSurjectiveHPosTheory.comapSubmoduleGt_6 injectiveInProof_13 (0, 1) t
    (max R₀ (Fintype.card (Φ × Fin (r + 1)) * artinLSeriesCutOutInWeight_6 h β r sc)) (boxInProof_5 β r Φ Q) (FamilyOperations.uniqueApplySymmApply _)
    fun i => FamImpl.productSubmodules fun α => FamImpl.smul ((artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹)
      (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : Unit × Fin (artinLSeriesCutOutInWeight β r + 1) => Q) (some (onePointZMod_3 i)) (2 * r : ℝ≥0)
        (ShiftedCoefficientFamilies.famZMod (Q := fun _ : Unit × Fin (artinLSeriesCutOutInWeight β r + 1) => FixMemMvPolynomialSymplecticGroup) (2 * r : ℝ≥0) fun b => labOfApply (α, b.2)))
  have ofNatCond := CondSuccCondition.comapSubmodule (FamilyOperations.uniqueApplySymmApply (boxInProof_5 β r Φ Q))
    (famGt injectiveInProof_13 gcdCondition (by norm_num) htposImpl
      (le_max_right R₀ (Fintype.card (Φ × Fin (r + 1)) * artinLSeriesCutOutInWeight_6 h β r sc)) _ hz)
  refine CardLeOfSurjectiveHPosTheory.existsEqAddOfLeIterateAddApplySubset
    (CardLeOfSurjectiveHPosTheory.valuationStrictBound_3 c1 (CardLeOfSurjectiveHPosTheory.valuationStrictBound_3 c2 (CardLeOfSurjectiveHPosTheory.valuationStrictBound_3 c3Impl ofNatCond))) ?_
  obtain ⟨pointSubmoduleLePow, b1Impl, -, -, -, -⟩ := ShiftedCoefficientFamilies.MeasureTheoryBigOperatorsTheory_2.powBoundInProof_161 hscImpl
  have hExpIdentity_20 : ResidueFamilyEstimates.oneInProof sc 1 ≤ ResidueFamilyEstimates.oneInProof sc 5 := by
    rw [ShiftedCoefficientFamilies.MeasureTheoryBigOperatorsTheory_2.powIdentity_166, ShiftedCoefficientFamilies.MeasureTheoryBigOperatorsTheory_2.powIdentity_166]
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hByIdentity_439 : 1 / sc.T ≤ ResidueFamilyEstimates.oneInProof sc 5 := by
    rw [ShiftedCoefficientFamilies.MeasureTheoryBigOperatorsTheory_2.powIdentity_166, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hExpIdentity_6 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 5 := by rw [ShiftedCoefficientFamilies.MeasureTheoryBigOperatorsTheory_2.powIdentity_166]; exact Real.rpow_nonneg (by linarith) _
  have hitImpl : 1 / (t : ℝ) ≤ 1 / sc.T := one_div_le_one_div_of_le hT0Impl tendstoFilter_6
  set K := sc.T ^ (1 / 1000 : ℝ) with hLogIdentity_4
  have hsq : Real.sqrt M ≤ K := by
    have hs0 := Real.sqrt_nonneg (M : ℝ)
    have hs2Impl := Real.sq_sqrt (Nat.cast_nonneg M : (0 : ℝ) ≤ M)
    nlinarith
  have hB : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ K := by
    have : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ M := by exact_mod_cast hMBound_8
    linarith
  have hB0 : (0 : ℝ) ≤ Fintype.card (Φ × Fin (r + 1)) := Nat.cast_nonneg _
  have hMulEqBy_211 : ResidueFamilyEstimates.oneInProof sc 5 ≤ K * ResidueFamilyEstimates.oneInProof sc 5 := by
    have := mul_le_mul_of_nonneg_right hK1 hExpIdentity_6
    linarith
  have k1Impl : ResidueFamilyEstimates.oneInProof sc 1 * Real.sqrt M ≤ ResidueFamilyEstimates.oneInProof sc 6 / 200 :=
    calc ResidueFamilyEstimates.oneInProof sc 1 * Real.sqrt M ≤ ResidueFamilyEstimates.oneInProof sc 5 * K := mul_le_mul hExpIdentity_20 hsq (Real.sqrt_nonneg _) hExpIdentity_6
      _ = K * ResidueFamilyEstimates.oneInProof sc 5 := mul_comm _ _
      _ ≤ ResidueFamilyEstimates.oneInProof sc 6 / 200 := pointSubmoduleLePow
  have k2Impl : 2 * ResidueFamilyEstimates.oneInProof sc 5 * Fintype.card (Φ × Fin (r + 1)) ≤ 2 * (ResidueFamilyEstimates.oneInProof sc 6 / 200) := by
    have h1 : ResidueFamilyEstimates.oneInProof sc 5 * Fintype.card (Φ × Fin (r + 1)) ≤ ResidueFamilyEstimates.oneInProof sc 5 * K := mul_le_mul_of_nonneg_left hB hExpIdentity_6
    have h2 : ResidueFamilyEstimates.oneInProof sc 5 * K = K * ResidueFamilyEstimates.oneInProof sc 5 := mul_comm _ _
    have h3 : 2 * ResidueFamilyEstimates.oneInProof sc 5 * Fintype.card (Φ × Fin (r + 1)) =
        2 * (ResidueFamilyEstimates.oneInProof sc 5 * Fintype.card (Φ × Fin (r + 1))) := by ring
    rw [h3]
    linarith
  have k3 : 22 / (t : ℝ) * Fintype.card (Φ × Fin (r + 1)) ≤ 22 * (ResidueFamilyEstimates.oneInProof sc 6 / 200) := by
    have h1 : 1 / (t : ℝ) * Fintype.card (Φ × Fin (r + 1)) ≤ ResidueFamilyEstimates.oneInProof sc 5 * K :=
      mul_le_mul (hitImpl.trans hByIdentity_439) hB hB0 hExpIdentity_6
    have h2 : ResidueFamilyEstimates.oneInProof sc 5 * K = K * ResidueFamilyEstimates.oneInProof sc 5 := mul_comm _ _
    have h3 : 22 / (t : ℝ) * Fintype.card (Φ × Fin (r + 1)) =
        22 * (1 / (t : ℝ) * Fintype.card (Φ × Fin (r + 1))) := by ring
    rw [h3]
    linarith
  have k4 : 4 * (2 * ResidueFamilyEstimates.oneInProof sc 5) ≤ 8 * (ResidueFamilyEstimates.oneInProof sc 6 / 200) := by linarith
  have k5 : 4 / (t : ℝ) + 2 / (t : ℝ) ≤ 6 * (ResidueFamilyEstimates.oneInProof sc 6 / 200) := by
    have h3 : 4 / (t : ℝ) + 2 / (t : ℝ) = 6 * (1 / (t : ℝ)) := by ring
    rw [h3]
    linarith
  have hfin : 4 * (2 * ResidueFamilyEstimates.oneInProof sc 5) + (4 / (t : ℝ) + 2 / (t : ℝ)) + ResidueFamilyEstimates.oneInProof sc 1 * Real.sqrt M +
      2 * ResidueFamilyEstimates.oneInProof sc 5 * Fintype.card (Φ × Fin (r + 1)) + 22 / (t : ℝ) * Fintype.card (Φ × Fin (r + 1)) ≤
      ResidueFamilyEstimates.oneInProof sc 6 := by
    linarith
  refine le_trans (le_of_eq ?_) hfin
  ring

end ArtinLSeries.CutOutInWeightImpl.matrixInProof_102
