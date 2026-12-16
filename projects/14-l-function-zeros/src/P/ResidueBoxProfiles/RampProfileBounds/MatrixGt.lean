module
public import P.BoxTileEstimates.SaturatedSystems.SysCore
public import P.GaloisReductionEstimates.EquivariantFamilies.FoldrToList
public import P.ResidueBoxProfiles.RationalPointProperty.Chart
public import P.ResidueBoxProfiles.ShiftedFamilyCores.MulVec
public import P.ResidueBoxProfiles.RampProfileBounds.OnePointZMod
public import P.ResidueBoxProfiles.RampProfileBounds.PowBound2
public import P.RationalPointApproximation.FamilyOperations.PointsHy
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
public import P.ResidueBoxProfiles.RampProfileBounds.CoeffCondition
public import P.ResidueBoxProfiles.RampProfileBounds.FamGt

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FullImpl
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

namespace FoldrToListTheory

theorem yInProof_2 {Γ : Type} [Fintype Γ] {y y' y'' : FamImpl w Γ} {e e' : ℝ} (h : CondSuccCondition y y' e)
    (h' : CondSuccCondition y' y'' e') : CondSuccCondition y y'' (e + e') := fun X hX =>
  (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem sqrtInProof_11 {Γ : Type} [Fintype Γ] {y y' : FamImpl w Γ} {e e' : ℝ} (h : CondSuccCondition y y' e) (he : e ≤ e') :
    CondSuccCondition y y' e' := fun X hX => (h X hX).trans he

theorem spanIdentity_129 {σ : Type} (c : ℝ≥0) (s : Finset σ) (x : σ → w.A.M.F) :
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
  rw [spanIdentity_129, dist_self]

theorem comapSubmoduleGt_6 {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ) (f : Γ' → Γ) (hf : SubmoduleCondition_3 f) (z : Fin k → FamImpl w Γ) :
    CondSuccCondition (FamilyOperations.aevalEqAlgebraMap hν pt t R fun v => comapSubmodule f hf (z v)) (comapSubmodule f hf (FamilyOperations.aevalEqAlgebraMap hν pt t R z)) 0 := by
  intro X _
  exact (dist_self _).le

theorem gcdCondition_5 : FamilyOperations.GcdCondition (![0, 1, 2] : Fin 3 → ℤ) (1, 0) :=
  ⟨by decide, fun v => by simp⟩

theorem finCasesLe (i : Fin 3) : ∀ u : ℤ, artinLSeriesFilter_2 i = some u → |u| ≤ 2 := by
  intro u hu
  fin_cases i <;> simp [artinLSeriesFilter_2] at hu <;> subst hu <;> norm_num

end FoldrToListTheory

open FoldrToListTheory in
theorem matrixGt_22 {sc : UltrafilterTendstoAtTopRepData} (hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc) {Φ : Type} [Fintype Φ] [DecidableEq Φ] [Nonempty Φ] {m k : ℕ}
    {q q' : ℕ} [NeZero q] [NeZero q'] {a : Φ → ℕ → ℝ → ℝ≥0} (hst : ∀ φ, MeasurableCondition sc.n (a φ))
    (ha : ∀ φ j μ, a φ j μ ≤ 1) (J : ∀ φ, w.AtTopMeasureCondition sc q (a φ))
    (hmkImpl : (m : ℝ) + k + 4 ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : 3 ^ m * (m + 1) * (q' : ℝ) * sc.T ^ 10 ≤ q)
    (differentiableOnEqExp : Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ))
    (hq' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q') {ϖ : ℝ≥0} (hLe_57 : sc.T ≤ ϖ) (realInProof_86 : (ϖ : ℝ) ≤ sc.G)
    {R' R₁ : ℕ} (hR' : (ϖ : ℝ) * sc.G ^ 2 ≤ R') (hR₁ : Fintype.card Φ * R' ≤ R₁) :
    CondSuccCondition (famInProof_3 ϖ R₁ fun v => ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : Φ × Fin (m + 1) => q') v (artinLSeriesFull k v)
        (ShiftedCoefficientFamilies.famZMod (Q := fun _ : Φ × Fin (m + 1) => q) (artinLSeriesFull k v) fun α => J α.1))
      (comapSubmodule (ShiftedCoefficientFamilies.boxInProof_5 fun _ : Φ × Fin (m + 1) => q')
        (FamilyOperations.uniqueApplySymmApply (ShiftedCoefficientFamilies.boxInProof_5 fun _ : Φ × Fin (m + 1) => q'))
        (FamImpl.productSubmodules fun φ => famZMod_6 m k (J φ) q' ϖ R'))
      (ResidueFamilyEstimates.oneInProof sc 6) ∧
    ∀ v : SpecAlgebraicClosureCarrier, (∀ u : ℤ, v = some u → |u| ≤ 2) →
      CoeffCondition_3 (FamImpl.smul (padicIntDistinct v) (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : Φ × Fin (m + 1) => q') v (artinLSeriesFull k v)
        (ShiftedCoefficientFamilies.famZMod (Q := fun _ : Φ × Fin (m + 1) => q) (artinLSeriesFull k v) fun α => J α.1))) (R₁ / ϖ) (ResidueFamilyEstimates.oneInProof sc 5) := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hscImpl.1
  have hValueNeZero_16 : (0 : ℝ) < ϖ := by linarith
  have hNNRealIdentity_11 : (0 : ℝ≥0) < ϖ := by exact_mod_cast hValueNeZero_16
  have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have algebraMapInProof_149 : ∀ v : SpecAlgebraicClosureCarrier, ((padicIntDistinct v : ℝ≥0) : ℝ) + m + ((artinLSeriesFull k v : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro v
    cases v <;> simp [padicIntDistinct, artinLSeriesFull] <;> linarith
  have hCardEqBy_143 : (Fintype.card (Unit × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul, Nat.cast_add, Nat.cast_one]
    linarith
  have hCardLeR : R' ≤ R₁ := le_trans (Nat.le_mul_of_pos_left R' Fintype.card_pos) hR₁
  have hG' : sc.G ^ 2 ≤ (R' : ℝ) / ϖ := by
    rw [le_div_iff₀ hValueNeZero_16, mul_comm]
    exact hR'
  have hG₁ : sc.G ^ 2 ≤ (R₁ : ℝ) / ϖ :=
    hG'.trans (div_le_div_of_nonneg_right (by exact_mod_cast hCardLeR) hValueNeZero_16.le)
  refine ⟨?_, fun v hvImpl => CutOutInWeightImpl.MeasureTheoryMonoTheory.coeffCondition_4
    (ShiftedCoefficientFamilies.coeffConditionFam (Q := fun _ : Φ × Fin (m + 1) => q) (Q' := fun _ : Φ × Fin (m + 1) => q') hscImpl v hvImpl
      (artinLSeriesFull k v) (padicIntDistinct v) (algebraMapInProof_149 v) (fun α => J α.1) (fun _ => hq') (fun _ => differentiableOnEqExp) hnm) hG₁⟩
  have hz : ∀ (i : Fin 3) (φ : Φ), CoeffCondition_3 (FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i))
      (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : Unit × Fin (m + 1) => q') (artinLSeriesFilter_2 i) (artinLSeriesFull k (artinLSeriesFilter_2 i))
        (ShiftedCoefficientFamilies.famZMod (Q := fun _ : Unit × Fin (m + 1) => q) (artinLSeriesFull k (artinLSeriesFilter_2 i)) fun _ => J φ)))
      ((R' : ℝ) / ϖ) (ResidueFamilyEstimates.oneInProof sc 5) := fun i φ =>
    CutOutInWeightImpl.MeasureTheoryMonoTheory.coeffCondition_4
      (ShiftedCoefficientFamilies.coeffConditionFam (Q := fun _ : Unit × Fin (m + 1) => q) (Q' := fun _ : Unit × Fin (m + 1) => q') hscImpl
        (artinLSeriesFilter_2 i) (finCasesLe i) (artinLSeriesFull k (artinLSeriesFilter_2 i)) (padicIntDistinct (artinLSeriesFilter_2 i)) (algebraMapInProof_149 _) (fun _ => J φ)
        (fun _ => hq') (fun _ => differentiableOnEqExp) hCardEqBy_143) hG'
  have h1 : ∀ v : SpecAlgebraicClosureCarrier, CondSuccCondition
      (FamImpl.smul (padicIntDistinct v) (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : Φ × Fin (m + 1) => q') v (artinLSeriesFull k v)
        (ShiftedCoefficientFamilies.famZMod (Q := fun _ : Φ × Fin (m + 1) => q) (artinLSeriesFull k v) fun α => J α.1)))
      (comapSubmodule (ShiftedCoefficientFamilies.boxInProof_5 fun _ : Φ × Fin (m + 1) => q')
        (FamilyOperations.uniqueApplySymmApply (ShiftedCoefficientFamilies.boxInProof_5 fun _ : Φ × Fin (m + 1) => q'))
        (FamImpl.productSubmodules fun φ => FamImpl.smul (padicIntDistinct v) (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : Unit × Fin (m + 1) => q') v (artinLSeriesFull k v)
          (ShiftedCoefficientFamilies.famZMod (Q := fun _ : Unit × Fin (m + 1) => q) (artinLSeriesFull k v) fun _ => J φ)))) 0 := by
    intro v
    have e1 := ShiftedCoefficientFamilies.evalIdentity_33 (q' := fun _ : Φ × Fin (m + 1) => q') v (artinLSeriesFull k v)
      (famGt_3 (q := fun _ : Φ × Fin (m + 1) => q)
        (fun α => FamImpl.smul (((m - (α.2 : ℕ) : ℕ) : ℝ≥0) + artinLSeriesFull k v) (J α.1).toNeZeroSubmoduleZModDigitsData.toFamImpl))
    have e2 := ShiftedCoefficientFamilies.evalIdentityGt (q := fun _ : Φ × Fin (m + 1) => q) (q' := fun _ : Φ × Fin (m + 1) => q') v
      (artinLSeriesFull k v) (fun φ => FamImpl.productSubmodules fun β : Unit × Fin (m + 1) =>
        FamImpl.smul (((m - (β.2 : ℕ) : ℕ) : ℝ≥0) + artinLSeriesFull k v) (J φ).toNeZeroSubmoduleZModDigitsData.toFamImpl)
    have e3Impl := CondSuccCondition.smul (padicIntDistinct v) (yInProof_2 e1 e2)
    have e4 := yInProof_2 e3Impl (famGt_9 (padicIntDistinct v) _ (FamilyOperations.uniqueApplySymmApply (ShiftedCoefficientFamilies.boxInProof_5 fun _ : Φ × Fin (m + 1) => q'))
      (fun φ => ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : Unit × Fin (m + 1) => q') v (artinLSeriesFull k v)
        (ShiftedCoefficientFamilies.famZMod (Q := fun _ : Unit × Fin (m + 1) => q) (artinLSeriesFull k v) fun _ => J φ)))
    exact sqrtInProof_11 e4 (by simp)
  have s2 := CondSuccCondition.smul 3 (CondSuccCondition.aevalEqAlgebraMap injectiveInProof_2 gcdCondition_5 (by norm_num) hNNRealIdentity_11 R₁ fun i => h1 (artinLSeriesFilter_2 i))
  have s3Impl := CondSuccCondition.smul 3 (comapSubmoduleGt_6 injectiveInProof_2 (1, 0) ϖ R₁ _
    (FamilyOperations.uniqueApplySymmApply (ShiftedCoefficientFamilies.boxInProof_5 fun _ : Φ × Fin (m + 1) => q'))
    fun i => FamImpl.productSubmodules fun φ => FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i)) (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : Unit × Fin (m + 1) => q') (artinLSeriesFilter_2 i)
      (artinLSeriesFull k (artinLSeriesFilter_2 i)) (ShiftedCoefficientFamilies.famZMod (Q := fun _ : Unit × Fin (m + 1) => q) (artinLSeriesFull k (artinLSeriesFilter_2 i)) fun _ => J φ)))
  have s4Impl := CondSuccCondition.smul 3 (CondSuccCondition.comapSubmodule (FamilyOperations.uniqueApplySymmApply (ShiftedCoefficientFamilies.boxInProof_5 fun _ : Φ × Fin (m + 1) => q'))
    (famGt injectiveInProof_2 gcdCondition_5 (by norm_num) hNNRealIdentity_11 hR₁ _ fun i φ => hz i φ))
  have cardGt := famGt_9 3 _ (FamilyOperations.uniqueApplySymmApply (ShiftedCoefficientFamilies.boxInProof_5 fun _ : Φ × Fin (m + 1) => q'))
    (fun φ => FamilyOperations.aevalEqAlgebraMap injectiveInProof_2 (1, 0) ϖ R' fun i => FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i))
      (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : Unit × Fin (m + 1) => q') (artinLSeriesFilter_2 i) (artinLSeriesFull k (artinLSeriesFilter_2 i))
        (ShiftedCoefficientFamilies.famZMod (Q := fun _ : Unit × Fin (m + 1) => q) (artinLSeriesFull k (artinLSeriesFilter_2 i)) fun _ => J φ)))
  refine sqrtInProof_11 (yInProof_2 (yInProof_2 (yInProof_2 s2 s3Impl) s4Impl) cardGt) ?_
  obtain ⟨pointSubmoduleLePow, b1Impl, -, -, -, -⟩ := ShiftedCoefficientFamilies.MeasureTheoryBigOperatorsTheory_2.powBoundInProof_161 hscImpl
  have hExpIdentity_6 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 5 := by rw [ShiftedCoefficientFamilies.MeasureTheoryBigOperatorsTheory_2.powIdentity_166]; exact Real.rpow_nonneg (by linarith) _
  have hBlockTriangularEqMatrix : 1 / sc.T ≤ ResidueFamilyEstimates.oneInProof sc 5 := by
    rw [ShiftedCoefficientFamilies.MeasureTheoryBigOperatorsTheory_2.powIdentity_166, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hinv : 1 / (ϖ : ℝ) ≤ 1 / sc.T := one_div_le_one_div_of_le (by linarith) hLe_57
  have hC : (Fintype.card Φ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    refine le_trans ?_ hnm
    exact_mod_cast Fintype.card_le_of_surjective Prod.fst fun φ => ⟨(φ, 0), rfl⟩
  have hC0Impl : (0 : ℝ) ≤ Fintype.card Φ := Nat.cast_nonneg _
  have hi0Impl : 0 ≤ 1 / (ϖ : ℝ) := by positivity
  have m1 : ResidueFamilyEstimates.oneInProof sc 5 * Fintype.card Φ ≤ ResidueFamilyEstimates.oneInProof sc 6 / 200 := by
    nlinarith [mul_le_mul_of_nonneg_left hC hExpIdentity_6]
  have prodEqMul : 1 / (ϖ : ℝ) * Fintype.card Φ ≤ ResidueFamilyEstimates.oneInProof sc 6 / 200 := by
    nlinarith [mul_le_mul_of_nonneg_left hC hi0Impl, mul_le_mul_of_nonneg_right (hinv.trans hBlockTriangularEqMatrix)
      (le_trans zero_le_one (le_trans (by exact_mod_cast Fintype.card_pos) hC))]
  have e6 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 6 := by rw [ShiftedCoefficientFamilies.MeasureTheoryBigOperatorsTheory_2.powIdentity_166]; exact Real.rpow_nonneg (by linarith) _
  have hd : (2 : ℝ) / ϖ = 2 * (1 / ϖ) := by ring
  have hd' : (22 : ℝ) / ϖ = 22 * (1 / ϖ) := by ring
  push_cast
  rw [hd, hd']
  nlinarith [hinv, b1Impl]

end ArtinLSeries.FullImpl
