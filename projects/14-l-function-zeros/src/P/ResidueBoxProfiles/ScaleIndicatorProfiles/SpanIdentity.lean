module

public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.ConeRevSpan
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.NNRealCoeNonneg2
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.ResidueConePoints.ProfileSpans.DistIdentitySubmoduleMatrixEq
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.Indicator
public import P.GaloisReductionEstimates.UniformModularVariables.SpanIdentity
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.Framework.PrimePowerFiltrations.EquivariantRules.BinEntropyLogCondition
public import P.Framework.PrimePowerFiltrations.LiftingModels.EqvPerm
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.MatrixDerivationCondition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.IndicatorProfiles.MeasurableSetNNRealTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.GaloisConjugateShifts ArtinLSeries.IndicatorProfiles

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {r n : ℕ}
  {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)}

private theorem measurableCondition_63 {a b : ℕ → ℝ → ℝ≥0} (ha : ZeroFreeHalfPlane.MeasurableCondition n a) (hb : ZeroFreeHalfPlane.MeasurableCondition n b) :
    ZeroFreeHalfPlane.MeasurableCondition n (a + b) := by
  obtain ⟨ham, ⟨MatrixFrameConeData, hOneLePow⟩, charZeroSubEqZero, hza⟩ := ha
  obtain ⟨hbmImpl, ⟨BbImpl, hBBound_6⟩, hmb, hzb⟩ := hb
  refine ⟨fun m => (ham m).add (hbmImpl m), ⟨MatrixFrameConeData + BbImpl, fun m μ => add_le_add (hOneLePow m μ) (hBBound_6 m μ)⟩,
    fun m μ => add_le_add (charZeroSubEqZero m μ) (hmb m μ), fun m hm => ?_⟩
  rw [Pi.add_apply, hza m hm, hzb m hm, add_zero]

private theorem measurableConstLeRfl_3 : MeasurableConditionCondition n (0 : FinSignTypeAttributeData r) := fun _ =>
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

private theorem sumInProof_14 {κ : Type} (l : List κ) (m : κ → FinSignTypeAttributeData r) (hm : ∀ k, MeasurableConditionCondition n (m k)) :
    MeasurableConditionCondition n (l.map m).sum := by
  induction l with
  | nil => exact measurableConstLeRfl_3
  | cons k l ih => exact fun i => measurableCondition_63 (hm k i) (ih i)

private theorem valueEqZero_1061 {Z' : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)} (hZ' : IsUniformLocal Z') (v : SpecAlgebraicClosureCarrier) :
    coneRev S n (0 : FinSignTypeAttributeData r) Z' v = 0 := by
  have h0 : (0 : FinSignTypeAttributeData r) = (0 : ℝ≥0) • (0 : FinSignTypeAttributeData r) := (_root_.zero_smul ℝ≥0 (0 : FinSignTypeAttributeData r)).symm
  rw [h0, coneRevEq S measurableConstLeRfl_3 0 hZ' v, RadialMetricAction.valueEqZero_3]

private theorem sumEqFoldr_2 {Z' : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)} (hZ' : IsUniformLocal Z') {κ : Type}
    (l : List κ) (m : κ → FinSignTypeAttributeData r) (hm : ∀ k, MeasurableConditionCondition n (m k)) (hc : ∀ k i, m k i = m k 0) (v : SpecAlgebraicClosureCarrier)
    (u : κ → SpecAlgebraicClosureCarrier) :
    coneRev S n (l.map m).sum Z' v = (l.map fun k => coneRev S n (m k) Z' (u k)).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => simpa using valueEqZero_1061 S hZ' v
  | cons k l ih =>
    simp only [List.map_cons, List.sum_cons, List.foldr_cons]
    rw [addIdentity_40 S (hm k) (sumInProof_14 l m hm) hZ' v, ih, coneIdentity_7 S (hm k) (hc k) hZ' v,
      coneIdentity_7 S (hm k) (hc k) hZ' (u k)]

private theorem boxIhx {Z' : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)} {I J : Set ℝ} (hIJ : I ⊆ J)
    {x : W.M.F} (hx : BoxAPosCases (coneRev_4 S n Z' I) x) : BoxAPosCases (coneRev_4 S n Z' J) x := by
  induction hx with
  | pt h =>
    obtain ⟨t, v, ht, hI, rfl⟩ := h
    exact BoxAPosCases.pt ⟨t, v, ht, fun i j μ hμ => hI i j μ fun h => hμ (hIJ h), rfl⟩
  | box _ _ ihx ihy => exact BoxAPosCases.box ihx ihy

private theorem foldrInProof_9 {Z' : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)} (hZ' : IsUniformLocal Z') {I : Set ℝ}
    (l : List W.M.F) (hl : ∀ x ∈ l, BoxAPosCases (coneRev_4 S n Z' I) x) :
    BoxAPosCases (coneRev_4 S n Z' I) (l.foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact BoxAPosCases.pt ⟨0, none, measurableConstLeRfl_3, fun _ _ _ _ => rfl, (valueEqZero_1061 S hZ' none).symm⟩
  | cons x l ih =>
    exact BoxAPosCases.box (hl x List.mem_cons_self) (ih fun y hy => hl y (List.mem_cons_of_mem x hy))

private theorem submoduleMatrixFoldr_3 {Γ : Type} {Z' : MixedSampleSpace → Γ} (l : List W.M.F) (hl : ∀ x ∈ l, IsFixedByStabilizer Z' x) :
    IsFixedByStabilizer Z' (l.foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 Z'
  | cons x l ih =>
    exact ShareDistSmulTheory.submoduleMatrixGt (hl x List.mem_cons_self) (ih fun y hy => hl y (List.mem_cons_of_mem x hy))

private theorem disjointDep_2 (a : ℝ) (B : Set ℝ) {e e' : ℕ} (hNeInProof : e ≠ e') :
    Disjoint (depInProof_20 a B e) (depInProof_20 a B e') := by
  rw [Set.disjoint_left]
  intro μ h h'
  have h1 : |a - e * μ| < μ / 3 := h.2
  have h2 : |a - e' * μ| < μ / 3 := h'.2
  obtain ⟨h1l, h1r⟩ := abs_lt.mp h1
  obtain ⟨isUnitInProof_123, hAddNeZero⟩ := abs_lt.mp h2
  have hμ : 0 < μ := by linarith
  rcases Nat.lt_or_gt_of_ne hNeInProof with hl | hl
  · have hc : (e : ℝ) + 1 ≤ e' := by exact_mod_cast hl
    have := mul_le_mul_of_nonneg_right hc hμ.le
    linarith
  · have hc : (e' : ℝ) + 1 ≤ e := by exact_mod_cast hl
    have := mul_le_mul_of_nonneg_right hc hμ.le
    linarith

theorem spanIdentity_112 (hW : ZeroFreeHalfPlane.IooCondition) (hn : 1 ≤ n) (L : PolynomialAPosMeasurableCondition p n) {B : Set ℝ} (hB : MeasurableSetPolynomialCondition L B)
    {FlipCondition : FinSignTypeAttributeData r} (flipCondition_12 : MeasurableConditionCondition n FlipCondition) (hMc : ∀ i j μ, μ ∉ artinLSeries_5 L.a → FlipCondition i j μ = FlipCondition 0 j μ)
    {Z₁ : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)} (hGt_19 : IsUniformLocal fun ω => (Z ω, Z₁ ω)) (s : SpecAlgebraicClosureCarrier) (u : ℕ → SpecAlgebraicClosureCarrier) :
    coneRevSpan S L B Z s u ⊞₂ coneRev S n FlipCondition Z₁ s =
      ((coneRev S n (indicatorMatrixZMod r L.a L.b L.c) Z s ⊞₂ coneRev S n (indicatorInProof_6 (artinLSeries_5 L.a) FlipCondition) Z₁ s) ⊞₂
          boxSum (rangeFilter_14 L.a L.lo) (fun e => coneRev S n (depIndicator r L.a L.c L.polynomialInProof_4 B e) Z (u e) ⊞₂
            coneRev S n (indicatorInProof_6 (depInProof_20 L.a B e) FlipCondition) Z₁ (u e))) ⊞₂
        (coneRev S n (indicatorToNNReal_2 r L.a L.lo L.b L.c B) Z s ⊞₂ coneRev S n (indicatorInProof_6 (rangeFilterDep L.a L.lo B) FlipCondition) Z₁ s) := by
  classical
  have hMatrixBound_2 : MeasurableSet B := hB.1
  have dependsOnInProof_15 : IsUniformLocal Z₁ := hGt_19.snd
  have hZImpl : IsUniformLocal Z := hGt_19.computableGt
  have hI : Indep Z₁ Z := (IsUniformLocal.pEqZero hGt_19).symm
  set E := rangeFilter_14 L.a L.lo with hE
  have measurableSetInProof_34 : MeasurableSet (⋃ e ∈ E, depInProof_20 L.a B e) :=
    Finset.measurableSet_biUnion _ fun e _ => measurableSetDep hMatrixBound_2 e
  have hCoeffEqZero : MeasurableSet (artinLSeries_5 L.a) := measurableSetInProof_7 _
  have isLtInProof_6 : MeasurableSet (rangeFilterDep L.a L.lo B) := measurableSetInProof_6 hMatrixBound_2
  have hHUImpl : Disjoint (artinLSeries_5 L.a) (⋃ e ∈ E, depInProof_20 L.a B e) := by
    rw [Set.disjoint_left]
    intro μ h1 h2
    simp only [Set.mem_iUnion] at h2
    obtain ⟨e, _, he⟩ := h2
    exact he.1.2 h1
  have hValuePos_36 : MeasurableConditionCondition n (indicatorInProof_6 (artinLSeries_5 L.a) FlipCondition) := indicatorInProof_7 hCoeffEqZero flipCondition_12
  have hMU : MeasurableConditionCondition n (indicatorInProof_6 (⋃ e ∈ E, depInProof_20 L.a B e) FlipCondition) := indicatorInProof_7 measurableSetInProof_34 flipCondition_12
  have hMatrixDistinct : ∀ e, MeasurableConditionCondition n (indicatorInProof_6 (depInProof_20 L.a B e) FlipCondition) := fun e => indicatorInProof_7 (measurableSetDep hMatrixBound_2 e) flipCondition_12
  have hMr : MeasurableConditionCondition n (indicatorInProof_6 (rangeFilterDep L.a L.lo B) FlipCondition) := indicatorInProof_7 isLtInProof_6 flipCondition_12
  have hDepIdentity_20 : MeasurableConditionCondition n (indicatorInProof_6 (artinLSeries_5 L.a) FlipCondition + indicatorInProof_6 (⋃ e ∈ E, depInProof_20 L.a B e) FlipCondition) :=
    fun i => measurableCondition_63 (hValuePos_36 i) (hMU i)
  have hDepIdentity_18 : ∀ e (i : Fin (r + 1)), indicatorInProof_6 (depInProof_20 L.a B e) FlipCondition i = indicatorInProof_6 (depInProof_20 L.a B e) FlipCondition 0 := by
    intro e i
    funext j μ
    simp only [indicatorInProof_6]
    by_cases h : μ ∈ depInProof_20 L.a B e
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      exact hMc i j μ h.1.2
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
  have nonnegativeLeMax : FlipCondition = indicatorInProof_6 (artinLSeries_5 L.a) FlipCondition + indicatorInProof_6 (⋃ e ∈ E, depInProof_20 L.a B e) FlipCondition + indicatorInProof_6 (rangeFilterDep L.a L.lo B) FlipCondition := by
    funext i j μ
    simp only [Pi.add_apply, indicatorInProof_6]
    show FlipCondition i j μ = (artinLSeries_5 L.a).indicator (FlipCondition i j) μ + (⋃ e ∈ E, depInProof_20 L.a B e).indicator (FlipCondition i j) μ +
      (artinLSeries_5 L.a ∪ ⋃ e ∈ E, depInProof_20 L.a B e)ᶜ.indicator (FlipCondition i j) μ
    by_cases h1 : μ ∈ artinLSeries_5 L.a
    · have h2 : μ ∉ ⋃ e ∈ E, depInProof_20 L.a B e := fun h => Set.disjoint_left.mp hHUImpl h1 h
      rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
        Set.indicator_of_notMem (show μ ∉ (artinLSeries_5 L.a ∪ ⋃ e ∈ E, depInProof_20 L.a B e)ᶜ from fun h => h (Or.inl h1)),
        add_zero, add_zero]
    · by_cases h2 : μ ∈ ⋃ e ∈ E, depInProof_20 L.a B e
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2,
          Set.indicator_of_notMem (show μ ∉ (artinLSeries_5 L.a ∪ ⋃ e ∈ E, depInProof_20 L.a B e)ᶜ from fun h => h (Or.inr h2)),
          zero_add, add_zero]
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
          Set.indicator_of_mem (show μ ∈ (artinLSeries_5 L.a ∪ ⋃ e ∈ E, depInProof_20 L.a B e)ᶜ from fun h => h.elim h1 h2),
          zero_add, zero_add]
  have hLogBound_85 : indicatorInProof_6 (⋃ e ∈ E, depInProof_20 L.a B e) FlipCondition = (E.toList.map fun e => indicatorInProof_6 (depInProof_20 L.a B e) FlipCondition).sum := by
    funext i j μ
    rw [Finset.sum_map_toList]
    simp only [Finset.sum_apply, indicatorInProof_6]
    exact Finset.indicator_biUnion_apply E (fun e => depInProof_20 L.a B e)
      (fun e _ e' _ hNeInProof => disjointDep_2 L.a B hNeInProof) μ
  have hM : coneRev S n FlipCondition Z₁ s = (coneRev S n (indicatorInProof_6 (artinLSeries_5 L.a) FlipCondition) Z₁ s ⊞₂
      coneRev S n (indicatorInProof_6 (⋃ e ∈ E, depInProof_20 L.a B e) FlipCondition) Z₁ s) ⊞₂ coneRev S n (indicatorInProof_6 (rangeFilterDep L.a L.lo B) FlipCondition) Z₁ s := by
    calc coneRev S n FlipCondition Z₁ s
        = coneRev S n (indicatorInProof_6 (artinLSeries_5 L.a) FlipCondition + indicatorInProof_6 (⋃ e ∈ E, depInProof_20 L.a B e) FlipCondition + indicatorInProof_6 (rangeFilterDep L.a L.lo B) FlipCondition) Z₁ s :=
          congrArg (fun t : FinSignTypeAttributeData r => coneRev S n t Z₁ s) nonnegativeLeMax
      _ = _ := by rw [addIdentity_40 S hDepIdentity_20 hMr dependsOnInProof_15 s, addIdentity_40 S hValuePos_36 hMU dependsOnInProof_15 s]
  have hDepIdentity_24 : coneRev S n (indicatorInProof_6 (artinLSeries_5 L.a) FlipCondition) Z₁ s ⊞₂ coneRev S n (indicatorInProof_6 (⋃ e ∈ E, depInProof_20 L.a B e) FlipCondition) Z₁ s =
      coneRev S n (indicatorInProof_6 (artinLSeries_5 L.a) FlipCondition + indicatorInProof_6 (⋃ e ∈ E, depInProof_20 L.a B e) FlipCondition) Z₁ s :=
    (addIdentity_40 S hValuePos_36 hMU dependsOnInProof_15 s).symm
  have hMeasurableSetIdentity : coneRev S n (indicatorInProof_6 (⋃ e ∈ E, depInProof_20 L.a B e) FlipCondition) Z₁ s =
      boxSum E (fun e => coneRev S n (indicatorInProof_6 (depInProof_20 L.a B e) FlipCondition) Z₁ (u e)) := by
    rw [hLogBound_85, sumEqFoldr_2 S dependsOnInProof_15 _ _ hMatrixDistinct hDepIdentity_18 s u]
    rfl
  have isHomogeneousInProof_97 : IsFixedByStabilizer Z (coneRev S n (indicatorMatrixZMod r L.a L.b L.c) Z s) := submoduleMatrix_22 S (ValRevAeRestrictMemTheory.artinLSeries_23 L) hZImpl s
  have hFc : IsFixedByStabilizer Z (coneRev S n (indicatorToNNReal_2 r L.a L.lo L.b L.c B) Z s) := submoduleMatrix_22 S (ValRevAeRestrictMemTheory.nNRealCoeNonneg L hMatrixBound_2) hZImpl s
  have hFE : IsFixedByStabilizer Z (boxSum E fun e => coneRev S n (depIndicator r L.a L.c L.polynomialInProof_4 B e) Z (u e)) := by
    refine submoduleMatrixFoldr_3 _ fun x hx => ?_
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
    exact submoduleMatrix_22 S (ValRevAeRestrictMemTheory.depIndicatorPolynomial L hMatrixBound_2 e) hZImpl (u e)
  have hHDvdAlgebraMap := matrixCondition_10 S hValuePos_36 dependsOnInProof_15 s
  have hNUImpl := matrixCondition_10 S hMU dependsOnInProof_15 s
  have hLogBound := matrixCondition_10 S hMr dependsOnInProof_15 s
  have hMatrixConditionEqBy_14 : IsPolarToInvariants (coneRev S n (indicatorInProof_6 (artinLSeries_5 L.a) FlipCondition) Z₁ s ⊞₂ coneRev S n (indicatorInProof_6 (⋃ e ∈ E, depInProof_20 L.a B e) FlipCondition) Z₁ s) := by
    rw [hDepIdentity_24]; exact matrixCondition_10 S hDepIdentity_20 dependsOnInProof_15 s
  have hMatrixConditionMemDep : IsPolarToInvariants ((coneRev S n (indicatorInProof_6 (artinLSeries_5 L.a) FlipCondition) Z₁ s ⊞₂ coneRev S n (indicatorInProof_6 (⋃ e ∈ E, depInProof_20 L.a B e) FlipCondition) Z₁ s) ⊞₂
      coneRev S n (indicatorInProof_6 (rangeFilterDep L.a L.lo B) FlipCondition) Z₁ s) := by
    rw [← hM]; exact matrixCondition_10 S flipCondition_12 dependsOnInProof_15 s
  have hMvPolynomialIdentity_7 := submoduleMatrix_22 S hValuePos_36 dependsOnInProof_15 s
  have evalInProof_31 := submoduleMatrix_22 S hMU dependsOnInProof_15 s
  have hAlgebraMapIdentity_10 := submoduleMatrix_22 S hMr dependsOnInProof_15 s
  have hstep1 := (distIdentity_2 hI hMatrixConditionEqBy_14 hLogBound hMatrixConditionMemDep (ShareDistSmulTheory.submoduleMatrixGt hMvPolynomialIdentity_7 evalInProof_31) hAlgebraMapIdentity_10 (ShareDistSmulTheory.submoduleMatrixGt isHomogeneousInProof_97 hFE) hFc).2.2
  have hstep2 := (distIdentity_2 hI hHDvdAlgebraMap hNUImpl hMatrixConditionEqBy_14 hMvPolynomialIdentity_7 evalInProof_31 isHomogeneousInProof_97 hFE).2.2
  have hstep3 := spanIdentity_114 S hW hn hGt_19 E (fun e => depInProof_20 L.a B e) (fun e => measurableSetDep hMatrixBound_2 e)
    (fun e _ e' _ hNeInProof => disjointDep_2 L.a B hNeInProof) (fun e => depIndicator r L.a L.c L.polynomialInProof_4 B e)
    (fun e => indicatorInProof_6 (depInProof_20 L.a B e) FlipCondition) (fun e => ValRevAeRestrictMemTheory.depIndicatorPolynomial L hMatrixBound_2 e) hMatrixDistinct
    (fun e i j μ h => Set.indicator_of_notMem h _) (fun e i j μ h => Set.indicator_of_notMem h _) u
  simp only [coneRevSpan]
  rw [hM, boxMidIdentityEq _ (_ ⊞₂ coneRev S n (indicatorInProof_6 (rangeFilterDep L.a L.lo B) FlipCondition) Z₁ s), ← hstep1, ← hstep2,
    boxMidIdentityEq (coneRev S n (indicatorInProof_6 (artinLSeries_5 L.a) FlipCondition) Z₁ s), boxMidIdentityEq (coneRev S n (indicatorInProof_6 (rangeFilterDep L.a L.lo B) FlipCondition) Z₁ s),
    boxMidIdentityEq (coneRev S n (indicatorInProof_6 (⋃ e ∈ E, depInProof_20 L.a B e) FlipCondition) Z₁ s), hMeasurableSetIdentity, hstep3]

end ArtinLSeries.IndicatorProfiles.MeasurableSetNNRealTheory
