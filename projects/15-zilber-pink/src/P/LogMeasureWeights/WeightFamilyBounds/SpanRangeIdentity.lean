module
public import P.LogMeasureWeights.WeightFamilyBounds.CutOutInWeightGtSubmodule
import P.LogMeasureWeights.WeightFamilyBounds.ExistsSubmodule

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : MixedSampleSpace → ZMod (p ^ n)}

namespace ModelValuationSubringCondition

theorem measurableConditionGtMin_2 (ha : MeasurableCondition n a) (t : ℝ≥0) : MeasurableCondition n fun i μ => min (a i μ) t := by
  obtain ⟨hm, -, hanti, hz⟩ := ha
  refine ⟨fun m => (hm m).min measurable_const, ⟨t, fun m μ => min_le_right _ _⟩,
    fun m μ => min_le_min_right _ (hanti m μ), fun m hnm => ?_⟩
  funext μ
  simp [hz m hnm]

theorem indicatorMeasurableSetIoo (ha : MeasurableCondition n a) (i : ℕ) : IsBoundedWeight p (ZeroFreeHalfPlane.aevalEqRange p (a i)) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  have hIooIdentity : MeasurableSet (windowRange p) :=
    (measurable_indicator_const_iff (1 : ℝ≥0)).1 (filterIndicatorPrime (p := p)).1.1
  refine ⟨(hm i).indicator hIooIdentity, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (Set.indicator_le_self _ _ μ).trans (hB i μ)

theorem spanRangeBound (ha : MeasurableCondition n a) (t : ℝ≥0) (hE : IsUniformLocal E) :
    radius (ResidueGeometry.shiftProj W t (spanRange S n a) E) ≤ radius (spanRange S n (fun i μ => min (a i μ) t) E) := by
  cases n with
  | zero =>
    have hsub : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
    have h0 : ∀ (c : ℕ → ℝ → ℝ≥0) (L : MixedSampleSpace → ZMod (p ^ 0)), spanRange S 0 c L = 0 := by
      intro c L
      simp [spanRange, boxSum]
    unfold ResidueGeometry.shiftProj
    split_ifs with h
    · have hc : (fun ω => E ω + h.choose ω) = fun _ => (0 : ZMod (p ^ 0)) := funext fun _ => Subsingleton.elim _ _
      rw [h0, hc, valueEqZero_20, RadialMetricAction.valueEqZero_10, RadialMetricAction.xIdentity, InjInjectivePadicValNatData.vIdentity_5 (fun g _ => valueEqZero_4 g), RadialMetricAction.valueEqZero_8]
      exact RadialMetricAction.valueNonneg _
    · rw [RadialMetricAction.valueEqZero_8]
      exact RadialMetricAction.valueNonneg _
  | succ m =>
    obtain ⟨B, hB⟩ := ha.2.1
    obtain ⟨EsImpl, hLogEqMulNonneg_8, submoduleSpanInProof_53⟩ := existsSubmodule_3 hE
    have hupImpl := IsDenseEqvTheory_2.logHeightLeFinrank_3 D t (fun i => indicatorMeasurableSetIoo ha i) (by have := S.seven_le; omega)
      (ϱ := B + 1) (by positivity)
      (fun i μ => (Set.indicator_le_self _ _ μ).trans ((hB i μ).trans (le_add_of_nonneg_right zero_le_one)))
      (spanRange_4 S ha).eqv (fun L hL => matrixGt_8 S ha hL) submoduleSpanInProof_53
    rw [hLogEqMulNonneg_8] at hupImpl
    have hcap : ((fun _ _ => t) ⊓ fun i => ZeroFreeHalfPlane.aevalEqRange p (a i)) = fun i => ZeroFreeHalfPlane.aevalEqRange p fun μ => min (a i μ) t := by
      funext i μ
      by_cases hμ : μ ∈ windowRange p
      · simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ, min_comm]
      · simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ]
    have valuationAlgebraMap_5 := (matrixGt_8 S (measurableConditionGtMin_2 ha t) hE).castGtNeSec.2.1
    have hsq : radius (ResidueGeometry.shiftProj W t (spanRange S (m + 1) a) E) ^ 2 ≤
        radius (spanRange S (m + 1) (fun i μ => min (a i μ) t) E) ^ 2 := by
      rw [valuationAlgebraMap_5]
      have hd := distMeasureNonneg (truncEntropySum W (m + 1) E) (ResidueGeometry.shiftProj W t (spanRange S (m + 1) a) E)
        (digitFiltration D (m + 1) ((fun _ _ => t) ⊓ fun i => ZeroFreeHalfPlane.aevalEqRange p (a i)) E)
      rw [hcap] at hupImpl hd
      nlinarith [sq_nonneg (asymptoticDist (truncEntropySum W (m + 1) E) (ResidueGeometry.shiftProj W t (spanRange S (m + 1) a) E)
        (digitFiltration D (m + 1) (fun i => ZeroFreeHalfPlane.aevalEqRange p fun μ => min (a i μ) t) E))]
    nlinarith [RadialMetricAction.valueNonneg (ResidueGeometry.shiftProj W t (spanRange S (m + 1) a) E),
      RadialMetricAction.valueNonneg (spanRange S (m + 1) (fun i μ => min (a i μ) t) E)]

end ModelValuationSubringCondition

theorem spanRangeIdentity_20 (ha : MeasurableCondition n a) (t : ℝ≥0) (hE : IsUniformLocal E) :
    ResidueGeometry.shiftProj W t (spanRange S n a) E = spanRange S n (fun i μ => min (a i μ) t) E := by
  have hC := ModelValuationSubringCondition.spanRangeBound S ha t hE
  have hb : MeasurableCondition n fun i μ => min (a i μ) t := ModelValuationSubringCondition.measurableConditionGtMin_2 ha t
  obtain ⟨E', hInfinitePlaceIdentity, hind⟩ := ResidueGeometry.isRatLeSqrt (ZMod (p ^ n)) hE.1
  have hIndepIdentity_2 : IsUniformLocal (pairVariables E E') := indepIff.2 ⟨hE, hInfinitePlaceIdentity, hind.symm⟩
  set q := spanRange S n fun i μ => min (a i μ) t with hq
  set S' : MixedSampleSpace → ZMod (p ^ n) := fun ω => E ω + E' ω with hS'
  set u := spanRange S n a E' ⊞₂ t • entropyFiltration W S' with hu
  have hm : ResidueGeometry.shiftProj W t (spanRange S n a) E = projFixedByStabilizer E u := addIdentity_17 (W := W) (spanRange_4 S ha).eqv t hIndepIdentity_2
  rw [hm] at hC ⊢
  have hNatDegreeBound : IsCenteredEquivariant q := spanRange_4 S hb
  have hbt : ∀ μ ∈ windowRange p, min (a 0 μ) t ≤ t := fun μ _ => min_le_right _ _
  have hCardIdentity_5 : Le q fun E => t • entropyFiltration W E := spanRangeGt S hb hbt
  have hLocEqBy_5 : Loc S' := by
    obtain ⟨I, hI⟩ := hIndepIdentity_2.1
    refine ⟨I, ?_⟩
    intro x y hxy
    have h := hI hxy
    simp only [pairVariables, Prod.mk.injEq] at h
    simp only [hS', h.1, h.2]
  have hfSImpl : IsDeterminedBy S' (pairVariables E E') := ExportDependsOnTheory.dependsOnGt (pairVariables E E') fun z => z.1 + z.2
  have hSubmoduleMatrixEqEqv_9 : IsFixedByStabilizer (pairVariables E E') (spanRange S n a E') := ((spanRange_4 S ha).eqv.aevalEqU hInfinitePlaceIdentity).mono (ExportDependsOnTheory.submoduleInjective_2 E E')
  have hSubmoduleMatrixEqMono_2 : IsFixedByStabilizer (pairVariables E E') (t • entropyFiltration W S') := InjInjectivePadicValNatData.submoduleMatrix_7 ((submoduleMatrix_3 (W := W) hLocEqBy_5).mono hfSImpl) t
  have hSubmoduleMatrixIdentity_43 : IsFixedByStabilizer (pairVariables E E') u := InjInjectivePadicValNatData.submoduleMatrixGt hSubmoduleMatrixEqEqv_9 hSubmoduleMatrixEqMono_2
  have L1 : IndepDistCondition 0 q (pairVariables E E') (fun z => z.1 + z.2) (t • entropyFiltration W S') := by
    intro B hB hi
    have hiS : Indep B S' := hi.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule B) hfSImpl
    exact (dist_eq_zero.2 (spanRangeIdentity_3 S (fun z => z) hb hbt hB hiS)).le
  have hAddEqBy_53 : IndepDistCondition 0 q (pairVariables E E') (fun z => z.1 + z.2) u := by
    have h := IndepDistCondition.box hNatDegreeBound hSubmoduleMatrixEqMono_2 hSubmoduleMatrixEqEqv_9 L1
    rwa [RadialMetricAction.boxMidIdentityEq (t • entropyFiltration W S')] at h
  have L2 : IndepDistCondition 0 q (pairVariables E E') (fun z => -z.2) (spanRange S n a E') := by
    intro B hB hi
    have hBE' : IsUniformLocal (pairVariables B E') := indepIff.2 ⟨hB, hInfinitePlaceIdentity, hi.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule B) (ExportDependsOnTheory.submoduleInjective_2 E E')⟩
    have hNatDegreeLeN_3 : IsUniformLocal (pairVariables B fun ω => -E' ω) := IsUniformLocal.surjectiveHasRightInverse hBE' (by
      intro ω ω'
      simp [pairVariables, Prod.mk.injEq, neg_inj])
    have h1 := toSubmoduleBound S hb ha (fun i μ _ => min_le_left _ _) B (fun ω => -E' ω) hNatDegreeLeN_3
    rw [spanRangeIdentity_13 S ha hInfinitePlaceIdentity] at h1
    exact (dist_eq_zero.2 h1).le
  have ModelSequenceOfBlowupsCondition_3 : IndepDistCondition 0 q (pairVariables E E') (fun z => -z.2) u := IndepDistCondition.box hNatDegreeBound hSubmoduleMatrixEqEqv_9 hSubmoduleMatrixEqMono_2 L2
  have hshift : IndepDistCondition 0 q (pairVariables E E') Prod.fst u := by
    intro B hB hi
    obtain ⟨hB₁, hi₁⟩ := Indep.mvPolynomialDvdAeval hB hi fun z => Equiv.addRight (-z.2)
    set B₁ : MixedSampleSpace → ZMod (p ^ n) := fun ω => B ω + -E' ω with hMatrix_24
    have e1 : q (fun ω => B₁ ω + (E ω + E' ω)) ⊞₂ u = q B₁ ⊞₂ u := dist_le_zero.1 (hAddEqBy_53 B₁ hB₁ hi₁)
    have e2 : q B₁ ⊞₂ u = q B ⊞₂ u := dist_le_zero.1 (ModelSequenceOfBlowupsCondition_3 B hB hi)
    have hk : (fun ω => B ω + E ω) = fun ω => B₁ ω + (E ω + E' ω) := by
      funext ω
      simp only [hMatrix_24]
      abel
    show dist (q (fun ω => B ω + E ω) ⊞₂ u) (q B ⊞₂ u) ≤ 0
    rw [hk, e1, e2, dist_self]
  have hA : radius (q E) ^ 2 - 0 * radius (q E) ≤ conePairing (q E) u :=
    powLeMatrix (f := Prod.fst) hNatDegreeBound hCardIdentity_5 hIndepIdentity_2.1 hE hSubmoduleMatrixIdentity_43 hshift
  have hSubmoduleMatrixIdentity_2 : q E ∈ {y : W.M.F | IsFixedByStabilizer E y} := hNatDegreeBound.eqv.aevalEqU hE
  have hB : conePairing u (q E) ≤ conePairing (projFixedByStabilizer E u) (q E) :=
    (projIdentity (submoduleMatrixIsClosed E).1 (submoduleMatrixIsClosed E).2 u).2.2.1 (q E) hSubmoduleMatrixIdentity_2
  have hd := RadialMetricAction.integrableOnEqIoi (projFixedByStabilizer E u) (q E)
  rw [RadialMetricAction.matrixIdentity (q E) u] at hA
  have hsq : dist (projFixedByStabilizer E u) (q E) ^ 2 ≤ 0 := by
    nlinarith [RadialMetricAction.valueNonneg (projFixedByStabilizer E u), RadialMetricAction.valueNonneg (q E)]
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := projFixedByStabilizer E u) (y := q E)])

end ZeroFreeHalfPlane.Cone
