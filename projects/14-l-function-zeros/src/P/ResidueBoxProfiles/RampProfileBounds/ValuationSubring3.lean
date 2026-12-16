module

public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueBoxProfiles.RationalPointProperty.Chart
public import P.ResidueBoxFamilies.UniformVariables.FamGtCard2
public import P.BoxTileEstimates.TiledBoxFamilies.SpanIdentity
public import P.ResidueConePoints.ProjectiveLinePoints.HPHcomm
public import P.GaloisPrimeEstimates.ScaleParameters.FoldrLeAdd
public import P.GaloisPrimeEstimates.ScaleParameters.MeasurableConditionSmul
public import P.ResidueBoxProfiles.RationalPointProperty.DistEqCone

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.BoxNeZeroTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

private theorem oneBound_71 (β : ℝ) (r : ℕ) (l : Fin (artinLSeriesCutOutInWeight β r + 1)) : artinLSeriesCutOutInWeight_4 β r l ≤ 1 := by
  unfold artinLSeriesCutOutInWeight_4 artinLSeriesCutOutInWeight_2
  apply div_le_one_of_le₀ _ (by positivity)
  exact Nat.cast_le.mpr (by omega)

private def eqvFam {sc : UltrafilterTendstoAtTopRepData} {Q : ℕ} [NeZero Q] {a : ℕ → ℝ → ℝ≥0} (J : w.AtTopMeasureCondition sc Q a) (c : ℝ≥0)
    (hc : c ≤ 1) : w.AtTopMeasureCondition sc Q (fun m μ => c * a m μ) where
  Y X := c • J.Y X
  eqv := (FamImpl.smul c J.toNeZeroSubmoduleZModDigitsData.toFamImpl).eqv
  mean := (FamImpl.smul c J.toNeZeroSubmoduleZModDigitsData.toFamImpl).mean
  fix := (FamImpl.smul c J.toNeZeroSubmoduleZModDigitsData.toFamImpl).fix
  approx X hX := w.valueNonnegFin (J.approx X hX) hc (by linarith [sc.tEqLeSelfPowLe, sc.maxBound])
  names X hX := by
    have hc' : (c : ℝ) ≤ 1 := by exact_mod_cast hc
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (J.names X hX) le_rfl fun P _ hP E hE => ?_
    rw [ArithmeticGaussianGeometry.resIdentity, w.coneIdentity_14 P J.of_applyInProof c hE.1, RadialMetricAction.distIdentity]
    exact (mul_le_of_le_one_left dist_nonneg hc').trans (hP E hE)
  of_applyInProof := J.of_applyInProof.smul c
  le_one m μ := (mul_le_of_le_one_left (by positivity) hc).trans (J.le_one m μ)
  supp m μ h := J.supp m μ fun h0 => h (by rw [h0, mul_zero])
  hat := J.hat
  hCardBound := J.hCardBound

private theorem valuationSubringInProof_87 {sc : UltrafilterTendstoAtTopRepData} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {Q : ℕ}
    [NeZero Q] {st : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AtTopMeasureCondition sc Q (st α))
    (X : MixedSampleSpace → BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q) (hX : IsUniformLocal X) :
    (valuationSubringInProof_9 (β := β) (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y X =
      (FamImpl.productSubmodules fun x : SubringOrderExponentTestData Φ β r =>
        (eqvFam (J x.1) (artinLSeriesCutOutInWeight_4 β r x.2) (oneBound_71 β r x.2)).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y X := by
  classical
  have hXIdentity_6 : ∀ x : SubringOrderExponentTestData Φ β r, IsUniformLocal fun o => X o x := fun x => volumeIco (X := fun x o => X o x) hX x
  have hind : MutuallyIndependent fun (x : SubringOrderExponentTestData Φ β r) (o : MixedSampleSpace) => X o x := (iffCardSubmoduleIndep.mp hX).2
  obtain ⟨K, hK, hmem, -⟩ := matrixConditionMembership hind
    (x := fun x : SubringOrderExponentTestData Φ β r => artinLSeriesCutOutInWeight_4 β r x.2 • (J x.1).Y fun o => X o x) fun x =>
      ⟨matrixCondition_2 ((eqvFam (J x.1) (artinLSeriesCutOutInWeight_4 β r x.2) (oneBound_71 β r x.2)).mean _ (hXIdentity_6 x)),
        (eqvFam (J x.1) (artinLSeriesCutOutInWeight_4 β r x.2) (oneBound_71 β r x.2)).fix _ (hXIdentity_6 x)⟩
  show boxSum Finset.univ (fun l => artinLSeriesCutOutInWeight_4 β r l • boxSum Finset.univ fun α => (J α).Y fun o => X o (α, l)) =
    boxSum Finset.univ fun x : SubringOrderExponentTestData Φ β r => artinLSeriesCutOutInWeight_4 β r x.2 • (J x.1).Y fun o => X o x
  rw [spanIdentity_35 hK _ hmem]
  simp only [spanIdentity_65]

theorem valuationSubringInProof_56 {sc : UltrafilterTendstoAtTopRepData} (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ}
    {Q : ℕ} [NeZero Q] {st : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AtTopMeasureCondition sc Q (st α))
    (hM : (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hLogLePow_11 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    {S : ℝ} (hS : Fintype.card (SubringOrderExponentTestData Φ β r) * Real.log Q ≤ S) :
    distLeAdd (valuationSubringInProof_9 (β := β) (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)) S 8
      (ResidueFamilyEstimates.oneInProof sc 1 * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r))) := by
  classical
  have hS' : ∑ _x : SubringOrderExponentTestData Φ β r, Real.log ((fun _ : SubringOrderExponentTestData Φ β r => Q) _x) ≤ S := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact hS
  have hmodImpl := ResidueFamilyEstimates.famGtCard hT hM (Q := fun _ : SubringOrderExponentTestData Φ β r => Q) (fun _ => hLogLePow_11)
    (fun x : SubringOrderExponentTestData Φ β r => eqvFam (J x.1) (artinLSeriesCutOutInWeight_4 β r x.2) (oneBound_71 β r x.2)) hS'
  intro X X' hX hX' τ inlInProof_57 hτ1 hpr
  rw [valuationSubringInProof_87 J X hX, valuationSubringInProof_87 J X' hX']
  exact hmodImpl X X' hX hX' τ inlInProof_57 hτ1 hpr

end ArtinLSeries.CutOutInWeightImpl.BoxNeZeroTheory
