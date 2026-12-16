module
public import P.EntropyEstimates.ShiftedEntropyInequality.IndicatorToNNReal
public import P.ResidueConePoints.ProfileLinks.KNeMatrix
public import P.ResidueConePoints.PrimewiseSpans.EvalAddMonoidHomZMod
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.ResidueConePoints.ProfileLinks.InsertUnionFoldr
public import P.ResidueConePoints.ProfileSpans.SumLeMatrix

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.ToNNRealCoeCastSuccTheory.InsertEraseNotMemEraseTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.SubalgebraAbsoluteValueCondition ArtinLSeries.Filter ArtinLSeries.Filter.SubfieldMassSubConeData

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {r n : ℕ}

theorem measureMatrix_2 {a b : FinSignTypeAttributeData r} (ha : MeasurableConditionCondition n a) (hb : MeasurableConditionCondition n b) : MeasurableConditionCondition n (a + b) := by
  intro i
  obtain ⟨measureInProof_2, ⟨A, hA⟩, uniformPointsSucc, matrixInProof_62⟩ := ha i
  obtain ⟨submoduleInProof_8, ⟨B, hB⟩, dbImpl, subringInProof_19⟩ := hb i
  refine ⟨fun m => (measureInProof_2 m).add (submoduleInProof_8 m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
    fun m μ => add_le_add (uniformPointsSucc m μ) (dbImpl m μ), fun m hm => ?_⟩
  funext μ
  simp [Pi.add_apply, matrixInProof_62 m hm, subringInProof_19 m hm]

theorem submoduleMatrix_203 {κ : ℕ} {Z : MixedSampleSpace → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (k : Fin κ) {y : W.M.F}
    (h : IsFixedByStabilizer (fun ω => Z ω k) y) : IsFixedByStabilizer Z y :=
  h.mono fun _ _ hω => congrFun hω k

theorem spanGtConeRev {κ : ℕ} {Z : MixedSampleSpace → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (hZImpl : IsUniformLocal Z)
    {a : FinSignTypeAttributeData r} (ha : MeasurableConditionCondition n a) (s : Finset (Fin κ)) (w : SpecAlgebraicClosureCarrier) :
    SubmoduleMatrixSubmoduleSize (boxSum s fun k => coneRev S n a (fun ω => Z ω k) w) := by
  refine IsFixedByStabilizer.impMono ?_ hZImpl.1
  have key : ∀ l : List (Fin κ),
      IsFixedByStabilizer Z ((l.map fun k => coneRev S n a (fun ω => Z ω k) w).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => exact fun g _ => valueEqZero_4 g
    | cons k l ih =>
      exact ZeroFreeHalfPlane.Cone.submoduleMatrix_61 (submoduleMatrix_203 k (submoduleMatrix_22 S ha (ArtinLSeries.GaloisConjugateShifts.ToNNRealLeToNNRealConeTheory.evalAddMonoidHomZMod hZImpl k) w)) ih
  exact key s.toList

theorem coneRevIdentity_14 {κ : ℕ} {Z : MixedSampleSpace → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (hZImpl : IsUniformLocal Z) {a : FinSignTypeAttributeData r}
    (ha : MeasurableConditionCondition n a) (k : Fin κ) (w : SpecAlgebraicClosureCarrier) :
    spanUniv_28 S n a Z w = coneRev S n a (fun ω => Z ω k) w ⊞₂
      boxSum (Finset.univ.erase k) fun k' => coneRev S n a (fun ω => Z ω k') w := by
  classical
  obtain ⟨ℒ, coneInProof_45, hmem, -⟩ := IciMeasureRealRestrictApplyUnivTheory.kNeMatrix S hZImpl w
  unfold spanUniv_28
  conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ k)]
  exact ZeroFreeHalfPlane.Cone.FoldrConsFoldrTheory.spanIdentity_61 coneInProof_45 (Finset.notMem_erase k _) fun i _ => hmem a ha i

end ArtinLSeries.Filter.ToNNRealCoeCastSuccTheory.InsertEraseNotMemEraseTheory

namespace ArtinLSeries.Filter.ToNNRealCoeCastSuccTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.SubalgebraAbsoluteValueCondition ArtinLSeries.Filter ArtinLSeries.Filter.SubfieldMassSubConeData

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {r n : ℕ}

theorem coneLeMatrix_10 (hW : ZeroFreeHalfPlane.IooCondition) (hp : 7 ≤ p) (hn : 1 ≤ n)
    {κ : ℕ} {Z : MixedSampleSpace → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (hZImpl : IsUniformLocal Z)
    {f g : (ZMod p)[X]} {e : Fin 3 → ℕ} {t : SpecAlgebraicClosureCarrier} (intermediateFieldAdjoin_53 : SubringValuationCondition p f g e t)
    {σ : FinSignTypeAttributeData r} (hσ : MeasurableConditionCondition n σ) (hyyInProof : CastSuccSuccCondition p σ)
    (y y₀ : Fin 3 → FinSignTypeAttributeData r) (hy : ∀ v, MeasurableConditionCondition n (y v)) (nonnegativeGt : ∀ v, UnivFilterCondition_2 p (y v))
    (hy₀ : ∀ v, MeasurableConditionCondition n (y₀ v)) (hyyInProof_2 : ∀ v, UnivFilterCondition_2 p (y₀ v))
    (hMatrixBound : ∀ v, CastSuccSuccCondition_2 p (fun μ => ((e v : ℝ) * μ).toNNReal) (y v)) (hy0 : ∀ v, e v = 0 → y v = 0) :
    (κ : ℝ) * (∑ v, (coneInProof_3 p n (y v) σ + coneRev_3 p n (y₀ v) σ) - (maxNatDegree f g : ℝ) * matrixZModRange p n σ) ≤
      conePairing (fibZMod p (onePointZMod_16 p) (fun x => spanUniv_28 S n (y (idealInclusion_2 p x) + y₀ (idealInclusion_2 p x)) Z (mulEqZero (idealInclusion_2 p x))) (SpecAlgebraicClosureCarrier.idealInclusion p (some 0)))
        (spanUniv_28 S n σ Z t) := by
  classical
  obtain ⟨hfg, hδ, hfix, ht⟩ := intermediateFieldAdjoin_53
  obtain ⟨z, hz⟩ : ∃ z, z = fibZMod p (onePointZMod_16 p)
      (fun x => spanUniv_28 S n (y (idealInclusion_2 p x) + y₀ (idealInclusion_2 p x)) Z (mulEqZero (idealInclusion_2 p x))) (SpecAlgebraicClosureCarrier.idealInclusion p (some 0)) := ⟨_, rfl⟩
  rw [← hz]
  have hyyImpl : ∀ v, MeasurableConditionCondition n (y v + y₀ v) := fun v => InsertEraseNotMemEraseTheory.measureMatrix_2 (hy v) (hy₀ v)
  have hSumEqZero : ∀ k : Fin κ, ∑ v, (coneInProof_3 p n (y v) σ + coneRev_3 p n (y₀ v) σ) - (maxNatDegree f g : ℝ) * matrixZModRange p n σ ≤
      conePairing z (coneRev S n σ (fun ω => Z ω k) t) := by
    intro k
    have hPowEqPowAdd : IsUniformLocal fun ω => Z ω k := ArtinLSeries.GaloisConjugateShifts.ToNNRealLeToNNRealConeTheory.evalAddMonoidHomZMod hZImpl k
    have key := subfieldIdealInclusion S hW hn hPowEqPowAdd hσ hyyInProof f g hfg hδ (onePointZMod_16 p) (fun x => e (idealInclusion_2 p x))
      (fun x hx hex => by
        have h := hfix (idealInclusion_2 p x) hex
        rwa [IciMeasureRealRestrictApplyUnivTheory.idealInclusionEqX hx] at h)
      (fun x => y (idealInclusion_2 p x)) (fun x => y₀ (idealInclusion_2 p x)) (fun _ => hy _) (fun _ hx => hy0 _ hx)
      (fun _ => hy₀ _) (fun _ => hyyInProof_2 _) (fun x i l μ hμ _ => hMatrixBound (idealInclusion_2 p x) i l μ hμ)
      (IciMeasureRealRestrictApplyUnivTheory.onePoint_19 p) (IciMeasureRealRestrictApplyUnivTheory.onePoint_19 p) IciMeasureRealRestrictApplyUnivTheory.idealInclusionEqX_2 IciMeasureRealRestrictApplyUnivTheory.idealInclusionEqX_2
      (fun _ _ => nonnegativeGt _)
      (fun x => boxSum (Finset.univ.erase k) fun k' =>
        coneRev S n (y (idealInclusion_2 p x) + y₀ (idealInclusion_2 p x)) (fun ω => Z ω k') (IciMeasureRealRestrictApplyUnivTheory.onePoint_19 p x))
      (fun _ => InsertEraseNotMemEraseTheory.spanGtConeRev S hZImpl (hyyImpl _) _ _) (some 0) t ht
    rw [IciMeasureRealRestrictApplyUnivTheory.sumIdentity_105 (fun v => coneInProof_3 p n (y v) σ + coneRev_3 p n (y₀ v) σ)] at key
    refine key.trans (le_of_eq ?_)
    congr 1
    rw [hz]
    apply memMapInvFunEq
    intro x hx
    have hnx : IciMeasureRealRestrictApplyUnivTheory.onePoint_19 p x = mulEqZero (idealInclusion_2 p x) := by
      unfold IciMeasureRealRestrictApplyUnivTheory.onePoint_19
      rw [if_pos hx]
    rw [hnx, InsertEraseNotMemEraseTheory.coneRevIdentity_14 S hZImpl (hyyImpl _) k, addIdentity_40 S (hy _) (hy₀ _) hPowEqPowAdd]
  calc (κ : ℝ) * (∑ v, (coneInProof_3 p n (y v) σ + coneRev_3 p n (y₀ v) σ) - (maxNatDegree f g : ℝ) * matrixZModRange p n σ)
      = ∑ _k : Fin κ, (∑ v, (coneInProof_3 p n (y v) σ + coneRev_3 p n (y₀ v) σ) - (maxNatDegree f g : ℝ) * matrixZModRange p n σ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑ k : Fin κ, conePairing z (coneRev S n σ (fun ω => Z ω k) t) := Finset.sum_le_sum fun k _ => hSumEqZero k
    _ ≤ conePairing z (spanUniv_28 S n σ Z t) := matrixBound_2 z Finset.univ fun k => coneRev S n σ (fun ω => Z ω k) t

end ArtinLSeries.Filter.ToNNRealCoeCastSuccTheory
