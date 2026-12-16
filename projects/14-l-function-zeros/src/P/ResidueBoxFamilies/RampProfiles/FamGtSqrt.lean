module
public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.UniformVariables.FamGtCard2
public import P.ResidueBoxFamilies.RationalPointProperty.ZModGtRestrict
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.SumMapToListMeasureRealMonoTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.RampProfiles

theorem distBound_44 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (boxSum s u) (boxSum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold boxSum
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (distBound _ _ _ _).trans (add_le_add le_rfl ih)

theorem famProductSubmodules {w : PairMemDomUpperData} {N : ℕ} {Γ : Type} [Fintype Γ] {F : Fin N → FamImpl w Γ} {S Λ e : ℝ}
    (h : ∀ l, distLeAdd (F l) S Λ e) : distLeAdd (FamImpl.productSubmodules F) S (N * Λ) (N * e) := by
  intro X X' hX hX' τ inlInProof_57 hτ1 hpr
  have hExpLeMul_4 : ∀ l, IsUniformLocal fun o => X o l := fun l =>
    ((iffCardSubmoduleIndep (E := fun l o => X o l)).mp hX).1 l
  have hHX_5 : ∀ l, IsUniformLocal fun o => X' o l := fun l =>
    ((iffCardSubmoduleIndep (E := fun l o => X' o l)).mp hX').1 l
  have hHX_4 : ∀ l, eventProbability (fun o => X o l ≠ X' o l) ≤ τ := fun l =>
    le_trans (measureReal_mono fun o (ho : X o l ≠ X' o l) (hc : X o = X' o) => ho (congrFun hc l)) hpr
  have hl : ∀ l, dist ((F l).Y fun o => X o l) ((F l).Y fun o => X' o l) ≤ e + Λ * toFunToLex τ S :=
    fun l => h l _ _ (hExpLeMul_4 l) (hHX_5 l) τ inlInProof_57 hτ1 (hHX_4 l)
  show dist (FamImpl.spanUniv_5 F X) (FamImpl.spanUniv_5 F X') ≤ N * e + N * Λ * toFunToLex τ S
  unfold FamImpl.spanUniv_5
  refine (distBound_44 _ _ _).trans ?_
  calc ∑ l ∈ Finset.univ, dist ((F l).Y fun o => X o l) ((F l).Y fun o => X' o l)
      ≤ ∑ _l : Fin N, (e + Λ * toFunToLex τ S) := Finset.sum_le_sum fun l _ => hl l
    _ = N * e + N * Λ * toFunToLex τ S := by simp; ring

theorem famGtSqrt_2 {w : PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) {σ : Type} [Fintype σ] [DecidableEq σ] (r : ℕ)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {Q : ℕ} [NeZero Q]
    (hQ : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AtTopMeasureCondition sc Q (a α)) {S : ℝ}
    (hS : Fintype.card σ * Real.log Q ≤ S) :
    distLeAdd (famBox_5 r (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)) S (8 * ((r : ℝ) + 1) * r)
      (((r : ℝ) + 1) * r * (ResidueFamilyEstimates.oneInProof sc 1 * Real.sqrt (Fintype.card σ))) := by
  set E : ℝ := ResidueFamilyEstimates.oneInProof sc 1 * Real.sqrt (Fintype.card σ) with hE
  have hE0 : 0 ≤ E := mul_nonneg (Real.rpow_nonneg (by linarith [sc.tEqLeSelfPowLe]) _) (Real.sqrt_nonneg _)
  have hS' : ∑ _α : σ, Real.log Q ≤ S := by
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hS
  have hy : distLeAdd (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) S 8 E :=
    ResidueFamilyEstimates.famGtCard (Q := fun _ => Q) hT hσ (fun _ => hQ) J hS'
  have mulLeAdd : ∀ l : Fin (r + 1),
      distLeAdd (FamImpl.smul ((r - (l : ℕ) : ℕ) : ℝ≥0) (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)) S (8 * r) (r * E) := by
    intro l
    have hc : (((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) ≤ r := by
      rw [NNReal.coe_natCast]; exact_mod_cast Nat.sub_le r l
    have hc0 : (0 : ℝ) ≤ (((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    refine hXValueNonneg (smulInProof _ hy) ?_ ?_
    · nlinarith
    · exact mul_le_mul_of_nonneg_right hc hE0
  have hpi := famProductSubmodules mulLeAdd
  have hcoImpl := comapSubmodule_4 (FamilyOperations.uniqueApplySymmApply (zMod_91 σ r Q)) hpi
  refine hXValueNonneg hcoImpl (le_of_eq ?_) (le_of_eq ?_) <;> push_cast <;> ring

end ArtinLSeries.RampProfiles.SumMapToListMeasureRealMonoTheory
