module
public import P.ResidueBoxFamilies.RationalPointProperty.SomeRev
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
import P.ResidueConePoints.PrimewiseSpans.DistLeLog
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound
import P.Framework.GaussianModelRealization.PartitionPaths.ProductSubmodules

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CoefficientNets.NeZeroMeasureTheoryTheory_2.NcardUnivNcardImageLeTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

private theorem distBound_291 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {ι : Type} (l : List ι) (u v : ι → w.A.M.F) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤ (l.map fun i => dist (u i) (v i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (RadialMetricAction.distBound _ _ _ _).trans (add_le_add le_rfl ih)

private theorem distBound_44 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {ι : Type} (s : Finset ι) (u v : ι → w.A.M.F) :
    dist (boxSum s u) (boxSum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold boxSum
  rw [← Finset.sum_map_toList]
  exact distBound_291 _ _ _

private theorem unfoldSqrtLeSqrtLe_6 {τ a b : ℝ} (hτ : 0 ≤ τ) (hab : a ≤ b) : toFunToLex τ a ≤ toFunToLex τ b := by
  unfold toFunToLex
  apply Real.sqrt_le_sqrt
  nlinarith [mul_le_mul_of_nonneg_left hab hτ]

theorem hXDist_3 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ Φ : Type} [Fintype Γ] {m : ℕ} (v : SpecAlgebraicClosureCarrier)
    (T : Γ → Φ × Fin (m + 1) → ℤ) {S : ℝ} (hS : Real.log (Fintype.card Γ) ≤ S) :
    FamilyOperations.distLeAdd (famInProof (w := w) m v T) S (2 * m) 0 := by
  intro X X' hX hX' τ h0 h1 hτ
  show dist (boxSum (Finset.range m) fun i => entropyFiltration w.A.toGaussianGeometry fun o => artinLSeriesFilter_3 v i (T (X o)))
    (boxSum (Finset.range m) fun i => entropyFiltration w.A.toGaussianGeometry fun o => artinLSeriesFilter_3 v i (T (X' o))) ≤ 0 + 2 * m * toFunToLex τ S
  have hN : ∀ (i : ℕ) (Z : MixedSampleSpace → Γ), (Set.range fun o => artinLSeriesFilter_3 v i (T (Z o))).ncard ≤ Fintype.card Γ := by
    intro i Z
    have hsub : (Set.range fun o => artinLSeriesFilter_3 v i (T (Z o))) ⊆ (fun g => artinLSeriesFilter_3 v i (T g)) '' Set.univ := by
      rintro _ ⟨o, rfl⟩
      exact ⟨Z o, Set.mem_univ _, rfl⟩
    calc _ ≤ ((fun g => artinLSeriesFilter_3 v i (T g)) '' Set.univ).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ (Set.univ : Set Γ).ncard := Set.ncard_image_le (Set.toFinite _)
      _ = Fintype.card Γ := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  have hb : ∀ i, dist (entropyFiltration w.A.toGaussianGeometry fun o => artinLSeriesFilter_3 v i (T (X o)))
      (entropyFiltration w.A.toGaussianGeometry fun o => artinLSeriesFilter_3 v i (T (X' o))) ≤ 2 * toFunToLex τ S := by
    intro i
    have hp : (eventProbability fun o => artinLSeriesFilter_3 v i (T (X o)) ≠ artinLSeriesFilter_3 v i (T (X' o))) ≤ τ := by
      refine le_trans (AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe fun o ho => ?_) hτ
      intro hc
      exact ho (by rw [hc])
    have b := distLeLog_2 w.A.toGaussianGeometry (Loc.comp hX.1 fun g => artinLSeriesFilter_3 v i (T g))
      (Loc.comp hX'.1 fun g => artinLSeriesFilter_3 v i (T g)) (hN i X) (hN i X') h0 h1 hp
    exact b.trans (mul_le_mul_of_nonneg_left (unfoldSqrtLeSqrtLe_6 h0 hS) (by norm_num))
  refine (distBound_44 _ _ _).trans ?_
  calc ∑ i ∈ Finset.range m, dist (entropyFiltration w.A.toGaussianGeometry fun o => artinLSeriesFilter_3 v i (T (X o)))
        (entropyFiltration w.A.toGaussianGeometry fun o => artinLSeriesFilter_3 v i (T (X' o))) ≤ ∑ _i ∈ Finset.range m, 2 * toFunToLex τ S :=
        Finset.sum_le_sum fun i _ => hb i
    _ = 0 + 2 * m * toFunToLex τ S := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

end ArtinLSeries.CoefficientNets.NeZeroMeasureTheoryTheory_2.NcardUnivNcardImageLeTheory_2
