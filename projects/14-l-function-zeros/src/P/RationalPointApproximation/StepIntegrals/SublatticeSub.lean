module

public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
import P.Framework.GaussianModels.CentralLimitModels.MatrixEqUniv
import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI
import P.Framework.GaussianModelRealization.GaussianModels.Closed
import P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership
import P.Framework.SubmoduleSystems.L2Filtrations.TopComapBoundConstData
import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.PairwiseDisjointTheory.PairwiseNodupToListTheory.IntegralDiracIntegralProdMulTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

def sublatticeSub_12 (w : ZeroFreeHalfPlane.PairMemDomUpperData) (I : Finset MixedAlphabetIndex) : Sublattice (w.A.M.Sub Unit) where
  carrier := {U | SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration w.A.F I) Unit U}
  supClosed' := fun _ ha _ hb => SubmoduleSystem.GeneratedBy.sup ha hb
  infClosed' := fun _ ha _ hb => SubmoduleSystem.GeneratedBy.inf ha hb

theorem submoduleSystem_26 {𝒰 𝒰' : Set (w.A.M.Sub Unit)} (h : 𝒰 ⊆ 𝒰') {ι : Type} [Fintype ι]
    {S : w.A.M.Sub ι} (hS : SubmoduleSystem.GeneratedBy 𝒰 ι S) : SubmoduleSystem.GeneratedBy 𝒰' ι S := by
  induction hS with
  | gen hU => exact SubmoduleSystem.GeneratedBy.gen (h hU)
  | bot ι => exact SubmoduleSystem.GeneratedBy.bot ι
  | inf _ _ ih₁ ih₂ => exact SubmoduleSystem.GeneratedBy.inf ih₁ ih₂
  | sup _ _ ih₁ ih₂ => exact SubmoduleSystem.GeneratedBy.sup ih₁ ih₂
  | map t _ ih => exact SubmoduleSystem.GeneratedBy.map t ih
  | comap t _ ih => exact SubmoduleSystem.GeneratedBy.comap t ih

theorem artinLSeriesSubset {I I' : Finset MixedAlphabetIndex} (h : I ⊆ I') :
    stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration w.A.F I ⊆ stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration w.A.F I' :=
  fun _ ⟨x, a, hq, hon, hU⟩ => ⟨x, a, hq, hon.elimConditionMonoFinite h, hU⟩

theorem expIdentity_190 {I I' : Finset MixedAlphabetIndex} (hd : Disjoint I I') {y z : w.A.M.F}
    (hy : ∀ a, SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration w.A.F I) Unit (y.step a))
    (hz : ∀ a, SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration w.A.F I') Unit (z.step a)) (s : ℝ) :
    ∫ t, Real.exp (s * t) ∂(y ⊞₂ z).rankMeasure = (∫ t, Real.exp (s * t) ∂y.rankMeasure) * ∫ t, Real.exp (s * t) ∂z.rankMeasure := by
  have hm : totalRank (w.A.M.Sub Unit) = 1 := subEqOne w.A
  have h2 := FiniteMassSubmoduleSystem.Indep.prodIdentity_7 (IndependentRanksMultiply.pEqZero w.A.prod hd) (SubmoduleSystem.submoduleSystemGt _) (SubmoduleSystem.submoduleSystemGt _) hm
    hy hz hy hz
  have := L2Filtration.isProbabilityMeasureInProof_4 hm y y
  have := L2Filtration.isProbabilityMeasureInProof_4 hm z z
  have hPowEqMatrix : (y ⊞₂ z).rankMeasure = ((L2Filtration.jointRankMeasure y y).prod (L2Filtration.jointRankMeasure z z)).map fun p => p.1.1 + p.2.1 := by
    rw [L2Filtration.rankMeasure, h2, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hpmImpl := integral_prod_mul (μ := L2Filtration.jointRankMeasure y y) (ν := L2Filtration.jointRankMeasure z z)
    (fun q : ℝ × ℝ => Real.exp (s * q.1)) (fun q : ℝ × ℝ => Real.exp (s * q.1))
  simp only at hpmImpl
  rw [hPowEqMatrix, integral_map (by fun_prop) (by fun_prop)]
  simp only [mul_add, Real.exp_add]
  rw [hpmImpl]
  simp only [L2Filtration.rankMeasure]
  rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]

theorem nodupEqExp {N : ℕ} {J : Fin N → Finset MixedAlphabetIndex} (hJImpl : Pairwise fun i j => Disjoint (J i) (J j))
    {u : Fin N → w.A.M.F} (hu : ∀ i, w.A.IsFiniteStepGenerated (u i))
    (hw : ∀ i a, SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration w.A.F (J i)) Unit ((u i).step a)) (s : ℝ) :
    ∀ l : List (Fin N), l.Nodup →
      (∀ a, SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration w.A.F (l.toFinset.biUnion J)) Unit
        (((l.map u).foldr (· ⊞₂ ·) 0).step a)) ∧
      w.A.IsFiniteStepGenerated ((l.map u).foldr (· ⊞₂ ·) 0) ∧
      ∫ t, Real.exp (s * t) ∂((l.map u).foldr (· ⊞₂ ·) 0).rankMeasure =
        (l.map fun i => ∫ t, Real.exp (s * t) ∂(u i).rankMeasure).prod := by
  intro l
  induction l with
  | nil =>
    intro _
    refine ⟨fun a => ?_, ArithmeticGaussianGeometry.IsFiniteStepGenerated.aevalIff, ?_⟩
    · simp only [List.map_nil, List.foldr_nil, L2Filtration.stepEqBot]
      split_ifs
      · have h0 : (SubmoduleSystem.Sub.comap (0 : Matrix Unit Unit ℚ) (⊥ : w.A.M.Sub Unit) : w.A.M.Sub Unit) = ⊤ :=
          SubmoduleSystem.Sub.comapSubmoduleEqTop _
        exact h0 ▸ SubmoduleSystem.GeneratedBy.comap (0 : Matrix Unit Unit ℚ) (SubmoduleSystem.GeneratedBy.bot Unit)
      · exact SubmoduleSystem.GeneratedBy.bot Unit
    · simp only [List.map_nil, List.foldr_nil, List.prod_nil]
      rw [L2Filtration.rankMeasure, L2Filtration.measureIdentity_30 (subEqOne w.A), integral_map (by fun_prop) (by fun_prop),
        integral_dirac]
      simp
  | cons a l ih =>
    intro hnd
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hnd
    obtain ⟨ih1, ih2, ih3⟩ := ih hl
    have hd : Disjoint (J a) (l.toFinset.biUnion J) := by
      rw [Finset.disjoint_biUnion_right]
      intro i hi
      exact hJImpl (by rintro rfl; exact ha (List.mem_toFinset.mp hi))
    simp only [List.map_cons, List.foldr_cons, List.prod_cons, List.toFinset_cons, Finset.biUnion_insert]
    refine ⟨fun b => ?_, ArithmeticGaussianGeometry.IsFiniteStepGenerated.box (hu a) ih2, ?_⟩
    · exact (L2Filtration.ioiDegBound (fun _ => (0 : ℝ)) (sublatticeSub_12 w (J a ∪ l.toFinset.biUnion J)) rfl
        (fun _ _ _ _ => le_rfl) (hu a).1 ih2.1
        (fun c => submoduleSystem_26 (artinLSeriesSubset Finset.subset_union_left) (hw a c))
        (fun c => submoduleSystem_26 (artinLSeriesSubset Finset.subset_union_right) (ih1 c))).2 b
    · rw [expIdentity_190 hd (hw a) ih1 s, ih3]

end ArtinLSeries.PairwiseDisjointTheory.PairwiseNodupToListTheory.IntegralDiracIntegralProdMulTheory
