module

public import P.ResidueBoxFamilies.RampProfiles.OrderReductionHypotheses3
public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.FamLeCard
public import P.ResidueBoxFamilies.RampProfiles.OfApplyIdentity

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.NEqSqrtTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition ArtinLSeries.RampProfiles

open Classical

theorem matrixLeSqrt_4 : ∀ (ce c : ℕ)  (Θ B x : ℝ) (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (n m r : ℕ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (N' eq eq₂ q₃ : ℕ) [NeZero q₃] (k₀ : ℤ) (a b : σ → MatrixInProof) (D R o e U δ δ₁ subringInProof_5 neZeroSubring em : ℝ) (ν : ℝ),
    OrderReductionHypotheses ce c Θ B x sc h η n m r σ N' eq eq₂ q₃ k₀ a b D R o e U δ δ₁ subringInProof_5 neZeroSubring em →
    ∀ s : NeZeroMatrixSubringBoxData_2 w sc h η σ (2 ^ eq) (2 ^ eq₂) q₃ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ subringInProof_5
      neZeroSubring em, submoduleInProof_46 s.y ≤ 3 * Real.sqrt ((m + 1) * Fintype.card σ) := by
  intro ce c Θ B x w sc h η n m r σ _ _ N' eq eq₂ q₃ _ k₀ a b D R o e U δ δ₁ subringInProof_5 neZeroSubring em ν H s
  have coefficientNormInProof : 1 ≤ sc.T := (one_le_pow₀ (by linarith [H.step.ge] : (1 : ℝ) ≤ Θ)).trans H.step.pow_le
  have hh : 0 < h := lt_of_lt_of_le (pow_pos (by linarith) c) H.isDedekindDomainNeIsIntegral.hPowLeH
  have hmn : m ≤ sc.n := by
    have hm := H.natAbsLeSubgroup
    rw [← H.n_eq] at hm
    exact_mod_cast hm
  have hOneBound_22 : η ≤ 1 / 50 := H.hLe_3.trans (by norm_num)
  have hpos : (0 : ℝ) ≤ 3 * Real.sqrt ((m + 1) * Fintype.card σ) := by positivity
  unfold submoduleInProof_46
  split_ifs with hX
  · set X := hX.choose with hAlgebraMapEqEval
    have hXLeExp : IsUniformLocal X := hX.choose_spec
    obtain ⟨hMinGt, minInProof_12, hgm, hgr, valuationAlgebraMap_5⟩ := s.isOpenMemTarget
    have hd := valuationAlgebraMap_5 X hXLeExp
    have h1 : IsUniformLocal fun o => (X o).1 :=
      ExportDependsOnTheory.submoduleSubmoduleHA (E := fun o => (X o).1) (E' := fun o => (X o).2) hXLeExp
    have h2 : IsUniformLocal fun o => (X o).2 :=
      ExportDependsOnTheory.submoduleHASubmodule (E := fun o => (X o).1) (E' := fun o => (X o).2) hXLeExp
    have nm := CeilToNatSelfLeToNatTheory.famLeCard coefficientNormInProof hh H.hValuePos_2 hOneBound_22 hmn
      (fun α => ArtinLSeries.RampProfiles.PowLeNamesTheory.MinLeMinRightTsubLeTsubRightTheory.matrixInProof_404 (H.forAllData_2 α) _) hMinGt hgm _ h1
    have finrankEqProd := CeilToNatSelfLeToNatTheory.famLeCard coefficientNormInProof hh H.hValuePos_2 hOneBound_22 hmn
      (fun α => ArtinLSeries.RampProfiles.PowLeNamesTheory.MinLeMinRightTsubLeTsubRightTheory.matrixInProof_324 (H.forAllData_2 α) _) minInProof_12 hgr _ h2
    have prodMulDistribHprod : radius ((FamImpl.box (FamImpl.productSubmodules fun α => (hMinGt α).toFamImpl) (FamImpl.productSubmodules fun α => (minInProof_12 α).toFamImpl)).Y X) ≤
        Real.sqrt ((m + 1) * Fintype.card σ) + Real.sqrt ((m + 1) * Fintype.card σ) := by
      have hb := RadialMetricAction.distBound ((FamImpl.productSubmodules fun α => (hMinGt α).toFamImpl).Y fun o => (X o).1)
        ((FamImpl.productSubmodules fun α => (minInProof_12 α).toFamImpl).Y fun o => (X o).2) 0 0
      rw [RadialMetricAction.boxEqTop] at hb
      exact hb.trans (add_le_add ((le_abs_self _).trans (Real.abs_le_sqrt nm))
        ((le_abs_self _).trans (Real.abs_le_sqrt finrankEqProd)))
    have hsq : Real.sqrt (Fintype.card σ) ≤ Real.sqrt ((m + 1) * Fintype.card σ) :=
      Real.sqrt_le_sqrt (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]))
    have he : e * Real.sqrt (Fintype.card σ) ≤ Real.sqrt ((m + 1) * Fintype.card σ) := by
      have h0 := H.addLeLog
      have h0Impl := H.eNonneg
      calc e * Real.sqrt (Fintype.card σ) ≤ 1 * Real.sqrt (Fintype.card σ) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact hsq
    have htriImpl := dist_triangle (s.y.Y X)
      ((FamImpl.box (FamImpl.productSubmodules fun α => (hMinGt α).toFamImpl) (FamImpl.productSubmodules fun α => (minInProof_12 α).toFamImpl)).Y X) 0
    change radius (s.y.Y X) ≤ _
    have hn : radius (s.y.Y X) = dist (s.y.Y X) 0 := rfl
    have hn' : radius ((FamImpl.box (FamImpl.productSubmodules fun α => (hMinGt α).toFamImpl) (FamImpl.productSubmodules fun α => (minInProof_12 α).toFamImpl)).Y X) =
        dist ((FamImpl.box (FamImpl.productSubmodules fun α => (hMinGt α).toFamImpl) (FamImpl.productSubmodules fun α => (minInProof_12 α).toFamImpl)).Y X) 0 := rfl
    linarith
  · exact hpos

end ArtinLSeries.RampProfiles.NEqSqrtTheory
