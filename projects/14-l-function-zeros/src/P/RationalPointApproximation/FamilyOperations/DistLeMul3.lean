module

public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
public import P.RationalPointApproximation.FamilyOperations.DistLeDisjoint
public import P.GaloisGaussianGeometry.MassAdditivity.EEqMass
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegralFinsetSumMeasureBotUnique
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegerStep
public import P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.DisjointRightETheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction
open FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem distBound_97 (R : ℕ) (a b : w.A.M.F) :
    dist (BinaryForms.roundedTruncation R a) (BinaryForms.roundedTruncation R b) ≤ dist a b + 2 := by
  have hm : Real.sqrt (totalRank (w.A.M.Sub Unit)) = 1 := by rw [subEqOne]; simp
  have ha := L2Filtration.distLeMul (δ := 1) (θ := 0) one_pos (a.truncate (R : ℝ≥0))
  have hb := L2Filtration.distLeMul (δ := 1) (θ := 0) one_pos (b.truncate (R : ℝ≥0))
  have hc : dist (a.truncate (R : ℝ≥0)) (b.truncate (R : ℝ≥0)) ≤ dist a b := by
    simpa using (L2Filtration.lipschitzWithGtLam (L := w.A.M.Sub Unit) (R : ℝ≥0)).dist_le_mul a b
  rw [hm, mul_one] at ha hb
  unfold BinaryForms.roundedTruncation
  refine (dist_triangle4 _ (a.truncate (R : ℝ≥0)) (b.truncate (R : ℝ≥0)) _).trans ?_
  rw [dist_comm _ (a.truncate (R : ℝ≥0))]
  linarith

theorem submoduleSystemSupportMonomial_2 {J : Finset MixedAlphabetIndex} {u : w.A.M.F} (R : ℕ)
    (hu : ∀ t, SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration w.A.F J) Unit (u.step t)) (t : ℝ) :
    SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration w.A.F J) Unit ((BinaryForms.roundedTruncation R u).step t) := by
  rw [(BinaryForms.rangeStepIdentity R u).1 t, SubAddChooseEqTheory.stepIdentity_15]
  split_ifs
  · exact SubmoduleSystem.GeneratedBy.top Unit
  · exact hu _
  · exact SubmoduleSystem.GeneratedBy.bot Unit

theorem distLeMul_72 {k : ℕ} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {ν : Fin k → ℤ} (hν : Function.Injective ν)
    {pt : ℤ × ℤ} (hptImpl : GcdCondition ν pt) {A : MixedSampleSpace → Γ} {X : MixedSampleSpace → Δ} (modInProof : IsUniformLocal (pairVariables A X))
    {y y' : Fin k → w.A.M.F} {R R' : ℕ} (hy : ∀ v, BinaryForms.IsIntegerStepWithin (y v) R) (hy' : ∀ v, BinaryForms.IsIntegerStepWithin (y' v) R')
    (hs : ∀ v, BinaryForms.IsIntegerStepWithin (y v ⊞₂ y' v) (R + R')) (hA : ∀ v, IsFixedByStabilizer A (y v)) (hX : ∀ v, IsFixedByStabilizer X (y' v)) {I I' : Finset MixedAlphabetIndex}
    (hAI : DependsOn A (I : Set MixedAlphabetIndex)) (hXI : DependsOn X (I' : Set MixedAlphabetIndex)) (hd : Disjoint I I') :
    dist ((supportMonomialData (fun v => matrixInProof_13 (ν v)) (fun v => onePointNeZero (ν v)) (pairwiseNeOnePoint hν)
          (fun v => y v ⊞₂ y' v) (R + R') hs).saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ)))
        ((supportMonomialData (fun v => matrixInProof_13 (ν v)) (fun v => onePointNeZero (ν v)) (pairwiseNeOnePoint hν) y R hy).saturatedFiltration.fiber
            ((pt.1 : ℚ), (pt.2 : ℚ)) ⊞₂
          (supportMonomialData (fun v => matrixInProof_13 (ν v)) (fun v => onePointNeZero (ν v)) (pairwiseNeOnePoint hν) y' R' hy').saturatedFiltration.fiber
            ((pt.1 : ℚ), (pt.2 : ℚ))) ≤ 10 * k := by
  classical
  have hyI : ∀ v, RenamingDisjointCondition I (y v) := fun v => (hA v).renamingZIdentity hAI
  have hUnionIdentity_4 : ∀ v, RenamingDisjointCondition I' (y' v) := fun v => (hX v).renamingZIdentity hXI
  choose J u hu hJImpl hw using fun v =>
    DisjointSdiffDisjointUnionRightTheory.distLeDisjoint (w := w) (A := I') (hyI v) (ε := 1 / 4) (by norm_num)
  set J₁ := Finset.univ.biUnion J with hJ₁
  choose J' u' hu' hJ' hw' using fun v =>
    DisjointSdiffDisjointUnionRightTheory.distLeDisjoint (w := w) (A := I ∪ J₁) (hUnionIdentity_4 v) (ε := 1 / 4) (by norm_num)
  set J₂ := Finset.univ.biUnion J' with hEqInProof_41
  have hByIdentity_267 : ∀ n ∈ J₁, n ∉ I' := by
    intro n hn hInfinitePlace_3
    obtain ⟨v, -, hvImpl⟩ := Finset.mem_biUnion.1 hn
    exact Finset.disjoint_left.1 (hJImpl v) hvImpl (Finset.mem_sdiff.2 ⟨hInfinitePlace_3, Finset.disjoint_right.1 hd hInfinitePlace_3⟩)
  have hDisjointEqBy : Disjoint J₁ J₂ := by
    refine Finset.disjoint_left.2 fun n hn hn₂ => ?_
    obtain ⟨v, -, hvImpl⟩ := Finset.mem_biUnion.1 hn₂
    exact Finset.disjoint_left.1 (hJ' v) hvImpl
      (Finset.mem_sdiff.2 ⟨Finset.mem_union_right _ hn, hByIdentity_267 n hn⟩)
  have hw₁ : ∀ v t, SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration w.A.F J₁) Unit ((u v).step t) := fun v t =>
    SubmoduleSystem.GeneratedBy.mono (fun U hU => SubmoduleSystem.GeneratedBy.gen (moveSubset (Finset.subset_biUnion_of_mem J (Finset.mem_univ v)) hU))
      (hw v t)
  have hw₂ : ∀ v t, SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration w.A.F J₂) Unit ((u' v).step t) := fun v t =>
    SubmoduleSystem.GeneratedBy.mono (fun U hU => SubmoduleSystem.GeneratedBy.gen (moveSubset (Finset.subset_biUnion_of_mem J' (Finset.mem_univ v)) hU))
      (hw' v t)
  set z : Fin k → w.A.M.F := fun v => BinaryForms.roundedTruncation R (u v) with algebraMapInProof_189
  set z' : Fin k → w.A.M.F := fun v => BinaryForms.roundedTruncation R' (u' v) with supportMonomialZIdentity
  have hz : ∀ v, BinaryForms.IsIntegerStepWithin (z v) R := fun v => BinaryForms.rangeStepIdentity R (u v)
  have hz' : ∀ v, BinaryForms.IsIntegerStepWithin (z' v) R' := fun v => BinaryForms.rangeStepIdentity R' (u' v)
  have hzs : ∀ v, BinaryForms.IsIntegerStepWithin (z v ⊞₂ z' v) (R + R') := fun v => (hz v).box (hz' v)
  have hDistStrictBound : ∀ v, dist (y v) (z v) ≤ 9 / 4 := fun v => by
    have h := distBound_97 R (y v) (u v)
    rw [(hy v).zIdentity] at h
    linarith [hu v]
  have hDistIdentity_17 : ∀ v, dist (y' v) (z' v) ≤ 9 / 4 := fun v => by
    have h := distBound_97 R' (y' v) (u' v)
    rw [(hy' v).zIdentity] at h
    linarith [hu' v]
  set p : ℚ × ℚ := ((pt.1 : ℚ), (pt.2 : ℚ)) with optionEquivLeftInProof_9
  have hp : p ≠ 0 := by
    intro h0
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h0
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h0
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    have := hptImpl.1
    rw [e1, e2] at this
    simp at this
  set E := supportMonomialData (fun v => matrixInProof_13 (ν v)) (fun v => onePointNeZero (ν v)) (pairwiseNeOnePoint hν) z R hz with hE
  set E' := supportMonomialData (fun v => matrixInProof_13 (ν v)) (fun v => onePointNeZero (ν v)) (pairwiseNeOnePoint hν) z' R' hz' with hEImpl
  set E'' := supportMonomialData (fun v => matrixInProof_13 (ν v)) (fun v => onePointNeZero (ν v)) (pairwiseNeOnePoint hν)
    (fun v => z v ⊞₂ z' v) (R + R') hzs with hE''
  have haddImpl : E''.saturatedFiltration.fiber p = E.saturatedFiltration.fiber p ⊞₂ E'.saturatedFiltration.fiber p :=
    ArithmeticGaussianGeometry.eEqMass w.A E E' E'' J₁ J₂ hDisjointEqBy (fun v a => submoduleSystemSupportMonomial_2 R (hw₁ v) a)
      (fun v a => submoduleSystemSupportMonomial_2 R' (hw₂ v) a) ⟨rfl, rfl⟩ (fun v => rfl) p hp
  set D := supportMonomialData (fun v => matrixInProof_13 (ν v)) (fun v => onePointNeZero (ν v)) (pairwiseNeOnePoint hν)
    (fun v => y v ⊞₂ y' v) (R + R') hs with hD
  set algebraMapIdentity_8 := supportMonomialData (fun v => matrixInProof_13 (ν v)) (fun v => onePointNeZero (ν v)) (pairwiseNeOnePoint hν) y R hy with hDy
  set hHy_2 := supportMonomialData (fun v => matrixInProof_13 (ν v)) (fun v => onePointNeZero (ν v)) (pairwiseNeOnePoint hν) y' R' hy' with hAevalIdentity_51
  have h1 : dist (D.saturatedFiltration.fiber p) (E''.saturatedFiltration.fiber p) ≤ k * (9 / 2) := by
    refine (BinaryForms.distBound_11 D E'' rfl p hp).trans ?_
    calc ∑ v, dist (D.z v) (E''.z v) ≤ ∑ _v : Fin k, (9 / 2 : ℝ) := by
          refine Finset.sum_le_sum fun v _ => ?_
          show dist (y v ⊞₂ y' v) (z v ⊞₂ z' v) ≤ 9 / 2
          linarith [RadialMetricAction.distBound (y v) (y' v) (z v) (z' v), hDistStrictBound v, hDistIdentity_17 v]
      _ = k * (9 / 2) := by simp
  have h2 : dist (E.saturatedFiltration.fiber p) (algebraMapIdentity_8.saturatedFiltration.fiber p) ≤ k * (9 / 4) := by
    refine (BinaryForms.distBound_11 E algebraMapIdentity_8 rfl p hp).trans ?_
    calc ∑ v, dist (E.z v) (algebraMapIdentity_8.z v) ≤ ∑ _v : Fin k, (9 / 4 : ℝ) := by
          refine Finset.sum_le_sum fun v _ => ?_
          show dist (z v) (y v) ≤ 9 / 4
          rw [dist_comm]; exact hDistStrictBound v
      _ = k * (9 / 4) := by simp
  have h3 : dist (E'.saturatedFiltration.fiber p) (hHy_2.saturatedFiltration.fiber p) ≤ k * (9 / 4) := by
    refine (BinaryForms.distBound_11 E' hHy_2 rfl p hp).trans ?_
    calc ∑ v, dist (E'.z v) (hHy_2.z v) ≤ ∑ _v : Fin k, (9 / 4 : ℝ) := by
          refine Finset.sum_le_sum fun v _ => ?_
          show dist (z' v) (y' v) ≤ 9 / 4
          rw [dist_comm]; exact hDistIdentity_17 v
      _ = k * (9 / 4) := by simp
  have h4 := RadialMetricAction.distBound (E.saturatedFiltration.fiber p) (E'.saturatedFiltration.fiber p) (algebraMapIdentity_8.saturatedFiltration.fiber p) (hHy_2.saturatedFiltration.fiber p)
  have h5 := dist_triangle (D.saturatedFiltration.fiber p) (E''.saturatedFiltration.fiber p) (algebraMapIdentity_8.saturatedFiltration.fiber p ⊞₂ hHy_2.saturatedFiltration.fiber p)
  rw [haddImpl] at h1 h5
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  show dist (D.saturatedFiltration.fiber p) (algebraMapIdentity_8.saturatedFiltration.fiber p ⊞₂ hHy_2.saturatedFiltration.fiber p) ≤ 10 * k
  linarith

end ArtinLSeries.DisjointRightETheory
