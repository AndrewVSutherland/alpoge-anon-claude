module
public import P.RationalPointApproximation.FamilyOperations.PointsHy
public import P.RationalPointApproximation.FamilyOperations.DistLeDisjoint
public import P.GaloisGaussianGeometry.MassAdditivity.EEqMass
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegralFinsetSumMeasureBotUnique
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegerStep
public import P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LogBound
import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SumIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.FamilyOperations

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {k : ℕ}

private theorem distBound_292 (R : ℕ) (a b : w.A.M.F) :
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

private theorem submoduleSystemSupportMonomial {J : Finset MixedAlphabetIndex} {u : w.A.M.F} (R : ℕ)
    (hu : ∀ t, SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration w.A.F J) Unit (u.step t)) (t : ℝ) :
    SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration w.A.F J) Unit ((BinaryForms.roundedTruncation R u).step t) := by
  rw [(BinaryForms.rangeStepIdentity R u).1 t, SubAddChooseEqTheory.stepIdentity_15]
  split_ifs
  · exact SubmoduleSystem.GeneratedBy.top Unit
  · exact hu _
  · exact SubmoduleSystem.GeneratedBy.bot Unit

private theorem distLeMul_95 {Γ Δ : Type} [Fintype Γ] [Fintype Δ]
    (existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (hdetImpl : ∀ v, (existsIsUnitFactorial v).det = 1)
    (hap : Pairwise fun v v' => existsIsUnitFactorial v 0 0 * existsIsUnitFactorial v' 0 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial v' 0 0 ≠ 0)
    {p : ℚ × ℚ} (hp : p ≠ 0) {A : MixedSampleSpace → Γ} {X : MixedSampleSpace → Δ}
    {y y' : Fin k → w.A.M.F} {R R' : ℕ} (hy : ∀ v, BinaryForms.IsIntegerStepWithin (y v) R) (hy' : ∀ v, BinaryForms.IsIntegerStepWithin (y' v) R')
    (hs : ∀ v, BinaryForms.IsIntegerStepWithin (y v ⊞₂ y' v) (R + R')) (hA : ∀ v, IsFixedByStabilizer A (y v)) (hX : ∀ v, IsFixedByStabilizer X (y' v))
    {I I' : Finset MixedAlphabetIndex} (hAI : DependsOn A (I : Set MixedAlphabetIndex)) (hXI : DependsOn X (I' : Set MixedAlphabetIndex))
    (hd : Disjoint I I') :
    dist ((supportMonomialData existsIsUnitFactorial hdetImpl hap (fun v => y v ⊞₂ y' v) (R + R') hs).saturatedFiltration.fiber p)
        ((supportMonomialData existsIsUnitFactorial hdetImpl hap y R hy).saturatedFiltration.fiber p ⊞₂ (supportMonomialData existsIsUnitFactorial hdetImpl hap y' R' hy').saturatedFiltration.fiber p) ≤ 10 * k := by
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
    have h := distBound_292 R (y v) (u v)
    rw [(hy v).zIdentity] at h
    linarith [hu v]
  have hDistIdentity_17 : ∀ v, dist (y' v) (z' v) ≤ 9 / 4 := fun v => by
    have h := distBound_292 R' (y' v) (u' v)
    rw [(hy' v).zIdentity] at h
    linarith [hu' v]
  set E := supportMonomialData existsIsUnitFactorial hdetImpl hap z R hz with hE
  set E' := supportMonomialData existsIsUnitFactorial hdetImpl hap z' R' hz' with hEImpl
  set E'' := supportMonomialData existsIsUnitFactorial hdetImpl hap (fun v => z v ⊞₂ z' v) (R + R') hzs with hE''
  have haddImpl : E''.saturatedFiltration.fiber p = E.saturatedFiltration.fiber p ⊞₂ E'.saturatedFiltration.fiber p :=
    ArithmeticGaussianGeometry.eEqMass w.A E E' E'' J₁ J₂ hDisjointEqBy (fun v a => submoduleSystemSupportMonomial R (hw₁ v) a)
      (fun v a => submoduleSystemSupportMonomial R' (hw₂ v) a) ⟨rfl, rfl⟩ (fun v => rfl) p hp
  set D := supportMonomialData existsIsUnitFactorial hdetImpl hap (fun v => y v ⊞₂ y' v) (R + R') hs with hD
  set algebraMapIdentity_8 := supportMonomialData existsIsUnitFactorial hdetImpl hap y R hy with hDy
  set hHy_2 := supportMonomialData existsIsUnitFactorial hdetImpl hap y' R' hy' with hAevalIdentity_51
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

theorem distLeMul_76 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) ℤ)
    (hdetImpl : ∀ v, (existsIsUnitFactorial v).det = 1) (hap : Pairwise fun v v' => existsIsUnitFactorial v 0 0 * existsIsUnitFactorial v' 0 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial v' 0 0 ≠ 0)
    {pt : ℤ × ℤ} (hptImpl : Int.gcd pt.1 pt.2 = 1 ∧ ∀ v, existsIsUnitFactorial v 0 0 * pt.1 + existsIsUnitFactorial v 0 1 * pt.2 ≠ 0)
    {A : MixedSampleSpace → Γ} {X : MixedSampleSpace → Δ} (modInProof : IsUniformLocal (pairVariables A X))
    {y y' : Fin k → w.A.M.F} {R R' : ℕ} (hy : ∀ v, BinaryForms.IsIntegerStepWithin (y v) R) (hy' : ∀ v, BinaryForms.IsIntegerStepWithin (y' v) R')
    (hs : ∀ v, BinaryForms.IsIntegerStepWithin (y v ⊞₂ y' v) (R + R')) (hA : ∀ v, IsFixedByStabilizer A (y v)) (hX : ∀ v, IsFixedByStabilizer X (y' v)) :
    dist ((supportMonomialData existsIsUnitFactorial hdetImpl hap (fun v => y v ⊞₂ y' v) (R + R') hs).saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ)))
        ((supportMonomialData existsIsUnitFactorial hdetImpl hap y R hy).saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ)) ⊞₂
          (supportMonomialData existsIsUnitFactorial hdetImpl hap y' R' hy').saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ))) ≤ 10 * k := by
  classical
  have hp : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    have h3 := hptImpl.1
    rw [e1, e2] at h3
    simp at h3
  obtain ⟨J, hJImpl⟩ := modInProof.1
  have hLogLeAbcStatement : DependsOn X (J : Set MixedAlphabetIndex) := by
    intro ω ω' h
    exact congrArg Prod.snd (hJImpl h)
  obtain ⟨g₀, I', hExistsDisjoint, hex⟩ := existsDisjoint J J
  have hDependsOnEqBy_2 : DependsOn (moveVar g₀ X) (I' : Set MixedAlphabetIndex) := by
    have h := hex.dependsOnInProof_4 (J := ∅) (by simp) (Z := X) (by simpa using hLogLeAbcStatement)
    simpa using h
  have dependsOnInProof_17 : DependsOn A (J : Set MixedAlphabetIndex) := by
    intro ω ω' h
    exact congrArg Prod.fst (hJImpl h)
  have hdisj : Disjoint J I' := (Finset.disjoint_union_right.1 hExistsDisjoint).1.symm
  have hSuppLogBound : IsUniformLocal A := ExportDependsOnTheory.submoduleSubmoduleHA modInProof
  have hUY : IsUniformLocal (moveVar g₀ X) := (ExportDependsOnTheory.submoduleHASubmodule modInProof).locInProof g₀
  have hMatrixEqRhs : IsUniformLocal (pairVariables A (moveVar g₀ X)) := indepIff.2 ⟨hSuppLogBound, hUY, indepInProof dependsOnInProof_17 hDependsOnEqBy_2 hdisj⟩
  obtain ⟨g, hgA, hSubmoduleSubfieldIdentity_2⟩ := ExportDependsOnTheory.residualByPowEqDecayLog modInProof.1 hMatrixEqRhs.1 (ExportDependsOnTheory.bothInProof modInProof hMatrixEqRhs)
  have hgy : ∀ v, g • y v = y v := fun v => hA v g hgA
  have hfix : ∀ v, IsFixedByStabilizer (moveVar g₀ X) (g • y' v) := fun v => by
    rw [← hSubmoduleSubfieldIdentity_2]
    exact (hX v).smul g
  have hint : ∀ v, BinaryForms.IsIntegerStepWithin (g • y v) R := fun v => Ultralimits.TransIsBigOCeilLtAddOneTheory.mapTopMapBot (hy v) g
  have hint' : ∀ v, BinaryForms.IsIntegerStepWithin (g • y' v) R' := fun v => Ultralimits.TransIsBigOCeilLtAddOneTheory.mapTopMapBot (hy' v) g
  have hints : ∀ v, BinaryForms.IsIntegerStepWithin (g • (y v ⊞₂ y' v)) (R + R') := fun v =>
    Ultralimits.TransIsBigOCeilLtAddOneTheory.mapTopMapBot (hs v) g
  have prodMulDistribHprod : ∀ v, g • (y v ⊞₂ y' v) = y v ⊞₂ g • y' v := fun v => by
    have h := w.A.toGaussianGeometry.subgroupEquivNatAbsEq_2 g (y v) (y' v)
    calc g • (y v ⊞₂ y' v) = g • y v ⊞₂ g • y' v := h
      _ = y v ⊞₂ g • y' v := by rw [hgy v]
  have hs' : ∀ v, BinaryForms.IsIntegerStepWithin (y v ⊞₂ g • y' v) (R + R') := fun v => by
    rw [← prodMulDistribHprod v]
    exact hints v
  have key := distLeMul_95 existsIsUnitFactorial hdetImpl hap hp (y := y) (y' := fun v => g • y' v) hy hint' hs'
    hA hfix dependsOnInProof_17 hDependsOnEqBy_2 hdisj
  have lab : ∀ (u₁ lamSubmodule : Fin k → w.A.M.F) (S : ℕ) (h₁ : ∀ v, BinaryForms.IsIntegerStepWithin (u₁ v) S)
      (h₂ : ∀ v, BinaryForms.IsIntegerStepWithin (lamSubmodule v) S), u₁ = lamSubmodule →
      (supportMonomialData existsIsUnitFactorial hdetImpl hap u₁ S h₁).saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ)) =
        (supportMonomialData existsIsUnitFactorial hdetImpl hap lamSubmodule S h₂).saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ)) := by
    intro u₁ lamSubmodule S h₁ h₂ e
    subst e
    rfl
  have smImpl : ∀ (u : Fin k → w.A.M.F) (S : ℕ) (hu : ∀ v, BinaryForms.IsIntegerStepWithin (u v) S)
      (hgu : ∀ v, BinaryForms.IsIntegerStepWithin (g • u v) S),
      (supportMonomialData existsIsUnitFactorial hdetImpl hap (fun v => g • u v) S hgu).saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ)) =
        g • (supportMonomialData existsIsUnitFactorial hdetImpl hap u S hu).saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ)) := fun u S hu hgu =>
    BinaryForms.appData (w.A.act.hom g) (w.A.rank_act g Unit) (supportMonomialData existsIsUnitFactorial hdetImpl hap u S hu)
      (supportMonomialData existsIsUnitFactorial hdetImpl hap (fun v => g • u v) S hgu) rfl (fun v => rfl) _
  have E1Impl := smImpl (fun v => y v ⊞₂ y' v) (R + R') hs hints
  have E2 := smImpl y' R' hy' hint'
  have E3 := smImpl y R hy hint
  have L1 := lab (fun v => y v ⊞₂ g • y' v) (fun v => g • (y v ⊞₂ y' v)) (R + R') hs' hints
    (funext fun v => (prodMulDistribHprod v).symm)
  have SubmoduleFinrankCondition := lab (fun v => g • y v) y R hint hy (funext hgy)
  rw [L1.trans E1Impl, E2, SubmoduleFinrankCondition.symm.trans E3] at key
  have hb : ∀ a b : w.A.M.F, g • (a ⊞₂ b) = g • a ⊞₂ g • b := fun a b => w.A.toGaussianGeometry.subgroupEquivNatAbsEq_2 g a b
  rw [← hb, _root_.dist_smul] at key
  exact key

end ArtinLSeries.FamilyOperations
