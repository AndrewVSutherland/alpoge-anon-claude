module
public import P.PrimeDigitModels.StableGLModPrimePower.LabDist
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Submodule
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Isomorphic
import P.PrimeDigitModels.StableGLModPrimePower.OffPar
import all P.PrimeDigitModels.StableGLModPrimePower.Congr

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.PrimePowerModules.InftyIsDenseTheory
open _root_.ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 ResidueGeometry RenamingSupportSingleSubsetTheory
variable {p : ℕ} [Fact p.Prime]

section Curves
variable {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {N : Finset (OnePoint (PrimeFieldClosure p))} {z z' : OnePoint (PrimeFieldClosure p) → M.F}

theorem precInProof {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ N, RadialMetricAction.IdealIndRenameBindData n n' (z v)) (s) :
    RadialMetricAction.IdealIndRenameBindData n n' (frobeniusLimit p N z s) :=
  (L2Filtration.IsOpposite.sEqStep hn _).1 <|
    onePointLab p N z s hn fun v hvImpl => (L2Filtration.IsOpposite.sEqStep hn _).2 (hk v hvImpl)

theorem toNatIdentity {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ N, RadialMetricAction.IdealIndRenameBindData n n' (z v))
    (a : OnePoint (PrimeFieldClosure p) → ℝ≥0) (s) :
    frobeniusLimit p N (fun v => z v ⊞₂ a v • n) s = frobeniusLimit p N z s ⊞₂ (∑ v ∈ N, a v) • n :=
  sumIdentity_6 p N z s hn (fun v hvImpl => (L2Filtration.IsOpposite.sEqStep hn _).2 (hk v hvImpl)) a

theorem partInductionOnGt {P : Set M.F} (hP : SmulBoxSpanDisjointUnionRightData P) {x : OnePoint (PrimeFieldClosure p) → M.F}
    {φ : OnePoint (PrimeFieldClosure p) → M.F → ℝ} (hz : ∀ v ∈ N, z v ∈ P) (hx : ∀ v, CharZeroCondition_2 P (x v) (φ v))
    {y : M.F} (hy : CharZeroCondition_2 P y fun u => ∑ v ∈ N, φ v u) (s) :
    frobeniusLimit p N (fun v => z v ⊞₂ x v) s = frobeniusLimit p N z s ⊞₂ y := by
  classical
  have step : ∀ D ⊆ N, ∃ y', CharZeroCondition_2 P y' (fun u => ∑ v ∈ D, φ v u) ∧
      frobeniusLimit p N (fun v => if v ∈ D then z v ⊞₂ x v else z v) s = frobeniusLimit p N z s ⊞₂ y' := by
    intro D
    induction D using Finset.induction_on with
    | empty => exact fun _ => ⟨0, CharZeroCondition_2.aevalIff hP, by simp⟩
    | insert a D ha ih =>
      intro hD
      obtain ⟨y', hy', e⟩ := ih ((Finset.subset_insert a D).trans hD)
      obtain ⟨n', hn, par⟩ := (hx a).lamEqFinrankIdentity
      have one := toNatIdentity (z := fun v => if v ∈ D then z v ⊞₂ x v else z v) hn
        (fun v hvImpl => par _ (by split_ifs; exacts [hP.box _ (hz v hvImpl) _ (hx v).mem, hz v hvImpl]))
        (fun v => if v = a then 1 else 0) s
      simp only [Finset.sum_ite_eq', hD (Finset.mem_insert_self a D), ite_true, one_smul] at one
      refine ⟨y' ⊞₂ x a, (hy'.box hP (hx a)).congr fun u _ => by
        rw [Finset.sum_insert ha, add_comm], ?_⟩
      rw [← RadialMetricAction.IdealIndRenameBindData.elimInProof hn (precInProof hn (fun v hvImpl => par _ (hz v hvImpl)) s) (par y' hy'.mem),
        ← e, ← one]
      exact rangeConditionOnePointEq p _ _ _ _ fun v _ => by by_cases hvImpl : v = a <;> simp [hvImpl, ha]
  obtain ⟨y', hy', e⟩ := step N subset_rfl
  rw [hy.isomorphicImpl hy' fun _ _ => rfl, ← e]
  exact rangeConditionOnePointEq p _ _ _ _ fun v hvImpl => by simp only [hvImpl, ite_true]

theorem submoduleIdentity_37 (h : ∀ s ∉ N, frobeniusLimit p N z s = frobeniusLimit p N z' s) : submoduleInProof_34 p N z = submoduleInProof_34 p N z' := by
  have : Infinite (OnePoint (PrimeFieldClosure p)) := Infinite.of_injective _ OnePoint.coe_injective
  have lowIdentity : ∀ {y y' : OnePoint (PrimeFieldClosure p) → M.F}, (∀ s ∉ N, frobeniusLimit p N y s = frobeniusLimit p N y' s) →
      conePairing (submoduleInProof_34 p N y) (submoduleInProof_34 p N y') = radius (submoduleInProof_34 p N y) ^ 2 := fun {y y'} e => by
    refine tendsto_nhds_unique (BinaryForms.submonoidEnd.tendstoGtMatrix _ _) (tendsto_const_nhds.congr' ?_)
    filter_upwards [N.finite_toSet.compl_mem_cofinite] with s hs
    rw [submoduleIdentity_2, submoduleIdentity_2, ← e s hs, matrixEqPow, ← submoduleIdentity_2, BinaryForms.submonoidEnd.matrixIdentityMatrixEq]
  have e₁ := lowIdentity h
  have e₂ := lowIdentity fun s hs => (h s hs).symm
  rw [matrixIdentity] at e₂
  refine dist_le_zero.1 (le_of_eq ((pow_eq_zero_iff two_ne_zero).1 ?_))
  rw [integrableOnEqIoi]
  linarith

theorem memMapLeftInverseInvFunGt (C : Finset (OnePoint (ZMod p))) (z : OnePoint (PrimeFieldClosure p) → M.F) (s) :
    frobeniusLimit p (C.map (onePointEmbedding p)) z (onePointEmbedding p s) = fibZMod p C (fun v => z (onePointEmbedding p v)) s := by
  refine rangeConditionOnePointEq p _ _ _ _ fun v hvImpl => ?_
  obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 hvImpl
  simp only [Function.leftInverse_invFun (onePointEmbedding p).injective u]

end Curves

variable {W : ResidueGaussianGeometry p} {j : ℕ}

theorem actGt_5 (σ : mixedRenamingGroup) (N) (z : OnePoint (PrimeFieldClosure p) → W.M.F) (s) :
    σ • frobeniusLimit p N z s = frobeniusLimit p N (fun v => σ • z v) s :=
  (appRangeCondition p N z s (W.act.hom σ) (W.rank_act σ Unit)).symm

variable [W.IsDense] {g : stableGLModPow p j} {β : OnePoint (PrimeFieldClosure p) → ℕ →₀ ℝ} {z : OnePoint (PrimeFieldClosure p) → W.M.F}

theorem sumMembership_26 {d : ℕ} {N : Finset (OnePoint (PrimeFieldClosure p))} (hz : ∀ v ∈ N, RangeImageTopCondition d g (β v) (z v))
    (s) : RangeImageTopCondition d g (∑ v ∈ N, β v) (frobeniusLimit p N z s) := by
  obtain ⟨I, on, hI⟩ := powNotMemI fun v hvImpl => (hz v hvImpl).1
  have hz' := fun v hvImpl => iffSubmoduleSizeRangeImage.1 (hz v hvImpl)
  refine iffSubmoduleSizeRangeImage.2 ⟨⟨I, fun σ I' hσ disjointCen => ?_, hI⟩,
    precInProof (submoduleSize_3 _) (fun v hvImpl => (hz' v hvImpl).2.1) s, fun σ hσ => ?_⟩
  · rw [actGt_5]
    exact rangeConditionOnePointEq p _ _ _ _ fun v hvImpl => on v hvImpl σ I' hσ disjointCen
  ·
    have out := partInductionOnGt (s := s) evalIffSmul_3 (fun v hvImpl => zMembership_5 (on v hvImpl) hI g)
      (fun v => sumGt submoduleSubfieldZMod_4 g (β v)) (sumGt_3 submoduleSubfieldZMod_4 g N β)
    rw [← out, actGt_5]
    exact rangeConditionOnePointEq p _ _ _ _ fun v hvImpl => (hz' v hvImpl).2.2 σ hσ

variable {D : PrimeDigitModel W} {η l : ℝ} (h : ResidueGeometry.IsAdmissibleWindow p η l) {G : PrimePowerFiltrationRule W j} (hG : IsGoodRule D η l j G)
include h hG

theorem sumMembership_9 {N : Finset (OnePoint (PrimeFieldClosure p))} (hz : ∀ v ∈ N, AtTopMatrixCondition G g (β v) (z v)) (s) :
    AtTopMatrixCondition G g (∑ v ∈ N, β v) (frobeniusLimit p N z s) := by
  filter_upwards [(eventually_all_finset N).2 hz, subgroupSubsetRange g (∑ v ∈ N, β v)] with d a b
  have prec := sumMembership_26 (fun v hvImpl => (a v hvImpl).1) s
  refine ⟨prec, le_antisymm (matrixBound_32 h hG b.1 b.2 prec) ?_⟩
  rw [matrixIdentity_204 h hG b.1, ← Finset.sum_congr rfl fun v hvImpl => (a v hvImpl).2]
  simpa only [matrixIdentity (coordBoxSum G d)] using matrixBound_6 p N z s (coordBoxSum G d)

theorem memMapOfMemGt (O : LiftingModel D η l G) {C : Finset (OnePoint (ZMod p))}
    (hz : ∀ v ∈ C.map (onePointEmbedding p), AtTopMatrixCondition G g (β v) (z v)) (s : OnePoint (ZMod p)) :
    O.embed (frobeniusLimit p (C.map (onePointEmbedding p)) z (onePointEmbedding p s)) =
      frobeniusLimit p (C.map (onePointEmbedding p)) (fun v => O.embed (z v)) (onePointEmbedding p s) := by
  rw [memMapLeftInverseInvFunGt, memMapLeftInverseInvFunGt]
  exact labEqCard h hG O.T C (β := fun v => β (onePointEmbedding p v))
    (fun v hvImpl => hz _ (Finset.mem_map_of_mem _ hvImpl)) s

theorem cardMapLeOfEqGt (O : LiftingModel D η l G) {C : Finset (OnePoint (ZMod p))} (h3 : 3 ≤ C.card)
    (hz : ∀ v ∈ C.map (onePointEmbedding p), AtTopMatrixCondition G g (β v) (z v)) {s} (hs : s ∉ C.map (onePointEmbedding p)) :
    O.embed (frobeniusLimit p (C.map (onePointEmbedding p)) z s) = frobeniusLimit p (C.map (onePointEmbedding p)) (fun v => O.embed (z v)) s := by
  refine distCardLeAntisymmGt p _ z O.T.embed (by rwa [Finset.card_map]) hs (le_of_eq ?_)
  have quotientCarrier := memMapOfMemGt h hG O hz OnePoint.infty
  rw [sqEqSqValueNonnegEq p _ _ s (onePointEmbedding p OnePoint.infty), ← quotientCarrier, O.T.embed.matrixIdentityEq_3,
    sqEqSqValueNonnegEq p _ _ (onePointEmbedding p OnePoint.infty) s]

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.PrimePowerModules.InftyIsDenseTheory
