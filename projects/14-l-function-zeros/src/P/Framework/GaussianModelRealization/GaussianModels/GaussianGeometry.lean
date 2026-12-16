module
public import P.Framework.GaussianModelRealization.GaussianModels.BinaryGaussianModel
public import P.GaloisGaussianGeometry.PartitionConditions.FoundationsLemmas
public import P.Framework.GaussianModelRealization.GaussianModels.Closed
public import P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas
public import P.Framework.GaussianModelRealization.PartitionPaths.AIdentity
import P.Framework.GaussianModels.StepRankIntegrals.TendstoFstNormal
import P.Framework.GaussianModelRealization.PartitionPaths.DisjointEqMove
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.SubmoduleSystems.FiniteMassSystems.LowStepFtopData

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false
universe u

structure GaussianGeometry (K : Type) [Field K] where
  M : FiniteMassSubmoduleSystem.{0} K
  mass : M.mass = 1
  F : PartitionPath MixedAlphabetIndex → M.F
  act : SubmoduleSystem.Action (renamingGroup MixedAlphabetIndex) M.toSubmoduleSystem
  rank_act : ∀ g ι [Fintype ι] (S : M.Sub ι), FiniteMassSubmoduleSystem.rank (M := M) ((act.hom g).app ι S) = FiniteMassSubmoduleSystem.rank S
  act_step_eq_step_move : ∀ (g : renamingGroup MixedAlphabetIndex) (x : PartitionPath MixedAlphabetIndex) a, x.IsFinitelySupportedFiltration → (act.hom g).app Unit ((F x).step a) = (F (x.move g.1)).step a
  chain : HasGaussianChainLaw PartitionPath.IsFinitelySupportedFiltration F
  normal : ∀ x x' : PartitionPath MixedAlphabetIndex, x.IsFinitelySupportedFiltration → x'.IsFinitelySupportedFiltration → ∃ p q r, ∀ a b,
    FiniteMassSubmoduleSystem.rank (M := M) ((F x).step a ⊓ (F x').step b) = bivariateGaussianTail p q r a b
  scale : ∀ (ξ : ℝ≥0) (x : PartitionPath MixedAlphabetIndex), ξ ≠ 0 → x.IsFinitelySupportedFiltration → F (x.dilate ξ) = ξ • F x
  add : ∀ I I' (x x' : PartitionPath MixedAlphabetIndex), x.IsFiltrationOn I → x'.IsFiltrationOn I' → Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  lift : ∀ (ϱ : ℝ≥0) I (x : PartitionPath MixedAlphabetIndex), x.IsFiltrationOn I → F (x.lift ϱ I) = (ϱ • F (PartitionPath.F (coordinatePartition I))) ⊞₂ F x
  dist_lift : ∀ (ϱ : ℝ≥0) I (x x' : PartitionPath MixedAlphabetIndex), x.IsFiltrationOn I → x'.IsFiltrationOn I →
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x')
  power : ∀ {m} (c : BlockCopies m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K)
    (x : κ → Fin m → PartitionPath MixedAlphabetIndex) (a : κ → ℝ), (∀ i j, (x i j).IsFiltrationOn (c.I j)) →
    FiniteMassSubmoduleSystem.rank (M := M) (⨆ i, SubmoduleSystem.Sub.columnImage (fun r => v r i) ((F (c.pow (x i))).step (a i))) =
      FiniteMassSubmoduleSystem.rank (M := M) (⨆ i, SubmoduleSystem.Sub.columnImage (fun r => v r i)
        ((F (PartitionPath.listSum (List.ofFn (x i)))).step (a i)))

namespace GaussianGeometry
variable {K : Type} [Field K] (A : GaussianGeometry K)
def actFiltration (g : renamingGroup MixedAlphabetIndex) (y : A.M.F) : A.M.F := FiniteMassSubmoduleSystem.mapFiltration (A.act.hom g) (A.rank_act g Unit) y
theorem stepEqAct (g : renamingGroup MixedAlphabetIndex) (y : A.M.F) (a : ℝ) : (A.actFiltration g y).step a = (A.act.hom g).app Unit (y.step a) :=
  rfl
theorem nIdentity_2 (y : A.M.F) : A.actFiltration 1 y = y := L2Filtration.ext (funext fun _ => A.act.one Unit _)
theorem mulIdentity_18 (g h : renamingGroup MixedAlphabetIndex) (y : A.M.F) : A.actFiltration (g * h) y = A.actFiltration g (A.actFiltration h y) :=
  L2Filtration.ext (funext fun _ => A.act.mul g h Unit _)
instance : MulAction (renamingGroup MixedAlphabetIndex) A.M.F where
  smul := A.actFiltration
  one_smul := A.nIdentity_2
  mul_smul := A.mulIdentity_18
theorem arithmeticActionLeftMulMatrix (g : renamingGroup MixedAlphabetIndex) (y : A.M.F) : g • y = A.actFiltration g y := rfl
theorem isometryInProof_2 (g : renamingGroup MixedAlphabetIndex) : Isometry (A.actFiltration g) := FiniteMassSubmoduleSystem.isometryCone _ _
instance : IsIsometricSMul (renamingGroup MixedAlphabetIndex) A.M.F := ⟨A.isometryInProof_2⟩
theorem moveIdentity (g : renamingGroup MixedAlphabetIndex) {x : PartitionPath MixedAlphabetIndex} (h : x.IsFinitelySupportedFiltration) : A.actFiltration g (A.F x) = A.F (x.move g.1) :=
  L2Filtration.ext (funext fun a => A.act_step_eq_step_move g x a h)
theorem existsFilter (g : renamingGroup MixedAlphabetIndex) : A.actFiltration g 0 = 0 := FiniteMassSubmoduleSystem.coneEqZero _ _
theorem subgroupEquivNatAbsEq_2 (g : renamingGroup MixedAlphabetIndex) (y z : A.M.F) : A.actFiltration g (y ⊞₂ z) = A.actFiltration g y ⊞₂ A.actFiltration g z :=
  FiniteMassSubmoduleSystem.coneIdentity _ _ y z
theorem subgroupEquivNatAbsEq (g : renamingGroup MixedAlphabetIndex) (ξ : ℝ≥0) (y : A.M.F) : A.actFiltration g (ξ • y) = ξ • A.actFiltration g y :=
  FiniteMassSubmoduleSystem.coneIdentity_2 _ _ ξ y
theorem natAbsIdentity_3 (g : renamingGroup MixedAlphabetIndex) (y : A.M.F) (c : ℝ) : A.actFiltration g (y.shift c) = (A.actFiltration g y).shift c :=
  L2Filtration.ext rfl
theorem subgroupEquivMatrixEq (g : renamingGroup MixedAlphabetIndex) (y : A.M.F) : (A.actFiltration g y).firstMoment = y.firstMoment := by
  unfold actFiltration FiniteMassSubmoduleSystem.mapFiltration; exact L2Filtration.measurableSndEq _ _ _ y
theorem matrixIdentity_34 (g : renamingGroup MixedAlphabetIndex) (y z : A.M.F) : conePairing (A.actFiltration g y) (A.actFiltration g z) = conePairing y z :=
  FiniteMassSubmoduleSystem.matrixIdentity_43 _ _ y z
def stepSubspaces : Set (A.M.Sub Unit) := {U | ∃ x a, PartitionPath.IsFinitelySupportedFiltration x ∧ U = (A.F x).step a}
def IsStepGenerated {ι : Type} [Fintype ι] (S : A.M.Sub ι) : Prop := SubmoduleSystem.GeneratedBy A.stepSubspaces ι S
theorem valueEqZero_25 : A.F PartitionPath.zero = 0 := (HasGaussianChainLaw.algebraMapMapRingHom A.mass aevalIffImpMap A.chain).1
theorem subMembership_2 : ⊤ ∈ A.stepSubspaces :=
  ⟨_, 0, ⟨∅, PartitionPath.aevalIff_6⟩, by simp [A.valueEqZero_25, L2Filtration.stepEqBot]⟩
theorem subMembership_3 : ⊥ ∈ A.stepSubspaces :=
  ⟨_, 1, ⟨∅, PartitionPath.aevalIff_6⟩, by simp [A.valueEqZero_25, L2Filtration.stepEqBot]⟩
private theorem submoduleSystemApp_2 {𝒰 𝒰' : Set (A.M.Sub Unit)} (φ : A.M.toSubmoduleSystem.Hom A.M.toSubmoduleSystem)
    (h : ∀ U ∈ 𝒰, φ.app Unit U ∈ 𝒰')
    {ι : Type} [Fintype ι] {S : A.M.Sub ι} (hS : SubmoduleSystem.GeneratedBy 𝒰 ι S) : SubmoduleSystem.GeneratedBy 𝒰' ι (φ.app ι S) := by
  induction hS with
  | gen hU => exact .gen (h _ hU)
  | bot => rw [SubmoduleSystem.Hom.appEqBot]; exact .bot _
  | inf _ _ a b => rw [SubmoduleSystem.Hom.appIdentity]; exact a.inf b
  | sup _ _ a b => rw [SubmoduleSystem.Hom.appIdentity_3]; exact a.sup b
  | map t _ a => rw [SubmoduleSystem.Hom.app_map]; exact a.map t
  | comap t _ a => rw [SubmoduleSystem.Hom.app_comap]; exact a.comap t
theorem IsStepGenerated.arithmeticActionImpl {A : GaussianGeometry K} {ι : Type} [Fintype ι] {S : A.M.Sub ι} (h : A.IsStepGenerated S) (g : renamingGroup MixedAlphabetIndex) :
    A.IsStepGenerated ((A.act.hom g).app ι S) :=
  submoduleSystemApp_2 A (𝒰 := A.stepSubspaces) (𝒰' := A.stepSubspaces) _
    (fun _ ⟨x, a, hx, e⟩ => ⟨_, a, hx.move g.2, by rw [e]; exact A.act_step_eq_step_move g x a hx⟩) h
private abbrev SubmoduleSystemCondition (I : Finset MixedAlphabetIndex) {ι : Type} [Fintype ι] (S : A.M.Sub ι) : Prop :=
  SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration A.F I) ι S
private theorem SubmoduleSystemCondition.mono {A : GaussianGeometry K} {I J : Finset MixedAlphabetIndex} {ι : Type} [Fintype ι] {S : A.M.Sub ι}
    (h : A.SubmoduleSystemCondition I S) (le : I ⊆ J) : A.SubmoduleSystemCondition J S :=
  submoduleSystemApp_2 A (𝒰 := stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration A.F I) (𝒰' := stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration A.F J) (SubmoduleSystem.Hom.idImpl _)
     (fun _ ⟨x, a, hx, hxI, e⟩ => ⟨x, a, hx, hxI.elimConditionMonoFinite le, e⟩) h
private theorem IsStepGenerated.existsElimInrSubring {A : GaussianGeometry K} {ι : Type} [Fintype ι] {S : A.M.Sub ι} (h : A.IsStepGenerated S) :
    ∃ I, A.SubmoduleSystemCondition I S := by
  unfold IsStepGenerated at h
  induction h with
  | gen hU => obtain ⟨x, a, ⟨I, hI⟩, e⟩ := hU; exact ⟨I, .gen ⟨x, a, ⟨I, hI⟩, hI, e⟩⟩
  | bot => exact ⟨∅, .bot _⟩
  | inf _ _ a b =>
    obtain ⟨I, a⟩ := a; obtain ⟨J, b⟩ := b
    exact ⟨I ∪ J, SubmoduleSystem.GeneratedBy.inf (a.mono Finset.subset_union_left) (b.mono Finset.subset_union_right)⟩
  | sup _ _ a b =>
    obtain ⟨I, a⟩ := a; obtain ⟨J, b⟩ := b
    exact ⟨I ∪ J, SubmoduleSystem.GeneratedBy.sup (a.mono Finset.subset_union_left) (b.mono Finset.subset_union_right)⟩
  | map t _ a => obtain ⟨I, a⟩ := a; exact ⟨I, SubmoduleSystem.GeneratedBy.map t a⟩
  | comap t _ a => obtain ⟨I, a⟩ := a; exact ⟨I, SubmoduleSystem.GeneratedBy.comap t a⟩
theorem normIdentity {x : PartitionPath MixedAlphabetIndex} (h : x.IsFinitelySupportedFiltration) : (A.F x).firstMoment = 0 ∧ radius (A.F x) = x.norm :=
  ((HasGaussianChainLaw.algebraMapMapRingHom A.mass aevalIffImpMap A.chain).2.1 x h).imp_right And.left
theorem stepEqNorm {x : PartitionPath MixedAlphabetIndex} (h : x.IsFinitelySupportedFiltration) (b : ℝ) : FiniteMassSubmoduleSystem.rank ((A.F x).step b) = gaussianRealReal x.norm b :=
  ((HasGaussianChainLaw.algebraMapMapRingHom A.mass aevalIffImpMap A.chain).2.1 x h).2.2.1 b
theorem matrixIdentity_249 {I : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex} (h : PartitionPath.OnCommonChain I x x') :
    conePairing (A.F x) (A.F x') = PartitionPath.entropyProfilePairing I x x' :=
  ((HasGaussianChainLaw.algebraMapMapRingHom A.mass aevalIffImpMap A.chain).2.2 I x x' ⟨I, h.1⟩ ⟨I, h.2.1⟩ h).1
theorem matrixEqZero_14 {I I' : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex} (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I')
    (hd : Disjoint I I') : conePairing (A.F x) (A.F x') = 0 := by
  have e := congrArg (radius · ^ 2) (A.add I I' x x' h h' hd)
  simp only [powEqMatrix, (A.normIdentity ⟨_, h.add h' hd⟩).2, (A.normIdentity ⟨I, h⟩).2, (A.normIdentity ⟨I', h'⟩).2,
    PartitionPath.normIdentity_10 h h' hd] at e
  linarith
theorem valuationBound_30 (I : Finset MixedAlphabetIndex) : L2Filtration.IsOpposite (A.F (PartitionPath.F (coordinatePartition I))) (A.F (PartitionPath.negativeStep ⊤ I)) := by
  have e := A.lift 1 I _ (PartitionPath.submoduleCondition_2 le_top)
  rw [NNReal.coe_one, PartitionPath.submoduleConditionEqAevalIff, A.valueEqZero_25, one_smul] at e
  exact e.symm
theorem valuationBound_40 {I I' : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex} (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I')
    (hd : Disjoint I I') : L2Filtration.PairingsCancelOnSteps (A.F (PartitionPath.F (coordinatePartition I))) (A.F (PartitionPath.negativeStep ⊤ I)) (A.F (x.add x')) := by
  rw [(A.valuationBound_30 I).iffStepAddComm, A.add I I' x x' h h' hd]
  have c := h.liftValuationBound (ϱ := 0) (realInProof_38 := 0) le_rfl le_rfl
  rw [h.valuationEqZero] at c
  refine IdealIndRenameBindData.box (A.valuationBound_30 I) ?_ ?_
  · show conePairing _ _ + conePairing _ _ = 0
    rw [A.matrixIdentity_249 c.2.1, A.matrixIdentity_249 c.2.2, PartitionPath.valuationBoundIdentity_4 I x, PartitionPath.valuationBoundIdentity_4 I x,
      PartitionPath.valuationBoundIdentity_18 h, add_neg_cancel]
  · show conePairing _ _ + conePairing _ _ = 0
    rw [A.matrixEqZero_14 h' c.2.1.2.1 hd.symm, A.matrixEqZero_14 h' c.2.2.2.1 hd.symm, add_zero]
private theorem distEqSub_5 {I : Finset MixedAlphabetIndex} {Y Y' : SamplePartition MixedAlphabetIndex} (h : Y.IsSupportedOn I) (le : Y ≤ Y') :
    dist (A.F (PartitionPath.F Y)) (A.F (PartitionPath.F Y')) ^ 2 = partitionEntropy I Y - partitionEntropy I Y' := by
  have c := PartitionPath.valuationBoundIdentity_5 h le
  have c₁ := PartitionPath.valuationBoundIdentity_5 h le_rfl
  have c₂ := PartitionPath.valuationBoundIdentity_5 (h.trans le) le_rfl
  rw [integrableOnEqIoi, ← matrixEqPow, ← matrixEqPow, A.matrixIdentity_249 c.1, A.matrixIdentity_249 c₁.1, A.matrixIdentity_249 c₂.1, c.2, c₁.2, c₂.2]
  ring
private theorem matrixEqZero_84 {I : Finset MixedAlphabetIndex} {Y Y' : SamplePartition MixedAlphabetIndex} (h : Y.IsSupportedOn I) (h' : Y'.IsSupportedOn I)
    (e : partitionEntropy I (Y ⊓ Y') = partitionEntropy I Y + partitionEntropy I Y') : conePairing (A.F (PartitionPath.F Y)) (A.F (PartitionPath.F Y')) = 0 := by
  obtain ⟨k, I', hd, e, on⟩ := KerMkEqBijectiveOfFiniteTheory.disjointEqMove_2 h h' e
  rw [← A.matrixIdentity_34 k, A.moveIdentity k ⟨I, PartitionPath.zeroLeOneMove h⟩, A.moveIdentity k ⟨I, PartitionPath.zeroLeOneMove h'⟩, PartitionPath.moveIdentity_6, PartitionPath.moveIdentity_6, e]
  exact A.matrixEqZero_14 (PartitionPath.zeroLeOneMove h) (PartitionPath.zeroLeOneMove on) hd
theorem distLeReal {I : Finset MixedAlphabetIndex} {Y Y' : SamplePartition MixedAlphabetIndex} (h : Y.IsSupportedOn I) (h' : Y'.IsSupportedOn I) :
    dist (A.F (PartitionPath.F Y)) (A.F (PartitionPath.F Y')) ≤
      √(partitionEntropy I (Y ⊓ Y') - partitionEntropy I Y') + √(partitionEntropy I (Y ⊓ Y') - partitionEntropy I Y) := by
  have hZImpl : (Y ⊓ Y').IsSupportedOn I := le_inf h h'
  calc _ ≤ dist (A.F (PartitionPath.F (Y ⊓ Y'))) (A.F (PartitionPath.F Y)) +
        dist (A.F (PartitionPath.F (Y ⊓ Y'))) (A.F (PartitionPath.F Y')) := dist_triangle_left _ _ _
    _ = _ := by
      rw [← A.distEqSub_5 hZImpl inf_le_left, ← A.distEqSub_5 hZImpl inf_le_right, Real.sqrt_sq dist_nonneg,
        Real.sqrt_sq dist_nonneg, add_comm]
theorem distEqMul_5 {I : Finset MixedAlphabetIndex} {Y Y' : SamplePartition MixedAlphabetIndex} (h : Y.IsSupportedOn I) (h' : Y'.IsSupportedOn I)
    (hc : Y ≤ Y' ∨ Y' ≤ Y ∨ partitionEntropy I (Y ⊓ Y') = partitionEntropy I Y + partitionEntropy I Y') :
    dist (A.F (PartitionPath.F Y)) (A.F (PartitionPath.F Y')) ^ 2 = 2 * partitionEntropy I (Y ⊓ Y') - partitionEntropy I Y - partitionEntropy I Y' := by
  rcases hc with le | le | e
  · rw [inf_eq_left.2 le, A.distEqSub_5 h le]; ring
  · rw [inf_eq_right.2 le, dist_comm, A.distEqSub_5 h' le]; ring
  · rw [integrableOnEqIoi, A.matrixEqZero_84 h h' e, e, (A.normIdentity ⟨I, PartitionPath.zeroLeOneMove h⟩).2,
      (A.normIdentity ⟨I, PartitionPath.zeroLeOneMove h'⟩).2, (PartitionPath.zeroLeOneMove h).normEqValuationBound,
      (PartitionPath.zeroLeOneMove h').normEqValuationBound, (PartitionPath.valuationBoundIdentity_5 h le_rfl).2, (PartitionPath.valuationBoundIdentity_5 h' le_rfl).2]
    ring
private theorem atTopIdentity (prod : IndependentRanksMultiply PartitionPath.IsFinitelySupportedFiltration A.F) {y : A.M.F} (fin : (Set.range y.step).Finite)
    (uniformMordellCountSharpEqRoot : ∀ a, A.IsStepGenerated (y.step a)) (mean : y.firstMoment = 0) : ∃ g, dist y (A.actFiltration g y) ^ 2 = 2 * radius y ^ 2 := by
  have : ∀ U : Set.range y.step, ∃ I, A.SubmoduleSystemCondition I U.1 := fun ⟨_, a, e⟩ => by subst e; exact (uniformMordellCountSharpEqRoot a).existsElimInrSubring
  choose J hJImpl using this
  have := fin.fintype
  obtain ⟨I', g, hd, -, h₁, h₂⟩ := KerMkEqBijectiveOfFiniteTheory.disjointEqMove (Finset.univ.sup J)
  have hy (a : ℝ) : A.SubmoduleSystemCondition (Finset.univ.sup J) (y.step a) :=
    (hJImpl ⟨_, a, rfl⟩).mono (Finset.le_sup (Finset.mem_univ _))
  have zero (I : Finset MixedAlphabetIndex) (a : ℝ) : A.SubmoduleSystemCondition I ((0 : A.M.F).step a) := by
    rw [← A.valueEqZero_25]; exact .gen ⟨_, a, ⟨∅, PartitionPath.aevalIff_6⟩, PartitionPath.aevalIff_6, rfl⟩
  have hz' (a : ℝ) : A.SubmoduleSystemCondition I' ((A.actFiltration g y).step a) :=
    A.submoduleSystemApp_2 (𝒰 := stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration A.F (Finset.univ.sup J)) (𝒰' := stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration A.F I') (A.act.hom g)
      (fun _ ⟨x, b, hx, hxI, e⟩ => ⟨_, b, hx.move g.2, hxI.move h₁ h₂,
      by rw [e]; exact A.act_step_eq_step_move g x b hx⟩) (hy a)
  have := FiniteMassSubmoduleSystem.Indep.distIdentity_29 (z := 0) (y' := 0) (IndependentRanksMultiply.pEqZero prod hd) (SubmoduleSystem.submoduleSystemGt _)
    (SubmoduleSystem.submoduleSystemGt _) A.mass hy (zero _) (zero _) hz' (by rw [mean, L2Filtration.valueEqZero_6])
  rw [boxEqTop, xIdentity] at this
  refine ⟨g, this.trans ?_⟩
  have e : dist 0 (A.actFiltration g y) = radius y := by rw [dist_comm, ← A.existsFilter g]; exact (A.isometryInProof_2 g).dist_eq y 0
  rw [e]; show radius y ^ 2 + radius y ^ 2 = _; ring
theorem valueEqZero_97 (prod : IndependentRanksMultiply PartitionPath.IsFinitelySupportedFiltration A.F)
    (dense : ∀ S : A.M.Sub Unit, ∀ ε > 0, ∃ S', A.IsStepGenerated S' ∧ RealValuedLattice.rankDistance S S' < ε)
    (y : A.M.F) (h : ∀ g : renamingGroup MixedAlphabetIndex, A.actFiltration g y = y) : y.shiftByNegFirstMoment = 0 := by
  have hm : ArithmeticProofFramework.totalRank (A.M.Sub Unit) = 1 := A.mass
  have fix (g : renamingGroup MixedAlphabetIndex) : A.actFiltration g y.shiftByNegFirstMoment = y.shiftByNegFirstMoment := by
    show A.actFiltration g (y.shift _) = y.shift _; rw [natAbsIdentity_3, h]
  have D := L2Filtration.denseMembership (𝒟 := {S | A.IsStepGenerated S}) (.gen A.subMembership_2) (.bot _) (fun _ a _ b => a.sup b) dense
  have key (ε : ℝ) (hε : 0 < ε) : radius y.shiftByNegFirstMoment < 3 * ε := by
    obtain ⟨z, hz, fin, uniformMordellCountSharpEqRoot⟩ := Metric.dense_iff.1 D y ε hε
    obtain ⟨g, hg⟩ := A.atTopIdentity (y := z.shiftByNegFirstMoment) prod
      (fin.subset (Set.range_subset_iff.2 fun a => Set.mem_range_self _)) (fun a => uniformMordellCountSharpEqRoot _) (L2Filtration.valueEqZero_13 hm z)
    have d : dist z.shiftByNegFirstMoment y.shiftByNegFirstMoment < ε := (L2Filtration.distBound_2 hm z y).trans_lt hz
    have e := (A.isometryInProof_2 g).dist_eq y.shiftByNegFirstMoment z.shiftByNegFirstMoment
    rw [fix] at e
    have t := dist_triangle z.shiftByNegFirstMoment y.shiftByNegFirstMoment (A.actFiltration g z.shiftByNegFirstMoment)
    have t' := dist_triangle y.shiftByNegFirstMoment z.shiftByNegFirstMoment 0
    have n : radius z.shiftByNegFirstMoment ≤ 2 * dist z.shiftByNegFirstMoment y.shiftByNegFirstMoment := by
      nlinarith [dist_nonneg (x := z.shiftByNegFirstMoment) (y := A.actFiltration g z.shiftByNegFirstMoment), dist_comm y.shiftByNegFirstMoment z.shiftByNegFirstMoment,
        dist_nonneg (x := z.shiftByNegFirstMoment) (y := 0)]
    linarith [dist_comm y.shiftByNegFirstMoment z.shiftByNegFirstMoment, (show dist z.shiftByNegFirstMoment 0 = radius z.shiftByNegFirstMoment from rfl),
      (show dist y.shiftByNegFirstMoment 0 = radius y.shiftByNegFirstMoment from rfl)]
  refine iffDistEqZeroDistIdentity.1 (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) dist_nonneg)
  linarith [key (ε / 3) (by positivity)]
end GaussianGeometry

end ArithmeticProofFramework
