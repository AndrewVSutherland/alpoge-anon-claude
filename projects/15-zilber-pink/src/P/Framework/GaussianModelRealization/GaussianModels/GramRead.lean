module

public import P.Framework.GaussianModelRealization.GaussianModels.AevalIff
import P.Framework.GaussianModelRealization.GaussianModels.TagMove
import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.MatrixIdentity
import P.Framework.GaussianModelRealization.GaussianModels.UnivInductionOnGt

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
open RadialMetricAction
variable {r : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)}

theorem aevalIff_10 (I : Finset BinaryIndex) : TagCondition I PartitionPath.zero := TagDensLeOneTheory.aevalIff_10 I

theorem TagCondition.aevalIffEvalIff {I : Finset BinaryIndex} {x : PartitionPath BinaryIndex} (h : TagCondition I x) (y : ℝ) : TagCondition I (aevalIffEvalIff x y) :=
  TagDensLeOneTheory.unfoldExacts_2 h y

theorem TagCondition.add {I I' : Finset BinaryIndex} {x x' : PartitionPath BinaryIndex} (h : TagCondition I x) (h' : TagCondition I' x') :
    TagCondition (I ∪ I') (x.add x') := TagDensLeOneTheory.negPosSubsetUnionLeft h h'

theorem TagCondition.mono {I J : Finset BinaryIndex} {x : PartitionPath BinaryIndex} (h : TagCondition I x) (hJImpl : I ⊆ J) : TagCondition J x :=
  TagDensLeOneTheory.elimConditionMonoFinite_2 h hJImpl

theorem TagCondition.move {I : Finset BinaryIndex} {x : PartitionPath BinaryIndex} (h : TagCondition I x) {g : Equiv.Perm (SampleSpace BinaryIndex)}
    (hg : Renaming g I) : TagCondition I (x.move g) := TagDensLeOneTheory.moveInProof_2 h hg

theorem aevalIffEqX (x : PartitionPath BinaryIndex) : x.add PartitionPath.zero = x ∧ PartitionPath.zero.add x = x :=
  TagDensLeOneTheory.aevalIffIdentity_7 x

theorem unfoldEvalIffEq (x x' : PartitionPath BinaryIndex) (y : ℝ) : aevalIffEvalIff (x.add x') y = (aevalIffEvalIff x y).add (aevalIffEvalIff x' y) :=
  TagDensLeOneTheory.unfoldEvalIffEq x x' y

theorem TagCondition.valueNonnegMatrix {I : Finset BinaryIndex} {x : PartitionPath BinaryIndex} (h : TagCondition I x) : PartitionPath.OnCommonChain I x x :=
  TagDensLeOneTheory.leTotalImp h.2

theorem valueNonneg_53 (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) : 0 ≤ PartitionPath.entropyProfilePairing I x x :=
  TagDensLeOneTheory.valueNonneg_53 I x

private theorem primrecGtEncode {J : Type} {x : J → PartitionPath BinaryIndex} : ∀ j, aevalIffEvalIff (x j) 0 = PartitionPath.zero :=
  fun _ => TagDensLeOneTheory.aevalIffIdentity_3 _

namespace MatrixMoveTagData
variable (h : MatrixMoveTagData r) (ρ : PreorderSubMonotoneTagData r)
include h

private theorem derivativeEqHahnSeries {I : Finset BinaryIndex} {x : PartitionPath BinaryIndex} (hx : TagCondition I x) :
    EuclideanSpaceInnerCondition r (fun _ : Bool => aevalIffEvalIff x) (fun _ => aevalIffEvalIff x) fun _ _ => PartitionPath.entropyProfilePairing I x x :=
  h.chain I (fun _ => x) (fun _ => hx.1) hx.valueNonnegMatrix

theorem leSupRightAevalIff : Nonempty (AevalIffStepReadTagData ρ) := by
  have h0 := derivativeEqHahnSeries h (aevalIff_10 ∅)
  obtain ⟨W⟩ := primeLeIcc ρ.M _ _ le_sup_right
    (by rw [TagDensLeOneTheory.relEqOne h0 primrecGtEncode primrecGtEncode ρ true]; simp)
  classical
  let F : PartitionPath BinaryIndex → W.N.F := fun x => if hx : x.IsNonnegativeFiltration then
    L2Filtration.ofIsL2Filtration _ (TagDensLeOneTheory.readGt_2 (derivativeEqHahnSeries h ⟨hx, hx.1.choose_spec⟩) primrecGtEncode primrecGtEncode W true) else 0
  exact ⟨⟨W, F, fun x hx b => by simp [F, hx]⟩⟩

variable {ρ} (m : AevalIffStepReadTagData ρ)

theorem eNNRealLeMetric : m.W.N.mass = 1 := TagDensLeOneTheory.subEqOne_3 (derivativeEqHahnSeries h (aevalIff_10 ∅)) primrecGtEncode primrecGtEncode m.W true

theorem moveEqStep {σ κ : Type} [Fintype σ] [Fintype κ] (v : Matrix σ κ ℤ) (x : κ → PartitionPath BinaryIndex)
    (a : κ → ℝ) (g : Equiv.Perm (SampleSpace BinaryIndex)) (hx : ∀ i, (x i).IsNonnegativeFiltration) (hg : IsRenaming g) :
    FiniteMassSubmoduleSystem.rank (columnSpan v fun i => (m.F ((x i).move g)).step (a i)) =
      FiniteMassSubmoduleSystem.rank (columnSpan v fun i => (m.F (x i)).step (a i)) := by
  have hc : ∀ i, ((x i).move g).IsNonnegativeFiltration := fun i => by
    obtain ⟨I, hI⟩ := (hx i).1
    obtain ⟨J, hJImpl⟩ := hg
    exact ((TagCondition.mono ⟨hx i, hI⟩ subset_union_left).move
      (ElimCondition.renamingInProof hJImpl subset_union_right)).1
  have read := fun y : κ → PartitionPath BinaryIndex => BotSupEqIntegrableOnExpMulIicTheory.readEqRel_2 m.W le_sup_right v
    (fun i => TagDensLeOneTheory.traceEqZero_2 ρ _ (aevalIffEvalIff (y i)) 0 (a i))
    (fun i => TagDensLeOneTheory.leRflZeroMulLe ρ _ (TagDensLeOneTheory.aevalIffIdentity_3 (y i)) 0 (a i))
  simp only [m.step _ (hc _), m.step _ (hx _)]
  rw [read, read, TagDensLeOneTheory.relIdentity_36 h ρ _ hx a hg]

theorem subEqSubmoduleSystem : HasGaussianChainLaw PartitionPath.IsNonnegativeFiltration m.F := by
  intro I x x' hx hx' hI p q s hp hq hs a b
  rw [m.step x hx, m.step x' hx']
  have hF := h.chain I (fun j => cond j x' x) (fun j => by cases j <;> assumption) hI
  exact TagDensLeOneTheory.readReadIdentity hF primrecGtEncode primrecGtEncode m.W (j := false) (j' := true) hp hq hs a b

theorem add' (I I' : Finset BinaryIndex) (x x' : PartitionPath BinaryIndex) (hx : x.IsNonnegativeFiltration) (hx' : x'.IsNonnegativeFiltration) (hI : x.IsFiltrationOn I)
    (hI' : x'.IsFiltrationOn I') (hd : Disjoint I I') : m.F (x.add x') = m.F x ⊞₂ m.F x' := by
  have hF := h.add I I' x x' ⟨hx, hI⟩ ⟨hx', hI'⟩ hd
  have hc : ∀ j, (![x, x', x.add x'] j).IsNonnegativeFiltration := by
    have := (TagCondition.add ⟨hx, hI⟩ ⟨hx', hI'⟩).1
    intro j; fin_cases j <;> assumption
  have g := fun j j' p q s hp hq hs => TagDensLeOneTheory.matrixIdentity_292 hF primrecGtEncode primrecGtEncode m.W (j := j) (j' := j')
    (p := p) (q := q) (s := s) hp hq hs (m.step _ (hc j)) (m.step _ (hc j'))
  have h0 := valueNonneg_53 I x
  have h1 := valueNonneg_53 I' x'
  have h2 := add_nonneg h0 h1
  set u := PartitionPath.entropyProfilePairing I x x
  set w := PartitionPath.entropyProfilePairing I' x' x'
  have matrixLog : conePairing (m.F x) (m.F x) = u := g 0 0 (√u) (√u) 0 (by simp [h0]) (by simp [h0]) (by simp [h0])
  have matrixInProof_43 : conePairing (m.F x') (m.F x') = w := g 1 1 (√w) (√w) 0 (by simp [h1]) (by simp [h1])
    (by simp [h1])
  have idealQuotient : conePairing (m.F x) (m.F x') = 0 := g 0 1 (√u) 0 (√w) (by simp [h0]) (by simp) (by simp [h1])
  have xz : conePairing (m.F x) (m.F (x.add x')) = u := g 0 2 (√u) (√u) (√w) (by simp [h0]) (by simp [h0])
    (by simp [h0, h1])
  have yz : conePairing (m.F x') (m.F (x.add x')) = w := g 1 2 (√w) (√w) (√u) (by simp [h1])
    (by simp [h1]) (by simp [h0, h1, add_comm])
  have zzImpl : conePairing (m.F (x.add x')) (m.F (x.add x')) = u + w := g 2 2 (√(u + w)) (√(u + w)) 0
    (by simp [h2]) (by simp [h2]) (by simp [h2])
  have hb : radius (m.F x ⊞₂ m.F x') ^ 2 = u + w := by
    rw [powEqMatrix, ← matrixEqPow, ← matrixEqPow, matrixLog, matrixInProof_43, idealQuotient]; ring
  refine wIdentity ((sq_le_sq₀ (valueNonneg _) (valueNonneg _)).1 ?_) ?_
  · rw [hb, ← matrixEqPow, zzImpl]
  · rw [hb, matrixIdentity _ (m.F x), matrixIdentity _ (m.F x'), xz, yz]

end MatrixMoveTagData
end ArithmeticProofFramework.FlatRealization
