module
public import P.Framework.GaussianModelRealization.GaussianModels.GaussianGeometry

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

namespace L2Filtration
variable {L L' : Type*} [CompleteRankLattice L] [CompleteRankLattice L'] (f : L →o L') (hvImpl : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)

def StepCondition_9 (x y : L2Filtration L) : Prop := ∀ a b, val (f (x.step a) ⊓ f (y.step b)) = val (x.step a ⊓ y.step b)

variable {f}
theorem StepCondition_9.distIdentity_11 {x y : L2Filtration L} (h : StepCondition_9 f x y) :
    dist (mapRankPreserving f hvImpl ht x) (mapRankPreserving f hvImpl ht y) = dist x y := by
  have e : jointRankMeasure (mapRankPreserving f hvImpl ht x) (mapRankPreserving f hvImpl ht y) = jointRankMeasure x y :=
    measureIdentity _ _ fun a b => by
      rw [jointRankMeasure_Ici_prod_Ici]
      exact (h a b).symm
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by rw [L2Filtration.dist_sq_eq_integral_sq_sub, L2Filtration.dist_sq_eq_integral_sq_sub, e])

theorem StepCondition_9.distIdentityEq {x y : L2Filtration L} (h : StepCondition_9 f x y) :
    mapRankPreserving f hvImpl ht (x ⊞₂ y) = mapRankPreserving f hvImpl ht x ⊞₂ mapRankPreserving f hvImpl ht y :=
  lipschitzWithMatrixEq f hvImpl ht (h.distIdentity_11 hvImpl ht)

include hvImpl ht in
theorem StepCondition_9.stepCondition {x y : L2Filtration L} (h : StepCondition_9 f x y) (t : ℝ≥0) : StepCondition_9 f (t • x) y := by
  intro a b
  rcases eq_or_ne t 0 with rfl | t0
  · simp only [arithmeticActionLeftMulMatrix, zModEqCone, ↓reduceIte, constEqBot]
    split_ifs
    · rw [ht, top_inf_eq, top_inf_eq, hvImpl]
    · rw [botIdentity_2 f hvImpl, bot_inf_eq, bot_inf_eq, CompleteRankLattice.val_bot, CompleteRankLattice.val_bot]
  · rw [stepBoundInProof t0]
    exact h _ b
end L2Filtration

namespace GaussianGeometry
variable {K K' : Type} [Field K] [Field K'] (A : GaussianGeometry K)

structure SubSubgroupEquivTopPairData (N : FiniteMassSubmoduleSystem.{0} K') (f : A.M.Sub Unit →o N.Sub Unit) (b : FiniteMassSubmoduleSystem.ClosedAppSubAppData (renamingGroup MixedAlphabetIndex) N) : Prop where
  logLeNatAbs : ∀ S, FiniteMassSubmoduleSystem.rank (f S) = FiniteMassSubmoduleSystem.rank S
  top : f ⊤ = ⊤
  act : ∀ g S, (b.hom g).app Unit (f S) = f ((A.act.hom g).app Unit S)
  pair : ∀ x x' : PartitionPath MixedAlphabetIndex, x.IsFinitelySupportedFiltration → x'.IsFinitelySupportedFiltration → L2Filtration.StepCondition_9 f (A.F x) (A.F x')
  power : ∀ {m} (c : BlockCopies m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K')
    (x : κ → Fin m → PartitionPath MixedAlphabetIndex) (a : κ → ℝ), (∀ i j, (x i j).IsFiltrationOn (c.I j)) →
    FiniteMassSubmoduleSystem.rank (M := N) (⨆ i, SubmoduleSystem.Sub.columnImage (fun r => v r i) (f ((A.F (c.pow (x i))).step (a i)))) =
      FiniteMassSubmoduleSystem.rank (M := N) (⨆ i, SubmoduleSystem.Sub.columnImage (fun r => v r i)
        (f ((A.F (PartitionPath.listSum (List.ofFn (x i)))).step (a i))))

variable {A} {N : FiniteMassSubmoduleSystem.{0} K'} {f : A.M.Sub Unit →o N.Sub Unit} {b : FiniteMassSubmoduleSystem.ClosedAppSubAppData (renamingGroup MixedAlphabetIndex) N} (h : A.SubSubgroupEquivTopPairData N f b)

def SubSubgroupEquivTopPairData.cardIdentity : GaussianGeometry K' where
  M := N
  mass := by
    show FiniteMassSubmoduleSystem.rank (⊤ : N.Sub Unit) = 1
    rw [← h.top, h.logLeNatAbs]
    exact A.mass
  F x := L2Filtration.mapRankPreserving f h.logLeNatAbs h.top (A.F x)
  act := b.toAction
  rank_act := b.logLeNatAbs
  act_step_eq_step_move g x a hx := (h.act g _).trans (congrArg f (A.act_step_eq_step_move g x a hx))
  chain I x x' hx hx' hc p q r hp hq hr a a' :=
    (h.pair x x' hx hx' a a').trans (A.chain I x x' hx hx' hc p q r hp hq hr a a')
  normal x x' hx hx' :=
    let ⟨p, q, r, e⟩ := A.normal x x' hx hx'
    ⟨p, q, r, fun a b => (h.pair x x' hx hx' a b).trans (e a b)⟩
  scale ξ x hξ hx := by rw [A.scale ξ x hξ hx, L2Filtration.lipschitzWithMkOneEq]
  add I I' x x' hx hx' hd := by
    rw [A.add I I' x x' hx hx' hd]
    exact (h.pair x x' ⟨I, hx⟩ ⟨I', hx'⟩).distIdentityEq h.logLeNatAbs h.top
  lift ϱ I x hx := by
    have k := (h.pair _ x ⟨I, PartitionPath.zeroLeOneMove le_rfl⟩ ⟨I, hx⟩).stepCondition h.logLeNatAbs h.top ϱ
    rw [A.lift ϱ I x hx, k.distIdentityEq h.logLeNatAbs h.top, L2Filtration.lipschitzWithMkOneEq]
  dist_lift ϱ I x x' hx hx' :=
    ((h.pair _ _ ⟨I, hx.lift ϱ.2⟩ ⟨I, hx'.lift ϱ.2⟩).distIdentity_11 h.logLeNatAbs h.top).trans
      ((A.dist_lift ϱ I x x' hx hx').trans ((h.pair x x' ⟨I, hx⟩ ⟨I, hx'⟩).distIdentity_11 h.logLeNatAbs h.top).symm)
  power := h.power

end GaussianGeometry

end ArithmeticProofFramework
