module

public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.ComapSubmodule
import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.InstCompleteSpaceSub

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.InfMonoPreorderTheory
open SubmoduleSystem SubmoduleSystem.Sub EMetricSpaceEqOfEdistEqZeroTheory PreorderSubMonotoneTagData
variable {C R : Type} [Preorder C] [Preorder R] {r r' : PreorderMatrixColTagData C R} {ρ : PreorderSubMonotoneTagData r}
  {ρ' : PreorderSubMonotoneTagData r'} {ι infinitePlaceInProof : Type} [Fintype ι] [Fintype infinitePlaceInProof] {b₀ : infinitePlaceInProof → R}

private def subInProof_145 (ρ : PreorderSubMonotoneTagData r) (ρ' : PreorderSubMonotoneTagData r') (b₀ : infinitePlaceInProof → R) (ι : Type) [Fintype ι] :
    Set (ρ.Sub ι × ρ'.Sub ι) := {p | SubMatrixLowRelEqCases ρ ρ' b₀ p.1 p.2}

private theorem closureMembership_6 {α α' β β' γ γ' : Type} [TopologicalSpace α] [TopologicalSpace α']
    [TopologicalSpace β] [TopologicalSpace β'] [TopologicalSpace γ] [TopologicalSpace γ']
    {s : Set (α × α')} {t : Set (β × β')} {u : Set (γ × γ')} {a a' b b'}
    (ha : (a, a') ∈ closure s) (hb : (b, b') ∈ closure t) (f : α → β → γ) (f' : α' → β' → γ')
    (hf : Continuous fun p : α × β => f p.1 p.2) (hf' : Continuous fun p : α' × β' => f' p.1 p.2)
    (h : ∀ p ∈ s, ∀ q ∈ t, (f p.1 q.1, f' p.2 q.2) ∈ u) : (f a b, f' a' b') ∈ closure u :=
  map_mem_closure₂ (f := fun p q => (f p.1 q.1, f' p.2 q.2))
    ((hf.comp (continuous_fst.fst.prodMk continuous_snd.fst)).prodMk
      (hf'.comp (continuous_fst.snd.prodMk continuous_snd.snd))) ha hb h

section ops
variable {M : CompleteMeasuredSubmoduleSystem.{0} ℚ} {κ : Type} [Fintype κ] (t : Matrix κ ι ℚ)
private theorem continuousGt_21 (L : M.toSubmoduleSystem.Sub κ) :
    Continuous fun p : M.toSubmoduleSystem.Sub ι × M.toSubmoduleSystem.Sub ι => p.1.map t ⊔ L :=
  continuousGt_6 (f := fun A (_ : M.toSubmoduleSystem.Sub ι) => A.map t ⊔ L) fun A A' _ _ =>
    ((M.relLeENNReal _ _ L).trans (M.relBound_5 t A A')).trans le_self_add
private theorem continuousGtComapSubmodule :
    Continuous fun p : M.toSubmoduleSystem.Sub ι × M.toSubmoduleSystem.Sub κ => p.1 ⊓ p.2.comap t :=
  continuousGt_6 (f := fun A B => A ⊓ B.comap t) fun A A' B B' =>
    (M.relBound_15 _ _ _ _).trans (add_le_add le_rfl (M.relBound_8 t B B'))
end ops

private theorem xMemAlgebraicIndependent {A : ρ.Sub ι} {A' : ρ'.Sub ι} (h : SubInfinitePlaceBasicTagCases ρ ρ' b₀ ι A A') :
    (A, A') ∈ closure (subInProof_145 ρ ρ' b₀ ι) := by
  induction h with
  | basic a b q p m => exact subset_closure (SubMatrixLowRelEqCases.mk (SubMatrixRelEqCases.mk a b q p) m)
  | sup _ _ hIhy ihBImpl =>
    exact closureMembership_6 hIhy ihBImpl (· ⊔ ·) (· ⊔ ·) EMetricSpaceEqOfEdistEqZeroTheory.continuousGt_9 EMetricSpaceEqOfEdistEqZeroTheory.continuousGt_9
      fun p hp q hq => SubMatrixLowRelEqCases.submoduleEqTop hp hq
  | inf _ _ hIhy ihBImpl =>
    exact closureMembership_6 hIhy ihBImpl (· ⊓ ·) (· ⊓ ·) EMetricSpaceEqOfEdistEqZeroTheory.continuousGt_10 EMetricSpaceEqOfEdistEqZeroTheory.continuousGt_10
      fun p hp q hq => SubMatrixLowRelEqCases.degreeOfLeN hp hq
  | @map _ κ _ _ t _ _ _ ih =>
    exact closureMembership_6 ih ih (fun X _ => X.map t ⊔ (ρ.low b₀).pow κ)
      (fun X _ => X.map t ⊔ (ρ'.low b₀).pow κ) (continuousGt_21 t _) (continuousGt_21 t _)
      fun p hp _ _ => SubMatrixLowRelEqCases.map (A := p.1) (A' := p.2) t hp
  | comap t _ _ hIhy ihBImpl =>
    exact closureMembership_6 hIhy ihBImpl (fun X Y => X ⊓ Y.comap t) (fun X Y => X ⊓ Y.comap t)
      (continuousGtComapSubmodule t) (continuousGtComapSubmodule t)
      fun p hp q hq => SubMatrixLowRelEqCases.comapSubmodule (A := p.1) (A' := p.2) (B := q.1) (B' := q.2) t hp hq
  | lim _ h₁ h₂ ih =>
    exact isClosed_closure.mem_of_tendsto
      ((EMetricSpaceEqOfEdistEqZeroTheory.filterIff.2 h₁).prodMk_nhds (EMetricSpaceEqOfEdistEqZeroTheory.filterIff.2 h₂)) (Eventually.of_forall ih)

theorem relIdentity_38 {c : ℝ≥0} (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R)
    (a : ι → C) (m : Matrix κ ι ℚ), r'.N b a m = c * r.N b a m) {A B : ρ.Sub ι} {A' B' : ρ'.Sub ι}
    (hA : SubInfinitePlaceBasicTagCases ρ ρ' b₀ ι A A') (hB : SubInfinitePlaceBasicTagCases ρ ρ' b₀ ι B B') :
    ρ'.M.rel A' B' = c * ρ.M.rel A B := by
  have key : closure (subInProof_145 ρ ρ' b₀ ι ×ˢ subInProof_145 ρ ρ' b₀ ι) ⊆
      {x | ρ'.M.rel x.1.2 x.2.2 = c * ρ.M.rel x.1.1 x.2.1} :=
    closure_minimal (fun x hx => SubMatrixLowRelEqCases.idealIdentity_5 hN hx.1 hx.2) (isClosed_eq
      (continuousGtRel.comp (continuous_fst.snd.prodMk continuous_snd.snd))
      ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
        (continuousGtRel.comp (continuous_fst.fst.prodMk continuous_snd.fst))))
  exact key (closure_prod_eq.symm.subset (Set.mk_mem_prod (xMemAlgebraicIndependent hA) (xMemAlgebraicIndependent hB)))

end ArithmeticProofFramework.FlatRealization.InfMonoPreorderTheory
