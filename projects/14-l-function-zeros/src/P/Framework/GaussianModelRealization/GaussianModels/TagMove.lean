module

public import P.Framework.GaussianModelRealization.GaussianModels.ValueNonneg
public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.Reindex
import P.Framework.GaussianModelRealization.GaussianModels.UnivInductionOnGt

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TagDensLeOneTheory
open SubmoduleSystem.Sub

def tagInProof_4 {C C' : Type} (f : C → C') : Tag C →o Tag C' :=
  ⟨Tag.map f, fun _ _ h => ⟨congrArg f h.1, h.2⟩⟩

theorem relIdentity_36 {r : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} (h : MatrixMoveTagData r) (ρ : PreorderSubMonotoneTagData r)
    {ι σ : Type} [Fintype ι] [Fintype σ] (v : Matrix σ ι ℚ) {x : ι → PartitionPath BinaryIndex}
    (hx : ∀ i, (x i).IsNonnegativeFiltration) (b : ι → ℝ) {g : Equiv.Perm (SampleSpace BinaryIndex)} (hg : IsRenaming g) :
    ρ.M.rel ((detNeZero_2 v fun i => subInProof_75 ρ ((x i).move g) 0 (b i)) ⊔ pow σ (ρ.K ⟨PartitionPath.zero, 0⟩))
        (pow σ (ρ.K ⟨PartitionPath.zero, 0⟩)) =
      ρ.M.rel ((detNeZero_2 v fun i => subInProof_75 ρ (x i) 0 (b i)) ⊔ pow σ (ρ.K ⟨PartitionPath.zero, 0⟩))
        (pow σ (ρ.K ⟨PartitionPath.zero, 0⟩)) := by
  let P := {y : PartitionPath BinaryIndex // y.IsNonnegativeFiltration}
  let f₁ : P → PartitionPath BinaryIndex := Subtype.val
  let f₂ : P → PartitionPath BinaryIndex := fun y => y.1.move g
  let ρ₂ := ρ.pull (tagInProof_4 f₂) (tagInProof_4 f₂)
  let z : Tag P := ⟨⟨PartitionPath.zero, (aevalIff_10 ∅).1⟩, 0⟩
  let γ : ι → ℝ → P := fun i y => ⟨aevalIffEvalIff (x i) y, unfoldExacts (hx i) y⟩
  have hc := PreorderSubMonotoneTagData.SubInfinitePlaceBasicTagCases.idealIdentity_5 (c := 1) (by
      intro _ _ _ _ b a m; rw [one_mul]
      exact h.move (Tag.map f₁ ∘ b) (Tag.map f₁ ∘ a) m g (fun k => (b k).c.2) (fun i => (a i).c.2)
        hg)
    (BotSupEqIntegrableOnExpMulIicTheory.univInductionOnGt v fun i =>
      PreorderSubMonotoneTagData.readGt (ρ.pull (tagInProof_4 f₁) (tagInProof_4 f₁)) ρ₂ z (γ i) 0 (b i)) (BotSupEqIntegrableOnExpMulIicTheory.basicEmptyGt z)
  have e₁ (i : ι) : ρ₂.aevalEqRange z (γ i) 0 (b i) = subInProof_75 ρ ((x i).move g) 0 (b i) :=
    congrArg₂ (fun t γ => ρ.aevalEqRange ⟨t, 0⟩ γ 0 (b i)) (aevalIffIdentity_2 g) (funext (moveIdentity_19 _ _ · |>.symm))
  have e₂ : ρ₂.K z = ρ.K ⟨PartitionPath.zero, 0⟩ := congrArg (fun t => ρ.K ⟨t, 0⟩) (aevalIffIdentity_2 g)
  simp only [ENNReal.coe_one, one_mul, e₁, e₂] at hc
  exact hc

end ArithmeticProofFramework.FlatRealization.TagDensLeOneTheory
