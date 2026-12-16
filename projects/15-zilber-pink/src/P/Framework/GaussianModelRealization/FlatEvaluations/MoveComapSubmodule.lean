module

public import P.Framework.GaussianModelRealization.FlatEvaluations.MatrixGeneralLinearGroup
import P.Framework.GaussianModelRealization.FlatEvaluations.EqvEvalIff
import P.Framework.GaussianModelRealization.PartitionPaths.ElimInr

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ImageUnivEquivFactorsThroughTheory

variable {I : Finset BinaryIndex} {j : ℕ} {g : Equiv.Perm (SampleSpace BinaryIndex)}

theorem singleIdentityIdentity_10 (x : PartitionPath BinaryIndex) : singleIdentity_5 (x.move g) = singleIdentity_5 x := by
  have hi : Function.Injective (SamplePartition.move g) := (ElimCondition.elimInr_8 g).injective
  have h : RenamingCondition_2 (x.move g) = RenamingCondition_2 x := funext fun E => by
    simp only [RenamingCondition_2, PartitionPath.move, hi.eq_iff]
  unfold singleIdentity_5; rw [h]

private theorem univIdentity_22 {A B : Type} [Fintype A] [DecidableEq B] {f f' : A → B}
    (h : ∀ a a', f a = f a' ↔ f' a = f' a') : #(univ.image f) = #(univ.image f') := by
  have key : ∀ {f f' : A → B}, (∀ a a', f a = f a' ↔ f' a = f' a') →
      #(univ.image f) ≤ #(univ.image f') := fun {f f'} h => by
    refine card_le_card_of_surjOn (Function.extend f' f id) fun b hb => ?_
    obtain ⟨a, -, rfl⟩ := mem_image.1 (mem_coe.1 hb)
    exact ⟨f' a, by simp, Function.FactorsThrough.extend_apply (fun a a' e => (h a a').2 e) id a⟩
  exact (key h).antisymm (key fun a a' => (h a a').symm)

variable {e : UniformDyadicSample I j ≃ UniformDyadicSample I j}
  (he : ∀ (Y : SamplePartition BinaryIndex) ω ω', (e ω).lab (Y.move g) = (e ω').lab (Y.move g) ↔ ω.lab Y = ω'.lab Y)
include he

theorem moveIdentity_34 (Y : SamplePartition BinaryIndex) : logUniv_2 (Y.move g) I j = logUniv_2 Y I j := by
  have h : univ.image (UniformDyadicSample.lab (Y.move g) ∘ e) = univ.image (UniformDyadicSample.lab (Y.move g)) := by
    rw [← image_image, image_univ_equiv]
  rw [logUniv_2, logUniv_2, ← h]
  exact congrArg (fun n : ℕ => Real.log n) (univIdentity_22 (he Y))

theorem moveComapSubmodule (x : PartitionPath BinaryIndex) : ((cMFieldProperties_2 I j (x.move g)).comapSubmodule e).Eqv (cMFieldProperties_2 I j x) := by
  have hw : ioiLogUniv (x.move g) I j = ioiLogUniv x I j := by simp only [ioiLogUniv, PartitionPath.move, moveIdentity_34 he]
  have hb := singleIdentityIdentity_10 (g := g) x
  have d₁ := (FlatRecTheory.recGt_2 I j (x.move g) (singleIdentity_5 (x.move g))).comapSubmodule e
  have d₂ := FlatRecTheory.recGt_2 I j x (singleIdentity_5 x)
  refine ⟨FlatRecTheory.zXCondition_3 d₁ d₂ (fun l => ?_) (fun l β β' h => ?_) (neg_le_neg hw.ge),
    FlatRecTheory.zXCondition_3 d₂ d₁ (fun l => ?_) (fun l β β' h => ?_) (neg_le_neg hw.le)⟩
  all_goals rcases l with _ | u
  exacts [.inl rfl, .inr ⟨some ⟨u, hb ▸ u.2⟩, rfl⟩, congrArg e (h none rfl),
    (he (x u) β β').2 (h (some ⟨u, hb ▸ u.2⟩) rfl), .inl rfl, .inr ⟨some ⟨u, hb.symm ▸ u.2⟩, rfl⟩,
    e.injective (h none rfl), (he (x u) β β').1 (h (some ⟨u, hb.symm ▸ u.2⟩) rfl)]

end ArithmeticProofFramework.FlatRealization.ImageUnivEquivFactorsThroughTheory
