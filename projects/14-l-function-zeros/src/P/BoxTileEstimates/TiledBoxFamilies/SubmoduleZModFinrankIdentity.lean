module
public import P.BoxTileEstimates.TiledBoxFamilies.TilesLeOne

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.BoxDepthTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates

variable {Pl rInProof_4 σ : Type} [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)

theorem kerToFun {G K : Type} [AddCommGroup G] [AddCommGroup K] [Fintype G] [Fintype K]
    (φ : G →+ K) (hφ : Function.Surjective φ) : SubmoduleCondition_3 φ := by
  intro c
  obtain ⟨a₀, rfl⟩ := hφ c
  have e1 : {a // φ a = φ a₀} ≃ φ.ker :=
    { toFun := fun a => ⟨a.1 - a₀, by simp [AddMonoidHom.mem_ker, a.2]⟩
      invFun := fun k => ⟨k.1 + a₀, by
        have hk : φ k.1 = 0 := k.2
        simp [hk]⟩
      left_inv := fun a => by simp
      right_inv := fun k => by simp }
  have e2 := (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ).toEquiv
  rw [Nat.card_congr e1, ← Nat.card_eq_fintype_card (α := K), ← Nat.card_congr e2, mul_comm,
    ← AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup, Nat.card_eq_fintype_card]

theorem surjectiveGt (π : Pl) {Q : σ → ℕ} :
    Function.Surjective fun (x : Box Q) (i : Fin 2) => x (inlInProof_15 e π i) := by
  classical
  intro y
  let p : σ → Prop := fun α => α ∈ Set.range (inlInProof_15 e π)
  let g : ∀ a : Subtype p, ZMod (Q a) :=
    Equiv.piCongrLeft (fun b : Subtype p => ZMod (Q b)) (Equiv.ofInjective _ (injectiveInl_3 e π)) y
  refine ⟨(Equiv.piEquivPiSubtypeProd p (fun α => ZMod (Q α))).symm (g, 0), ?_⟩
  funext i
  have hi : p (inlInProof_15 e π i) := ⟨i, rfl⟩
  simp only [Equiv.piEquivPiSubtypeProd_symm_apply, dif_pos hi, g]
  exact Equiv.piCongrLeft_apply_apply (fun b : Subtype p => ZMod (Q b))
    (Equiv.ofInjective _ (injectiveInl_3 e π)) y i

theorem submoduleZModFinrankIdentity {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)] {B' : MixedSampleSpace → Box Q} {Z : MixedSampleSpace → Box N}
    (h : IsUniformLocal (pairVariables B' Z)) (π : Pl) :
    IsUniformLocal (pairVariables (fun o i => B' o (inlInProof_15 e π i)) (fun o i => Z o (inlInProof_15 e π i))) := by
  let φ : Box Q × Box N →+ (∀ i : Fin 2, ZMod (Q (inlInProof_15 e π i))) × (∀ i : Fin 2, ZMod (N (inlInProof_15 e π i))) :=
    { toFun := fun x => (fun i => x.1 (inlInProof_15 e π i), fun i => x.2 (inlInProof_15 e π i))
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hφ : Function.Surjective φ := fun y => by
    obtain ⟨a, ha⟩ := surjectiveGt e π (Q := Q) y.1
    obtain ⟨b, hb⟩ := surjectiveGt e π (Q := N) y.2
    exact ⟨(a, b), Prod.ext ha hb⟩
  exact FamilyOperations.comapGt (kerToFun φ hφ) _ h

end ArtinLSeries.BoxTileEstimates.BoxDepthTheory
