module
public import P.EffectiveFunctionFields.PlaceDeterminants.BoundConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.PlaceDeterminants
open Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.EffectiveLogDerivatives.EtaleCoordinates

private def etaleCoordinates_13 (X : EtaleCoordinates) : EtaleCoordinates.EtaleCoordinatesCoordConstPrimesData X X where
  j := RingHom.id X.K
  e := Function.Embedding.refl _
  coord _ := rfl
  const _ hx := hx
  size _ _ hx := hx
  val _ hx := ⟨hx, rfl⟩

private theorem valueEqZero_314 {K ι : Type} [Field K] [CharZero K] {S : Set K}
    {v : ι → Derivation ℚ K K} (hvImpl : ∀ a, ∀ x ∈ S, v a x = 0) {u : Derivation ℚ K K}
    (hu : u ∈ Submodule.span K (Set.range v)) : ∀ x ∈ S, u x = 0 := by
  intro x hx
  induction hu using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, rfl⟩ := hy
    exact hvImpl a x hx
  | zero => exact Derivation.zero_apply x
  | add y z _ _ hy hz => rw [Derivation.add_apply, hy, hz, add_zero]
  | smul c y _ hy => rw [Derivation.smul_apply, hy, smul_zero]

private theorem etaleCoordinates_14 (X : EtaleCoordinates) (g r : ℕ) (v : Fin r → Derivation ℚ X.K X.K)
    (hvImpl : X.LinearIndependentCondition g v) : SubmoduleSpanCondition_24 (etaleCoordinates_13 X) v v := by
  intro u
  constructor
  · intro hu
    refine ⟨valueEqZero_314 (S := (X.κ : Set X.K)) hvImpl.1 hu, ?_⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun X.K).1 hu
    exact ⟨c, fun x => by simp [etaleCoordinates_13]⟩
  · rintro ⟨-, c, hc⟩
    have hu : u = ∑ a, c a • v a := by
      ext x
      have hx := hc x
      simp only [etaleCoordinates_13, RingHom.id_apply] at hx
      simp [hx]
    rw [hu]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

theorem etaleCoordinatesLeRfl : DerivationConditionLiftCondition := by
  intro G matrixEqFinitePlace X E Φ Φ' r g v J hX hΦ latticeInProof_18 hsub hvImpl
  exact matrixEqFinitePlace X X (etaleCoordinates_13 X) E Φ Φ' r r g g v v J le_rfl hX hX hΦ latticeInProof_18
    (fun f hf => hsub hf) hvImpl hvImpl (etaleCoordinates_14 X g r v hvImpl)

end Arithmetic.V.EffectiveLogDerivatives.PlaceDeterminants
