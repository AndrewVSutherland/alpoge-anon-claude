module
public import P.FaltingsHeightBounds.GaussValuationExtensions.ArithmeticAbelianHeightsCondition
public import P.FaltingsHeightBounds.ThetaAffineCharts.LamMemO
public import P.FaltingsHeightBounds.GaussValuationResidues.ToOverSpec

noncomputable section
namespace Arithmetic.AbelianHeights.Dual
open NumberField Module Neron
open scoped TensorProduct

namespace EquivFinsuppOfBasisLeftLinearTheory

theorem injectiveTensorProduct_2 {K L E E' : Type} [Field K] [Field L] [Field E] [Field E'] [Algebra K L]
    [Algebra K E] [Algebra L E'] [Algebra K E'] [Algebra E E'] [IsScalarTower K L E'] [IsScalarTower K E E']
    (hli : ∀ (n : ℕ) (x : Fin n → E), LinearIndependent K x → LinearIndependent L (algebraMap E E' ∘ x)) :
    Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom K E E')
      (IsScalarTower.toAlgHom K L E')) := by
  classical
  set cardFactorial_2 := Module.Basis.ofVectorSpace K E
  have hind : LinearIndependent L (algebraMap E E' ∘ cardFactorial_2) := by
    rw [linearIndependent_iff_finset_linearIndependent]
    intro s
    have := hli s.card (cardFactorial_2 ∘ Subtype.val ∘ s.equivFin.symm)
      ((cardFactorial_2.linearIndependent.comp _ Subtype.val_injective).comp _ s.equivFin.symm.injective)
    exact (linearIndependent_equiv s.equivFin.symm).mp this
  set eq := TensorProduct.equivFinsuppOfBasisLeft (N := L) cardFactorial_2
  have hsingle : ∀ i (n : L), eq.symm (Finsupp.single i n) = cardFactorial_2 i ⊗ₜ n := by
    intro i n
    rw [LinearEquiv.symm_apply_eq]
    simp [eq]
  have key : ∀ f, Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom K E E')
      (IsScalarTower.toAlgHom K L E') (eq.symm f) = Finsupp.linearCombination L (algebraMap E E' ∘ cardFactorial_2) f := by
    intro f
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, map_add, hf, hg, map_add]
    | single i n =>
      rw [hsingle, Algebra.TensorProduct.productMap_apply_tmul, Finsupp.linearCombination_single,
        Algebra.smul_def, mul_comm]
      rfl
  intro x y h
  apply eq.injective
  apply hind
  rw [← key, ← key, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, h]

theorem finrankEqG {K L E E' : Type} [Field K] [Field L] [CharZero L] [Field E] [Field E']
    [Algebra K E] [Algebra L E'] [Algebra E E'] {a : K →+* L}
    (hc : IsCompositum a (algebraMap K E) (algebraMap L E') (algebraMap E E')) {g : ℕ} (x : Fin g → E)
    (hx : IsTranscendenceBasis K x) : finrank E' Ω[E'⁄L] = g := by
  letI : Algebra K L := a.toAlgebra
  letI : Algebra K E' := ((algebraMap L E').comp a).toAlgebra
  haveI : IsScalarTower K L E' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower K E E' := IsScalarTower.of_algebraMap_eq fun r => (RingHom.congr_fun hc.1 r).symm
  have e₁ : (algebraMap K E).toAlgebra = ‹Algebra K E› := Algebra.algebra_ext _ _ fun _ => rfl
  have e₂ : (algebraMap L E').toAlgebra = ‹Algebra L E'› := Algebra.algebra_ext _ _ fun _ => rfl
  have hli := hc.2.1
  rw [e₁, e₂] at hli
  have htop : IntermediateField.adjoin L (Set.range (algebraMap E E')) = ⊤ := by
    have hle : Subfield.closure (Set.range (algebraMap L E') ∪ Set.range (algebraMap E E')) ≤
        (IntermediateField.adjoin L (Set.range (algebraMap E E'))).toSubfield :=
      Subfield.closure_le.mpr (Set.union_subset (by rintro _ ⟨l, rfl⟩; exact IntermediateField.algebraMap_mem _ l)
        (IntermediateField.subset_adjoin L _))
    rw [hc.2.2] at hle
    exact eq_top_iff.mpr fun y _ => hle (Subfield.mem_top y)
  have hT := MatrixPrimesCondition.isTranscendenceBasisGtAlgebraMap x hx (injectiveTensorProduct_2 hli) htop
  obtain ⟨B, -⟩ := MatrixPrimesCondition.kaehlerDifferentialIdentity _ hT.1
    (IntermediateField.isAlgebraic_adjoin_iff_top.mpr hT.isAlgebraic)
  rw [finrank_eq_card_basis B, Fintype.card_fin]

end EquivFinsuppOfBasisLeftLinearTheory

public theorem ackGtHaveI_2 : ArithmeticAbelianHeightsCondition_212 := by
  intro ackGt hLog C hS
  refine ⟨fun n K _ A S hAddIdentity_10 m hm => ?_, fun n K _ A S hAddIdentity_10 m hm => ?_⟩
  · obtain ⟨L₁, _, _, a, H⟩ := hS n K A S hAddIdentity_10 m hm
    refine ⟨L₁, _, ‹_›, a, fun L' _ _ b A' _ hc 𝒩 subringInProof_503 => ?_⟩
    haveI : IsLocalization (⊥ : Submonoid (𝓞 L')) (𝓞 L') := IsLocalization.self bot_le
    have hg := EquivFinsuppOfBasisLeftLinearTheory.finrankEqG hc _ m.isTranscendenceBasis
    rw [ackGt L' (𝓞 L') ⊥ A' 𝒩 subringInProof_503 _ hg]
    exact H L' A'.functionField b hc
  · exact hLog _ _ _ m _ (fun x hx => toOverSpec K A x hx.isIntegral) hm (hS n K A S hAddIdentity_10 m hm)

end Arithmetic.AbelianHeights.Dual
