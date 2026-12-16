module
public import P.FaltingsHeightBounds.GoodReduction.NumberFieldHeightOneSpectrum
public import P.FaltingsHeightBounds.GoodReduction.DepGt

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Neron.NumberFieldMvPolynomialCondition_4
open NumberField IsDedekindDomain

private theorem eventuallyInProof {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    {P : ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'], Prop}
    (h : ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'], P L' K') :
    Eventually L K P :=
  ⟨L, inferInstance, inferInstance, RingHom.id L, fun L' K' _ _ _ _ _ _ _ => h L' K'⟩

private theorem eventuallyGt {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    {ι : Type} (S : Finset ι)
    (Q : ι → ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'], Prop)
    (h : ∀ i ∈ S, Eventually L K (Q i)) :
    Eventually L K fun L' K' _ _ _ _ _ => ∀ i ∈ S, Q i L' K' := by
  classical
  induction S using Finset.induction_on with
  | empty => exact eventuallyInProof fun _ _ _ _ _ _ _ i hi => by simp at hi
  | @insert i S _ ih =>
    obtain ⟨L₁, _, _, a, hL⟩ :=
      (h i (Finset.mem_insert_self i S)).depGt (ih fun k hk => h k (Finset.mem_insert_of_mem hk))
    refine ⟨L₁, inferInstance, inferInstance, a, fun L' K' _ _ _ _ _ b hb k hk => ?_⟩
    obtain ⟨h₁, h₂⟩ := hL L' K' b hb
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact h₁
    · exact h₂ k hk

public theorem depGtEventuallyGt : NumberFieldHeightOneSpectrum_93 := by
  intro L K _ _ _ _ P S h₀ hS
  obtain ⟨L₁, _, _, a, hL⟩ := h₀.depGt (eventuallyGt S
    (fun w L' K' _ _ _ _ _ => ∀ j : L →+* L',
      (algebraMap L' K').comp j = (algebraMap K K').comp (algebraMap L K) →
      ∀ w' : HeightOneSpectrum (𝓞 L'), @IsAbovePlace L L' _ _ _ _ j.toAlgebra w w' → P L' K' j w') hS)
  refine ⟨L₁, inferInstance, inferInstance, a, fun L' K' _ _ _ _ _ b hb j hj w' => ?_⟩
  obtain ⟨h₁, h₂⟩ := hL L' K' b hb
  by_cases hw : ∃ w ∈ S, @IsAbovePlace L L' _ _ _ _ j.toAlgebra w w'
  · obtain ⟨w, hwS, hww'⟩ := hw
    exact h₂ w hwS j hj w' hww'
  · exact h₁ j hj w' fun w hwS hww' => hw ⟨w, hwS, hww'⟩

end Arithmetic.AbelianHeights.Neron.NumberFieldMvPolynomialCondition_4
