import P.ArithmeticMiyaokaYau.BranchFrames.Tangent2
import P.ArithmeticMiyaokaYau.BranchFrames.AuxNatCast

noncomputable section

namespace Arithmetic.Parshin.DataImpl

open Module FunctionFieldCurves IntermediateField SpecialisationHeights UnivFilterCondition Filter DynamicalSetting Val
open scoped Classical NNReal

theorem dimRange : BoundedDegreeCondition_6 := by
  intro sp I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hl X₀ X σ hX hσ g n₀ n₁ N L z s b e hf
  obtain ⟨j, l, l', h1, h2, h3⟩ := hf.x
  have hb (w : ℕ) (hw : w ∈ toNNRealIdentity n₀ n₁) : ∀ᶠ i in U, BijectiveOfRealCondition (X i) w (fun j => Φ i (e w j)) ∧
      ∃ J : Fin (dim g w) → ℕ × ℕ × ℕ, (∀ j, J j ≤ (N, N, N) ∧ ((J j).1 : k) ∉ Set.range fun j => φ i (b j)) ∧
        ∀ a j, schemeSetting (X i) (fun j => Φ i (z j)) (J j) (Φ i (e w a)) = if a = j then 1 else 0 := by
    obtain ⟨h4, J, h5, h6Impl⟩ := hf.basis w hw
    filter_upwards [(sp.formsImpl I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ w).2 (hf.genusImpl ▸ hf.low.1)
      (by have := addBound_45 hf.low.2.1 hf.low.2.2 hw; omega) _ _ h4,
      eventually_all.mpr fun j => rangeFilterUpwards hl.const b (J j).1, filterUpwardsAevalIff hl.const, eventually_all.mpr fun a =>
      eventually_all.mpr fun j => (sp.prodEqCard I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ).2.1 z (J j) (e w a)] with i a1 a2 a3 a4Impl
    exact ⟨a1, J, fun j => ⟨(h5 j).1, (a2 j).mpr (h5 j).2⟩, fun a j => by rw [a4Impl, h6Impl, a3]⟩
  filter_upwards [(eventually_all_finset _).mpr hb, (sp.canon I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ).2.2, hX,
    castInProof_7 hl (z j) l l', (sp.leadingInProof_3 I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ s b).1,
    eventually_all.mpr fun j => hl.const.lamNeZero (hf.ne j), totalDegreeBound_4 sp hl hX] with i a1 a2 a3 a4Impl ackBound_2 ackBound_3 a7
  refine ⟨hf.low, a2.trans hf.genusImpl, ⟨j, l, l', h1, h2, by rw [a3, h3, a4Impl]⟩, ackBound_2.mpr hf.branch, ackBound_3, ⟨?_, hf.valuationBound_2.2⟩, a1⟩
  have := hf.valuationBound_2.1
  rwa [AtTopMeasureCondition, ← a7] at this

end Arithmetic.Parshin.DataImpl
