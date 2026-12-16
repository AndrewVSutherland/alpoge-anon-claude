import P.ArithmeticMiyaokaYau.GaloisStablePoints.ArithmeticEffectiveFormCondition
import P.ArithmeticMiyaokaYau.BranchFrames.Box

noncomputable section

namespace Arithmetic.EffectiveFormImpl

open Parshin Parshin.DataImpl Parshin.DataImpl.SubringOrderExponentTestData
open Module FunctionFieldCurves IntermediateField SpecialisationHeights UnivFilterCondition Filter DynamicalSetting Val
open scoped Classical NNReal

theorem dataCondition_2 : DataCondition_2 := by
  intro ⟨c₁, t₁, hN⟩ hL ⟨c₂, c₃, t₂, t₃, hS⟩ ⟨c₄, t₄, hF⟩
  refine ⟨fun p => c₂ (p.1, p.2, 7, 17), fun p => c₃ (p.1, p.2, 7, 17), fun p => c₄ (p.1 + p.2.1 + 7 + 17 + c₁ p.1 +
    c₂ (p.1, p.2.1, 7, 17) + (c₂ (p.1, p.2.1, 7, 17) + 1) ^ 2 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1,
    c₃ (p.1, p.2.1, 7, 17), p.2.2.2.2.2), by fun_prop, by fun_prop, by fun_prop, fun g n hg => ?_⟩
  obtain ⟨N, A₀, matrixInProof_52, eA, hA₀, hSt⟩ := hS g n 7 17 hg (by norm_num) (by norm_num)
  refine ⟨7, 17, N, A₀, matrixInProof_52, eA, by norm_num, by norm_num, by decide, ?_⟩
  intro F K _ _ _ _ _ _ C hToNatIdentity
  obtain ⟨L, X, s, b, e, hX, hValuationIdentity_2⟩ := hSt F K C hToNatIdentity
  have sinInProof_4 : AtTopMeasureCondition X s 1 ((N + 1) ^ 2) := (addGePow hX.card 1).2 _ le_rfl
  obtain ⟨f, hf⟩ := (hL K X s g ((N + 1) ^ 2) b hX.branch sinInProof_4).1 hToNatIdentity hg
  obtain ⟨Z, V, hV⟩ := (hL K X s g ((N + 1) ^ 2) b hX.branch sinInProof_4).2 f hf
  refine ⟨X, s, b, e, V, hValuationIdentity_2, ⟨f, Z, hf.1, hf.2, fun E _ _ _ T hZImpl => (hV.2 E T hZImpl).2.ge⟩, ?_⟩
  intro J m hm r n' a p u ha hu ε hε
  obtain ⟨A₂, e₂, key⟩ := hF g n 7 17 (c₁ g) N ((N + 1) ^ 2) J m s n' A₀ ε p hA₀ (hN g) hm hε a ha
  dsimp only
  rw [← matrixInProof_52, ← eA, ← e₂]
  exact key F K C L X b e r u f Z V hX le_rfl hV hValuationIdentity_2.height hu

end Arithmetic.EffectiveFormImpl
