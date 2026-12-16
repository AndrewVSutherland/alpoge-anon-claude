import P.FunctionFieldValuations.UltraproductFunctionFields.BoundedDegree
import P.FunctionFieldValuations.UltraproductFunctionFields.UltrafilterFunctionField

noncomputable section
namespace Arithmetic.FunctionFieldValuations.SubringMapsCondition
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential
open SmoothCurve SmoothCurve.NodalFamilyLemmas SmoothCurve.FamilyHeightBounds

theorem locInProof_38 (_ : DerivationConditionValuationData) : DerivationOpensConditionCondition := by
  intro 𝒰 E L _ _ _ K Ω _ _ _ _ e ℓ he hl hc Φ d δ S hδ
  obtain ⟨p, hp⟩ := isLocallyNoetherianLocallyOfFinite locInProof_2 Φ.toNodalFamily 𝒰 E K e (fun k => (S k).p) he
  obtain ⟨q, hq⟩ := isLocallyNoetherianLocallyOfFinite locInProof_2 Φ.toNodalFamily 𝒰 L Ω ℓ (fun k => (S k).q) hl
  refine ⟨⟨q, p, fun i => ℓ fun k => (S k).A i, fun i => ℓ fun k => (S k).B i,
    hpHq locInProof_2 _ 𝒰 E K e _ he L Ω ℓ _ _ _ _ q hl hc (fun k => (S k).base) hp hq,
    (hq.1 ⟨_, (locInProof_2.restrictInProof_15 _).1⟩).2 (.of_forall fun k => (S k).smooth),
    (hq.1 ⟨_, Φ.z.isClosedEmbedding.isClosed_range.isOpen_compl⟩).2 (.of_forall fun k => (S k).off),
    FunctionFieldEqInvOfMulEqOneRightTheory.lamNeZero hl fun k => (S k).hANeZero, FunctionFieldEqInvOfMulEqOneRightTheory.lamNeZero hl fun k => (S k).hMap_39, ?_⟩, hq, fun _ => rfl, fun _ => rfl⟩
  intro u f g f' a b i j s v1 v2 v3
  obtain ⟨f', rfl⟩ := hl.1 f'
  obtain ⟨a, rfl⟩ := hl.1 a
  obtain ⟨b, rfl⟩ := hl.1 b
  simp only [hδ, ← map_mul, ← map_pow]
  refine (FunctionFieldEqInvOfMulEqOneRightTheory.valuationIff_9 hl).2 ?_
  filter_upwards [(hq.2 _ _).1 v1, (hq.2 _ _).1 v2, (hq.2 _ _).1 v3] with k a1 a2 a3
  exact (S k).cross u f g _ _ _ i j s a1 a2 a3

end Arithmetic.FunctionFieldValuations.SubringMapsCondition
