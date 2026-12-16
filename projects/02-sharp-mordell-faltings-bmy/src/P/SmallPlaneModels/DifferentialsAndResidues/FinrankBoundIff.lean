module
public import P.SmallPlaneModels.DifferentialsAndResidues.AdjoinSimpleFinsumCongr

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V IntermediateField
open scoped WithZero

namespace FunctionFieldDifferentials

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [submoduleInProof_4 k F]

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
private theorem adjoinEqIntermediateField_2 (x : F) : k⟮AdjoinSimple.gen k x⟯ = ⊤ :=
  lift_injective _ (by rw [lift_adjoin_simple, lift_top]; rfl)

open Classical in
private theorem valuationSubringValuationIdentity_4 {x : F} (hx : CoeffSubfieldCondition k x) :
    have := submoduleRestrictScalars (k := k) hx
    ∃ e : Option k ≃ valuationSubringInProof k k⟮x⟯, ∀ (c : k) (b : valuationSubringInProof k k⟮x⟯),
      b.valuationIdentity (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) =
        (if e (some c) = b then 1 else 0) - (if e none = b then 1 else 0) := by
  have := submoduleRestrictScalars (k := k) hx
  obtain ⟨e, -, he⟩ := valuationIdentityEqAlgebraMap (adjoinEqIntermediateField_2 (k := k) x)
  refine ⟨e, fun c b => ?_⟩
  rw [← valuationIdentityIdentity_3, he c, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply]

private theorem valuationSubringValuationIdentity_3 {x : F} (hx : CoeffSubfieldCondition k x) :
    have := submoduleRestrictScalars (k := k) hx
    ∃ e : Option k ≃ valuationSubringInProof k k⟮x⟯, ∀ (c : k) (b : valuationSubringInProof k k⟮x⟯),
      (b.valuationIdentity (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) < 0 ↔ b = e none) ∧
      (0 < b.valuationIdentity (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) ↔ b = e (some c)) ∧
      (b = e none → b.valuationIdentity (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) = -1) ∧
      (b = e (some c) → b.valuationIdentity (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) = 1) := by
  have := submoduleRestrictScalars (k := k) hx
  obtain ⟨e, he⟩ := valuationSubringValuationIdentity_4 hx
  refine ⟨e, fun c b => ?_⟩
  have ne : e (some c) ≠ e none := fun h => by simpa using e.injective h
  rw [he c b]
  by_cases h1 : e none = b
  · subst h1
    simp [ne]
  · by_cases h2 : e (some c) = b
    · subst h2
      simp [ne.symm]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

variable {x : F} (hx : CoeffSubfieldCondition k x)
include hx

theorem valuationSubringValuationIdentity_2 :
    have := submoduleRestrictScalars (k := k) hx
    ∃! b : valuationSubringInProof k k⟮x⟯, b.valuationIdentity (AdjoinSimple.gen k x) < 0 ∧ b.valuationIdentity (AdjoinSimple.gen k x) = -1 := by
  have := submoduleRestrictScalars (k := k) hx
  obtain ⟨e, he⟩ := valuationSubringValuationIdentity_3 hx
  have h := he 0
  simp only [map_zero, sub_zero] at h
  refine ⟨e none, ⟨(h _).1.2 rfl, (h _).2.2.1 rfl⟩, fun b hb => (h b).1.1 hb.1⟩

theorem haveIValuationSubring (Q : valuationSubringInProof k F) :
    have := submoduleRestrictScalars (k := k) hx
    haveI : Nonempty (valuationSubringInProof k k⟮x⟯) := inferInstance
    ∀ b : valuationSubringInProof k k⟮x⟯, b.valuationIdentity (AdjoinSimple.gen k x) < 0 →
      ((intermediateFieldInProof_15 x).finrankBound Q = b ↔ Q.valuationIdentity x < 0) := by
  intro _ b hb
  obtain ⟨e, he⟩ := valuationSubringValuationIdentity_3 hx
  have h := he 0
  simp only [map_zero, sub_zero] at h
  have hm := (intermediateFieldInProof_15 x).valuationIdentityEqComapDistinct Q (AdjoinSimple.gen k x)
  have hp := (intermediateFieldInProof_15 x).valuePos Q
  change Q.valuationIdentity x = _ at hm
  rw [(h b).1.1 hb]
  constructor
  · intro hQ
    rw [hm, hQ, (h _).2.2.1 rfl]
    omega
  · intro hQ
    refine (h _).1.1 ?_
    rw [hm] at hQ
    nlinarith

theorem valuationSubringValuationIdentity (c : k) :
    have := submoduleRestrictScalars (k := k) hx
    ∃! b : valuationSubringInProof k k⟮x⟯, 0 < b.valuationIdentity (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) ∧
      b.valuationIdentity (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) = 1 := by
  have := submoduleRestrictScalars (k := k) hx
  obtain ⟨e, he⟩ := valuationSubringValuationIdentity_3 hx
  have h := he c
  refine ⟨e (some c), ⟨(h _).2.1.2 rfl, (h _).2.2.2 rfl⟩, fun b hb => (h b).2.1.1 hb.1⟩

theorem finrankBoundIff_2 (c : k) (Q : valuationSubringInProof k F) :
    have := submoduleRestrictScalars (k := k) hx
    haveI : Nonempty (valuationSubringInProof k k⟮x⟯) := inferInstance
    ∀ b : valuationSubringInProof k k⟮x⟯, 0 < b.valuationIdentity (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) →
      ((intermediateFieldInProof_15 x).finrankBound Q = b ↔ 0 < Q.valuationIdentity (x - algebraMap k F c)) := by
  intro _ b hb
  obtain ⟨e, he⟩ := valuationSubringValuationIdentity_3 hx
  have h := he c
  have hm := (intermediateFieldInProof_15 x).valuationIdentityEqComapDistinct Q (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c)
  have hp := (intermediateFieldInProof_15 x).valuePos Q
  have hφ : (intermediateFieldInProof_15 x).φ (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) =
      x - algebraMap k F c := by
    rw [map_sub]
    rfl
  rw [hφ] at hm
  rw [(h b).2.1.1 hb]
  constructor
  · intro hQ
    rw [hm, hQ, (h _).2.2.2 rfl]
    omega
  · intro hQ
    refine (h _).2.1.1 ?_
    rw [hm] at hQ
    nlinarith

end FunctionFieldDifferentials
