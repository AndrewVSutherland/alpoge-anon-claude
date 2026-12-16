import Mathlib
import P.SpecialClosureComplexity.AdicCongruenceSubgroups.Val

set_option autoImplicit false

namespace PureShimura.AdicIndexBounds

section relIndexInfNeZero_2
variable {Z : Type} [Group Z]

noncomputable def relIndexInProof (A B : Subgroup Z) : ℚ := (B.relIndex A : ℚ) / (A.relIndex B : ℚ)

def RelIndexCondition_9 (A B : Subgroup Z) : Prop := B.relIndex A ≠ 0 ∧ A.relIndex B ≠ 0

theorem relIndexInfNeZero {A B : Subgroup Z} (h : RelIndexCondition_9 A B) : RelIndexCondition_9 B A := ⟨h.2, h.1⟩

theorem subgroupRelIndexNeZeroTrans {A B C : Subgroup Z} (h : RelIndexCondition_9 A B) (h' : RelIndexCondition_9 B C) : RelIndexCondition_9 A C :=
  ⟨Subgroup.relIndex_ne_zero_trans h'.1 h.1, Subgroup.relIndex_ne_zero_trans h.2 h'.2⟩

theorem relIndexIdentity_2 (D A B : Subgroup Z) (hA : D ≤ A) (hB : D ≤ B) (hDA : D.relIndex A ≠ 0) :
    relIndexInProof A B = (D.relIndex A : ℚ) / (D.relIndex B : ℚ) := by
  have e1 := Subgroup.relIndex_mul_relIndex D (A ⊓ B) A (le_inf hA hB) inf_le_left
  have e2 := Subgroup.relIndex_mul_relIndex D (A ⊓ B) B (le_inf hA hB) inf_le_right
  rw [Subgroup.inf_relIndex_left] at e1
  rw [Subgroup.inf_relIndex_right] at e2
  have hx : (D.relIndex (A ⊓ B) : ℚ) ≠ 0 := by
    intro h0
    apply hDA
    rw [← e1]
    simp only [Nat.cast_eq_zero] at h0
    simp [h0]
  unfold relIndexInProof
  rw [← e1, ← e2, Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hx]

theorem relIndexIdentity_3 {A B C : Subgroup Z} (h : RelIndexCondition_9 A B) (h' : RelIndexCondition_9 B C) :
    relIndexInProof A B * relIndexInProof B C = relIndexInProof A C := by
  have hAC := subgroupRelIndexNeZeroTrans h h'
  set D := A ⊓ B ⊓ C with hD
  have dA : D.relIndex A ≠ 0 :=
    Subgroup.relIndex_inf_ne_zero (Subgroup.relIndex_inf_ne_zero (by simp [Subgroup.relIndex_self]) h.1) hAC.1
  have dBImpl : D.relIndex B ≠ 0 :=
    Subgroup.relIndex_inf_ne_zero (Subgroup.relIndex_inf_ne_zero h.2 (by simp [Subgroup.relIndex_self])) h'.1
  have modularFormDiscriminant_2 : D.relIndex C ≠ 0 :=
    Subgroup.relIndex_inf_ne_zero (Subgroup.relIndex_inf_ne_zero hAC.2 h'.2) (by simp [Subgroup.relIndex_self])
  have submoduleSubfield_3 : D ≤ A := inf_le_left.trans inf_le_left
  have linearIndependentInProof_56 : D ≤ B := inf_le_left.trans inf_le_right
  have hLinearMapEqInfLeLeft : D ≤ C := inf_le_right
  rw [ relIndexIdentity_2 D A B submoduleSubfield_3 linearIndependentInProof_56 dA, relIndexIdentity_2 D B C linearIndependentInProof_56 hLinearMapEqInfLeLeft dBImpl, relIndexIdentity_2 D A C submoduleSubfield_3 hLinearMapEqInfLeLeft dA]
  have : (D.relIndex B : ℚ) ≠ 0 := by exact_mod_cast dBImpl
  field_simp

theorem relIndexEqOne {A B : Subgroup Z} (h : RelIndexCondition_9 A B) : relIndexInProof A B * relIndexInProof B A = 1 := by
  unfold relIndexInProof
  have a : (B.relIndex A : ℚ) ≠ 0 := by exact_mod_cast h.1
  have b : (A.relIndex B : ℚ) ≠ 0 := by exact_mod_cast h.2
  field_simp

theorem relIndexPos {A B : Subgroup Z} (h : RelIndexCondition_9 A B) : 0 < relIndexInProof A B := by
  unfold relIndexInProof
  have a : (0 : ℚ) < B.relIndex A := by exact_mod_cast Nat.pos_of_ne_zero h.1
  have b : (0 : ℚ) < A.relIndex B := by exact_mod_cast Nat.pos_of_ne_zero h.2
  positivity

theorem relIndexIdentity_5 (f : Z →* Z) (hf : Function.Injective f) (A B : Subgroup Z) :
    relIndexInProof (A.map f) (B.map f) = relIndexInProof A B := by
  unfold relIndexInProof
  rw [Subgroup.relIndex_map_map_of_injective _ _ hf, Subgroup.relIndex_map_map_of_injective _ _ hf]

theorem unfoldSubgroup (f : Z →* Z) (hf : Function.Injective f) {A B : Subgroup Z} (h : RelIndexCondition_9 A B) :
    RelIndexCondition_9 (A.map f) (B.map f) := by
  unfold RelIndexCondition_9
  rw [Subgroup.relIndex_map_map_of_injective _ _ hf, Subgroup.relIndex_map_map_of_injective _ _ hf]
  exact h

abbrev mulAutConj_2 (z : Z) : Z →* Z := (MulAut.conj z).toMonoidHom

theorem injectiveInProof_236 (z : Z) : Function.Injective (mulAutConj_2 z) := (MulAut.conj z).injective

theorem mulIdentity_1129 (a b : Z) : (mulAutConj_2 b).comp (mulAutConj_2 a) = mulAutConj_2 (b * a) := by
  ext x
  simp [MulAut.conj_apply, mul_assoc]

theorem mulIdentity_1177 (K : Subgroup Z) (a b : Z) : (K.map (mulAutConj_2 a)).map (mulAutConj_2 b) = K.map (mulAutConj_2 (b * a)) := by
  rw [Subgroup.map_map, mulIdentity_1129]

theorem kIdentity_22 (K : Subgroup Z) : K.map (mulAutConj_2 1) = K := by
  have : mulAutConj_2 (1 : Z) = MonoidHom.id Z := by
    ext x
    simp [MulAut.conj_apply]
  rw [this, Subgroup.map_id]

end relIndexInfNeZero_2

theorem subgroupRelIndexMapMapOfInjective : SubgroupRelIndexCondition := by
  intro Z _ K S t w hw hK derivationInProof_134 hSK
  intro K₂
  have hByIdentity_842 : ∀ z : Z, RelIndexCondition_9 K (K.map (mulAutConj_2 z)) := by
    intro z
    refine ⟨?_, hK z⟩
    have h := Subgroup.relIndex_map_map_of_injective K (K.map (mulAutConj_2 z⁻¹)) (injectiveInProof_236 z)
    rw [ mulIdentity_1177, mul_inv_cancel, kIdentity_22] at h
    rw [h]
    exact hK z⁻¹
  have cm2 : ∀ a b : Z, RelIndexCondition_9 (K.map (mulAutConj_2 a)) (K.map (mulAutConj_2 b)) := fun a b =>
    subgroupRelIndexNeZeroTrans (relIndexInfNeZero (hByIdentity_842 a)) (hByIdentity_842 b)
  have subgroupInProof_35 : RelIndexCondition_9 K S := ⟨hSK, derivationInProof_134⟩
  set δ := relIndexInProof (K.map (mulAutConj_2 t)) K with hδ
  have s1 : relIndexInProof (K.map (mulAutConj_2 t⁻¹)) K = relIndexInProof K (K.map (mulAutConj_2 t)) := by
    rw [← relIndexIdentity_5 (mulAutConj_2 t) (injectiveInProof_236 t), mulIdentity_1177, mul_inv_cancel, kIdentity_22]
  have s1' : δ * relIndexInProof (K.map (mulAutConj_2 t⁻¹)) K = 1 := by
    rw [s1]; exact relIndexEqOne (relIndexInfNeZero (hByIdentity_842 t))
  have s2 : relIndexInProof (K.map (mulAutConj_2 (w * t * w⁻¹))) K = δ := by
    rw [← relIndexIdentity_5 (mulAutConj_2 w⁻¹) (injectiveInProof_236 w⁻¹), mulIdentity_1177,
      show w⁻¹ * (w * t * w⁻¹) = t * w⁻¹ by group]
    have m1 := relIndexIdentity_3 (cm2 (t * w⁻¹) t) (relIndexInfNeZero (hByIdentity_842 t))
    have prodEqMul := relIndexIdentity_3 (relIndexInfNeZero (hByIdentity_842 (t * w⁻¹))) (hByIdentity_842 w⁻¹)
    rw [← prodEqMul, ← m1]
    have e : relIndexInProof (K.map (mulAutConj_2 (t * w⁻¹))) (K.map (mulAutConj_2 t)) = relIndexInProof (K.map (mulAutConj_2 w⁻¹)) K := by
      rw [← relIndexIdentity_5 (mulAutConj_2 t) (injectiveInProof_236 t) (K.map (mulAutConj_2 w⁻¹)) K, mulIdentity_1177]
    rw [e, mul_comm (relIndexInProof _ K) δ, mul_assoc, relIndexEqOne (relIndexInfNeZero (hByIdentity_842 w⁻¹)), mul_one]
  rw [hw] at s2
  rw [s2] at s1'
  have finrankStrictBound_6 : 0 < δ := relIndexPos (relIndexInfNeZero (hByIdentity_842 t))
  have d1 : δ = 1 := by nlinarith
  have hSubgroupIdentity_14 : RelIndexCondition_9 K₂ S := subgroupRelIndexNeZeroTrans (relIndexInfNeZero (hByIdentity_842 t)) subgroupInProof_35
  refine ⟨hSubgroupIdentity_14.1, ?_⟩
  have key : relIndexInProof K₂ S = relIndexInProof K S := by
    rw [← relIndexIdentity_3 (relIndexInfNeZero (hByIdentity_842 t)) subgroupInProof_35]
    show δ * _ = _
    rw [d1, one_mul]
  unfold relIndexInProof at key
  have a : (K₂.relIndex S : ℚ) ≠ 0 := by exact_mod_cast hSubgroupIdentity_14.2
  have b : (K.relIndex S : ℚ) ≠ 0 := by exact_mod_cast derivationInProof_134
  rw [div_eq_div_iff a b] at key
  exact_mod_cast key

end PureShimura.AdicIndexBounds
