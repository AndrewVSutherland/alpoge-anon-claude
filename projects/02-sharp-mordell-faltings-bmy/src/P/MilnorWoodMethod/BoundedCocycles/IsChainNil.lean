import P.MilnorWoodMethod.BoundedCocycles.BirationalData

namespace Arithmetic.MilnorWood.Order

variable {d : ℕ}

private theorem genEqOrder (i : Fin d) : gen i * gen i = (1 : DualNumberInProof d) := by
  have h := PresentedGroup.one_of_mem
    (rels := Set.range fun i : Fin d => FreeGroup.of i * FreeGroup.of i) (Set.mem_range_self i)
  rwa [map_mul] at h

private theorem genIdentity_10 (i : Fin d) : (gen i)⁻¹ = (gen i : DualNumberInProof d) :=
  inv_eq_of_mul_eq_one_right (genEqOrder i)

private theorem genIdentity_3 (a : Fin d) (l : List (Fin d)) : matrixNeNatAbs (a :: l) = gen a * matrixNeNatAbs l := by
  simp [matrixNeNatAbs]

private def tailInProof (a : Fin d) : List (Fin d) → List (Fin d)
  | b :: l => if b = a then l else a :: b :: l
  | [] => [a]

private theorem tailEqL (a : Fin d) {l : List (Fin d)} (hl : KillingFormToSubmoduleCondition l) :
    tailInProof a (tailInProof a l) = l := by
  match l, hl with
  | [], _ => simp [tailInProof]
  | b :: [], _ => by_cases h : b = a <;> simp [tailInProof, h]
  | b :: c :: l, hl =>
    by_cases h : b = a
    · subst h
      have hbc : b ≠ c := (List.isChain_cons.1 hl).1 c (by simp)
      simp [tailInProof, Ne.symm hbc]
    · simp [tailInProof, h]

private theorem tailInProof_4 (a : Fin d) {l : List (Fin d)} (hl : KillingFormToSubmoduleCondition l) : KillingFormToSubmoduleCondition (tailInProof a l) := by
  match l with
  | [] => exact List.isChain_singleton a
  | b :: l =>
    simp only [tailInProof]
    split_ifs with h
    · exact List.IsChain.tail (l := b :: l) hl
    · exact List.isChain_cons.2 ⟨by simpa [eq_comm] using h, hl⟩

private theorem tailEqGen (a : Fin d) (l : List (Fin d)) : matrixNeNatAbs (tailInProof a l) = gen a * matrixNeNatAbs l := by
  match l with
  | [] => simp [tailInProof, matrixNeNatAbs]
  | b :: l =>
    simp only [tailInProof]
    split_ifs with h
    · subst h
      rw [genIdentity_3, ← mul_assoc, genEqOrder, one_mul]
    · rw [genIdentity_3]

private def equivPerm_23 (a : Fin d) : Equiv.Perm {l : List (Fin d) // KillingFormToSubmoduleCondition l} where
  toFun l := ⟨tailInProof a l.1, tailInProof_4 a l.2⟩
  invFun l := ⟨tailInProof a l.1, tailInProof_4 a l.2⟩
  left_inv l := Subtype.ext (tailEqL a l.2)
  right_inv l := Subtype.ext (tailEqL a l.2)

private def dualNumberEquivInProof : DualNumberInProof d →* Equiv.Perm {l : List (Fin d) // KillingFormToSubmoduleCondition l} :=
  PresentedGroup.toGroup (f := equivPerm_23) (by
    rintro _ ⟨i, rfl⟩
    ext l : 2
    simp [equivPerm_23, tailEqL i l.2])

private theorem genEqEquivPerm (a : Fin d) (l : {l : List (Fin d) // KillingFormToSubmoduleCondition l}) :
    (dualNumberEquivInProof (gen a) l).1 = tailInProof a l.1 := by
  simp [dualNumberEquivInProof, gen, equivPerm_23]

private theorem isChainNilEqL {l : List (Fin d)} (hl : KillingFormToSubmoduleCondition l) :
    (dualNumberEquivInProof (matrixNeNatAbs l) ⟨[], List.isChain_nil⟩).1 = l := by
  induction l with
  | nil => simp [matrixNeNatAbs]
  | cons a l ih =>
    have hl' : KillingFormToSubmoduleCondition l := (List.isChain_cons.1 hl).2
    rw [genIdentity_3, map_mul, Equiv.Perm.mul_apply, genEqEquivPerm, ih hl']
    match l, hl with
    | [], _ => rfl
    | b :: l, hl =>
      have hab : a ≠ b := (List.isChain_cons.1 hl).1 b (by simp)
      simp [tailInProof, Ne.symm hab]

private theorem isChainNilEqG (g : DualNumberInProof d) : matrixNeNatAbs (dualNumberEquivInProof g ⟨[], List.isChain_nil⟩).1 = g := by
  have hg : g ∈ Subgroup.closure (Set.range
      (PresentedGroup.of (rels := Set.range fun i : Fin d => FreeGroup.of i * FreeGroup.of i))) := by
    rw [PresentedGroup.closure_range_of]
    trivial
  induction hg using Subgroup.closure_induction_left with
  | one => simp [matrixNeNatAbs]
  | mul_left x hx y _ ih =>
    obtain ⟨i, rfl⟩ := hx
    rw [map_mul, Equiv.Perm.mul_apply]
    erw [genEqEquivPerm i, tailEqGen, ih]
    rfl
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨i, rfl⟩ := hx
    erw [genIdentity_10 i, map_mul, Equiv.Perm.mul_apply, genEqEquivPerm i, tailEqGen, ih]

theorem isChainNil : MvPolynomialHouseExpHouseData := by
  intro d g
  refine ⟨(dualNumberEquivInProof g ⟨[], List.isChain_nil⟩).1, ⟨(dualNumberEquivInProof g _).2, isChainNilEqG g⟩, ?_⟩
  rintro l ⟨hl, rfl⟩
  exact (isChainNilEqL hl).symm

end Arithmetic.MilnorWood.Order
