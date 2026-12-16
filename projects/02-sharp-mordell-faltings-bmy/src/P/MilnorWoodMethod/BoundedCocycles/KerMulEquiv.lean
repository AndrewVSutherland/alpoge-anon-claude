import P.MilnorWoodMethod.BoundedCocycles.BirationalData

noncomputable section

open Filter Equiv

namespace Arithmetic.MilnorWood.Order

variable {d : ℕ}

private abbrev ArithmeticOrderCarrier_2 (d j : ℕ) : Type := {l : List (Fin d) // KillingFormToSubmoduleCondition l ∧ l.length ≤ j}

private lemma toSubtypeFiniteLengthLe (d j : ℕ) : Finite (ArithmeticOrderCarrier_2 d j) :=
  Set.Finite.to_subtype (s := {l : List (Fin d) | KillingFormToSubmoduleCondition l ∧ l.length ≤ j})
    ((List.finite_length_le (Fin d) j).subset fun _ hl => hl.2)

private def tailInProof (j : ℕ) (i : Fin d) (l : List (Fin d)) : List (Fin d) :=
  if l.head? = some i then l.tail else if l.length < j then i :: l else l

private lemma tailLeJ {j : ℕ} (i : Fin d) {l : List (Fin d)} (h : KillingFormToSubmoduleCondition l ∧ l.length ≤ j) :
    KillingFormToSubmoduleCondition (tailInProof j i l) ∧ (tailInProof j i l).length ≤ j := by
  unfold tailInProof
  split_ifs with h1 h2
  · exact ⟨h.1.tail, by simp; omega⟩
  · refine ⟨List.isChain_cons.2 ⟨?_, h.1⟩, by simp; omega⟩
    intro y hy hOneDivPosIdentity
    subst hOneDivPosIdentity
    exact h1 hy
  · exact h

private lemma tailEqL {j : ℕ} (i : Fin d) {l : List (Fin d)} (h : KillingFormToSubmoduleCondition l ∧ l.length ≤ j) :
    tailInProof j i (tailInProof j i l) = l := by
  rcases l with _ | ⟨a, l⟩
  · by_cases hj : 0 < j <;> simp [tailInProof, hj]
  · by_cases ha : a = i
    · subst ha
      have hl : l.head? ≠ some a := by
        intro hl
        exact (List.isChain_cons.1 h.1).1 a hl rfl
      have hlen := h.2
      simp only [List.length_cons] at hlen
      simp [tailInProof, hl, show l.length < j by omega]
    · by_cases hj : l.length + 1 < j <;> simp [tailInProof, ha, hj]

private def equivPerm_23 (j : ℕ) (i : Fin d) : Perm (ArithmeticOrderCarrier_2 d j) :=
  Function.Involutive.toPerm (fun l => ⟨tailInProof j i l.1, tailLeJ i l.2⟩)
    fun l => Subtype.ext (tailEqL i l.2)

private def dualNumberEquivInProof (d j : ℕ) : DualNumberInProof d →* Perm (ArithmeticOrderCarrier_2 d j) :=
  PresentedGroup.toGroup (f := equivPerm_23 j) (by
    rintro _ ⟨i, rfl⟩
    ext l : 1
    simp [equivPerm_23]
    exact Subtype.ext (tailEqL i l.2))

private lemma genEqEquivPerm (j : ℕ) (i : Fin d) : dualNumberEquivInProof d j (gen i) = equivPerm_23 j i :=
  PresentedGroup.toGroup.of _

private lemma genIdentity_3 (a : Fin d) (w : List (Fin d)) : matrixNeNatAbs (a :: w) = gen a * matrixNeNatAbs w := by
  simp [matrixNeNatAbs]

private def arithmeticOrder_7 (d j : ℕ) : ArithmeticOrderCarrier_2 d j := ⟨[], by simp [KillingFormToSubmoduleCondition], by simp⟩

private lemma isChainNilEqL {j : ℕ} :
    ∀ w : List (Fin d), KillingFormToSubmoduleCondition w → w.length ≤ j → (dualNumberEquivInProof d j (matrixNeNatAbs w) (arithmeticOrder_7 d j)).1 = w
  | [], _, _ => by simp [matrixNeNatAbs, arithmeticOrder_7]
  | a :: w, hw, hj => by
    have hlen : w.length < j := by simp only [List.length_cons] at hj; omega
    have ih := isChainNilEqL w hw.tail hlen.le
    rw [genIdentity_3, map_mul, Perm.mul_apply, genEqEquivPerm]
    have hhead : w.head? ≠ some a := fun hl => (List.isChain_cons.1 hw).1 a hl rfl
    simp only [equivPerm_23, Function.Involutive.coe_toPerm, tailInProof, ih]
    simp [hhead, hlen]

private lemma dualNumberPerm (L : Type) [Finite L] : Finite (DualNumberInProof d →* Perm L) :=
  Finite.of_injective (fun f i => f (gen i)) fun _ _ h => PresentedGroup.ext fun i => congrFun h i

private def mulAutDualNumber (L : Type) : MulAut (DualNumberInProof d) →* Perm (DualNumberInProof d →* Perm L) where
  toFun φ :=
    { toFun := fun f => f.comp φ.symm.toMonoidHom
      invFun := fun f => f.comp φ.toMonoidHom
      left_inv := fun f => MonoidHom.ext fun g => by simp
      right_inv := fun f => MonoidHom.ext fun g => by simp }
  map_one' := Equiv.ext fun f => MonoidHom.ext fun g => rfl
  map_mul' _ _ := Equiv.ext fun f => MonoidHom.ext fun g => rfl

theorem kerMulEquiv : ArithmeticOrderCondition_14 := by
  intro hnfImpl d
  refine ⟨fun j => (mulAutDualNumber (d := d) (ArithmeticOrderCarrier_2 d j)).ker, fun j => ?_, ?_⟩
  · have := toSubtypeFiniteLengthLe d j
    have := dualNumberPerm (d := d) (ArithmeticOrderCarrier_2 d j)
    exact ⟨inferInstance, inferInstance⟩
  intro φ hφ
  obtain ⟨g, hg⟩ : ∃ g, φ g ≠ g := by
    by_contra! h
    exact hφ (MulEquiv.ext h)
  obtain ⟨w, ⟨hw, hMem_25⟩, -⟩ := hnfImpl d (g⁻¹ * φ g)
  have hNeInProof : w ≠ [] := by
    rintro rfl
    rw [matrixNeNatAbs, List.map_nil, List.prod_nil] at hMem_25
    exact hg (inv_mul_eq_one.1 hMem_25.symm).symm
  refine eventually_atTop.2 ⟨w.length, fun j hj hmem => hNeInProof ?_⟩
  have hfix : (dualNumberEquivInProof d j).comp φ.symm.toMonoidHom = dualNumberEquivInProof d j :=
    congrArg (· (dualNumberEquivInProof d j)) (MonoidHom.mem_ker.1 hmem)
  have hφg : dualNumberEquivInProof d j (φ g) = dualNumberEquivInProof d j g := by
    simpa using (DFunLike.congr_fun hfix (φ g)).symm
  have h := isChainNilEqL w hw hj
  rw [hMem_25, map_mul, hφg, map_inv, inv_mul_cancel, Perm.one_apply] at h
  exact h.symm

end Arithmetic.MilnorWood.Order
