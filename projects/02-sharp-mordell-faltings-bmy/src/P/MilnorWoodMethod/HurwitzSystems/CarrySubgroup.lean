import P.MilnorWoodMethod.HurwitzSystems.CarryLiftFlatNormalFormData

noncomputable section

open Filter Equiv

namespace Arithmetic.MilnorWood.TranspositionSystems
open _root_.Arithmetic.MilnorWood.Order

section carryInProof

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

private def dualNumberEquivInProof (d j : ℕ) : Order.DualNumberInProof d →* Perm (ArithmeticOrderCarrier_2 d j) :=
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

private lemma xEqOne_11 (hnfImpl : MvPolynomialHouseExpHouseData) {x : Order.DualNumberInProof d}
    (hx : ∀ j, dualNumberEquivInProof d j x = 1) : x = 1 := by
  obtain ⟨w, ⟨hw, rfl⟩, -⟩ := hnfImpl d x
  have h := isChainNilEqL w hw le_rfl
  rw [hx, Perm.one_apply] at h
  rw [← h]
  rfl

end carryInProof

section Cocycle

variable {d : ℕ} {V : Type} [DecidableEq V]

private def orderDualNumber_7 (ε : Fin d → Sym2 V) (L : Type) : Set (V → Order.DualNumberInProof d → Perm L) :=
  {c | (∀ v g h, c v (g * h) = c v g * c (subalgebraMatrixInl ε v g) h) ∧ ∀ v g h, endInProof_2 ε v g = endInProof_2 ε v h → c v g = c v h}

private lemma dsimpMapMulMem [Fintype V] (carry : PrimeDepCondition_2) {d : ℕ} {ε : Fin (d + 2) → Sym2 V} {L : Type}
    {ψ : MulAut (Order.DualNumberInProof (d + 2))} (hψ : NullCondition ψ ε ε) {c : V → Order.DualNumberInProof (d + 2) → Perm L} (hc : c ∈ orderDualNumber_7 ε L) :
    (fun v g => c v (ψ g)) ∈ orderDualNumber_7 ε L := by
  refine ⟨fun v g h => ?_, fun v g h hgh => hc.2 v _ _ ?_⟩
  · dsimp only
    rw [map_mul, hc.1, (hψ.2 v g).1]
  · exact ((((carry d V ε).2.1 ψ ε hψ).2.2 v g).1 h).2 hgh

private lemma oneIdentity_231 [Fintype V] (arithmeticCondition_4 : ForAllDataGenCondition) {d : ℕ} {ε : Fin (d + 2) → Sym2 V} {L : Type}
    {c : V → Order.DualNumberInProof (d + 2) → Perm L} (hc : c ∈ orderDualNumber_7 ε L) (v : V) : c v 1 = 1 := by
  have h := hc.1 v 1 1
  rw [mul_one, (arithmeticCondition_4 d V ε v).2.1] at h
  exact mul_eq_left.1 h.symm

private lemma oneIdentityHcEq [Fintype V] (arithmeticCondition_4 : ForAllDataGenCondition) {d : ℕ} {ε : Fin (d + 2) → Sym2 V} {L : Type}
    {c c' : V → Order.DualNumberInProof (d + 2) → Perm L} (hc : c ∈ orderDualNumber_7 ε L) (hc' : c' ∈ orderDualNumber_7 ε L)
    (h : ∀ v i, c v (gen i) = c' v (gen i)) : ∀ (l : List (Fin (d + 2))) v, c v (matrixNeNatAbs l) = c' v (matrixNeNatAbs l)
  | [], v => by
    rw [show matrixNeNatAbs ([] : List (Fin (d + 2))) = 1 by simp [matrixNeNatAbs], oneIdentity_231 arithmeticCondition_4 hc, oneIdentity_231 arithmeticCondition_4 hc']
  | i :: l, v => by rw [genIdentity_3, hc.1, hc'.1, h, oneIdentityHcEq arithmeticCondition_4 hc hc' h l]

private lemma ofInjectiveGen [Fintype V] (hnfImpl : MvPolynomialHouseExpHouseData) (arithmeticCondition_4 : ForAllDataGenCondition) {d : ℕ}
    (ε : Fin (d + 2) → Sym2 V) (L : Type) [Finite L] : Finite (orderDualNumber_7 ε L) := by
  refine Finite.of_injective (fun c : orderDualNumber_7 ε L => fun v i => c.1 v (gen i)) fun c c' hMaxEqLeMaxLeft => ?_
  refine Subtype.ext (funext fun v => funext fun g => ?_)
  obtain ⟨l, ⟨-, rfl⟩, -⟩ := hnfImpl (d + 2) g
  exact oneIdentityHcEq arithmeticCondition_4 c.2 c'.2 (fun v i => congrFun (congrFun hMaxEqLeMaxLeft v) i) l v

private def permInProof_8 [Fintype V] (carry : PrimeDepCondition_2) {d : ℕ} (ε : Fin (d + 2) → Sym2 V)
    (H : Subgroup (MulAut (Order.DualNumberInProof (d + 2)))) (hH : ∀ φ ∈ H, NullCondition φ ε ε) (L : Type) :
    H →* Perm (orderDualNumber_7 ε L) where
  toFun φ :=
    { toFun := fun c => ⟨fun v g => c.1 v (φ.1⁻¹ g), dsimpMapMulMem carry (hH _ (H.inv_mem φ.2)) c.2⟩
      invFun := fun c => ⟨fun v g => c.1 v (φ.1 g), dsimpMapMulMem carry (hH _ φ.2) c.2⟩
      left_inv := fun c => Subtype.ext (funext fun v => funext fun g => by simp)
      right_inv := fun c => Subtype.ext (funext fun v => funext fun g => by simp) }
  map_one' := Equiv.ext fun c => Subtype.ext rfl
  map_mul' _ _ := Equiv.ext fun c => Subtype.ext rfl

end Cocycle

theorem carrySubgroup : ArithmeticCondition_450 := by
  intro hnfImpl arithmeticCondition_4 carry d V _ _ ε H hH
  let K : ℕ → Subgroup H := fun j => (permInProof_8 carry ε H hH (ArithmeticOrderCarrier_2 (d + 2) j)).ker
  have hK : ∀ j, (K j).Normal ∧ (K j).FiniteIndex := fun j => by
    have := toSubtypeFiniteLengthLe (d + 2) j
    have := ofInjectiveGen hnfImpl arithmeticCondition_4 ε (ArithmeticOrderCarrier_2 (d + 2) j)
    exact ⟨(permInProof_8 carry ε H hH (ArithmeticOrderCarrier_2 (d + 2) j)).normal_ker,
      inferInstanceAs (permInProof_8 carry ε H hH (ArithmeticOrderCarrier_2 (d + 2) j)).ker.FiniteIndex⟩
  refine ⟨fun j => ⨅ k : Fin (j + 1), K k, fun j j' hjj' => ?_, fun j => ?_, fun φ => ?_⟩
  · exact le_iInf fun k => iInf_le (fun k : Fin (j' + 1) => K k) ⟨k, by omega⟩
  · exact ⟨Subgroup.normal_iInf_normal fun k => (hK k).1, Subgroup.finiteIndex_iInf fun k => (hK k).2⟩
  constructor
  · intro hfix j
    refine Subgroup.mem_iInf.2 fun k => MonoidHom.mem_ker.2 (Equiv.ext fun c => Subtype.ext ?_)
    funext v g
    refine c.2.2 v _ _ ?_
    simpa [MulAut.apply_inv_self] using (hfix v (φ.1⁻¹ g)).symm
  · intro hmem v g
    have hIdealIdentity_4 : ∀ j, (fun v g => dualNumberEquivInProof (d + 2) j (endInProof_2 ε v g)) ∈ orderDualNumber_7 ε (ArithmeticOrderCarrier_2 (d + 2) j) :=
      fun j => ⟨fun v g h => by dsimp only; rw [(((arithmeticCondition_4 d V ε v).2.2.2.2 g).1 h).2, map_mul],
        fun v g h hgh => by dsimp only; rw [hgh]⟩
    have key : ∀ j, dualNumberEquivInProof (d + 2) j (endInProof_2 ε v g) = dualNumberEquivInProof (d + 2) j (endInProof_2 ε v (φ.1 g)) := by
      intro j
      have hj : φ ∈ K j := Subgroup.mem_iInf.1 (hmem j) ⟨j, Nat.lt_succ_self j⟩
      have := congrArg (fun c : orderDualNumber_7 ε (ArithmeticOrderCarrier_2 (d + 2) j) => c.1 v (φ.1 g))
        (DFunLike.congr_fun (MonoidHom.mem_ker.1 hj) ⟨_, hIdealIdentity_4 j⟩)
      simpa [permInProof_8, MulAut.inv_apply_self] using this
    have h1 := xEqOne_11 hnfImpl (x := (endInProof_2 ε v (φ.1 g))⁻¹ * endInProof_2 ε v g) fun j => by
      rw [map_mul, map_inv, key, inv_mul_cancel]
    exact inv_mul_eq_one.1 h1

end Arithmetic.MilnorWood.TranspositionSystems
