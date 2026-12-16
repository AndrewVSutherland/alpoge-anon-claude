import P.MilnorWoodMethod.HurwitzSystems.CarryLiftFlatNormalFormData
import P.MilnorWoodMethod.HurwitzSystems.GenIdentity
import P.MilnorWoodMethod.HurwitzSystems.GetLastEqGen

namespace Arithmetic.MilnorWood.TranspositionSystems
open Arithmetic.MilnorWood.Order

variable {d : ℕ} {V : Type} [DecidableEq V]

private lemma genEqOrder (i : Fin d) : gen i * gen i = (1 : Order.DualNumberInProof d) := by
  unfold gen
  change PresentedGroup.mk _ (FreeGroup.of i) * PresentedGroup.mk _ (FreeGroup.of i) = 1
  rw [← map_mul]
  exact PresentedGroup.one_of_mem ⟨i, rfl⟩

private lemma genIdentity_10 (i : Fin d) : (gen i)⁻¹ = (gen i : Order.DualNumberInProof d) :=
  inv_eq_of_mul_eq_one_left (genEqOrder i)

private lemma reverseIdentity_2 (l : List (Fin d)) : matrixNeNatAbs l.reverse = (matrixNeNatAbs l)⁻¹ := by
  rw [matrixNeNatAbs, matrixNeNatAbs, List.prod_inv_reverse, List.map_map, List.map_reverse]
  simp [Function.comp_def, genIdentity_10]

private lemma reverseInProof_2 {l : List (Fin d)} (h : KillingFormToSubmoduleCondition l) : KillingFormToSubmoduleCondition l.reverse :=
  List.isChain_reverse.2 (h.imp fun _ _ hab => hab.symm)

private lemma gIdentity_7 (hN : MvPolynomialHouseExpHouseData) (g : Order.DualNumberInProof d) : KillingFormToSubmoduleCondition (existsNumberFieldFinrank g) ∧ matrixNeNatAbs (existsNumberFieldFinrank g) = g :=
  Classical.epsilon_spec (p := fun l => KillingFormToSubmoduleCondition l ∧ matrixNeNatAbs l = g) (hN d g).exists

private lemma lIdentity_8 (hN : MvPolynomialHouseExpHouseData) {l : List (Fin d)} (hl : KillingFormToSubmoduleCondition l) {g : Order.DualNumberInProof d}
    (h : matrixNeNatAbs l = g) : existsNumberFieldFinrank g = l :=
  (hN d g).unique (gIdentity_7 hN g) ⟨hl, h⟩

private lemma reverseIdentity_5 (hN : MvPolynomialHouseExpHouseData) (g : Order.DualNumberInProof d) : existsNumberFieldFinrank g⁻¹ = (existsNumberFieldFinrank g).reverse :=
  lIdentity_8 hN (reverseInProof_2 (gIdentity_7 hN g).1) (by rw [reverseIdentity_2, (gIdentity_7 hN g).2])

private lemma nilConsLe (ε : Fin d → Sym2 V) (v : V) (l : List (Fin d)) :
    (cardEqPos ε v l).2.length ≤ l.length := by
  induction l generalizing v with
  | nil => simp [cardEqPos]
  | cons i l ih =>
    rw [cardEqPos]
    split_ifs
    · simpa using ih _
    · exact (ih v).trans (Nat.le_succ _)

private lemma vMembership_27 (ε : Fin d → Sym2 V) (v : V) (i : Fin d) (l : List (Fin d))
    (h : (cardEqPos ε v (i :: l)).2 = i :: l) : v ∈ ε i := by
  by_contra hvImpl
  have hl := nilConsLe ε v l
  rw [cardEqPos, ite_eq_right hvImpl] at h
  have := congrArg List.length h
  simp at this
  omega

private theorem getLastInProof (hN : MvPolynomialHouseExpHouseData) (hW : ForAllDataGenCondition) {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2))) (v : V) (g : Order.DualNumberInProof (d + 2)) (hg : g ∈ intermediateFieldGt S) :
    (∀ i, (existsNumberFieldFinrank (endInProof_2 ε v g)).head? = some i → v ∈ ε i) ∧
    (∀ i, (existsNumberFieldFinrank (endInProof_2 ε v g)).getLast? = some i → subalgebraMatrixInl ε v g ∈ ε i) ∧ ∀ i ∈ existsNumberFieldFinrank (endInProof_2 ε v g), i ∈ S := by
  have head : ∀ (w : V) (k : Order.DualNumberInProof (d + 2)) i, (existsNumberFieldFinrank (endInProof_2 ε w k)).head? = some i → w ∈ ε i := by
    intro w k i hi
    have hk := ((hW d V ε w).2.2.2.2 k).2.2.2.1
    cases h : existsNumberFieldFinrank (endInProof_2 ε w k) with
    | nil => simp [h] at hi
    | cons j l =>
      rw [h] at hi hk
      simp only [List.head?_cons, Option.some.injEq] at hi
      subst hi
      exact vMembership_27 ε w j l hk
  refine ⟨head v g, ?_, ?_⟩
  · intro i hi
    have hmul := ((hW d V ε v).2.2.2.2 g).1 g⁻¹
    rw [mul_inv_cancel, (hW d V ε v).2.1, (hW d V ε v).2.2.1] at hmul
    have hinv : endInProof_2 ε (subalgebraMatrixInl ε v g) g⁻¹ = (endInProof_2 ε v g)⁻¹ := eq_inv_of_mul_eq_one_right hmul.2.symm
    apply head (subalgebraMatrixInl ε v g) g⁻¹ i
    rw [hinv, reverseIdentity_5 hN, List.head?_reverse]
    exact hi
  · intro i hi
    have h1 := ((hW d V ε v).2.2.2.2 g).2.2.2.2.2 S hg
    exact (((hW d V ε v).2.2.2.2 (endInProof_2 ε v g)).2.2.2.2.2 S h1.1).2 i hi

theorem genIdentityHhead : ArithmeticCondition_568 := by
  intro hN hB hS hW d V _ _ ε a b φ ε' hφ h1 h2
  refine ⟨fun w => if w ∈ ε b ∧ w ∉ ε a then -1 else 0, fun v g hg => ?_⟩
  obtain ⟨hVIdentity, hdel⟩ := MetricBallTheory.ForAllDataCondition_3.SwapApplyApplyMapMkTheory.genIdentity_27 hW ε ε' a b φ hφ h1 h2 v g hg
  refine ⟨hVIdentity, ?_⟩
  rw [hdel]
  obtain ⟨hhead, hlast, hMulEqAlgebraMap⟩ := getLastInProof hN hW ε {a, b} v g hg
  have memOfMemHead : ∀ i ∈ existsNumberFieldFinrank (endInProof_2 ε v g), i = a ∨ i = b := fun i hi => by simpa using hMulEqAlgebraMap i hi
  obtain ⟨D2, MatrixIntermediateFieldCondition_2, D1⟩ := MetricBallTheory.ForAllDataCondition_3.MapEqNilIffSomeOrTheory.getLastEqGen hN hB φ hφ (endInProof_2 ε v g) memOfMemHead
  by_cases hx : endInProof_2 ε v g = 1
  · have hw : subalgebraMatrixInl ε v g = v := by
      have := ((hW d V ε v).2.2.2.2 g).2.1
      rw [hx, (hW d V ε v).2.1] at this
      exact this.symm
    rw [hx, hw, map_one, mul_one]
    split_ifs <;> simp [genIdentity_10, genEqOrder]
  have hNeInProof : existsNumberFieldFinrank (endInProof_2 ε v g) ≠ [] := by
    intro h
    apply hx
    rw [← (gIdentity_7 hN (endInProof_2 ε v g)).2, h]
    rfl
  have hOneBound_24 : v ∉ ε a → (existsNumberFieldFinrank (endInProof_2 ε v g)).head? = some b := by
    intro hva
    rcases hi : (existsNumberFieldFinrank (endInProof_2 ε v g)).head? with _ | i
    · exact absurd (List.head?_eq_none_iff.1 hi) hNeInProof
    · rcases memOfMemHead i (List.mem_of_mem_head? hi) with rfl | rfl
      · exact absurd (hhead _ hi) hva
      · rfl
  have hfinalImpl : subalgebraMatrixInl ε v g ∉ ε a → (existsNumberFieldFinrank (endInProof_2 ε v g)).getLast? = some b := by
    intro hwa
    rcases hi : (existsNumberFieldFinrank (endInProof_2 ε v g)).getLast? with _ | i
    · exact absurd (List.getLast?_eq_none_iff.1 hi) hNeInProof
    · rcases memOfMemHead i (List.mem_of_mem_getLast? hi) with rfl | rfl
      · exact absurd (hlast _ hi) hwa
      · rfl
  by_cases hvImpl : v ∈ ε b ∧ v ∉ ε a <;> by_cases hw : subalgebraMatrixInl ε v g ∈ ε b ∧ subalgebraMatrixInl ε v g ∉ ε a
  · obtain ⟨hw1, hw2Impl⟩ := D1 (hOneBound_24 hvImpl.2) (hfinalImpl hw.2)
    simp only [ite_eq_left hvImpl, ite_eq_left hw, genIdentity_10]
    exact ⟨⟨fun h => absurd h hw2Impl, fun h => absurd h hx⟩, by rw [hw1]; ring⟩
  · obtain ⟨hw1, hw2Impl⟩ := D2 (hOneBound_24 hvImpl.2)
    simp only [ite_eq_left hvImpl, ite_eq_right hw, genIdentity_10, mul_one]
    exact ⟨⟨fun h => absurd h hw2Impl, fun h => absurd h hx⟩, by rw [hw1]; ring⟩
  · obtain ⟨hw1, hw2Impl⟩ := MatrixIntermediateFieldCondition_2 (hfinalImpl hw.2)
    simp only [ite_eq_right hvImpl, ite_eq_left hw, inv_one, one_mul]
    exact ⟨⟨fun h => absurd h hw2Impl, fun h => absurd h hx⟩, by rw [hw1]; ring⟩
  · simp only [ite_eq_right hvImpl, ite_eq_right hw, inv_one, one_mul, mul_one]
    exact ⟨MulEquiv.map_eq_one_iff φ, by rw [hS _ a b φ hφ]; ring⟩

end Arithmetic.MilnorWood.TranspositionSystems
