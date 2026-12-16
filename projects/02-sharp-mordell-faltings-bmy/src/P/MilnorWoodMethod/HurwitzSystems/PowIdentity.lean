import P.MilnorWoodMethod.HurwitzSystems.CarryLiftFlatNormalFormData

namespace Arithmetic.MilnorWood.TranspositionSystems.BoundaryWalkTheory
open Arithmetic.MilnorWood.Order

variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

section Walk

variable (hW : ForAllDataGenCondition) (ε : Fin (d + 2) → Sym2 V)
include hW

lemma mulIdentity_445 (v : V) (g h : Order.DualNumberInProof (d + 2)) :
    subalgebraMatrixInl ε v (g * h) = subalgebraMatrixInl ε (subalgebraMatrixInl ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).1

lemma mulIdentity_382 (v : V) (g h : Order.DualNumberInProof (d + 2)) :
    endInProof_2 ε v (g * h) = endInProof_2 ε v g * endInProof_2 ε (subalgebraMatrixInl ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).2

lemma vIdentity_25 (v : V) : subalgebraMatrixInl ε v 1 = v := (hW d V ε v).2.1

lemma oneIdentity_93 (v : V) : endInProof_2 ε v 1 = 1 := (hW d V ε v).2.2.1

lemma arithmeticEq_14 (v : V) (g : Order.DualNumberInProof (d + 2)) : subalgebraMatrixInl ε v (endInProof_2 ε v g) = subalgebraMatrixInl ε v g :=
  ((hW d V ε v).2.2.2.2 g).2.1

lemma powEqV_3 (m : ℕ) (hm : (Fintype.card V).factorial ∣ m) (v : V) (g : Order.DualNumberInProof (d + 2)) :
    subalgebraMatrixInl ε v (g ^ m) = v := by
  obtain ⟨k, rfl⟩ := hm
  rw [pow_mul]
  induction k with
  | zero => simp [vIdentity_25 hW ε]
  | succ k ih => rw [pow_succ, mulIdentity_445 hW ε, ih, ((hW d V ε v).2.2.2.2 g).2.2.2.2.1]

lemma powEqV (m : ℕ) (hm : (Fintype.card V).factorial ∣ m) (v : V)
    (g : Order.DualNumberInProof (d + 2)) : subalgebraMatrixInl ε v (g ^ m)⁻¹ = v := by
  have h := mulIdentity_445 hW ε v (g ^ m)⁻¹ (g ^ m)
  rw [inv_mul_cancel, vIdentity_25 hW ε, powEqV_3 hW ε m hm] at h
  exact h.symm

lemma mulIdentity_1377 (u : V) (z x y w : Order.DualNumberInProof (d + 2)) (hz : subalgebraMatrixInl ε u z = u)
    (h : endInProof_2 ε u x = endInProof_2 ε u y) : endInProof_2 ε u (z * x * w) = endInProof_2 ε u (z * y * w) := by
  have he : subalgebraMatrixInl ε u x = subalgebraMatrixInl ε u y := by
    rw [← arithmeticEq_14 hW ε u x, h, arithmeticEq_14 hW ε u y]
  rw [mul_assoc, mul_assoc, mulIdentity_382 hW ε u z (x * w), mulIdentity_382 hW ε u z (y * w), hz,
    mulIdentity_382 hW ε u x, mulIdentity_382 hW ε u y, h, he]

end Walk

lemma unfoldSubgroupMem (S : Finset (Fin (d + 2))) : cardLeAdd S ∈ intermediateFieldGt S := by
  unfold cardLeAdd matrixNeNatAbs intermediateFieldGt
  refine Subgroup.list_prod_mem _ fun x hx => ?_
  simp only [List.mem_map, List.mem_filter] at hx
  obtain ⟨i, ⟨-, hi⟩, rfl⟩ := hx
  exact Subgroup.subset_closure ⟨i, by simpa using hi, rfl⟩

section orderInProof_39

variable (hC : EpsilonUnivCondition)
include hC

lemma aDistinct_7 (a b : Order.DualNumberInProof (d + 2)) (h : cardIdentity_7 epsilonInProof a b = 1) :
    a ≠ 1 ∧ b ≠ 1 := by
  have h1 : epsilonInProof (1 : Order.DualNumberInProof (d + 2)) = 0 := by
    have := (hC d).inv 1
    rw [inv_one] at this
    omega
  refine ⟨fun ha => ?_, fun hb => ?_⟩
  · subst ha
    simp [cardIdentity_7, h1] at h
  · subst hb
    simp only [cardIdentity_7, mul_one, h1, (hC d).inv] at h
    omega

end orderInProof_39

section orderInProof_45

variable (hC : EpsilonUnivCondition)
include hC

lemma orderEqZero_4 : epsilonInProof (1 : Order.DualNumberInProof (d + 2)) = 0 := by
  have h := (hC d).inv 1
  rw [inv_one] at h
  linarith

lemma mulInvRevInvInvEq_2 (a b : Order.DualNumberInProof (d + 2)) : cardIdentity_7 epsilonInProof a b = -cardIdentity_7 epsilonInProof b a := by
  have h := (hC d).inv (b⁻¹ * a)
  rw [mul_inv_rev, inv_inv] at h
  unfold cardIdentity_7
  linarith

lemma valueEqZero_132 (a : Order.DualNumberInProof (d + 2)) : cardIdentity_7 epsilonInProof a a = 0 := by
  unfold cardIdentity_7
  rw [inv_mul_cancel, orderEqZero_4 hC]
  ring

lemma valueEqZero_424 (b : Order.DualNumberInProof (d + 2)) : cardIdentity_7 epsilonInProof 1 b = 0 := by
  unfold cardIdentity_7
  rw [inv_one, one_mul, orderEqZero_4 hC]
  ring

lemma valueEqZero_561 (a : Order.DualNumberInProof (d + 2)) : cardIdentity_7 epsilonInProof a 1 = 0 := by
  rw [mulInvRevInvInvEq_2 hC, valueEqZero_424 hC, neg_zero]

lemma unitLe (a b : Order.DualNumberInProof (d + 2)) :
    cardIdentity_7 epsilonInProof a b ≤ 1 ∧ -1 ≤ cardIdentity_7 epsilonInProof a b := by
  by_cases ha : a = 1
  · subst ha; rw [valueEqZero_424 hC]; omega
  by_cases hb : b = 1
  · subst hb; rw [valueEqZero_561 hC]; omega
  by_cases hab : a = b
  · subst hab; rw [valueEqZero_132 hC]; omega
  rcases (hC d).unit a b ha hb hab with h | h <;> omega

omit hC in
lemma addEqMul_9 (x y z : Order.DualNumberInProof (d + 2)) :
    cardIdentity_7 epsilonInProof x y + cardIdentity_7 epsilonInProof y z = cardIdentity_7 epsilonInProof x z + cardIdentity_7 epsilonInProof (x⁻¹ * y) (x⁻¹ * z) := by
  unfold cardIdentity_7
  have : (x⁻¹ * y)⁻¹ * (x⁻¹ * z) = y⁻¹ * z := by group
  rw [this]
  ring

lemma orderEqOne {x y z : Order.DualNumberInProof (d + 2)} (h₁ : cardIdentity_7 epsilonInProof x y = 1)
    (h₂ : cardIdentity_7 epsilonInProof y z = 1) : cardIdentity_7 epsilonInProof x z = 1 := by
  have h := addEqMul_9 x y z
  have b₁ := unitLe hC x z
  have b₂ := unitLe hC (x⁻¹ * y) (x⁻¹ * z)
  omega

end orderInProof_45

section Boundary

variable (hW : ForAllDataGenCondition) (ε : Fin (d + 2) → Sym2 V)
include hW

lemma uIdentity_12 (u : V) (x : Order.DualNumberInProof (d + 2)) (h : subalgebraMatrixInl ε u x = u) :
    subalgebraMatrixInl ε u x⁻¹ = u := by
  have := mulIdentity_445 hW ε u x x⁻¹
  rw [mul_inv_cancel, vIdentity_25 hW ε, h] at this
  exact this.symm

lemma hzUIdentity (S : Finset (Fin (d + 2))) (u : V) (j : ℤ) (y : Order.DualNumberInProof (d + 2))
    (hz : subalgebraMatrixInl ε u (cardLeAdd S ^ j) = u) (hy : subalgebraMvPolynomial ε S u y) : subalgebraMvPolynomial ε S u (cardLeAdd S ^ j * y) := by
  intro n hn
  apply hy (n - j)
  have hz' := uIdentity_12 hW ε u _ hz
  have := mulIdentity_1377 hW ε u (cardLeAdd S ^ j)⁻¹ _ _ 1 hz' hn
  rw [mul_one, mul_one, inv_mul_cancel_left, ← zpow_neg, ← zpow_add] at this
  rw [this, neg_add_eq_sub]

lemma hsplitZpowNatCast {m : ℕ} (hm : (Fintype.card V).factorial ∣ m) (S : Finset (Fin (d + 2)))
    (u : V) (y : Order.DualNumberInProof (d + 2)) (hy : subalgebraMvPolynomial ε S u y) : subalgebraMvPolynomial ε S u (y * cardLeAdd S ^ m) := by
  intro n hn
  apply hy (n - m)
  have hE : subalgebraMatrixInl ε u (y * cardLeAdd S ^ m) = subalgebraMatrixInl ε u (cardLeAdd S ^ n) := by
    rw [← arithmeticEq_14 hW ε u, hn, arithmeticEq_14 hW ε u]
  have hsplit : cardLeAdd S ^ n = cardLeAdd S ^ (n - m) * cardLeAdd S ^ m := by
    rw [← zpow_natCast, ← zpow_add, sub_add_cancel]
  rw [hsplit, mulIdentity_382 hW ε, mulIdentity_382 hW ε] at hn
  rw [hsplit, mulIdentity_445 hW ε, mulIdentity_445 hW ε, powEqV_3 hW ε m hm,
    powEqV_3 hW ε m hm] at hE
  rw [hE] at hn
  exact mul_right_cancel hn

end Boundary

lemma powIdentity_411 (hC : EpsilonUnivCondition) (hW : ForAllDataGenCondition) (pderivInProof_11 : MvPolynomialReflMoveIntegerCases)
    (ε : Fin (d + 2) → Sym2 V) (m : ℕ) (hm : (Fintype.card V).factorial ∣ m)
    (S : Finset (Fin (d + 2))) (u : V) (r : Order.DualNumberInProof (d + 2)) (hr : r ∈ intermediateFieldGt S) :
    endInProof_2 ε u ((cardLeAdd S ^ m)⁻¹ * r * cardLeAdd S ^ m) = endInProof_2 ε u r ∨
      cardIdentity_7 epsilonInProof (endInProof_2 ε u r) (endInProof_2 ε u ((cardLeAdd S ^ m)⁻¹ * r * cardLeAdd S ^ m)) = 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · left
    simp
  have hcu : subalgebraMatrixInl ε u (cardLeAdd S ^ m) = u := powEqV_3 hW ε m hm u _
  have hIsUnitEqIsUnitC : subalgebraMatrixInl ε u (cardLeAdd S ^ m)⁻¹ = u := powEqV hW ε m hm u _
  have hcSImpl : cardLeAdd S ∈ intermediateFieldGt S := unfoldSubgroupMem S
  have hmSImpl : ∀ k : ℕ, cardLeAdd S ^ k ∈ intermediateFieldGt S := fun k => pow_mem hcSImpl k
  by_cases hoff : subalgebraMvPolynomial ε S u r
  swap
  · left
    simp only [subalgebraMvPolynomial, not_forall, not_not] at hoff
    obtain ⟨n, hn⟩ := hoff
    rw [mulIdentity_1377 hW ε u _ _ _ _ hIsUnitEqIsUnitC hn]
    have : (cardLeAdd S ^ m)⁻¹ * cardLeAdd S ^ n * cardLeAdd S ^ m = cardLeAdd S ^ n := by
      rw [← zpow_natCast, ← zpow_neg, ← zpow_add, ← zpow_add]
      congr 1
      ring
    rw [this, hn]
  right
  have hPowEqZpowNatCast : subalgebraMatrixInl ε u (cardLeAdd S ^ (m : ℤ)) = u := by rw [zpow_natCast]; exact hcu
  have hPowIdentity_51 : ∀ y, subalgebraMvPolynomial ε S u y → subalgebraMvPolynomial ε S u (cardLeAdd S ^ m * y) := fun y hy => by
    have := hzUIdentity hW ε S u (m : ℤ) y hPowEqZpowNatCast hy
    rwa [zpow_natCast] at this
  have hPowIdentity_405 : subalgebraMvPolynomial ε S u (r * cardLeAdd S ^ m) := hsplitZpowNatCast hW ε hm S u r hoff
  have hiterImpl : ∀ k : ℕ, subalgebraMvPolynomial ε S u (cardLeAdd S ^ (m * k) * r) ∧ cardLeAdd S ^ (m * k) * r ∈ intermediateFieldGt S := by
    intro k
    induction k with
    | zero => simpa using ⟨hoff, hr⟩
    | succ k ih =>
      rw [show m * (k + 1) = m + m * k by ring, pow_add, mul_assoc]
      exact ⟨hPowIdentity_51 _ ih.1, mul_mem (hmSImpl m) ih.2⟩
  have hchain := (pderivInProof_11 d V ε S u).2 r hr hoff
  have hconj : ∀ g h, g ∈ intermediateFieldGt S → subalgebraMvPolynomial ε S u g → h ∈ intermediateFieldGt S → subalgebraMvPolynomial ε S u h → ∀ n : ℤ,
      subalgebraMatrixInl ε u (cardLeAdd S ^ n) = u → cardIdentity_7 epsilonInProof (endInProof_2 ε u (cardLeAdd S ^ n * g))
        (endInProof_2 ε u (cardLeAdd S ^ n * h)) = cardIdentity_7 epsilonInProof (endInProof_2 ε u g) (endInProof_2 ε u h) :=
    fun g h hg subringIdentity_58 hh hOLeH n hn => ((pderivInProof_11 d V ε S u).2 h hh hOLeH).2.2.2.2 g hg subringIdentity_58 n u hn
  have hpowImpl : ∀ k : ℕ, cardLeAdd S ^ (m * (k + 1)) * r = cardLeAdd S ^ (m : ℤ) * (cardLeAdd S ^ (m * k) * r) := by
    intro k
    rw [zpow_natCast, ← mul_assoc, ← pow_add, show m + m * k = m * (k + 1) by ring]
  have hstepImpl : ∀ k : ℕ, cardIdentity_7 epsilonInProof (endInProof_2 ε u (cardLeAdd S ^ (m * k) * r))
      (endInProof_2 ε u (cardLeAdd S ^ (m * (k + 1)) * r)) = cardIdentity_7 epsilonInProof (endInProof_2 ε u r) (endInProof_2 ε u (cardLeAdd S ^ m * r)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [hpowImpl k, hpowImpl (k + 1), hconj _ _ (hiterImpl k).2 (hiterImpl k).1 (hiterImpl (k + 1)).2 (hiterImpl (k + 1)).1 _ hPowEqZpowNatCast, ih]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hchain.2.2.2.1 r)
  have hfarImpl := hN (m * (N + 1)) (by nlinarith)
  have hr1 : endInProof_2 ε u r ≠ 1 := by
    have := hoff 0
    rwa [zpow_zero, oneIdentity_93 hW ε] at this
  have hPowDistinct_4 : endInProof_2 ε u (cardLeAdd S ^ m * r) ≠ 1 := by
    have := hPowIdentity_51 r hoff 0
    rwa [zpow_zero, oneIdentity_93 hW ε] at this
  have hback : cardIdentity_7 epsilonInProof (endInProof_2 ε u (cardLeAdd S ^ m * r)) (endInProof_2 ε u r) = 1 := by
    rcases (unitLe hC (endInProof_2 ε u r) (endInProof_2 ε u (cardLeAdd S ^ m * r))) with ⟨hb1, hb2⟩
    by_cases hs1 : cardIdentity_7 epsilonInProof (endInProof_2 ε u r) (endInProof_2 ε u (cardLeAdd S ^ m * r)) = 1
    · exfalso
      have hallImpl : ∀ k : ℕ, cardIdentity_7 epsilonInProof (endInProof_2 ε u r) (endInProof_2 ε u (cardLeAdd S ^ (m * (k + 1)) * r)) = 1 := by
        intro k
        induction k with
        | zero => simpa using hs1
        | succ k ih => exact orderEqOne hC ih ((hstepImpl (k + 1)).trans hs1)
      have := hallImpl N
      rw [mulInvRevInvInvEq_2 hC, hfarImpl] at this
      omega
    by_cases hs0 : cardIdentity_7 epsilonInProof (endInProof_2 ε u r) (endInProof_2 ε u (cardLeAdd S ^ m * r)) = 0
    · exfalso
      have heq : endInProof_2 ε u r = endInProof_2 ε u (cardLeAdd S ^ m * r) := by
        by_contra hNeInProof
        rcases (hC d).unit _ _ hr1 hPowDistinct_4 hNeInProof with h | h <;> omega
      have hallImpl : ∀ k : ℕ, endInProof_2 ε u (cardLeAdd S ^ (m * k) * r) = endInProof_2 ε u r := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [show m * (k + 1) = m + m * k by ring, pow_add, mul_assoc]
          have := mulIdentity_1377 hW ε u (cardLeAdd S ^ m) _ _ 1 hcu ih
          rw [mul_one, mul_one] at this
          rw [this, heq]
      rw [hallImpl, valueEqZero_132 hC] at hfarImpl
      omega
    rw [mulInvRevInvInvEq_2 hC]
    omega
  have hfwdImpl := (hchain.2.2.1 m hm0).2
  have htrans := orderEqOne hC hback hfwdImpl
  have hfin := hconj (cardLeAdd S ^ m * r) (r * cardLeAdd S ^ m) (mul_mem (hmSImpl m) hr) (hPowIdentity_51 r hoff)
    (mul_mem hr (hmSImpl m)) hPowIdentity_405 (-(m : ℤ)) (by rw [zpow_neg, zpow_natCast]; exact hIsUnitEqIsUnitC)
  rw [zpow_neg, zpow_natCast, inv_mul_cancel_left, ← mul_assoc] at hfin
  rw [hfin]
  exact htrans

end Arithmetic.MilnorWood.TranspositionSystems.BoundaryWalkTheory
