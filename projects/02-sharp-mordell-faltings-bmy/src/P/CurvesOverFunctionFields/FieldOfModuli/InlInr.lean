import P.CurvesOverFunctionFields.FieldOfModuli.TrdegFrame
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

namespace Arithmetic.FunctionFieldCurves.FieldOfModuli.DvdOfDvdMulLeftBotNeCoeTheory

open Arithmetic.FunctionFieldCurves Arithmetic.FunctionFieldCurves.FieldOfModuli

theorem addIff_20 {a b : ℕ} {p : ℕ × ℕ} :
    p ∈ finitePlaceEqFinrank a b ↔ (p.1 < b + 1 ∧ p.2 < a) ∧ a * p.1 + b * p.2 ≤ a * b := by
  simp [finitePlaceEqFinrank, Finset.mem_filter, Finset.mem_product]

theorem addIffLtSuccSelfMem {a b : ℕ} (ha : 0 < a) : (b, 0) ∈ finitePlaceEqFinrank a b := by
  rw [addIff_20]
  exact ⟨⟨Nat.lt_succ_self b, ha⟩, by simp⟩

theorem minLtAdd {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {p : ℕ × ℕ} (hp : p ∈ finitePlaceEqFinrank a b) (hNeInProof : p ≠ (b, 0)) {v w : ℤ} (hvImpl : v < 0) :
    min ((a : ℤ) * w) ((b : ℤ) * v) < (p.1 : ℤ) * v + (p.2 : ℤ) * w := by
  obtain ⟨⟨-, hj⟩, hw⟩ := addIff_20.mp hp
  obtain ⟨i, j⟩ := p
  simp only at hj hw ⊢
  have hlt : a * i + b * j < a * b := by
    rcases lt_or_eq_of_le hw with h | h
    · exact h
    exfalso
    have hdvd : a ∣ b * j := ⟨b - i, by rw [Nat.mul_sub, ← h]; omega⟩
    have hj0 : j = 0 := Nat.eq_zero_of_dvd_of_lt (hab.dvd_of_dvd_mul_left hdvd) hj
    subst hj0
    have : i = b := by
      simp only [mul_zero, add_zero] at h
      exact Nat.eq_of_mul_eq_mul_left ha h
    exact hNeInProof (by rw [this])
  have hlt' : (a : ℤ) * i + b * j < a * b := by exact_mod_cast hlt
  set M := min ((a : ℤ) * w) ((b : ℤ) * v) with hM
  have h1 : M ≤ a * w := min_le_left _ _
  have h2 : M ≤ b * v := min_le_right _ _
  have hbv : (b : ℤ) * v < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast hb) hvImpl
  have hM0Impl : M < 0 := lt_of_le_of_lt h2 hbv
  have e1 : ((a : ℤ) * i) * M ≤ ((a : ℤ) * i) * (b * v) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have e2 : ((b : ℤ) * j) * M ≤ ((b : ℤ) * j) * (a * w) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have e3Impl : ((a : ℤ) * b) * M < ((a : ℤ) * i + b * j) * M := mul_lt_mul_of_neg_right hlt' hM0Impl
  have hAlgebraMapNeHv : (0 : ℤ) < a * b := by positivity
  by_contra hcon
  have hcon' := not_lt.mp hcon
  nlinarith

theorem mulLtAdd_5 {a b : ℕ} {p : ℕ × ℕ} (hp : p ∈ finitePlaceEqFinrank a b) {v w : ℤ}
    (hvImpl : 0 ≤ v) (hw : w < 0) : (a : ℤ) * w < (p.1 : ℤ) * v + (p.2 : ℤ) * w := by
  have hj : (p.2 : ℤ) < a := by exact_mod_cast (addIff_20.mp hp).1.2
  have hi : (0 : ℤ) ≤ (p.1 : ℤ) * v := mul_nonneg (by positivity) hvImpl
  nlinarith

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]

theorem valuationIdentityIdentity_131 (hM : PlaceValuationIdentityCondition_2) (P : PlaceImpl k F) {y : F} {j : ℕ} (h : y ≠ 0 ∨ j = 0) :
    P.valuationIdentity (y ^ j) = j * P.valuationIdentity y := by
  rcases h with h | h
  · exact P.orderIdentity_3 hM h j
  · subst h
    simp [P.valuationIdentityIffExp hM]

theorem algebraMapInProof_104 (hM : PlaceValuationIdentityCondition_2) (hC : PlaceValuationIdentityCondition_3) (P : PlaceImpl k F) {x y : F} (hx : x ≠ 0)
    (c : k) (i j : ℕ) {n : ℤ} (hn : (y ≠ 0 ∨ j = 0) → n ≤ i * P.valuationIdentity x + j * P.valuationIdentity y) :
    P.oneLeFinrank n (algebraMap k F c * x ^ i * y ^ j) := by
  by_cases hc : c = 0
  · exact Or.inl (by simp [hc])
  by_cases hy : y = 0 ∧ j ≠ 0
  · exact Or.inl (by simp [hy.1, zero_pow hy.2])
  have h' : y ≠ 0 ∨ j = 0 := by tauto
  have hyjImpl : y ^ j ≠ 0 := by
    rcases h' with h' | h'
    · exact pow_ne_zero j h'
    · simp [h']
  refine Or.inr ?_
  rw [mul_assoc, P.valuationIdentityIdentity_7 hM hC hc, hM k F P _ _ (pow_ne_zero i hx) hyjImpl,
    P.orderIdentity_3 hM hx, valuationIdentityIdentity_131 hM P h']
  exact hn h'

theorem addNeZero_43 (hM : PlaceValuationIdentityCondition_2) (P : PlaceImpl k F) {u s : F} (hu : u ≠ 0)
    (hs : P.oneLeFinrank (P.valuationIdentity u + 1) s) : u + s ≠ 0 := by
  intro h
  have hus : u = -s := eq_neg_of_add_eq_zero_left h
  have := P.unfoldMapNeg hM hs
  rw [← hus] at this
  have := (P.valuationIdentityIff hu).mp this
  omega

variable {a b : ℕ} {c : ℕ × ℕ → k}

omit [IrreducibleSubmoduleCondition k F] in
theorem mvPolynomialEqAlgebraMap_18 (x y : F) :
    MvPolynomial.aeval ![x, y] (finsuppEqAdd a b c) =
      y ^ a + ∑ p ∈ finitePlaceEqFinrank a b, algebraMap k F (c p) * x ^ p.1 * y ^ p.2 := by
  simp [finsuppEqAdd, map_sum]

theorem valuationIdentityIdentity_49 (h : CardInjectiveSupportMonomialPrimes) (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hc : c (b, 0) ≠ 0) {x y : F} (hx : x ≠ 0)
    (heq : y ^ a + ∑ p ∈ finitePlaceEqFinrank a b, algebraMap k F (c p) * x ^ p.1 * y ^ p.2 = 0)
    (P : PlaceImpl k F) (hP : P.valuationIdentity x < 0) : (a : ℤ) * P.valuationIdentity y = b * P.valuationIdentity x := by
  have hM := h.unfoldVAdd
  have hC := h.ratFunc
  have hA := h.addValuationWithTop
  by_contra hNeInProof
  rw [← Finset.add_sum_erase _ _ (addIffLtSuccSelfMem ha), pow_zero, mul_one] at heq
  dsimp only at heq
  set T := ∑ p ∈ (finitePlaceEqFinrank a b).erase (b, 0), algebraMap k F (c p) * x ^ p.1 * y ^ p.2 with hT
  have hLeTransIdentity_9 : P.oneLeFinrank (min ((a : ℤ) * P.valuationIdentity y) ((b : ℤ) * P.valuationIdentity x) + 1) T := by
    refine P.sumMembership hA _ _ _ fun p hp => algebraMapInProof_104 hM hC P hx _ _ _ fun _ => ?_
    exact minLtAdd ha hb hab (Finset.mem_of_mem_erase hp)
      (Finset.ne_of_mem_erase hp) hP
  have hcx : algebraMap k F (c (b, 0)) * x ^ b ≠ 0 :=
    mul_ne_zero ((map_ne_zero _).mpr hc) (pow_ne_zero _ hx)
  have hValuationIdentityIdentity_26 : P.valuationIdentity (algebraMap k F (c (b, 0)) * x ^ b) = b * P.valuationIdentity x := by
    rw [P.valuationIdentityIdentity_7 hM hC hc, P.orderIdentity_3 hM hx]
  rcases lt_or_gt_of_ne hNeInProof with hlt | hlt
  ·
    have hy : y ≠ 0 := by
      rintro rfl
      have := P.valuationEqWithZero
      rw [this] at hlt
      have : (b : ℤ) * P.valuationIdentity x < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast hb) hP
      omega
    have hya : P.valuationIdentity (y ^ a) = a * P.valuationIdentity y := P.orderIdentity_3 hM hy a
    refine addNeZero_43 hM P (u := y ^ a) (s := algebraMap k F (c (b, 0)) * x ^ b + T)
      (pow_ne_zero a hy) ?_ (by linear_combination heq)
    rw [hya]
    refine hA k F P _ _ _ (Or.inr (by rw [hValuationIdentityIdentity_26]; omega)) ?_
    rwa [min_eq_left hlt.le] at hLeTransIdentity_9
  ·
    refine addNeZero_43 hM P (s := y ^ a + T) hcx ?_ (by linear_combination heq)
    rw [hValuationIdentityIdentity_26]
    refine hA k F P _ _ _ ?_ ?_
    · by_cases hy : y = 0
      · exact Or.inl (by simp [hy, ha.ne'])
      · exact Or.inr (by rw [P.orderIdentity_3 hM hy]; omega)
    · rwa [min_eq_right hlt.le] at hLeTransIdentity_9

theorem inlInr_89 (h : CardInjectiveSupportMonomialPrimes) {x y : F} (hx : x ≠ 0)
    (heq : y ^ a + ∑ p ∈ finitePlaceEqFinrank a b, algebraMap k F (c p) * x ^ p.1 * y ^ p.2 = 0)
    (P : PlaceImpl k F) (hP : 0 ≤ P.valuationIdentity x) : P.oneLeFinrank 0 y := by
  have hM := h.unfoldVAdd
  by_cases hy : y = 0
  · exact Or.inl hy
  refine Or.inr (not_lt.mp fun hw => addNeZero_43 hM P (pow_ne_zero a hy) ?_ heq)
  rw [P.orderIdentity_3 hM hy]
  refine P.sumMembership h.addValuationWithTop _ _ _ fun p hp => algebraMapInProof_104 hM h.ratFunc P hx _ _ _ fun _ => ?_
  have := mulLtAdd_5 hp hP hw
  omega

end Arithmetic.FunctionFieldCurves.FieldOfModuli.DvdOfDvdMulLeftBotNeCoeTheory
