import P.AbcPolynomialMethod.FinalStage.ArithmeticSubmoduleMatrixCondition

section

noncomputable section

namespace ExplicitBounds.SharpInequalityReduction.IntermediateFieldFiniteDimensional_6
open ExplicitBounds.SharpInequalityReduction MvPolynomial

section House

variable {X s : ℕ}

private theorem mulBoundInProof_153 (hX : 2 ≤ X) {r : ℝ} (hr : 1 ≤ r) : (2 : ℝ) ≤ X * r := by
  have : (2 : ℝ) ≤ X := by exact_mod_cast hX
  nlinarith

theorem numberFieldEqZero_2 (hX : 2 ≤ X) (b : ℕ) : DerivationMvPolynomialCondition X b (0 : integralClosureIntermediateField s) := by
  intro χ r hr _
  rw [map_zero, norm_zero]
  exact pow_nonneg (by linarith [mulBoundInProof_153 hX hr]) b

theorem numberFieldEqOne_2 (hX : 2 ≤ X) (b : ℕ) : DerivationMvPolynomialCondition X b (1 : integralClosureIntermediateField s) := by
  intro χ r hr _
  rw [map_one, norm_one]
  exact one_le_pow₀ (by linarith [mulBoundInProof_153 hX hr])

theorem houseEqN_2 (hX : 2 ≤ X) (n : ℕ) : DerivationMvPolynomialCondition X n (n : integralClosureIntermediateField s) := by
  intro χ r hr _
  rw [map_natCast, Complex.norm_natCast]
  calc (n : ℝ) ≤ 2 ^ n := by exact_mod_cast n.lt_two_pow_self.le
    _ ≤ (X * r) ^ n := pow_le_pow_left₀ (by norm_num) (mulBoundInProof_153 hX hr) n

theorem mvPolynomialTotalDegreeC {b : ℕ} (c : ℤ) (hc : c.natAbs ≤ X ^ b) : DerivationMvPolynomialCondition X b (c : integralClosureIntermediateField s) := by
  intro χ r hr _
  rw [map_intCast, Complex.norm_intCast]
  have hc' : |(c : ℝ)| ≤ (X : ℝ) ^ b := by
    have hcImpl : ((c.natAbs : ℕ) : ℝ) ≤ ((X ^ b : ℕ) : ℝ) := by exact_mod_cast hc
    simpa [Nat.cast_natAbs, Int.cast_abs] using hcImpl
  exact hc'.trans <|
    pow_le_pow_left₀ (Nat.cast_nonneg _) (le_mul_of_one_le_right (Nat.cast_nonneg _) hr) b

variable (hH : MaxDerivationCondition) (hX : 2 ≤ X)
include hH hX

theorem lmulInProof {a b : ℕ} {y : integralClosureIntermediateField s} (h : DerivationMvPolynomialCondition X a y) (hab : a ≤ b) : DerivationMvPolynomialCondition X b y :=
  (hH s X a b y y hX).1 h hab

theorem numberFieldIdentity_2 {b : ℕ} {y : integralClosureIntermediateField s} (h : DerivationMvPolynomialCondition X b y) : DerivationMvPolynomialCondition X b (-y) :=
  (hH s X b b y y hX).2.1 h

theorem maxInProof_41 {a b : ℕ} {y y' : integralClosureIntermediateField s} (h : DerivationMvPolynomialCondition X a y) (h' : DerivationMvPolynomialCondition X b y') :
    DerivationMvPolynomialCondition X (max a b + 1) (y + y') :=
  (hH s X a b y y' hX).2.2.1 h h'

theorem lmulInProof_2 {a b : ℕ} {y y' : integralClosureIntermediateField s} (h : DerivationMvPolynomialCondition X a y) (h' : DerivationMvPolynomialCondition X b y') :
    DerivationMvPolynomialCondition X (a + b) (y * y') :=
  (hH s X a b y y' hX).2.2.2.1 h h'

theorem derivationInProof_31 {b : ℕ} {P : mvPolynomialFractionRing_2 s} (h : MatrixDerivationCondition X b P) : DerivationMvPolynomialCondition X b (derivationInProof_4 P) :=
  (hH s X 0 b 0 0 hX).2.2.2.2.1 P h

theorem powSuccSuccMul {b : ℕ} {y : integralClosureIntermediateField s} (h : DerivationMvPolynomialCondition X b y) (k : ℕ) : DerivationMvPolynomialCondition X (k * b) (y ^ k) := by
  induction k with
  | zero => simpa using numberFieldEqOne_2 (s := s) hX 0
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact lmulInProof_2 hH hX ih h

theorem cardMembership_8 {ι : Type*} (t : Finset ι) (g : ι → integralClosureIntermediateField s) {a : ℕ}
    (h : ∀ i ∈ t, DerivationMvPolynomialCondition X a (g i)) : DerivationMvPolynomialCondition X (t.card * (a + 1)) (∑ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using numberFieldEqZero_2 (s := s) hX 0
  | insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    refine lmulInProof hH hX (maxInProof_41 hH hX (h j (t.mem_insert_self j))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))) ?_
    rw [Nat.succ_mul]
    omega

end House

section Fraction

variable {X s : ℕ} {K : intermediateFieldInProof_17 s}

theorem isHomogeneousNeAeval_2 (hX : 2 ≤ X) {b : ℕ} (y : integralClosureIntermediateField s) (hy : (y : algebraicClosureIntegralClosure s) ∈ K)
    (h : DerivationMvPolynomialCondition X b y) :
    ArithmeticSubmoduleMatrixCondition X b (⟨y, hy⟩ : K) :=
  ⟨y, 1, hy, by simp, h, numberFieldEqOne_2 hX b, one_ne_zero, by simp⟩

theorem oneNeZeroInProof_5 (hX : 2 ≤ X) (b : ℕ) : ArithmeticSubmoduleMatrixCondition X b (0 : K) :=
  ⟨0, 1, by simp, by simp, numberFieldEqZero_2 hX b, numberFieldEqOne_2 hX b, one_ne_zero, by simp⟩

theorem oneMemOneNeZero (hX : 2 ≤ X) (b : ℕ) : ArithmeticSubmoduleMatrixCondition X b (1 : K) :=
  ⟨1, 1, by simp, by simp, numberFieldEqOne_2 hX b, numberFieldEqOne_2 hX b, one_ne_zero, by simp⟩

theorem oneNeZeroInProof_7 (hX : 2 ≤ X) {b : ℕ} (c : ℤ) (hc : c.natAbs ≤ X ^ b) : ArithmeticSubmoduleMatrixCondition X b (c : K) :=
  ⟨c, 1, by simp, by simp, mvPolynomialTotalDegreeC c hc, numberFieldEqOne_2 hX b, one_ne_zero, by simp⟩

variable (hH : MaxDerivationCondition) (hX : 2 ≤ X)
include hH hX

theorem ncardLeNcardToFiniteMap {a b : ℕ} {f : K} (h : ArithmeticSubmoduleMatrixCondition X a f) (hab : a ≤ b) : ArithmeticSubmoduleMatrixCondition X b f :=
  let ⟨y, z, hy, hz, fractionInProof, hHsizeIdentity_2, hz0Impl, he⟩ := h
  ⟨y, z, hy, hz, lmulInProof hH hX fractionInProof hab, lmulInProof hH hX hHsizeIdentity_2 hab, hz0Impl, he⟩

theorem valueEqZero_262 {b : ℕ} {f : K} (h : ArithmeticSubmoduleMatrixCondition X b f) : ArithmeticSubmoduleMatrixCondition X b (-f) := by
  obtain ⟨y, z, hy, hz, fractionInProof, hHsizeIdentity_2, hz0Impl, he⟩ := h
  refine ⟨-y, z, by simpa using K.neg_mem hy, hz, numberFieldIdentity_2 hH hX fractionInProof, hHsizeIdentity_2, hz0Impl, ?_⟩
  push_cast
  linear_combination -he

theorem mulDistinct_6 {a c : ℕ} {f g : K} (h : ArithmeticSubmoduleMatrixCondition X a f) (h' : ArithmeticSubmoduleMatrixCondition X c g) :
    ArithmeticSubmoduleMatrixCondition X (a + c) (f * g) := by
  obtain ⟨y, z, hy, hz, fractionInProof, hHsizeIdentity_2, hz0Impl, he⟩ := h
  obtain ⟨y', z', hy', hz', hAddEqBy_9, hNotLtIdentity, hLogEqBy_6, heImpl⟩ := h'
  refine ⟨y * y', z * z', by simpa using K.mul_mem hy hy', by simpa using K.mul_mem hz hz',
    lmulInProof_2 hH hX fractionInProof hAddEqBy_9, lmulInProof_2 hH hX hHsizeIdentity_2 hNotLtIdentity, mul_ne_zero hz0Impl hLogEqBy_6, ?_⟩
  push_cast
  linear_combination ((g : algebraicClosureIntegralClosure s) * z') * he + (y : algebraicClosureIntegralClosure s) * heImpl

theorem addDistinct_3 {a c : ℕ} {f g : K} (h : ArithmeticSubmoduleMatrixCondition X a f) (h' : ArithmeticSubmoduleMatrixCondition X c g) :
    ArithmeticSubmoduleMatrixCondition X (a + c + 1) (f + g) := by
  obtain ⟨y, z, hy, hz, fractionInProof, hHsizeIdentity_2, hz0Impl, he⟩ := h
  obtain ⟨y', z', hy', hz', hAddEqBy_9, hNotLtIdentity, hLogEqBy_6, heImpl⟩ := h'
  have hnum := maxInProof_41 hH hX (lmulInProof_2 hH hX fractionInProof hNotLtIdentity) (lmulInProof_2 hH hX hHsizeIdentity_2 hAddEqBy_9)
  rw [max_self] at hnum
  refine ⟨y * z' + z * y', z * z', by simpa using K.add_mem (K.mul_mem hy hz') (K.mul_mem hz hy'),
    by simpa using K.mul_mem hz hz', hnum, lmulInProof hH hX (lmulInProof_2 hH hX hHsizeIdentity_2 hNotLtIdentity) (by omega),
    mul_ne_zero hz0Impl hLogEqBy_6, ?_⟩
  push_cast
  linear_combination (z' : algebraicClosureIntegralClosure s) * he + (z : algebraicClosureIntegralClosure s) * heImpl

omit hH in
theorem invZeroHf {b : ℕ} {f : K} (h : ArithmeticSubmoduleMatrixCondition X b f) : ArithmeticSubmoduleMatrixCondition X b f⁻¹ := by
  obtain rfl | hf := eq_or_ne f 0
  · simpa using oneNeZeroInProof_5 hX b
  obtain ⟨y, z, hy, hz, fractionInProof, hHsizeIdentity_2, hz0Impl, he⟩ := h
  have hf' : (f : algebraicClosureIntegralClosure s) ≠ 0 := by simpa using hf
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp [hf, hz0Impl] at he
  refine ⟨z, y, hz, hy, hHsizeIdentity_2, fractionInProof, hy0, ?_⟩
  rw [← he, IntermediateField.coe_inv, inv_mul_cancel_left₀ hf']

theorem cardMembership_17 {ι : Type*} (t : Finset ι) (g : ι → K) {a : ℕ} (h : ∀ i ∈ t, ArithmeticSubmoduleMatrixCondition X a (g i)) :
    ArithmeticSubmoduleMatrixCondition X (t.card * (a + 1)) (∑ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using oneNeZeroInProof_5 (K := K) hX 0
  | insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    exact ncardLeNcardToFiniteMap hH hX (addDistinct_3 hH hX (h j (t.mem_insert_self j))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))) (le_of_eq (by ring))

theorem cardMembership_20 {ι : Type*} (t : Finset ι) (g : ι → K) {a : ℕ} (h : ∀ i ∈ t, ArithmeticSubmoduleMatrixCondition X a (g i)) :
    ArithmeticSubmoduleMatrixCondition X (t.card * a) (∏ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using oneMemOneNeZero (K := K) hX 0
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, Nat.succ_mul, add_comm]
    exact mulDistinct_6 hH hX (h j (t.mem_insert_self j))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem succPowSucc_14 {a : ℕ} {f : K} (h : ArithmeticSubmoduleMatrixCondition X a f) (k : ℕ) : ArithmeticSubmoduleMatrixCondition X (k * a) (f ^ k) := by
  induction k with
  | zero => simpa using oneMemOneNeZero (K := K) hX 0
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact mulDistinct_6 hH hX ih h

theorem unitsEqOneOr {a : ℕ} {f : K} (h : ArithmeticSubmoduleMatrixCondition X a f) (u : ℤˣ) : ArithmeticSubmoduleMatrixCondition X a (u • f) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using h
  · simpa using valueEqZero_262 hH hX h

end Fraction

end ExplicitBounds.SharpInequalityReduction.IntermediateFieldFiniteDimensional_6
