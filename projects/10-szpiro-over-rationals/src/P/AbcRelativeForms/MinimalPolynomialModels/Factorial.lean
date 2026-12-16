module
public import P.AbcRelativeForms.MinimalPolynomialModels.MonotoneConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.NumberFieldSide.FractionDerivTheory
open Arithmetic.WittVectorMethod.NumberFieldSide MvPolynomial

section House
variable {X s : ℕ}

theorem mulBoundInProof_153 (hX : 2 ≤ X) {r : ℝ} (hr : 1 ≤ r) : (2 : ℝ) ≤ X * r := by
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
  calc (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    _ ≤ (X * r) ^ n := pow_le_pow_left₀ (by norm_num) (mulBoundInProof_153 hX hr) n

theorem mvPolynomialTotalDegreeC {b : ℕ} (c : ℤ) (hc : c.natAbs ≤ X ^ b) : DerivationMvPolynomialCondition X b (c : integralClosureIntermediateField s) := by
  intro χ r hr _
  rw [map_intCast, Complex.norm_intCast]
  have h1 : |(c : ℝ)| ≤ (X : ℝ) ^ b := by
    have : ((c.natAbs : ℕ) : ℝ) ≤ ((X ^ b : ℕ) : ℝ) := by exact_mod_cast hc
    simpa [Nat.cast_natAbs, Int.cast_abs] using this
  exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_mul_of_one_le_right (Nat.cast_nonneg _) hr) b)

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

theorem cardMembership_8 {ι : Type*} (t : Finset ι) (g : ι → integralClosureIntermediateField s) {a : ℕ} (h : ∀ i ∈ t, DerivationMvPolynomialCondition X a (g i)) :
    DerivationMvPolynomialCondition X (t.card * (a + 1)) (∑ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using numberFieldEqZero_2 (s := s) hX 0
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    have := maxInProof_41 hH hX (h j (Finset.mem_insert_self j t)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact lmulInProof hH hX this (by rw [Nat.succ_mul]; omega)

end House

section Fraction
variable {X s : ℕ} {K : intermediateFieldInProof_17 s}

theorem isHomogeneousNeAeval_2 (hX : 2 ≤ X) {b : ℕ} (y : integralClosureIntermediateField s) (hy : (y : algebraicClosureIntegralClosure s) ∈ K) (h : DerivationMvPolynomialCondition X b y) :
    ArithmeticSubmoduleMatrixCondition X b (⟨y, hy⟩ : K) :=
  ⟨y, 1, hy, by simp, h, numberFieldEqOne_2 hX b, one_ne_zero, by simp⟩

theorem oneNeZeroInProof_5 (hX : 2 ≤ X) (b : ℕ) : ArithmeticSubmoduleMatrixCondition X b (0 : K) :=
  ⟨0, 1, by simp, by simp, numberFieldEqZero_2 hX b, numberFieldEqOne_2 hX b, one_ne_zero,
    by simp⟩

theorem oneMemOneNeZero (hX : 2 ≤ X) (b : ℕ) : ArithmeticSubmoduleMatrixCondition X b (1 : K) :=
  ⟨1, 1, by simp, by simp, numberFieldEqOne_2 hX b, numberFieldEqOne_2 hX b, one_ne_zero,
    by simp⟩

theorem oneNeZeroInProof_7 (hX : 2 ≤ X) {b : ℕ} (c : ℤ) (hc : c.natAbs ≤ X ^ b) : ArithmeticSubmoduleMatrixCondition X b (c : K) :=
  ⟨(c : integralClosureIntermediateField s), 1, by simp, by simp, mvPolynomialTotalDegreeC c hc,
    numberFieldEqOne_2 hX b, one_ne_zero, by simp⟩

variable (hH : MaxDerivationCondition) (hX : 2 ≤ X)
include hH hX

theorem ncardLeNcardToFiniteMap {a b : ℕ} {f : K} (h : ArithmeticSubmoduleMatrixCondition X a f) (hab : a ≤ b) : ArithmeticSubmoduleMatrixCondition X b f := by
  obtain ⟨y, z, hy, hz, fractionInProof, hHsizeIdentity_2, hz0Impl, he⟩ := h
  exact ⟨y, z, hy, hz, lmulInProof hH hX fractionInProof hab, lmulInProof hH hX hHsizeIdentity_2 hab, hz0Impl, he⟩

theorem valueEqZero_262 {b : ℕ} {f : K} (h : ArithmeticSubmoduleMatrixCondition X b f) : ArithmeticSubmoduleMatrixCondition X b (-f) := by
  obtain ⟨y, z, hy, hz, fractionInProof, hHsizeIdentity_2, hz0Impl, he⟩ := h
  refine ⟨-y, z, by simpa using K.neg_mem hy, hz, numberFieldIdentity_2 hH hX fractionInProof, hHsizeIdentity_2, hz0Impl, ?_⟩
  push_cast
  linear_combination -he

theorem mulDistinct_6 {a c : ℕ} {f g : K} (h : ArithmeticSubmoduleMatrixCondition X a f) (h' : ArithmeticSubmoduleMatrixCondition X c g) : ArithmeticSubmoduleMatrixCondition X (a + c) (f * g) := by
  obtain ⟨y, z, hy, hz, fractionInProof, hHsizeIdentity_2, hz0Impl, he⟩ := h
  obtain ⟨y', z', hy', hz', hAddEqBy_9, hNotLtIdentity, hLogEqBy_6, heImpl⟩ := h'
  refine ⟨y * y', z * z', by simpa using K.mul_mem hy hy', by simpa using K.mul_mem hz hz',
    lmulInProof_2 hH hX fractionInProof hAddEqBy_9, lmulInProof_2 hH hX hHsizeIdentity_2 hNotLtIdentity, mul_ne_zero hz0Impl hLogEqBy_6, ?_⟩
  push_cast
  linear_combination ((g : algebraicClosureIntegralClosure s) * (z' : algebraicClosureIntegralClosure s)) * he + (y : algebraicClosureIntegralClosure s) * heImpl

theorem addDistinct_3 {a c : ℕ} {f g : K} (h : ArithmeticSubmoduleMatrixCondition X a f) (h' : ArithmeticSubmoduleMatrixCondition X c g) : ArithmeticSubmoduleMatrixCondition X (a + c + 1) (f + g) := by
  obtain ⟨y, z, hy, hz, fractionInProof, hHsizeIdentity_2, hz0Impl, he⟩ := h
  obtain ⟨y', z', hy', hz', hAddEqBy_9, hNotLtIdentity, hLogEqBy_6, heImpl⟩ := h'
  have h1 : DerivationMvPolynomialCondition X (a + c) (y * z') := lmulInProof_2 hH hX fractionInProof hNotLtIdentity
  have h2 : DerivationMvPolynomialCondition X (a + c) (y' * z) := by rw [add_comm]; exact lmulInProof_2 hH hX hAddEqBy_9 hHsizeIdentity_2
  have h3 := maxInProof_41 hH hX h1 h2
  rw [max_self] at h3
  refine ⟨y * z' + y' * z, z * z', by simpa using K.add_mem (K.mul_mem hy hz') (K.mul_mem hy' hz),
    by simpa using K.mul_mem hz hz', h3, lmulInProof hH hX (lmulInProof_2 hH hX hHsizeIdentity_2 hNotLtIdentity) (by omega),
    mul_ne_zero hz0Impl hLogEqBy_6, ?_⟩
  push_cast
  linear_combination (z' : algebraicClosureIntegralClosure s) * he + (z : algebraicClosureIntegralClosure s) * heImpl

omit hH in
theorem invZeroHf {b : ℕ} {f : K} (h : ArithmeticSubmoduleMatrixCondition X b f) : ArithmeticSubmoduleMatrixCondition X b f⁻¹ := by
  by_cases hf : f = 0
  · rw [hf, inv_zero]; exact oneNeZeroInProof_5 hX b
  obtain ⟨y, z, hy, hz, fractionInProof, hHsizeIdentity_2, hz0Impl, he⟩ := h
  have hf' : (f : algebraicClosureIntegralClosure s) ≠ 0 := by simpa using hf
  have hz' : (z : algebraicClosureIntegralClosure s) ≠ 0 := by simpa using hz0Impl
  have hy0 : y ≠ 0 := by
    intro hy0
    rw [hy0] at he
    simp only [ZeroMemClass.coe_zero] at he
    exact mul_ne_zero hf' hz' he
  refine ⟨z, y, hz, hy, hHsizeIdentity_2, fractionInProof, hy0, ?_⟩
  rw [← he, IntermediateField.coe_inv, ← mul_assoc, inv_mul_cancel₀ hf', one_mul]

theorem cardMembership_17 {ι : Type*} (t : Finset ι) (g : ι → K) {a : ℕ} (h : ∀ i ∈ t, ArithmeticSubmoduleMatrixCondition X a (g i)) :
    ArithmeticSubmoduleMatrixCondition X (t.card * (a + 1)) (∑ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using oneNeZeroInProof_5 (K := K) hX 0
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    have := addDistinct_3 hH hX (h j (Finset.mem_insert_self j t)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact ncardLeNcardToFiniteMap hH hX this (le_of_eq (by ring))

theorem cardMembership_20 {ι : Type*} (t : Finset ι) (g : ι → K) {a : ℕ} (h : ∀ i ∈ t, ArithmeticSubmoduleMatrixCondition X a (g i)) :
    ArithmeticSubmoduleMatrixCondition X (t.card * a) (∏ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using oneMemOneNeZero (K := K) hX 0
  | @insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have := mulDistinct_6 hH hX (h j (Finset.mem_insert_self j t)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact ncardLeNcardToFiniteMap hH hX this (le_of_eq (by ring))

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

section Deriv
variable {s : ℕ}

abbrev evalRingHomInProof_3 (K : intermediateFieldInProof_17 s) : mvPolynomialFractionRing_2 s →+* K :=
  (algebraMap (fractionRingAlgebraicClosure s) K).comp (algebraMap (mvPolynomialFractionRing_2 s) (fractionRingAlgebraicClosure s))

theorem derivationIdentity_107 (K : intermediateFieldInProof_17 s) (c : mvPolynomialFractionRing_2 s) :
    ((evalRingHomInProof_3 K c : K) : algebraicClosureIntegralClosure s) = ((derivationInProof_4 c : integralClosureIntermediateField s) : algebraicClosureIntegralClosure s) := rfl

theorem pderivIdentity_37 (subfieldInvFun : DerivationMvPolynomialCondition_2) {K : intermediateFieldInProof_17 s} (𝒟 : IntermediateFieldDerivationCoordData K) (i : Fin s) (c : mvPolynomialFractionRing_2 s) :
    𝒟.D i (evalRingHomInProof_3 K c) = evalRingHomInProof_3 K (pderiv i c) := by
  have hψ : ∀ c : mvPolynomialFractionRing_2 s, aeval (algebraMapMvPolynomial K) c = evalRingHomInProof_3 K c := by
    intro c
    have : (aeval (algebraMapMvPolynomial K) : mvPolynomialFractionRing_2 s →ₐ[ℤ] K).toRingHom = evalRingHomInProof_3 K := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
      · exact RingHom.congr_fun
          (RingHom.ext_int ((aeval (algebraMapMvPolynomial K) : mvPolynomialFractionRing_2 s →ₐ[ℤ] K).toRingHom.comp C) ((evalRingHomInProof_3 K).comp C)) r
      · show aeval (algebraMapMvPolynomial K) (MvPolynomial.X j) = evalRingHomInProof_3 K (MvPolynomial.X j)
        rw [aeval_X]
        rfl
    exact RingHom.congr_fun this c
  rw [← hψ, ← hψ, subfieldInvFun K (Fin s) (𝒟.D i) (algebraMapMvPolynomial K) c]
  simp [𝒟.coord]

def arithmeticSubmoduleMatrix_42 (N b s : ℕ) : ℕ := (N + 1) * (2 * ((s + 1) * (N * b + N)) + N * b + N + 1)

theorem minpolyNatDegree_3 (hH : MaxDerivationCondition) (hS : MvPolynomialMaxCondition) (hM : IntermediateFieldFiniteDimensional_5) (subfieldInvFun : DerivationMvPolynomialCondition_2)
    {X b N : ℕ} (hX : 2 ≤ X) {K : intermediateFieldInProof_17 s} [FiniteDimensional (fractionRingAlgebraicClosure s) K] (𝒟 : IntermediateFieldDerivationCoordData K) (i : Fin s)
    (hN : Module.finrank (fractionRingAlgebraicClosure s) K ≤ N) (y : integralClosureIntermediateField s) (hy : (y : algebraicClosureIntegralClosure s) ∈ K) (fractionInProof : DerivationMvPolynomialCondition X b y) :
    ArithmeticSubmoduleMatrixCondition X (arithmeticSubmoduleMatrix_42 N b s) (𝒟.D i ⟨y, hy⟩) := by
  classical
  obtain ⟨hsmImpl, hdegImpl, -⟩ := hM X b N s K y hy hX hN fractionInProof
  obtain ⟨m, hm⟩ : ∃ m, m = minpoly (mvPolynomialFractionRing_2 s) y := ⟨_, rfl⟩
  rw [← hm] at hsmImpl hdegImpl
  obtain ⟨n, hn⟩ : ∃ n, n = m.natDegree := ⟨_, rfl⟩
  rw [← hn] at hdegImpl
  obtain ⟨e, he⟩ : ∃ e, e = (s + 1) * (N * b + N) := ⟨_, rfl⟩
  rw [← he] at hsmImpl
  obtain ⟨Y, hLocGt⟩ : ∃ Y : K, (Y : algebraicClosureIntegralClosure s) = y := ⟨⟨y, hy⟩, rfl⟩
  have hYEqInl : (⟨y, hy⟩ : K) = Y := Subtype.ext hLocGt.symm
  rw [hYEqInl]
  have hv1 : ∀ c : mvPolynomialFractionRing_2 s, K.val (evalRingHomInProof_3 K c) = (integralClosureIntermediateField s).val (derivationInProof_4 c) := fun _ => rfl
  have hv2Impl : K.val Y = (integralClosureIntermediateField s).val y := hLocGt
  have hint : IsIntegral (mvPolynomialFractionRing_2 s) y := integralClosure.isIntegral y
  have oneLeExpExp : Polynomial.aeval y m = 0 := hm ▸ minpoly.aeval (mvPolynomialFractionRing_2 s) y
  have hnpos : n ≠ 0 := by rw [hn, hm]; exact (minpoly.natDegree_pos hint).ne'
  have hderImpl : Polynomial.aeval y (Polynomial.derivative m) ≠ 0 := by
    have hIsIntegralEqIsAlgebraic : IsIntegral (mvPolynomialFractionRing_2 s) (y : algebraicClosureIntegralClosure s) := y.2
    have hF := minpoly.isIntegrallyClosed_eq_field_fractions' (fractionRingAlgebraicClosure s) hIsIntegralEqIsAlgebraic
    have heq : minpoly (mvPolynomialFractionRing_2 s) (y : algebraicClosureIntegralClosure s) = m := by
      rw [hm]; exact minpoly.algebraMap_eq Subtype.val_injective y
    have hsep : (minpoly (fractionRingAlgebraicClosure s) (y : algebraicClosureIntegralClosure s)).Separable :=
      (minpoly.irreducible hIsIntegralEqIsAlgebraic.tower_top).separable
    have hNeInProof := hsep.aeval_derivative_ne_zero (minpoly.aeval (fractionRingAlgebraicClosure s) (y : algebraicClosureIntegralClosure s))
    rw [hF, heq, Polynomial.derivative_map, Polynomial.aeval_map_algebraMap] at hNeInProof
    intro h0
    apply hNeInProof
    have := Polynomial.aeval_algebraMap_apply (algebraicClosureIntegralClosure s) y (Polynomial.derivative m)
    rw [h0, map_zero] at this
    exact this
  have hRangeEqSumNonneg : ∑ k ∈ Finset.range (n + 1), evalRingHomInProof_3 K (m.coeff k) * Y ^ k = 0 := by
    apply Subtype.ext
    show K.val _ = K.val 0
    have h := congrArg (integralClosureIntermediateField s).val oneLeExpExp
    rw [Polynomial.aeval_eq_sum_range, ← hn] at h
    simp only [Algebra.smul_def, map_sum, map_mul, map_pow, map_zero] at h ⊢
    simp only [hv1, hv2Impl]
    exact h
  have hD : 𝒟.D i (∑ k ∈ Finset.range (n + 1), evalRingHomInProof_3 K (m.coeff k) * Y ^ k) =
      (∑ k ∈ Finset.range (n + 1), evalRingHomInProof_3 K (m.coeff k) * ((k : K) * Y ^ (k - 1))) * 𝒟.D i Y +
        ∑ k ∈ Finset.range (n + 1), Y ^ k * evalRingHomInProof_3 K (pderiv i (m.coeff k)) := by
    rw [map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Derivation.leibniz, Derivation.leibniz_pow, pderivIdentity_37 subfieldInvFun]
    simp only [smul_eq_mul, nsmul_eq_mul]
    ring
  rw [hRangeEqSumNonneg, map_zero] at hD
  have hPolynomialIdentity_7 : Polynomial.aeval y (Polynomial.derivative m) =
      ∑ k ∈ Finset.range n, derivationInProof_4 (m.coeff (k + 1)) * ((k + 1 : ℕ) : integralClosureIntermediateField s) * y ^ k := by
    rw [Polynomial.aeval_eq_sum_range' (n := n)
      (by rw [hn]; exact Polynomial.natDegree_derivative_lt (hn ▸ hnpos))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.coeff_derivative, Algebra.smul_def, map_mul, map_add (algebraMap (mvPolynomialFractionRing_2 s) (integralClosureIntermediateField s)),
      map_natCast (algebraMap (mvPolynomialFractionRing_2 s) (integralClosureIntermediateField s)), map_one (algebraMap (mvPolynomialFractionRing_2 s) (integralClosureIntermediateField s)), Nat.cast_succ]
  have hA : (integralClosureIntermediateField s).val (Polynomial.aeval y (Polynomial.derivative m)) =
      K.val (∑ k ∈ Finset.range (n + 1), evalRingHomInProof_3 K (m.coeff k) * ((k : K) * Y ^ (k - 1))) := by
    rw [hPolynomialIdentity_7, Finset.sum_range_succ']
    simp only [map_sum, map_mul, map_pow, map_natCast, Nat.cast_zero, zero_mul, mul_zero, add_zero,
      Nat.add_sub_cancel, hv1, hv2Impl]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  obtain ⟨B, hB⟩ : ∃ B : integralClosureIntermediateField s, B = ∑ k ∈ Finset.range (n + 1), derivationInProof_4 (pderiv i (m.coeff k)) * y ^ k :=
    ⟨_, rfl⟩
  have hBc : (integralClosureIntermediateField s).val B = K.val (∑ k ∈ Finset.range (n + 1), Y ^ k * evalRingHomInProof_3 K (pderiv i (m.coeff k))) := by
    rw [hB]
    simp only [map_sum, map_mul, map_pow, hv1, hv2Impl]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hk : ∀ k ∈ Finset.range (n + 1), k ≤ N := fun k hk => by
    have := Finset.mem_range.mp hk; omega
  have hComputableGt_2 : DerivationMvPolynomialCondition X (arithmeticSubmoduleMatrix_42 N b s) (Polynomial.aeval y (Polynomial.derivative m)) := by
    rw [hPolynomialIdentity_7]
    have htermImpl : ∀ k ∈ Finset.range n,
        DerivationMvPolynomialCondition X (e + N + N * b) (derivationInProof_4 (m.coeff (k + 1)) * ((k + 1 : ℕ) : integralClosureIntermediateField s) * y ^ k) := by
      intro k hknImpl
      have hkN : k + 1 ≤ N := by have := Finset.mem_range.mp hknImpl; omega
      have h1 := derivationInProof_31 hH hX (hsmImpl.2 (k + 1))
      have h2 : DerivationMvPolynomialCondition X N ((k + 1 : ℕ) : integralClosureIntermediateField s) := lmulInProof hH hX (houseEqN_2 hX (k + 1)) hkN
      have h3 : DerivationMvPolynomialCondition X (N * b) (y ^ k) :=
        lmulInProof hH hX (powSuccSuccMul hH hX fractionInProof k) (Nat.mul_le_mul_right b (by omega))
      exact lmulInProof_2 hH hX (lmulInProof_2 hH hX h1 h2) h3
    have := cardMembership_8 hH hX _ _ htermImpl
    refine lmulInProof hH hX this ?_
    rw [Finset.card_range, arithmeticSubmoduleMatrix_42, ← he]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hCoeffBound : DerivationMvPolynomialCondition X (arithmeticSubmoduleMatrix_42 N b s) (-B) := by
    refine numberFieldIdentity_2 hH hX ?_
    rw [hB]
    have htermImpl : ∀ k ∈ Finset.range (n + 1),
        DerivationMvPolynomialCondition X (2 * e + N * b) (derivationInProof_4 (pderiv i (m.coeff k)) * y ^ k) := by
      intro k hknImpl
      have h1 := derivationInProof_31 hH hX ((hS (Fin s) X e e (m.coeff k) (m.coeff k) hX).2.2.2.2.1 i (hsmImpl.2 k))
      have h3 : DerivationMvPolynomialCondition X (N * b) (y ^ k) :=
        lmulInProof hH hX (powSuccSuccMul hH hX fractionInProof k) (Nat.mul_le_mul_right b (hk k hknImpl))
      exact lmulInProof_2 hH hX h1 h3
    have := cardMembership_8 hH hX _ _ htermImpl
    refine lmulInProof hH hX this ?_
    rw [Finset.card_range, arithmeticSubmoduleMatrix_42, ← he]
    exact Nat.mul_le_mul (by omega) (by omega)
  refine ⟨-B, Polynomial.aeval y (Polynomial.derivative m), ?_, ?_, hCoeffBound, hComputableGt_2, hderImpl, ?_⟩
  · show (integralClosureIntermediateField s).val (-B) ∈ K
    rw [map_neg, hBc]; exact K.neg_mem (Subtype.prop _)
  · show (integralClosureIntermediateField s).val _ ∈ K
    rw [hA]; exact Subtype.prop _
  · show K.val (𝒟.D i Y) * (integralClosureIntermediateField s).val _ = (integralClosureIntermediateField s).val (-B)
    rw [hA, map_neg, hBc, ← map_mul, ← map_neg]
    exact congrArg K.val (by linear_combination -hD)

def arithmeticSubmoduleMatrix_41 (b : ℕ) : ℕ := 4 * b + 2 * arithmeticSubmoduleMatrix_42 b b b + 1

theorem hzSubtype (hH : MaxDerivationCondition) (hS : MvPolynomialMaxCondition) (hM : IntermediateFieldFiniteDimensional_5) (subfieldInvFun : DerivationMvPolynomialCondition_2)
    {X b : ℕ} (hX : 2 ≤ X) {K : intermediateFieldInProof_17 s} [FiniteDimensional (fractionRingAlgebraicClosure s) K] (𝒟 : IntermediateFieldDerivationCoordData K) (i : Fin s)
    (hs : s ≤ b) (hK : Module.finrank (fractionRingAlgebraicClosure s) K ≤ b) {f : K} (h : ArithmeticSubmoduleMatrixCondition X b f) :
    ArithmeticSubmoduleMatrixCondition X (arithmeticSubmoduleMatrix_41 b) (𝒟.D i f) := by
  obtain ⟨y, z, hy, hz, fractionInProof, hHsizeIdentity_2, hz0Impl, he⟩ := h
  have hz' : (z : algebraicClosureIntegralClosure s) ≠ 0 := by simpa using hz0Impl
  have hf : f = ⟨y, hy⟩ * (⟨z, hz⟩ : K)⁻¹ := by
    apply Subtype.ext
    simp only [IntermediateField.coe_mul, IntermediateField.coe_inv]
    show (f : algebraicClosureIntegralClosure s) = (y : algebraicClosureIntegralClosure s) * (z : algebraicClosureIntegralClosure s)⁻¹
    rw [eq_mul_inv_iff_mul_eq₀ hz', he]
  have hY := isHomogeneousNeAeval_2 (K := K) hX y hy fractionInProof
  have hAlgebraicIndependentGt := invZeroHf hX (isHomogeneousNeAeval_2 (K := K) hX z hz hHsizeIdentity_2)
  have hPowEqLtTwoPowSelf_2 := minpolyNatDegree_3 hH hS hM subfieldInvFun hX 𝒟 i hK y hy fractionInProof
  have extInProof_22 := minpolyNatDegree_3 hH hS hM subfieldInvFun hX 𝒟 i hK z hz hHsizeIdentity_2
  rw [hf, Derivation.leibniz, Derivation.leibniz_inv]
  simp only [smul_eq_mul]
  have t1 := mulDistinct_6 hH hX hY (mulDistinct_6 hH hX (valueEqZero_262 hH hX (succPowSucc_14 hH hX hAlgebraicIndependentGt 2)) extInProof_22)
  have t2 := mulDistinct_6 hH hX hAlgebraicIndependentGt hPowEqLtTwoPowSelf_2
  refine ncardLeNcardToFiniteMap hH hX (addDistinct_3 hH hX t1 t2) ?_
  have : arithmeticSubmoduleMatrix_42 b b s ≤ arithmeticSubmoduleMatrix_42 b b b := by unfold arithmeticSubmoduleMatrix_42; gcongr
  rw [arithmeticSubmoduleMatrix_41]
  omega

end Deriv

section MvPowerSeriesCondition
variable {s : ℕ}

def factorialInProof_121 (b : ℕ) : ℕ := b.factorial * (b * arithmeticSubmoduleMatrix_41 b + 1)

theorem factorialDet_2 (hH : MaxDerivationCondition) (hS : MvPolynomialMaxCondition) (hM : IntermediateFieldFiniteDimensional_5) (subfieldInvFun : DerivationMvPolynomialCondition_2)
    {X b : ℕ} (hX : 2 ≤ X) {K : intermediateFieldInProof_17 s} [FiniteDimensional (fractionRingAlgebraicClosure s) K] (𝒟 : IntermediateFieldDerivationCoordData K)
    (hs : s ≤ b) (hK : Module.finrank (fractionRingAlgebraicClosure s) K ≤ b) (v : Fin s → K) (hvImpl : ∀ a, ArithmeticSubmoduleMatrixCondition X b (v a)) :
    ArithmeticSubmoduleMatrixCondition X (factorialInProof_121 b) (𝒟.det v) := by
  classical
  rw [IntermediateFieldDerivationCoordData.det, Matrix.det_apply]
  have htermImpl : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin s))),
      ArithmeticSubmoduleMatrixCondition X (b * arithmeticSubmoduleMatrix_41 b) (Equiv.Perm.sign σ • ∏ i, (Matrix.of fun a i => 𝒟.D i (v a)) (σ i) i) := by
    intro σ _
    refine unitsEqOneOr hH hX ?_ _
    have := cardMembership_20 hH hX Finset.univ (fun i => (Matrix.of fun a i => 𝒟.D i (v a)) (σ i) i)
      (a := arithmeticSubmoduleMatrix_41 b) (fun i _ => by simpa using hzSubtype hH hS hM subfieldInvFun hX 𝒟 i hs hK (hvImpl (σ i)))
    refine ncardLeNcardToFiniteMap hH hX this ?_
    rw [Finset.card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ hs
  have := cardMembership_17 hH hX _ _ htermImpl
  refine ncardLeNcardToFiniteMap hH hX this ?_
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, factorialInProof_121]
  exact Nat.mul_le_mul (Nat.factorial_le hs) le_rfl

def arithmeticSubmoduleMatrix_44 (b : ℕ) : ℕ := (b + 1) ^ b * (b + b * (b * b) + 1)

theorem aevalInProof_29 (hH : MaxDerivationCondition) {X b : ℕ} (hX : 2 ≤ X) {K : intermediateFieldInProof_17 s} {ι : Type} [Fintype ι]
    (v : ι → K) (P : MvPolynomial ι ℤ) (hι : Fintype.card ι ≤ b) (hvImpl : ∀ i, ArithmeticSubmoduleMatrixCondition X b (v i))
    (hP : MatrixDerivationCondition X b P) : ArithmeticSubmoduleMatrixCondition X (arithmeticSubmoduleMatrix_44 b) (aeval v P) := by
  classical
  rw [aeval_def, eval₂_eq']
  have hdegImpl : ∀ d ∈ P.support, ∀ i, d i ≤ b := fun d hd i =>
    ((monomial_le_degreeOf i hd).trans (degreeOf_le_totalDegree P i)).trans hP.1
  have hcard : P.support.card ≤ (b + 1) ^ b := by
    calc P.support.card ≤ (Fintype.piFinset fun _ : ι => Finset.range (b + 1)).card := by
          refine Finset.card_le_card_of_injOn (fun d => ⇑d) ?_ ?_
          · intro d hd
            exact Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr (Nat.lt_succ_of_le (hdegImpl d hd i))
          · intro d _ d' _ h
            exact DFunLike.coe_injective h
      _ = (b + 1) ^ Fintype.card ι := by simp
      _ ≤ (b + 1) ^ b := Nat.pow_le_pow_right (Nat.succ_pos b) hι
  have htermImpl : ∀ d ∈ P.support,
      ArithmeticSubmoduleMatrixCondition X (b + b * (b * b)) (algebraMap ℤ K (P.coeff d) * ∏ i, v i ^ d i) := by
    intro d hd
    have hc : ArithmeticSubmoduleMatrixCondition X b (algebraMap ℤ K (P.coeff d)) := by
      rw [eq_intCast]
      refine oneNeZeroInProof_7 hX _ (le_trans ?_ hP.2)
      exact Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hd
    have hm : ArithmeticSubmoduleMatrixCondition X (b * (b * b)) (∏ i, v i ^ d i) := by
      have := cardMembership_20 hH hX Finset.univ (fun i => v i ^ d i) (a := b * b)
        (fun i _ => ncardLeNcardToFiniteMap hH hX (succPowSucc_14 hH hX (hvImpl i) (d i)) (Nat.mul_le_mul_right b (hdegImpl d hd i)))
      refine ncardLeNcardToFiniteMap hH hX this ?_
      rw [Finset.card_univ]
      exact Nat.mul_le_mul_right _ hι
    exact mulDistinct_6 hH hX hc hm
  have := cardMembership_17 hH hX _ _ htermImpl
  refine ncardLeNcardToFiniteMap hH hX this ?_
  rw [arithmeticSubmoduleMatrix_44]
  exact Nat.mul_le_mul hcard le_rfl

def factorialInProof_93 (b : ℕ) : ℕ := arithmeticSubmoduleMatrix_41 b + factorialInProof_121 b + arithmeticSubmoduleMatrix_44 b

end MvPowerSeriesCondition

end Arithmetic.WittVectorMethod.NumberFieldSide.FractionDerivTheory

namespace Arithmetic.WittVectorMethod.NumberFieldSide

theorem factorialInProof_188 : MonotoneConditionCondition_18 := by
  intro hS hH hM subfieldInvFun
  refine ⟨FractionDerivTheory.factorialInProof_93, fun G _ hG => ?_⟩
  intro X b s K _ 𝒟 hX hs hK
  have hle : ∀ {c : ℕ}, c ≤ FractionDerivTheory.factorialInProof_93 b → c ≤ G b := fun h => h.trans (hG b)
  refine ⟨fun f hf => ⟨FractionDerivTheory.invZeroHf hX hf, fun i => ?_⟩, fun v hvImpl => ?_, fun ι _ v P hι hvImpl hP => ?_⟩
  · exact FractionDerivTheory.ncardLeNcardToFiniteMap hH hX (FractionDerivTheory.hzSubtype hH hS hM subfieldInvFun hX 𝒟 i hs hK hf)
      (hle (by unfold FractionDerivTheory.factorialInProof_93; omega))
  · exact FractionDerivTheory.ncardLeNcardToFiniteMap hH hX (FractionDerivTheory.factorialDet_2 hH hS hM subfieldInvFun hX 𝒟 hs hK v hvImpl)
      (hle (by unfold FractionDerivTheory.factorialInProof_93; omega))
  · exact FractionDerivTheory.ncardLeNcardToFiniteMap hH hX (FractionDerivTheory.aevalInProof_29 hH hX v P hι hvImpl hP)
      (hle (by unfold FractionDerivTheory.factorialInProof_93; omega))

end Arithmetic.WittVectorMethod.NumberFieldSide
