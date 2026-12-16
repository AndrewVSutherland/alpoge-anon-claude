import P.BombieriLangHeights.SearchProcedures.RangeIdentity

noncomputable section

namespace Arithmetic.SearchHeights.GetDCondition_3

open MvPolynomial V.SchemeSetting

variable (N : ℕ) (η : ℕ → ℂ) (T : List ℕ)

def intermediateFieldSubsetAdjoin (i : ℕ) : intermediateFieldRatFunc N η :=
  if h : i < N then ⟨η i, IntermediateField.subset_adjoin _ _ ⟨i, h, rfl⟩⟩ else 0

theorem arithmeticSearchHeightsEq_2 {i : ℕ} (h : i < N) : (intermediateFieldSubsetAdjoin N η i : ℂ) = η i := by simp [intermediateFieldSubsetAdjoin, h]

theorem valueEqZero_932 {i : ℕ} (h : N ≤ i) : intermediateFieldSubsetAdjoin N η i = 0 := by simp [intermediateFieldSubsetAdjoin, not_lt.mpr h]

theorem rangeIdentity_133 : (fun i => (intermediateFieldSubsetAdjoin N η i : ℂ)) = comapEqValuation (List.range N) η := by
  funext i
  rcases lt_or_ge i N with h | h
  · rw [arithmeticSearchHeightsEq_2 N η h, rangeIdentity_15 N η h]
  · rw [valueEqZero_932 N η h, valueEqZero_362 _ _ (by simpa using h)]
    simp

theorem intermediateFieldEqTop_17 : IntermediateField.adjoin ℚ (Set.range fun i : Fin N => intermediateFieldSubsetAdjoin N η i) = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top]
  have : Subtype.val '' Set.range (fun i : Fin N => intermediateFieldSubsetAdjoin N η i) = η '' Set.Iio N := by
    ext z
    simp only [Set.mem_image, Set.mem_range, Set.mem_Iio]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, i.2, (arithmeticSearchHeightsEq_2 N η i.2).symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨_, ⟨⟨i, hi⟩, rfl⟩, arithmeticSearchHeightsEq_2 N η hi⟩
  rw [this]
  rfl

def arithmeticSchemeSetting (l : Fin T.length) : intermediateFieldRatFunc N η := intermediateFieldSubsetAdjoin N η (T.get l)

def matrixGt_3 : ℕ → intermediateFieldRatFunc N η := comapEqValuation T (intermediateFieldSubsetAdjoin N η)

theorem matrixGtIdentity_8 {l : ℕ} (h : l < T.length) : matrixGt_3 N η T l = arithmeticSchemeSetting N η T ⟨l, h⟩ := by
  simp [matrixGt_3, arithmeticSchemeSetting, getIdentity_2 _ _ h]

theorem matrixGtIdentity_10 : (fun l : Fin T.length => matrixGt_3 N η T l) = arithmeticSchemeSetting N η T := funext fun l => matrixGtIdentity_8 N η T l.2

theorem matrixGtIdentity_3 (hT : ∀ i ∈ T, i < N) (l : ℕ) : (matrixGt_3 N η T l : ℂ) = comapEqValuation T η l := by
  rcases lt_or_ge l T.length with h | h
  · rw [matrixGt_3, getIdentity_2 _ _ h, getIdentity_2 _ _ h, arithmeticSearchHeightsEq_2 N η (hT _ (List.getElem_mem h))]
  · simp [matrixGt_3, valueEqZero_362 _ _ h]

def AlgImpl : Subalgebra ℚ (intermediateFieldRatFunc N η) := Algebra.adjoin ℚ (Set.range (arithmeticSchemeSetting N η T))

theorem matrixGtMemAlg (l : ℕ) : matrixGt_3 N η T l ∈ AlgImpl N η T := by
  rcases lt_or_ge l T.length with h | h
  · rw [matrixGtIdentity_8 N η T h]
    exact Algebra.subset_adjoin ⟨_, rfl⟩
  · rw [matrixGt_3, valueEqZero_362 _ _ h]
    exact zero_mem _

def sig (k : ℕ) : MvPolynomial ℕ ℤ := if h : k < T.length then X (T[k] + 1) else 0

theorem aevalEqMatrixGt_2 (a : intermediateFieldRatFunc N η) (k : ℕ) : aeval (logGtRec a (intermediateFieldSubsetAdjoin N η)) (sig T k) = matrixGt_3 N η T k := by
  rcases lt_or_ge k T.length with h | h
  · simp [sig, h, matrixGt_3, getIdentity_2 _ _ h]
  · simp [sig, not_lt.mpr h, matrixGt_3, valueEqZero_362 _ _ h]

def MvPolynomialAevalCondition_40 (D : MvPolynomial ℕ ℤ) (y : intermediateFieldRatFunc N η) : Prop :=
  ∃ P : MvPolynomial ℕ ℤ, aeval (logGtRec (aeval (matrixGt_3 N η T) D)⁻¹ (intermediateFieldSubsetAdjoin N η)) P = y

def InlCondition (y : intermediateFieldRatFunc N η) : Prop := ∃ D : MvPolynomial ℕ ℤ, aeval (matrixGt_3 N η T) D ≠ 0 ∧ MvPolynomialAevalCondition_40 N η T D y

variable {N η T}

theorem MvPolynomialAevalCondition_40.add {D : MvPolynomial ℕ ℤ} {y z : intermediateFieldRatFunc N η} :
    MvPolynomialAevalCondition_40 N η T D y → MvPolynomialAevalCondition_40 N η T D z → MvPolynomialAevalCondition_40 N η T D (y + z)
  | ⟨P, hP⟩, ⟨Q, hQ⟩ => ⟨P + Q, by rw [map_add, hP, hQ]⟩

theorem MvPolynomialAevalCondition_40.mul {D : MvPolynomial ℕ ℤ} {y z : intermediateFieldRatFunc N η} :
    MvPolynomialAevalCondition_40 N η T D y → MvPolynomialAevalCondition_40 N η T D z → MvPolynomialAevalCondition_40 N η T D (y * z)
  | ⟨P, hP⟩, ⟨Q, hQ⟩ => ⟨P * Q, by rw [map_mul, hP, hQ]⟩

theorem MvPolynomialAevalCondition_40.existsCharZeroIsAlgClosed {D : MvPolynomial ℕ ℤ} {y : intermediateFieldRatFunc N η} : MvPolynomialAevalCondition_40 N η T D y → MvPolynomialAevalCondition_40 N η T D (-y)
  | ⟨P, hP⟩ => ⟨-P, by rw [map_neg, hP]⟩

theorem arithmeticSearchHeights_3 (D : MvPolynomial ℕ ℤ) (z : ℤ) : MvPolynomialAevalCondition_40 N η T D z := ⟨C z, by simp⟩

theorem arithmeticSearchHeights_2 (D : MvPolynomial ℕ ℤ) (i : ℕ) : MvPolynomialAevalCondition_40 N η T D (intermediateFieldSubsetAdjoin N η i) := ⟨X (i + 1), by simp⟩

theorem aevalMatrixGt_2 (D : MvPolynomial ℕ ℤ) : MvPolynomialAevalCondition_40 N η T D (aeval (matrixGt_3 N η T) D)⁻¹ := ⟨X 0, by simp⟩

theorem aevalMatrixGt (D E : MvPolynomial ℕ ℤ) : MvPolynomialAevalCondition_40 N η T D (aeval (matrixGt_3 N η T) E) :=
  ⟨bind₁ (sig T) E, by rw [aeval_bind₁]; simp only [aevalEqMatrixGt_2]⟩

theorem MvPolynomialAevalCondition_40.zXCondition {D E : MvPolynomial ℕ ℤ} {y : intermediateFieldRatFunc N η} (h : MvPolynomialAevalCondition_40 N η T D y)
    (hE : aeval (matrixGt_3 N η T) E ≠ 0) : MvPolynomialAevalCondition_40 N η T (D * E) y := by
  obtain ⟨P, rfl⟩ := h
  refine ⟨bind₁ (logGtRec (X 0 * bind₁ (sig T) E) fun i => X (i + 1)) P, ?_⟩
  have : (fun i => aeval (logGtRec (aeval (matrixGt_3 N η T) (D * E))⁻¹ (intermediateFieldSubsetAdjoin N η))
      (logGtRec (X 0 * bind₁ (sig T) E) (fun i => X (i + 1)) i)) = logGtRec (aeval (matrixGt_3 N η T) D)⁻¹ (intermediateFieldSubsetAdjoin N η) := by
    funext i
    cases i with
    | zero =>
      simp only [aIdentity_13, map_mul, aeval_X, aeval_bind₁, aevalEqMatrixGt_2, mul_inv]
      rw [mul_assoc, inv_mul_cancel₀ hE, mul_one]
    | succ i => simp
  rw [aeval_bind₁, this]

theorem InlCondition.add {y z : intermediateFieldRatFunc N η} : InlCondition N η T y → InlCondition N η T z → InlCondition N η T (y + z)
  | ⟨D, hD, hy⟩, ⟨E, hE, hz⟩ => ⟨D * E, by rw [map_mul]; exact mul_ne_zero hD hE,
      (hy.zXCondition hE).add (mul_comm E D ▸ hz.zXCondition hD)⟩

theorem InlCondition.mul {y z : intermediateFieldRatFunc N η} : InlCondition N η T y → InlCondition N η T z → InlCondition N η T (y * z)
  | ⟨D, hD, hy⟩, ⟨E, hE, hz⟩ => ⟨D * E, by rw [map_mul]; exact mul_ne_zero hD hE,
      (hy.zXCondition hE).mul (mul_comm E D ▸ hz.zXCondition hD)⟩

theorem InlCondition.existsCharZeroIsAlgClosed {y : intermediateFieldRatFunc N η} : InlCondition N η T y → InlCondition N η T (-y)
  | ⟨D, hD, hy⟩ => ⟨D, hD, hy.existsCharZeroIsAlgClosed⟩

theorem inlCondition_32 (z : ℤ) : InlCondition N η T z := ⟨1, by simp, arithmeticSearchHeights_3 1 z⟩

theorem InlCondition.pow {y : intermediateFieldRatFunc N η} (hy : InlCondition N η T y) (n : ℕ) : InlCondition N η T (y ^ n) := by
  induction n with
  | zero => simpa using inlCondition_32 (N := N) (η := η) (T := T) 1
  | succ n ih => rw [pow_succ]; exact ih.mul hy

theorem inlCondition_16 {a : intermediateFieldRatFunc N η} (ha : a ∈ AlgImpl N η T) : InlCondition N η T a := by
  obtain ⟨R, d, hd, h⟩ := mulEqAeval_4 (arithmeticSchemeSetting N η T) ha
  have hR : aeval (arithmeticSchemeSetting N η T) R = aeval (matrixGt_3 N η T) (rename Fin.val R) := by
    rw [aeval_rename, ← matrixGtIdentity_10]
    rfl
  have hd' : (d : intermediateFieldRatFunc N η) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hC : aeval (matrixGt_3 N η T) (C (d : ℤ)) = (d : intermediateFieldRatFunc N η) := by simp
  refine ⟨C (d : ℤ), by rw [hC]; exact hd', ?_⟩
  have : a = (aeval (matrixGt_3 N η T) (C (d : ℤ)))⁻¹ * aeval (matrixGt_3 N η T) (rename Fin.val R) := by
    rw [hC, ← hR, ← h]
    field_simp
  rw [this]
  exact (aevalMatrixGt_2 _).mul (aevalMatrixGt _ _)

theorem inlCondition_21 {a : intermediateFieldRatFunc N η} (ha : a ∈ AlgImpl N η T) (h0 : a ≠ 0) : InlCondition N η T a⁻¹ := by
  obtain ⟨R, d, hd, h⟩ := mulEqAeval_4 (arithmeticSchemeSetting N η T) ha
  have hR : aeval (arithmeticSchemeSetting N η T) R = aeval (matrixGt_3 N η T) (rename Fin.val R) := by
    rw [aeval_rename, ← matrixGtIdentity_10]
    rfl
  have hd' : (d : intermediateFieldRatFunc N η) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hE : aeval (matrixGt_3 N η T) (rename Fin.val R) ≠ 0 := by rw [← hR, ← h]; exact mul_ne_zero hd' h0
  refine ⟨rename Fin.val R, hE, ?_⟩
  have : a⁻¹ = ((d : ℤ) : intermediateFieldRatFunc N η) * (aeval (matrixGt_3 N η T) (rename Fin.val R))⁻¹ := by
    rw [← hR, ← h]
    push_cast
    field_simp
  rw [this]
  exact (arithmeticSearchHeights_3 _ _).mul (aevalMatrixGt_2 _)

theorem inlConditionEval {y : intermediateFieldRatFunc N η} (hy : InlCondition N η T y) (r : Polynomial (AlgImpl N η T)) :
    InlCondition N η T (r.eval₂ (algebraMap (AlgImpl N η T) (intermediateFieldRatFunc N η)) y) := by
  induction r using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add]; exact hp.add hq
  | monomial n a =>
    rw [Polynomial.eval₂_monomial]
    exact (inlCondition_16 a.2).mul (hy.pow n)

theorem InlCondition.fderivIdentity {y : intermediateFieldRatFunc N η} (hy : InlCondition N η T y) (halg : IsAlgebraic (AlgImpl N η T) y) : InlCondition N η T y⁻¹ := by
  by_cases y0Impl : y = 0
  · simpa [y0Impl] using inlCondition_32 (N := N) (η := η) (T := T) 0
  obtain ⟨p, hp, hpy⟩ := halg
  replace hpy : p.eval₂ (algebraMap (AlgImpl N η T) (intermediateFieldRatFunc N η)) y = 0 := hpy
  obtain ⟨q, hpq, hq⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  simp only [map_zero, sub_zero] at hpq hq
  have hq0Impl : ((q.coeff 0 : AlgImpl N η T) : intermediateFieldRatFunc N η) ≠ 0 := by
    intro h
    exact hq (Polynomial.X_dvd_iff.mpr (Subtype.ext h))
  have hqyImpl : q.eval₂ (algebraMap (AlgImpl N η T) (intermediateFieldRatFunc N η)) y = 0 := by
    rw [hpq, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at hpy
    exact (mul_eq_zero.mp hpy).resolve_left (pow_ne_zero _ y0Impl)
  have key : y⁻¹ = -q.divX.eval₂ (algebraMap (AlgImpl N η T) (intermediateFieldRatFunc N η)) y *
      ((q.coeff 0 : AlgImpl N η T) : intermediateFieldRatFunc N η)⁻¹ := by
    rw [← Polynomial.divX_mul_X_add q, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
      Polynomial.eval₂_C] at hqyImpl
    change q.divX.eval₂ (algebraMap (AlgImpl N η T) (intermediateFieldRatFunc N η)) y * y + ((q.coeff 0 : AlgImpl N η T) : intermediateFieldRatFunc N η) = 0
      at hqyImpl
    rw [eq_mul_inv_iff_mul_eq₀ hq0Impl, eq_neg_of_add_eq_zero_right hqyImpl, mul_neg, mul_comm _ y, ← mul_assoc,
      inv_mul_cancel₀ y0Impl, one_mul]
  rw [key]
  exact (inlConditionEval hy _).existsCharZeroIsAlgClosed.mul (inlCondition_21 (q.coeff 0).2 hq0Impl)

end Arithmetic.SearchHeights.GetDCondition_3
