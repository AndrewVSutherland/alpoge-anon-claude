import P.AbcPolynomialMethod.FinalStage.ArithmeticOneCondition
import P.AbcPolynomialMethod.FinalStage.XPowCompCharmatrix
import P.AbcPolynomialMethod.EffectiveAlgebraBounds.SupportCoeff

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.FinalStage
open Arithmetic
namespace CoeCompRingHomApplyNatDegreeHasseTheory
open Polynomial Arithmetic.V.EffectiveForm

variable {σ : Type}

def MvPolynomialCastRingHomCondition_2 (D x s : ℕ) (q : MvPolynomial σ ℚ) : Prop :=
  ∃ F : MvPolynomial σ ℤ, F.map (Int.castRingHom ℚ) = MvPolynomial.C ((D : ℚ) ^ x) * q ∧
      Arithmetic.V.EffectiveForm.Bounded s F

theorem powBoundInProof_329 (D y : ℕ) : D ^ y ≤ 2 ^ (D * y) := by
  rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le y

theorem arithmeticEffectiveForm_10 {D y g : ℕ} (h : D * y ≤ g) :
    Arithmetic.V.EffectiveForm.Bounded g (MvPolynomial.C ((D : ℤ) ^ y) : MvPolynomial σ ℤ) :=
  JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_4 (by
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    exact (powBoundInProof_329 D y).trans (Nat.pow_le_pow_right (by norm_num) h))

theorem MvPolynomialCastRingHomCondition_2.mono {D x s s' : ℕ} {q : MvPolynomial σ ℚ} (h : MvPolynomialCastRingHomCondition_2 D x s q)
    (hs : s ≤ s') :
    MvPolynomialCastRingHomCondition_2 D x s' q := by
  obtain ⟨F, hF, hb⟩ := h
  exact ⟨F, hF, JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree hs hb⟩

theorem mvPolynomialInProof_415 (D x s : ℕ) : MvPolynomialCastRingHomCondition_2 D x s (0 : MvPolynomial σ ℚ) :=
  ⟨0, by simp, JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_3 s⟩

theorem MvPolynomialCastRingHomCondition_2.totalDegreeInProof {D x s : ℕ} {q : MvPolynomial σ ℚ} (h : MvPolynomialCastRingHomCondition_2 D x s q) (y : ℕ) :
    MvPolynomialCastRingHomCondition_2 D (x + y) (D * y + s) q := by
  obtain ⟨F, hF, hb⟩ := h
  refine ⟨MvPolynomial.C ((D : ℤ) ^ y) * F, ?_, JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree_3
      (arithmeticEffectiveForm_10 le_rfl) hb⟩
  rw [map_mul, hF, MvPolynomial.map_C, ← mul_assoc, ← map_mul]
  simp [pow_add, mul_comm]

theorem boundedDegreeCard_6 {n g h : ℕ} {A B : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ)}
    (hA : ∀ i j, Arithmetic.V.EffectiveForm.Bounded g (A i j)) (hB : ∀ i j, Arithmetic.V.EffectiveForm.Bounded h (B i j))
    (i j : Fin n) :
    Arithmetic.V.EffectiveForm.Bounded (g + h + n) ((A * B) i j) := by
  rw [Matrix.mul_apply]
  simpa using JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMembership_2 Finset.univ _
      fun l _ => JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree_3 (hA i l) (hB l j)

theorem boundedDegreeCard_8 {n g : ℕ} {A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ)}
    (hA : ∀ i j, Arithmetic.V.EffectiveForm.Bounded g (A i j)) (m : ℕ) (i j : Fin n) :
    Arithmetic.V.EffectiveForm.Bounded (m * (g + n)) ((A ^ m) i j) := by
  induction m generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    · rw [zero_mul, ← MvPolynomial.C_1]; exact JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_4 (by simp)
    · exact JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_3 _
  | succ m ih =>
    rw [pow_succ]
    exact JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree (le_of_eq
        (by ring)) (boundedDegreeCard_6 (fun i j => ih i j) hA i j)

theorem mvPolynomialEqPolynomial_2 (P : MvPolynomial σ ℤ) :
    MvPolynomial.optionEquivLeft ℤ σ (MvPolynomial.rename some P) = Polynomial.C P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, MvPolynomial.optionEquivLeft_X_some]

theorem arithmeticEffectiveForm_17 {n s : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ))
    (hA : ∀ i j, Arithmetic.V.EffectiveForm.Bounded s (A i j)) (k : ℕ) :
    Arithmetic.V.EffectiveForm.Bounded (n * (s + 2 + n)) (A.charpoly.coeff k) := by
  classical
  let B : Matrix (Fin n) (Fin n) (MvPolynomial (Option σ) ℤ) := fun i j =>
    (if i = j then MvPolynomial.X none else 0) - MvPolynomial.rename some (A i j)
  have hB : ∀ i j, Arithmetic.V.EffectiveForm.Bounded (s + 2) (B i j) := by
    intro i j
    simp only [B, sub_eq_add_neg]
    split_ifs
    · exact JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree_6 (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree
        (by omega) (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial _))
        (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree
            (by omega) (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree_5
                (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeRename (hA i j) _)))
    · rw [zero_add]; exact JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree (by omega)
          (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree_5
              (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeRename (hA i j) _))
  have hdetImpl := JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeCard B hB
  have hmapImpl : MvPolynomial.optionEquivLeft ℤ σ B.det = A.charpoly := by
    rw [AlgEquiv.map_det, Matrix.charpoly]
    congr 1
    refine Matrix.ext fun i j => ?_
    by_cases hij : i = j
    · subst hij
      change MvPolynomial.optionEquivLeft ℤ σ (B i i) = _
      simp [B, Matrix.charmatrix_apply, mvPolynomialEqPolynomial_2,
          MvPolynomial.optionEquivLeft_X_none]
    · change MvPolynomial.optionEquivLeft ℤ σ (B i j) = _
      simp [B, Matrix.charmatrix_apply, hij, mvPolynomialEqPolynomial_2]
  have h := (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.optionEquivLeftInProof hdetImpl).2 k
  rw [hmapImpl] at h
  simpa using h

theorem coeffIdentity_29 {R : Type} [CommRing R] (c : R) (p : R[X]) (i : ℕ) :
    (p.comp (C c * X)).coeff i = c ^ i * p.coeff i := by
  rw [comp, eval₂_eq_sum, Polynomial.sum_def, finsetSum_coeff]
  simp_rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro b _ hb; simp [Ne.symm hb]
  · intro hi; simp [notMem_support_iff.mp hi]

theorem charpolyEqCard {R n : Type} [CommRing R] [Fintype n] [DecidableEq n] (c : R)
    (A : Matrix n n R) :
    (c • A).charpoly.comp (C c * X) = C (c ^ Fintype.card n) * A.charpoly := by
  have h := RingHom.map_det (Polynomial.compRingHom (C c * X)) (c • A).charmatrix
  rw [Matrix.charpoly, ← coe_compRingHom_apply, h, Matrix.charpoly, C_pow, ← Matrix.det_smul]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.smul_apply, mul_sub, C_mul]
  · simp [Matrix.charmatrix_apply, Matrix.diagonal_apply_ne _ hij, Matrix.smul_apply, C_mul]

theorem charpolyCoeff {n D y s : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ))
    (matrixInProof_960 : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ))
    (mvPolynomialCastRingHom_6 : matrixInProof_960.map (MvPolynomial.map (Int.castRingHom ℚ)) =
        (MvPolynomial.C ((D : ℚ) ^ y) : MvPolynomial σ ℚ) • A)
    (hs : ∀ i j, Arithmetic.V.EffectiveForm.Bounded s (matrixInProof_960 i j)) (k : ℕ) :
    MvPolynomialCastRingHomCondition_2 D (n * y) (D * y * n + n * (s + 2 + n)) (A.charpoly.coeff k) := by
  by_cases hk : n < k
  · rw [coeff_eq_zero_of_natDegree_lt ((XPowCompNatDegreeHasseDerivLeTheory.charpolyLeN A).trans_lt hk)]
    exact mvPolynomialInProof_415 _ _ _
  push Not at hk
  refine ⟨MvPolynomial.C ((D : ℤ) ^ (y * k)) * matrixInProof_960.charpoly.coeff k, ?_,
    JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree_3 (arithmeticEffectiveForm_10
        (by rw [← mul_assoc]; exact Nat.mul_le_mul_left _ hk))
      (arithmeticEffectiveForm_17 matrixInProof_960 hs k)⟩
  have h1 := congrArg (fun p => p.coeff k)
      (charpolyEqCard (MvPolynomial.C ((D : ℚ) ^ y) : MvPolynomial σ ℚ) A)
  simp only [coeffIdentity_29, coeff_C_mul, Fintype.card_fin] at h1
  rw [← mvPolynomialCastRingHom_6, Matrix.charpoly_map, coeff_map] at h1
  rw [map_mul, MvPolynomial.map_C]
  simp only [← map_pow, ← pow_mul] at h1
  simpa [mul_comm] using h1

theorem coeffInProof_22 {n D x s : ℕ} (hD : (n + 1) ∣ D) {g : (MvPolynomial σ ℚ)[X]}
    (hg : g.natDegree ≤ n + 1) (hc : ∀ i, MvPolynomialCastRingHomCondition_2 D x s (g.coeff i)) (i : ℕ) :
    MvPolynomialCastRingHomCondition_2 D (x + 1) (D + s) ((derivativeInProof n g).coeff i) := by
  by_cases hi : n + 1 < i + 1
  · rw [derivativeInProof, coeff_smul, coeff_derivative,
        coeff_eq_zero_of_natDegree_lt (hg.trans_lt hi)]
    simpa using mvPolynomialInProof_415 (σ := σ) D (x + 1) (D + s)
  push Not at hi
  obtain ⟨e, rfl⟩ := hD
  obtain ⟨F, hF, hb⟩ := hc (i + 1)
  refine ⟨MvPolynomial.C ((e * (i + 1) : ℕ) : ℤ) * F, ?_, JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree_3
      (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_4 ?_) hb⟩
  · rw [map_mul, hF, MvPolynomial.map_C, derivativeInProof, coeff_smul, coeff_derivative,
      MvPolynomial.smul_eq_C_mul]
    have h1 : ((i : MvPolynomial σ ℚ) + 1) = MvPolynomial.C ((i : ℚ) + 1) := by simp
    rw [h1]
    have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
    have key : (Int.castRingHom ℚ) ((e * (i + 1) : ℕ) : ℤ) * (((n + 1) * e : ℕ) : ℚ) ^ x =
        (((n + 1) * e : ℕ) : ℚ) ^ (x + 1) * (((n : ℚ) + 1)⁻¹ * ((i : ℚ) + 1)) := by
      simp only [eq_intCast]
      push_cast
      field_simp
      ring
    calc MvPolynomial.C ((Int.castRingHom ℚ) ((e * (i + 1) : ℕ) : ℤ)) *
          (MvPolynomial.C ((((n + 1) * e : ℕ) : ℚ) ^ x) * g.coeff (i + 1))
        = MvPolynomial.C ((((n + 1) * e : ℕ) : ℚ) ^ (x + 1) * (((n : ℚ) + 1)⁻¹ * ((i : ℚ) + 1))) *
            g.coeff (i + 1) := by rw [← key, map_mul, mul_assoc]
      _ = _ := by simp only [map_mul]; ring
  · rw [Int.natAbs_natCast]
    calc e * (i + 1) ≤ (n + 1) * e := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hi
      _ ≤ 2 ^ ((n + 1) * e) := Nat.lt_two_pow_self.le

theorem finsuppIdentity_25 {n m x : ℕ} (hm : m ≤ n + 1) :
    x + (n + 1) * (x + 1) = (n + 1 - m) * (x + 1) + x + (x + 1) * m := by
  obtain ⟨r, hr⟩ : ∃ r, n + 1 = m + r := ⟨n + 1 - m, by omega⟩
  rw [hr, show m + r - m = r by omega]
  ring

theorem coeffInProof_17 {n D x s k : ℕ} (hD : (n + 1) ∣ D) (hk : k ≤ n)
    {g : (MvPolynomial σ ℚ)[X]} (hg : g.natDegree ≤ n + 1) (hc : ∀ i, MvPolynomialCastRingHomCondition_2 D x s (g.coeff i))
    (hxs : D * x ≤ s) (i : ℕ) :
    MvPolynomialCastRingHomCondition_2 D (n * (x + (n + 1) * (x + 1)))
      (D * (x + (n + 1) * (x + 1)) * n +
        n * ((D * ((n + 1) * (x + 1)) + (2 * n + 1) + s + (n + 1) * (D + s + n) + (n + 2)) + 2 + n))
      ((aevalDerivative n k g).coeff i) := by
  set ι := MvPolynomial.map (σ := σ) (Int.castRingHom ℚ)
  have hh := coeffInProof_22 hD hg hc
  choose H hH boundedDegree_138 using hh
  choose G hG hBaseMembership using hc
  let ElimZeroCondition : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ) := Matrix.of fun i j =>
    if j.1 + 1 = n then -H i else if i.1 = j.1 + 1 then MvPolynomial.C ((D : ℤ) ^ (x + 1)) else 0
  have hCz : ElimZeroCondition.map ι = (MvPolynomial.C ((D : ℚ) ^ (x + 1)) : MvPolynomial σ ℚ) •
      matrixNatDegree n (derivativeInProof n g) := by
    refine Matrix.ext fun i j => ?_
    simp only [ElimZeroCondition, matrixNatDegree, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs
    · rw [map_neg, hH, mul_neg]
    · simp [ι]
    · simp
  have sizesInProof_6 : ∀ i j, Arithmetic.V.EffectiveForm.Bounded (D + s) (ElimZeroCondition i j) := by
    intro i j
    simp only [ElimZeroCondition, Matrix.of_apply]
    split_ifs
    · exact JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree_5 (boundedDegree_138 i)
    · exact arithmeticEffectiveForm_10 (by rw [mul_add, mul_one, add_comm]; exact Nat.add_le_add_left hxs D)
    · exact JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_3 _
  have hpowImpl : ∀ m, (ElimZeroCondition ^ m).map ι = (MvPolynomial.C ((D : ℚ) ^ (x + 1)) : MvPolynomial σ ℚ) ^ m •
      matrixNatDegree n (derivativeInProof n g) ^ m := fun m => by
    rw [Matrix.map_pow, hCz, _root_.smul_pow]
  let matrixInProof_960 : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ) := ∑ m ∈ Finset.range (n + 2),
    (MvPolynomial.C ((D : ℤ) ^ ((n + 1 - m) * (x + 1)) * ((m + k).choose k : ℤ)) * G
        (m + k)) • ElimZeroCondition ^ m
  have hlt : (hasseDeriv k g).natDegree < n + 2 :=
    (natDegree_hasseDeriv_le _ _).trans_lt (by omega)
  have mvPolynomialCastRingHom_6 : matrixInProof_960.map ι = (MvPolynomial.C ((D : ℚ) ^ (x + (n + 1) * (x + 1))) : MvPolynomial σ ℚ) •
      aeval (matrixNatDegree n (derivativeInProof n g)) (hasseDeriv k g) := by
    refine Matrix.ext fun i j => ?_
    simp only [matrixInProof_960]
    rw [Matrix.map_apply, Matrix.smul_apply, aeval_eq_sum_range' hlt, Matrix.sum_apply,
      Matrix.sum_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : m ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hpmImpl := congrFun (congrFun (hpowImpl m) i) j
    rw [Matrix.map_apply] at hpmImpl
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, hpmImpl, map_mul, hG,
      hasseDeriv_coeff, Matrix.smul_apply, smul_eq_mul, finsuppIdentity_25 hm', pow_add, pow_add,
      pow_mul]
    simp only [ι, map_mul, map_pow, eq_intCast, Int.cast_natCast, map_natCast]
    ring
  have hAb : ∀ i j, Arithmetic.V.EffectiveForm.Bounded
      (D * ((n + 1) * (x + 1)) + (2 * n + 1) + s + (n + 1) * (D + s + n) + (n + 2)) (matrixInProof_960 i j) := by
    intro i j
    simp only [matrixInProof_960, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have := JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMembership_2 (Finset.range (n + 2)) _
        fun m hm => JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree (g' :=
      D * ((n + 1) * (x + 1)) + (2 * n + 1) + s + (n + 1) * (D + s + n)) ?_
      (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree_3 (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree_3
          (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree_3
        (arithmeticEffectiveForm_10 (D := D) (y := (n + 1 - m) * (x + 1)) le_rfl)
        (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_4 (g := 2 * n + 1) (m := ((m + k).choose k : ℤ)) ?_))
            (hBaseMembership (m + k)))
            (boundedDegreeCard_8 sizesInProof_6 m i j))
    · simpa [map_mul, mul_assoc] using this
    · have hm' : m ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have h1 : D * ((n + 1 - m) * (x + 1)) ≤ D * ((n + 1) * (x + 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
      have h2 : m * (D + s + n) ≤ (n + 1) * (D + s + n) := Nat.mul_le_mul_right _ hm'
      omega
    · have hm' : m ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [Int.natAbs_natCast]
      exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have := charpolyCoeff _ matrixInProof_960 mvPolynomialCastRingHom_6 hAb i
  simpa [aevalDerivative] using this

theorem coeffInProof_21 {n D x s k : ℕ} (hD0 : 0 < D) (hD : (n + 1) ∣ D) (hk : k ≤ n)
    {g : (MvPolynomial σ ℚ)[X]} (hg : g.natDegree ≤ n + 1) (hc : ∀ i, MvPolynomialCastRingHomCondition_2 D x s (g.coeff i))
    (hxs : D * x ≤ s) (i : ℕ) :
    MvPolynomialCastRingHomCondition_2 D (n * (x + (n + 1) * (x + 1))) (12 * n * (n + 1) * (s + D))
        ((aevalDerivative n k g).coeff i) := by
  refine (coeffInProof_17 hD hk hg hc hxs i).mono ?_
  have hnDImpl : n + 1 ≤ D := Nat.le_of_dvd hD0 hD
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h3 : (n + 1) * (D * x) ≤ (n + 1) * s := Nat.mul_le_mul_left _ hxs
  have key : D * (x + (n + 1) * (x + 1)) +
      ((D * ((n + 1) * (x + 1)) + (2 * n + 1) + s + (n + 1) * (D + s + n) + (n + 2)) + 2 + n) ≤
      12 * (n + 1) * (s + D) := by nlinarith
  calc _ = n * (D * (x + (n + 1) * (x + 1)) +
        ((D * ((n + 1) * (x + 1)) + (2 * n + 1) + s + (n + 1) * (D + s + n) + (n + 2)) + 2 +
            n)) := by ring
    _ ≤ n * (12 * (n + 1) * (s + D)) := Nat.mul_le_mul_left _ key
    _ = _ := by ring

theorem coeffLeFactorial {D : ℕ} (hD0 : 0 < D) : ∀ (n x s : ℕ) (g : (MvPolynomial σ ℚ)[X]),
    n.factorial ∣ D → g.natDegree ≤ n → D * x ≤ s → (∀ i, MvPolynomialCastRingHomCondition_2 D x s (g.coeff i)) →
    ∀ q ∈ rangeCoeff_2 n g, ∃ x', x' + 1 ≤ n.factorial ^ 2 * (x + 1) ∧
      MvPolynomialCastRingHomCondition_2 D x' (13 ^ n * n.factorial ^ 2 * (s + D)) q
  | 0, _, _, _, _, _, _, _, q, hq => by simp [rangeCoeff_2] at hq
  | n + 1, x, s, g, hfac, hg, hxs, hc, q, hq => by
    simp only [rangeCoeff_2, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap] at hq
    have hdvd : (n + 1) ∣ D := (Nat.dvd_factorial (by omega) le_rfl).trans hfac
    have hMvPolynomialEval_2 : n.factorial ∣ D := (Nat.factorial_dvd_factorial (by omega)).trans hfac
    have hF : 0 < n.factorial := Nat.factorial_pos n
    have hP : 0 < 13 ^ n := by positivity
    rw [Nat.factorial_succ, pow_succ 13 n]
    rcases hq with (⟨i, -, rfl⟩ | hq) | ⟨k, hk, hq⟩
    · refine ⟨x, ?_, (hc i).mono ?_⟩
      · have : 1 ≤ ((n + 1) * n.factorial) ^ 2 := Nat.one_le_pow _ _ (by positivity)
        nlinarith
      · have : 1 ≤ 13 ^ n * 13 * ((n + 1) * n.factorial) ^ 2 :=
            Nat.one_le_iff_ne_zero.mpr (by positivity)
        calc s ≤ 1 * (s + D) := by omega
          _ ≤ _ := Nat.mul_le_mul_right _ this
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [rangeCoeff_2] at hq
      obtain ⟨x', hx', h'⟩ := coeffLeFactorial hD0 n (x + 1) (D + s) (derivativeInProof n g) hMvPolynomialEval_2
        ((natDegree_smul_le _ _).trans ((natDegree_derivative_le g).trans (by omega)))
        (by rw [mul_add, mul_one, add_comm]; exact Nat.add_le_add_left hxs D)
        (coeffInProof_22 hdvd hg hc) q hq
      refine ⟨x', ?_, h'.mono ?_⟩
      · have h5 : 2 ≤ (n + 1) ^ 2 := by nlinarith
        have h4 : x + 1 + 1 ≤ (n + 1) ^ 2 * (x + 1) := by
          nlinarith [Nat.mul_le_mul_right (x + 1) h5]
        calc x' + 1 ≤ n.factorial ^ 2 * (x + 1 + 1) := hx'
          _ ≤ n.factorial ^ 2 * ((n + 1) ^ 2 * (x + 1)) := Nat.mul_le_mul_left _ h4
          _ = ((n + 1) * n.factorial) ^ 2 * (x + 1) := by ring
      · calc 13 ^ n * n.factorial ^ 2 * (D + s + D) ≤
              13 ^ n * n.factorial ^ 2 * (13 * (n + 1) ^ 2 * (s + D)) :=
            Nat.mul_le_mul_left _ (by
              have h5 : 2 ≤ 13 * (n + 1) ^ 2 := by nlinarith
              nlinarith [Nat.mul_le_mul_right (s + D) h5])
          _ = _ := by ring
    · have hk' : k ≤ n := Nat.lt_succ_iff.mp hk
      have hnDImpl : n + 1 ≤ D := Nat.le_of_dvd hD0 hdvd
      obtain ⟨x', hx', h'⟩ := coeffLeFactorial hD0 n (n * (x + (n + 1) * (x + 1)))
        (12 * n * (n + 1) * (s + D)) (aevalDerivative n k g) hMvPolynomialEval_2
            (XPowCompNatDegreeHasseDerivLeTheory.charpolyLeN _)
        (by
          have h3 : (n + 1) * (D * x) ≤ (n + 1) * s := Nat.mul_le_mul_left _ hxs
          have key : D * (x + (n + 1) * (x + 1)) ≤ 12 * (n + 1) * (s + D) := by nlinarith
          calc D * (n * (x + (n + 1) * (x + 1))) = n * (D * (x + (n + 1) * (x + 1))) := by ring
            _ ≤ n * (12 * (n + 1) * (s + D)) := Nat.mul_le_mul_left _ key
            _ = _ := by ring)
        (coeffInProof_21 hD0 hdvd hk' hg hc hxs) q hq
      refine ⟨x', ?_, h'.mono ?_⟩
      · have h4 : n * (x + (n + 1) * (x + 1)) + 1 ≤ (n + 1) ^ 2 * (x + 1) := by nlinarith
        calc x' + 1 ≤ n.factorial ^ 2 * (n * (x + (n + 1) * (x + 1)) + 1) := hx'
          _ ≤ n.factorial ^ 2 * ((n + 1) ^ 2 * (x + 1)) := Nat.mul_le_mul_left _ h4
          _ = ((n + 1) * n.factorial) ^ 2 * (x + 1) := by ring
      · calc 13 ^ n * n.factorial ^ 2 * (12 * n * (n + 1) * (s + D) + D) ≤
              13 ^ n * n.factorial ^ 2 * (13 * (n + 1) ^ 2 * (s + D)) :=
            Nat.mul_le_mul_left _ (by nlinarith)
          _ = _ := by ring

end CoeCompRingHomApplyNatDegreeHasseTheory
end ExplicitBounds.NumberFieldAbc.FinalStage
