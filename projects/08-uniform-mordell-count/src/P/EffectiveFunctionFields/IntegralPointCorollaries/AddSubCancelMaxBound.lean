module
public import P.EffectiveFunctionFields.IntegralPointCorollaries.CorollariesIntegralCondition
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.FieldTheory.Perfect

@[expose] public section

noncomputable section
namespace Corollaries.Integral
open NumberField Height Module Polynomial Arithmetic.V AbcStatement Corollaries.Curves

private lemma addIdentity_936 (a : ℕ) (A B : ℤ[X]) (x y : ℤ) :
    mvPolynomialIteratedPreimage a (A + B) x y = mvPolynomialIteratedPreimage a A x y + mvPolynomialIteratedPreimage a B x y := by
  simp only [mvPolynomialIteratedPreimage, coeff_add, add_mul, Finset.sum_add_distrib]

private lemma algebraMapIdentity_115 (a : ℕ) (A : ℤ[X]) (x y : ℤ) :
    ((mvPolynomialIteratedPreimage a A x y : ℤ) : ℚ) = mvPolynomialIteratedPreimage a (A.map (Int.castRingHom ℚ)) x y := by
  simp [mvPolynomialIteratedPreimage, coeff_map]

private lemma coeffIdentity_107 {K : Type} [CommRing K] (a : ℕ) (A : K[X]) (x : K) :
    mvPolynomialIteratedPreimage a A x 0 = A.coeff a * x ^ a := by
  rw [mvPolynomialIteratedPreimage, Finset.sum_eq_single a]
  · simp
  · intro i hi hNeInProof
    have : 0 < a - i := by have := Finset.mem_range.mp hi; omega
    simp [zero_pow this.ne']
  · simp

private lemma evalIdentity_407 {K : Type} [Field K] (a : ℕ) (A : K[X]) (hA : A.natDegree ≤ a)
    (x y : K) (hy : y ≠ 0) : mvPolynomialIteratedPreimage a A x y = y ^ a * A.eval (x / y) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hA), mvPolynomialIteratedPreimage, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  conv_rhs => rw [← Nat.sub_add_cancel hi', pow_add]
  rw [div_pow]
  field_simp

private lemma addEqMul_60 {K : Type} [Field K] (a b : ℕ) (A B : K[X])
    (hA : A.natDegree ≤ a) (hB : B.natDegree ≤ b) (x y : K) :
    mvPolynomialIteratedPreimage (a + b) (A * B) x y = mvPolynomialIteratedPreimage a A x y * mvPolynomialIteratedPreimage b B x y := by
  rcases eq_or_ne y 0 with rfl | hy
  · rw [coeffIdentity_107, coeffIdentity_107, coeffIdentity_107,
      coeff_mul_add_eq_of_natDegree_le hA hB, pow_add]
    ring
  · rw [evalIdentity_407 _ _ (natDegree_mul_le.trans (add_le_add hA hB)) _ _ hy,
      evalIdentity_407 _ _ hA _ _ hy, evalIdentity_407 _ _ hB _ _ hy, eval_mul, pow_add]
    ring

private lemma addEqMul_93 (a b : ℕ) (A B : ℤ[X]) (hA : A.natDegree ≤ a)
    (hB : B.natDegree ≤ b) (x y : ℤ) :
    mvPolynomialIteratedPreimage (a + b) (A * B) x y = mvPolynomialIteratedPreimage a A x y * mvPolynomialIteratedPreimage b B x y := by
  have h := addEqMul_60 a b (A.map (Int.castRingHom ℚ)) (B.map (Int.castRingHom ℚ))
    (natDegree_map_le.trans hA) (natDegree_map_le.trans hB) x y
  rw [← Polynomial.map_mul, ← algebraMapIdentity_115, ← algebraMapIdentity_115, ← algebraMapIdentity_115] at h
  exact_mod_cast h

private lemma powIdentity_1013 (k : ℕ) (r x y : ℤ) :
    mvPolynomialIteratedPreimage k (C r * X ^ k) x y = r * x ^ k := by
  rw [mvPolynomialIteratedPreimage, Finset.sum_eq_single k]
  · simp
  · intro i _ hNeInProof
    simp [coeff_X_pow, hNeInProof]
  · simp

private lemma mulEqPow_65 (k : ℕ) (r x y : ℤ) :
    mvPolynomialIteratedPreimage k (C r * 1) x y = r * y ^ k := by
  rw [mvPolynomialIteratedPreimage, Finset.sum_eq_single 0]
  · simp
  · intro i _ hNeInProof
    rw [mul_one, coeff_C]
    simp [hNeInProof]
  · simp

private lemma maxUnfold_5 (a : ℕ) (A : ℤ[X]) (B : ℤ) (hB : ∀ i, |A.coeff i| ≤ B)
    (x y : ℤ) :
    |mvPolynomialIteratedPreimage a A x y| ≤ ((a + 1 : ℕ) : ℤ) * B * max |x| |y| ^ a := by
  unfold mvPolynomialIteratedPreimage
  calc |∑ i ∈ Finset.range (a + 1), A.coeff i * x ^ i * y ^ (a - i)|
      ≤ ∑ i ∈ Finset.range (a + 1), |A.coeff i * x ^ i * y ^ (a - i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range (a + 1), B * max |x| |y| ^ a := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [abs_mul, abs_mul, abs_pow, abs_pow]
        have h1 : |x| ^ i ≤ max |x| |y| ^ i :=
          pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) _
        have h2 : |y| ^ (a - i) ≤ max |x| |y| ^ (a - i) :=
          pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _
        have he : max |x| |y| ^ a = max |x| |y| ^ i * max |x| |y| ^ (a - i) := by
          rw [← pow_add, Nat.add_sub_cancel' hi']
        rw [he, mul_assoc]
        exact mul_le_mul (hB i) (mul_le_mul h1 h2 (by positivity) (by positivity)) (by positivity)
          ((abs_nonneg _).trans (hB i))
    _ = ((a + 1 : ℕ) : ℤ) * B * max |x| |y| ^ a := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

private lemma sylvesterLeB (f g : ℤ[X]) (m : ℕ) (B : ℤ) (hB0 : 0 ≤ B)
    (hf : ∀ i, |f.coeff i| ≤ B) (hg : ∀ i, |g.coeff i| ≤ B) (i j : Fin (m + m)) :
    |sylvester f g m m i j| ≤ B := by
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs <;> simp [hg, hB0]
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs <;> simp [hf, hB0]

private lemma detLeCard_5 {k : ℕ} (S : Matrix (Fin k) (Fin k) ℤ) (B : ℤ)
    (hS : ∀ i j, |S i j| ≤ B) :
    |S.det| ≤ k.factorial * B ^ k := by
  simpa [nsmul_eq_mul] using Matrix.det_le (abv := AbsoluteValue.abs) hS

private lemma adjugateLeFactorial_4 {k : ℕ} (S : Matrix (Fin k) (Fin k) ℤ) (B : ℤ) (hB : 1 ≤ B)
    (hS : ∀ i j, |S i j| ≤ B) (i j : Fin k) : |S.adjugate i j| ≤ k.factorial * B ^ k := by
  rw [Matrix.adjugate_apply]
  refine detLeCard_5 _ _ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs <;> simp <;> linarith
  · exact hS a b

private lemma resultantNeZero_13 {K : Type} [Field K] (f g : K[X]) (m : ℕ)
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ m) (hfg : IsCoprime f g)
    (h : f.coeff m ≠ 0 ∨ g.coeff m ≠ 0) : resultant f g m m ≠ 0 := by
  rcases h with h | h
  · have hfm : f.natDegree = m := natDegree_eq_of_le_of_coeff_ne_zero hf h
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hg
    have e : resultant f g m m = f.coeff m ^ k * resultant f g m g.natDegree := by
      have := resultant_add_right_deg f g m g.natDegree k le_rfl
      rwa [← hk] at this
    rw [e]
    refine mul_ne_zero (pow_ne_zero _ h) ?_
    have := resultant_ne_zero f g hfg
    rwa [hfm] at this
  · have hgm : g.natDegree = m := natDegree_eq_of_le_of_coeff_ne_zero hg h
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hf
    have e : resultant f g m m =
        (-1) ^ (m * k) * g.coeff m ^ k * resultant f g f.natDegree m := by
      have := resultant_add_left_deg f g f.natDegree m k le_rfl
      rwa [← hk] at this
    rw [e]
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ h)) ?_
    have := resultant_ne_zero f g hfg
    rwa [hgm] at this

private lemma rangeIdentity_14 (f g : ℤ[X]) (m : ℕ) (hf : f.natDegree ≤ m)
    (hg : g.natDegree ≤ m) (T : ℤ[X]) (hT : T ∈ degreeLT ℤ (m + m))
    (coefficientNormInProof : ∀ i, |T.coeff i| ≤ 1) (B : ℤ) (hB0 : 0 ≤ B)
    (hB : ∀ i j, |(sylvester f g m m).adjugate i j| ≤ B) :
    ∃ p q : ℤ[X], p.degree < m ∧ q.degree < m ∧
      (∀ i, |p.coeff i| ≤ (m + m : ℕ) * B) ∧
      (∀ i, |q.coeff i| ≤ (m + m : ℕ) * B) ∧ f * q + g * p = C (resultant f g m m) * T := by
  set PQ := adjSylvester (m := m) (n := m) f g ⟨T, hT⟩ with hPQ
  have key := congrArg Subtype.val
    (LinearMap.congr_fun (sylveserMap_comp_adjSylvester f g hf hg) ⟨T, hT⟩)
  have hrepr := LinearMap.toMatrix_mulVec_repr (degreeLT.basis ℤ (m + m))
    (((degreeLT.basis ℤ m).prod (degreeLT.basis ℤ m)).reindex finSumFinEquiv)
    (adjSylvester (m := m) (n := m) f g) ⟨T, hT⟩
  simp only [adjSylvester, LinearMap.toMatrix_toLin] at hrepr
  rw [← adjSylvester, ← hPQ] at hrepr
  have hbound : ∀ k, |((sylvester f g m m).adjugate.mulVec
      ((degreeLT.basis ℤ (m + m)).repr ⟨T, hT⟩)) k| ≤ (m + m : ℕ) * B := by
    intro k
    simp only [Matrix.mulVec, dotProduct, degreeLT.basis_repr]
    calc _ ≤ ∑ j, |(sylvester f g m m).adjugate k j * T.coeff j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin (m + m), B := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          have := hB k j
          have := coefficientNormInProof j
          nlinarith [abs_nonneg ((sylvester f g m m).adjugate k j), abs_nonneg (T.coeff j)]
      _ = (m + m : ℕ) * B := by simp
  refine ⟨PQ.1, PQ.2, mem_degreeLT.mp PQ.1.2, mem_degreeLT.mp PQ.2.2, fun i => ?_,
    fun i => ?_, ?_⟩
  · by_cases hi : i < m
    · have := congrFun hrepr (finSumFinEquiv (Sum.inl ⟨i, hi⟩))
      simp only [Basis.repr_reindex_apply, Equiv.symm_apply_apply, Basis.prod_repr_inl,
        degreeLT.basis_repr] at this
      rw [← this]
      exact hbound _
    · rw [coeff_eq_zero_of_degree_lt
        ((mem_degreeLT.mp PQ.1.2).trans_le (by exact_mod_cast not_lt.mp hi))]
      simpa using mul_nonneg (Nat.cast_nonneg (m + m)) hB0
  · by_cases hi : i < m
    · have := congrFun hrepr (finSumFinEquiv (Sum.inr ⟨i, hi⟩))
      simp only [Basis.repr_reindex_apply, Equiv.symm_apply_apply, Basis.prod_repr_inr,
        degreeLT.basis_repr] at this
      rw [← this]
      exact hbound _
    · rw [coeff_eq_zero_of_degree_lt
        ((mem_degreeLT.mp PQ.2.2).trans_le (by exact_mod_cast not_lt.mp hi))]
      simpa using mul_nonneg (Nat.cast_nonneg (m + m)) hB0
  · simpa [← hPQ, Algebra.smul_def] using key

private lemma derivativeEqCoeff_3 (n : ℕ) (φ : ℤ[X]) (i : ℕ) :
    (n • φ - X * derivative φ).coeff i = ((n : ℤ) - i) * φ.coeff i := by
  rcases i with _ | i
  · simp
  · rw [coeff_sub, coeff_smul, coeff_X_mul, coeff_derivative, nsmul_eq_mul]
    push_cast
    ring

theorem maxBound_33 (m : ℕ) (hm : 2 ≤ m) (D : ℕ)
    (hC : 4 * m * m * (m + m).factorial * (m + 1) ^ (m + m) + (m + m) ≤ D) (φ : ℤ[X]) (H : ℕ)
    (hsq : SquarefreeNatDegreeCondition_2 (m + 1) (φ.map (Int.castRingHom ℚ))) (hH : ∀ i, |φ.coeff i| ≤ H) :
    ∃ R : ℤ, R ≠ 0 ∧ |R| ≤ D * H ^ D ∧ ∀ x y : ℤ,
      (IsCoprime x y → ∀ q : ℤ, q ∣ mvPolynomialIteratedPreimage m φ.derivative x y →
        q ∣ mvPolynomialIteratedPreimage m ((m + 1) • φ - X * φ.derivative) x y → q ∣ R) ∧
      max |x| |y| ^ m ≤ D * H ^ D *
        max |mvPolynomialIteratedPreimage m φ.derivative x y| |mvPolynomialIteratedPreimage m ((m + 1) • φ - X * φ.derivative) x y| := by
  set f := derivative φ with eNNReal_17
  set g := (m + 1) • φ - X * derivative φ with finitePlaceLog_9
  set ι := Int.castRingHom ℚ
  have hdm : (φ.map ι).natDegree = φ.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int _) φ
  have hConstantCoeffEqZero : φ ≠ 0 := by
    rintro rfl
    exact hsq.1.ne_zero (Polynomial.map_zero ι)
  have hdegImpl : φ.natDegree = m + 1 ∨ φ.natDegree = m := by
    rcases hsq.2 with h | h <;> rw [hdm] at h <;> omega
  have expInProof_149 : (1 : ℤ) ≤ H := (Int.one_le_abs (leadingCoeff_ne_zero.mpr hConstantCoeffEqZero)).trans (hH _)
  have hφc : ∀ i, m + 1 < i → φ.coeff i = 0 := fun i hi =>
    coeff_eq_zero_of_natDegree_lt (by omega)
  have hfc : ∀ i, |f.coeff i| ≤ ((m : ℤ) + 1) * H := by
    intro i
    rw [eNNReal_17, coeff_derivative]
    by_cases hi : i + 1 ≤ m + 1
    · rw [abs_mul, mul_comm]
      have h1 : |((i : ℤ) + 1)| ≤ (m : ℤ) + 1 := by
        rw [abs_of_nonneg (by positivity)]
        exact_mod_cast hi
      exact mul_le_mul h1 (hH _) (abs_nonneg _) (by positivity)
    · rw [hφc _ (by omega)]
      simp only [zero_mul, abs_zero]
      positivity
  have hgcImpl : ∀ i, |g.coeff i| ≤ ((m : ℤ) + 1) * H := by
    intro i
    rw [finitePlaceLog_9, derivativeEqCoeff_3]
    by_cases hi : i ≤ m + 1
    · rw [abs_mul]
      have h1 : |(((m + 1 : ℕ) : ℤ) - i)| ≤ (m : ℤ) + 1 := by
        rw [abs_le]
        constructor <;> push_cast <;> omega
      exact mul_le_mul h1 (hH _) (abs_nonneg _) (by positivity)
    · rw [hφc _ (by omega)]
      simp only [mul_zero, abs_zero]
      positivity
  have hfd : f.natDegree ≤ m := (natDegree_derivative_le φ).trans (by omega)
  have hgd : g.natDegree ≤ m := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [finitePlaceLog_9, derivativeEqCoeff_3]
    by_cases h : N = m + 1
    · subst h
      simp
    · rw [hφc _ (by omega), mul_zero]
  have hS := sylvesterLeB f g m _ (by positivity) hfc hgcImpl
  have hB1 : (1 : ℤ) ≤ ((m : ℤ) + 1) * H := by nlinarith
  have hadj := adjugateLeFactorial_4 _ _ hB1 hS
  have hdetImpl : |resultant f g m m| ≤ (m + m).factorial * (((m : ℤ) + 1) * H) ^ (m + m) := by
    rw [resultant]
    simpa [Fintype.card_fin] using detLeCard_5 _ _ hS
  have hR0Impl : resultant f g m m ≠ 0 := by
    have hsep : IsCoprime (φ.map ι) (derivative (φ.map ι)) :=
      PerfectField.separable_iff_squarefree.mpr hsq.1
    have hu : IsUnit (((m + 1 : ℕ) : ℚ[X])) := by
      rw [← map_natCast C]
      exact isUnit_C.mpr (Ne.isUnit (by positivity))
    have h2 := ((isCoprime_mul_unit_left_left hu _ _).mpr hsep).add_mul_left_left (-X)
    have e1 : f.map ι = derivative (φ.map ι) := (derivative_map φ ι).symm
    have e2 : g.map ι = ((m + 1 : ℕ) : ℚ[X]) * φ.map ι + derivative (φ.map ι) * (-X) := by
      rw [finitePlaceLog_9, nsmul_eq_mul, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul,
        Polynomial.map_natCast, map_X, ← derivative_map]
      ring
    have hcop : IsCoprime (f.map ι) (g.map ι) := by
      rw [e1, e2]
      exact h2.symm
    have hcoefImpl : (f.map ι).coeff m ≠ 0 ∨ (g.map ι).coeff m ≠ 0 := by
      simp only [coeff_map, map_ne_zero_iff _ (RingHom.injective_int ι)]
      rcases hdegImpl with h | h
      · left
        rw [eNNReal_17, coeff_derivative]
        have : φ.coeff (m + 1) ≠ 0 := by
          rw [← h]
          exact leadingCoeff_ne_zero.mpr hConstantCoeffEqZero
        exact mul_ne_zero this (by positivity)
      · right
        rw [finitePlaceLog_9, derivativeEqCoeff_3]
        have : φ.coeff m ≠ 0 := by
          rw [← h]
          exact leadingCoeff_ne_zero.mpr hConstantCoeffEqZero
        simpa using this
    have := resultantNeZero_13 _ _ m (natDegree_map_le.trans hfd)
      (natDegree_map_le.trans hgd) hcop hcoefImpl
    rw [resultant_map_map] at this
    intro h
    exact this (by simp [h])
  have hB0 : (0 : ℤ) ≤ (m + m).factorial * (((m : ℤ) + 1) * H) ^ (m + m) := by positivity
  obtain ⟨p₁, q₁, hp₁, hq₁, hRangeIdentity_69, hRangeIdentity_67, e₁⟩ := rangeIdentity_14 f g m hfd hgd
    (X ^ (m + (m - 1))) (mem_degreeLT.mpr (by rw [degree_X_pow]; exact_mod_cast (by omega)))
    (fun i => by rw [coeff_X_pow]; split_ifs <;> simp) _ hB0 hadj
  obtain ⟨p₂, q₂, hp₂, hq₂, hRangeIdentity_71, hPowEqLeTrans_64, e₂⟩ := rangeIdentity_14 f g m hfd hgd
    1 (mem_degreeLT.mpr (by rw [degree_one]; exact_mod_cast (by omega)))
    (fun i => by rw [coeff_one]; split_ifs <;> simp) _ hB0 hadj
  have hnd : ∀ p : ℤ[X], p.degree < m → p.natDegree ≤ m - 1 := fun p hp =>
    natDegree_le_iff_coeff_eq_zero.mpr fun N hN =>
      coeff_eq_zero_of_degree_lt (hp.trans_le (by exact_mod_cast (by omega : m ≤ N)))
  have form : ∀ p q : ℤ[X], p.degree < m → q.degree < m → ∀ x y : ℤ,
      mvPolynomialIteratedPreimage (m + (m - 1)) (f * q + g * p) x y =
        mvPolynomialIteratedPreimage m f x y * mvPolynomialIteratedPreimage (m - 1) q x y +
          mvPolynomialIteratedPreimage m g x y * mvPolynomialIteratedPreimage (m - 1) p x y := by
    intro p q hp hq x y
    rw [addIdentity_936, addEqMul_93 _ _ _ _ hfd (hnd q hq), addEqMul_93 _ _ _ _ hgd (hnd p hp)]
  set R := resultant f g m m with hR
  set e := m + (m - 1) with he
  have h₁ : ∀ x y : ℤ, mvPolynomialIteratedPreimage m f x y * mvPolynomialIteratedPreimage (m - 1) q₁ x y +
      mvPolynomialIteratedPreimage m g x y * mvPolynomialIteratedPreimage (m - 1) p₁ x y = R * x ^ e := by
    intro x y
    rw [← form _ _ hp₁ hq₁, e₁, powIdentity_1013]
  have h₂ : ∀ x y : ℤ, mvPolynomialIteratedPreimage m f x y * mvPolynomialIteratedPreimage (m - 1) q₂ x y +
      mvPolynomialIteratedPreimage m g x y * mvPolynomialIteratedPreimage (m - 1) p₂ x y = R * y ^ e := by
    intro x y
    rw [← form _ _ hp₂ hq₂, e₂, mulEqPow_65]
  set Bp : ℤ := ((m + m : ℕ) : ℤ) * ((m + m).factorial * (((m : ℤ) + 1) * H) ^ (m + m))
    with hBLtP
  have hbig : 2 * (m : ℤ) * Bp ≤ (D : ℤ) * (H : ℤ) ^ D := by
    have e3Impl : 2 * (m : ℤ) * Bp =
        ((4 * m * m * (m + m).factorial * (m + 1) ^ (m + m) : ℕ) : ℤ) *
          (H : ℤ) ^ (m + m) := by
      rw [hBLtP]
      push_cast
      rw [mul_pow]
      ring
    rw [e3Impl]
    exact mul_le_mul (by exact_mod_cast (by omega)) (pow_le_pow_right₀ expInProof_149 (by omega))
      (by positivity) (by positivity)
  refine ⟨R, hR0Impl, ?_, fun x y => ⟨?_, ?_⟩⟩
  · refine hdetImpl.trans (le_trans ?_ hbig)
    rw [hBLtP]
    push_cast
    have : (1 : ℤ) ≤ 2 * m * (m + m) := by nlinarith
    nlinarith
  · intro hxy q hq1Impl hq2Impl
    have d1 : q ∣ R * x ^ e := by
      rw [← h₁]
      exact dvd_add (dvd_mul_of_dvd_left hq1Impl _) (dvd_mul_of_dvd_left hq2Impl _)
    have d2 : q ∣ R * y ^ e := by
      rw [← h₂]
      exact dvd_add (dvd_mul_of_dvd_left hq1Impl _) (dvd_mul_of_dvd_left hq2Impl _)
    obtain ⟨u, v, huv⟩ := hxy.pow (m := e) (n := e)
    have hEvalGt : R = u * (R * x ^ e) + v * (R * y ^ e) := by linear_combination (-R) * huv
    rw [hEvalGt]
    exact dvd_add (dvd_mul_of_dvd_right d1 _) (dvd_mul_of_dvd_right d2 _)
  · set M := max |x| |y| with hM
    set subalgebraInProof_8 := max |mvPolynomialIteratedPreimage m f x y| |mvPolynomialIteratedPreimage m g x y| with monicInProof_33
    have hP : ∀ p : ℤ[X], (∀ i, |p.coeff i| ≤ Bp) →
        |mvPolynomialIteratedPreimage (m - 1) p x y| ≤ m * Bp * M ^ (m - 1) := by
      intro p hp
      have := maxUnfold_5 (m - 1) p Bp hp x y
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)] at this
    have comb : ∀ P Q t : ℤ, mvPolynomialIteratedPreimage m f x y * Q + mvPolynomialIteratedPreimage m g x y * P = R * t →
        |P| ≤ m * Bp * M ^ (m - 1) → |Q| ≤ m * Bp * M ^ (m - 1) →
        |R| * |t| ≤ 2 * (m * Bp * M ^ (m - 1)) * subalgebraInProof_8 := by
      intro P Q t h hPb hQb
      rw [← abs_mul, ← h]
      calc _ ≤ |mvPolynomialIteratedPreimage m f x y * Q| + |mvPolynomialIteratedPreimage m g x y * P| := abs_add_le _ _
        _ = |mvPolynomialIteratedPreimage m f x y| * |Q| + |mvPolynomialIteratedPreimage m g x y| * |P| := by rw [abs_mul, abs_mul]
        _ ≤ subalgebraInProof_8 * (m * Bp * M ^ (m - 1)) + subalgebraInProof_8 * (m * Bp * M ^ (m - 1)) := by
            have g0Impl : 0 ≤ subalgebraInProof_8 := (abs_nonneg _).trans (le_max_left _ _)
            exact add_le_add (mul_le_mul (le_max_left _ _) hQb (abs_nonneg _) g0Impl)
              (mul_le_mul (le_max_right _ _) hPb (abs_nonneg _) g0Impl)
        _ = 2 * (m * Bp * M ^ (m - 1)) * subalgebraInProof_8 := by ring
    have hx := comb _ _ _ (h₁ x y) (hP _ hRangeIdentity_69) (hP _ hRangeIdentity_67)
    have hy := comb _ _ _ (h₂ x y) (hP _ hRangeIdentity_71) (hP _ hPowEqLeTrans_64)
    rw [abs_pow] at hx hy
    have primeCondition_23 : |R| * M ^ e ≤ 2 * (m * Bp * M ^ (m - 1)) * subalgebraInProof_8 := by
      rcases max_choice |x| |y| with h | h
      · rwa [show M ^ e = |x| ^ e by rw [hM, h]]
      · rwa [show M ^ e = |y| ^ e by rw [hM, h]]
    have hG0Impl : 0 ≤ subalgebraInProof_8 := (abs_nonneg _).trans (le_max_left _ _)
    have hValueNonneg_109 : 0 ≤ Bp := by positivity
    have hkeyImpl : M ^ m ≤ 2 * m * Bp * subalgebraInProof_8 := by
      have hM0Impl : 0 ≤ M := (abs_nonneg _).trans (le_max_left _ _)
      rcases hM0Impl.lt_or_eq with hMp | cardInProof_128
      · have hR1 : (1 : ℤ) ≤ |R| := Int.one_le_abs hR0Impl
        have hpos : 0 < M ^ (m - 1) := pow_pos hMp _
        have : M ^ m * M ^ (m - 1) ≤ (2 * m * Bp * subalgebraInProof_8) * M ^ (m - 1) := by
          calc M ^ m * M ^ (m - 1) = M ^ e := by rw [he, pow_add]
            _ ≤ |R| * M ^ e := le_mul_of_one_le_left (by positivity) hR1
            _ ≤ 2 * (m * Bp * M ^ (m - 1)) * subalgebraInProof_8 := primeCondition_23
            _ = (2 * m * Bp * subalgebraInProof_8) * M ^ (m - 1) := by ring
        exact le_of_mul_le_mul_right this hpos
      · rw [← cardInProof_128, zero_pow (by omega)]
        positivity
    calc M ^ m ≤ 2 * m * Bp * subalgebraInProof_8 := hkeyImpl
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hbig) hG0Impl

theorem addSubCancelMaxBound : CastRingHomCoeffCondition_4 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  exact ⟨_, fun φ H hsq hH => maxBound_33 m (by omega) _ le_rfl φ H hsq hH⟩

end Corollaries.Integral
