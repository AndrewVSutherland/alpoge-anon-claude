import Mathlib
import P.EllipticTranscendence.DifferentialElimination.DerivativePoly
import P.EllipticTranscendence.DifferentialElimination.BinaryPolynomialEqMatrix

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.M.FalseMainTheory

open Polynomial

noncomputable section

section Coeff

variable {zilberPinkHeightsIdentity : Type} [Field zilberPinkHeightsIdentity]

theorem derivativeEqCoeff_5 (G : (zilberPinkHeightsIdentity[X])[X]) (i : ℕ) :
    ((X : (zilberPinkHeightsIdentity[X])[X]) ^ 2 * derivative G).coeff i = ((i : zilberPinkHeightsIdentity[X]) - 1) * (X * G).coeff i := by
  rcases i with _ | _ | j
  · rw [coeff_X_pow_mul', if_neg (by omega), coeff_X_mul_zero]; simp
  · rw [coeff_X_pow_mul', if_neg (by omega)]; simp
  · rw [coeff_X_pow_mul', if_pos (by omega), coeff_X_mul, coeff_derivative]
    push_cast; ring_nf

theorem coeffEqDerivative_12 (G : (zilberPinkHeightsIdentity[X])[X]) (i : ℕ) :
    (ratFuncSubmodule_4 G).coeff i = 2 * X * (X - 1) * derivative (G.coeff i)
      - (X ^ 2 - X) * (G.coeff (i + 1) * ((i : zilberPinkHeightsIdentity[X]) + 1)) - ((i : zilberPinkHeightsIdentity[X]) - 1) * (X * G).coeff i := by
  rw [ratFuncSubmodule_4, coeff_sub, coeff_C_mul, coeffEqDerivative_8, add_mul, coeff_add, coeff_C_mul, coeff_derivative,
    derivativeEqCoeff_5]
  ring

theorem coeffIdentity_264 (G : (zilberPinkHeightsIdentity[X])[X]) (b c : zilberPinkHeightsIdentity[X]) (i : ℕ) :
    ((C b - C c * X) * G).coeff i = b * G.coeff i - c * (X * G).coeff i := by
  rw [sub_mul, coeff_sub, coeff_C_mul, mul_assoc, coeff_C_mul]

end Coeff

section subringInProof_10

variable {zilberPinkHeightsIdentity K : Type} [Field zilberPinkHeightsIdentity] [Field K] [Algebra zilberPinkHeightsIdentity K]

theorem natDegreeIdentity_32 (l r : K) (G : (zilberPinkHeightsIdentity[X])[X]) (hG : G ≠ 0) (logHeightLeFinrank : ev l r G = 0)
    (hm1 : 1 ≤ G.natDegree)
    (hminImpl : ∀ H : (zilberPinkHeightsIdentity[X])[X], ev l r H = 0 → H.natDegree < G.natDegree → H = 0)
    (hprim : ∀ c : zilberPinkHeightsIdentity[X], C c ∣ G → IsUnit c) (hL : ev l r (ratFuncSubmodule_4 G) = 0) :
    ∃ b : zilberPinkHeightsIdentity[X], ratFuncSubmodule_4 G = (C b - C (G.natDegree : zilberPinkHeightsIdentity[X]) * X) * G := by
  set m := G.natDegree with hm
  set g := G.leadingCoeff with hg
  have hg0 : g ≠ 0 := leadingCoeff_ne_zero.mpr hG
  set H := ratFuncSubmodule_4 G + C (m : zilberPinkHeightsIdentity[X]) * X * G with hH
  have hHc : ∀ i, m < i → H.coeff i = 0 := by
    intro i hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [hH, coeff_add, coeffEqDerivative_12, show C (m : zilberPinkHeightsIdentity[X]) * X * G = C (m : zilberPinkHeightsIdentity[X]) * (X * G) by ring,
      coeff_C_mul, coeff_X_mul,
      coeff_eq_zero_of_natDegree_lt (show m < j + 1 by omega),
      coeff_eq_zero_of_natDegree_lt (show m < j + 1 + 1 by omega)]
    by_cases hj : j = m
    · subst hj; simp only [derivative_zero, mul_zero, zero_mul, sub_zero]; push_cast; ring
    · rw [coeff_eq_zero_of_natDegree_lt (show m < j by omega)]; simp
  have differentiableOnBall_4 : H.natDegree ≤ m := natDegree_le_iff_coeff_eq_zero.mpr hHc
  have hRingHomDistinct : ev l r H = 0 := by
    rw [hH, addIdentity_16, searchProcedureMvPolynomial, searchProcedureMvPolynomial, hL, logHeightLeFinrank]; simp
  set H' := C g * H - C (H.coeff m) * G with hHImpl
  have hCoeffXMul : ev l r H' = 0 := by
    rw [hHImpl, evalIdentity_16, searchProcedureMvPolynomial, searchProcedureMvPolynomial, hRingHomDistinct, logHeightLeFinrank]; simp
  have hContinuousAtEqContinuousAtConst_2 : ∀ i, m - 1 < i → H'.coeff i = 0 := by
    intro i hi
    rw [hHImpl, coeff_sub, coeff_C_mul, coeff_C_mul]
    by_cases himImpl : i = m
    · subst himImpl
      have : G.coeff m = g := by rw [hg, hm]; rfl
      rw [this]; ring
    · rw [hHc i (by omega), coeff_eq_zero_of_natDegree_lt (show G.natDegree < i by omega)]; ring
  have hValuePos_6 : H' = 0 := hminImpl H' hCoeffXMul (by
    have := natDegree_le_iff_coeff_eq_zero.mpr hContinuousAtEqContinuousAtConst_2
    omega)
  have hdivImpl : C g ∣ C (H.coeff m) * G := ⟨H, by rw [hHImpl, sub_eq_zero] at hValuePos_6; rw [hValuePos_6]⟩
  obtain ⟨b, hb⟩ := algebraicIndependentIdentity G hprim g hg0 (H.coeff m) hdivImpl
  refine ⟨b, ?_⟩
  have h1 : C g * H = C g * (C b * G) := by
    rw [hHImpl, sub_eq_zero] at hValuePos_6; rw [hValuePos_6, hb, C_mul, mul_assoc]
  have h2 : H = C b * G := mul_left_cancel₀ (by simpa using hg0) h1
  rw [hH] at h2
  linear_combination h2

end subringInProof_10

section Pure

variable {zilberPinkHeightsIdentity : Type} [Field zilberPinkHeightsIdentity]

theorem coeffEqConstantCoeff (p : zilberPinkHeightsIdentity[X]) (n : ℕ) : (2 * X * (X - 1) * derivative p).coeff (n + 1) =
    2 * ((n : zilberPinkHeightsIdentity) * p.coeff n - ((n : zilberPinkHeightsIdentity) + 1) * p.coeff (n + 1)) := by
  have e : (2 * X * (X - 1) * derivative p : zilberPinkHeightsIdentity[X]) =
      C 2 * (X ^ 2 * derivative p) - C 2 * (X * derivative p) := by simp only [map_ofNat]; ring
  rw [e, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul', coeff_X_mul, coeff_derivative]
  rcases n with _ | n
  · simp [coeff_derivative]
  · rw [if_pos (by omega), coeff_derivative]
    simp only [show n + 1 + 1 - 2 = n by omega]
    push_cast; ring

theorem derivativeEqZero_5 (p : zilberPinkHeightsIdentity[X]) : (2 * X * (X - 1) * derivative p).coeff 0 = 0 := by
  simp [mul_coeff_zero]

theorem coeffIdentity_3 (q : zilberPinkHeightsIdentity[X]) (n : ℕ) : ((X ^ 2 - X) * q).coeff (n + 1) = (X * q).coeff n - q.coeff n := by
  rw [sub_mul, coeff_sub, pow_two, mul_assoc, coeff_X_mul, coeff_X_mul]

theorem coeffEqZero_85 (q : zilberPinkHeightsIdentity[X]) : ((X ^ 2 - X) * q).coeff 0 = 0 := by
  simp [mul_coeff_zero]

variable (G : (zilberPinkHeightsIdentity[X])[X]) (b : zilberPinkHeightsIdentity[X])

theorem derivativeEqCoeff (hLbImpl : ratFuncSubmodule_4 G = (C b - C (G.natDegree : zilberPinkHeightsIdentity[X]) * X) * G) (i : ℕ) :
    2 * X * (X - 1) * derivative (G.coeff i) - (X ^ 2 - X) * (C ((i : zilberPinkHeightsIdentity) + 1) * G.coeff (i + 1))
      - C ((i : zilberPinkHeightsIdentity) - 1) * (X * G).coeff i
      = b * G.coeff i - C (G.natDegree : zilberPinkHeightsIdentity) * (X * G).coeff i := by
  have h := congrArg (fun p => p.coeff i) hLbImpl
  simp only [coeffEqDerivative_12, coeffIdentity_264] at h
  simp only [map_add, map_sub, map_natCast, map_one]
  linear_combination h

theorem evalEqZero_145 (hprim : ∀ c : zilberPinkHeightsIdentity[X], C c ∣ G → IsUnit c)
    (hLbImpl : ratFuncSubmodule_4 G = (C b - C (G.natDegree : zilberPinkHeightsIdentity[X]) * X) * G) (c : zilberPinkHeightsIdentity) (hc : c * (c - 1) = 0) :
    b.eval c = 0 := by
  have hex : ∃ i, (G.coeff i).eval c ≠ 0 := by
    by_contra hallImpl
    simp only [not_exists, not_not] at hallImpl
    have : C (X - C c) ∣ G := (C_dvd_iff_dvd_coeff _ _).mpr (fun i => dvd_iff_isRoot.mpr (hallImpl i))
    exact not_isUnit_X_sub_C c (hprim _ this)
  classical
  obtain ⟨j, hj, hCoeffEval⟩ : ∃ j, (G.coeff j).eval c ≠ 0 ∧ ∀ i < j, (G.coeff i).eval c = 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => not_not.mp (Nat.find_min hex hi)⟩
  have hxg : ((X * G).coeff j).eval c = 0 := by
    rcases j with _ | j'
    · simp
    · rw [coeff_X_mul]; exact hCoeffEval j' (by omega)
  have h := congrArg (eval c) (derivativeEqCoeff G b hLbImpl j)
  simp only [eval_sub, eval_mul, eval_X, eval_pow, eval_ofNat, eval_C, eval_one, hxg] at h
  have h3 : b.eval c * (G.coeff j).eval c = 0 := by
    linear_combination (-1 : zilberPinkHeightsIdentity) * h + (2 * eval c (derivative (G.coeff j))
      - (((j : zilberPinkHeightsIdentity) + 1) * eval c (G.coeff (j + 1)))) * hc
  exact (mul_eq_zero.mp h3).resolve_right hj

end Pure

section coeffXMul_2

variable {zilberPinkHeightsIdentity : Type} [Field zilberPinkHeightsIdentity] (G : (zilberPinkHeightsIdentity[X])[X])

theorem coeffDistinct (hG : G ≠ 0) : ∃ k i₀ : ℕ, (∀ i, G.coeff i ≠ 0 → (G.coeff i).natDegree + i ≤ k) ∧
    G.coeff i₀ ≠ 0 ∧ (G.coeff i₀).natDegree + i₀ = k := by
  obtain ⟨i₀, hi₀, hk0Impl⟩ := Finset.exists_mem_eq_sup G.support (support_nonempty.mpr hG)
    (fun i => (G.coeff i).natDegree + i)
  refine ⟨_, i₀, fun i hi => ?_, mem_support_iff.mp hi₀, hk0Impl.symm⟩
  exact Finset.le_sup (f := fun i => (G.coeff i).natDegree + i) (mem_support_iff.mpr hi)

theorem coeffEqZero_104 (k : ℕ) (hk : ∀ i, G.coeff i ≠ 0 → (G.coeff i).natDegree + i ≤ k) (i n : ℕ)
    (h : k + 1 < n + i) : ((X * G).coeff i).coeff n = 0 := by
  rcases i with _ | j
  · simp
  · rw [coeff_X_mul]
    by_cases hj : G.coeff j = 0
    · simp [hj]
    · exact coeff_eq_zero_of_natDegree_lt (by have := hk j hj; omega)

theorem boundedDegreeMvPolynomial_7 (b : zilberPinkHeightsIdentity[X]) (hLbImpl : ratFuncSubmodule_4 G = (C b - C (G.natDegree : zilberPinkHeightsIdentity[X]) * X) * G) (hG : G ≠ 0)
    (hb0Impl : b.eval 0 = 0) (hb1 : b.eval 1 = 0) : b = 0 := by
  by_contra hb
  have hb2 : 2 ≤ b.natDegree := by
    by_contra h
    have e := eq_X_add_C_of_natDegree_le_one (show b.natDegree ≤ 1 by omega)
    rw [e] at hb0Impl hb1 hb
    simp at hb0Impl hb1
    rw [hb0Impl, add_zero] at hb1
    apply hb; rw [hb0Impl, hb1]; simp
  obtain ⟨k, i₀, hk, hgi, hk0Impl⟩ := coeffDistinct G hG
  set d := (G.coeff i₀).natDegree with hd
  have h := congrArg (fun p => p.coeff (b.natDegree + d)) (derivativeEqCoeff G b hLbImpl i₀)
  simp only [coeff_sub, coeff_C_mul] at h
  have t1 : (2 * X * (X - 1) * derivative (G.coeff i₀)).coeff (b.natDegree + d) = 0 := by
    by_cases hd0Impl : d = 0
    · rw [eq_C_of_natDegree_eq_zero hd0Impl]; simp
    · apply coeff_eq_zero_of_natDegree_lt
      have e1 : (2 * X * (X - 1) : zilberPinkHeightsIdentity[X]).natDegree ≤ 2 := by compute_degree
      have e2 := natDegree_derivative_le (G.coeff i₀)
      have e3Impl := natDegree_mul_le (p := (2 * X * (X - 1) : zilberPinkHeightsIdentity[X])) (q := derivative (G.coeff i₀))
      omega
  have t2 : ((X ^ 2 - X) * (C ((i₀ : zilberPinkHeightsIdentity) + 1) * G.coeff (i₀ + 1))).coeff (b.natDegree + d) = 0 := by
    by_cases hz : G.coeff (i₀ + 1) = 0
    · simp [hz]
    · apply coeff_eq_zero_of_natDegree_lt
      have e1 : (X ^ 2 - X : zilberPinkHeightsIdentity[X]).natDegree ≤ 2 := by compute_degree
      have e2 := natDegree_C_mul_le ((i₀ : zilberPinkHeightsIdentity) + 1) (G.coeff (i₀ + 1))
      have e3Impl := natDegree_mul_le (p := (X ^ 2 - X : zilberPinkHeightsIdentity[X])) (q := C ((i₀ : zilberPinkHeightsIdentity) + 1) * G.coeff (i₀ + 1))
      have e4 := hk (i₀ + 1) hz
      omega
  have t3Impl := coeffEqZero_104 G k hk i₀ (b.natDegree + d) (by omega)
  have univPiFinset : (b * G.coeff i₀).coeff (b.natDegree + d) = b.leadingCoeff * (G.coeff i₀).leadingCoeff := by
    rw [hd]; exact coeff_mul_degree_add_degree _ _
  rw [t1, t2, t3Impl, univPiFinset] at h
  simp at h
  rcases h with h | h
  · exact hb h
  · exact hgi h

end coeffXMul_2

section Top

variable {zilberPinkHeightsIdentity : Type} [Field zilberPinkHeightsIdentity] [CharZero zilberPinkHeightsIdentity] (G : (zilberPinkHeightsIdentity[X])[X])

theorem coeffDistinctNatDegree (hLbImpl : ratFuncSubmodule_4 G = (C 0 - C (G.natDegree : zilberPinkHeightsIdentity[X]) * X) * G) (hG : G ≠ 0)
    (hm1 : 1 ≤ G.natDegree) : False := by
  obtain ⟨k, i₀, hk, hgi, hk0Impl⟩ := coeffDistinct G hG
  set m := G.natDegree with hm
  have hcoordEach : ∀ i n, k < n + i → (G.coeff i).coeff n = 0 := by
    intro i n h
    by_cases hi : G.coeff i = 0
    · simp [hi]
    · exact coeff_eq_zero_of_natDegree_lt (by have := hk i hi; omega)
  have hmkImpl : m ≤ k := by
    have hgm : G.coeff m ≠ 0 := leadingCoeff_ne_zero.mpr hG
    have := hk m hgm; omega
  have subalgebraInProof_4 : ∀ i, 2 * X * (X - 1) * derivative (G.coeff i)
      - (X ^ 2 - X) * (C ((i : zilberPinkHeightsIdentity) + 1) * G.coeff (i + 1))
      - C ((i : zilberPinkHeightsIdentity) - 1) * (X * G).coeff i + C (m : zilberPinkHeightsIdentity) * (X * G).coeff i = 0 := by
    intro i; linear_combination derivativeEqCoeff G 0 hLbImpl i
  set a : ℕ → zilberPinkHeightsIdentity := fun i => (G.coeff i).coeff (k - i) with ha
  have hbig : ∀ j, k < j → a j = 0 := fun j hj => hcoordEach j (k - j) (by omega)
  have hXC : ∀ (c : zilberPinkHeightsIdentity) (p : zilberPinkHeightsIdentity[X]) (n : ℕ), (X * (C c * p)).coeff n = c * (X * p).coeff n := by
    intro c p n; rw [show X * (C c * p) = C c * (X * p) by ring, coeff_C_mul]
  have hOneStrictBound_4 : ∀ i, (X * G.coeff i).coeff (k + 1 - i) = a i := by
    intro i
    by_cases hi : k + 1 - i = 0
    · rw [hi, coeff_X_mul_zero]; exact (hbig i (by omega)).symm
    · obtain ⟨n, hn⟩ : ∃ n, k + 1 - i = n + 1 := ⟨k - i, by omega⟩
      rw [hn, coeff_X_mul]; simp only [ha]; congr 1; omega
  have intermediateFieldFrame : 2 * (k : zilberPinkHeightsIdentity) * a 0 - a 1 = 0 := by
    obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have h := congrArg (fun p => p.coeff (k + 1)) (subalgebraInProof_4 0)
    simp only [coeff_add, coeff_sub, coeff_zero, coeffEqConstantCoeff, coeffIdentity_3, coeff_C_mul, coeff_X_mul_zero, hXC] at h
    have e1 := hOneStrictBound_4 1
    rw [hcoordEach 0 (k + 1) (by omega), hcoordEach (0 + 1) k (by omega), show k + 1 - 1 = k by omega] at *
    simp only [ha, Nat.sub_zero] at e1 ⊢
    rw [e1] at h
    linear_combination h
  have ValuationSubringOverCondition : ∀ j, 2 * ((k : zilberPinkHeightsIdentity) - j - 1) * a (j + 1) - ((j : zilberPinkHeightsIdentity) + 2) * a (j + 2)
      + ((m : zilberPinkHeightsIdentity) - j) * a j = 0 := by
    intro j
    by_cases hjk : k < j
    · rw [hbig j hjk, hbig (j + 1) (by omega), hbig (j + 2) (by omega)]; ring
    by_cases hEquivEqBy_2 : j = k
    · subst hEquivEqBy_2
      have h := congrArg (fun p => p.coeff 0) (subalgebraInProof_4 (j + 1))
      simp only [coeff_add, coeff_sub, derivativeEqZero_5, coeffEqZero_85, coeff_C_mul, coeff_X_mul, coeff_zero] at h
      rw [hbig (j + 1) (by omega), hbig (j + 2) (by omega)]
      have e : a j = (G.coeff j).coeff 0 := by simp [ha]
      rw [e]; push_cast at h ⊢; linear_combination h
    obtain ⟨n, hn⟩ : ∃ n, k = n + j + 1 := ⟨k - j - 1, by omega⟩
    have h := congrArg (fun p => p.coeff (n + 1)) (subalgebraInProof_4 (j + 1))
    simp only [coeff_add, coeff_sub, coeffEqConstantCoeff, coeffIdentity_3, coeff_C_mul, hXC, coeff_X_mul, coeff_zero] at h
    have e1 : (X * G.coeff (j + 1 + 1)).coeff n = a (j + 2) := by
      rw [show n = k + 1 - (j + 2) by omega]; exact hOneStrictBound_4 (j + 2)
    have e2 : (G.coeff (j + 1)).coeff n = a (j + 1) := by simp only [ha]; congr 1; omega
    have e3Impl : (G.coeff (j + 1)).coeff (n + 1) = 0 := hcoordEach _ _ (by omega)
    have e4 : (G.coeff (j + 1 + 1)).coeff n = 0 := hcoordEach _ _ (by omega)
    have e5 : (G.coeff j).coeff (n + 1) = a j := by simp only [ha]; congr 1; omega
    rw [e1, e2, e3Impl, e4, e5] at h
    have hn' : (n : zilberPinkHeightsIdentity) = (k : zilberPinkHeightsIdentity) - j - 1 := by rw [hn]; push_cast; ring
    rw [hn'] at h; push_cast at h ⊢; linear_combination h
  set A : zilberPinkHeightsIdentity[X] := ∑ i ∈ Finset.range (k + 2), monomial i (a i) with hAEqAdd
  have hasCompactSupportInProof_5 : ∀ j, A.coeff j = a j := by
    intro j
    simp only [hAEqAdd, finsetSum_coeff, coeff_monomial]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · intro hj; simp only [Finset.mem_range, not_lt] at hj; simp [hbig j (by omega)]
  have hA : (X + C 1) ^ 2 * derivative A = (C (2 * (k : zilberPinkHeightsIdentity)) + C (m : zilberPinkHeightsIdentity) * X) * A := by
    have e : (X + C (1 : zilberPinkHeightsIdentity)) ^ 2 * derivative A =
        X ^ 2 * derivative A + C 2 * (X * derivative A) + derivative A := by
      simp only [map_one, map_ofNat]; ring
    rw [e]
    ext j
    simp only [coeff_add, coeff_C_mul, add_mul, mul_assoc]
    rcases j with _ | _ | t
    · simp [coeff_derivative, hasCompactSupportInProof_5]
      linear_combination -intermediateFieldFrame
    · simp [coeff_X_pow_mul', coeff_derivative, hasCompactSupportInProof_5, coeff_X_mul]
      linear_combination -(ValuationSubringOverCondition 0)
    · rw [coeff_X_pow_mul', if_pos (by omega)]
      simp [coeff_derivative, hasCompactSupportInProof_5, coeff_X_mul]
      have := ValuationSubringOverCondition (t + 1)
      push_cast at this ⊢
      linear_combination -this
  have hA0Impl : A ≠ 0 := by
    intro h0
    have := hasCompactSupportInProof_5 i₀
    rw [h0, coeff_zero] at this
    have e : a i₀ = (G.coeff i₀).leadingCoeff := by
      simp only [ha, leadingCoeff]; congr 1; omega
    exact leadingCoeff_ne_zero.mpr hgi (e ▸ this.symm)
  refine existsEqPowRootMultiplicityMulAnd A hA0Impl (2 * (k : zilberPinkHeightsIdentity)) (m : zilberPinkHeightsIdentity) hA ?_
  have e : (2 * (k : zilberPinkHeightsIdentity) - m) = ((2 * k - m : ℕ) : zilberPinkHeightsIdentity) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [e]; exact_mod_cast (show 2 * k - m ≠ 0 by omega)

end Top

section Main

theorem transcendentalInjective : CharZeroDerivationCondition_30 := by
  intro zilberPinkHeightsIdentity K _ _ _ _ s ddImpl l hS r derivativeInProof_33
  obtain ⟨-, hfin, hdl, -, -⟩ := hS
  have hl := transcendentalInProof_20 ddImpl l hdl
  have hinj : Function.Injective (aeval l : zilberPinkHeightsIdentity[X] →ₐ[zilberPinkHeightsIdentity] K) := transcendental_iff_injective.mp hl
  obtain ⟨EvalEvalCondition, hG0Impl, hMvPolynomialIdentity_10⟩ := coeffNeBinaryPolynomial l r hl (isAlgebraicAdjoin_22 s l hfin hl r)
  classical
  have hex : ∃ m, ∃ G : (zilberPinkHeightsIdentity[X])[X], G ≠ 0 ∧ ev l r G = 0 ∧ G.natDegree = m :=
    ⟨_, EvalEvalCondition, hG0Impl, hMvPolynomialIdentity_10, rfl⟩
  have hex2 : ∃ d, ∃ G : (zilberPinkHeightsIdentity[X])[X], (G ≠ 0 ∧ ev l r G = 0 ∧ G.natDegree = Nat.find hex) ∧
      G.leadingCoeff.natDegree = d := by
    obtain ⟨G, hG⟩ := Nat.find_spec hex; exact ⟨_, G, hG, rfl⟩
  obtain ⟨G, ⟨hG, logHeightLeFinrank, hm⟩, hd⟩ := Nat.find_spec hex2
  have hminImpl : ∀ H : (zilberPinkHeightsIdentity[X])[X], ev l r H = 0 → H.natDegree < G.natDegree → H = 0 := by
    intro H hH hlt
    by_contra hH0
    rw [hm] at hlt
    exact Nat.find_min hex hlt ⟨H, hH0, hH, rfl⟩
  have hprim : ∀ c : zilberPinkHeightsIdentity[X], C c ∣ G → IsUnit c := by
    rintro c ⟨submonoidInProof, hG1Impl⟩
    have hc0 : c ≠ 0 := by rintro rfl; simp at hG1Impl; exact hG hG1Impl
    have hPowEqLeTrans_13 : submonoidInProof ≠ 0 := by rintro rfl; simp at hG1Impl; exact hG hG1Impl
    have hMvPolynomialIdentity_12 : ev l r submonoidInProof = 0 := by
      rw [hG1Impl, searchProcedureMvPolynomial, powerSeriesEqAeval] at logHeightLeFinrank
      exact (mul_eq_zero.mp logHeightLeFinrank).resolve_left (fun h => hc0 (hinj (by rw [h, map_zero])))
    have hMinpolyIdentity_2 : submonoidInProof.natDegree = Nat.find hex := by rw [← hm, hG1Impl, natDegree_C_mul hc0]
    have hlc : G.leadingCoeff.natDegree = c.natDegree + submonoidInProof.leadingCoeff.natDegree := by
      rw [hG1Impl, leadingCoeff_mul, leadingCoeff_C, natDegree_mul hc0 (leadingCoeff_ne_zero.mpr hPowEqLeTrans_13)]
    have h1 := Nat.find_min' hex2 ⟨submonoidInProof, ⟨hPowEqLeTrans_13, hMvPolynomialIdentity_12, hMinpolyIdentity_2⟩, rfl⟩
    have hc : c.natDegree = 0 := by omega
    rw [natDegree_eq_zero] at hc
    obtain ⟨c0, rfl⟩ := hc
    have : c0 ≠ 0 := by rintro rfl; exact hc0 (by simp)
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr this)
  have hm1 : 1 ≤ G.natDegree := by
    by_contra h0
    have h00Impl : G.natDegree = 0 := by omega
    rw [eq_C_of_natDegree_eq_zero h00Impl, powerSeriesEqAeval] at logHeightLeFinrank
    have : G.coeff 0 = 0 := hinj (by rw [logHeightLeFinrank, map_zero])
    exact hG (by rw [eq_C_of_natDegree_eq_zero h00Impl, this, map_zero])
  have hL := valueEqZero_513 ddImpl l r hdl derivativeInProof_33 G logHeightLeFinrank
  obtain ⟨b, hb⟩ := natDegreeIdentity_32 l r G hG logHeightLeFinrank hm1 hminImpl hprim hL
  have hb0Impl := evalEqZero_145 G b hprim hb 0 (by ring)
  have hb1 := evalEqZero_145 G b hprim hb 1 (by ring)
  have hbz := boundedDegreeMvPolynomial_7 G b hb hG hb0Impl hb1
  rw [hbz] at hb
  exact coeffDistinctNatDegree G hb hG hm1

theorem coeffXMul (hM2 : AlgebraicNumbersIsCMCondition) : M3Impl := charZeroCharZeroOfInjectiveAlgebra_20 hM2 transcendentalInjective

end Main

end

end IsogenyEstimates.M.FalseMainTheory
