module
public import P.DiophantineApplications.BinaryPolynomialValues.Quantitative

@[expose] public section

noncomputable section
namespace Arithmetic.Deduction.BinaryValues
open Polynomial

namespace CoeffContractExpandNeZeroTheory_2

theorem bMemMonomial {f : BinaryPolynomial} {lam μ : ℚ} {j : ℕ} (hj : j ∈ (cardGt_3 f lam μ).support) :
    ∃ m₁ : ℕ, (j : ℚ) * lam + m₁ = μ := by
  classical
  rw [Polynomial.mem_support_iff, cardGt_3, Polynomial.finsetSum_coeff] at hj
  obtain ⟨m, hm, hNeInProof⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  rw [Polynomial.coeff_monomial] at hNeInProof
  rw [Finset.mem_filter] at hm
  have h0 : m 0 = j := by
    by_contra h
    exact hNeInProof (by simp [h])
  exact ⟨m 1, by rw [← hm.2, wt, h0]⟩

theorem lamEqCoprime {lam : ℚ} (h : 0 < lam) :
    ∃ P : ℕ, lam * lam.den = P ∧ Nat.Coprime lam.den P ∧ lam.num = P := by
  obtain ⟨P, hP⟩ := Int.eq_ofNat_of_zero_le (Rat.num_pos.mpr h).le
  refine ⟨P, ?_, ?_, hP⟩
  · rw [Rat.mul_den_eq_num, hP]
    rfl
  · have := lam.reduced
    rw [hP] at this
    simpa using this.symm

theorem lamDvdS {f : BinaryPolynomial} {lam μ : ℚ} {P : ℕ} (hP : lam * lam.den = P)
    (hcop : Nat.Coprime lam.den P) {i s : ℕ} (hi : i ∈ (cardGt_3 f lam μ).support)
    (hj : i + s ∈ (cardGt_3 f lam μ).support) : lam.den ∣ s := by
  obtain ⟨a, ha⟩ := bMemMonomial hi
  obtain ⟨b, hb⟩ := bMemMonomial hj
  have hq : ((s * P + b * lam.den : ℕ) : ℚ) = ((a * lam.den : ℕ) : ℚ) := by
    push_cast at hb ⊢
    linear_combination (lam.den : ℚ) * (hb - ha) - (s : ℚ) * hP
  have hq' : s * P + b * lam.den = a * lam.den := by exact_mod_cast hq
  have hdvd : lam.den ∣ s * P + b * lam.den := ⟨a, by rw [hq', mul_comm]⟩
  exact hcop.dvd_of_dvd_mul_right ((Nat.dvd_add_left (dvd_mul_left _ _)).mp hdvd)

theorem eEqExpand {E : ℚ[X]} {q t : ℕ} (hq : 0 < q) (hlowImpl : ∀ d < t, E.coeff d = 0)
    (hspImpl : ∀ j, E.coeff (j + t) ≠ 0 → q ∣ j) : ∃ G : ℚ[X], E = X ^ t * expand ℚ q G := by
  obtain ⟨E₁, hCoeffMemExpBound⟩ : X ^ t ∣ E := Polynomial.X_pow_dvd_iff.mpr hlowImpl
  refine ⟨contract q E₁, ?_⟩
  rw [hCoeffMemExpBound]
  congr 1
  ext n
  rw [coeff_expand hq, coeff_contract hq.ne']
  split_ifs with h
  · rw [Nat.div_mul_cancel h]
  · by_contra hNeInProof
    apply h
    apply hspImpl
    rw [hCoeffMemExpBound, coeff_X_pow_mul]
    exact hNeInProof

theorem rootMultiplicityLeOne {a : ℝ} (ha : a ≠ 0) {q : ℕ} (hq : 0 < q) :
    (X ^ q - C (a ^ q) : ℝ[X]).rootMultiplicity a ≤ 1 := by
  by_contra h
  rw [not_le, one_lt_rootMultiplicity_iff_isRoot (X_pow_sub_C_ne_zero hq _)] at h
  have h2 := h.2
  simp only [IsRoot, derivative_sub, derivative_C, sub_zero, derivative_X_pow] at h2
  simp [ha, hq.ne'] at h2

theorem rootMultiplicityLeM {F : ℝ[X]} (hF : F ≠ 0) {a : ℝ} (h1 : F.rootMultiplicity a ≤ 1) :
    ∀ m : ℕ, (F ^ m).rootMultiplicity a ≤ m
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hF) hF)]
    have := rootMultiplicityLeM hF h1 m
    omega

theorem expandLeRootMultiplicity {H : ℝ[X]} (hH : H ≠ 0) {a : ℝ} (ha : a ≠ 0) {q : ℕ}
    (hq : 0 < q) : (expand ℝ q H).rootMultiplicity a ≤ H.rootMultiplicity (a ^ q) := by
  have hH₁ := eval_divByMonic_pow_rootMultiplicity_ne_zero (a ^ q) hH
  have hfac := pow_mul_divByMonic_rootMultiplicity_eq H (a ^ q)
  have hexpImpl : expand ℝ q H = (X ^ q - C (a ^ q)) ^ H.rootMultiplicity (a ^ q) *
      expand ℝ q (H /ₘ (X - C (a ^ q)) ^ H.rootMultiplicity (a ^ q)) := by
    conv_lhs => rw [← hfac]
    rw [map_mul, map_pow, map_sub, expand_X, expand_C]
  have hNeInProof : expand ℝ q H ≠ 0 := (expand_ne_zero hq).mpr hH
  rw [hexpImpl] at hNeInProof ⊢
  rw [rootMultiplicity_mul hNeInProof, rootMultiplicity_eq_zero (p := expand ℝ q _), add_zero]
  · exact rootMultiplicityLeM (X_pow_sub_C_ne_zero hq _) (rootMultiplicityLeOne ha hq) _
  · simpa [IsRoot] using hH₁

theorem kLeAlgebraMap {b : ℝ} (hb : IsIntegral ℚ b) :
    ∀ (k : ℕ) (G : ℚ[X]), G ≠ 0 → k ≤ (G.map (algebraMap ℚ ℝ)).rootMultiplicity b →
      minpoly ℚ b ^ k ∣ G
  | 0, _, _, _ => by simp
  | k + 1, G, hG, hk => by
    have monicInProof_33 : G.map (algebraMap ℚ ℝ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap ℚ ℝ).injective).mpr hG
    have oneLeExpExp : aeval b G = 0 := by
      have h0 : 0 < (G.map (algebraMap ℚ ℝ)).rootMultiplicity b := by omega
      rw [rootMultiplicity_pos monicInProof_33] at h0
      rwa [aeval_def, eval₂_eq_eval_map]
    obtain ⟨G₁, rfl⟩ := minpoly.dvd ℚ b oneLeExpExp
    have hG₁ : G₁ ≠ 0 := right_ne_zero_of_mul hG
    have hsep : (minpoly ℚ b).Separable :=
      PerfectField.separable_of_irreducible (minpoly.irreducible hb)
    have h1 := rootMultiplicity_le_one_of_separable (hsep.map (f := algebraMap ℚ ℝ)) b
    rw [Polynomial.map_mul, rootMultiplicity_mul (by rwa [← Polynomial.map_mul])] at hk
    rw [pow_succ']
    exact mul_dvd_mul_left _ (kLeAlgebraMap hb k G₁ hG₁ (by omega))

theorem lamStrictBound_3 {lam μ : ℚ} {P q t D k d M₁ M₂ : ℕ} (hLamNonneg_2 : 0 < lam) (hLamLeOne : lam ≤ 1)
    (hP : lam * q = P) (hq : 0 < q) (hcop : Nat.Coprime q P) (hk : 1 ≤ k) (hd : 1 ≤ d)
    (hd2Impl : P = 1 → 2 ≤ d)
    (factorialInProof_2 : k * d ≤ D) (h₁ : (t : ℚ) * lam + M₁ = μ) (h₂ : ((t + D * q : ℕ) : ℚ) * lam + M₂ = μ) :
    lam + k * (1 + lam) < μ ∨ (lam = 2 / 3 ∧ μ = 4 ∧ k = 2) ∨
      (lam = 1 ∧ μ = 2 * k + 1 ∧ (d = 2 ∨ d = 3)) ∨ (lam = 1 ∧ μ = 2 * k ∧ 2 ≤ k ∧ d = 2) ∨
      (μ = 2 ∧ k = 1 ∧ t = 0) := by
  have hM : ((M₁ : ℕ) : ℚ) = ((D * P + M₂ : ℕ) : ℚ) := by
    push_cast at h₂ ⊢
    linear_combination (h₁ - h₂) + (D : ℚ) * hP
  have hMaxEqMaxLe : M₁ = D * P + M₂ := by exact_mod_cast hM
  have hNatDegreeLeN : P * k * d ≤ M₁ := by
    have : k * d * P ≤ D * P := Nat.mul_le_mul_right _ factorialInProof_2
    rw [hMaxEqMaxLe]
    calc P * k * d = k * d * P := by ring
      _ ≤ D * P + M₂ := by omega
  have hqQ : (0 : ℚ) < q := by exact_mod_cast hq
  have hP1 : 1 ≤ P := by
    have : (0 : ℚ) < P := by rw [← hP]; positivity
    have : 0 < P := by exact_mod_cast this
    omega
  have realInProof_31 : P ≤ q := by
    have : (P : ℚ) ≤ q := by rw [← hP]; nlinarith
    exact_mod_cast this
  have honeImpl : lam = 1 → P = 1 ∧ q = 1 := by
    intro h
    rw [h, one_mul] at hP
    have hqPImpl : q = P := by exact_mod_cast hP
    rw [hqPImpl] at hcop ⊢
    have h1 : P = 1 := by simpa [Nat.Coprime] using hcop
    exact ⟨h1, h1⟩
  have hMulEqBy_272 : 2 ≤ P * d := by
    rcases Nat.lt_or_ge P 2 with h | h
    · have hAevalDistinct_15 : P = 1 := by omega
      have := hd2Impl hAevalDistinct_15
      rw [hAevalDistinct_15]
      omega
    · nlinarith
  have hLogIdentity_18 : (1 : ℚ) ≤ k := by exact_mod_cast hk
  rcases Nat.eq_zero_or_pos t with ht | ht
  · subst ht
    have hμ : μ = M₁ := by rw [← h₁]; push_cast; ring
    rcases (show 2 * k + 2 ≤ M₁ ∨ M₁ = 2 * k + 1 ∨ M₁ ≤ 2 * k by omega) with h | h | h
    · left
      have : ((2 * k + 2 : ℕ) : ℚ) ≤ M₁ := by exact_mod_cast h
      push_cast at this
      rw [hμ]
      nlinarith
    · rcases hLamLeOne.lt_or_eq with hlt | heq
      · left
        have : ((M₁ : ℕ) : ℚ) = ((2 * k + 1 : ℕ) : ℚ) := by rw [h]
        push_cast at this
        rw [hμ, this]
        nlinarith
      · obtain ⟨hP', -⟩ := honeImpl heq
        have hd' := hd2Impl hP'
        rw [hP', one_mul] at hNatDegreeLeN
        have hD3EqAdd : d ≤ 3 := by
          by_contra h4
          have : k * 4 ≤ k * d := Nat.mul_le_mul_left _ (by omega)
          omega
        right; right; left
        refine ⟨heq, ?_, by omega⟩
        rw [hμ, h]
        push_cast
        ring
    · have hMulEqBy_235 : P * d ≤ 2 := by
        have : P * d * k ≤ 2 * k := by
          calc P * d * k = P * k * d := by ring
            _ ≤ 2 * k := hNatDegreeLeN.trans h
        exact Nat.le_of_mul_le_mul_right this hk
      have hMulIdentity_487 : P * d = 2 := by omega
      have hM2 : M₁ = 2 * k := by
        have : P * k * d = 2 * k := by
          calc P * k * d = P * d * k := by ring
            _ = 2 * k := by rw [hMulIdentity_487]
        omega
      have coeffFinsupp_4 : μ = 2 * k := by rw [hμ, hM2]; push_cast; ring
      rcases Nat.lt_or_ge k 2 with hk2Impl | hk2Impl
      · have hk1Impl : k = 1 := by omega
        right; right; right; right
        refine ⟨?_, hk1Impl, rfl⟩
        rw [coeffFinsupp_4, hk1Impl]
        norm_num
      · have hRootMultiplicity_4 : (2 : ℚ) ≤ k := by exact_mod_cast hk2Impl
        have hcases : (P = 1 ∧ d = 2) ∨   (P = 2 ∧ d = 1) := by
          rcases Nat.lt_or_ge P 2 with    h | h
          · left
            have hP' : P = 1 := by omega
            rw [hP'] at hMulIdentity_487
            omega
          · right
            have hd1Impl : d ≤ 1 := by nlinarith
            have hd0Impl : d ≠ 0 := by rintro rfl; simp at hMulIdentity_487
            have hdd : d = 1 := by omega
            rw [hdd] at hMulIdentity_487
            omega
        rcases hcases with ⟨hP', hd'⟩ |   ⟨hP', hd'⟩
        · rcases hLamLeOne.lt_or_eq with hlt | heq
          · left
            have hq2Impl : 2 ≤ q := by
              by_contra h2
              have hq1Impl : q = 1 := by omega
              rw [hq1Impl, hP'] at hP
              push_cast at hP
              linarith
            have hRootMultiplicity_2 : (2 : ℚ) ≤ q := by exact_mod_cast hq2Impl
            rw [hP'] at hP
            push_cast at hP
            have hexpImpl : (lam + k * (1 + lam)) * q = 1 + k * q + k := by
              linear_combination (1 + (k  : ℚ)) * hP
            refine lt_of_mul_lt_mul_right ?_ hqQ.le
            rw [hexpImpl, coeffFinsupp_4]
            nlinarith
          · right; right; right; left
            exact ⟨heq, coeffFinsupp_4, hk2Impl, hd'⟩
        · have hq3 : 3 ≤ q := by
            have hq2Impl : q ≠ 2 := by
              rintro rfl
              rw [hP'] at hcop
              norm_num at hcop
            omega
          rw [hP'] at hP
          push_cast at hP
          by_cases hc : q = 3 ∧ k = 2
          · obtain ⟨hPowEqHq, hMapMulIdentity_2⟩ := hc
            right; left
            refine ⟨?_, ?_, hMapMulIdentity_2⟩
            · rw [hPowEqHq] at hP
              push_cast at hP
              linarith
            · rw [coeffFinsupp_4, hMapMulIdentity_2]
              norm_num
          · left
            have hAddLeB : 2 * k + 3 ≤ k * q := by
              rcases (show q = 3 ∨ 4 ≤    q by omega) with h3 | h4
              · have : k ≠ 2 := fun hk'   => hc ⟨h3, hk'⟩
                rw [h3]
                omega
              · nlinarith
            have hAddIdentity_327 : ((2 * k + 3 : ℕ) : ℚ) ≤ ((k * q : ℕ) : ℚ) := by exact_mod_cast hAddLeB
            push_cast at hAddIdentity_327
            have hexpImpl : (lam + k * (1 + lam)) * q = 2 + k * q + 2 * k := by
              linear_combination (1 + (k  : ℚ)) * hP
            refine lt_of_mul_lt_mul_right ?_ hqQ.le
            rw [hexpImpl, coeffFinsupp_4]
            nlinarith
  · have hQMembership : (1 : ℚ) ≤ t := by exact_mod_cast ht
    have hμ : lam + M₁ ≤ μ := by rw   [← h₁]; nlinarith
    rcases hLamLeOne.lt_or_eq with hlt  | heq
    · left
      have hAddLePmin : 2 * k ≤ M₁ := by
        have : 2 * k ≤ P * k * d :=   by
          calc 2 * k ≤ P * d * k :=   Nat.mul_le_mul_right _ hMulEqBy_272
            _ = P * k * d := by ring
        omega
      have : ((2 * k : ℕ) : ℚ) ≤ M₁   := by exact_mod_cast hAddLePmin
      push_cast at this
      nlinarith
    · obtain ⟨hP', -⟩ := honeImpl heq
      have hd' := hd2Impl hP'
      rw [hP', one_mul] at hNatDegreeLeN
      rw [heq] at hμ
      rcases (show d = 2 ∨ 3 ≤ d by   omega) with hAevalNeRightNeZeroOfMul | hD3EqAdd
      · rw [hAevalNeRightNeZeroOfMul] at hNatDegreeLeN
        have : ((k * 2 : ℕ) : ℚ) ≤    M₁ := by exact_mod_cast hNatDegreeLeN
        push_cast at this
        rcases (show 1 + (2 * k :     ℚ) < μ ∨ μ = 1 + 2 * k by
            rcases lt_or_eq_of_le     (show 1 + (2 * k : ℚ) ≤ μ by linarith) with h | h
            · exact Or.inl h
            · exact Or.inr h.symm)    with h | h
        · left
          rw [heq]
          linarith
        · right; right; left
          exact ⟨heq, by rw [h]; ring, Or.inl hAevalNeRightNeZeroOfMul⟩
      · left
        have hMulEqUnfold : 3 * k ≤ M₁ := by
          have : k * 3 ≤ k * d :=     Nat.mul_le_mul_left _ hD3EqAdd
          omega
        have : ((3 * k : ℕ) : ℚ) ≤    M₁ := by exact_mod_cast hMulEqUnfold
        push_cast at this
        rw [heq]
        linarith

end CoeffContractExpandNeZeroTheory_2

open CoeffContractExpandNeZeroTheory_2 in
theorem corollariesInProof_5 : BinaryPolynomialLamCondition_2 := by
  intro f lam μ a _ hLamNonneg_2 hLamLeOne ha0 hk hnot
  have hCardGtDistinct : (cardGt_3 f lam μ).map (algebraMap ℚ ℝ) ≠ 0 := by
    intro h
    simp [finInf, h] at hk
  have hE : cardGt_3 f lam μ ≠ 0 := fun h => hCardGtDistinct (by simp [h])
  obtain ⟨P, hP, hcop, hnum⟩ := lamEqCoprime hLamNonneg_2
  have hq : 0 < lam.den := lam.den_pos
  obtain ⟨G, hG⟩ := eEqExpand (E := cardGt_3 f lam μ) (t := (cardGt_3 f lam μ).natTrailingDegree)
    hq (fun _ hd => coeff_eq_zero_of_lt_natTrailingDegree hd)
    (fun j hj => lamDvdS hP hcop (natTrailingDegree_mem_support_of_nonzero hE)
      (by rw [add_comm]; exact Polynomial.mem_support_iff.mpr hj))
  have hG0Impl : G ≠ 0 := by
    rintro rfl
    simp only [map_zero, mul_zero] at hG
    exact hE hG
  have hAlgebraMapDistinct_18 : G.map (algebraMap ℚ ℝ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ ℝ).injective).mpr hG0Impl
  have hKMembership_2 : finInf f lam μ a ≤ (G.map (algebraMap ℚ ℝ)).rootMultiplicity (a ^ lam.den) := by
    have hprodImpl : (X ^ (cardGt_3 f lam μ).natTrailingDegree * expand ℝ lam.den (G.map (algebraMap ℚ ℝ)) :
        ℝ[X]) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) ((expand_ne_zero hq).mpr hAlgebraMapDistinct_18)
    have hmult : finInf f lam μ a = ((cardGt_3 f lam μ).map (algebraMap ℚ ℝ)).rootMultiplicity a := rfl
    rw [hmult]
    conv_lhs => rw [hG]
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, map_expand,
      rootMultiplicity_mul hprodImpl, rootMultiplicity_eq_zero (p := X ^ _) (by simp [IsRoot, ha0.ne']),
      zero_add]
    exact expandLeRootMultiplicity hAlgebraMapDistinct_18 ha0.ne' hq
  have oneLeExpExp : aeval (a ^ lam.den) G = 0 := by
    have h0 : 0 < (G.map (algebraMap ℚ ℝ)).rootMultiplicity (a ^ lam.den) := by omega
    rw [rootMultiplicity_pos hAlgebraMapDistinct_18] at h0
    rwa [aeval_def, eval₂_eq_eval_map]
  have hint : IsIntegral ℚ (a ^ lam.den) := IsAlgebraic.isIntegral ⟨G, hG0Impl, oneLeExpExp⟩
  have hd1Impl : 1 ≤ (minpoly ℚ (a ^ lam.den)).natDegree := minpoly.natDegree_pos hint
  have factorialInProof_2 : finInf f lam μ a * (minpoly ℚ (a ^ lam.den)).natDegree ≤ G.natDegree := by
    have hdvd := kLeAlgebraMap hint _ G hG0Impl hKMembership_2
    have := natDegree_le_of_dvd hdvd hG0Impl
    rwa [natDegree_pow] at this
  have hd2Impl : P = 1 → 2 ≤ (minpoly ℚ (a ^ lam.den)).natDegree := by
    intro hP1
    by_contra hlt
    have hd : (minpoly ℚ (a ^ lam.den)).natDegree = 1 := by omega
    obtain ⟨r, hr⟩ := minpoly.natDegree_eq_one_iff.mp hd
    exact hnot ⟨by rw [hnum, hP1]; rfl, r, hr.symm⟩
  have hn : (cardGt_3 f lam μ).natDegree =
      (cardGt_3 f lam μ).natTrailingDegree + G.natDegree * lam.den := by
    conv_lhs => rw [hG]
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) ((expand_ne_zero hq).mpr hG0Impl), natDegree_X_pow,
      natDegree_expand]
  obtain ⟨M₁, hM₁⟩ := bMemMonomial (natTrailingDegree_mem_support_of_nonzero hE)
  obtain ⟨M₂, hM₂⟩ := bMemMonomial (natDegree_mem_support_of_nonzero hE)
  rw [hn] at hM₂
  rcases lamStrictBound_3 hLamNonneg_2 hLamLeOne hP hq hcop hk hd1Impl hd2Impl factorialInProof_2 hM₁ hM₂ with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · obtain ⟨h1, h2, h3⟩ := h
    have hden : lam.den = 1 := by rw [h1]; rfl
    rw [hden, pow_one] at h3
    exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))
  · obtain ⟨h1, h2, h3, h4⟩ := h
    have hden : lam.den = 1 := by rw [h1]; rfl
    rw [hden, pow_one] at h4
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

end Arithmetic.Deduction.BinaryValues
