module
public import P.AbcPolynomialMethod.EffectiveRidoutTheorem.MinConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Roth
open MvPolynomial

theorem unfoldLogLeLogLe_3 {a b : ℤ} (h : |a| ≤ |b|) : intLogHeight a ≤ intLogHeight b := by
  unfold intLogHeight
  apply Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
  apply max_le_max le_rfl
  rw [← Int.cast_abs, ← Int.cast_abs]
  exact_mod_cast h

theorem absCastNatCastNatAbsLe {c : ℕ} {y : ℤ} (hy : y ≠ 0) (h : c ∣ y.natAbs) : intLogHeight (c : ℤ) ≤ intLogHeight y := by
  apply unfoldLogLeLogLe_3
  rw [Nat.abs_cast, ← Int.natCast_natAbs]
  exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.2 hy) h

theorem oneBound_401 {r v : ℕ} (hr : 1 ≤ r) (hvImpl : 1 ≤ v) : 1 ≤ toFunPowerSeries r v := by
  unfold toFunPowerSeries subInProof_40
  split_ifs with h
  · simpa using hvImpl
  · push_neg at h
    have hrv : r ≤ v := le_trans (Nat.le_self_pow two_ne_zero r) h.le
    have hk : 0 < v / r := by
      rw [Nat.pos_iff_ne_zero, Ne, Nat.div_eq_zero_iff]; omega
    rw [Nat.le_div_iff_mul_le hk, one_mul]
    exact Nat.div_le_self v r

theorem valuePos_282 (r e : ℕ) (a₀ y m : ℤ) : 0 < primeFactorsFilter_2 r e a₀ y m :=
  Finset.prod_pos fun l hl =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hl).1).pos _

theorem elimInrEqNatAbs (hM : MvPolynomialIsHomogeneousCondition_33) (hS : PrimeNatAbsCondition) {d : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous d) (hValueNeZero_50 : optionEquivLeftEqAeval_2 F 1 0 ≠ 0) {x y : ℤ} (hy : y ≠ 0) (hxy : IsCoprime x y)
    (hm : optionEquivLeftEqAeval_2 F x y ≠ 0) :
    elimInr_12 (optionEquivLeftEqAeval_2 F 1 0) y (optionEquivLeftEqAeval_2 F x y) * natAbsPrimeFactors_5 (optionEquivLeftEqAeval_2 F 1 0) y (optionEquivLeftEqAeval_2 F x y) = y.natAbs ∧
      natAbsPrimeFactors_5 (optionEquivLeftEqAeval_2 F 1 0) y (optionEquivLeftEqAeval_2 F x y) ∣ (optionEquivLeftEqAeval_2 F 1 0).natAbs ∧
      natAbsPrimeFactors_4 (optionEquivLeftEqAeval_2 F 1 0) y (optionEquivLeftEqAeval_2 F x y) ∣ (optionEquivLeftEqAeval_2 F x y).natAbs ∧
      (optionEquivLeftEqAeval_2 F x y).natAbs / natAbsPrimeFactors_4 (optionEquivLeftEqAeval_2 F 1 0) y (optionEquivLeftEqAeval_2 F x y) ∣ (optionEquivLeftEqAeval_2 F 1 0).natAbs ∧
      Nat.Coprime (natAbsPrimeFactors_4 (optionEquivLeftEqAeval_2 F 1 0) y (optionEquivLeftEqAeval_2 F x y)) (elimInr_12 (optionEquivLeftEqAeval_2 F 1 0) y (optionEquivLeftEqAeval_2 F x y)) :=
  hS _ _ _ hValueNeZero_50 hy hm fun l k hl h1 h2 => hM d F x y l k hF hxy hl h1 h2

theorem oneIdentity_452 (hM : MvPolynomialIsHomogeneousCondition_33) (hS : PrimeNatAbsCondition) {d r : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous d) (hValueNeZero_50 : optionEquivLeftEqAeval_2 F 1 0 ≠ 0) {x y : ℤ} (hy : y ≠ 0) (hxy : IsCoprime x y)
    (hm : optionEquivLeftEqAeval_2 F x y ≠ 0) (hr : 1 ≤ r) : primeFactorsFilter_2 r 0 (optionEquivLeftEqAeval_2 F 1 0) y (optionEquivLeftEqAeval_2 F x y) = 1 := by
  have hmSImpl := (elimInrEqNatAbs hM hS hF hValueNeZero_50 hy hxy hm).2.2.1
  unfold primeFactorsFilter_2
  apply Finset.prod_eq_one
  intro l hl
  exfalso
  obtain ⟨hl1Impl, hl2Impl⟩ := Finset.mem_filter.1 hl
  have hlpImpl := Nat.prime_of_mem_primeFactors hl1Impl
  have hLdNonneg : l ∣ (optionEquivLeftEqAeval_2 F x y).natAbs := (Nat.dvd_of_mem_primeFactors hl1Impl).trans hmSImpl
  have hvImpl : 1 ≤ (optionEquivLeftEqAeval_2 F x y).natAbs.factorization l :=
    (hlpImpl.dvd_iff_one_le_factorization (Int.natAbs_ne_zero.2 hm)).1 hLdNonneg
  have := oneBound_401 hr hvImpl
  omega

theorem evalEqZero_54 (hM : MvPolynomialIsHomogeneousCondition_33) (hS : PrimeNatAbsCondition) (hT : MinCondition_2) (hE : MinConditionNatAbsCondition) {d r : ℕ}
    {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d) (hValueNeZero_50 : optionEquivLeftEqAeval_2 F 1 0 ≠ 0) {x y : ℤ} (hy : 0 < y)
    (hxy : IsCoprime x y) (hm : optionEquivLeftEqAeval_2 F x y ≠ 0) (hr : 2 ≤ r) (j : ArithmeticRothCarrier_2 (r ^ 2 + 1)) :
    eval (elimElimInr r F x y) (mvPolynomialInProof_121 F (r ^ 2 + 1) j) = 0 := by
  obtain ⟨hprodImpl, -⟩ := elimInrEqNatAbs hM hS hF hValueNeZero_50 hy.ne' hxy hm
  obtain ⟨hdvd, -⟩ := hE hT r (optionEquivLeftEqAeval_2 F 1 0) y (optionEquivLeftEqAeval_2 F x y) hr hm
  have h2 : elimElimInr r F x y (Sum.inl 2) = optionEquivLeftEqAeval_2 F x y := rfl
  rcases j with j | e
  · fin_cases j
    · show eval (elimElimInr r F x y) (X (Sum.inl 2) - rename (inlCastSucc (r ^ 2 + 1)) F) = 0
      have hc : elimElimInr r F x y ∘ inlCastSucc (r ^ 2 + 1) = ![x, y] := by
        funext i; fin_cases i <;> rfl
      rw [map_sub, eval_X, eval_rename, h2, hc, sub_eq_zero]
      rfl
    · show eval (elimElimInr r F x y) (X (Sum.inl 1) - X (Sum.inl 3) * X (Sum.inl 4)) = 0
      have h : y = (elimInr_12 (optionEquivLeftEqAeval_2 F 1 0) y (optionEquivLeftEqAeval_2 F x y) : ℤ) * (natAbsPrimeFactors_5 (optionEquivLeftEqAeval_2 F 1 0) y (optionEquivLeftEqAeval_2 F x y) : ℤ) := by
        rw [← Nat.cast_mul, hprodImpl, Int.natAbs_of_nonneg hy.le]
      rw [map_sub, map_mul, eval_X, eval_X, eval_X, sub_eq_zero]
      exact h
  · have hd : (primeFactorsFilter_2 r e (optionEquivLeftEqAeval_2 F 1 0) y (optionEquivLeftEqAeval_2 F x y) : ℤ) ^ (e : ℕ) ∣ optionEquivLeftEqAeval_2 F x y := by
      rw [← Int.natAbs_dvd_natAbs]
      simpa [Int.natAbs_pow] using hdvd e
    have h0 : elimElimInr r F x y (Sum.inr (e, 0)) = (primeFactorsFilter_2 r e (optionEquivLeftEqAeval_2 F 1 0) y (optionEquivLeftEqAeval_2 F x y) : ℤ) := by
      simp [elimElimInr]
    have h1 : elimElimInr r F x y (Sum.inr (e, 1)) =
        optionEquivLeftEqAeval_2 F x y / (primeFactorsFilter_2 r e (optionEquivLeftEqAeval_2 F 1 0) y (optionEquivLeftEqAeval_2 F x y) : ℤ) ^ (e : ℕ) := by
      simp [elimElimInr]
    show eval (elimElimInr r F x y) (X (Sum.inl 2) - X (Sum.inr (e, 0)) ^ (e : ℕ) * X (Sum.inr (e, 1))) = 0
    rw [map_sub, map_mul, map_pow, eval_X, eval_X, eval_X, h0, h1, h2, Int.mul_ediv_cancel' hd, sub_self]

theorem bBound_23 (hM : MvPolynomialIsHomogeneousCondition_33) (hS : PrimeNatAbsCondition) (hT : MinCondition_2) (hE : MinConditionNatAbsCondition) {d r : ℕ}
    {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d) (hValueNeZero_50 : optionEquivLeftEqAeval_2 F 1 0 ≠ 0) {x y : ℤ} (hy : 0 < y)
    (hxy : IsCoprime x y) (hm : optionEquivLeftEqAeval_2 F x y ≠ 0) (hr : 2 ≤ r) {B : ℝ} (hxB : intLogHeight x ≤ B) (hyBImpl : intLogHeight y ≤ B)
    (hmBImpl : intLogHeight (optionEquivLeftEqAeval_2 F x y) ≤ B) (l : ArithmeticRothCarrier (r ^ 2 + 1)) : intLogHeight (elimElimInr r F x y l) ≤ B := by
  obtain ⟨hprodImpl, -⟩ := elimInrEqNatAbs hM hS hF hValueNeZero_50 hy.ne' hxy hm
  obtain ⟨hdvd, -⟩ := hE hT r (optionEquivLeftEqAeval_2 F 1 0) y (optionEquivLeftEqAeval_2 F x y) hr hm
  have hB0 : 0 ≤ B := le_trans (Real.log_nonneg (le_max_left _ _)) hxB
  rcases l with i | ⟨e, b⟩
  · fin_cases i
    · exact hxB
    · exact hyBImpl
    · exact hmBImpl
    · exact (absCastNatCastNatAbsLe hy.ne' (Dvd.intro _ hprodImpl)).trans hyBImpl
    · exact (absCastNatCastNatAbsLe hy.ne' (Dvd.intro_left _ hprodImpl)).trans hyBImpl
  · obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    · have h0 : elimElimInr r F x y (Sum.inr (e, 0)) = (primeFactorsFilter_2 r e (optionEquivLeftEqAeval_2 F 1 0) y (optionEquivLeftEqAeval_2 F x y) : ℤ) := by
        simp [elimElimInr]
      rw [h0]
      rcases Nat.eq_zero_or_pos (e : ℕ) with he | he
      · rw [he, oneIdentity_452 hM hS hF hValueNeZero_50    hy.ne' hxy hm (by omega)]
        simpa [intLogHeight] using hB0
      · exact (absCastNatCastNatAbsLe hm ((dvd_pow_self    _ he.ne').trans (hdvd e))).trans hmBImpl
    · have h1 : elimElimInr r F x y (Sum.inr (e, 1)) =
          optionEquivLeftEqAeval_2 F x y / (primeFactorsFilter_2 r e (optionEquivLeftEqAeval_2 F 1 0) y (optionEquivLeftEqAeval_2 F x y) : ℤ) ^ (e : ℕ) := by
        simp [elimElimInr]
      rw [h1]
      exact (unfoldLogLeLogLe_3 (Int.abs_ediv_le_abs   _ _)).trans hmBImpl

theorem evalPosInProof (hM : MvPolynomialIsHomogeneousCondition_33) (hS : PrimeNatAbsCondition) {d r : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous d) (hValueNeZero_50 : optionEquivLeftEqAeval_2 F 1 0 ≠ 0) {x y : ℤ} (hx : 0 < x) (hy : 0 < y) (hxy : IsCoprime x y)
    (hm : optionEquivLeftEqAeval_2 F x y ≠ 0) (j : ℕ) (f : ArithmeticRothCarrier_3 (r ^ 2 + 1)) :
    0 < eval (elimElimInr r F x y) (mvPolynomialInProof_185 (r ^ 2 + 1) j f) := by
  obtain ⟨hprodImpl, -⟩ := elimInrEqNatAbs hM hS hF hValueNeZero_50 hy.ne' hxy hm
  have hu0 : 0 < elimInr_12 (optionEquivLeftEqAeval_2 F 1 0) y (optionEquivLeftEqAeval_2 F x y) := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_mul] at hprodImpl
    exact (Int.natAbs_pos.2 hy.ne').ne hprodImpl
  rcases j with _ | j <;> rcases f with i | e
  · fin_cases i <;> simp [mvPolynomialInProof_185, elimElimInr, hu0]
  · simp [mvPolynomialInProof_185, elimElimInr, valuePos_282]
  · fin_cases i <;> simp [mvPolynomialInProof_185, elimElimInr, hx, hy]
  · simp [mvPolynomialInProof_185]

theorem pairwiseGtIsCoprime (hS : PrimeNatAbsCondition) (hT : MinCondition_2) (hE : MinConditionNatAbsCondition) {r : ℕ}
    {F : MvPolynomial (Fin 2) ℤ} {x y : ℤ} (hxy : IsCoprime x y) (hm : optionEquivLeftEqAeval_2 F x y ≠ 0) (hr : 2 ≤ r) (j : ℕ) :
    Pairwise fun f f' : ArithmeticRothCarrier_3 (r ^ 2 + 1) =>
      IsCoprime (eval (elimElimInr r F x y) (mvPolynomialInProof_185 (r ^ 2 + 1) j f))
        (eval (elimElimInr r F x y) (mvPolynomialInProof_185 (r ^ 2 + 1) j f')) := by
  obtain ⟨-, hEE, hE0⟩ := hE hT r (optionEquivLeftEqAeval_2 F 1 0) y (optionEquivLeftEqAeval_2 F x y) hr hm
  intro f f' hff
  rcases j with _ | j <;> rcases f with i | e <;> rcases f' with i' | e'
  · fin_cases i <;> fin_cases i' <;> simp [mvPolynomialInProof_185, elimElimInr, isCoprime_one_left, isCoprime_one_right] at hff ⊢
  · fin_cases i <;> simp [mvPolynomialInProof_185, elimElimInr, isCoprime_one_left]
    exact (hE0 e').symm
  · fin_cases i' <;> simp [mvPolynomialInProof_185, elimElimInr, isCoprime_one_right]
    exact hE0 e
  · simp [mvPolynomialInProof_185, elimElimInr]
    exact hEE _ _ fun h => hff (congrArg Sum.inr (Fin.ext h))
  · fin_cases i <;> fin_cases i' <;> simp [mvPolynomialInProof_185, elimElimInr] at hff ⊢
    · exact hxy
    · exact hxy.symm
  · simp [mvPolynomialInProof_185, isCoprime_one_right]
  · simp [mvPolynomialInProof_185, isCoprime_one_left]
  · simp [mvPolynomialInProof_185, isCoprime_one_left]

end Arithmetic.Roth
