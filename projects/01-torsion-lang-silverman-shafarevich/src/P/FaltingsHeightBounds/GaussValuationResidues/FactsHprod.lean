module
public import P.FaltingsHeightBounds.GaussValuationResidues.ValuationMvPolynomialCondition

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Dual.ArithmeticConditionCondition_5
open MvPolynomial
open scoped NNReal

variable {F : Type} [Field F] [Algebra AlgebraicClosureCarrier F]

theorem valuationLeOne_12 (s : FieldPointAbsoluteValueStrictData) (n : ℕ) : s.v n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (s.v.map_add _ _).trans (max_le ih (by simp))

theorem oneBound_278 (s : FieldPointAbsoluteValueStrictData) (n : ℤ) : s.v n ≤ 1 := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [Int.cast_natCast]; exact valuationLeOne_12 s k
  · rw [Int.cast_neg, Int.cast_natCast, Valuation.map_neg]; exact valuationLeOne_12 s k

theorem oneIdentity_187 (s : FieldPointAbsoluteValueStrictData) {n : ℕ} (h : ¬ s.p ∣ n) : s.v n = 1 := by
  obtain ⟨u, w, huw⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd s.prime).2 h)
  have h1 : (u : AlgebraicClosureCarrier) * s.p + (w : AlgebraicClosureCarrier) * n = 1 := by exact_mod_cast congrArg (Int.cast (R := AlgebraicClosureCarrier)) huw
  refine le_antisymm (valuationLeOne_12 s n) (not_lt.1 fun hlt => ?_)
  have hlt1 : s.v ((u : AlgebraicClosureCarrier) * s.p + (w : AlgebraicClosureCarrier) * n) < 1 := by
    refine lt_of_le_of_lt (s.v.map_add _ _) (max_lt ?_ ?_) <;> rw [map_mul]
    · exact lt_of_le_of_lt (mul_le_of_le_one_left' (oneBound_278 s u)) s.lt
    · exact lt_of_le_of_lt (mul_le_of_le_one_left' (oneBound_278 s w)) hlt
  rw [h1, map_one] at hlt1
  exact lt_irrefl _ hlt1

theorem mvPolynomialIdentity_9 {g : ℕ} (D : Derivation AlgebraicClosureCarrier F F) (T : Fin g → F) (j : Fin g)
    (hD : ∀ i, D (T i) = if i = j then 1 else 0) (P : MvPolynomial (Fin g) AlgebraicClosureCarrier) :
    D (aeval T P) = aeval T (pderiv j P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [aeval_C, Derivation.map_algebraMap]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp, hD, Derivation.leibniz, pderiv_X]
    by_cases h : i = j
    · subst h; simp [Pi.single_apply, smul_eq_mul]
    · simp [h, Pi.single_apply, Ne.symm h, smul_eq_mul]

theorem aevalLtOne (hR : ValuationMvPolynomialCondition_4) (s : FieldPointAbsoluteValueStrictData) (v : Valuation F ℝ≥0) {g : ℕ} (T : Fin g → F)
    (hc : ∀ c, v (algebraMap AlgebraicClosureCarrier F c) = s.v c) (hT : ∀ i, v (T i) ≤ 1)
    (isIntegralInProof_184 : ∀ c, s.v c ≤ 1 → ∃ n : ℕ, 0 < n ∧ s.v (c ^ s.p ^ n - c) < 1)
    (D : Fin g → Derivation AlgebraicClosureCarrier F F) (hbalanced : ∀ i j, D j (T i) = if i = j then 1 else 0)
    (hMaxBound_2 : ∀ j f, v f < 1 → v (D j f) < 1) (n : ℕ) :
    ∀ P : MvPolynomial (Fin g) AlgebraicClosureCarrier, P.totalDegree = n → (∀ m, s.v (P.coeff m) ≤ 1) →
      (∃ m, s.v (P.coeff m) = 1) → ¬ v (aeval T P) < 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro P hn hle hunit hlt
  have hpos : 0 < P.totalDegree := by
    rcases Nat.eq_zero_or_pos P.totalDegree with h0 | h0
    · exfalso
      rw [totalDegree_eq_zero_iff_eq_C] at h0
      obtain ⟨m, hm⟩ := hunit
      rw [h0, coeff_C] at hm
      split_ifs at hm with hm0
      · rw [h0, aeval_C, hc, hm] at hlt
        exact lt_irrefl _ hlt
      · simp at hm
    · exact h0
  have hdivImpl : ∀ m, s.v (P.coeff m) = 1 → ∀ j, s.p ∣ m j := by
    intro m hm j
    by_contra hnd
    have hmjImpl : m j ≠ 0 := fun h => hnd (h ▸ dvd_zero _)
    set m' : Fin g →₀ ℕ := m - Finsupp.single j 1 with finsuppSingle_56
    have hm' : m' + Finsupp.single j 1 = m := by
      ext i
      simp only [m', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
      split_ifs with h
      · subst h; omega
      · omega
    have hAddEqHm : m' j + 1 = m j := by rw [← hm']; simp
    have hdegImpl : (pderiv j P).totalDegree < n := by
      refine (Finset.sup_lt_iff (hn ▸ hpos)).2 fun m'' hHmIdentity => ?_
      have hNeInProof : P.coeff (m'' + Finsupp.single j 1) ≠ 0 := by
        intro h0
        apply mem_support_iff.1 hHmIdentity
        rw [coeff_pderiv, h0, zero_mul]
      have := le_totalDegree (mem_support_iff.2 hNeInProof)
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl, hn] at this
      omega
    refine ih _ hdegImpl (pderiv j P) rfl (fun m'' => ?_) ⟨m', ?_⟩ ?_
    · rw [coeff_pderiv, map_mul]
      exact mul_le_one' (hle _) (by exact_mod_cast valuationLeOne_12 s (m'' j + 1))
    · rw [coeff_pderiv, hm', map_mul, hm, one_mul]
      have : (m' j : AlgebraicClosureCarrier) + 1 = ((m j : ℕ) : AlgebraicClosureCarrier) := by rw [← hAddEqHm]; push_cast; ring
      rw [this]
      exact oneIdentity_187 s hnd
    · rw [← mvPolynomialIdentity_9 (D j) T j (fun i => hbalanced i j)]
      exact hMaxBound_2 j _ hlt
  obtain ⟨Q, hleInProof, hHunit_3, hDegreeEqWithBot, hMaxIdentity_9⟩ := hR F s v g T P hc hT isIntegralInProof_184 hle hunit hdivImpl hpos hlt
  exact ih Q.totalDegree (hn ▸ hDegreeEqWithBot) Q rfl hleInProof hHunit_3 hMaxIdentity_9

theorem hprodProd (s : FieldPointAbsoluteValueStrictData) (v : Valuation F ℝ≥0) {g : ℕ} (T : Fin g → F)
    (hc : ∀ c, v (algebraMap AlgebraicClosureCarrier F c) = s.v c) (hT : ∀ i, v (T i) ≤ 1)
    (hkeyImpl : ∀ P : MvPolynomial (Fin g) AlgebraicClosureCarrier, (∀ m, s.v (P.coeff m) ≤ 1) → (∃ m, s.v (P.coeff m) = 1) →
      ¬ v (aeval T P) < 1) : ContinuousOnPtsCondition s.v v T := by
  intro P
  have hprodImpl : ∀ d : Fin g →₀ ℕ, v (d.prod fun i k => T i ^ k) ≤ 1 := fun d => by
    rw [Finsupp.prod, map_prod]
    exact Finset.prod_le_one' fun i _ => by rw [map_pow]; exact pow_le_one' (hT i) _
  apply le_antisymm
  · conv_lhs => rw [P.as_sum]
    rw [map_sum]
    refine v.map_sum_le fun d hd => ?_
    rw [aeval_monomial, map_mul, hc]
    calc s.v (P.coeff d) * v (d.prod fun i k => T i ^ k) ≤ s.v (P.coeff d) * 1 := mul_le_mul_of_nonneg_left (hprodImpl d) zero_le
      _ = s.v (P.coeff d) := mul_one _
      _ ≤ _ := Finset.le_sup (f := fun d => s.v (P.coeff d)) hd
  · rcases P.support.eq_empty_or_nonempty with he | hNeInProof
    · rw [he, Finset.sup_empty]; exact zero_le
    obtain ⟨d0, hd0Impl, hmax⟩ := Finset.exists_max_image P.support (fun d => s.v (P.coeff d)) hNeInProof
    set a := P.coeff d0 with ha
    have ha0 : a ≠ 0 := mem_support_iff.1 hd0Impl
    have hva : s.v a ≠ 0 := (Valuation.ne_zero_iff _).2 ha0
    refine Finset.sup_le fun d hd => (hmax d hd).trans ?_
    have hk := hkeyImpl (C a⁻¹ * P) (fun m => ?_) ⟨d0, ?_⟩
    · rw [map_mul, aeval_C, map_mul, hc, map_inv₀, not_lt] at hk
      calc s.v a = s.v a * 1 := (mul_one _).symm
        _ ≤ s.v a * ((s.v a)⁻¹ * v (aeval T P)) := mul_le_mul_of_nonneg_left hk zero_le
        _ = v (aeval T P) := mul_inv_cancel_left₀ hva _
    · rw [coeff_C_mul, map_mul, map_inv₀]
      by_cases hm : m ∈ P.support
      · calc (s.v a)⁻¹ * s.v (P.coeff m) ≤ (s.v a)⁻¹ * s.v a := mul_le_mul_of_nonneg_left (hmax m hm) zero_le
          _ = 1 := inv_mul_cancel₀ hva
      · rw [notMem_support_iff.1 hm, map_zero, mul_zero]; exact zero_le
    · rw [coeff_C_mul, ← ha, inv_mul_cancel₀ ha0, map_one]

theorem factsHprod (hD : ValuationDerivationCondition_2) (hR : ValuationMvPolynomialCondition_4) : ConeConditionCondition_5 := by
  intro distCone scaleInProof_5 F _ _ s v g T hplImpl hfr
  obtain ⟨D, hbalanced, -, hMaxBound_2⟩ := hD F s v g T distCone hplImpl hfr
  exact hprodProd s v T hplImpl.const hfr.mem fun P =>
    aevalLtOne hR s v T hplImpl.const hfr.mem (scaleInProof_5 s).2.1 D hbalanced hMaxBound_2 P.totalDegree P rfl

end Arithmetic.AbelianHeights.Dual.ArithmeticConditionCondition_5
