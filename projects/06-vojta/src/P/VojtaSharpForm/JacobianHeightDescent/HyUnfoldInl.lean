module
public import P.VojtaSharpForm.JacobianHeightDescent.ArithmeticCondition

@[expose] public section

namespace Arithmetic.V.SharpForm

variable {Ω : Type} [Field Ω] [CharZero Ω] {O : ValuationSubring Ω} {n : ℕ}

omit [CharZero Ω] in
private theorem valuationLtOne_185 {a b : Ω} (ha : O.valuation a < 1) (hb : O.valuation b < 1) :
    O.valuation (a + b) < 1 :=
  Valuation.map_add_lt _ ha hb

omit [CharZero Ω] in
private theorem valuationLtOne_36 {a b : Ω} (ha : O.valuation a < 1) (hb : O.valuation b < 1) :
    O.valuation (a - b) < 1 :=
  (Valuation.map_sub _ a b).trans_lt (max_lt ha hb)

omit [CharZero Ω] in
private theorem valuationLtOne_17 {a b : Ω} (ha : O.valuation a ≤ 1) (hb : O.valuation b < 1) :
    O.valuation (a * b) < 1 := by
  rw [map_mul]
  exact (mul_le_of_le_one_left' ha).trans_lt hb

omit [CharZero Ω] in
private theorem yNeZero_7 (𝒲 : ValuationSubringNeZeroUnitGermData O n) {y : Ω} (hy : y ∈ 𝒲.H) : y ≠ 0 :=
  fun h => 𝒲.ne_zero (h ▸ hy)

private theorem valuationLtOne_35 (𝒲 : ValuationSubringNeZeroUnitGermData O n) (D : Derivation ℚ Ω Ω) {y y' : Ω} (hy : y ∈ 𝒲.H)
    (hy' : y' ∈ 𝒲.H) :
    O.valuation ((D (y * y') / (y * y') - 𝒲.ch (y * y')) - (D y / y - 𝒲.ch y) -
      (D y' / y' - 𝒲.ch y')) < 1 := by
  have h0 := yNeZero_7 𝒲 hy
  have h0Impl := yNeZero_7 𝒲 hy'
  have key : (D (y * y') / (y * y') - 𝒲.ch (y * y')) - (D y / y - 𝒲.ch y) -
      (D y' / y' - 𝒲.ch y') = -(𝒲.ch (y * y') - 𝒲.ch y - 𝒲.ch y') := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [key, Valuation.map_neg]
  exact (𝒲.mul y hy y' hy').2

private theorem valuationLtOne_33 (𝒲 : ValuationSubringNeZeroUnitGermData O n) (D : Derivation ℚ Ω Ω) {y y' : Ω} (hy : 𝒲.CondSuccCondition D y)
    (hy' : 𝒲.CondSuccCondition D y') : 𝒲.CondSuccCondition D (y * y') := by
  unfold ValuationSubringNeZeroUnitGermData.CondSuccCondition at *
  rcases hy with rfl | ⟨fractionInProof, hy⟩
  · exact Or.inl (zero_mul _)
  rcases hy' with rfl | ⟨hAddEqBy_9, hy'⟩
  · exact Or.inl (mul_zero _)
  refine Or.inr ⟨(𝒲.mul y fractionInProof y' hAddEqBy_9).1, ?_⟩
  have h := valuationLtOne_185 (valuationLtOne_185 (valuationLtOne_35 𝒲 D fractionInProof hAddEqBy_9) hy) hy'
  convert h using 2
  ring

private theorem unfoldInl (𝒲 : ValuationSubringNeZeroUnitGermData O n) (D : Derivation ℚ Ω Ω) {y : Ω} (hy : 𝒲.CondSuccCondition D y) :
    𝒲.CondSuccCondition D y⁻¹ := by
  unfold ValuationSubringNeZeroUnitGermData.CondSuccCondition at *
  rcases hy with rfl | ⟨fractionInProof, hy⟩
  · exact Or.inl inv_zero
  have hinv := 𝒲.inv y fractionInProof
  refine Or.inr ⟨hinv, ?_⟩
  have h1 := valuationLtOne_35 𝒲 D fractionInProof hinv
  rw [mul_inv_cancel₀ (yNeZero_7 𝒲 fractionInProof), Derivation.map_one_eq_zero, zero_div,
    zero_sub] at h1
  have hn := (Valuation.map_neg O.valuation _).trans_lt h1
  have honeImpl : O.valuation (𝒲.ch 1) < 1 := (𝒲.unit 1 (map_one _)).2
  convert valuationLtOne_36 (valuationLtOne_36 hn hy) honeImpl using 2
  ring

omit [CharZero Ω] in
private theorem valuationLtOne_158 (𝒲 : ValuationSubringNeZeroUnitGermData O n) {z s : Ω} (hz : z ∈ 𝒲.H) (hs : s ∈ 𝒲.H)
    (hle : O.valuation (z / s) ≤ 1) : O.valuation (z / s * (𝒲.ch z - 𝒲.ch s)) < 1 := by
  rcases hle.lt_or_eq with h | h
  · rw [mul_comm]
    refine valuationLtOne_17 ?_ h
    exact (Valuation.map_sub _ _ _).trans (max_le ((O.valuation_le_one_iff _).2
      (𝒲.integral z hz)) ((O.valuation_le_one_iff _).2 (𝒲.integral s hs)))
  · obtain ⟨hq, hch⟩ := 𝒲.unit (z / s) h
    have hm := (𝒲.mul s hs (z / s) hq).2
    have heightLeFinrank : s * (z / s) = z := by field_simp [yNeZero_7 𝒲 hs]
    rw [heightLeFinrank] at hm
    refine valuationLtOne_17 h.le ?_
    convert valuationLtOne_185 hm hch using 2
    ring

private theorem valuationLtR_2 (𝒲 : ValuationSubringNeZeroUnitGermData O n) (D : Derivation ℚ Ω Ω) {y y' : Ω} (hy : 𝒲.CondSuccCondition D y)
    (hy' : 𝒲.CondSuccCondition D y') (hs : y + y' ∈ 𝒲.H)
    (hle : O.valuation y ≤ O.valuation (y + y')) : 𝒲.CondSuccCondition D (y + y') := by
  unfold ValuationSubringNeZeroUnitGermData.CondSuccCondition at *
  rcases hy with rfl | ⟨fractionInProof, hy⟩
  · simpa using hy'
  rcases hy' with rfl | ⟨hAddEqBy_9, hy'⟩
  · simpa using Or.inr (a := y = 0) ⟨fractionInProof, hy⟩
  refine Or.inr ⟨hs, ?_⟩
  have h0 := yNeZero_7 𝒲 fractionInProof
  have h0Impl := yNeZero_7 𝒲 hAddEqBy_9
  have hs0 := yNeZero_7 𝒲 hs
  have hvs : O.valuation (y + y') ≠ 0 := (Valuation.ne_zero_iff _).2 hs0
  have ht : O.valuation (y / (y + y')) ≤ 1 := by
    have h2 : O.valuation (y / (y + y')) * O.valuation (y + y') = O.valuation y := by
      rw [← map_mul, div_mul_cancel₀ _ hs0]
    by_contra hc
    replace hc := not_le.1 hc
    have h3 : 1 * O.valuation (y + y') < O.valuation (y / (y + y')) * O.valuation (y + y') :=
      mul_lt_mul_of_pos_right hc (zero_lt_iff.2 hvs)
    rw [one_mul, h2] at h3
    exact absurd hle (not_le.2 h3)
  have ht' : O.valuation (y' / (y + y')) ≤ 1 := by
    have h4 : y' / (y + y') = 1 - y / (y + y') := by field_simp; ring
    rw [h4]
    exact (Valuation.map_sub _ _ _).trans (max_le (map_one _).le ht)
  have e1 := valuationLtOne_17 ht hy
  have e2 := valuationLtOne_17 ht' hy'
  have q1Impl := valuationLtOne_158 𝒲 fractionInProof hs ht
  have q2Impl := valuationLtOne_158 𝒲 hAddEqBy_9 hs ht'
  have key : D (y + y') / (y + y') - 𝒲.ch (y + y') =
      y / (y + y') * (D y / y - 𝒲.ch y) + y' / (y + y') * (D y' / y' - 𝒲.ch y') +
      (y / (y + y') * (𝒲.ch y - 𝒲.ch (y + y')) +
        y' / (y + y') * (𝒲.ch y' - 𝒲.ch (y + y'))) := by
    rw [map_add]
    field_simp
    ring
  rw [key]
  exact valuationLtOne_185 (valuationLtOne_185 e1 e2) (valuationLtOne_185 q1Impl q2Impl)

private theorem valuationLtOne_82 (𝒲 : ValuationSubringNeZeroUnitGermData O n) (D : Derivation ℚ Ω Ω) {y : Ω} (hy : y ∈ 𝒲.H)
    (k : ℕ) : y ^ (k + 1) ∈ 𝒲.H ∧ O.valuation ((D (y ^ (k + 1)) / y ^ (k + 1) -
      𝒲.ch (y ^ (k + 1))) - ((k + 1 : ℕ) : Ω) * (D y / y - 𝒲.ch y)) < 1 := by
  induction k with
  | zero => simp [hy]
  | succ k ih =>
    obtain ⟨hk, he⟩ := ih
    have hm := 𝒲.mul (y ^ (k + 1)) hk y hy
    rw [← pow_succ] at hm
    refine ⟨hm.1, ?_⟩
    have hd := valuationLtOne_35 𝒲 D hk hy
    rw [← pow_succ] at hd
    convert valuationLtOne_185 hd he using 2
    push_cast
    ring

private theorem unfoldInl_2 (𝒲 : ValuationSubringNeZeroUnitGermData O n) (D : Derivation ℚ Ω Ω) (y : Ω) (j : ℕ) (hj : 0 < j)
    (hjn : j ≤ n) (valuationAlgebraMap_5 : 𝒲.CondSuccCondition D (y ^ j)) : 𝒲.CondSuccCondition D y := by
  unfold ValuationSubringNeZeroUnitGermData.CondSuccCondition at *
  rcases valuationAlgebraMap_5 with h | ⟨hH, he⟩
  · exact Or.inl ((pow_eq_zero_iff hj.ne').1 h)
  have fractionInProof := 𝒲.root y j hj hjn hH
  refine Or.inr ⟨fractionInProof, ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hp := (valuationLtOne_82 𝒲 D fractionInProof k).2
  have hvImpl : O.valuation (((k + 1 : ℕ) : Ω) * (D y / y - 𝒲.ch y)) < 1 := by
    convert valuationLtOne_36 he hp using 2
    ring
  rwa [map_mul, 𝒲.nat (k + 1) hj hjn, one_mul] at hvImpl

private theorem valuationLtOne_192 (𝒲 : ValuationSubringNeZeroUnitGermData O n) (D : Derivation ℚ Ω Ω) (y : Ω)
    (hy : y ∈ 𝒲.H) (hyO : y ∈ O) : O.valuation (D y - y * (D y / y - 𝒲.ch y)) < 1 := by
  have h0 := yNeZero_7 𝒲 hy
  have key : D y - y * (D y / y - 𝒲.ch y) = y * 𝒲.ch y := by
    rw [mul_sub, mul_div_cancel₀ _ h0]
    ring
  rw [key]
  by_cases hu : O.valuation y = 1
  · exact valuationLtOne_17 hu.le (𝒲.unit y hu).2
  · have hlt : O.valuation y < 1 := lt_of_le_of_ne ((O.valuation_le_one_iff _).2 hyO) hu
    rw [mul_comm]
    exact valuationLtOne_17 ((O.valuation_le_one_iff _).2 (𝒲.integral y hy)) hlt

omit [CharZero Ω] in
private theorem supportEqValuation {g : Polynomial Ω} {y : Ω} (hg : g ≠ 0) (hy : y ≠ 0)
    (oneLeExpExp : g.eval y = 0) : ∃ i ∈ g.support, ∃ j ∈ g.support, j < i ∧
      O.valuation (g.coeff i * y ^ i) = O.valuation (g.coeff j * y ^ j) := by
  obtain ⟨k₀, hk₀, hmax⟩ := g.support.exists_max_image
    (fun k => O.valuation (g.coeff k * y ^ k)) (Polynomial.support_nonempty.2 hg)
  by_contra hNeInProof
  push Not at hNeInProof
  have hlt : ∀ k ∈ g.support.erase k₀,
      O.valuation (g.coeff k * y ^ k) < O.valuation (g.coeff k₀ * y ^ k₀) := by
    intro k hk
    obtain ⟨hne', hk⟩ := Finset.mem_erase.1 hk
    refine lt_of_le_of_ne (hmax k hk) ?_
    rcases lt_or_gt_of_ne hne' with h | h
    · exact (hNeInProof k₀ hk₀ k hk h).symm
    · exact hNeInProof k hk k₀ hk₀ h
  have hpos : O.valuation (g.coeff k₀ * y ^ k₀) ≠ 0 :=
    (Valuation.ne_zero_iff _).2
      (mul_ne_zero (Polynomial.mem_support_iff.1 hk₀) (pow_ne_zero _ hy))
  have hsum : g.coeff k₀ * y ^ k₀ + ∑ k ∈ g.support.erase k₀, g.coeff k * y ^ k = 0 := by
    rw [Finset.add_sum_erase _ (fun k => g.coeff k * y ^ k) hk₀, ← oneLeExpExp,
      Polynomial.eval_eq_sum, Polynomial.sum_def]
  have hrestImpl := Valuation.map_sum_lt _ hpos hlt
  rw [eq_neg_of_add_eq_zero_left hsum, Valuation.map_neg] at hpos
  rw [eq_neg_of_add_eq_zero_left hsum, Valuation.map_neg] at hrestImpl
  exact lt_irrefl _ hrestImpl

omit [CharZero Ω] in
private theorem yMembership_34 (𝒲 : ValuationSubringNeZeroUnitGermData O n) {y ci cjImpl : Ω} {i j : ℕ} (hy : y ≠ 0)
    (hi : ci ∈ 𝒲.H) (hj : cjImpl ∈ 𝒲.H) (hji : j < i) (hinImpl : i ≤ n)
    (heq : O.valuation (ci * y ^ i) = O.valuation (cjImpl * y ^ j)) : y ∈ 𝒲.H := by
  have hValuationDistinct_6 := yNeZero_7 𝒲 hj
  have hValuationDistinct_17 := yNeZero_7 𝒲 hi
  have hsplit : y ^ i = y ^ (i - j) * y ^ j := by rw [← pow_add, Nat.sub_add_cancel hji.le]
  have hu : O.valuation (y ^ (i - j) * ci / cjImpl) = 1 := by
    have hNeInProof : O.valuation (cjImpl * y ^ j) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (mul_ne_zero hValuationDistinct_6 (pow_ne_zero _ hy))
    have h1 : y ^ (i - j) * ci / cjImpl * (cjImpl * y ^ j) = ci * y ^ i := by
      rw [hsplit]
      field_simp
    have h2 := congrArg O.valuation h1
    rw [map_mul, heq] at h2
    exact mul_right_cancel₀ hNeInProof (h2.trans (one_mul _).symm)
  obtain ⟨huH, -⟩ := 𝒲.unit _ hu
  have hpowImpl : y ^ (i - j) ∈ 𝒲.H := by
    have h5 : y ^ (i - j) = y ^ (i - j) * ci / cjImpl * (cjImpl * ci⁻¹) := by field_simp
    rw [h5]
    exact (𝒲.mul _ huH _ (𝒲.mul _ hj _ (𝒲.inv _ hi)).1).1
  exact 𝒲.root y (i - j) (Nat.sub_pos_of_lt hji) ((Nat.sub_le _ _).trans hinImpl) hpowImpl

omit [CharZero Ω] in
private theorem aMemAlgebraicClosure (𝒲 : ValuationSubringNeZeroUnitGermData O n) (g : Polynomial Ω) (y : Ω) (hg : g ≠ 0)
    (hdegImpl : g.natDegree ≤ n) (hcoefImpl : ∀ k, g.coeff k = 0 ∨ g.coeff k ∈ 𝒲.H)
    (oneLeExpExp : g.eval y = 0) : y = 0 ∨ y ∈ 𝒲.H := by
  by_cases hy : y = 0
  · exact Or.inl hy
  right
  obtain ⟨i, hi, j, hj, hji, heq⟩ := supportEqValuation (O := O) hg hy oneLeExpExp
  have mem : ∀ k ∈ g.support, g.coeff k ∈ 𝒲.H :=
    fun k hk => (hcoefImpl k).resolve_left (Polynomial.mem_support_iff.1 hk)
  exact yMembership_34 𝒲 hy (mem i hi) (mem j hj) hji
    ((Polynomial.le_natDegree_of_mem_supp i hi).trans hdegImpl) heq

theorem hyUnfoldInl : CharZeroValuationSubringCondition_17 := by
  intro Ω _ _ O n 𝒲 D
  exact ⟨fun y y' hy hy' => ⟨valuationLtOne_33 𝒲 D hy hy', unfoldInl 𝒲 D hy,
      fun hs hle => valuationLtR_2 𝒲 D hy hy' hs hle⟩,
    unfoldInl_2 𝒲 D, valuationLtOne_192 𝒲 D, aMemAlgebraicClosure 𝒲⟩

end Arithmetic.V.SharpForm
