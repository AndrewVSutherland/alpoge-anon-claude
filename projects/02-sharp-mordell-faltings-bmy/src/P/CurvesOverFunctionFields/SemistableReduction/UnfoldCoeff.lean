import P.CurvesOverFunctionFields.SemistableReduction.Subring

namespace Arithmetic.FunctionFieldCurves.NodalReduction

open Module Polynomial IntermediateField
open scoped NNReal Classical

section Norm

variable {Ω : Type} [Field Ω] (b : Valuation Ω ℝ≥0)

private lemma coeffLeGenIdentity (p : Polynomial Ω) (k : ℕ) : b (p.coeff k) ≤ genIdentity b p := by
  by_cases hk : k ∈ p.support
  · exact Finset.le_sup (f := fun k => b (p.coeff k)) hk
  · rw [notMem_support_iff.mp hk, map_zero]
    exact zero_le

private lemma genIdentityIffCoeff (p : Polynomial Ω) (s : ℝ≥0) : genIdentity b p ≤ s ↔ ∀ k, b (p.coeff k) ≤ s :=
  ⟨fun h k => (coeffLeGenIdentity b p k).trans h, fun h => Finset.sup_le fun k _ => h k⟩

private lemma genIdentityEqCoeff (p : Polynomial Ω) : ∃ k, genIdentity b p = b (p.coeff k) := by
  rcases p.support.eq_empty_or_nonempty with h | h
  · refine ⟨0, ?_⟩
    simp [genIdentity, support_eq_empty.mp h]
  · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup _ h (fun k => b (p.coeff k))
    exact ⟨k, hk⟩

private lemma genIdentityIff (p : Polynomial Ω) : genIdentity b p = 0 ↔ p = 0 := by
  constructor
  · intro h
    ext k
    rw [coeff_zero]
    exact b.zero_iff.mp (le_antisymm ((genIdentityIffCoeff b p 0).mp h.le k) (zero_le))
  · rintro rfl
    simp [genIdentity]

private lemma genIdentityLeMax (p q : Polynomial Ω) : genIdentity b (p + q) ≤ max (genIdentity b p) (genIdentity b q) :=
  (genIdentityIffCoeff b _ _).mpr fun k => by
    rw [coeff_add]
    exact (b.map_add _ _).trans (max_le_max (coeffLeGenIdentity b p k) (coeffLeGenIdentity b q k))

private lemma genIdentityIdentity_6 (c : Ω) : genIdentity b (C c) = b c := by
  by_cases hc : c = 0
  · simp [genIdentity, hc]
  · simp [genIdentity, support_C hc]

private lemma genIdentityEqMax (c : Ω) : genIdentity b (X - C c) = max 1 (b c) := by
  have h0 : (X - C c : Polynomial Ω).coeff 0 = -c := by simp
  have h1 : (X - C c : Polynomial Ω).coeff 1 = 1 := by simp
  apply le_antisymm
  · refine (genIdentityIffCoeff b _ _).mpr fun k => ?_
    rcases k with _ | _ | k
    · rw [h0, Valuation.map_neg]
      exact le_max_right _ _
    · rw [h1, map_one]
      exact le_max_left _ _
    · have : (X - C c : Polynomial Ω).coeff (k + 2) = 0 := by simp [coeff_X]
      rw [this, map_zero]
      exact zero_le
  · refine max_le ?_ ?_
    · have h := coeffLeGenIdentity b (X - C c) 1
      rwa [h1, map_one] at h
    · have h := coeffLeGenIdentity b (X - C c) 0
      rwa [h0, Valuation.map_neg] at h

private lemma evalLeGenIdentity (p : Polynomial Ω) (c : Ω) (hc : b c ≤ 1) : b (p.eval c) ≤ genIdentity b p := by
  rw [eval_eq_sum_range]
  refine b.map_sum_le fun k _ => ?_
  rw [map_mul, map_pow]
  calc b (p.coeff k) * b c ^ k ≤ genIdentity b p * 1 :=
        mul_le_mul' (coeffLeGenIdentity b p k) (pow_le_one₀ (zero_le) hc)
    _ = genIdentity b p := mul_one _

private lemma genIdentityBound_3 (p q : Polynomial Ω) : genIdentity b (p * q) ≤ genIdentity b p * genIdentity b q :=
  (genIdentityIffCoeff b _ _).mpr fun n => by
    rw [coeff_mul]
    refine b.map_sum_le fun x _ => ?_
    rw [map_mul]
    exact mul_le_mul' (coeffLeGenIdentity b p _) (coeffLeGenIdentity b q _)

private lemma coeffEqGenIdentity (p : Polynomial Ω) :
    ∃ i, b (p.coeff i) = genIdentity b p ∧ ∀ k < i, b (p.coeff k) < genIdentity b p := by
  have h : ∃ i, b (p.coeff i) = genIdentity b p := (genIdentityEqCoeff b p).imp fun _ h => h.symm
  exact ⟨Nat.find h, Nat.find_spec h,
    fun k hk => lt_of_le_of_ne (coeffLeGenIdentity b p k) (Nat.find_min h hk)⟩

private lemma genIdentityIdentity_4 (p q : Polynomial Ω) : genIdentity b (p * q) = genIdentity b p * genIdentity b q := by
  refine le_antisymm (genIdentityBound_3 b p q) ?_
  rcases eq_or_ne p 0 with rfl | hp
  · simp [genIdentity]
  rcases eq_or_ne q 0 with rfl | hq
  · simp [genIdentity]
  have hp' : 0 < genIdentity b p := pos_iff_ne_zero.mpr fun h => hp ((genIdentityIff b p).mp h)
  have hq' : 0 < genIdentity b q := pos_iff_ne_zero.mpr fun h => hq ((genIdentityIff b q).mp h)
  obtain ⟨i, hi, hi'⟩ := coeffEqGenIdentity b p
  obtain ⟨j, hj, hj'⟩ := coeffEqGenIdentity b q
  have hmem : (i, j) ∈ Finset.HasAntidiagonal.antidiagonal (i + j) := by simp
  have hrestImpl : b (∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (i + j)).erase (i, j), p.coeff x.1 * q.coeff x.2) <
      genIdentity b p * genIdentity b q := by
    refine b.map_sum_lt (mul_pos hp' hq').ne' fun x hx => ?_
    obtain ⟨hNeInProof, hx⟩ := Finset.mem_erase.mp hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [map_mul]
    rcases lt_or_ge x.1 i with h | h
    · calc b (p.coeff x.1) * b (q.coeff x.2) ≤ b (p.coeff x.1) * genIdentity b q :=
            mul_le_mul_of_nonneg_left (coeffLeGenIdentity b q _) zero_le
        _ < genIdentity b p * genIdentity b q := mul_lt_mul_of_pos_right (hi' _ h) hq'
    · have h2 : x.2 < j := by
        rcases h.lt_or_eq with h | h
        · omega
        · exact absurd (Prod.ext h.symm (by simp; omega)) hNeInProof
      calc b (p.coeff x.1) * b (q.coeff x.2) ≤ genIdentity b p * b (q.coeff x.2) :=
            mul_le_mul_of_nonneg_right (coeffLeGenIdentity b p _) zero_le
        _ < genIdentity b p * genIdentity b q := mul_lt_mul_of_pos_left (hj' _ h2) hp'
  have hsplit := Finset.add_sum_erase (Finset.HasAntidiagonal.antidiagonal (i + j))
    (fun x : ℕ × ℕ => p.coeff x.1 * q.coeff x.2) hmem
  calc genIdentity b p * genIdentity b q = b (p.coeff i * q.coeff j) := by rw [map_mul, hi, hj]
    _ = b ((p * q).coeff (i + j)) := by
        rw [coeff_mul, ← hsplit]
        exact (Valuation.map_add_eq_of_lt_left b (by rwa [map_mul,  hi, hj])).symm
    _ ≤ genIdentity b (p * q) := coeffLeGenIdentity b _ _

end Norm

section Red

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (b : Valuation Ω ℝ≥0)

private lemma algebraMapLeOne_24 (hvImpl : ValuationCharCharZeroOffDiagData L b) (l : L) : b (algebraMap L Ω l) ≤ 1 := by
  by_cases hl : l = 0
  · simp [hl]
  · exact (hvImpl.const l hl).le

private lemma lEqZero_5 (hvImpl : ValuationCharCharZeroOffDiagData L b) (l : L) (h : b (algebraMap L Ω l) < 1) :
    l = 0 := by
  by_contra hl
  exact h.ne (hvImpl.const l hl)

private lemma oneBound_419 (hvImpl : ValuationCharCharZeroOffDiagData L b) {x : Ω} {l : L}
    (h : b (x - algebraMap L Ω l) < 1) : b x ≤ 1 := by
  have e : x = (x - algebraMap L Ω l) + algebraMap L Ω l := by ring
  rw [e]
  exact (b.map_add _ _).trans (max_le h.le (algebraMapLeOne_24 b hvImpl l))

private lemma algebraMapLtOne_27 {x y : Ω} {l m : L} (h : b (x - algebraMap L Ω l) < 1)
    (h' : b (y - algebraMap L Ω m) < 1) : b (x + y - algebraMap L Ω (l + m)) < 1 := by
  have e : x + y - algebraMap L Ω (l + m) = (x - algebraMap L Ω l) + (y - algebraMap L Ω m) := by
    rw [map_add]; ring
  rw [e]
  exact (b.map_add _ _).trans_lt (max_lt h h')

private lemma algebraMapLtOne_40 (hvImpl : ValuationCharCharZeroOffDiagData L b) {x y : Ω} {l m : L}
    (h : b (x - algebraMap L Ω l) < 1) (h' : b (y - algebraMap L Ω m) < 1) :
    b (x * y - algebraMap L Ω (l * m)) < 1 := by
  have e : x * y - algebraMap L Ω (l * m) =
      (x - algebraMap L Ω l) * y + algebraMap L Ω l * (y - algebraMap L Ω m) := by
    rw [map_mul]; ring
  rw [e]
  refine (b.map_add _ _).trans_lt (max_lt ?_ ?_) <;> rw [map_mul]
  · exact (mul_le_of_le_one_right zero_le (oneBound_419 b hvImpl h')).trans_lt h
  · exact (mul_le_of_le_one_left zero_le (algebraMapLeOne_24 b hvImpl l)).trans_lt h'

variable (L) in
private def subringPolynomial_3 (hvImpl : ValuationCharCharZeroOffDiagData L b) : Subring (Polynomial Ω × Polynomial L) where
  carrier := {x | InlConditionLamCondition b x.1 x.2}
  mul_mem' {x y} hx hy k := by
    have hx : InlConditionLamCondition b x.1 x.2 := hx
    have hy : InlConditionLamCondition b y.1 y.2 := hy
    show b ((x.1 * y.1).coeff k - algebraMap L Ω ((x.2 * y.2).coeff k)) < 1
    rw [coeff_mul, coeff_mul, map_sum, ← Finset.sum_sub_distrib]
    exact b.map_sum_lt one_ne_zero fun z _ => algebraMapLtOne_40 b hvImpl (hx z.1) (hy z.2)
  one_mem' k := by
    show b ((1 : Polynomial Ω).coeff k - algebraMap L Ω ((1 : Polynomial L).coeff k)) < 1
    rw [coeff_one, coeff_one]
    split_ifs <;> simp
  add_mem' {x y} hx hy k := by
    have hx : InlConditionLamCondition b x.1 x.2 := hx
    have hy : InlConditionLamCondition b y.1 y.2 := hy
    show b ((x.1 + y.1).coeff k - algebraMap L Ω ((x.2 + y.2).coeff k)) < 1
    rw [coeff_add, coeff_add]
    exact algebraMapLtOne_27 b (hx k) (hy k)
  zero_mem' k := by
    show b ((0 : Polynomial Ω).coeff k - algebraMap L Ω ((0 : Polynomial L).coeff k)) < 1
    simp
  neg_mem' {x} hx k := by
    have hx : InlConditionLamCondition b x.1 x.2 := hx
    show b ((-x.1).coeff k - algebraMap L Ω ((-x.2).coeff k)) < 1
    rw [coeff_neg, coeff_neg, map_neg, neg_sub_neg, Valuation.map_sub_swap]
    exact hx k

private lemma existsPolynomial_5 (hvImpl : ValuationCharCharZeroOffDiagData L b) (p : Polynomial Ω) (hp : genIdentity b p ≤ 1) :
    ∃ p' : Polynomial L, InlConditionLamCondition b p p' := by
  have hc : ∀ k, ∃ l : L, b (p.coeff k - algebraMap L Ω l) < 1 :=
    fun k => hvImpl.residue _ ((coeffLeGenIdentity b p k).trans hp)
  choose f hf using hc
  refine ⟨∑ k ∈ p.support, monomial k (f k), fun k => ?_⟩
  rw [finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with hk
  · exact hf k
  · rw [notMem_support_iff.mp hk]
    simp

private lemma pIdentity_74 (hvImpl : ValuationCharCharZeroOffDiagData L b) (p : Polynomial Ω) (p' p'' : Polynomial L) (h' : InlConditionLamCondition b p p')
    (h'' : InlConditionLamCondition b p p'') : p' = p'' := by
  ext k
  have hlt : b (algebraMap L Ω (p'.coeff k - p''.coeff k)) < 1 := by
    have e : algebraMap L Ω (p'.coeff k - p''.coeff k) =
        (p.coeff k - algebraMap L Ω (p''.coeff k)) - (p.coeff k - algebraMap L Ω (p'.coeff k)) := by
      rw [map_sub]; ring
    rw [e]
    exact (b.map_sub _ _).trans_lt (max_lt (h'' k) (h' k))
  exact sub_eq_zero.mp (lEqZero_5 b hvImpl _ hlt)

private lemma genIdentityBound_2 (hvImpl : ValuationCharCharZeroOffDiagData L b) (p : Polynomial Ω) (p' : Polynomial L) (h : InlConditionLamCondition b p p') :
    genIdentity b p ≤ 1 ∧ (p' = 0 ↔ genIdentity b p < 1) := by
  refine ⟨(genIdentityIffCoeff b p 1).mpr fun k => oneBound_419 b hvImpl (h k), ?_, ?_⟩
  · rintro rfl
    obtain ⟨k, hk⟩ := genIdentityEqCoeff b p
    rw [hk]
    simpa using h k
  · intro hlt
    ext k
    rw [coeff_zero]
    refine lEqZero_5 b hvImpl _ ?_
    have e : algebraMap L Ω (p'.coeff k) = p.coeff k - (p.coeff k - algebraMap L Ω (p'.coeff k)) := by
      ring
    rw [e]
    exact (b.map_sub _ _).trans_lt (max_lt ((coeffLeGenIdentity b p k).trans_lt hlt) (h k))

private lemma algebraMapInProof_124 (p' : Polynomial L) : InlConditionLamCondition b (p'.map (algebraMap L Ω)) p' :=
  fun k => by simp

private lemma subringPolynomialAddMem (hvImpl : ValuationCharCharZeroOffDiagData L b) (p q : Polynomial Ω) (p' q' : Polynomial L) (hp : InlConditionLamCondition b p p')
    (hq : InlConditionLamCondition b q q') : InlConditionLamCondition b (p + q) (p' + q') :=
  (subringPolynomial_3 L b hvImpl).add_mem (x := (p, p')) (y := (q, q')) hp hq

private lemma subringPolynomialMulMem (hvImpl : ValuationCharCharZeroOffDiagData L b) (p q : Polynomial Ω) (p' q' : Polynomial L) (hp : InlConditionLamCondition b p p')
    (hq : InlConditionLamCondition b q q') : InlConditionLamCondition b (p * q) (p' * q') :=
  (subringPolynomial_3 L b hvImpl).mul_mem (x := (p, p')) (y := (q, q')) hp hq

private lemma detInProof_17 (hvImpl : ValuationCharCharZeroOffDiagData L b) (d : ℕ) (m : Matrix (Fin d) (Fin d) (Polynomial Ω))
    (m' : Matrix (Fin d) (Fin d) (Polynomial L)) (h : ∀ i j, InlConditionLamCondition b (m i j) (m' i j)) :
    InlConditionLamCondition b m.det m'.det := by
  let S := subringPolynomial_3 L b hvImpl
  let M : Matrix (Fin d) (Fin d) S := fun i j => ⟨(m i j, m' i j), h i j⟩
  have h1 : ((RingHom.fst _ _).comp S.subtype).mapMatrix M = m := by
    ext i j
    rfl
  have h2 : ((RingHom.snd _ _).comp S.subtype).mapMatrix M = m' := by
    ext i j
    rfl
  have e1 := RingHom.map_det ((RingHom.fst _ _).comp S.subtype) M
  have e2 := RingHom.map_det ((RingHom.snd _ _).comp S.subtype) M
  rw [h1] at e1
  rw [h2] at e2
  rw [← e1, ← e2]
  exact M.det.2

private lemma existsHcPosIffNeZero (hvImpl : ValuationCharCharZeroOffDiagData L b) (c c' : Ω) (h : b c < b c') :
    ∃ e, b c < b e ∧ b e < b c' := by
  have hc' : c' ≠ 0 := fun h0 => by simp [h0] at h
  have hPosIffNeZeroIdentity_3 : 0 < b c' := pos_iff_ne_zero.mpr (b.ne_zero_iff.mpr hc')
  rcases eq_or_ne c 0 with rfl | hc
  · obtain ⟨s, hs0, hs1⟩ := hvImpl.small
    refine ⟨c' * s, ?_, ?_⟩
    · rw [map_zero, map_mul]
      exact mul_pos hPosIffNeZeroIdentity_3 (pos_iff_ne_zero.mpr (b.ne_zero_iff.mpr hs0))
    · rw [map_mul]
      exact mul_lt_of_lt_one_right hPosIffNeZeroIdentity_3 hs1
  · have := hvImpl.closed
    obtain ⟨e, he⟩ := IsAlgClosed.exists_pow_nat_eq (c * c') (n := 2) (by norm_num)
    have hb : b e ^ 2 = b c * b c' := by rw [← map_pow, he, map_mul]
    have hcp : 0 < b c := pos_iff_ne_zero.mpr (b.ne_zero_iff.mpr hc)
    refine ⟨e, ?_, ?_⟩
    · have hsq : b c ^ 2 < b e ^ 2 := by
        rw [hb, sq]
        exact mul_lt_mul_of_pos_left h hcp
      exact lt_of_pow_lt_pow_left₀ 2 (zero_le) hsq
    · have hsq : b e ^ 2 < b c' ^ 2 := by
        rw [hb, sq]
        exact mul_lt_mul_of_pos_right h hPosIffNeZeroIdentity_3
      exact lt_of_pow_lt_pow_left₀ 2 (zero_le) hsq

private lemma cDistinct_25 (hvImpl : ValuationCharCharZeroOffDiagData L b) (s : ℝ≥0) (hs : 0 < s) : ∃ c, c ≠ 0 ∧ b c < s := by
  obtain ⟨t, ht0Impl, ht1Impl⟩ := hvImpl.small
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hs ht1Impl
  exact ⟨t ^ n, pow_ne_zero _ ht0Impl, by rwa [map_pow]⟩

end Red

theorem unfoldCoeff : ValuationConditionCondition_5 := by
  unfold ValuationConditionCondition_5 ValuationCondition_7
  intro L Ω _ _ _ b hvImpl
  exact
    { coeff := coeffLeGenIdentity b
      hitImpl := genIdentityEqCoeff b
      zero := genIdentityIff b
      add := genIdentityLeMax b
      mul := genIdentityIdentity_4 b
      const := genIdentityIdentity_6 b
      lin := genIdentityEqMax b
      eval := evalLeGenIdentity b
      red := existsPolynomial_5 b hvImpl
      uniq := pIdentity_74 b hvImpl
      size := genIdentityBound_2 b hvImpl
      lift := algebraMapInProof_124 b
      polynomialIdentityIdentity_2 := subringPolynomialAddMem b hvImpl
      polynomialIdentityIdentity := subringPolynomialMulMem b hvImpl
      polynomialIdentityEqDet := detInProof_17 b hvImpl
      between := existsHcPosIffNeZero b hvImpl
      subfieldIdentity_2 := cDistinct_25 b hvImpl }

end Arithmetic.FunctionFieldCurves.NodalReduction
