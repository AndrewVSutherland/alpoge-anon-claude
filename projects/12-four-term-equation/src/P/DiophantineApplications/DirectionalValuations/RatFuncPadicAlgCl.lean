import P.DiophantineApplications.DirectionalValuations.DirRatFunc

noncomputable section

namespace Arithmetic.LevelSeven

open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Polynomial Equiv
open Classical

namespace pushNotInProof_20

def mk (r : ℝ) (k : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex (r, k)) : Multiplicative (ℝ ×ₗ ℤ)) : WithZero _)

lemma valueNeZero_93 (r : ℝ) (k : ℤ) : mk r k ≠ 0 := WithZero.coe_ne_zero

lemma multiplicativeEqR (r : ℝ) (k : ℤ) : logLeNatAbs (mk r k) = r := by
  simp [logLeNatAbs, mk]

lemma primrecSuccIdentity_3 (r : ℝ) (k : ℤ) : primrecSucc (mk r k) = -k := by
  simp [primrecSucc, mk]


lemma multiplicativeIdentity {γ : Γ} (h : γ ≠ 0) : γ = mk (logLeNatAbs γ) (-primrecSucc γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp only [logLeNatAbs, primrecSucc, mk, h, ↓reduceDIte, neg_neg, WithZero.unzero_coe]
  congr 1

lemma mulEqAdd_5 (r r' : ℝ) (k k' : ℤ) : mk r k * mk r' k' = mk (r + r') (k + k') := by
  simp only [mk, ← WithZero.coe_mul]
  rfl

lemma oneIdentity_85 : mk 0 0 = 1 := rfl

lemma normRightCongrRight : primrecSucc (1 : Γ) = 0 := by rw [← oneIdentity_85, primrecSuccIdentity_3]; rfl

lemma valueEqZero_15 : logLeNatAbs (1 : Γ) = 0 := by rw [← oneIdentity_85, multiplicativeEqR]

lemma iffWithZeroCoeLeCoe (r r' : ℝ) (k k' : ℤ) : mk r k ≤ mk r' k' ↔ r < r' ∨ r = r' ∧ k ≤ k' := by
  simp only [mk, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  exact Prod.Lex.toLex_le_toLex

lemma primrecSuccIdentity {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : primrecSucc (a * b) = primrecSucc a + primrecSucc b := by
  rw [multiplicativeIdentity ha, multiplicativeIdentity hb, mulEqAdd_5, primrecSuccIdentity_3, primrecSuccIdentity_3, primrecSuccIdentity_3]; ring

lemma mulBoundInProof_5 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : logLeNatAbs (a * b) = logLeNatAbs a + logLeNatAbs b := by
  rw [multiplicativeIdentity ha, multiplicativeIdentity hb, mulEqAdd_5, multiplicativeEqR, multiplicativeEqR, multiplicativeEqR]

lemma primrecSuccIdentity_2 {a : Γ} (ha : a ≠ 0) (n : ℕ) : primrecSucc (a ^ n) = n * primrecSucc a := by
  induction n with
  | zero => simp [normRightCongrRight]
  | succ n ih => rw [pow_succ, primrecSuccIdentity (pow_ne_zero _ ha) ha, ih]; push_cast; ring

lemma subEqCard_2 {a : Γ} (ha : a ≠ 0) (n : ℕ) : logLeNatAbs (a ^ n) = n * logLeNatAbs a := by
  induction n with
  | zero => simp [valueEqZero_15]
  | succ n ih => rw [pow_succ, mulBoundInProof_5 (pow_ne_zero _ ha) ha, ih]; push_cast; ring

lemma primrecSuccIdentity_4 {a : Γ} (ha : a ≠ 0) : primrecSucc a⁻¹ = -primrecSucc a := by
  have h := primrecSuccIdentity (inv_ne_zero ha) ha
  rw [inv_mul_cancel₀ ha] at h
  rw [normRightCongrRight] at h
  omega

lemma maximalIdealIff_4 {a : Γ} (ha : a ≠ 0) (hl : logLeNatAbs a = 0) : a ≤ 1 ↔ 0 ≤ primrecSucc a := by
  have e := multiplicativeIdentity ha
  rw [hl] at e
  rw [e, ← oneIdentity_85, iffWithZeroCoeLeCoe, primrecSuccIdentity_3]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact absurd h (lt_irrefl _)
    · omega
  · intro h; right; exact ⟨rfl, by omega⟩

lemma valuationIffMaximalIdeal {a : Γ} (ha : a ≠ 0) (hl : logLeNatAbs a = 0) : a < 1 ↔ 0 < primrecSucc a := by
  have e := multiplicativeIdentity ha
  rw [hl] at e
  rw [← not_le, e, ← oneIdentity_85, iffWithZeroCoeLeCoe, primrecSuccIdentity_3]
  constructor
  · intro h; by_contra h'; exact h (Or.inr ⟨rfl, by omega⟩)
  · rintro h (h' | ⟨-, h'⟩)
    · exact absurd h' (lt_irrefl _)
    · omega

lemma xLtOne {a : Γ} (ha : a ≠ 0) (hl : logLeNatAbs a < 0) : a < 1 := by
  have e := multiplicativeIdentity ha
  rw [← not_le, e, ← oneIdentity_85, iffWithZeroCoeLeCoe]
  rintro (h | ⟨h, -⟩) <;> linarith

lemma valueNeg {a : Γ} (ha : a ≠ 0) (h : a < 1) (ho : primrecSucc a = 0) : logLeNatAbs a < 0 := by
  have e := multiplicativeIdentity ha
  rw [ho] at e
  rw [e, ← oneIdentity_85, ← not_le, iffWithZeroCoeLeCoe] at h
  by_contra h'
  push Not at h'
  rcases eq_or_lt_of_le h' with h'' | h''
  · exact h (Or.inr ⟨h'', le_refl _⟩)
  · exact h (Or.inl h'')

lemma dEqOne {a : Γ} (ha : a ≠ 0) (hl : logLeNatAbs a = 0) (ho : primrecSucc a = 0) : a = 1 := by
  rw [multiplicativeIdentity ha, hl, ho]; rfl

end pushNotInProof_20

namespace pushNotInProof_20
variable {K : Type} [Field K]

lemma algebraMapEqOne_2 {v : Valuation (RatFunc K) Γ} (hvImpl : PlaceImpl K v) {c : K} (hc : c ≠ 0) :
    v (algebraMap K (RatFunc K) c) = 1 :=
  dEqOne (v.ne_zero_iff.2 ((_root_.map_ne_zero _).2 hc)) (hvImpl.1 _) (hvImpl.2 c)

lemma algebraMapEqRatFunc {v : Valuation (RatFunc K) Γ} (hvImpl : PlaceImpl K v) {c : K} (hc : c ≠ 0) (n : ℕ) :
    v (algebraMap K[X] (RatFunc K) (C c * X ^ n)) = v RatFunc.X ^ n := by
  rw [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, map_mul, map_pow,
    ← RatFunc.algebraMap_eq_C, algebraMapEqOne_2 hvImpl hc, one_mul]

lemma algebraMapLeOne_38 {v : Valuation (RatFunc K) Γ} (hvImpl : PlaceImpl K v) (hX : v RatFunc.X ≤ 1) (p : K[X]) :
    v (algebraMap K[X] (RatFunc K) p) ≤ 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact v.map_add_le hp hq
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    by_cases hc : c = 0
    · simp [hc]
    · rw [algebraMapEqRatFunc hvImpl hc]; exact pow_le_one' hX n

lemma algebraMapEqOne_26 {v : Valuation (RatFunc K) Γ} (hvImpl : PlaceImpl K v) (hX : v RatFunc.X ≤ 1) {b : K}
    (hb : v (RatFunc.X - algebraMap K (RatFunc K) b) < 1) (p : K[X]) (hp : p.eval b ≠ 0) :
    v (algebraMap K[X] (RatFunc K) p) = 1 := by
  obtain ⟨s, hs⟩ := X_sub_C_dvd_sub_C_eval (a := b) (p := p)
  have e : p = C (p.eval b) + (X - C b) * s := by rw [← hs]; ring
  have h1 : v (algebraMap K[X] (RatFunc K) (C (p.eval b))) = 1 := by
    rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]; exact algebraMapEqOne_2 hvImpl hp
  have h2 : v (algebraMap K[X] (RatFunc K) ((X - C b) * s)) < 1 := by
    rw [map_mul, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
      ← RatFunc.algebraMap_eq_C, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (algebraMapLeOne_38 hvImpl hX s)) hb
  rw [e, map_add, Valuation.map_add_eq_of_lt_left v (by rwa [h1]), h1]

lemma sIdentity_4 [IsAlgClosed K] {v : Valuation (RatFunc K) Γ} (hvImpl : PlaceImpl K v)
    {p : K[X]} (hp : p ≠ 0) (h : v (algebraMap K[X] (RatFunc K) p) < 1) :
    ∃ b, p.eval b = 0 ∧ v (RatFunc.X - algebraMap K (RatFunc K) b) < 1 := by
  by_contra hNeInProof
  push Not at hNeInProof
  have hr := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (splits_iff_card_roots.mp (IsAlgClosed.splits p))
  refine (not_le.2 h) ?_
  rw [← hr, map_mul, map_mul, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C,
    algebraMapEqOne_2 hvImpl (leadingCoeff_ne_zero.2 hp), one_mul, map_multiset_prod, map_multiset_prod]
  apply Multiset.one_le_prod
  intro a ha
  simp only [Multiset.map_map, Multiset.mem_map, Function.comp] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]
  exact hNeInProof b ((mem_roots hp).1 hb)

lemma algebraMapLeRatFunc {v : Valuation (RatFunc K) Γ} (hvImpl : PlaceImpl K v) (hX : 1 ≤ v RatFunc.X) (p : K[X]) :
    v (algebraMap K[X] (RatFunc K) p) ≤ v RatFunc.X ^ p.natDegree := by
  conv_lhs => rw [as_sum_range_C_mul_X_pow p]
  rw [map_sum]
  apply v.map_sum_le
  intro i hi
  by_cases hc : p.coeff i = 0
  · simp [hc]
  · rw [algebraMapEqRatFunc hvImpl hc]
    exact pow_le_pow_right₀ hX (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

lemma algebraMapEqRatFunc_4 {v : Valuation (RatFunc K) Γ} (hvImpl : PlaceImpl K v) (hX : 1 < v RatFunc.X) {p : K[X]}
    (hp : p ≠ 0) : v (algebraMap K[X] (RatFunc K) p) = v RatFunc.X ^ p.natDegree := by
  conv_lhs => rw [← eraseLead_add_C_mul_X_pow p]
  have hm := algebraMapEqRatFunc hvImpl (leadingCoeff_ne_zero.2 hp) p.natDegree
  rw [map_add, Valuation.map_add_eq_of_lt_right v, hm]
  rw [hm]
  rcases eraseLead_natDegree_lt_or_eraseLead_eq_zero p with h | h
  · exact lt_of_le_of_lt (algebraMapLeRatFunc hvImpl hX.le _) (pow_lt_pow_right₀ hX h)
  · rw [h, map_zero, v.map_zero]
    exact pow_pos (lt_trans zero_lt_one hX) _

lemma primrecSuccEqNatDegree_4 {v : Valuation (RatFunc K) Γ} (hvImpl : PlaceImpl K v) (hX : 1 < v RatFunc.X) {p : K[X]}
    (hp : p ≠ 0) : primrecSucc (v (algebraMap K[X] (RatFunc K) p)) = p.natDegree * primrecSucc (v RatFunc.X) := by
  rw [algebraMapEqRatFunc_4 hvImpl hX hp, primrecSuccIdentity_2 (v.ne_zero_iff.2 RatFunc.X_ne_zero)]

variable (D : Derivation K (RatFunc K) (RatFunc K))

lemma algebraMapIdentity_105 (hD : D RatFunc.X = 1) (p : K[X]) :
    D (algebraMap K[X] (RatFunc K) p) = algebraMap K[X] (RatFunc K) (derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, derivative_add, map_add]
  | monomial n c =>
    have e1 : ∀ m (a : K), algebraMap K[X] (RatFunc K) (monomial m a) = a • RatFunc.X ^ m := by
      intro m a
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X, ← RatFunc.algebraMap_eq_C, Algebra.smul_def]
    rw [e1, D.map_smul, D.leibniz_pow, hD, derivative_monomial, e1]
    simp only [Algebra.smul_def, nsmul_eq_mul, map_mul, map_natCast, Algebra.algebraMap_self,
      RingHom.id_apply]
    try ring

lemma powEqMul_57 {a b : RatFunc K} (hb : b ≠ 0) : D (a / b) * b ^ 2 = b * D a - a * D b := by
  have h := D.leibniz (a / b) b
  rw [div_mul_cancel₀ a hb, smul_eq_mul, smul_eq_mul] at h
  rw [h]; field_simp; ring

lemma derivativeLeNatDegree_4 (p q : K[X]) (h : derivative p * q - p * derivative q ≠ 0) :
    (derivative p * q - p * derivative q).natDegree + 1 ≤ p.natDegree + q.natDegree := by
  have hA : derivative p * q = 0 ∨
      (derivative p * q).natDegree + 1 ≤ p.natDegree + q.natDegree := by
    by_cases hp : p.natDegree = 0
    · left; rw [derivative_of_natDegree_zero hp, zero_mul]
    · right
      have := natDegree_derivative_lt hp
      have := natDegree_mul_le (p := derivative p) (q := q)
      omega
  have hB : p * derivative q = 0 ∨
      (p * derivative q).natDegree + 1 ≤ p.natDegree + q.natDegree := by
    by_cases hq : q.natDegree = 0
    · left; rw [derivative_of_natDegree_zero hq, mul_zero]
    · right
      have := natDegree_derivative_lt hq
      have := natDegree_mul_le (p := p) (q := derivative q)
      omega
  have hs := natDegree_sub_le (derivative p * q) (p * derivative q)
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · exact absurd (by rw [hA, hB, sub_zero]) h
  · rw [hA, zero_sub, natDegree_neg]
    rw [hA, zero_sub] at h
    exact hB
  · rw [hB, sub_zero]; rw [hB, sub_zero] at h; omega
  · have := max_le_iff.2 ⟨Nat.le_of_succ_le hA, Nat.le_of_succ_le hB⟩
    omega

end pushNotInProof_20

namespace pushNotInProof_20
variable {K : Type} [Field K] (D : Derivation K (RatFunc K) (RatFunc K))

lemma primrecSuccBound_18 (hD : D RatFunc.X = 1) {v : Valuation (RatFunc K) Γ} (hvImpl : PlaceImpl K v)
    (hX : 1 < v RatFunc.X) (g : RatFunc K) (hg : D g ≠ 0) :
    (0 ≤ primrecSucc (v g) → 2 * -primrecSucc (v RatFunc.X) ≤ primrecSucc (v (D g))) ∧
      -primrecSucc (v RatFunc.X) ≤ primrecSucc (v (D g)) - primrecSucc (v g) := by
  have hClosedBallMembership : v RatFunc.X ≠ 0 := v.ne_zero_iff.2 RatFunc.X_ne_zero
  have ho : primrecSucc (v RatFunc.X) < 0 := by
    have := mt (maximalIdealIff_4 hClosedBallMembership (hvImpl.1 _)).2 (not_le.2 hX); omega
  have hinj := RatFunc.algebraMap_injective K
  obtain ⟨p, q, hq, rfl⟩ : ∃ p q : K[X], q ≠ 0 ∧
      g = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q :=
    ⟨g.num, g.denom, g.denom_ne_zero, g.num_div_denom.symm⟩
  have realInProof_31 : algebraMap K[X] (RatFunc K) q ≠ 0 := (map_ne_zero_iff _ hinj).2 hq
  have hCastSuccIdentity := powEqMul_57 D (a := algebraMap K[X] (RatFunc K) p) realInProof_31
  rw [algebraMapIdentity_105 D hD, algebraMapIdentity_105 D hD, ← map_mul, ← map_mul, ← map_sub] at hCastSuccIdentity
  set r := q * derivative p - p * derivative q with hr
  have hr0 : r ≠ 0 := by
    intro h0; rw [h0, map_zero] at hCastSuccIdentity
    exact hg ((mul_eq_zero.1 hCastSuccIdentity).resolve_right (pow_ne_zero _ realInProof_31))
  have hp : p ≠ 0 := by rintro rfl; simp at hg
  have hAlgebraMapDistinct_14 : v (D (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q)) ≠ 0 :=
    v.ne_zero_iff.2 hg
  have polynomialAeval_26 : v (algebraMap K[X] (RatFunc K) q) ≠ 0 := v.ne_zero_iff.2 realInProof_31
  have e1 := congrArg (fun z => primrecSucc (v z)) hCastSuccIdentity
  simp only [map_mul, map_pow] at e1
  rw [primrecSuccIdentity hAlgebraMapDistinct_14 (pow_ne_zero _ polynomialAeval_26), primrecSuccIdentity_2 polynomialAeval_26, primrecSuccEqNatDegree_4 hvImpl hX hq, primrecSuccEqNatDegree_4 hvImpl hX hr0] at e1
  have hValuationIdentity_4 : v (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) ≠ 0 :=
    v.ne_zero_iff.2 (div_ne_zero ((map_ne_zero_iff _ hinj).2 hp) realInProof_31)
  have e2 : primrecSucc (v (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q)) +
      primrecSucc (v (algebraMap K[X] (RatFunc K) q)) = primrecSucc (v (algebraMap K[X] (RatFunc K) p)) := by
    rw [← primrecSuccIdentity hValuationIdentity_4 polynomialAeval_26, ← map_mul, div_mul_cancel₀ _ realInProof_31]
  rw [primrecSuccEqNatDegree_4 hvImpl hX hq, primrecSuccEqNatDegree_4 hvImpl hX hp] at e2
  have hw : r = derivative p * q - p * derivative q := by rw [hr]; ring
  have hdr := derivativeLeNatDegree_4 p q (hw ▸ hr0)
  rw [← hw] at hdr
  set o := primrecSucc (v RatFunc.X)
  constructor
  · intro hg0
    have hpq : p.natDegree ≤ q.natDegree := by
      by_contra h; push Not at h
      have : (0 : ℤ) < (p.natDegree - q.natDegree : ℤ) := by omega
      nlinarith
    have key : r.natDegree + 2 ≤ 2 * q.natDegree := by
      rcases lt_or_eq_of_le hpq with hlt | heq
      · omega
      · set c := p.leadingCoeff / q.leadingCoeff
        have hlq : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hq
        have hc : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.2 hp) hlq
        set p1 := p - C c * q
        have hw1 : r = derivative p1 * q - p1 * derivative q := by
          rw [hr]; simp only [p1, derivative_sub, derivative_C_mul]; ring
        have hp1 : p1 ≠ 0 := by intro h0; rw [h0] at hw1; simp at hw1; exact hr0 hw1
        have hdegImpl : p.degree = (C c * q).degree := by
          rw [degree_C_mul hc, degree_eq_natDegree hp, degree_eq_natDegree hq, heq]
        have hlc : p.leadingCoeff = (C c * q).leadingCoeff := by
          rw [leadingCoeff_mul, leadingCoeff_C, div_mul_cancel₀ _ hlq]
        have h1 := natDegree_lt_natDegree hp1 (degree_sub_lt_left hdegImpl hp hlc)
        have h2 := derivativeLeNatDegree_4 p1 q (hw1 ▸ hr0)
        rw [← hw1] at h2
        omega
    have h3 : (0 : ℤ) ≤ 2 * q.natDegree - r.natDegree - 2 := by omega
    push_cast at e1
    nlinarith [mul_nonneg h3 (neg_nonneg.2 ho.le)]
  · have h3 : (0 : ℤ) ≤ p.natDegree + q.natDegree - r.natDegree - 1 := by omega
    push_cast at e1
    nlinarith [mul_nonneg h3 (neg_nonneg.2 ho.le)]

lemma atTopAlgebraMap [IsAlgClosed K] [CharZero K] (hD : D RatFunc.X = 1) (u : Fin 4 → K[X])
    (hNeInProof : ∀ i, u i ≠ 0) (hcop : ∀ π, Irreducible π → ∃ i, ¬ π ∣ u i) {i0 : Fin 4}
    (hd : 0 < (u i0).natDegree) :
    ∃ i j, D (algebraMap K[X] (RatFunc K) (u i) / algebraMap K[X] (RatFunc K) (u j)) ≠ 0 := by
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_root (u i0)
    (by rw [degree_eq_natDegree (hNeInProof i0)]; exact_mod_cast hd.ne')
  obtain ⟨j, hj⟩ := hcop _ (irreducible_X_sub_C b)
  have hjb : (u j).eval b ≠ 0 := fun h => hj (dvd_iff_isRoot.2 h)
  refine ⟨i0, j, fun h0 => ?_⟩
  have hinj := RatFunc.algebraMap_injective K
  have hPj : algebraMap K[X] (RatFunc K) (u j) ≠ 0 := (map_ne_zero_iff _ hinj).2 (hNeInProof j)
  have e := powEqMul_57 D (a := algebraMap K[X] (RatFunc K) (u i0)) hPj
  rw [h0, zero_mul, algebraMapIdentity_105 D hD, algebraMapIdentity_105 D hD, ← map_mul, ← map_mul, ← map_sub, eq_comm,
    map_eq_zero_iff _ hinj] at e
  have hk := (rootMultiplicity_pos (hNeInProof i0)).2 hb
  obtain ⟨s, hs, hsdImpl⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd (u i0) (hNeInProof i0) b
  generalize rootMultiplicity b (u i0) = k at hs hk
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [hs, derivative_mul, derivative_X_sub_C_pow, Nat.add_sub_cancel] at e
  have e4 : (X - C b) ^ k' * (u j * (C ((k' + 1 : ℕ) : K) * s + (X - C b) * derivative s) -
      (X - C b) * s * derivative (u j)) = 0 := by
    rw [← e]; ring
  rcases mul_eq_zero.1 e4 with h | h
  · exact pow_ne_zero _ (X_sub_C_ne_zero b) h
  · have := congrArg (eval b) h
    simp only [eval_sub, eval_mul, eval_add, eval_C, eval_X, sub_self, zero_mul, add_zero,
      sub_zero, eval_zero] at this
    have hsbImpl : s.eval b ≠ 0 := fun h' => hsdImpl (dvd_iff_isRoot.2 h')
    have hk1Impl : ((k' + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 k'.succ_ne_zero
    exact mul_ne_zero hjb (mul_ne_zero hk1Impl hsbImpl) this

end pushNotInProof_20

namespace pushNotInProof_20

lemma univImage_7 {F : Type} [Field F] (N : ℕ) (L : List F) : (univImage N L).Finite := by
  refine ((Set.Finite.pi (t := fun _ : Fin L.length => Set.Icc (-(N : ℤ)) N)
    (fun _ => Set.finite_Icc _ _)).image (fun e => ∏ i, L.get i ^ e i)).subset ?_
  rintro g ⟨e, he, rfl⟩
  exact ⟨e, fun i _ => abs_le.mp (he i), rfl⟩

lemma evalDistinctEqComapSubmodule {K F : Type} [Field K] [Field F] [Algebra K F] {p : ℕ} {D : Derivation K F F}
    {base : Set F} {T : (F → F) → Set F} (C : FourTermSeventhPowers.Complex p K F D base T) (L : C.V → ℝ)
    (s : (Σ x, (C.S x).Dir) → ℤ)
    (h1 : ∀ x, ∃ f : (C.S x).Dir → ℤ, f.support.Finite ∧ (∀ d, s ⟨x, d⟩ ≤ f d) ∧ ∑ᶠ d, f d ≤ 0)
    (h2 : ∀ e e', C.Edge e e' → ∃ len : ℝ, 0 < len ∧ L e'.1 = L e.1 - len * s e)
    (h3 : ∀ x d, (¬ ∃ e', C.Edge ⟨x, d⟩ e') → 0 ≤ s ⟨x, d⟩)
    (d0 : (C.S C.root).Dir) (h4 : 0 < s ⟨C.root, d0⟩) : False := by
  have := C.finite
  have : Nonempty C.V := ⟨C.root⟩
  obtain ⟨x0, hx0⟩ := Finite.exists_max L
  have key : ∀ x, L x = L x0 → ∀ d, s ⟨x, d⟩ = 0 := by
    intro x hx d
    have hnn : ∀ d, 0 ≤ s ⟨x, d⟩ := by
      intro d
      by_cases he : ∃ e', C.Edge ⟨x, d⟩ e'
      · obtain ⟨e', heImpl⟩ := he
        obtain ⟨len, hlen, hL⟩ := h2 _ _ heImpl
        have hle := hx0 e'.1
        by_contra hneg
        push Not at hneg
        have hs : (s ⟨x, d⟩ : ℝ) < 0 := by exact_mod_cast hneg
        have : L e'.1 > L x0 := by rw [hL, ← hx]; nlinarith
        linarith
      · exact h3 x d he
    obtain ⟨f, hfin, hsfImpl, hsum⟩ := h1 x
    have rEqZero : ∀ d, 0 ≤ f d := fun d => (hnn d).trans (hsfImpl d)
    have := single_le_finsum d hfin rEqZero
    have := hnn d
    have := hsfImpl d
    omega
  have step : ∀ a c, (∃ d d', C.Edge ⟨a, d⟩ ⟨c, d'⟩) → L c = L x0 → L a = L x0 := by
    rintro a c ⟨d, d', he⟩ hc
    obtain ⟨len, -, hL⟩ := h2 _ _ (C.symm _ _ he)
    rw [hL]
    simp only [key c hc d', Int.cast_zero, mul_zero, sub_zero]
    exact hc
  have hallImpl : ∀ a, Relation.ReflTransGen (fun y z => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) a x0 →
      L a = L x0 := by
    intro a h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head hac _ ih => exact step _ _ hac ih
  exact absurd (key _ (hallImpl _ (C.conn x0)) d0) h4.ne'

end pushNotInProof_20

namespace pushNotInProof_20
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]

lemma primrecSuccNonneg_7 (D : Derivation K (RatFunc K) (RatFunc K)) (hD : D RatFunc.X = 1)
    (schemeInProof_22 : SubmonoidEndPlaceCondition) (u : Fin 4 → K[X]) (m : K[X]) (d r : ℕ)
    (aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D (fun i => algebraMap K[X] (RatFunc K) (u i)))
    (hNeInProof : ∀ i, u i ≠ 0) (hcop : ∀ π, Irreducible π → ∃ i, ¬ π ∣ u i)
    (hdegImpl : ∃ i, (u i).natDegree = d)
    (coeffInProof_54 : ∀ i, (u i).natDegree = d ∨ ((u i).natDegree < d ∧ (u i).natDegree + 7 ≤ d + r))
    (hm : m ≠ 0) (hdivImpl : ∀ i π, Irreducible π → π ∣ u i → π ^ 7 ∣ u i * m)
    (hlt : m.natDegree + r < 14)
    (w : Valuation (RatFunc K) Γ) (δ : RatFunc K → RatFunc K) (v : Valuation (RatFunc K) Γ)
    (n : ℤ) (hn : 0 ≤ n) (hvImpl : PlaceImpl K v)
    (hDv : ∀ g, D g ≠ 0 → (0 ≤ primrecSucc (v g) → n ≤ primrecSucc (v (D g))) ∧ n - 1 ≤ primrecSucc (v (D g)) - primrecSucc (v g))
    (hδ : ∀ g, v (δ g) ≤ v g)
    (hT : ∀ g ∈ Arithmetic.LevelSeven.algebraMapIff D δ (fun i => algebraMap K[X] (RatFunc K) (u i)) ∪
      {algebraMap K[X] (RatFunc K) m}, primrecSucc (w g) = primrecSucc (v g) ∧ (w g ≤ 1 → v g ≤ 1)) :
    0 ≤ primrecSucc (Arithmetic.LevelSeven.dEqAdd D w δ (fun i => algebraMap K[X] (RatFunc K) (u i))) +
        14 * primrecSucc (w (algebraMap K[X] (RatFunc K) m)) ∧
      (primrecSucc (v RatFunc.X) < 0 →
        0 < primrecSucc (Arithmetic.LevelSeven.dEqAdd D w δ (fun i => algebraMap K[X] (RatFunc K) (u i))) +
          14 * primrecSucc (w (algebraMap K[X] (RatFunc K) m))) := by
  set U : Fin 4 → RatFunc K := fun i => algebraMap K[X] (RatFunc K) (u i) with hU
  set M := algebraMap K[X] (RatFunc K) m with hM
  have hinj := RatFunc.algebraMap_injective K
  have tendstoFilter_6 : ∀ g ∈ Arithmetic.LevelSeven.algebraMapIff D δ U, primrecSucc (w g) = primrecSucc (v g) ∧ (w g ≤ 1 → v g ≤ 1) :=
    fun g hg => hT g (Or.inl hg)
  rw [(hT M (Or.inr rfl)).1]
  have hClosedBallMembership : v RatFunc.X ≠ 0 := v.ne_zero_iff.2 RatFunc.X_ne_zero
  have hvU : ∀ i, v (U i) ≠ 0 := fun i => v.ne_zero_iff.2 ((map_ne_zero_iff _ hinj).2 (hNeInProof i))
  have hExpIdentity_5 : v M ≠ 0 := v.ne_zero_iff.2 ((map_ne_zero_iff _ hinj).2 hm)
  by_cases hX : primrecSucc (v RatFunc.X) < 0
  ·
    have hX1 : 1 < v RatFunc.X := by
      rw [← not_le, maximalIdealIff_4 hClosedBallMembership (hvImpl.1 _)]; omega
    set k := -primrecSucc (v RatFunc.X) with hk
    have hk0Impl : 0 < k := by omega
    obtain ⟨i0, hi0Impl⟩ := hdegImpl
    have hnA : maxCoordinateValuation v U = v RatFunc.X ^ d := by
      apply le_antisymm
      · apply Finset.sup_le
        intro i _
        simp only [hU]
        rw [algebraMapEqRatFunc_4 hvImpl hX1 (hNeInProof i)]
        apply pow_le_pow_right₀ hX1.le
        rcases coeffInProof_54 i with h | h <;> omega
      · rw [← hi0Impl, ← algebraMapEqRatFunc_4 hvImpl hX1 (hNeInProof i0)]
        exact Finset.le_sup (f := fun i => v (U i)) (Finset.mem_univ i0)
    set t : ℤ := max (7 - (r : ℤ)) 0 with ht
    have hordImpl : ∀ i, valuationIdentity v U i = 0 ∨ k * t ≤ valuationIdentity v U i := by
      intro i
      have e : valuationIdentity v U i = k * (d - (u i).natDegree) := by
        simp only [valuationIdentity]
        rw [hnA, primrecSuccIdentity_2 hClosedBallMembership, show U i = algebraMap K[X] (RatFunc K) (u i) from rfl,
          primrecSuccEqNatDegree_4 hvImpl hX1 (hNeInProof i), hk]
        ring
      rw [e]
      rcases coeffInProof_54 i with h | h
      · left; rw [h]; ring
      · right; apply mul_le_mul_of_nonneg_left _ hk0Impl.le
        omega
    have hE := schemeInProof_22 K (RatFunc K) D U aevalElim_16 w δ v (2 * k) k (k * t) hvImpl hk0Impl.le
      (mul_nonneg hk0Impl.le (le_max_right _ _)) (fun g hg => by
        obtain ⟨a1, a2⟩ := primrecSuccBound_18 D hD hvImpl hX1 g hg
        exact ⟨fun h => by have := a1 h; omega, by omega⟩) hδ hordImpl tendstoFilter_6
    have h7 : 0 ≤ 7 - t := by omega
    rw [max_eq_left (by nlinarith)] at hE
    have hmo : primrecSucc (v M) = -(k * m.natDegree) := by
      rw [hM, primrecSuccEqNatDegree_4 hvImpl hX1 hm, hk]; ring
    rw [hmo]
    have h13 : 7 - t + m.natDegree ≤ 13 := by omega
    have := mul_le_mul_of_nonneg_left h13 hk0Impl.le
    refine ⟨by nlinarith, fun _ => by nlinarith⟩
  ·
    push Not at hX
    have hX1 : v RatFunc.X ≤ 1 := (maximalIdealIff_4 hClosedBallMembership (hvImpl.1 _)).2 hX
    have hpos : ∀ p : K[X], p ≠ 0 → 0 ≤ primrecSucc (v (algebraMap K[X] (RatFunc K) p)) := fun p hp =>
      (maximalIdealIff_4 (v.ne_zero_iff.2 ((map_ne_zero_iff _ hinj).2 hp)) (hvImpl.1 _)).1
        (algebraMapLeOne_38 hvImpl hX1 p)
    have hunit : ∃ j, v (U j) = 1 := by
      by_cases h : ∃ i, v (U i) < 1
      · obtain ⟨i, hi⟩ := h
        obtain ⟨b, -, hb⟩ := sIdentity_4 hvImpl (hNeInProof i) hi
        obtain ⟨j, hj⟩ := hcop _ (irreducible_X_sub_C b)
        exact ⟨j, algebraMapEqOne_26 hvImpl hX1 hb _ (fun h => hj (dvd_iff_isRoot.2 h))⟩
      · push Not at h
        exact ⟨0, le_antisymm (algebraMapLeOne_38 hvImpl hX1 _) (h 0)⟩
    obtain ⟨j, hj⟩ := hunit
    have hnA : maxCoordinateValuation v U = 1 :=
      le_antisymm (Finset.sup_le fun i _ => algebraMapLeOne_38 hvImpl hX1 _)
        (hj ▸ Finset.le_sup (f := fun i => v (U i)) (Finset.mem_univ j))
    set μ := primrecSucc (v M) with hμ
    have hμ0 : 0 ≤ μ := hpos m hm
    have hordImpl : ∀ i, valuationIdentity v U i = 0 ∨ max (7 - μ) 0 ≤ valuationIdentity v U i := by
      intro i
      have e : valuationIdentity v U i = primrecSucc (v (U i)) := by simp only [valuationIdentity, hnA, normRightCongrRight, sub_zero]
      rw [e]
      have h0 := hpos (u i) (hNeInProof i)
      rcases eq_or_lt_of_le h0 with h | h
      · left; exact h.symm
      · right
        have hlt1 : v (U i) < 1 := (valuationIffMaximalIdeal (hvU i) (hvImpl.1 _)).2 h
        obtain ⟨b, hb0Impl, hb⟩ := sIdentity_4 hvImpl (hNeInProof i) hlt1
        obtain ⟨s, hs⟩ := hdivImpl i _ (irreducible_X_sub_C b) (dvd_iff_isRoot.2 hb0Impl)
        have hs0 : s ≠ 0 := by rintro rfl; simp [hNeInProof i, hm] at hs
        have eqnsInProof_3 : RatFunc.X - algebraMap K (RatFunc K) b =
            algebraMap K[X] (RatFunc K) (X - C b) := by
          rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
        have hb1 : v (RatFunc.X - algebraMap K (RatFunc K) b) ≠ 0 :=
          v.ne_zero_iff.2 (by rw [eqnsInProof_3]; exact (map_ne_zero_iff _ hinj).2 (X_sub_C_ne_zero b))
        have hbo := (valuationIffMaximalIdeal hb1 (hvImpl.1 _)).1 hb
        have e2 := congrArg (fun z => primrecSucc (v (algebraMap K[X] (RatFunc K) z))) hs
        simp only [map_mul, map_pow, ← eqnsInProof_3] at e2
        rw [primrecSuccIdentity (hvU i) hExpIdentity_5, primrecSuccIdentity (pow_ne_zero _ hb1) (v.ne_zero_iff.2
          ((map_ne_zero_iff _ hinj).2 hs0)), primrecSuccIdentity_2 hb1] at e2
        have := hpos s hs0
        push_cast at e2
        have e3Impl : primrecSucc (v (U i)) + μ = 7 * primrecSucc (v (RatFunc.X - algebraMap K (RatFunc K) b)) +
          primrecSucc (v (algebraMap K[X] (RatFunc K) s)) := e2
        have h' : 0 < primrecSucc (v (U i)) := h
        omega
    have hE := schemeInProof_22 K (RatFunc K) D U aevalElim_16 w δ v n 1 (max (7 - μ) 0) hvImpl zero_le_one
      (le_max_right _ _) (fun g hg => by simpa using hDv g hg) hδ hordImpl tendstoFilter_6
    exact ⟨by omega, fun h => absurd h (not_lt.2 hX)⟩

end pushNotInProof_20

theorem pushNotInProof_20 : AbcStatementRelativeInequalityAt := by
  intro isWeightedHomogeneous_33 hSqImpl hG
  obtain ⟨⟨⟨argumentInProof_42, -, -, -⟩, -, symplecticGroupInProof_19, -, -, -⟩, -, -, -, -, hRatFunc_14, htargetInProof_2, schemeInProof_22, -, formHeightInProof_16⟩ :=
    hG
  intro u m d r hsum hNeInProof hoff hcop hd hdegImpl coeffInProof_54 hm hdivImpl
  by_contra hlt
  push Not at hlt
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨D, hDX, hC⟩ := isWeightedHomogeneous_33 2
  have hinj := RatFunc.algebraMap_injective (PadicAlgCl 2)
  set U : Fin 4 → RatFunc (PadicAlgCl 2) :=
    fun i => algebraMap (PadicAlgCl 2)[X] (RatFunc (PadicAlgCl 2)) (u i) with hU
  set M := algebraMap (PadicAlgCl 2)[X] (RatFunc (PadicAlgCl 2)) m with hM
  have aevalElim_16 : Arithmetic.LevelSeven.SubMatrixRelEqCases D U := by
    refine ⟨?_, fun i => (map_ne_zero_iff _ hinj).2 (hNeInProof i), fun i j hij => ?_, ?_⟩
    · simp only [hU]; rw [← map_sum, hsum, map_zero]
    · simp only [hU]; rw [← map_add]; exact (map_ne_zero_iff _ hinj).2 (hoff i j hij)
    · obtain ⟨i0, hi0Impl⟩ := hdegImpl
      exact pushNotInProof_20.atTopAlgebraMap D hDX u hNeInProof hcop (i0 := i0) (hi0Impl ▸ hd)
  set B : Set (RatFunc (PadicAlgCl 2)) := Arithmetic.LevelSeven.algebraMapIdentity U ∪ {M} with hB
  set T : (RatFunc (PadicAlgCl 2) → RatFunc (PadicAlgCl 2)) → Set (RatFunc (PadicAlgCl 2)) :=
    fun δ => Arithmetic.LevelSeven.algebraMapIff D δ U ∪ {M} with hT
  have hBf : B.Finite := by
    refine Set.Finite.union (((Set.finite_range U).union (Set.finite_range
      (fun ijImpl : Fin 4 × Fin 4 => U ijImpl.1 + U ijImpl.2))).subset ?_) (Set.finite_singleton _)
    rintro g (⟨i, rfl⟩ | ⟨i, j, rfl⟩)
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨(i, j), rfl⟩
  have supportInProof_11 : ∀ δ, (T δ).Finite := fun δ =>
    (pushNotInProof_20.univImage_7 _ _).union (Set.finite_singleton _)
  obtain ⟨C, ⟨hdisc⟩⟩ := hC B T hBf supportInProof_11
  have h2 : ∀ x, (C.S x).finsuppStrictBound 2 < 1 := fun x => by simpa using (C.S x).small
  have h2InProof_3 : ∀ x ddImpl, (C.S x).w ddImpl 2 < 1 := by
    intro x ddImpl
    have h0 : (C.S x).finsuppStrictBound 2 ≠ 0 := ((C.S x).finsuppStrictBound).ne_zero_iff.2 two_ne_zero
    have hd0Impl : (C.S x).w ddImpl 2 ≠ 0 := ((C.S x).w ddImpl).ne_zero_iff.2 two_ne_zero
    exact pushNotInProof_20.xLtOne hd0Impl
      (by rw [(C.S x).size ddImpl 2]; exact pushNotInProof_20.valueNeg h0 (h2 x) ((C.S x).hPrimrecSuccEqZero 2))
  have hstar : ∀ x, ∃ q0 : RatFunc (PadicAlgCl 2) → RatFunc (PadicAlgCl 2),
      ∃ q : (C.S x).Dir → RatFunc (PadicAlgCl 2) → RatFunc (PadicAlgCl 2),
      (∃ t, FieldCharZeroCharZeroQuotData (C.S x) t) ∧ BoundMaxOfFnData (C.S x).finsuppStrictBound (C.S x).δ0 q0 ∧
        ∀ ddImpl, BoundMaxOfFnData ((C.S x).w ddImpl) ((C.S x).δ ddImpl) (q ddImpl) := by
    intro x
    obtain ⟨⟨t, ht⟩, hdir⟩ := hSqImpl (PadicAlgCl 2) D (C.S x) hDX (hdisc.mvPolynomialDistinct x)
    obtain ⟨q0, hq0Impl⟩ := argumentInProof_42 (PadicAlgCl 2) _ D U aevalElim_16 _ _ t (h2 x) (C.S x).subgroupEquivIdentity ht.1
    have hq : ∀ ddImpl, ∃ q, BoundMaxOfFnData ((C.S x).w ddImpl) ((C.S x).δ ddImpl) q := fun ddImpl => by
      obtain ⟨t', ht'⟩ := hdir ddImpl
      exact argumentInProof_42 (PadicAlgCl 2) _ D U aevalElim_16 _ _ t' (h2InProof_3 x ddImpl) ((C.S x).ap ddImpl) ht'
    choose q hq using hq
    exact ⟨q0, q, ⟨t, ht⟩, hq0Impl, hq⟩
  choose q0 q hstar_3 hq0Impl hq using hstar
  have hcont := fun x =>
    symplecticGroupInProof_19 (PadicAlgCl 2) _ D U aevalElim_16 (C.S x) (q0 x) (q x) (hstar_3 x) (hq0Impl x) (hq x)
  let s : (Σ x, (C.S x).Dir) → ℤ := fun e =>
    primrecSucc (Arithmetic.LevelSeven.dEqAdd D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) U) + 14 * primrecSucc ((C.S e.1).w e.2 M)
  let L : C.V → ℝ := fun x =>
    logLeNatAbs (Arithmetic.LevelSeven.dEqAdd D (C.S x).finsuppStrictBound (C.S x).δ0 U) + 14 * logLeNatAbs ((C.S x).finsuppStrictBound M)
  have hL : ∀ x ddImpl, L x = logLeNatAbs (Arithmetic.LevelSeven.dEqAdd D ((C.S x).w ddImpl) ((C.S x).δ ddImpl) U) +
      14 * logLeNatAbs ((C.S x).w ddImpl M) := by
    intro x ddImpl; simp only [L]; rw [hcont x ddImpl, (C.S x).size ddImpl M]
  have shrinkInProof : ∀ x ddImpl (n : ℤ), 0 ≤ n → (C.S x).AddSubgroupRealCondition (T ((C.S x).δ ddImpl)) n ddImpl →
      0 ≤ s ⟨x, ddImpl⟩ ∧ (n = 2 → 0 < s ⟨x, ddImpl⟩) := by
    rintro x ddImpl n hn ⟨v, hlg, hc, hDv, hδ, hTvImpl⟩
    have hb := pushNotInProof_20.primrecSuccNonneg_7 D hDX schemeInProof_22 u m d r aevalElim_16 hNeInProof hcop hdegImpl coeffInProof_54 hm hdivImpl hlt
      ((C.S x).w ddImpl) ((C.S x).δ ddImpl) v n hn ⟨hlg, hc⟩ hDv hδ hTvImpl
    refine ⟨hb.1, fun hn2 => hb.2 ?_⟩
    by_contra hX
    push Not at hX
    have := (hDv RatFunc.X (by rw [hDX]; exact one_ne_zero)).1 hX
    rw [hDX, map_one, pushNotInProof_20.normRightCongrRight, hn2] at this
    omega
  have h1 : ∀ x, ∃ f : (C.S x).Dir → ℤ, f.support.Finite ∧ (∀ ddImpl, s ⟨x, ddImpl⟩ ≤ f ddImpl) ∧
      ∑ᶠ ddImpl, f ddImpl ≤ 0 := by
    intro x
    obtain ⟨f, hf, hsfImpl, hsum'⟩ :=
      hRatFunc_14 (PadicAlgCl 2) _ D U aevalElim_16 (C.S x) (q0 x) (q x) (hstar_3 x) (hq0Impl x) (hq x)
    have hfin := (C.S x).fin M
    have hsupp : (Function.support fun ddImpl => 14 * primrecSucc ((C.S x).w ddImpl M)).Finite :=
      hfin.subset (fun ddImpl hdd => by
        simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hdd; exact hdd.2)
    refine ⟨fun ddImpl => f ddImpl + 14 * primrecSucc ((C.S x).w ddImpl M), ?_, fun ddImpl => ?_, ?_⟩
    · refine (hf.union hsupp).subset ?_
      intro ddImpl hdd
      by_contra hn
      simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hn
      simp [hn.1, hn.2] at hdd
    · have := hsfImpl ddImpl
      simp only [valuationIdentity_5] at this
      simp only [s]
      omega
    · rw [finsum_add_distrib hf hsupp, ← mul_finsum (fun ddImpl => primrecSucc ((C.S x).w ddImpl M)) 14,
        (C.S x).sum M]
      simpa using hsum'
  have h2' : ∀ e e', C.Edge e e' → ∃ len : ℝ, 0 < len ∧ L e'.1 = L e.1 - len * s e := by
    intro e e' he
    obtain ⟨hδ, len, hlen, hg⟩ := C.edge e e' he
    obtain ⟨g, hgT, hEvalGt, hPadicAlgCl_33⟩ := (formHeightInProof_16 (PadicAlgCl 2) _ D U aevalElim_16 ((C.S e.1).w e.2)
      ((C.S e'.1).w e'.2) ((C.S e.1).δ e.2) (q e.1 e.2)).1
      (fun g hg' => (hg g (Or.inl hg')).2.2)
    obtain ⟨-, l1, -⟩ := hg g (Or.inl hgT)
    obtain ⟨-, l2Impl, -⟩ := hg M (Or.inr rfl)
    refine ⟨len, hlen, ?_⟩
    simp only [s]
    rw [hL e'.1 e'.2, hL e.1 e.2, ← hδ, hPadicAlgCl_33, hEvalGt, l1, l2Impl]
    push_cast
    ring
  have h3 : ∀ x ddImpl, (¬ ∃ e', C.Edge ⟨x, ddImpl⟩ e') → 0 ≤ s ⟨x, ddImpl⟩ := by
    intro x ddImpl hne'
    rcases C.kinds x ddImpl with he | hfr | ⟨n, hn, residueEqZero_2⟩
    · exact absurd he hne'
    · have h0 := (htargetInProof_2 (PadicAlgCl 2) _ D U aevalElim_16 (C.S x) (q0 x) (q x) (hstar_3 x) (hq0Impl x) (hq x)
        ddImpl B Set.subset_union_left).1 hfr
      obtain ⟨R, hR, hR2Impl⟩ := hfr
      have naturalInProof_41 := hR M (Or.inr rfl)
      have a1 := (hR2Impl M naturalInProof_41.1).2.2
      have a2 := (hR2Impl _ naturalInProof_41.2).2.2
      have hM0Impl : (C.S x).w ddImpl M ≠ 0 :=
        ((C.S x).w ddImpl).ne_zero_iff.2 ((map_ne_zero_iff _ hinj).2 hm)
      rw [map_inv₀, pushNotInProof_20.primrecSuccIdentity_4 hM0Impl] at a2
      simp only [valuationIdentity_5] at h0
      simp only [s]
      omega
    · exact (shrinkInProof x ddImpl n hn residueEqZero_2).1
  exact pushNotInProof_20.evalDistinctEqComapSubmodule C L s h1 h2' h3 (hdisc.up C.root)
    ((shrinkInProof _ _ 2 (by norm_num) hdisc.top).2 rfl)

end Arithmetic.LevelSeven
