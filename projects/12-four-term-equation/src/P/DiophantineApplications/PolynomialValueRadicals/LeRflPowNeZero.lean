import P.DiophantineApplications.PolynomialValueRadicals.Count

noncomputable section

namespace Arithmetic.LevelSeven.Field

open Classical MvPolynomial Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven.ExplicitInequalitiesImpl IntermediateField NumberField Height Module
open IsDedekindDomain TwoAdicEighthPowers

namespace mvPolynomialEqTotalDegree

theorem xLeWithZero_3 (x : WithZero (Multiplicative ℤ)) (hx : x < 1) :
    x ≤ WithZero.exp (-1 : ℤ) := by
  by_cases h : x = 0
  · rw [h]; exact zero_le
  rw [← WithZero.exp_log h] at hx ⊢
  rw [WithZero.exp_lt_one_iff] at hx
  rw [WithZero.exp_le_exp]
  omega

theorem xLeWithZero_2 (x : WithZero (Multiplicative ℤ)) (a m : ℕ) (ha : 0 < a)
    (hm : m * a ≤ 6 + a) (hx : x ^ a ≤ WithZero.exp (-7 : ℤ)) :
    x ≤ WithZero.exp (-(m : ℤ)) := by
  by_cases h : x = 0
  · rw [h]; exact zero_le
  rw [← WithZero.exp_log h, ← WithZero.exp_nsmul, WithZero.exp_le_exp, nsmul_eq_mul] at hx
  rw [← WithZero.exp_log h, WithZero.exp_le_exp]
  have hm' : (m : ℤ) * a ≤ 6 + a := by exact_mod_cast hm
  have ha' : (0 : ℤ) < a := by exact_mod_cast ha
  by_contra hc
  push Not at hc
  nlinarith

theorem withZeroIdentity_11 (m k : ℕ) :
    WithZero.exp (-(m : ℤ)) ^ k = WithZero.exp (-((m * k : ℕ) : ℤ)) := by
  rw [← WithZero.exp_nsmul]
  congr 1
  push_cast
  rw [nsmul_eq_mul]
  ring

theorem finInfIdentity_7 (n : ℕ) (a : Fin 7) : finInf a * (boundRangeBound_2 n / finInf a) = boundRangeBound_2 n := by
  apply Nat.mul_div_cancel'
  have h : finInf a ∣ 84 := by fin_cases a <;> decide
  exact dvd_mul_of_dvd_left h _

theorem oneBound_277 {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ)))
    (x φ : K) (hφ : φ ≠ 0) (hx : v x ≤ v φ) : v (x / φ) ≤ 1 := by
  have hφ' : v φ ≠ 0 := (Valuation.ne_zero_iff v).mpr hφ
  rw [Valuation.map_div]
  exact (div_le_one₀ (zero_lt_iff.mpr hφ')).mpr hx

theorem withZeroBound_9 {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) (n : ℕ)
    (subfieldInProof_4 p g h α : K) (E : Fin 4 → Fin 7 → Fin 7 → K) (l : Fin 4 → K)
    (hF0 : subfieldInProof_4 ≠ 0) (hvImpl : v subfieldInProof_4 < 1)
    (hp : v p ≤ v (subfieldInProof_4 ^ (2 * n ^ 2))) (hg : v g ≤ v (subfieldInProof_4 ^ (2 * n ^ 2)))
    (hh : v h ≤ v (subfieldInProof_4 ^ (2 * n ^ 2))) (hE : ∀ i a j, v (E i a j) ≤ v (subfieldInProof_4 ^ (2 * n ^ 2)))
    (hl : ∀ i, v (l i) = 1 ∨ v (l i) ≤ WithZero.exp (-7 : ℤ))
    (r1 : p ^ n = subfieldInProof_4 * g * (subfieldInProof_4 ^ (2 * n ^ 2)) ^ (n - 1))
    (r2 : ∑ i, ∑ a, E i a 0 = subfieldInProof_4 ^ (2 * n ^ 2) + subfieldInProof_4 * h)
    (addBound : ∀ i a, a ≠ 0 →
      E i a 0 * l i * subfieldInProof_4 ^ (2 * n ^ 2) = p * E i a 1 + subfieldInProof_4 * E i a 2 * subfieldInProof_4 ^ (2 * n ^ 2))
    (zMod_4 : ∀ i a, a ≠ 0 →
      E i a 0 * p ^ (a : ℕ) = (l i * E i a 3 + subfieldInProof_4 ^ 7 * E i a 4) * (subfieldInProof_4 ^ (2 * n ^ 2)) ^ (a : ℕ))
    (hboundaryEq : ∀ i a, (E i a 0 * α - subfieldInProof_4 ^ boundRangeBound_2 n * E i a 6) * (subfieldInProof_4 ^ (2 * n ^ 2)) ^ (boundRangeBound_2 n / finInf a) =
      p ^ (boundRangeBound_2 n / finInf a) * E i a 5) :
    v α ≤ WithZero.exp (-(boundRangeBound_2 n : ℤ)) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exfalso
    simp only [pow_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, Nat.zero_sub] at r1 hg
    have h1 : v (subfieldInProof_4 * g) < 1 := by
      rw [Valuation.map_mul, map_one] at *
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hg) hvImpl
    rw [← r1, map_one] at h1
    exact lt_irrefl _ h1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set φ := subfieldInProof_4 ^ (2 * (m + 1) ^ 2) with hDerivativeIdentity_4
  have hConstantCoeffEqZero : φ ≠ 0 := pow_ne_zero _ hF0
  set N := boundRangeBound_2 (m + 1) with hN
  set ϖ := p / φ with periodPair_41
  set γ := g / φ with gcdInProof_6
  set η := h / φ with antidiagonalTupleInProof_5
  set e : Fin 4 → Fin 7 → Fin 7 → K := fun i a j => E i a j / φ with hedef
  have hγ : v γ ≤ 1 := oneBound_277 v _ _ hConstantCoeffEqZero hg
  have hη : v η ≤ 1 := oneBound_277 v _ _ hConstantCoeffEqZero hh
  have he : ∀ i a j, v (e i a j) ≤ 1 := fun i a j => oneBound_277 v _ _ hConstantCoeffEqZero (hE i a j)
  have hPowEqSubfield_2 : ϖ ^ (m + 1) = subfieldInProof_4 * γ := by
    simp only [periodPair_41, gcdInProof_6, div_pow, r1, Nat.add_sub_cancel]
    field_simp
    ring
  have hsum : ∑ i, ∑ a, e i a 0 = 1 + subfieldInProof_4 * η := by
    simp only [hedef, antidiagonalTupleInProof_5]
    simp_rw [← Finset.sum_div]
    rw [r2]
    field_simp
  have h1 : ∀ i a, a ≠ 0 → e i a 0 * l i = ϖ * e i a 1 + subfieldInProof_4 * e i a 2 := by
    intro i a ha
    simp only [hedef, periodPair_41]
    field_simp
    linear_combination addBound i a ha
  have h2 : ∀ i a, a ≠ 0 →
      e i a 0 * ϖ ^ (a : ℕ) = l i * e i a 3 + subfieldInProof_4 ^ 7 * e i a 4 := by
    intro i a ha
    simp only [hedef, periodPair_41, div_pow]
    field_simp
    linear_combination zMod_4 i a ha
  have h3 : ∀ i a, e i a 0 * α = ϖ ^ (N / finInf a) * e i a 5 + subfieldInProof_4 ^ N * e i a 6 := by
    intro i a
    simp only [hedef, periodPair_41, div_pow]
    field_simp
    linear_combination hboundaryEq i a
  have hSubfieldIdentity_27 : v subfieldInProof_4 ≤ WithZero.exp (-1 : ℤ) := xLeWithZero_3 _ hvImpl
  have hOneStrictBound_5 : v ϖ < 1 := by
    by_contra hc
    have hle : 1 ≤ v ϖ ^ (m + 1) := one_le_pow_of_one_le' (not_lt.mp hc) _
    rw [← map_pow, hPowEqSubfield_2, Valuation.map_mul] at hle
    exact absurd (lt_of_le_of_lt (mul_le_of_le_one_right' hγ) hvImpl) (not_lt.mpr hle)
  obtain ⟨i, a, hia⟩ : ∃ i a, v (e i a 0) = 1 := by
    by_contra hno
    push Not at hno
    have hlt : v (∑ i, ∑ a, e i a 0) < 1 :=
      Valuation.map_sum_lt v one_ne_zero fun i _ => Valuation.map_sum_lt v one_ne_zero
        fun a _ => lt_of_le_of_ne (he i a 0) (hno i a)
    have hs : v (subfieldInProof_4 * η) < 1 := by
      rw [Valuation.map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hη) hvImpl
    rw [hsum, Valuation.map_one_add_of_lt v hs] at hlt
    exact lt_irrefl _ hlt
  have hSubfieldEqBy_8 : v (subfieldInProof_4 ^ 7) ≤ WithZero.exp (-7 : ℤ) := by
    rw [map_pow]
    refine (pow_le_pow_left' hSubfieldIdentity_27 7).trans (le_of_eq ?_)
    rw [← WithZero.exp_nsmul]; rfl
  have hm : v ϖ ≤ WithZero.exp (-(finInf a : ℤ)) := by
    by_cases ha : a = 0
    · subst ha
      simpa [finInf] using xLeWithZero_3 _ hOneStrictBound_5
    have hl1Impl : v (l i) < 1 := by
      have hq := congrArg v (h1 i a ha)
      rw [Valuation.map_mul, hia, one_mul] at hq
      rw [hq]
      refine Valuation.map_add_lt v ?_ ?_
      · rw [Valuation.map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (he i a 1)) hOneStrictBound_5
      · rw [Valuation.map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (he i a 2)) hvImpl
    have hLamEqLeSelfPow_3 : v (l i) ≤ WithZero.exp (-7 : ℤ) :=
      (hl i).resolve_left (ne_of_lt hl1Impl)
    have hBMembershipEqLtOfLtOfLe : 0 < (a : ℕ) := Nat.pos_of_ne_zero fun h => ha (Fin.ext h)
    apply xLeWithZero_2 _ a (finInf a) hBMembershipEqLtOfLtOfLe
    · simp only [finInf, ha, ↓reduceIte]; exact Nat.div_mul_le_self _ _
    · have hq := congrArg v (h2 i a ha)
      rw [Valuation.map_mul, hia, one_mul, map_pow] at hq
      rw [hq]
      refine Valuation.map_add_le v ?_ ?_
      · rw [Valuation.map_mul]; exact (mul_le_of_le_one_right' (he i a 3)).trans hLamEqLeSelfPow_3
      · rw [Valuation.map_mul]; exact (mul_le_of_le_one_right' (he i a 4)).trans hSubfieldEqBy_8
  have hpowImpl : v (ϖ ^ (N / finInf a)) ≤ WithZero.exp (-(N : ℤ)) := by
    rw [map_pow]
    refine (pow_le_pow_left' hm _).trans (le_of_eq ?_)
    rw [withZeroIdentity_11, hN, finInfIdentity_7]
  have linkInProof_3 : v (subfieldInProof_4 ^ N) ≤ WithZero.exp (-(N : ℤ)) := by
    rw [map_pow]
    refine (pow_le_pow_left' hSubfieldIdentity_27 N).trans (le_of_eq ?_)
    rw [← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg, mul_one]
  have hq := congrArg v (h3 i a)
  rw [Valuation.map_mul, hia, one_mul] at hq
  rw [hq]
  refine Valuation.map_add_le v ?_ ?_
  · rw [Valuation.map_mul]; exact (mul_le_of_le_one_right' (he i a 5)).trans hpowImpl
  · rw [Valuation.map_mul]; exact (mul_le_of_le_one_right' (he i a 6)).trans linkInProof_3

theorem polynomialEqCoeff_16 {F : Type} [Field F] (r : Polynomial F) (k : ℕ) :
    (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) F) r).coeff (Finsupp.single 0 k) =
      r.coeff k := by
  conv_lhs => rw [r.as_sum_support]
  simp only [map_sum, Polynomial.aeval_monomial, MvPolynomial.coeff_sum,
    MvPolynomial.algebraMap_eq, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
    mul_one, MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    rw [ite_eq_right_iff]
    intro h
    exact absurd (Finsupp.single_injective 0 h) hb
  · intro hk
    simp [Polynomial.notMem_support_iff.mp hk]

theorem mvPolynomialEqEval_26 {F : Type} [Field F] (r : Polynomial F) (x0 y0Impl : F) :
    MvPolynomial.eval ![x0, y0Impl] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) F) r) =
      r.eval x0 := by
  have := MvPolynomial.eval_toMvPolynomial ![x0, y0Impl] (0 : Fin 2) r
  simpa [Polynomial.toMvPolynomial] using this

theorem mvPolynomialEqPolynomial_16 {F : Type} [Field F] (f : Polynomial ℤ) (x0 y0Impl : F) :
    MvPolynomial.eval ![x0, y0Impl] (up f F) = Polynomial.aeval x0 f := by
  unfold up
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
  congr 1
  · ext; simp
  · simp

theorem oneBound_280 {K : Type} [Field K] (w : Valuation K (WithZero (Multiplicative ℤ)))
    (n : ℕ) (hn : 1 ≤ n) (e : K) (a : Fin n → K) (ha : ∀ j, w (a j) ≤ 1)
    (h : e ^ n + ∑ j, a j * e ^ (j : ℕ) = 0) : w e ≤ 1 := by
  by_contra hlt
  rw [not_le] at hlt
  have he : e ^ n = -∑ j, a j * e ^ (j : ℕ) := eq_neg_of_add_eq_zero_left h
  have hsum : w (∑ j, a j * e ^ (j : ℕ)) ≤ w e ^ (n - 1) := by
    refine w.map_sum_le fun j _ => ?_
    rw [map_mul, map_pow]
    calc w (a j) * w e ^ (j : ℕ) ≤ 1 * w e ^ (n - 1) := by
          refine mul_le_mul' (ha j) (pow_le_pow_right' hlt.le ?_)
          have := j.isLt; omega
      _ = w e ^ (n - 1) := one_mul _
  have h1 : w e ^ n ≤ w e ^ (n - 1) := by
    rw [← map_pow, he, Valuation.map_neg]; exact hsum
  have h2 : w e ^ (n - 1) < w e ^ n := pow_lt_pow_right₀ hlt (by omega)
  exact absurd h1 (not_le.mpr h2)

theorem valuationBound_116 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (n : ℕ)
    (f : Polynomial ℤ) (Φ P : MvPolynomial (Fin 2) F) (x y : F)
    (hW : sumsTailGt n f Φ (fun q => v.valuation F q ≤ 1) P) (hΦ : eval ![x, y] Φ = 0)
    (hx : v.valuation F x ≤ 1) (hy : v.valuation F y ≤ 1) (hfx : Polynomial.aeval x f ≠ 0) :
    v.valuation F (eval ![x, y] P) ≤ v.valuation F (Polynomial.aeval x f ^ (2 * n ^ 2)) := by
  obtain ⟨-, r, hMulHeight_8, hdivImpl⟩ := hW
  obtain ⟨q, hq⟩ := hdivImpl
  have h0 := congrArg (MvPolynomial.eval ![x, y]) hq
  rw [map_mul, hΦ, zero_mul] at h0
  simp only [map_add, map_sum, map_mul, map_pow, mvPolynomialEqEval_26, mvPolynomialEqPolynomial_16] at h0
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp at h0
  have hc : ∀ j k, v.valuation F ((r j).coeff k) ≤ 1 := by
    intro j k
    have := (hMulHeight_8 j).2 (Finsupp.single 0 k)
    rwa [polynomialEqCoeff_16] at this
  have hrj : ∀ j, v.valuation F ((r j).eval x) ≤ 1 := by
    intro j
    rw [Polynomial.eval_eq_sum_range]
    refine (v.valuation F).map_sum_le fun k _ => ?_
    rw [map_mul, map_pow]
    exact mul_le_one' (hc j k) (pow_le_one' hx _)
  set p := MvPolynomial.eval ![x, y] P with hp
  set φ := Polynomial.aeval x f ^ (2 * n ^ 2) with hφ
  have hConstantCoeffEqZero : φ ≠ 0 := pow_ne_zero _ hfx
  have hpe : p = p / φ * φ := (div_mul_cancel₀ p hConstantCoeffEqZero).symm
  set e := p / φ with he
  have key : φ ^ n * (e ^ n + ∑ j : Fin n, (r j).eval x * e ^ (j : ℕ)) = 0 := by
    rw [← h0, hpe, mul_add, Finset.mul_sum, mul_pow, mul_comm (φ ^ n)]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : (j : ℕ) + (n - j) = n := by have := j.isLt; omega
    rw [show φ ^ n = φ ^ (j : ℕ) * φ ^ (n - j) by rw [← pow_add, hj]]
    ring
  have hee : v.valuation F e ≤ 1 := by
    rcases mul_eq_zero.mp key with h | h
    · exact absurd (pow_eq_zero_iff (by omega) |>.mp h) hConstantCoeffEqZero
    · exact oneBound_280 (v.valuation F) n hn e _ hrj h
  rw [hpe, map_mul]
  exact mul_le_of_le_one_left' hee

theorem supportLePow_10 {F : Type} [Field F] (D : ℕ) (P : MvPolynomial (Fin 2) F)
    (hP : P.totalDegree ≤ D) : P.support.card ≤ (D + 1) ^ 2 := by
  have hinj : Set.InjOn (fun m : Fin 2 →₀ ℕ => (m 0, m 1)) (P.support : Set (Fin 2 →₀ ℕ)) := by
    intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    ext i
    fin_cases i
    · exact hab.1
    · exact hab.2
  rw [← Finset.card_image_of_injOn hinj]
  calc _ ≤ (Finset.range (D + 1) ×ˢ Finset.range (D + 1)).card := by
        apply Finset.card_le_card
        intro p hp
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hp
        have hdegImpl : (m.sum fun _ e => e) ≤ D := (le_totalDegree hm).trans hP
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hdegImpl
        simp only [Finset.mem_product, Finset.mem_range]
        omega
    _ = (D + 1) ^ 2 := by simp [sq]

theorem coeffInProof_42 {F : Type} [Field F] (Q' : F → Prop) (h0 : Q' 0)
    (R : MvPolynomial (Fin 2) F) (h : ∀ m ∈ R.support, Q' (R.coeff m)) :
    ∀ m, Q' (R.coeff m) := by
  intro m
  by_cases hm : m ∈ R.support
  · exact h m hm
  · rw [MvPolynomial.notMem_support_iff.mp hm]
    exact h0

theorem existsCardBoundRange {F : Type} [Field F] (n : ℕ) (f : Polynomial ℤ) (Φ P : MvPolynomial (Fin 2) F)
    (Q : F → Prop) (hW : sumsTailGt n f Φ Q P) :
    ∃ S : Finset F, S.card ≤ (n + 1) * (boundRange n + 1) ^ 2 ∧ (∀ q ∈ S, Q q) ∧
      ∀ Q' : F → Prop, Q' 0 → (∀ q ∈ S, Q' q) → sumsTailGt n f Φ Q' P := by
  unfold Arithmetic.LevelSeven.Field.sumsTailGt Arithmetic.LevelSeven.ExplicitInequalitiesImpl.SubringLamCondition at hW ⊢
  obtain ⟨⟨hNatDegreeLeN, hPQ⟩, r, hr, hdivImpl⟩ := hW
  classical
  refine ⟨P.support.image P.coeff ∪ Finset.univ.biUnion (fun j : Fin n =>
    (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) F) (r j)).support.image
      (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) F) (r j)).coeff), ?_, ?_, ?_⟩
  · calc _ ≤ (P.support.image P.coeff).card + (Finset.univ.biUnion (fun j : Fin n =>
          (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) F) (r j)).support.image
            (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) F) (r j)).coeff)).card :=
          Finset.card_union_le _ _
      _ ≤ (boundRange n + 1) ^ 2 + ∑ _j : Fin n, (boundRange n + 1) ^ 2 := by
          refine add_le_add (Finset.card_image_le.trans (supportLePow_10 _ _ hNatDegreeLeN))
            (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => ?_))
          exact Finset.card_image_le.trans (supportLePow_10 _ _ (hr j).1)
      _ = (n + 1) * (boundRange n + 1) ^ 2 := by simp; ring
  · intro q hq
    rcases Finset.mem_union.mp hq with hq | hq
    · obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hq
      exact hPQ m
    · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hj
      exact (hr j).2 m
  · intro Q' h0 hS
    refine ⟨⟨hNatDegreeLeN, coeffInProof_42 Q' h0 P fun m hm =>
      hS _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hm))⟩, r, fun j => ⟨(hr j).1,
        coeffInProof_42 Q' h0 _ fun m hm => hS _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_image_of_mem _ hm⟩))⟩, hdivImpl⟩

theorem sumEqAdd_16 (m : Fin 2 →₀ ℕ) : (m.sum fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

theorem mEqFinsupp_2 (m : Fin 2 →₀ ℕ) (k : ℕ) (h0 : m 0 = 0) (h1 : m 1 = k) :
    m = Finsupp.single 1 k := by
  ext i; fin_cases i <;> simp [h0, h1]

theorem oneLeTotalDegree_5 (Ψ : MvPolynomial (Fin 2) ℤ)
    (h : Irreducible (map (Int.castRingHom ℚ) Ψ)) : 1 ≤ Ψ.totalDegree := by
  by_contra h0
  have hC : Ψ = C (Ψ.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (by omega)
  rw [hC, map_C] at h
  by_cases hz : (Int.castRingHom ℚ) (Ψ.coeff 0) = 0
  · rw [hz, C_0] at h; exact not_irreducible_zero h
  · exact h.not_isUnit ((IsUnit.mk0 _ hz).map C)

theorem topEqCoeff (Ψ : MvPolynomial (Fin 2) ℤ) :
    (top Ψ).coeff Ψ.totalDegree = (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) : ℚ) := by
  have key : ∀ (m : Fin 2 →₀ ℕ) (r : ℤ) (j : ℕ),
      (aeval ![(1 : Polynomial ℚ), Polynomial.X] (monomial m r)).coeff j =
        if j = m 1 then (r : ℚ) else 0 := by
    intro m r j
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul, eq_intCast,
      ← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul_X_pow]
  unfold top
  rw [homogeneousComponent_apply, map_sum, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single (Finsupp.single 1 Ψ.totalDegree)]
  · rw [key]; simp
  · intro m hm hNeInProof
    rw [Finset.mem_filter] at hm
    rw [key]
    split_ifs with hj
    · exfalso
      apply hNeInProof
      have h2 := hm.2
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at h2
      exact mEqFinsupp_2 m _ (by omega) hj.symm
    · rfl
  · intro hn
    rw [key]
    have hc : Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) = 0 := by
      by_contra hc
      exact hn (Finset.mem_filter.mpr
        ⟨MvPolynomial.mem_support_iff.mpr hc, by simp [Finsupp.degree_single]⟩)
    simp [hc]

theorem valuationLeOne_75 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (m : ℤ) : v.valuation F (m : F) ≤ 1 := by
  have h := v.valuation_le_one (K := F) (m : 𝓞 F)
  simpa using h

theorem valuationLeOne_60 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (Ψ : MvPolynomial (Fin 2) ℤ) (x y : F)
    (hptImpl : aeval ![x, y] Ψ = 0) (hx : v.valuation F x ≤ 1)
    (hl : v.valuation F (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) : F) = 1) :
    v.valuation F y ≤ 1 := by
  by_contra hy
  push Not at hy
  have hmem : Finsupp.single 1 Ψ.totalDegree ∈ Ψ.support := by
    rw [MvPolynomial.mem_support_iff]; intro h; rw [h] at hl; simp at hl
  have hsum : ∑ m ∈ Ψ.support, (Ψ.coeff m : F) * (x ^ m 0 * y ^ m 1) = 0 := by
    rw [← hptImpl, aeval_def, eval₂_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [Fin.prod_univ_two]
  rw [← Finset.add_sum_erase _ _ hmem] at hsum
  have hy0 : v.valuation F y ≠ 0 := ne_of_gt (lt_trans zero_lt_one hy)
  have hlt : v.valuation F (∑ m ∈ Ψ.support.erase (Finsupp.single 1 Ψ.totalDegree),
      (Ψ.coeff m : F) * (x ^ m 0 * y ^ m 1)) < v.valuation F y ^ Ψ.totalDegree := by
    refine Valuation.map_sum_lt _ (pow_ne_zero _ hy0) fun m hm => ?_
    obtain ⟨hNeInProof, hm⟩ := Finset.mem_erase.mp hm
    have hle := le_totalDegree hm
    rw [sumEqAdd_16] at hle
    have hlt : m 1 < Ψ.totalDegree := by
      by_contra hc
      exact hNeInProof (mEqFinsupp_2 m _ (by omega) (by omega))
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
    calc _ ≤ 1 * (1 * v.valuation F y ^ m 1) := by
          gcongr
          · exact valuationLeOne_75 v _
          · exact pow_le_one' hx _
      _ = v.valuation F y ^ m 1 := by simp
      _ < v.valuation F y ^ Ψ.totalDegree := pow_lt_pow_right₀ hy hlt
  have heq : ∑ m ∈ Ψ.support.erase (Finsupp.single 1 Ψ.totalDegree),
      (Ψ.coeff m : F) * (x ^ m 0 * y ^ m 1) =
      -((Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) : F) *
        (x ^ (Finsupp.single 1 Ψ.totalDegree : Fin 2 →₀ ℕ) 0 *
          y ^ (Finsupp.single 1 Ψ.totalDegree : Fin 2 →₀ ℕ) 1)) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact hsum
  rw [heq, Valuation.map_neg, Valuation.map_mul, hl] at hlt
  simp at hlt

theorem castSuccEqOne {F : Type} [Field F] (c : Fin 4 → Fin 3 → ℤ)
    (carrierInProof_18 : ∀ v : Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = natDegreeNeEval c z x y) (x y : F) :
    ∃ w : Fin 3 → ℤ, ∑ k : Fin 3, (w k : F) * natDegreeNeEval c 1 x y k.castSucc = 1 := by
  choose Z X' Y' hZImpl using fun i : Fin 3 =>
    carrierInProof_18 (fun k => if k = i.castSucc then 1 else if k = 3 then -1 else 0)
      (by fin_cases i <;> simp [Fin.sum_univ_four])
  have smoothCurve_4 : (Matrix.of fun k j => c k.castSucc j : Matrix (Fin 3) (Fin 3) ℤ) *
      Matrix.of (fun j i => ![Z i, X' i, Y' i] j) = 1 := by
    ext k i
    have h := congrFun (hZImpl i) k.castSucc
    simp only [natDegreeNeEval, Int.cast_id] at h
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases k <;> fin_cases i <;> simp at h ⊢ <;> linarith
  have hWC := mul_eq_one_comm.mp smoothCurve_4
  have e0 : Z 0 * c 0 0 + Z 1 * c 1 0 + Z 2 * c 2 0 = 1 := by
    have h := congrFun (congrFun hWC 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using h
  have e1 : Z 0 * c 0 1 + Z 1 * c 1 1 + Z 2 * c 2 1 = 0 := by
    have h := congrFun (congrFun hWC 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using h
  have e2 : Z 0 * c 0 2 + Z 1 * c 1 2 + Z 2 * c 2 2 = 0 := by
    have h := congrFun (congrFun hWC 0) 2
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using h
  have e0Impl : ((Z 0 * c 0 0 + Z 1 * c 1 0 + Z 2 * c 2 0 : ℤ) : F) = 1 := by rw [e0]; simp
  have e1' : ((Z 0 * c 0 1 + Z 1 * c 1 1 + Z 2 * c 2 1 : ℤ) : F) = 0 := by rw [e1]; simp
  have e2' : ((Z 0 * c 0 2 + Z 1 * c 1 2 + Z 2 * c 2 2 : ℤ) : F) = 0 := by rw [e2]; simp
  push_cast at e0Impl e1' e2'
  refine ⟨Z, ?_⟩
  simp only [Fin.sum_univ_three, natDegreeNeEval]
  have c1 : (Fin.castSucc (1 : Fin 3) : Fin 4) = 1 := rfl
  have c2 : (Fin.castSucc (2 : Fin 3) : Fin 4) = 2 := rfl
  rw [Fin.castSucc_zero, c1, c2]
  linear_combination e0Impl + x * e1' + y * e2'

theorem valuationIdentity_225 {F : Type} [Field F] [NumberField F] (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ)
    (c : Fin 4 → Fin 3 → ℤ) (s : Fin 4 → F) (b x y : F) (hF : Frame n Ψ c s b x y) :
    1 ≤ n ∧ ∃ lam : ℤ, lam ≠ 0 ∧ |lam| ≤ 2 ^ n ∧
      ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F x ≤ 1 → v.valuation F (lam : F) = 1 →
        v.valuation F y ≤ 1 ∧ (∀ i, v.valuation F (natDegreeNeEval c 1 x y i) ≤ 1) ∧
          ∃ i, v.valuation F (natDegreeNeEval c 1 x y i) = 1 := by
  obtain ⟨⟨⟨hdegImpl, hcoefImpl⟩, -⟩, hirr, ⟨hnatImpl, hsep, -⟩, -, carrierInProof_18, ⟨-, -, hptImpl⟩⟩ := hF
  have hCardEqMulNonneg : 1 ≤ Ψ.totalDegree := oneLeTotalDegree_5 Ψ hirr
  have hAlgebraMapNeZero : Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) ≠ 0 := by
    have hNeInProof : (top Ψ).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hsep.ne_zero
    rw [Polynomial.leadingCoeff, hnatImpl, topEqCoeff] at hNeInProof
    exact_mod_cast hNeInProof
  have hmem : Finsupp.single 1 Ψ.totalDegree ∈ Ψ.support := MvPolynomial.mem_support_iff.mpr hAlgebraMapNeZero
  have hCoeffIdentity_61 : (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree)).natAbs ≤ 2 ^ n :=
    le_trans (Finset.single_le_sum (f := fun m => (Ψ.coeff m).natAbs)
      (fun _ _ => Nat.zero_le _) hmem) hcoefImpl
  refine ⟨le_trans hCardEqMulNonneg hdegImpl, Ψ.coeff (Finsupp.single 1 Ψ.totalDegree), hAlgebraMapNeZero, ?_, ?_⟩
  · rw [Int.abs_eq_natAbs]; exact_mod_cast hCoeffIdentity_61
  intro v hx hl
  have hy : v.valuation F y ≤ 1 := valuationLeOne_60 v Ψ x y hptImpl hx hl
  have hlinImpl : ∀ i, v.valuation F (natDegreeNeEval c 1 x y i) ≤ 1 := by
    intro i
    simp only [natDegreeNeEval]
    refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_
    · rw [Valuation.map_mul]
      exact mul_le_one' (valuationLeOne_75 v _) (by simp)
    · rw [Valuation.map_mul]; exact mul_le_one' (valuationLeOne_75 v _) hx
    · rw [Valuation.map_mul]; exact mul_le_one' (valuationLeOne_75 v _) hy
  refine ⟨hy, hlinImpl, ?_⟩
  obtain ⟨w, hw⟩ := castSuccEqOne c carrierInProof_18 x y
  by_contra hno
  push Not at hno
  have hlt : ∀ i, v.valuation F (natDegreeNeEval c 1 x y i) < 1 := fun i => lt_of_le_of_ne (hlinImpl i) (hno i)
  have h1 : v.valuation F (∑ k : Fin 3, (w k : F) * natDegreeNeEval c 1 x y k.castSucc) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun k _ => ?_
    rw [Valuation.map_mul]
    calc _ ≤ 1 * v.valuation F (natDegreeNeEval c 1 x y k.castSucc) := by
          gcongr; exact valuationLeOne_75 v _
      _ < 1 := by rw [one_mul]; exact hlt _
  rw [hw, Valuation.map_one] at h1
  exact lt_irrefl _ h1

theorem valuationIdentity_192 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (s l : Fin 4 → F) (b : F) (hs : ∀ i, s i = b * l i) (hs0 : ∀ i, s i ≠ 0)
    (hl : ∀ i, v.valuation F (l i) ≤ 1) (hl1Impl : ∃ i, v.valuation F (l i) = 1)
    (hw : ¬ ∃ i j, (∀ k, v.valuation F (s k) ≤ v.valuation F (s j)) ∧
      v.valuation F (s i / s j) < 1 ∧ WithZero.exp (-7 : ℤ) < v.valuation F (s i / s j)) :
    ∀ i, v.valuation F (l i) = 1 ∨ v.valuation F (l i) ≤ WithZero.exp (-7 : ℤ) := by
  obtain ⟨j, hj⟩ := hl1Impl
  have hb : b ≠ 0 := by
    intro hb
    exact hs0 0 (by rw [hs 0, hb, zero_mul])
  have hvb : v.valuation F b ≠ 0 := (Valuation.ne_zero_iff _).mpr hb
  have hq : ∀ i, v.valuation F (s i / s j) = v.valuation F (l i) := by
    intro i
    rw [map_div₀, hs i, hs j, map_mul, map_mul, hj, mul_one, mul_div_cancel_left₀ _ hvb]
  intro i
  by_contra hcon
  obtain ⟨h1, h7⟩ := not_or.mp hcon
  apply hw
  refine ⟨i, j, ?_, ?_, ?_⟩
  · intro k
    rw [hs k, hs j, map_mul, map_mul, hj, mul_one]
    exact mul_le_of_le_one_right' (hl k)
  · rw [hq i]
    exact lt_of_le_of_ne (hl i) h1
  · rw [hq i]
    exact not_le.mp h7

theorem mvPolynomialEqZero_71 {K : Type} [Field K] (Φ : MvPolynomial (Fin 2) K) (x0 y0Impl : K)
    (hptImpl : MvPolynomial.eval ![x0, y0Impl] Φ = 0) (P : MvPolynomial (Fin 2) K) (hP : Φ ∣ P) :
    MvPolynomial.eval ![x0, y0Impl] P = 0 := by
  obtain ⟨Q, rfl⟩ := hP
  rw [map_mul, hptImpl, zero_mul]

theorem mvPolynomialEqPolynomial_37 {K : Type} [Field K] (f : Polynomial ℤ) (x0 y0Impl : K) :
    MvPolynomial.eval ![x0, y0Impl] (up f K) = Polynomial.aeval x0 f := by
  unfold up
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
  congr 1
  · ext; simp
  · simp

theorem mvPolynomialIdentity_333 {K : Type} [Field K] (c : Fin 4 → Fin 3 → ℤ) (x0 y0Impl : K) (i : Fin 4) :
    MvPolynomial.eval ![x0, y0Impl] (natDegreeNeEval c 1 (X 0) (X 1) i) = natDegreeNeEval c 1 x0 y0Impl i := by
  simp [natDegreeNeEval]

theorem mvPolynomialEqEval_25 {K : Type} [Field K] (r : Polynomial K) (x0 y0Impl : K) :
    MvPolynomial.eval ![x0, y0Impl] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) r) =
      r.eval x0 := by
  have := MvPolynomial.eval_toMvPolynomial ![x0, y0Impl] (0 : Fin 2) r
  simpa [Polynomial.toMvPolynomial] using this

theorem mulHeightEqMax {F : Type} [Field F] [NumberField F] (a : ℤ) :
    mulHeight₁ ((a : F) / ((1 : ℤ) : F)) = max |(a : ℝ)| |((1 : ℤ) : ℝ)| ^ totalWeight F := by
  have hx : ![(a : F), ((1 : ℤ) : F)] ≠ 0 := by
    intro h
    have := congrFun h 1
    simp at this
  rw [Height.mulHeight₁_div_eq_mulHeight, NumberField.mulHeight_eq hx]
  have hfin : ∀ w : FinitePlace F, ⨆ i, w (![(a : F), ((1 : ℤ) : F)] i) = 1 := by
    intro w
    have hvImpl : IsNonarchimedean (w ·) := FinitePlace.add_le w
    have H (n : ℤ) : w n ≤ 1 := hvImpl.apply_intCast_le_one (map_zero_le w 1) (map_one w)
      (map_neg_eq_map w)
    refine le_antisymm (ciSup_le fun i => ?_) ?_
    · fin_cases i <;> simp [H]
    · exact Finite.le_ciSup_of_le 1 (by simp)
  have hExpBound_8 : ∀ v : InfinitePlace F, ⨆ i, v (![(a : F), ((1 : ℤ) : F)] i) =
      max |(a : ℝ)| |((1 : ℤ) : ℝ)| := by
    intro v
    have e (i : Fin 2) : v (![(a : F), ((1 : ℤ) : F)] i) = ![|(a : ℝ)|, |((1 : ℤ) : ℝ)|] i := by
      fin_cases i <;> simp [InfinitePlace.map_intCast, Int.norm_eq_abs]
    simp_rw [e]
    exact eq_of_forall_ge_iff <| by simp [ciSup_le_iff, Fin.forall_fin_two]
  simp_rw [hfin, hExpBound_8, finprod_one, mul_one, Finset.prod_pow_eq_pow_sum,
    ← NumberField.totalWeight_eq_sum_mult]

theorem lamLeN {F : Type} [Field F] [NumberField F] (n : ℕ) (lam : ℤ) (hlam : lam ≠ 0)
    (hle : |lam| ≤ 2 ^ n) : ht ((lam : F)⁻¹) ≤ n := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h1 : (1 : ℝ) ≤ |(lam : ℝ)| := by
    have : (1 : ℤ) ≤ |lam| := Int.one_le_abs hlam
    exact_mod_cast this
  have hH : mulHeight₁ (lam : F) = |(lam : ℝ)| ^ finrank ℚ F := by
    have := mulHeightEqMax (F := F) lam
    simp only [Int.cast_one, div_one, abs_one] at this
    rw [this, max_eq_left h1, NumberField.totalWeight_eq_finrank]
  have h2 : |(lam : ℝ)| ≤ 2 ^ n := by exact_mod_cast hle
  unfold ht
  rw [Height.logHeight₁_inv, Height.logHeight₁_eq_log_mulHeight₁, hH, Real.log_pow,
    div_le_iff₀ hd]
  have h3 : Real.log |(lam : ℝ)| ≤ n := by
    calc Real.log |(lam : ℝ)| ≤ Real.log (2 ^ n) :=
          Real.log_le_log (by linarith) h2
      _ = n * Real.log 2 := by rw [Real.log_pow]
      _ ≤ n * 1 := by
          gcongr
          have := Real.log_two_lt_d9
          linarith
      _ = n := mul_one _
  nlinarith

theorem valuationBound_118 {F : Type} [Field F] [NumberField F] (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ)
    (c : Fin 4 → Fin 3 → ℤ) (s : Fin 4 → F) (b x y : F) (hLinearIndependentGt : Frame n Ψ c s b x y) (J : ℕ)
    (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) F) (hΦ : eval ![x, y] Φ = 0)
    (hC : MonicCondition n c f Φ fun q => ht q ≤ J) (hfx : Polynomial.aeval x f ≠ 0) :
    ∃ (A : MvPolynomial (Fin 2) F) (r : Polynomial F) (S : Finset F),
      SubringLamCondition n F (fun q => ht q ≤ J) A ∧ A.totalDegree + 2 * boundRangeBound_2 n < boundRangeBound_2 n * f.natDegree ∧ r.Monic ∧
      SubringLamCondition n F (fun q => ht q ≤ J) (Polynomial.aeval (X 0) r) ∧
      (eval ![x, y] A = 0 → Polynomial.aeval x r = 0) ∧
      S.card ≤ 400 * (n + 1) * (boundRange n + 1) ^ 2 ∧ (∀ q ∈ S, ht q ≤ J + n) ∧
      ∀ v : HeightOneSpectrum (𝓞 F), (∀ q ∈ S, v.valuation F q ≤ 1) → v.valuation F x ≤ 1 →
        v.valuation F (Polynomial.aeval x f) < 1 →
        (¬ ∃ i j, (∀ k, v.valuation F (s k) ≤ v.valuation F (s j)) ∧
          v.valuation F (s i / s j) < 1 ∧ WithZero.exp (-7 : ℤ) < v.valuation F (s i / s j)) →
        v.valuation F (eval ![x, y] A) ≤ WithZero.exp (-(boundRangeBound_2 n : ℤ)) := by
  obtain ⟨pp, g, h, A, U, r, E, hW3, withTopInProof_5, hA, isClosedInProof_27, hdegImpl, hr, hMulHeight_8, hInrEqElim, hZ1, hZ2, hAlgebraicIndependentGt⟩ := hC
  obtain ⟨_hn, lam, hLamNonneg_2, hAddSubgroupMembership_2, hloc⟩ := valuationIdentity_225 n Ψ c s b x y hLinearIndependentGt
  choose! T hTcard hLogLePow_16 hTcardInProof_4 using fun P (hP : sumsTailGt n f Φ (fun q => ht q ≤ J) P) =>
    existsCardBoundRange n f Φ P _ hP
  have hWp : sumsTailGt n f Φ (fun q => ht q ≤ J) pp := hW3 pp (by simp)
  have hTotalDegreeLeG : sumsTailGt n f Φ (fun q => ht q ≤ J) g := hW3 g (by simp)
  have etaleInProof_14 : sumsTailGt n f Φ (fun q => ht q ≤ J) h := hW3 h (by simp)
  set S : Finset F := ((T pp ∪ T g ∪ T h) ∪ (Finset.univ : Finset (Fin 4 × Fin 7 × Fin 7)).biUnion
    (fun t => T (E t.1 t.2.1 t.2.2))) ∪ {(lam : F)⁻¹} with hSdef
  have hsub : ∀ P, (P = pp ∨ P = g ∨ P = h ∨ ∃ i a j, P = E i a j) → ∀ q ∈ T P, q ∈ S := by
    intro P hP q hq
    simp only [hSdef, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    rcases hP with rfl | rfl | rfl | ⟨i, a, j, rfl⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl hq)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hq)))
    · exact Or.inl (Or.inl (Or.inr hq))
    · exact Or.inl (Or.inr ⟨(i, a, j), hq⟩)
  have hu := mvPolynomialEqPolynomial_37 (K := F) f x y
  have hl' := mvPolynomialIdentity_333 (K := F) c x y
  have hZImpl := mvPolynomialEqZero_71 Φ x y hΦ
  refine ⟨A, r, S, hA, hdegImpl, hr, hMulHeight_8, ?_, ?_, ?_, ?_⟩
  · intro h0
    have e := hZImpl _ hInrEqElim
    rw [map_sub, map_mul, h0, mul_zero, zero_sub, neg_eq_zero, mvPolynomialEqEval_25] at e
    rw [Polynomial.coe_aeval_eq_eval]
    exact e
  · have hK : 0 < (n + 1) * (boundRange n + 1) ^ 2 := by positivity
    have c1 := Finset.card_union_le ((T pp ∪ T g ∪     T h) ∪
      (Finset.univ : Finset (Fin 4 × Fin 7 × Fin 7)).biUnion (fun t => T (E t.1 t.2.1 t.2.2)))
      {(lam : F)⁻¹}
    have c2 := Finset.card_union_le (T pp ∪ T g ∪      T h)
      ((Finset.univ : Finset (Fin 4 × Fin 7 × Fin      7)).biUnion (fun t => T (E t.1 t.2.1 t.2.2)))
    have c3Impl := Finset.card_union_le (T pp ∪ T g) (T h)
    have ofNatCond := Finset.card_union_le (T pp) (T g)
    have ofNatCond_2 : ((Finset.univ : Finset (Fin 4 × Fin 7 × Fin 7)).biUnion
        (fun t => T (E t.1 t.2.1 t.2.2))).card ≤ 196   * ((n + 1) * (boundRange n + 1) ^ 2) := by
      refine (Finset.card_biUnion_le).trans ?_
      refine (Finset.sum_le_sum fun t _ => hTcard      _ (withTopInProof_5 t.1 t.2.1 t.2.2)).trans ?_
      simp
    have dvdRflAlg := hTcard _ hWp
    have dvdRflMk := hTcard _ hTotalDegreeLeG
    have htFinrankBound := hTcard _ etaleInProof_14
    rw [Finset.card_singleton] at c1
    rw [hSdef, show 400 * (n + 1) * (boundRange n + 1) ^ 2 = 400 * ((n + 1) * (boundRange n + 1) ^ 2) by ring]
    omega
  · intro q hq
    simp only [hSdef, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hq
    have hJImpl : (J : ℝ) ≤ J + n := by simp
    rcases hq with (((hq | hq) | hq) | ⟨t, hq⟩) | rfl
    · exact (hLogLePow_16 _ hWp q hq).trans hJImpl
    · exact (hLogLePow_16 _ hTotalDegreeLeG q hq).trans hJImpl
    · exact (hLogLePow_16 _ etaleInProof_14 q hq).trans hJImpl
    · exact (hLogLePow_16 _ (withTopInProof_5 t.1 t.2.1 t.2.2) q hq).trans hJImpl
    · exact (lamLeN n lam hLamNonneg_2 hAddSubgroupMembership_2).trans (by simp)
  · intro v hS hx hfv hw
    have hinv : v.valuation F (lam : F)⁻¹ ≤ 1 := hS _ (by simp [hSdef])
    have hLamLeOne : v.valuation F (lam : F) = 1 := by
      have e : (lam : F) = algebraMap (𝓞 F) F (lam : 𝓞 F) := by simp
      have h1 : v.valuation F (lam : F) ≤ 1 := by
        rw [e]
        exact v.valuation_le_one _
      have h0 : (lam : F) ≠ 0 := by exact_mod_cast hLamNonneg_2
      have hpos : 0 < v.valuation F (lam : F) := by
        rw [zero_lt_iff]
        exact (Valuation.ne_zero_iff _).mpr h0
      rw [map_inv₀, inv_le_one₀ hpos] at hinv
      exact le_antisymm h1 hinv
    obtain ⟨hy, hlinImpl, hunit⟩ := hloc v hx hLamLeOne
    have hl := valuationIdentity_192 v s (natDegreeNeEval c 1 x y) b hLinearIndependentGt.point.2.1 hLinearIndependentGt.point.1.2.1 hlinImpl hunit hw
    have hB : ∀ P, (P = pp ∨ P = g ∨ P = h ∨ ∃ i a j, P = E i a j) →
        sumsTailGt n f Φ (fun q => ht q ≤ J) P →
        v.valuation F (eval ![x, y] P) ≤ v.valuation F (Polynomial.aeval x f ^ (2 * n ^ 2)) := by
      intro P hP hWP
      refine valuationBound_116 v n f Φ P x y (hTcardInProof_4 P hWP _ (by simp) fun q hq => hS q
        (hsub P hP q hq)) hΦ hx hy hfx
    refine withZeroBound_9 (v.valuation F) n (Polynomial.aeval x f) (eval ![x, y] pp)
      (eval ![x, y] g) (eval ![x, y] h) (eval ![x, y] A) (fun i a j => eval ![x, y] (E i a j))
      (natDegreeNeEval c 1 x y) hfx hfv (hB pp (Or.inl rfl) hWp) (hB g (Or.inr (Or.inl rfl)) hTotalDegreeLeG)
      (hB h (Or.inr (Or.inr (Or.inl rfl))) etaleInProof_14)
      (fun i a j => hB _ (Or.inr (Or.inr (Or.inr ⟨i, a, j, rfl⟩))) (withTopInProof_5 i a j)) hl ?_ ?_ ?_ ?_ ?_
    · have e := hZImpl _ hZ1
      simp only [map_sub, map_mul, map_pow, hu] at e
      exact sub_eq_zero.mp e
    · have e := hZImpl _ hZ2
      simp only [map_sub, map_mul, map_pow, map_sum, hu] at e
      linear_combination e
    · intro i a ha
      have e := hZImpl _ ((hAlgebraicIndependentGt i a).1 ha).1
      simp only [map_sub, map_mul, map_pow, hu, hl'] at e
      linear_combination e
    · intro i a ha
      have e := hZImpl _ ((hAlgebraicIndependentGt i a).1 ha).2
      simp only [map_sub, map_add, map_mul, map_pow, hu, hl'] at e
      linear_combination e
    · intro i a
      have e := hZImpl _ (hAlgebraicIndependentGt i a).2
      simp only [map_sub, map_mul, map_pow, hu] at e
      linear_combination e

theorem yEqRange_4 {K : Type} [Field K] (r : Polynomial K) (hr : r.Monic) (y : K)
    (hy : r.eval y = 0) (hy0 : y ≠ 0) :
    y = -∑ i ∈ Finset.range r.natDegree, r.coeff i * y⁻¹ ^ (r.natDegree - 1 - i) := by
  have hm : r.natDegree ≠ 0 := by
    intro h
    rw [hr.natDegree_eq_zero.mp h] at hy
    simp at hy
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hr.coeff_natDegree, one_mul] at hy
  have key : (∑ i ∈ Finset.range r.natDegree, r.coeff i * y⁻¹ ^ (r.natDegree - 1 - i)) *
      y ^ (r.natDegree - 1) = ∑ i ∈ Finset.range r.natDegree, r.coeff i * y ^ i := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ r.natDegree - 1 := by
      have := Finset.mem_range.mp hi
      omega
    obtain ⟨k, hk⟩ : ∃ k, r.natDegree - 1 = k + i := ⟨r.natDegree - 1 - i, by omega⟩
    rw [hk, Nat.add_sub_cancel, mul_assoc, pow_add, ← mul_assoc (y⁻¹ ^ k), ← mul_pow,
      inv_mul_cancel₀ hy0, one_pow, one_mul]
  have hs : ∑ i ∈ Finset.range r.natDegree, r.coeff i * y ^ i = -y ^ r.natDegree := by
    linear_combination hy
  rw [hs] at key
  have hpowImpl : y ^ r.natDegree = y * y ^ (r.natDegree - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hNeInProof : y ^ (r.natDegree - 1) ≠ 0 := pow_ne_zero _ hy0
  rw [hpowImpl] at key
  have := mul_right_cancel₀ hNeInProof (key.trans (neg_mul _ _).symm)
  rw [this, neg_neg]

theorem maxBound_75 {K : Type} [Field K] (v : AbsoluteValue K ℝ) (c y : K) (k : ℕ)
    (hy : 1 < v y) : max (v (c * y⁻¹ ^ k)) 1 ≤ max (v c) 1 := by
  have h1 : v (y⁻¹) ≤ 1 := by
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ hy.le
  refine max_le_max ?_ le_rfl
  rw [map_mul, map_pow]
  exact mul_le_of_le_one_right (v.nonneg c) (pow_le_one₀ (v.nonneg _) h1)

theorem natDegreePos_12 {K : Type} [Field K] (r : Polynomial K) (hr : r.Monic) (y : K)
    (hy : r.eval y = 0) : 0 < r.natDegree := by
  rcases Nat.eq_zero_or_pos r.natDegree with h | h
  · rw [hr.natDegree_eq_zero.mp h] at hy
    simp at hy
  · exact h

theorem maxLeRange_10 {K : Type} [Field K] (v : AbsoluteValue K ℝ) (r : Polynomial K)
    (hr : r.Monic) (y : K) (hy : r.eval y = 0) :
    max (v y) 1 ≤ ((Finset.range r.natDegree).card : ℝ) *
      ∏ i ∈ Finset.range r.natDegree, max (v (r.coeff i)) 1 := by
  have hm := natDegreePos_12 r hr y hy
  have hNeInProof : (Finset.range r.natDegree).Nonempty := Finset.nonempty_range_iff.mpr hm.ne'
  by_cases h : v y ≤ 1
  · rw [max_eq_right h]
    have h1 : (1 : ℝ) ≤ ((Finset.range r.natDegree).card : ℝ) := by
      rw [Finset.card_range]
      exact_mod_cast hm
    have h2 : (1 : ℝ) ≤ ∏ i ∈ Finset.range r.natDegree, max (v (r.coeff i)) 1 :=
      Finset.one_le_prod₀ fun _ _ => le_max_right _ _
    nlinarith
  · push Not at h
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [map_zero] at h
      linarith
    rw [yEqRange_4 r hr y hy hy0, map_neg_eq_map]
    refine (Finset.max_abv_sum_one_le v hNeInProof _).trans ?_
    gcongr _ * ∏ i ∈ _, ?_ with i hi
    exact maxBound_75 v _ y _ h

theorem maxLeRange_9 {K : Type} [Field K] (v : AbsoluteValue K ℝ)
    (hvImpl : IsNonarchimedean v) (r : Polynomial K) (hr : r.Monic) (y : K) (hy : r.eval y = 0) :
    max (v y) 1 ≤ ∏ i ∈ Finset.range r.natDegree, max (v (r.coeff i)) 1 := by
  by_cases h : v y ≤ 1
  · rw [max_eq_right h]
    exact Finset.one_le_prod₀ fun _ _ => le_max_right _ _
  · push Not at h
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [map_zero] at h
      linarith
    rw [yEqRange_4 r hr y hy hy0, map_neg_eq_map]
    refine (Finset.max_abv_sum_one_le_of_isNonarchimedean hvImpl _ _).trans ?_
    gcongr ∏ i ∈ _, ?_ with i hi
    exact maxBound_75 v _ y _ h

open AdmissibleAbsValues in
theorem mulHeightLeRange_2 {K : Type} [Field K] [AdmissibleAbsValues K] (r : Polynomial K)
    (hr : r.Monic) (y : K) (hy : r.eval y = 0) :
    mulHeight₁ y ≤ ((Finset.range r.natDegree).card : ℝ) ^ (totalWeight K) *
      ∏ i ∈ Finset.range r.natDegree, mulHeight₁ (r.coeff i) := by
  simp only [Height.mulHeight₁_eq, totalWeight]
  rw [Finset.prod_mul_distrib, ← Multiset.prod_replicate, ← Multiset.map_const,
    ← finprod_prod_comm _ _ (by fun_prop), ← Multiset.prod_map_prod, ← mul_assoc,
    ← Multiset.prod_map_mul]
  simp only [Function.const_apply]
  gcongr
  · exact finprod_nonneg fun _ ↦ by positivity
  · exact Multiset.prod_map_nonneg fun _ h ↦ by positivity
  · exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ by positivity) fun _ _ ↦
      maxLeRange_10 _ r hr y hy
  · exact finprod_le_finprod₀ (by fun_prop) (fun _ ↦ by grind) (by fun_prop) <|
      fun v ↦ maxLeRange_9 _ (isNonarchimedean _ v.prop) r hr y hy

theorem polynomialEqCoeff_15 {K : Type} [Field K] (r : Polynomial K) (i : ℕ) :
    (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) r).coeff (Finsupp.single 0 i) =
      r.coeff i := by
  rw [Polynomial.aeval_eq_sum_range, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_smul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial,
    smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    have hNeInProof : ¬ Finsupp.single (0 : Fin 2) k = Finsupp.single 0 i :=
      fun h => hk (Finsupp.single_injective 0 h)
    simp [hNeInProof]
  · intro hi
    rw [Finset.mem_range] at hi
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

theorem addLePow_237 (d D J : ℕ) (hd : 1 ≤ d) (hDBound : d ≤ D) : d + d * J ≤ (J + D) ^ 3 := by
  have h1 : d + d * J ≤ D * (J + D) := by nlinarith
  have h2 : D * (J + D) ≤ (J + D) * (J + D) := Nat.mul_le_mul_right _ (by omega)
  have h3 : (J + D) * (J + D) ≤ (J + D) ^ 3 := by
    have : 1 ≤ J + D := by omega
    calc (J + D) * (J + D) = (J + D) ^ 2 * 1 := by ring
      _ ≤ (J + D) ^ 2 * (J + D) := Nat.mul_le_mul_left _ this
      _ = (J + D) ^ 3 := by ring
  omega

theorem boundRangeBound_5 {F : Type} [Field F] [NumberField F] (n J : ℕ) (r : Polynomial F) (x : F)
    (hr : r.Monic) (hok : SubringLamCondition n F (fun q => ht q ≤ J) (Polynomial.aeval (X 0) r))
    (hx : Polynomial.aeval x r = 0) : ht x ≤ (J + boundRange n) ^ 3 := by
  have hy : r.eval x = 0 := by simpa using hx
  have hd0Impl : 0 < r.natDegree := natDegreePos_12 r hr x hy
  have hDBound : r.natDegree ≤ boundRange n := by
    have hmem : Finsupp.single (0 : Fin 2) r.natDegree ∈
        (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) F) r).support := by
      rw [MvPolynomial.mem_support_iff, polynomialEqCoeff_15, hr.coeff_natDegree]
      exact one_ne_zero
    have h := MvPolynomial.le_totalDegree hmem
    simp only [Finsupp.sum_single_index] at h
    exact h.trans hok.1
  have hN : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hJImpl : ∀ i, logHeight₁ (r.coeff i) ≤ J * finrank ℚ F := by
    intro i
    have h := hok.2 (Finsupp.single 0 i)
    rw [polynomialEqCoeff_15] at h
    unfold ht at h
    rwa [div_le_iff₀ hN] at h
  have hm := mulHeightLeRange_2 r hr x hy
  rw [Finset.card_range, NumberField.totalWeight_eq_finrank] at hm
  have differentiableOnEqExp : logHeight₁ x ≤ finrank ℚ F * Real.log r.natDegree +
      ∑ i ∈ Finset.range r.natDegree, logHeight₁ (r.coeff i) := by
    have hpd : (0 : ℝ) < r.natDegree := by exact_mod_cast hd0Impl
    rw [Height.logHeight₁_eq_log_mulHeight₁]
    refine (Real.log_le_log (Height.mulHeight₁_pos _) hm).trans (le_of_eq ?_)
    rw [Real.log_mul (by positivity) (Finset.prod_ne_zero_iff.mpr fun i _ =>
      Height.mulHeight₁_ne_zero _), Real.log_pow, Real.log_prod (fun i _ =>
      Height.mulHeight₁_ne_zero _)]
    simp [Height.logHeight₁_eq_log_mulHeight₁]
  have hsum : ∑ i ∈ Finset.range r.natDegree, logHeight₁ (r.coeff i) ≤
      r.natDegree * (J * finrank ℚ F) := by
    refine (Finset.sum_le_sum fun i _ => hJImpl i).trans (le_of_eq ?_)
    simp
  have hLogEqBy : Real.log r.natDegree ≤ r.natDegree := Real.log_le_self (by positivity)
  have hnatImpl := addLePow_237 r.natDegree (boundRange n) J hd0Impl hDBound
  have hRealEqTrue : ((r.natDegree : ℕ) : ℝ) + r.natDegree * J ≤ ((J + boundRange n : ℕ) : ℝ) ^ 3 := by
    exact_mod_cast hnatImpl
  unfold ht
  rw [div_le_iff₀ hN]
  push_cast at hRealEqTrue
  nlinarith

theorem logLePosLog_9 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (α : F) (hα : α ≠ 0) (k : ℕ) (hvImpl : v.valuation F α ≤ WithZero.exp (-(k : ℤ))) :
    (k : ℝ) * Real.log (Ideal.absNorm v.asIdeal) ≤ Real.posLog (FinitePlace.mk v α⁻¹) := by
  have hN := NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v
  have hmono := WithZeroMulInt.toNNReal_strictMono hN
  have h1 : FinitePlace.mk v α ≤ ((Ideal.absNorm v.asIdeal : NNReal) : ℝ) ^ (-(k : ℤ)) := by
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding']
    have h2 := hmono.monotone hvImpl
    have h3 : WithZeroMulInt.toNNReal hN.ne_zero (WithZero.exp (-(k : ℤ))) =
        (Ideal.absNorm v.asIdeal : NNReal) ^ (-(k : ℤ)) := by
      rw [WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
      rw [WithZero.toAdd_unzero_eq_log, WithZero.log_exp]
    rw [h3] at h2
    exact_mod_cast h2
  have hpos : 0 < FinitePlace.mk v α := (FinitePlace.pos_iff).mpr hα
  have hNpos : (0 : ℝ) < ((Ideal.absNorm v.asIdeal : NNReal) : ℝ) := by
    have : (1 : ℝ) < ((Ideal.absNorm v.asIdeal : NNReal) : ℝ) := by exact_mod_cast hN
    linarith
  have h4 : Real.log (FinitePlace.mk v α) ≤ -((k : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) := by
    have := Real.log_le_log hpos h1
    rw [Real.log_zpow] at this
    push_cast at this ⊢
    linarith
  rw [map_inv₀]
  calc (k : ℝ) * Real.log (Ideal.absNorm v.asIdeal) ≤ Real.log (FinitePlace.mk v α)⁻¹ := by
        rw [Real.log_inv]; linarith
    _ ≤ Real.posLog (FinitePlace.mk v α)⁻¹ := by rw [Real.posLog_apply]; exact le_max_right _ _

theorem countLeLogHeight_5 {F : Type} [Field F] [NumberField F] (R : HeightOneSpectrum (𝓞 F) → Prop)
    (α : F) (hα : α ≠ 0) (k : ℕ) :
    k * count (fun v : HeightOneSpectrum (𝓞 F) =>
      R v ∧ v.valuation F α ≤ WithZero.exp (-(k : ℤ))) ≤ logHeight₁ α := by
  set g : HeightOneSpectrum (𝓞 F) → ℝ := fun v => Real.posLog (FinitePlace.mk v α⁻¹) with hg
  have hDivNonnegIdentity_2 : ∀ v, 0 ≤ g v := fun v => Real.posLog_nonneg
  have hSupportEqBy_3 : (Function.support g).Finite := by
    have hfin : (Function.mulSupport fun w : FinitePlace F => w α⁻¹).Finite :=
      FinitePlace.hasFiniteMulSupport (inv_ne_zero hα)
    refine (hfin.preimage (f := FinitePlace.mk)
      (fun a _ b _ h => FinitePlace.mk_eq_iff.mp h)).subset ?_
    intro v hvImpl
    simp only [Function.mem_support, Set.mem_preimage, Function.mem_mulSupport] at hvImpl ⊢
    intro h1
    apply hvImpl
    show Real.posLog (FinitePlace.mk v α⁻¹) = 0
    rw [h1, Real.posLog_one]
  have hLogHeightEqBy_16 : ∑ᶠ v, g v ≤ logHeight₁ α := by
    rw [← logHeight₁_inv α, NumberField.logHeight₁_eq]
    have h1 : ∑ᶠ v, g v = ∑ᶠ w : FinitePlace F, Real.posLog (w α⁻¹) :=
      finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
        (f := fun w : FinitePlace F => Real.posLog (w α⁻¹))
    rw [h1]
    exact le_add_of_nonneg_left
      (Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using zero_le_logHeight₁ α
  have hsub : {v | R v ∧ v.valuation F α ≤ WithZero.exp (-(k : ℤ))} ⊆ Function.support g := by
    rintro v ⟨-, hvImpl⟩
    have h1 := logLePosLog_9 v α hα k hvImpl
    have h2 : 0 < (k : ℝ) * Real.log (Ideal.absNorm v.asIdeal) := by
      apply mul_pos (by exact_mod_cast hk)
      apply Real.log_pos
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
    exact (lt_of_lt_of_le h2 h1).ne'
  have hsfin := hSupportEqBy_3.subset hsub
  have hsum : ∑ᶠ v, g v = ∑ v ∈ hSupportEqBy_3.toFinset, g v :=
    finsum_eq_sum_of_support_subset g (by simp)
  unfold count
  rw [show (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : R v ∧ v.valuation F α ≤ WithZero.exp (-(k : ℤ))),
      Real.log (Ideal.absNorm v.asIdeal)) =
      ∑ v ∈ hsfin.toFinset, Real.log (Ideal.absNorm v.asIdeal) from
    finsum_mem_eq_finite_toFinset_sum _ hsfin, Finset.mul_sum]
  calc ∑ v ∈ hsfin.toFinset, (k : ℝ) * Real.log (Ideal.absNorm v.asIdeal)
      ≤ ∑ v ∈ hsfin.toFinset, g v :=
        Finset.sum_le_sum fun v hvImpl =>
          logLePosLog_9 v α hα k ((Set.Finite.mem_toFinset _).mp hvImpl).2
    _ ≤ ∑ v ∈ hSupportEqBy_3.toFinset, g v :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun v hvImpl => (Set.Finite.mem_toFinset _).mpr (hsub ((Set.Finite.mem_toFinset _).mp hvImpl)))
          (fun v _ _ => hDivNonnegIdentity_2 v)
    _ ≤ logHeight₁ α := hsum ▸ hLogHeightEqBy_16

theorem withZeroIff_2 (a : WithZero (Multiplicative ℤ)) (ha : a ≠ 0) :
    a⁻¹ ≤ WithZero.exp (-((1 : ℕ) : ℤ)) ↔ 1 < a := by
  rw [← WithZero.exp_log ha, ← WithZero.exp_neg, ← WithZero.exp_zero (M := ℤ),
    WithZero.exp_le_exp, WithZero.exp_lt_exp]
  omega

theorem countBound_8 {F : Type} [Field F] [NumberField F]
    (P Q : HeightOneSpectrum (𝓞 F) → Prop) (hQ : {v | Q v}.Finite) (h : ∀ v, P v → Q v) :
    count P ≤ count Q := by
  have hP : {v | P v}.Finite := hQ.subset fun v hvImpl => h v hvImpl
  unfold count
  change ∑ᶠ (v) (_ : v ∈ {v | P v}), Real.log (Ideal.absNorm v.asIdeal) ≤
    ∑ᶠ (v) (_ : v ∈ {v | Q v}), Real.log (Ideal.absNorm v.asIdeal)
  rw [finsum_mem_eq_finite_toFinset_sum _ hP, finsum_mem_eq_finite_toFinset_sum _ hQ]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Set.Finite.toFinset_subset_toFinset.mpr fun v hvImpl => h v hvImpl)
    fun v _ _ => Real.log_natCast_nonneg _

theorem countBound_7 {F : Type} [Field F] [NumberField F]
    (P Q : HeightOneSpectrum (𝓞 F) → Prop) (hP : {v | P v}.Finite) (hQ : {v | Q v}.Finite) :
    count (fun v => P v ∨ Q v) ≤ count P + count Q := by
  have e := finsum_mem_union_inter (f := fun v : HeightOneSpectrum (𝓞 F) =>
    Real.log (Ideal.absNorm v.asIdeal)) hP hQ
  have h0 : 0 ≤ ∑ᶠ (v) (_ : v ∈ {v | P v} ∩ {v | Q v}), Real.log (Ideal.absNorm v.asIdeal) :=
    finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  unfold count
  exact (le_add_of_nonneg_right h0).trans e.le

theorem countBound_9 {F : Type} [Field F] [NumberField F]
    (P : F → HeightOneSpectrum (𝓞 F) → Prop) (S : Finset F)
    (hP : ∀ q ∈ S, {v | P q v}.Finite) :
    count (fun v => ∃ q ∈ S, P q v) ≤ ∑ q ∈ S, count (P q) := by
  induction S using Finset.induction_on with
  | empty => unfold count; simp
  | insert a S ha ih =>
    have e : (fun v => ∃ q ∈ insert a S, P q v) = fun v => P a v ∨ ∃ q ∈ S, P q v := by
      funext v; simp only [Finset.exists_mem_insert]
    have hS : {v | ∃ q ∈ S, P q v}.Finite :=
      (Set.Finite.biUnion S.finite_toSet fun q hq => hP q (Finset.mem_insert_of_mem hq)).subset
        fun v ⟨q, hq, hvImpl⟩ => Set.mem_biUnion (Finset.mem_coe.mpr hq) hvImpl
    rw [e, Finset.sum_insert ha]
    exact (countBound_7 _ _ (hP a (Finset.mem_insert_self a S)) hS).trans
      (add_le_add le_rfl (ih fun q hq => hP q (Finset.mem_insert_of_mem hq)))

theorem countLeLogHeight_4 {F : Type} [Field F] [NumberField F]
    (R : HeightOneSpectrum (𝓞 F) → Prop) (q : F) :
    count (fun v : HeightOneSpectrum (𝓞 F) => R v ∧ 1 < v.valuation F q) ≤ logHeight₁ q := by
  by_cases hq : q = 0
  · subst hq
    have h0 : count (fun v : HeightOneSpectrum (𝓞 F) => R v ∧ 1 < v.valuation F (0 : F)) = 0 := by
      unfold count; simp
    rw [h0, logHeight₁_eq_log_mulHeight₁]
    exact Real.log_nonneg (one_le_mulHeight₁ _)
  · have hH := countLeLogHeight_5 R q⁻¹ (inv_ne_zero hq) 1
    rw [logHeight₁_inv] at hH
    have e : (fun v : HeightOneSpectrum (𝓞 F) =>
        R v ∧ v.valuation F q⁻¹ ≤ WithZero.exp (-((1 : ℕ) : ℤ))) =
        fun v => R v ∧ 1 < v.valuation F q := by
      funext v
      rw [map_inv₀, withZeroIff_2 _ ((Valuation.ne_zero_iff _).mpr hq)]
    rw [e, Nat.cast_one, one_mul] at hH
    exact hH

theorem countBound_6 {F : Type} [Field F] [NumberField F] (R : HeightOneSpectrum (𝓞 F) → Prop)
    (S : Finset F) (s : Fin 4 → F) :
    count (fun v : HeightOneSpectrum (𝓞 F) => R v ∧ ∃ q ∈ S, 1 < v.valuation F q) ≤
      ∑ q ∈ S, logHeight₁ q ∧
    ((∀ i, s i ≠ 0) → count (fun v : HeightOneSpectrum (𝓞 F) => R v ∧ ∃ i j,
      (∀ k, v.valuation F (s k) ≤ v.valuation F (s j)) ∧ v.valuation F (s i / s j) < 1 ∧
        WithZero.exp (-7 : ℤ) < v.valuation F (s i / s j)) ≤ countHeightOneSpectrum s) := by
  refine ⟨?_, fun hs => ?_⟩
  · calc count (fun v : HeightOneSpectrum (𝓞 F) => R v ∧ ∃ q ∈ S, 1 < v.valuation F q)
          = count (fun v : HeightOneSpectrum (𝓞 F) => ∃ q ∈ S, R v ∧ 1 < v.valuation F q) := by
            congr 1; funext v; apply propext; constructor
            · rintro ⟨hR, q, hq, h⟩; exact ⟨q, hq, hR, h⟩
            · rintro ⟨q, hq, hR, h⟩; exact ⟨hR, q, hq, h⟩
      _ ≤ ∑ q ∈ S, count (fun v : HeightOneSpectrum (𝓞 F) => R v ∧ 1 < v.valuation F q) :=
            countBound_9 (fun q v => R v ∧ 1 < v.valuation F q) S fun q _ =>
              (HeightOneSpectrum.Support.finite (𝓞 F) q).subset fun v h => h.2
      _ ≤ ∑ q ∈ S, logHeight₁ q := Finset.sum_le_sum fun q _ => countLeLogHeight_4 R q
  · have hfin : {v : HeightOneSpectrum (𝓞 F) | ∃ i j,
        (∀ k, v.valuation F (s k) ≤ v.valuation F (s j)) ∧ v.valuation F (s i / s j) < 1 ∧
          WithZero.exp (-7 : ℤ) < v.valuation F (s i / s j)}.Finite := by
      refine (Set.finite_iUnion fun i : Fin 4 => Set.finite_iUnion fun j : Fin 4 =>
        HeightOneSpectrum.Support.finite (𝓞 F) (s j / s i)).subset ?_
      rintro v ⟨i, j, -, hlt, -⟩
      refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, ?_⟩⟩
      show 1 < v.valuation F (s j / s i)
      exact ((v.valuation F).one_lt_val_iff (div_ne_zero (hs j) (hs i))).mpr (by rwa [inv_div])
    unfold countHeightOneSpectrum
    exact countBound_8 _ _ hfin fun v h => h.2

theorem countEqHeightOneSpectrum {F : Type} [Field F] [NumberField F] (R : HeightOneSpectrum (𝓞 F) → Prop)
    [DecidablePred R] :
    count R = ∑ᶠ v : HeightOneSpectrum (𝓞 F),
      if R v then Real.log (Ideal.absNorm v.asIdeal) else 0 := by
  unfold count
  exact finsum_congr fun v => finsum_eq_if

theorem heightOneSpectrumLtValuation_6 {F : Type} [Field F] [NumberField F] (x z : F) (hz : z ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | 1 < v.valuation F x ∨ v.valuation F z < 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) x).union
    (HeightOneSpectrum.Support.finite (𝓞 F) z⁻¹)).subset ?_
  intro v hvImpl
  rcases hvImpl with h | h
  · exact Or.inl h
  · right
    show 1 < v.valuation F z⁻¹
    rw [map_inv₀]
    have h0 : v.valuation F z ≠ 0 := (Valuation.ne_zero_iff _).mpr hz
    exact one_lt_inv₀ (zero_lt_iff.mpr h0) |>.mpr h

theorem countBound_10 {F : Type} [Field F] [NumberField F] (x z : F) (hz : z ≠ 0)
    (Q₁ Q₂ Q₃ Q₄ : HeightOneSpectrum (𝓞 F) → Prop)
    (h : ∀ v, (1 < v.valuation F x ∨ v.valuation F z < 1) → Q₁ v ∨ Q₂ v ∨ Q₃ v ∨ Q₄ v) :
    count (fun v : HeightOneSpectrum (𝓞 F) => 1 < v.valuation F x ∨ v.valuation F z < 1) ≤
      count (fun v : HeightOneSpectrum (𝓞 F) => (1 < v.valuation F x ∨ v.valuation F z < 1) ∧ Q₁ v) +
      count (fun v : HeightOneSpectrum (𝓞 F) => (1 < v.valuation F x ∨ v.valuation F z < 1) ∧ Q₂ v) +
      count (fun v : HeightOneSpectrum (𝓞 F) => (1 < v.valuation F x ∨ v.valuation F z < 1) ∧ Q₃ v) +
      count (fun v : HeightOneSpectrum (𝓞 F) => (1 < v.valuation F x ∨ v.valuation F z < 1) ∧ Q₄ v) := by
  classical
  have hfin := heightOneSpectrumLtValuation_6 x z hz
  simp only [countEqHeightOneSpectrum]
  have hsupp : ∀ g : HeightOneSpectrum (𝓞 F) → ℝ,
      (∀ v, ¬ (1 < v.valuation F x ∨ v.valuation F z < 1) → g v = 0) →
      (Function.support g).Finite := fun g hg =>
    hfin.subset fun v hvImpl => by
      by_contra hn
      exact hvImpl (hg v hn)
  have hQ : ∀ Q : HeightOneSpectrum (𝓞 F) → Prop, (Function.support fun v =>
      if (1 < v.valuation F x ∨ v.valuation F z < 1) ∧ Q v then
        Real.log (Ideal.absNorm v.asIdeal) else 0).Finite := fun Q =>
    hsupp _ fun v hvImpl => if_neg fun h => hvImpl h.1
  have hUnionIdentity_3 := ((hQ Q₁).union (hQ Q₂)).subset (Function.support_add _ _)
  have hUnionIdentity_13 := (hUnionIdentity_3.union (hQ Q₃)).subset (Function.support_add _ _)
  have hUnionIdentity_16 := (hUnionIdentity_13.union (hQ Q₄)).subset (Function.support_add _ _)
  have e1 := finsum_add_distrib (hQ Q₁) (hQ Q₂)
  have e2 := finsum_add_distrib hUnionIdentity_3 (hQ Q₃)
  have e3Impl := finsum_add_distrib hUnionIdentity_13 (hQ Q₄)
  beta_reduce at e1 e2 e3Impl
  rw [← e1, ← e2, ← e3Impl]
  refine finsum_le_finsum (hsupp _ fun v hvImpl => if_neg hvImpl) hUnionIdentity_16 ?_
  intro v
  have hL : 0 ≤ Real.log (Ideal.absNorm v.asIdeal) := Real.log_natCast_nonneg _
  by_cases hvImpl : 1 < v.valuation F x ∨ v.valuation F z < 1
  · rcases h v hvImpl with h1 | h1 | h1 | h1 <;> simp only [hvImpl, true_and] <;>
      split_ifs <;> first | contradiction | linarith
  · simp only [hvImpl, false_and, ite_false]
    norm_num

theorem maxHeight {K : Type*} [Field K] [Height.AdmissibleAbsValues K] {ι : Type*}
    (t : K) (s : Finset ι) (u : ι → K) (C : ℝ) (hC : 0 ≤ C)
    (hExpBound_8 : ∀ v ∈ Height.AdmissibleAbsValues.archAbsVal (K := K),
      max (v t) 1 ≤ C * ∏ i ∈ s, max (v (u i)) 1)
    (hnon : ∀ v ∈ Height.AdmissibleAbsValues.nonarchAbsVal (K := K),
      max (v t) 1 ≤ ∏ i ∈ s, max (v (u i)) 1) :
    Height.mulHeight₁ t ≤ C ^ Height.totalWeight K * ∏ i ∈ s, Height.mulHeight₁ (u i) := by
  simp only [Height.mulHeight₁_eq, Height.totalWeight]
  rw [Finset.prod_mul_distrib, ← Multiset.prod_replicate, ← Multiset.map_const,
    ← finprod_prod_comm _ _ (by fun_prop), ← Multiset.prod_map_prod, ← mul_assoc,
    ← Multiset.prod_map_mul]
  simp only [Function.const_apply]
  gcongr
  · exact finprod_nonneg fun _ ↦ by positivity
  · exact Multiset.prod_map_nonneg fun _ h ↦ by positivity
  · exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ by positivity) fun v hvImpl ↦ hExpBound_8 v hvImpl
  · exact finprod_le_finprod₀ (by fun_prop) (fun _ ↦ by positivity) (by fun_prop)
      fun v ↦ hnon v.1 v.2

theorem eqNatOrNegApplyNatLeSelfLe {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (z : ℤ) :
    v (z : K) ≤ |(z : ℝ)| := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · simpa using v.apply_nat_le_self k
  · simpa using v.apply_nat_le_self k

theorem oneBound_417 {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hvImpl : IsNonarchimedean v) (z : ℤ) : v (z : K) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (by simp) (by simp) (by simp) hvImpl

theorem sumLeB_15 {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hvImpl : IsNonarchimedean v) {ι : Type*} (s : Finset ι) (g : ι → K) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ i ∈ s, v (g i) ≤ B) : v (∑ i ∈ s, g i) ≤ B :=
  (IsNonarchimedean.apply_sum_le hvImpl).trans (Real.iSup_le (fun i ↦ h i.1 i.2) hB)

theorem addLeTotalDegree_10 {R : Type*} [CommSemiring R] (A : MvPolynomial (Fin 2) R)
    (m : Fin 2 →₀ ℕ) (hm : m ∈ A.support) : m 0 + m 1 ≤ A.totalDegree := by
  have h := MvPolynomial.le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h

theorem supportLePow_4 {R : Type*} [CommSemiring R] (K : ℕ) (A : MvPolynomial (Fin 2) R)
    (hdegImpl : A.totalDegree ≤ K) : A.support.card ≤ (K + 1) ^ 2 := by
  have hinj : Set.InjOn (fun m : Fin 2 →₀ ℕ ↦ (m 0, m 1)) (A.support : Set (Fin 2 →₀ ℕ)) := by
    intro m _ m' _ h
    have h0 : m 0 = m' 0 := congrArg Prod.fst h
    have h1 : m 1 = m' 1 := congrArg Prod.snd h
    ext i
    fin_cases i
    · exact h0
    · exact h1
  calc A.support.card ≤ (Finset.range (K + 1) ×ˢ Finset.range (K + 1)).card :=
        Finset.card_le_card_of_injOn _ (fun m hm ↦ by
          have h := addLeTotalDegree_10 A m hm
          simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
          omega) hinj
    _ = (K + 1) ^ 2 := by simp [sq]

theorem powBoundInProof_1528 {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (x y : K) (M : ℝ)
    (D a b : ℕ) (hM : 1 ≤ M) (hx : v x ≤ M) (hy : M < v y) (hdegImpl : a + b ≤ D)
    (h1 : b + 1 ≤ D) : v (x ^ a * y ^ b) ≤ M * v y ^ (D - 1) := by
  rw [map_mul, map_pow, map_pow]
  have hy1 : 1 ≤ v y := hM.trans hy.le
  rcases Nat.eq_zero_or_pos a with h0 | h0
  · rw [h0, pow_zero, one_mul]
    calc v y ^ b ≤ v y ^ (D - 1) := pow_le_pow_right₀ hy1 (by omega)
      _ ≤ M * v y ^ (D - 1) := le_mul_of_one_le_left (by positivity) hM
  · calc v x ^ a * v y ^ b ≤ M ^ a * v y ^ b := by gcongr
      _ = M * (M ^ (a - 1) * v y ^ b) := by
          rw [← mul_assoc, ← pow_succ']
          congr 2
          omega
      _ ≤ M * (v y ^ (a - 1) * v y ^ b) := by gcongr
      _ = M * v y ^ (a - 1 + b) := by rw [pow_add]
      _ ≤ M * v y ^ (D - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy1 (by omega)) (by positivity)

theorem aevalEqSupport_11 {K : Type*} [Field K] (Ψ : MvPolynomial (Fin 2) ℤ) (x y : K) :
    aeval ![x, y] Ψ = ∑ m ∈ Ψ.support, (Ψ.coeff m : K) * (x ^ m 0 * y ^ m 1) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [Fin.prod_univ_two]

theorem topEqCoeff_2 (Ψ : MvPolynomial (Fin 2) ℤ) :
    (top Ψ).coeff Ψ.totalDegree = (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) : ℚ) := by
  rw [top, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff]
  set D := Ψ.totalDegree
  have htermImpl : ∀ d : Fin 2 →₀ ℕ, (algebraMap ℤ (Polynomial ℚ)
      ((homogeneousComponent D Ψ).coeff d) *
        ∏ i, (![1, Polynomial.X] : Fin 2 → Polynomial ℚ) i ^ d i).coeff D =
      if d 1 = D then ((homogeneousComponent D Ψ).coeff d : ℚ) else 0 := by
    intro d
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul]
    rw [show algebraMap ℤ (Polynomial ℚ) ((homogeneousComponent D Ψ).coeff d) =
      Polynomial.C (((homogeneousComponent D Ψ).coeff d : ℤ) : ℚ) by simp,
      Polynomial.coeff_C_mul_X_pow]
    split_ifs with h1 h2 h2 <;> first | rfl | omega
  simp only [htermImpl]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hs : ∀ d ∈ (homogeneousComponent D Ψ).support, d 1 = D → d = Finsupp.single 1 D := by
    intro d hd h1
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at hd
    split_ifs at hd with hdegImpl
    · rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hdegImpl
      ext i
      fin_cases i <;> simp <;> omega
    · exact absurd rfl hd
  rw [Finset.sum_eq_single (Finsupp.single 1 D)]
  · rw [MvPolynomial.coeff_homogeneousComponent]
    simp [Finsupp.degree_eq_sum]
  · intro d hd hNeInProof
    rw [Finset.mem_filter] at hd
    exact absurd (hs d hd.1 hd.2) hNeInProof
  · intro h
    rw [Finset.mem_filter, not_and] at h
    by_cases hm : Finsupp.single 1 D ∈ (homogeneousComponent D Ψ).support
    · exact absurd (by simp) (h hm)
    · rw [MvPolynomial.notMem_support_iff] at hm
      rw [hm]
      simp

theorem coeffNeZero_28 {K : Type} [Field K] (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ)
    (c : Fin 4 → Fin 3 → ℤ) (s : Fin 4 → K) (b x y : K) (hF : Frame n Ψ c s b x y) :
    Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) ≠ 0 := by
  intro h0
  have htop := topEqCoeff_2 Ψ
  rw [h0, Int.cast_zero] at htop
  have hnatImpl := hF.inf.1
  by_cases ht : top Ψ = 0
  · rw [ht, Polynomial.natDegree_zero] at hnatImpl
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hnatImpl.symm
    have h00Impl : Ψ.coeff 0 = 0 := by
      rw [← hnatImpl, Finsupp.single_zero] at h0
      exact h0
    rw [h00Impl, map_zero] at hC
    have hirr := hF.vanishingIdealEqIdeal
    rw [hC, map_zero] at hirr
    exact not_irreducible_zero hirr
  · have hl := Polynomial.leadingCoeff_ne_zero.mpr ht
    rw [Polynomial.leadingCoeff, hnatImpl, htop] at hl
    exact hl rfl

theorem maxBound_81 {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (e n : ℕ)
    (hvImpl : ∀ (s : Finset (Fin 2 →₀ ℕ)) (g : (Fin 2 →₀ ℕ) → K) (B : ℝ), 0 ≤ B →
      (∀ i ∈ s, v (g i) ≤ B) → v (∑ i ∈ s, g i) ≤ (s.card : ℝ) ^ e * B)
    (Ψ : MvPolynomial (Fin 2) ℤ) (hc : ∀ m, v (Ψ.coeff m : K) ≤ (2 ^ n : ℝ) ^ e)
    (hTotalDegreeLeN_2 : Ψ.totalDegree ≤ n) (x y : K)
    (hlam : (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) : K) ≠ 0) (hΨ : aeval ![x, y] Ψ = 0) :
    max (v y) 1 ≤ (((n : ℝ) + 1) ^ 2 * 2 ^ n) ^ e * max (v x) 1 *
      max (v (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) : K)⁻¹) 1 := by
  set D := Ψ.totalDegree with hD
  set M := max (v x) 1 with hMdefImpl
  set S : ℝ := (((n : ℝ) + 1) ^ 2 * 2 ^ n) ^ e with hSdef
  have hM1 : 1 ≤ M := le_max_right _ _
  have hn0Impl : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hS1 : 1 ≤ S := one_le_pow₀ (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith)) (one_le_pow₀ (by norm_num)))
  have hL1Impl : 1 ≤ max (v (Ψ.coeff (Finsupp.single 1 D) : K)⁻¹) 1 := le_max_right _ _
  have hMaxEqBy_35 : M ≤ S * M * max (v (Ψ.coeff (Finsupp.single 1 D) : K)⁻¹) 1 := by
    calc M = 1 * M * 1 := by ring
      _ ≤ _ := by gcongr
  by_cases toExtInProof_19 : v y ≤ M
  · exact max_le (toExtInProof_19.trans hMaxEqBy_35) (hM1.trans hMaxEqBy_35)
  push Not at toExtInProof_19
  have hy1 : 1 ≤ v y := hM1.trans toExtInProof_19.le
  have hmem : Finsupp.single (1 : Fin 2) D ∈ Ψ.support := by
    rw [MvPolynomial.mem_support_iff]
    intro h
    apply hlam
    rw [h, Int.cast_zero]
  rw [aevalEqSupport_11, ← Finset.add_sum_erase _ _ hmem] at hΨ
  simp only [Finsupp.single_apply, Fin.isValue, one_ne_zero, ↓reduceIte,
    pow_zero, one_mul] at hΨ
  have hT : ∀ m ∈ Ψ.support.erase (Finsupp.single 1 D), m 0 + m 1 ≤ D ∧ m 1 + 1 ≤ D := by
    intro m hm
    have hNeInProof := Finset.ne_of_mem_erase hm
    have hdegImpl := addLeTotalDegree_10 Ψ m (Finset.mem_of_mem_erase hm)
    refine ⟨hdegImpl, ?_⟩
    by_contra hlt
    apply hNeInProof
    ext i
    fin_cases i <;> simp <;> omega
  have hD1 : 1 ≤ D := by
    by_contra h0
    have hR : ∑ m ∈ Ψ.support.erase (Finsupp.single 1 D),
        (Ψ.coeff m : K) * (x ^ m 0 * y ^ m 1) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ absurd (hT m hm).2 (by omega)
    rw [hR, add_zero, show D = 0 by omega, pow_zero, mul_one] at hΨ
    exact hlam (by rw [show D = 0 by omega]; exact hΨ)
  have hcard : ((Ψ.support.erase (Finsupp.single 1 D)).card : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
    have h1 := Finset.card_erase_le (s := Ψ.support) (a := Finsupp.single 1 D)
    have h2 := supportLePow_4 n Ψ hTotalDegreeLeN_2
    exact_mod_cast h1.trans h2
  have hR : v (∑ m ∈ Ψ.support.erase (Finsupp.single 1 D), (Ψ.coeff m : K) * (x ^ m 0 * y ^ m 1))
      ≤ S * (M * v y ^ (D - 1)) := by
    have hB : 0 ≤ (2 ^ n : ℝ) ^ e * (M * v y ^ (D - 1)) := by positivity
    refine (hvImpl _ _ _ hB fun m hm ↦ ?_).trans ?_
    · rw [map_mul]
      exact mul_le_mul (hc m) (powBoundInProof_1528 v x y M D _ _ hM1 (le_max_left _ _) toExtInProof_19
        (hT m hm).1 (hT m hm).2) (by positivity) (by positivity)
    · rw [hSdef, mul_pow, ← mul_assoc]
      gcongr
  have hLamNonneg_2 : 0 < v (Ψ.coeff (Finsupp.single 1 D) : K) := v.pos hlam
  have heq : v (Ψ.coeff (Finsupp.single 1 D) : K) * v y ^ D =
      v (∑ m ∈ Ψ.support.erase (Finsupp.single 1 D), (Ψ.coeff m : K) * (x ^ m 0 * y ^ m 1)) := by
    rw [← map_pow, ← map_mul, eq_neg_of_add_eq_zero_left hΨ, AbsoluteValue.map_neg]
  have hyDImpl : v y ^ D = v y * v y ^ (D - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hpos : 0 < v y ^ (D - 1) := by positivity
  have key : v (Ψ.coeff (Finsupp.single 1 D) : K) * v y ≤ S * M := by
    have h := heq ▸ hR
    rw [hyDImpl] at h
    nlinarith
  have hinv : v (Ψ.coeff (Finsupp.single 1 D) : K)⁻¹ = (v (Ψ.coeff (Finsupp.single 1 D) : K))⁻¹ :=
    map_inv₀ v _
  rw [max_eq_left hy1]
  calc v y = (v (Ψ.coeff (Finsupp.single 1 D) : K) * v y) *
        (v (Ψ.coeff (Finsupp.single 1 D) : K))⁻¹ := by field_simp
    _ ≤ S * M * (v (Ψ.coeff (Finsupp.single 1 D) : K))⁻¹ := by gcongr
    _ ≤ S * M * max (v (Ψ.coeff (Finsupp.single 1 D) : K)⁻¹) 1 := by
        rw [hinv]
        gcongr
        exact le_max_left _ _

theorem maxLeSupport_2 {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (e : ℕ)
    (hvImpl : ∀ (s : Finset (Fin 2 →₀ ℕ)) (g : (Fin 2 →₀ ℕ) → K) (B : ℝ), 0 ≤ B →
      (∀ i ∈ s, v (g i) ≤ B) → v (∑ i ∈ s, g i) ≤ (s.card : ℝ) ^ e * B)
    (A : MvPolynomial (Fin 2) K) (x y : K) :
    max (v (eval ![x, y] A)) 1 ≤ ((A.support.card : ℝ) + 1) ^ e *
      (∏ m ∈ A.support, max (v (A.coeff m)) 1) * max (max (v x) (v y)) 1 ^ A.totalDegree := by
  set N := max (max (v x) (v y)) 1 with hXIdentity_2
  set P := ∏ m ∈ A.support, max (v (A.coeff m)) 1 with hPdef
  have hN1 : 1 ≤ N := le_max_right _ _
  have hP1 : 1 ≤ P := Finset.one_le_prod₀ fun _ _ ↦ le_max_right _ _
  have hc0 : (0 : ℝ) ≤ A.support.card := Nat.cast_nonneg _
  have hc1 : 1 ≤ ((A.support.card : ℝ) + 1) ^ e := one_le_pow₀ (by linarith)
  have hB : 0 ≤ P * N ^ A.totalDegree := by positivity
  have hsum : v (eval ![x, y] A) ≤ (A.support.card : ℝ) ^ e * (P * N ^ A.totalDegree) := by
    rw [MvPolynomial.eval_eq']
    refine hvImpl _ _ _ hB fun m hm ↦ ?_
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [map_mul, map_mul, map_pow, map_pow]
    have hdegImpl := addLeTotalDegree_10 A m hm
    have hxNImpl : v x ≤ N := (le_max_left _ _).trans (le_max_left _ _)
    have minpolyInProof_4 : v y ≤ N := (le_max_right _ _).trans (le_max_left _ _)
    calc v (A.coeff m) * (v x ^ m 0 * v y ^ m 1) ≤ P * (N ^ m 0 * N ^ m 1) := by
          gcongr
          exact Finset.le_prod_max_one hm fun m ↦ v (A.coeff m)
      _ = P * N ^ (m 0 + m 1) := by rw [pow_add]
      _ ≤ P * N ^ A.totalDegree :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN1 hdegImpl) (by positivity)
  refine max_le ?_ ?_
  · calc v (eval ![x, y] A) ≤ (A.support.card : ℝ) ^ e * (P * N ^ A.totalDegree) := hsum
      _ ≤ ((A.support.card : ℝ) + 1) ^ e * (P * N ^ A.totalDegree) := by
          gcongr
          linarith
      _ = _ := by ring
  · calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ _ := by
          gcongr
          exact one_le_pow₀ hN1

theorem maxIdentity_207 (a : ℝ) (ha : 0 ≤ a) (k : ℕ) : max a 1 ^ k = max (a ^ k) 1 := by
  rcases le_total a 1 with h | h
  · rw [max_eq_right h, one_pow, max_eq_right (pow_le_one₀ ha h)]
  · rw [max_eq_left h, max_eq_left (one_le_pow₀ h)]

theorem maxLeSupport_3 {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (e n : ℕ)
    (hvImpl : ∀ (s : Finset (Fin 2 →₀ ℕ)) (g : (Fin 2 →₀ ℕ) → K) (B : ℝ), 0 ≤ B →
      (∀ i ∈ s, v (g i) ≤ B) → v (∑ i ∈ s, g i) ≤ (s.card : ℝ) ^ e * B)
    (Ψ : MvPolynomial (Fin 2) ℤ) (hc : ∀ m, v (Ψ.coeff m : K) ≤ (2 ^ n : ℝ) ^ e)
    (hTotalDegreeLeN_2 : Ψ.totalDegree ≤ n) (x y : K)
    (hlam : (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) : K) ≠ 0) (hΨ : aeval ![x, y] Ψ = 0)
    (A : MvPolynomial (Fin 2) K) :
    max (v (eval ![x, y] A)) 1 ≤ (((A.support.card : ℝ) + 1) *
        (((n : ℝ) + 1) ^ 2 * 2 ^ n) ^ A.totalDegree) ^ e *
      (max (v (x ^ A.totalDegree)) 1 *
        (max (v ((Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) : K)⁻¹ ^ A.totalDegree)) 1 *
          ∏ m ∈ A.support, max (v (A.coeff m)) 1)) := by
  set k := A.totalDegree
  set w : K := (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) : K)⁻¹
  set T : ℝ := ((n : ℝ) + 1) ^ 2 * 2 ^ n
  set P := ∏ m ∈ A.support, max (v (A.coeff m)) 1
  have hn0Impl : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have coefficientNormInProof : 1 ≤ T ^ e := one_le_pow₀ (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith)) (one_le_pow₀ (by norm_num)))
  have hy := maxBound_81 v e n hvImpl Ψ hc hTotalDegreeLeN_2 x y hlam hΨ
  have hN : max (max (v x) (v y)) 1 ≤ T ^ e * max (v x) 1 * max (v w) 1 := by
    have hM1 : 1 ≤ max (v x) 1 := le_max_right _ _
    have hL1Impl : 1 ≤ max (v w) 1 := le_max_right _ _
    have hMaxEqBy_35 : max (v x) 1 ≤ T ^ e * max (v x) 1 * max (v w) 1 := by
      calc max (v x) 1 = 1 * max (v x) 1 * 1 := by ring
        _ ≤ _ := by gcongr
    refine max_le (max_le ((le_max_left _ _).trans hMaxEqBy_35) ((le_max_left _ _).trans hy)) ?_
    exact hM1.trans hMaxEqBy_35
  have hloc := maxLeSupport_2 v e hvImpl A x y
  have hP1 : 0 ≤ P := by positivity
  calc max (v (eval ![x, y] A)) 1 ≤ ((A.support.card : ℝ) + 1) ^ e * P *
        max (max (v x) (v y)) 1 ^ k := hloc
    _ ≤ ((A.support.card : ℝ) + 1) ^ e * P * (T ^ e * max (v x) 1 * max (v w) 1) ^ k := by
        gcongr
    _ = (((A.support.card : ℝ) + 1) * T ^ k) ^ e *
        (max (v x) 1 ^ k * (max (v w) 1 ^ k * P)) := by
        have h1 : (((A.support.card : ℝ) + 1) * T ^ k) ^ e =
            ((A.support.card : ℝ) + 1) ^ e * T ^ (e * k) := by
          rw [mul_pow, ← pow_mul, mul_comm k e]
        have h2 : (T ^ e * max (v x) 1 * max (v w) 1) ^ k =
            T ^ (e * k) * max (v x) 1 ^ k * max (v w) 1 ^ k := by
          rw [mul_pow, mul_pow, ← pow_mul]
        rw [h1, h2]
        ring
    _ = _ := by
        rw [maxIdentity_207 _ (v.nonneg x), maxIdentity_207 _ (v.nonneg w), ← map_pow,
          ← map_pow]

theorem heightBound_21 {K : Type*} [Field K] [Height.AdmissibleAbsValues K] (z : ℤ)
    (hz : z ≠ 0) : Height.mulHeight₁ (z : K) ≤ |(z : ℝ)| ^ Height.totalWeight K := by
  have hz1Impl : (1 : ℝ) ≤ |(z : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hz
  have h := maxHeight (z : K) (∅ : Finset Unit) (fun _ ↦ 0) |(z : ℝ)| (abs_nonneg _)
    (fun v _ ↦ by
      rw [Finset.prod_empty, mul_one]
      exact max_le (eqNatOrNegApplyNatLeSelfLe v z) hz1Impl)
    (fun v hvImpl ↦ by
      rw [Finset.prod_empty]
      exact max_le (oneBound_417 v (Height.AdmissibleAbsValues.isNonarchimedean v hvImpl) z)
        le_rfl)
  simpa using h

theorem logHeightLeTotalDegree {F : Type} [Field F] [NumberField F] (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ)
    (c : Fin 4 → Fin 3 → ℤ) (s : Fin 4 → F) (b x y : F) (hF : Frame n Ψ c s b x y) (J : ℕ)
    (A : MvPolynomial (Fin 2) F) (hA : SubringLamCondition n F (fun q => ht q ≤ J) A) :
    logHeight₁ (eval ![x, y] A) ≤
      A.totalDegree * logHeight₁ x + finrank ℚ F * ((boundRange n + 1) ^ 2 * (J + 2 * n + 2)) := by
  classical
  set k := A.totalDegree with hk
  set d := finrank ℚ F with hd
  have hd0Impl : (0 : ℝ) < d := by exact_mod_cast Module.finrank_pos
  have htwImpl : Height.totalWeight F = d := NumberField.totalWeight_eq_finrank F
  have hMulHeight_4 := coeffNeZero_28 n Ψ c s b x y hF
  set mulHeightInProof_2 := Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) with coeffFinsupp_5
  have hlam : (mulHeightInProof_2 : F) ≠ 0 := Int.cast_ne_zero.mpr hMulHeight_4
  have hΨ := hF.point.2.2
  have hTotalDegreeLeN_2 := hF.size.1.1
  have hcoefImpl : ∀ m, |(Ψ.coeff m : ℝ)| ≤ 2 ^ n := by
    intro m
    by_cases hm : m ∈ Ψ.support
    · have h1 : (Ψ.coeff m).natAbs ≤ 2 ^ n :=
        (Finset.single_le_sum (f := fun a ↦ (Ψ.coeff a).natAbs) (fun _ _ ↦ Nat.zero_le _)
          hm).trans hF.size.1.2
      have h2 : ((Ψ.coeff m).natAbs : ℝ) = |(Ψ.coeff m : ℝ)| := by simp
      rw [← h2]
      exact_mod_cast h1
    · rw [MvPolynomial.notMem_support_iff.mp hm]
      simp
  set T : ℝ := ((n : ℝ) + 1) ^ 2 * 2 ^ n with hT
  set C : ℝ := ((A.support.card : ℝ) + 1) * T ^ k with hC
  have hC0Impl : 0 ≤ C := by positivity
  let u : Option (Option (Fin 2 →₀ ℕ)) → F := fun o ↦
    Option.elim o (x ^ k) fun o' ↦ Option.elim o' ((mulHeightInProof_2 : F)⁻¹ ^ k) A.coeff
  have hprodImpl : ∀ f : F → ℝ, ∏ i ∈ Finset.insertNone (Finset.insertNone A.support), f (u i) =
      f (x ^ k) * (f ((mulHeightInProof_2 : F)⁻¹ ^ k) * ∏ m ∈ A.support, f (A.coeff m)) := by
    intro f
    simp [Finset.prod_insertNone, u]
  have hmainImpl := maxHeight (eval ![x, y] A) (Finset.insertNone (Finset.insertNone A.support))
    u C hC0Impl
    (fun v _ ↦ by
      rw [hprodImpl (fun t ↦ max (v t) 1)]
      have h := maxLeSupport_3 v 1 n
        (fun s g B hB h ↦ by
          rw [pow_one]
          calc v (∑ i ∈ s, g i) ≤ ∑ i ∈ s, v (g i) := v.sum_le _ _
            _ ≤ ∑ _i ∈ s, B := Finset.sum_le_sum h
            _ = s.card * B := by rw [Finset.sum_const, nsmul_eq_mul])
        Ψ (fun m ↦ by rw [pow_one]; exact (eqNatOrNegApplyNatLeSelfLe v _).trans (hcoefImpl m))
        hTotalDegreeLeN_2 x y hlam hΨ A
      rwa [pow_one] at h)
    (fun v hvImpl ↦ by
      rw [hprodImpl (fun t ↦ max (v t) 1)]
      have hna := Height.AdmissibleAbsValues.isNonarchimedean v hvImpl
      have h := maxLeSupport_3 v 0 n
        (fun s g B hB h ↦ by
          rw [pow_zero, one_mul]
          exact sumLeB_15 v hna s g B hB h)
        Ψ (fun m ↦ by rw [pow_zero]; exact oneBound_417 v hna _)
        hTotalDegreeLeN_2 x y hlam hΨ A
      rwa [pow_zero, one_mul] at h)
  rw [hprodImpl Height.mulHeight₁, htwImpl, Height.mulHeight₁_pow, Height.mulHeight₁_pow,
    Height.mulHeight₁_inv] at hmainImpl
  have hLogBound_65 : Height.mulHeight₁ (mulHeightInProof_2 : F) ≤ |(mulHeightInProof_2 : ℝ)| ^ d := by
    have h := heightBound_21 (K := F) mulHeightInProof_2 hMulHeight_4
    rwa [htwImpl] at h
  have hpos : ∀ t : F, 0 < Height.mulHeight₁ t := Height.mulHeight₁_pos
  have differentiableOnEqExp : logHeight₁ (eval ![x, y] A) ≤ d * Real.log C + (k * logHeight₁ x +
      (k * Real.log (Height.mulHeight₁ (mulHeightInProof_2 : F)) +
        ∑ m ∈ A.support, logHeight₁ (A.coeff m))) := by
    have hCPos : 0 < C := by positivity
    rw [Height.logHeight₁_eq_log_mulHeight₁]
    refine (Real.log_le_log (hpos _) hmainImpl).trans (le_of_eq ?_)
    have hp : 0 < ∏ m ∈ A.support, Height.mulHeight₁ (A.coeff m) :=
      Finset.prod_pos fun m _ ↦ hpos _
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
      (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_pow, Real.log_pow, Real.log_prod (fun m _ ↦ (hpos _).ne'),
      Height.logHeight₁_eq_log_mulHeight₁]
    simp only [Height.logHeight₁_eq_log_mulHeight₁]
  have hn0Impl : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hcard : (A.support.card : ℝ) ≤ ((boundRange n : ℝ) + 1) ^ 2 := by
    exact_mod_cast supportLePow_4 (boundRange n) A hA.1
  have hAddBound_22 : (k : ℝ) ≤ boundRange n := by exact_mod_cast hA.1
  have hLogIdentity_3 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hLogLeAdd_2 : Real.log ((n : ℝ) + 1) ≤ n := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n + 1 by linarith)
    linarith
  have hLogBound_37 : Real.log T ≤ 3 * n := by
    rw [hT, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    nlinarith
  have hLogDistinct : Real.log C ≤ A.support.card + 3 * n * k := by
    rw [hC, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < A.support.card + 1 by positivity)
    nlinarith
  have hLogIdentity_11 : Real.log (Height.mulHeight₁ (mulHeightInProof_2 : F)) ≤ d * n := by
    have hl1Impl : (1 : ℝ) ≤ |(mulHeightInProof_2 : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hMulHeight_4
    have hl2Impl : |(mulHeightInProof_2 : ℝ)| ≤ 2 ^ n := hcoefImpl _
    calc Real.log (Height.mulHeight₁ (mulHeightInProof_2 : F)) ≤ Real.log (|(mulHeightInProof_2 : ℝ)| ^ d) :=
          Real.log_le_log (hpos _) hLogBound_65
      _ = d * Real.log |(mulHeightInProof_2 : ℝ)| := Real.log_pow _ _
      _ ≤ d * Real.log (2 ^ n) := by
          gcongr
      _ = d * (n * Real.log 2) := by rw [Real.log_pow]
      _ ≤ d * n :=
          mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)
  have hRangeEqInfinitePlace_2 : ∑ m ∈ A.support, logHeight₁ (A.coeff m) ≤ A.support.card * (d * J) := by
    have hq : ∀ m ∈ A.support, logHeight₁ (A.coeff m) ≤ d * J := by
      intro m _
      have h : logHeight₁ (A.coeff m) / d ≤ J := hA.2 m
      rw [div_le_iff₀ hd0Impl] at h
      linarith
    calc ∑ m ∈ A.support, logHeight₁ (A.coeff m) ≤ ∑ _m ∈ A.support, (d : ℝ) * J :=
          Finset.sum_le_sum hq
      _ = A.support.card * (d * J) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hJ0Impl : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have hX : (A.support.card : ℝ) * (J + 1) + 4 * n * k ≤
      ((boundRange n : ℝ) + 1) ^ 2 * (J + 2 * n + 2) := by
    have hD0 : (0 : ℝ) ≤ boundRange n := Nat.cast_nonneg _
    have e1 := mul_le_mul_of_nonneg_right hcard (by linarith : (0 : ℝ) ≤ J + 1)
    have e2 := mul_le_mul_of_nonneg_left hAddBound_22 (by linarith : (0 : ℝ) ≤ 4 * n)
    have e3Impl : 4 * (boundRange n : ℝ) ≤ ((boundRange n : ℝ) + 1) ^ 2 := by nlinarith [sq_nonneg ((boundRange n : ℝ) - 1)]
    have e4 := mul_le_mul_of_nonneg_left e3Impl hn0Impl
    nlinarith
  have f1 := mul_le_mul_of_nonneg_left hLogDistinct hd0Impl.le
  have f2 := mul_le_mul_of_nonneg_left hLogIdentity_11 hk0Impl
  have f3Impl := mul_le_mul_of_nonneg_left hX hd0Impl.le
  nlinarith

theorem boundRangeBound_6 (n J : ℕ) (hn : 1 ≤ n) :
    boundRangeBound_2 n * (400 * (n + 1) * (boundRange n + 1) ^ 2) * (J + n) + (boundRange n + 1) ^ 2 * (J + 2 * n + 2) ≤
      (J + boundRange n) ^ 6 := by
  have hN : boundRangeBound_2 n ≤ 252 * n ^ 2 := by
    unfold boundRangeBound_2
    nlinarith
  have hDn : 52 * n ≤ boundRange n := by
    unfold boundRange
    rw [mul_pow]
    exact Nat.mul_le_mul (by norm_num) (Nat.le_self_pow (by norm_num) n)
  generalize boundRangeBound_2 n = N at *
  generalize boundRange n = D at *
  have hD1 : 1 ≤ D := by omega
  have h1 : (D + 1) ^ 2 ≤ 4 * D ^ 2 := by nlinarith
  have h3 : 806400 * n ^ 3 + 4 ≤ 6 * D ^ 3 := by
    have hc : (52 * n) ^ 3 ≤ D ^ 3 := Nat.pow_le_pow_left hDn 3
    have hn3 : 1 ≤ n ^ 3 := Nat.one_le_pow _ _ hn
    rw [mul_pow] at hc
    norm_num at hc
    omega
  have h4 : 806400 * n ^ 4 + 8 * n + 8 ≤ D ^ 4 := by
    have hc : (52 * n) ^ 4 ≤ D ^ 4 := Nat.pow_le_pow_left hDn 4
    have hLeTransIdentity : n ≤ n ^ 4 := Nat.le_self_pow (by norm_num) n
    rw [mul_pow] at hc
    norm_num at hc
    omega
  have hA : N * (400 * (n + 1) * (D + 1) ^ 2) ≤ 806400 * n ^ 3 * D ^ 2 := by
    calc N * (400 * (n + 1) * (D + 1) ^ 2) ≤ (252 * n ^ 2) * (800 * n * (4 * D ^ 2)) :=
          Nat.mul_le_mul hN (Nat.mul_le_mul (by omega) h1)
      _ = 806400 * n ^ 3 * D ^ 2 := by ring
  have hexpImpl : (J + D) ^ 6 = D ^ 6 + 6 * J * D ^ 5 +
      J ^ 2 * (15 * D ^ 4 + 20 * J * D ^ 3 + 15 * J ^ 2 * D ^ 2 + 6 * J ^ 3 * D + J ^ 4) := by
    ring
  calc N * (400 * (n + 1) * (D + 1) ^ 2) * (J + n) + (D + 1) ^ 2 * (J + 2 * n + 2)
      ≤ 806400 * n ^ 3 * D ^ 2 * (J + n) + 4 * D ^ 2 * (J + 2 * n + 2) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hA) (Nat.mul_le_mul_right _ h1)
    _ = J * D ^ 2 * (806400 * n ^ 3 + 4) + D ^ 2 * (806400 * n ^ 4 + 8 * n + 8) := by ring
    _ ≤ J * D ^ 2 * (6 * D ^ 3) + D ^ 2 * D ^ 4 :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h3) (Nat.mul_le_mul_left _ h4)
    _ = 6 * J * D ^ 5 + D ^ 6 := by ring
    _ ≤ (J + D) ^ 6 := by
        rw [hexpImpl]
        omega

end mvPolynomialEqTotalDegree

theorem leRflPowNeZero : RangeBoundTopCondition_2 := by
  intro F _ _ n Ψ c s b x y hLinearIndependentGt J f Φ _hf hΦ hC hfx
  obtain ⟨A, r, S, hMulHeight_7, hAevalEqMulLeMulRight, hr, hMulHeight_8, hr0, hRootsIdentity, commuteHcoef, hloc⟩ :=
    mvPolynomialEqTotalDegree.valuationBound_118 n Ψ c s b x y hLinearIndependentGt J f Φ hΦ hC hfx
  by_cases hα : eval ![x, y] A = 0
  · exact Or.inl (mvPolynomialEqTotalDegree.boundRangeBound_5 n J r x hr hMulHeight_8 (hr0 hα))
  right
  have hn : 1 ≤ n := (mvPolynomialEqTotalDegree.valuationIdentity_225 n Ψ c s b x y hLinearIndependentGt).1
  have hU := mvPolynomialEqTotalDegree.countBound_10 x (Polynomial.aeval x f) hfx
    (fun v => ∃ q ∈ ({x} : Finset F), 1 < v.valuation F q) (fun v => ∃ q ∈ S, 1 < v.valuation F q)
    (fun v => ∃ i j, (∀ k, v.valuation F (s k) ≤ v.valuation F (s j)) ∧
      v.valuation F (s i / s j) < 1 ∧ WithZero.exp (-7 : ℤ) < v.valuation F (s i / s j))
    (fun v => v.valuation F (eval ![x, y] A) ≤ WithZero.exp (-((boundRangeBound_2 n : ℕ) : ℤ))) (by
      intro v hvImpl
      by_cases h1 : 1 < v.valuation F x
      · exact Or.inl ⟨x, Finset.mem_singleton_self x, h1⟩
      by_cases h2 : ∃ q ∈ S, 1 < v.valuation F q
      · exact Or.inr (Or.inl h2)
      by_cases h3 : ∃ i j, (∀ k, v.valuation F (s k) ≤ v.valuation F (s j)) ∧
          v.valuation F (s i / s j) < 1 ∧ WithZero.exp (-7 : ℤ) < v.valuation F (s i / s j)
      · exact Or.inr (Or.inr (Or.inl h3))
      refine Or.inr (Or.inr (Or.inr ?_))
      push Not at h2
      exact hloc v h2 (not_lt.mp h1) (hvImpl.resolve_left h1) h3)
  have h1 := (mvPolynomialEqTotalDegree.countBound_6
    (fun v => 1 < v.valuation F x ∨ v.valuation F (Polynomial.aeval x f) < 1) {x} s).1
  have h2 := (mvPolynomialEqTotalDegree.countBound_6
    (fun v => 1 < v.valuation F x ∨ v.valuation F (Polynomial.aeval x f) < 1) S s).1
  have h3 := (mvPolynomialEqTotalDegree.countBound_6
    (fun v => 1 < v.valuation F x ∨ v.valuation F (Polynomial.aeval x f) < 1) S s).2 hLinearIndependentGt.point.1.2.1
  have h4 := mvPolynomialEqTotalDegree.countLeLogHeight_5
    (fun v => 1 < v.valuation F x ∨ v.valuation F (Polynomial.aeval x f) < 1) _ hα (boundRangeBound_2 n)
  have h5 := mvPolynomialEqTotalDegree.logHeightLeTotalDegree n Ψ c s b x y hLinearIndependentGt J A hMulHeight_7
  have hL := mvPolynomialEqTotalDegree.boundRangeBound_6 n J hn
  rw [Finset.sum_singleton] at h1
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h6Impl : ∑ q ∈ S, logHeight₁ q ≤ S.card * (finrank ℚ F * (J + n)) := by
    have hq : ∀ q ∈ S, logHeight₁ q ≤ finrank ℚ F * (J + n) := by
      intro q hq
      have := commuteHcoef q hq
      unfold ht at this
      rw [div_le_iff₀ hd] at this
      linarith
    calc ∑ q ∈ S, logHeight₁ q ≤ ∑ _q ∈ S, ((finrank ℚ F : ℝ) * (J + n)) := Finset.sum_le_sum hq
      _ = S.card * (finrank ℚ F * (J + n)) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hH : 0 ≤ logHeight₁ x := by
    unfold logHeight₁
    exact Real.log_nonneg (one_le_mulHeight₁ x)
  have hN : (0 : ℝ) ≤ boundRangeBound_2 n := Nat.cast_nonneg _
  have hK : (S.card : ℝ) ≤ 400 * (n + 1) * (boundRange n + 1) ^ 2 := by exact_mod_cast hRootsIdentity
  have hdegImpl : ((A.totalDegree : ℕ) : ℝ) + 2 * boundRangeBound_2 n + 1 ≤ boundRangeBound_2 n * f.natDegree := by
    exact_mod_cast hAevalEqMulLeMulRight
  have hL' : ((boundRangeBound_2 n : ℕ) : ℝ) * (400 * (n + 1) * (boundRange n + 1) ^ 2) * (J + n) +
      (boundRange n + 1) ^ 2 * (J + 2 * n + 2) ≤ (J + boundRange n) ^ 6 := by exact_mod_cast hL
  have hJn : (0 : ℝ) ≤ J + n := by positivity
  have m1 := mul_le_mul_of_nonneg_left hU hN
  have prodEqMul := mul_le_mul_of_nonneg_left h1 hN
  have maxLeMaxRightMap := mul_le_mul_of_nonneg_left (h2.trans h6Impl) hN
  have modelInProof := mul_le_mul_of_nonneg_left h3 hN
  have sizeInProof := mul_le_mul_of_nonneg_right hdegImpl hH
  have modelInProof_3 := mul_le_mul_of_nonneg_left hL' hd.le
  have lieInProof_5 : (boundRangeBound_2 n : ℝ) * (S.card * (finrank ℚ F * (J + n))) ≤
      finrank ℚ F * ((boundRangeBound_2 n : ℝ) * (400 * (n + 1) * (boundRange n + 1) ^ 2) * (J + n)) := by
    have := mul_le_mul_of_nonneg_left hK (mul_nonneg hN (mul_nonneg hd.le hJn))
    nlinarith
  have key : (boundRangeBound_2 n : ℝ) * count (fun v : HeightOneSpectrum (𝓞 F) =>
      1 < v.valuation F x ∨ v.valuation F (Polynomial.aeval x f) < 1) + (boundRangeBound_2 n + 1) * logHeight₁ x ≤
      boundRangeBound_2 n * countHeightOneSpectrum s + boundRangeBound_2 n * f.natDegree * logHeight₁ x +
        finrank ℚ F * ((J + boundRange n) ^ 6) := by
    beta_reduce at m1 prodEqMul maxLeMaxRightMap modelInProof h4 ⊢
    linarith
  unfold ht
  apply le_of_mul_le_mul_right _ hd
  have e1 : ∀ t : ℝ, t / (finrank ℚ F : ℝ) * finrank ℚ F = t := fun t => div_mul_cancel₀ t hd.ne'
  have e2 : ((boundRangeBound_2 n : ℝ) * count (fun v : HeightOneSpectrum (𝓞 F) =>
      1 < v.valuation F x ∨ v.valuation F (Polynomial.aeval x f) < 1) / finrank ℚ F +
      (boundRangeBound_2 n + 1) * (logHeight₁ x / finrank ℚ F)) * finrank ℚ F =
      boundRangeBound_2 n * count (fun v : HeightOneSpectrum (𝓞 F) =>
      1 < v.valuation F x ∨ v.valuation F (Polynomial.aeval x f) < 1) + (boundRangeBound_2 n + 1) * logHeight₁ x := by
    field_simp
  have e3Impl : ((boundRangeBound_2 n : ℝ) * countHeightOneSpectrum s / finrank ℚ F + (J + boundRange n) ^ 6 +
      boundRangeBound_2 n * f.natDegree * (logHeight₁ x / finrank ℚ F)) * finrank ℚ F =
      boundRangeBound_2 n * countHeightOneSpectrum s + boundRangeBound_2 n * f.natDegree * logHeight₁ x + finrank ℚ F * ((J + boundRange n) ^ 6) := by
    field_simp
    ring
  rw [e2, e3Impl]
  exact key

end Arithmetic.LevelSeven.Field
