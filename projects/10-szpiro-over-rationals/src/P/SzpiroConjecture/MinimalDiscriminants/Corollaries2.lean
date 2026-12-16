module
public import P.SzpiroConjecture.MinimalDiscriminants.TwoCubic
public import P.SzpiroConjecture.MinimalDiscriminants.ClosedBallIndicator

public section

namespace Corollaries

open IsDedekindDomain NumberField Real Module WeierstrassCurve Rat.HeightOneSpectrum

local instance instNatGeneratorPrime {v : HeightOneSpectrum (𝓞 ℚ)} :
    Fact (natGenerator v).Prime :=
  ⟨prime_natGenerator v⟩

section Valuation

variable (v : HeightOneSpectrum (𝓞 ℚ))

private lemma asIdealEqIdeal_2 : v.asIdeal = Ideal.span {((natGenerator v : ℕ) : 𝓞 ℚ)} := by
  have h := congrArg (Ideal.map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm) (span_natGenerator v)
  rw [Ideal.map_span, Set.image_singleton, map_natCast] at h
  rw [h, Ideal.map_symm, Ideal.comap_map_of_bijective _
    (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).bijective]

private lemma valuationEqWithZero_10 : v.valuation ℚ (natGenerator v : ℚ) = WithZero.exp (-1) := by
  have hp : ((natGenerator v : ℕ) : 𝓞 ℚ) ≠ 0 := by
    exact_mod_cast (prime_natGenerator v).ne_zero
  rw [← map_natCast (algebraMap (𝓞 ℚ) ℚ), v.valuation_of_algebraMap,
    v.intValuation_singleton hp (asIdealEqIdeal_2 v)]

private lemma valuationEqPadicValuation (x : ℚ) :
    v.valuation ℚ x = Rat.padicValuation (natGenerator v) x := by
  have h : (v.valuation ℚ).IsEquiv (Rat.padicValuation (natGenerator v)) :=
    valuation_equiv_padicValuation v
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hp : ((natGenerator v : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (prime_natGenerator v).ne_zero
  set m := padicValRat (natGenerator v) x
  have hw : Rat.padicValuation (natGenerator v) x = WithZero.exp (-m) := by
    simp [Rat.padicValuation, hx, m]
  have hy : Rat.padicValuation (natGenerator v) (x * (natGenerator v : ℚ) ^ (-m)) = 1 := by
    rw [map_mul, map_zpow₀, hw, Rat.padicValuation_self, ← WithZero.exp_zsmul,
      ← WithZero.exp_add]
    simp
  have hvImpl : v.valuation ℚ (x * (natGenerator v : ℚ) ^ (-m)) = 1 := (h.eq_one_iff_eq_one).2 hy
  rw [map_mul, map_zpow₀, valuationEqWithZero_10, ← WithZero.exp_zsmul] at hvImpl
  rw [hw, eq_inv_of_mul_eq_one_left hvImpl, ← WithZero.exp_neg]
  simp

private lemma valuationIffNatGenerator_2 (z : ℤ) (n : ℕ) :
    v.valuation ℚ (z : ℚ) ≤ WithZero.exp (-(n : ℤ)) ↔ (natGenerator v : ℤ) ^ n ∣ z := by
  rw [valuationEqPadicValuation, padicValInt_dvd_iff]
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  simp only [Rat.padicValuation, Valuation.coe_mk, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk,
    Rat.intCast_eq_zero_iff, hz, ↓reduceIte, padicValRat.of_int, WithZero.exp_le_exp,
    neg_le_neg_iff, Nat.cast_le, false_or]

private lemma valuationEqWithZero_7 (z : ℤ) (hz : z ≠ 0) :
    v.valuation ℚ (z : ℚ) = WithZero.exp (-(z.natAbs.factorization (natGenerator v) : ℤ)) := by
  rw [valuationEqPadicValuation]
  simp only [Rat.padicValuation, Valuation.coe_mk, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk,
    Rat.intCast_eq_zero_iff, hz, ↓reduceIte, padicValRat.of_int, padicValInt,
    Nat.factorization_def _ (prime_natGenerator v)]

private lemma valuationLeWithZero (x : ℚ) (hx : v.valuation ℚ x ≤ 1) (n : ℕ) :
    ∃ z : ℤ, v.valuation ℚ (x - z) ≤ WithZero.exp (-(n : ℤ)) := by
  set p := natGenerator v
  rw [valuationEqPadicValuation, Rat.padicValuation_le_one_iff] at hx
  have hcop : IsCoprime (x.den : ℤ) ((p : ℤ) ^ n) := by
    rw [← Nat.cast_pow, Nat.isCoprime_iff_coprime]
    exact Nat.Coprime.pow_right _
      ((Nat.coprime_comm).1 ((prime_natGenerator v).coprime_iff_not_dvd.2 hx))
  obtain ⟨a, b, hab⟩ := hcop
  refine ⟨x.num * a, ?_⟩
  have hden : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hxz : x - ((x.num * a : ℤ) : ℚ) = ((x.num * b : ℤ) : ℚ) * (p : ℚ) ^ n / x.den := by
    have hab' : (a : ℚ) * x.den + b * (p : ℚ) ^ n = 1 := by exact_mod_cast hab
    nth_rw 1 [← Rat.num_div_den x]
    field_simp
    push_cast
    linear_combination (-(x.num : ℚ)) * hab'
  rw [hxz, valuationEqPadicValuation, map_div₀, map_mul, map_pow, Rat.padicValuation_self]
  have h1 : Rat.padicValuation p (x.den : ℚ) = 1 := by
    rw [← Int.cast_natCast, Rat.padicValuation_cast, Int.padicValuation_eq_one_iff]
    exact_mod_cast hx
  have h2 : Rat.padicValuation p ((x.num * b : ℤ) : ℚ) ≤ 1 := by
    rw [Rat.padicValuation_cast]; exact Int.padicValuation_le_one p _
  rw [h1, div_one, ← WithZero.exp_nsmul]
  refine (mul_le_of_le_one_left' h2).trans (le_of_eq ?_)
  simp

private lemma idealEqNatGenerator : Ideal.absNorm v.asIdeal = natGenerator v := by
  rw [asIdealEqIdeal_2, Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self,
    pow_one]

end Valuation

private lemma heightOneSpectrumEqSum_2 (f : ℕ → ℝ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (hf : ∀ p, p.Prime → p ∉ s → f p = 0) :
    ∑ᶠ v : HeightOneSpectrum (𝓞 ℚ), f (natGenerator v) = ∑ p ∈ s, f p := by
  have h1 : ∑ᶠ v : HeightOneSpectrum (𝓞 ℚ), f (natGenerator v) =
      ∑ᶠ q : Nat.Primes, f q :=
    finsum_comp_equiv (primesEquiv (R := 𝓞 ℚ)) (f := fun q : Nat.Primes ↦ f q)
  let e : {p // p ∈ s} ↪ Nat.Primes :=
    ⟨fun p ↦ ⟨p.1, hs p.1 p.2⟩, fun a b h ↦ Subtype.ext (congrArg (fun q : Nat.Primes ↦ (q : ℕ)) h)⟩
  rw [h1, finsum_eq_finsetSum_of_support_subset (s := s.attach.map e), Finset.sum_map]
  · exact Finset.sum_attach s (fun p ↦ f p)
  · intro q hq
    have hq' : (q : ℕ) ∈ s := by
      by_contra h
      exact hq (hf q q.2 h)
    exact Finset.mem_map.2 ⟨⟨q, hq'⟩, Finset.mem_attach _ _, rfl⟩

private lemma logEqPrimeFactors_5 (n : ℕ) :
    log n = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * log p := by
  rw [log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]

private lemma valuationLeOne_86 (v : HeightOneSpectrum (𝓞 ℚ)) {x c : ℚ} {n : ℕ}
    (hn : n ≠ 0) (z : Fin n → ℚ) (hc : v.valuation ℚ c = 1)
    (hz : ∀ k, z k ∈ (v.valuation ℚ).integer)
    (h : c * x ^ n + ∑ k, z k * x ^ (k : ℕ) ∈ (v.valuation ℚ).integer) :
    v.valuation ℚ x ≤ 1 := by
  by_contra! hx
  have hy : v.valuation ℚ (∑ k, z k * x ^ (k : ℕ)) < v.valuation ℚ (c * x ^ n) := by
    rw [map_mul, map_pow, hc, one_mul]
    refine lt_of_le_of_lt (Valuation.map_sum_le _ fun k _ ↦ ?_)
      (pow_lt_pow_right₀ hx (Nat.sub_lt (Nat.pos_of_ne_zero hn) one_pos))
    rw [map_mul, map_pow]
    calc v.valuation ℚ (z k) * v.valuation ℚ x ^ (k : ℕ) ≤ 1 * v.valuation ℚ x ^ (n - 1) :=
          mul_le_mul' ((Valuation.mem_integer_iff _ _).1 (hz k))
            (pow_le_pow_right₀ hx.le (by omega))
      _ = _ := one_mul _
  rw [Valuation.mem_integer_iff, Valuation.map_add_eq_of_lt_left _ hy, map_mul, map_pow, hc,
    one_mul] at h
  exact (one_lt_pow₀ hx hn).not_ge h

private lemma valuationMembership_8 (v : HeightOneSpectrum (𝓞 ℚ)) (W : WeierstrassCurve ℚ)
    (hW : IntegralAt v W) :
    W.b₂ ∈ (v.valuation ℚ).integer ∧ W.b₄ ∈ (v.valuation ℚ).integer ∧
      W.b₆ ∈ (v.valuation ℚ).integer ∧ W.b₈ ∈ (v.valuation ℚ).integer := by
  obtain ⟨h1, h2, h3, h4, h6Impl⟩ := hW
  simp only [DivAt, CharP.cast_eq_zero, neg_zero, WithZero.exp_zero,
    ← Valuation.mem_integer_iff] at h1 h2 h3 h4 h6Impl
  set O := (v.valuation ℚ).integer
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [b₂]; exact add_mem (pow_mem h1 2) (mul_mem (ofNat_mem O 4) h2)
  · rw [b₄]; exact add_mem (mul_mem (ofNat_mem O 2) h4) (mul_mem h1 h3)
  · rw [b₆]; exact add_mem (pow_mem h3 2) (mul_mem (ofNat_mem O 4) h6Impl)
  · rw [b₈]
    exact sub_mem (add_mem (sub_mem (add_mem (mul_mem (pow_mem h1 2) h6Impl)
      (mul_mem (mul_mem (ofNat_mem O 4) h2) h6Impl)) (mul_mem (mul_mem h1 h3) h4))
      (mul_mem h2 (pow_mem h3 2))) (pow_mem h4 2)

private lemma valuationBound_149 (v : HeightOneSpectrum (𝓞 ℚ)) (W : WeierstrassCurve ℚ)
    (hW : IntegralAt v W) (C : VariableChange ℚ) (hC : IntegralAt v (C • W))
    (hu : v.valuation ℚ (C.u : ℚ) ≤ 1) :
    v.valuation ℚ C.r ≤ 1 ∧ v.valuation ℚ C.s ≤ 1 ∧ v.valuation ℚ C.t ≤ 1 := by
  obtain ⟨hb₂, hNormLtOne, hNormLtOne_2, hNormLtOne_3⟩ := valuationMembership_8 v W hW
  obtain ⟨-, -, hPowIdentity_113, hValuationMembership⟩ := valuationMembership_8 v _ hC
  obtain ⟨h1, h2, h3, h4, h6Impl⟩ := hW
  obtain ⟨-, h2', -, -, hMulLeOne_2⟩ := hC
  simp only [DivAt, CharP.cast_eq_zero, neg_zero, WithZero.exp_zero,
    ← Valuation.mem_integer_iff] at h1 h2 h3 h4 h6Impl h2' hMulLeOne_2 hu
  set O := (v.valuation ℚ).integer
  have hcancelImpl (k : ℕ) (x : ℚ) : (C.u : ℚ) ^ k * ((C.u⁻¹ : ℚˣ) : ℚ) ^ k * x = x := by
    rw [← mul_pow, Units.mul_inv, one_pow, one_mul]
  have hr : v.valuation ℚ C.r ≤ 1 := by
    have h23 : v.valuation ℚ 2 = 1 ∨ v.valuation ℚ 3 = 1 := by
      by_contra h
      push Not at h
      have isUnitInProof_123 := lt_of_le_of_ne ((Valuation.mem_integer_iff _ _).1 (ofNat_mem O 2)) h.1
      have hLtOfLeOfNeIdentity := lt_of_le_of_ne ((Valuation.mem_integer_iff _ _).1 (ofNat_mem O 3)) h.2
      have := Valuation.map_add_lt _ hLtOfLeOfNeIdentity (by rwa [Valuation.map_neg] : v.valuation ℚ (-2) < 1)
      norm_num at this
    rcases h23 with hPrimrecSuccEqZero_2 | hMapNatCastIdentity
    · refine valuationLeOne_86 v (c := 4) (by norm_num) ![W.b₆, 2 * W.b₄, W.b₂]
        (by rw [show (4 : ℚ) = 2 ^ 2 by norm_num, map_pow, hPrimrecSuccEqZero_2, one_pow]) ?_ ?_
      · intro k; fin_cases k; exacts [hNormLtOne_2, mul_mem (ofNat_mem O 2) hNormLtOne, hb₂]
      · convert mul_mem (pow_mem hu 6) hPowIdentity_113 using 1
        rw [variableChange_b₆, ← mul_assoc, hcancelImpl]; simp [Fin.sum_univ_succ]; ring
    · refine valuationLeOne_86 v (c := 3) (by norm_num)
        ![W.b₈, 3 * W.b₆, 3 * W.b₄, W.b₂] hMapNatCastIdentity ?_ ?_
      · intro k; fin_cases k
        exacts [hNormLtOne_3, mul_mem (ofNat_mem O 3) hNormLtOne_2, mul_mem (ofNat_mem O 3) hNormLtOne, hb₂]
      · convert mul_mem (pow_mem hu 8) hValuationMembership using 1
        rw [variableChange_b₈, ← mul_assoc, hcancelImpl]; simp [Fin.sum_univ_succ]; ring
  have hIsIntegralEqPolynomial : C.r ∈ O := (Valuation.mem_integer_iff _ _).2 hr
  refine ⟨hr, ?_, ?_⟩
  · refine valuationLeOne_86 v (c := 1) two_ne_zero
      ![(C.u : ℚ) ^ 2 * (C • W).a₂ - W.a₂ - 3 * C.r, W.a₁] (map_one _) ?_ ?_
    · intro k; fin_cases k
      exacts [sub_mem (sub_mem (mul_mem (pow_mem hu 2) h2') h2) (mul_mem (ofNat_mem O 3) hIsIntegralEqPolynomial), h1]
    · convert zero_mem O using 1
      rw [variableChange_a₂, ← mul_assoc, hcancelImpl]; simp [Fin.sum_univ_succ]; ring
  · refine valuationLeOne_86 v (c := 1) two_ne_zero
      ![(C.u : ℚ) ^ 6 * (C • W).a₆ - W.a₆ - C.r * W.a₄ - C.r ^ 2 * W.a₂ - C.r ^ 3,
        W.a₃ + C.r * W.a₁] (map_one _) ?_ ?_
    · intro k; fin_cases k
      exacts [sub_mem (sub_mem (sub_mem (sub_mem (mul_mem (pow_mem hu 6) hMulLeOne_2) h6Impl)
        (mul_mem hIsIntegralEqPolynomial h4)) (mul_mem (pow_mem hIsIntegralEqPolynomial 2) h2)) (pow_mem hIsIntegralEqPolynomial 3),
        add_mem h3 (mul_mem hIsIntegralEqPolynomial h1)]
    · convert zero_mem O using 1
      rw [variableChange_a₆, ← mul_assoc, hcancelImpl]; simp [Fin.sum_univ_succ]; ring

private def idealValuation_2 (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℕ) :
    Ideal (v.valuation ℚ).integer where
  carrier := {x | v.valuation ℚ (x : ℚ) ≤ WithZero.exp (-(n : ℤ))}
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, Subring.coe_add] at hx hy ⊢
    exact (v.valuation ℚ).map_add_le hx hy
  zero_mem' := by simp
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subring.coe_mul, map_mul] at hx ⊢
    exact (mul_le_mul' c.2 hx).trans (by rw [one_mul])

private lemma idealValuationIffValuation (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℕ)
    (x : (v.valuation ℚ).integer) :
    x ∈ idealValuation_2 v n ↔ v.valuation ℚ (x : ℚ) ≤ WithZero.exp (-(n : ℤ)) :=
  Iff.rfl

private lemma subMembership_45 {A : Type*} [CommRing A] (I : Ideal A)
    (W₀ : WeierstrassCurve A) (d d' : VariableChange A) (hu : d.u = d'.u)
    (hr : d.r - d'.r ∈ I) (hs : d.s - d'.s ∈ I) (ht : d.t - d'.t ∈ I) :
    (d • W₀).a₁ - (d' • W₀).a₁ ∈ I ∧ (d • W₀).a₂ - (d' • W₀).a₂ ∈ I ∧
      (d • W₀).a₃ - (d' • W₀).a₃ ∈ I ∧ (d • W₀).a₄ - (d' • W₀).a₄ ∈ I ∧
      (d • W₀).a₆ - (d' • W₀).a₆ ∈ I := by
  have hd : d.map (Ideal.Quotient.mk I) = d'.map (Ideal.Quotient.mk I) := by
    simp only [VariableChange.map, hu, Ideal.Quotient.eq.mpr hr, Ideal.Quotient.eq.mpr hs,
      Ideal.Quotient.eq.mpr ht]
  have key : (d • W₀).map (Ideal.Quotient.mk I) = (d' • W₀).map (Ideal.Quotient.mk I) := by
    rw [← map_variableChange, ← map_variableChange, hd]
  simp only [← Ideal.Quotient.eq]
  exact ⟨congrArg WeierstrassCurve.a₁ key, congrArg WeierstrassCurve.a₂ key,
    congrArg WeierstrassCurve.a₃ key, congrArg WeierstrassCurve.a₄ key,
    congrArg WeierstrassCurve.a₆ key⟩

private lemma powIdentity_562 {K : Type*} [Field K] (W₀ : WeierstrassCurve K)
    (C D : VariableChange K) (hD : D.u = 1) (hr : C.r = D.r) (hs : C.s = D.s) (ht : C.t = D.t) :
    (C • W₀).a₁ = (C.u : K)⁻¹ * (D • W₀).a₁ ∧ (C • W₀).a₂ = (C.u : K)⁻¹ ^ 2 * (D • W₀).a₂ ∧
      (C • W₀).a₃ = (C.u : K)⁻¹ ^ 3 * (D • W₀).a₃ ∧
      (C • W₀).a₄ = (C.u : K)⁻¹ ^ 4 * (D • W₀).a₄ ∧
      (C • W₀).a₆ = (C.u : K)⁻¹ ^ 6 * (D • W₀).a₆ := by
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, hD, hr, hs, ht, Units.val_inv_eq_inv_val, Units.val_one, inv_one,
    one_pow, one_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | rfl | trivial

private lemma valuationLeWithZero_3 (v : HeightOneSpectrum (𝓞 ℚ)) {u a b c : ℚ} (i : ℕ)
    (hi : i ≤ 6) (hu0 : u ≠ 0) (hu : v.valuation ℚ u ≤ WithZero.exp (-1))
    (ha : v.valuation ℚ a ≤ 1) (hab : a = u⁻¹ ^ i * b)
    (hbc : v.valuation ℚ (b - c) ≤ WithZero.exp (-6)) :
    v.valuation ℚ c ≤ WithZero.exp (-(i : ℤ)) := by
  have hb : b = u ^ i * a := by
    rw [hab, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hu0, one_pow, one_mul]
  have h1 : v.valuation ℚ b ≤ WithZero.exp (-(i : ℤ)) := by
    rw [hb, map_mul, map_pow]
    calc v.valuation ℚ u ^ i * v.valuation ℚ a ≤ WithZero.exp (-1) ^ i * 1 :=
          mul_le_mul' (pow_le_pow_left' hu i) ha
      _ = WithZero.exp (-(i : ℤ)) := by rw [mul_one, ← WithZero.exp_nsmul]; simp
  have h2 : v.valuation ℚ (b - c) ≤ WithZero.exp (-(i : ℤ)) :=
    hbc.trans (WithZero.exp_le_exp.mpr (by omega))
  simpa using (v.valuation ℚ).map_sub_le h1 h2

private lemma powIdentity_893 {p : ℕ} {n : ℤ} {i : ℕ} (hp : p ≠ 0) (h : (p : ℤ) ^ i ∣ n) :
    ((n / (p : ℤ) ^ i : ℤ) : ℚ) = (p : ℚ)⁻¹ ^ i * n := by
  rw [Int.cast_div h (by exact_mod_cast pow_ne_zero i (Int.natCast_ne_zero.2 hp)), Int.cast_pow,
    Int.cast_natCast, div_eq_inv_mul, inv_pow]

private lemma valuationLeOne_7 (v : HeightOneSpectrum (𝓞 ℚ)) (z : ℤ) :
    v.valuation ℚ (z : ℚ) ≤ 1 := by
  simpa using (valuationIffNatGenerator_2 v z 0).2 (by simp)

private lemma integralAtBaseChange (v : HeightOneSpectrum (𝓞 ℚ)) (W : WeierstrassCurve ℤ) :
    IntegralAt v (W.baseChange ℚ) := by
  simp only [IntegralAt, DivAt, CharP.cast_eq_zero, neg_zero, WithZero.exp_zero,
    WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
    WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆,
    algebraMap_int_eq, eq_intCast, valuationLeOne_7, and_self]

private lemma oneLeValuation_10 (v : HeightOneSpectrum (𝓞 ℚ)) (W : WeierstrassCurve ℤ)
    (hΔ : W.Δ ≠ 0) (hminImpl : IsGloballyMinimal W) (C : VariableChange ℚ)
    (hC : IntegralAt v (C • W.baseChange ℚ)) : 1 ≤ v.valuation ℚ (C.u : ℚ) := by
  by_contra hlt
  rw [not_le] at hlt
  set p := natGenerator v
  have hp : p.Prime := prime_natGenerator v
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hu1 : v.valuation ℚ (C.u : ℚ) ≤ WithZero.exp (-1) := by
    rw [← WithZero.exp_log (by simp : v.valuation ℚ (C.u : ℚ) ≠ 0)] at hlt ⊢
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt
    rw [WithZero.exp_le_exp]
    omega
  have hbc (X : WeierstrassCurve ℤ) : X.baseChange ℚ = X.map (Int.castRingHom ℚ) := by
    rw [WeierstrassCurve.baseChange, algebraMap_int_eq]
  have hbase := hbc W
  set W₀ := W.baseChange ℚ
  have monicInProof_36 : IntegralAt v W₀ := integralAtBaseChange v W
  obtain ⟨hr, hs, ht⟩ := valuationBound_149 v W₀ monicInProof_36 C hC hlt.le
  obtain ⟨r', hr'⟩ := valuationLeWithZero v C.r hr 6
  obtain ⟨s', hs'⟩ := valuationLeWithZero v C.s hs 6
  obtain ⟨t', ht'⟩ := valuationLeWithZero v C.t ht 6
  let D : VariableChange ℤ := ⟨1, r', s', t'⟩
  let N := D • W
  let R := (v.valuation ℚ).integer
  let KillKillData : VariableChange R := ⟨1, ⟨C.r, hr⟩, ⟨C.s, hs⟩, ⟨C.t, ht⟩⟩
  let subringWittVector_2 := W.map (Int.castRingHom R)
  obtain ⟨e1, e2, e3Impl, e4, e6⟩ := subMembership_45 (idealValuation_2 v 6) subringWittVector_2 KillKillData
    (D.map (Int.castRingHom R)) (by simp [KillKillData, D])
    ((idealValuationIffValuation v 6 _).2 (by simpa [KillKillData, D] using hr'))
    ((idealValuationIffValuation v 6 _).2 (by simpa [KillKillData, D] using hs'))
    ((idealValuationIffValuation v 6 _).2 (by simpa [KillKillData, D] using ht'))
  have extInProof_6 : subringWittVector_2.map R.subtype = W₀ := by rw [hbase, map_map]; congr 1
  have hE : (KillKillData • subringWittVector_2).map R.subtype = (⟨1, C.r, C.s, C.t⟩ : VariableChange ℚ) • W₀ := by
    rw [← map_variableChange, extInProof_6]; congr 1
  have hEImpl : (D.map (Int.castRingHom R) • subringWittVector_2).map R.subtype =
      (⟨1, r', s', t'⟩ : VariableChange ℚ) • W₀ := by rw [← map_variableChange, extInProof_6]; congr 1
  have hN : N.map (Int.castRingHom ℚ) = (⟨1, r', s', t'⟩ : VariableChange ℚ) • W₀ := by
    rw [← map_variableChange, hbase]; congr 1
  obtain ⟨hc1, hc2Impl, hc3, hc4Impl, hc6Impl⟩ := hC
  obtain ⟨s1, s2, s3Impl, s4Impl, synthInstanceCheckSynthOrder⟩ := powIdentity_562 W₀ C ⟨1, C.r, C.s, C.t⟩ rfl rfl rfl rfl
  have hu0 : (C.u : ℚ) ≠ 0 := C.u.ne_zero
  have hd (i : ℕ) (hi : i ≤ 6) {a b : ℚ} (x y : R) (n : ℤ) (ha : DivAt v a 0)
      (hab : a = (C.u : ℚ)⁻¹ ^ i * b) (hb : b = x) (hn : (n : ℚ) = y)
      (hxy : x - y ∈ idealValuation_2 v 6) : (p : ℤ) ^ i ∣ n := by
    refine (valuationIffNatGenerator_2 v n i).1 (valuationLeWithZero_3 v i hi hu0 hu1
      (by simpa [DivAt] using ha) hab ?_)
    rw [hb, hn]
    exact (idealValuationIffValuation v 6 _).1 hxy
  have hd1Impl := hd 1 (by norm_num) (KillKillData • subringWittVector_2).a₁ _ N.a₁ hc1 (by simpa using s1)
    (congrArg a₁ hE).symm ((congrArg a₁ hN).trans (congrArg a₁ hEImpl).symm) e1
  have hd2Impl := hd 2 (by norm_num) (KillKillData • subringWittVector_2).a₂ _ N.a₂ hc2Impl s2
    (congrArg a₂ hE).symm ((congrArg a₂ hN).trans (congrArg a₂ hEImpl).symm) e2
  have hD3EqAdd := hd 3 (by norm_num) (KillKillData • subringWittVector_2).a₃ _ N.a₃ hc3 s3Impl
    (congrArg a₃ hE).symm ((congrArg a₃ hN).trans (congrArg a₃ hEImpl).symm) e3Impl
  have distInProof_14 := hd 4 (by norm_num) (KillKillData • subringWittVector_2).a₄ _ N.a₄ hc4Impl s4Impl
    (congrArg a₄ hE).symm ((congrArg a₄ hN).trans (congrArg a₄ hEImpl).symm) e4
  have hPowEqPowBound_3 := hd 6 (by norm_num) (KillKillData • subringWittVector_2).a₆ _ N.a₆ hc6Impl synthInstanceCheckSynthOrder
    (congrArg a₆ hE).symm ((congrArg a₆ hN).trans (congrArg a₆ hEImpl).symm) e6
  let W'' : WeierstrassCurve ℤ :=
    ⟨N.a₁ / (p : ℤ) ^ 1, N.a₂ / (p : ℤ) ^ 2, N.a₃ / (p : ℤ) ^ 3, N.a₄ / (p : ℤ) ^ 4,
      N.a₆ / (p : ℤ) ^ 6⟩
  let C'' : VariableChange ℚ := ⟨Units.mk0 (p : ℚ) hp0, r', s', t'⟩
  have hscImpl := powIdentity_562 W₀ C'' ⟨1, r', s', t'⟩ rfl rfl rfl rfl
  rw [← hN] at hscImpl
  have heq : W''.baseChange ℚ = C'' • W₀ := by
    rw [hbc]
    ext
    · rw [hscImpl.1]; exact (powIdentity_893 hp.ne_zero hd1Impl).trans (by rw [pow_one]; rfl)
    · rw [hscImpl.2.1]; exact powIdentity_893 hp.ne_zero hd2Impl
    · rw [hscImpl.2.2.1]; exact powIdentity_893 hp.ne_zero hD3EqAdd
    · rw [hscImpl.2.2.2.1]; exact powIdentity_893 hp.ne_zero distInProof_14
    · rw [hscImpl.2.2.2.2]; exact powIdentity_893 hp.ne_zero hPowEqPowBound_3
  have hWIdentity_2 : W''.Δ * (p : ℤ) ^ 12 = W.Δ := by
    have h := congrArg WeierstrassCurve.Δ heq
    rw [variableChange_Δ, hbc, hbase, map_Δ, map_Δ] at h
    have h' : (W''.Δ : ℚ) = (p : ℚ)⁻¹ ^ 12 * (W.Δ : ℚ) := h
    exact_mod_cast (show ((W''.Δ * (p : ℤ) ^ 12 : ℤ) : ℚ) = (W.Δ : ℚ) by
      push_cast; rw [h']; field_simp)
  have hle := hminImpl C'' W'' heq
  have hNeInProof : W''.Δ ≠ 0 := fun h0 => hΔ (by rw [← hWIdentity_2, h0, zero_mul])
  have hp2 : (1 : ℤ) < (p : ℤ) ^ 12 := one_lt_pow₀ (by exact_mod_cast hp.one_lt) (by norm_num)
  rw [← hWIdentity_2, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (p : ℤ) ^ 12)] at hle
  nlinarith [abs_pos.mpr hNeInProof]

private lemma baseChangeIdentity_11 (W : WeierstrassCurve ℤ) : (W.baseChange ℚ).Δ = (W.Δ : ℚ) := by
  simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]

private lemma baseChangeIdentity_12 (W : WeierstrassCurve ℤ) : (W.baseChange ℚ).c₄ = (W.c₄ : ℚ) := by
  simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄]

private lemma valuationIdentity_199 (v : HeightOneSpectrum (𝓞 ℚ)) (W : WeierstrassCurve ℚ)
    (C : VariableChange ℚ) :
    v.valuation ℚ (C • W).Δ = (v.valuation ℚ (C.u : ℚ))⁻¹ ^ 12 * v.valuation ℚ W.Δ := by
  rw [variableChange_Δ, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀]

private lemma valuationIdentity_238 (v : HeightOneSpectrum (𝓞 ℚ)) (W : WeierstrassCurve ℚ)
    (C : VariableChange ℚ) :
    v.valuation ℚ (C • W).c₄ = (v.valuation ℚ (C.u : ℚ))⁻¹ ^ 4 * v.valuation ℚ W.c₄ := by
  rw [variableChange_c₄, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀]

private lemma minDiscOrdEqNatAbs (v : HeightOneSpectrum (𝓞 ℚ)) (W : WeierstrassCurve ℤ)
    (hΔ : W.Δ ≠ 0) (hminImpl : IsGloballyMinimal W) :
    minDiscOrd v (W.baseChange ℚ) = W.Δ.natAbs.factorization (natGenerator v) := by
  set m := W.Δ.natAbs.factorization (natGenerator v)
  have hValuationEqWithZero : v.valuation ℚ (W.baseChange ℚ).Δ = WithZero.exp (-(m : ℤ)) := by
    rw [baseChangeIdentity_11]; exact valuationEqWithZero_7 v _ hΔ
  have hm : m ∈ {n : ℕ | ∃ W', IsModelAt v (W.baseChange ℚ) W' ∧ ¬ DivAt v W'.Δ (n + 1)} := by
    refine ⟨W.baseChange ℚ, ⟨⟨1, (one_smul _ _).symm⟩, integralAtBaseChange v W⟩, ?_⟩
    simp only [DivAt, hValuationEqWithZero, WithZero.exp_le_exp]; omega
  refine le_antisymm (Nat.sInf_le hm) (le_csInf ⟨m, hm⟩ ?_)
  rintro n ⟨W', ⟨⟨C, rfl⟩, hC⟩, hn⟩
  have hu := oneLeValuation_10 v W hΔ hminImpl C hC
  have hle : v.valuation ℚ (C • W.baseChange ℚ).Δ ≤ WithZero.exp (-(m : ℤ)) := by
    rw [valuationIdentity_199, hValuationEqWithZero]
    exact mul_le_of_le_one_left' (pow_le_one' (inv_le_one_of_one_le₀ hu) _)
  have := WithZero.exp_lt_exp.1 ((not_le.1 hn).trans_le hle)
  omega

private lemma condExpEqNatGenerator (v : HeightOneSpectrum (𝓞 ℚ)) (W : WeierstrassCurve ℤ)
    (hΔ : W.Δ ≠ 0) (hminImpl : IsGloballyMinimal W) :
    condExp v (W.baseChange ℚ) = if (natGenerator v : ℤ) ∣ W.Δ then
      (if (natGenerator v : ℤ) ∣ W.c₄ then 2 else 1) else 0 := by
  classical
  rw [condExp, minDiscOrdEqNatAbs v W hΔ hminImpl]
  set p := natGenerator v
  set m := W.Δ.natAbs.factorization p
  have hValuationEqWithZero : v.valuation ℚ (W.baseChange ℚ).Δ = WithZero.exp (-(m : ℤ)) := by
    rw [baseChangeIdentity_11]; exact valuationEqWithZero_7 v _ hΔ
  by_cases integerInProof_22 : (p : ℤ) ∣ W.Δ
  · have hm : m ≠ 0 := (Nat.Prime.factorization_pos_of_dvd Fact.out
      (Int.natAbs_ne_zero.2 hΔ) (Int.natCast_dvd.1 integerInProof_22)).ne'
    simp only [hm, integerInProof_22, ↓reduceIte]
    by_cases hpc : (p : ℤ) ∣ W.c₄
    · simp only [hpc, ↓reduceIte, ite_eq_right_iff]
      rintro ⟨W', ⟨⟨C, rfl⟩, hC⟩, hn, hc⟩
      refine (hc ?_).elim
      have hu := oneLeValuation_10 v W hΔ hminImpl C hC
      obtain ⟨k, hk⟩ : ∃ k : ℤ, v.valuation ℚ (C.u : ℚ) = WithZero.exp k :=
        ⟨_, (WithZero.exp_log (by simp)).symm⟩
      rw [hk, ← WithZero.exp_zero, WithZero.exp_le_exp] at hu
      simp only [DivAt, not_le, valuationIdentity_199, hValuationEqWithZero, hk] at hn
      rw [← WithZero.exp_neg, ← WithZero.exp_nsmul, ← WithZero.exp_add,
        WithZero.exp_lt_exp] at hn
      have hk0Impl : k = 0 := by simp only [smul_neg, nsmul_eq_mul] at hn; push_cast at hn; omega
      simp only [DivAt, valuationIdentity_238, hk, hk0Impl, WithZero.exp_zero, inv_one, one_pow,
        one_mul, baseChangeIdentity_12]
      exact (valuationIffNatGenerator_2 v _ 1).2 (by simpa using hpc)
    · simp only [hpc, ↓reduceIte]
      refine (ite_eq_left_iff.2 fun h => (h ?_).elim)
      refine ⟨W.baseChange ℚ, ⟨⟨1, (one_smul _ _).symm⟩, integralAtBaseChange v W⟩, ?_, ?_⟩
      · simp only [DivAt, hValuationEqWithZero, WithZero.exp_le_exp]; omega
      · rw [DivAt, baseChangeIdentity_12, valuationIffNatGenerator_2]; simpa using hpc
  · have hm : m = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun h => integerInProof_22 (Int.natCast_dvd.2 h)
    simp only [hm, integerInProof_22, ↓reduceIte]

private lemma twoCubicIdentity_4 (W : WeierstrassCurve ℂ) :
    {x : ℂ | twoCubic W x = 0}.Finite := by
  set P : Polynomial ℂ := .C 4 * .X ^ 3 + .C W.b₂ * .X ^ 2 + .C (2 * W.b₄) * .X + .C W.b₆
  have hP : P ≠ 0 := fun h ↦ by simpa [P] using congrArg (Polynomial.coeff · 3) h
  exact (Polynomial.finite_setOfPred_isRoot hP).subset fun x hx ↦ by
    simpa [P, twoCubic] using hx

private lemma curveAreaPos (hInt : WeierstrassCurveIntegrableCondition) (W : WeierstrassCurve ℂ) (hΔ : W.Δ ≠ 0) :
    0 < curveArea W := by
  have hnn : (0 : ℂ → ℝ) ≤ fun x ↦ ‖twoCubic W x‖⁻¹ := fun x ↦ by positivity
  have hpos : 0 < ∫ x : ℂ, ‖twoCubic W x‖⁻¹ := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg hnn (hInt W hΔ)]
    have hsupp : Function.support (fun x : ℂ ↦ ‖twoCubic W x‖⁻¹) =
        {x : ℂ | twoCubic W x = 0}ᶜ := by ext x; simp
    rw [hsupp, pos_iff_ne_zero]
    intro h0
    have huniv := MeasureTheory.measure_union_null
      ((twoCubicIdentity_4 W).measure_zero MeasureTheory.volume) h0
    rw [Set.union_compl_self] at huniv
    exact MeasureTheory.Measure.measure_univ_ne_zero.2 (NeZero.ne _) huniv
  exact mul_pos two_pos hpos

private lemma finrankNatAbs (hInt : WeierstrassCurveIntegrableCondition) : WeierstrassCurveIsGloballyMinimal_26 := by
  intro W hΔ hminImpl
  have hfin : (finrank ℚ ℚ : ℝ) = 1 := by simp
  have hPowBound_105 : W.Δ.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hΔ
  have habs : |(W.Δ : ℝ)| = (W.Δ.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hprime : ∀ p ∈ W.Δ.natAbs.primeFactors, p.Prime := fun _ ↦ Nat.prime_of_mem_primeFactors
  have hPrimeNatAbs : ∀ p, p.Prime → p ∉ W.Δ.natAbs.primeFactors → ¬ (p : ℤ) ∣ W.Δ :=
    fun p hp hs h => hs (Nat.mem_primeFactors.2 ⟨hp, Int.natCast_dvd.1 h, hPowBound_105⟩)
  have algebraMapInProof_159 : logMinDisc (W.baseChange ℚ) = log |(W.Δ : ℝ)| := by
    set g : ℕ → ℝ := fun p => (W.Δ.natAbs.factorization p : ℝ) * log p with hg
    have hf : ∀ v : HeightOneSpectrum (𝓞 ℚ), (minDiscOrd v (W.baseChange ℚ) : ℝ) *
        log (Ideal.absNorm v.asIdeal) = g (natGenerator v) := fun v => by
      rw [minDiscOrdEqNatAbs v W hΔ hminImpl, idealEqNatGenerator]
    rw [logMinDisc, hfin, div_one, habs, logEqPrimeFactors_5, finsum_congr hf,
      heightOneSpectrumEqSum_2 g _ hprime]
    intro p hp hs
    simp [hg, Nat.factorization_eq_zero_of_not_dvd fun h => hPrimeNatAbs p hp hs (Int.natCast_dvd.2 h)]
  refine ⟨algebraMapInProof_159, ?_, ?_⟩
  · set g : ℕ → ℝ := fun p => ((if (p : ℤ) ∣ W.Δ then
        (if (p : ℤ) ∣ W.c₄ then 2 else 1) else 0 : ℕ) : ℝ) * log p with hg
    have hf : ∀ v : HeightOneSpectrum (𝓞 ℚ), (condExp v (W.baseChange ℚ) : ℝ) *
        log (Ideal.absNorm v.asIdeal) = g (natGenerator v) := fun v => by
      rw [condExpEqNatGenerator v W hΔ hminImpl, idealEqNatGenerator]
    rw [logTameCond, hfin, div_one, corollariesInProof_3, natAbsPrimeFactors, Nat.cast_prod,
      Real.log_prod fun p hp => by
        have := (Nat.prime_of_mem_primeFactors hp).pos
        split_ifs <;> positivity,
      finsum_congr hf, heightOneSpectrumEqSum_2 g _ hprime]
    · refine Finset.sum_congr rfl fun p hp => ?_
      have integerInProof_22 : (p : ℤ) ∣ W.Δ := Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors hp)
      simp only [hg, integerInProof_22, ↓reduceIte]
      split_ifs <;> push_cast [Real.log_pow] <;> ring
    · exact fun p hp hs ↦ by simp [hg, hPrimeNatAbs p hp hs]
  · have hA := curveAreaPos hInt (W.map (Int.castRingHom ℂ))
      (by rw [WeierstrassCurve.map_Δ]; simpa using hΔ)
    have : Subsingleton (ℚ →+* ℂ) := ⟨fun f g => RingHom.ext_rat f g⟩
    have hmapImpl : (W.baseChange ℚ).map (Rat.castHom ℂ) = W.map (Int.castRingHom ℂ) := by
      rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]; congr 1
    rw [logMinDiscLog, faltingsHeightInt, algebraMapInProof_159, hfin, div_one,
      Fintype.sum_subsingleton _ (Rat.castHom ℂ), hmapImpl, baseChangeIdentity_11]
    have hn : ‖Rat.castHom ℂ (W.Δ : ℚ)‖ = |(W.Δ : ℝ)| := by simp [Complex.norm_intCast]
    have hValueNeZero_15 : |(W.Δ : ℝ)| ≠ 0 := abs_ne_zero.2 (Int.cast_ne_zero.2 hΔ)
    rw [hn, Real.log_mul hValueNeZero_15 (pow_ne_zero _ hA.ne'), Real.log_pow]
    ring

theorem corollariesInProof_479 : WeierstrassCurveIsGloballyMinimal_26 :=
  finrankNatAbs closedBallIndicator

end Corollaries
