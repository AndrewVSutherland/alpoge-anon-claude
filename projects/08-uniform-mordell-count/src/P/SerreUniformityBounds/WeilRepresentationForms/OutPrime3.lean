module
public import P.SerreUniformityBounds.WeilRepresentationForms.ArithmeticConditionCondition

public section

namespace Arithmetic.Variants.ModularFormHeights

open IsDedekindDomain NumberField

private theorem sumLeCard_4 {K ι : Type*} [Field K] {v : AbsoluteValue K ℝ} (hvImpl : IsNonarchimedean v)
    {c : ℝ} (hc : 0 ≤ c) (s : Finset ι) (g : ι → K) (h : ∀ i ∈ s, v (g i) ≤ c) :
    v (∑ i ∈ s, g i) ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hvImpl _ _).trans (max_le (h i (Finset.mem_insert_self i s))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk)))

private theorem sumLtM {K ι : Type*} [Field K] {v : AbsoluteValue K ℝ} (hvImpl : IsNonarchimedean v)
    {c : ℝ} (hc : 0 < c) (s : Finset ι) (g : ι → K) (h : ∀ i ∈ s, v (g i) < c) :
    v (∑ i ∈ s, g i) < c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hvImpl _ _).trans_lt (max_lt (h i (Finset.mem_insert_self i s))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk)))

private theorem oneIdentity_104 {K : Type*} [Field K] (v : AbsoluteValue K ℝ) {N : ℕ}
    (hN : N ≠ 0) {η : K} (hη : η ^ N = 1) : v η = 1 := by
  have h : v η ^ N = 1 := by rw [← map_pow, hη, map_one]
  exact (pow_eq_one_iff_of_nonneg (v.nonneg η) hN).1 h

private theorem subEqOne_13 {K : Type*} [Field K] {v : AbsoluteValue K ℝ}
    (hvImpl : IsNonarchimedean v) {N : ℕ} (hN : v N = 1) {η : K} (hη : η ^ N = 1) (hOneBound_22 : η ≠ 1) :
    v (1 - η) = 1 := by
  have inlInr : N ≠ 0 := by
    rintro rfl
    simp at hN
  have hpowImpl : ∀ i : ℕ, v (η ^ i) = 1 := fun i => by
    rw [map_pow, oneIdentity_104 v inlInr hη, one_pow]
  have hle : v (1 - η) ≤ 1 := by
    rw [sub_eq_add_neg]
    refine (hvImpl _ _).trans (max_le (by simp) ?_)
    rw [AbsoluteValue.map_neg, ← pow_one η, hpowImpl]
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  have htermImpl : ∀ i ∈ Finset.range N, v (1 - η ^ i) < 1 := fun i _ => by
    rw [← mul_neg_geom_sum, map_mul]
    have hs : v (∑ k ∈ Finset.range i, η ^ k) ≤ 1 :=
      sumLeCard_4 hvImpl zero_le_one _ _ fun k _ => (hpowImpl k).le
    exact (mul_le_of_le_one_right (v.nonneg _) hs).trans_lt hlt
  have hsum : (N : K) = ∑ i ∈ Finset.range N, (1 - η ^ i) := by
    rw [Finset.sum_sub_distrib, geom_sum_eq hOneBound_22, hη, sub_self, zero_div, sub_zero]
    simp
  have := sumLtM hvImpl zero_lt_one _ _ htermImpl
  rw [← hsum, hN] at this
  exact lt_irrefl _ this

private theorem subEqOne_11 {K : Type*} [Field K] {v : AbsoluteValue K ℝ}
    (hvImpl : IsNonarchimedean v) {N M : ℕ} (hN : v N = 1) (hMN : M < N) {ζ : K}
    (hζ : IsPrimitiveRoot ζ N) :
    ∃ S : Finset K, M < S.card ∧ ∀ a ∈ S, v a ≤ 1 ∧ ∀ b ∈ S, a ≠ b → v (a - b) = 1 := by
  classical
  have inlInr : N ≠ 0 := by omega
  have oneLeExpExp : ∀ a ∈ (Finset.range N).image (ζ ^ ·), a ^ N = 1 := by
    intro a ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  refine ⟨(Finset.range N).image (ζ ^ ·), ?_, fun a ha => ⟨?_, fun b hb hab => ?_⟩⟩
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    · exact hMN
    · intro i hi k hk hik
      exact hζ.pow_inj (Finset.mem_range.1 hi) (Finset.mem_range.1 hk) hik
  · exact (oneIdentity_104 v inlInr (oneLeExpExp a ha)).le
  · have ha1Impl : v a = 1 := oneIdentity_104 v inlInr (oneLeExpExp a ha)
    have ha0 : a ≠ 0 := by
      rintro rfl
      simp at ha1Impl
    have hdiff : a - b = a * (1 - b / a) := by field_simp
    have hη : (b / a) ^ N = 1 := by rw [div_pow, oneLeExpExp a ha, oneLeExpExp b hb, div_one]
    have hOneBound_22 : b / a ≠ 1 := fun h => hab ((div_eq_one_iff_eq ha0).1 h).symm
    rw [hdiff, map_mul, ha1Impl, subEqOne_13 hvImpl hN hη hOneBound_22, one_mul]

theorem outPrime_24 : SubalgebraValuationCondition := by
  intro F _ _ φ j w p M _ hp hj
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  set finiteIndexInProof_22 : ℂ := (ZMod.stdAddChar (1 : ZMod p) : ℂ) with zModStdAddChar_14
  set N : ℕ := p ^ (M + 1) with denInProof_14
  have inlInr : N ≠ 0 := pow_ne_zero _ hp0
  have hIsPrimitiveRootIdentity : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / N)) N :=
    Complex.isPrimitiveRoot_exp N inlInr
  set expInProof_170 : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
  have rpowLeRpowOfExponentLe : finiteIndexInProof_22 ^ p = 1 := by
    rw [zModStdAddChar_14, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  let K₀ : IntermediateField ℚ ℂ := φ.toRatAlgHom.fieldRange
  let E : IntermediateField ℚ ℂ := K₀ ⊔ IntermediateField.adjoin ℚ {finiteIndexInProof_22, expInProof_170}
  have : FiniteDimensional ℚ K₀ :=
    (AlgEquiv.ofInjectiveField φ.toRatAlgHom).toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({finiteIndexInProof_22, expInProof_170} : Set ℂ)) := by
    refine IntermediateField.finiteDimensional_adjoin fun x hx => ?_
    rcases hx with rfl | rfl
    · exact IsIntegral.of_pow (Nat.pos_of_ne_zero hp0) (by rw [rpowLeRpowOfExponentLe]; exact isIntegral_one)
    · exact IsIntegral.of_pow (Nat.pos_of_ne_zero inlInr) (by rw [hIsPrimitiveRootIdentity.pow_eq_one]; exact isIntegral_one)
  have : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_sup _ _
  have : NumberField E := { }
  have hEvalIdentity_8 : ∀ x, φ x ∈ E := fun x =>
    (le_sup_left : K₀ ≤ E) ⟨x, rfl⟩
  have hadj : ∀ z ∈ ({finiteIndexInProof_22, expInProof_170} : Set ℂ), z ∈ E := fun z hz =>
    (le_sup_right : IntermediateField.adjoin ℚ {finiteIndexInProof_22, expInProof_170} ≤ E) (IntermediateField.subset_adjoin ℚ _ hz)
  let _ : Algebra F E := (φ.codRestrict E hEvalIdentity_8).toAlgebra
  have halg : ∀ x, ((algebraMap F E x : E) : ℂ) = φ x := fun x => rfl
  obtain ⟨P, hPmax, hHPmaxIdeal⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) w.asIdeal
  have hPNeBot : P ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hPmax (RingOfIntegers.not_isField E)
  let W : HeightOneSpectrum (𝓞 E) := ⟨P, hPmax.isPrime, hPNeBot⟩
  have : W.asIdeal.LiesOver w.asIdeal := hHPmaxIdeal
  have he : w.asIdeal.ramificationIdx' W.asIdeal ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver W.asIdeal w.ne_bot
  have hb : (1 : NNReal) < 2 := by norm_num
  let v : AbsoluteValue E ℝ := W.adicAbv hb
  have hvImpl : ∀ x : F, v (algebraMap F E x) =
      (WithZeroMulInt.toNNReal (ne_zero_of_lt hb) (w.valuation F x ^ w.asIdeal.ramificationIdx' W.asIdeal) : ℝ) := by
    intro x
    rw [HeightOneSpectrum.valuation_liesOver E w W x]
    rfl
  have hIsNonarchimedeanEqHeightOne : IsNonarchimedean v := HeightOneSpectrum.isNonarchimedean_adicAbv W hb
  have hvp : v (p : E) = 1 := by
    rw [← map_natCast (algebraMap F E) p, hvImpl, hp, one_pow, map_one, NNReal.coe_one]
  have hvj : 1 < v (algebraMap F E j) := by
    rw [hvImpl]
    have h1 := WithZeroMulInt.toNNReal_strictMono hb (one_lt_pow₀ hj he)
    rw [map_one] at h1
    exact_mod_cast h1
  have hNMembership : v (N : E) = 1 := by rw [denInProof_14, Nat.cast_pow, map_pow, hvp, one_pow]
  have hIsPrimitiveRootEqMapOfInjective_2 : IsPrimitiveRoot (⟨expInProof_170, hadj expInProof_170 (by simp)⟩ : E) N :=
    IsPrimitiveRoot.of_map_of_injective (f := E.val) hIsPrimitiveRootIdentity Subtype.val_injective
  have hMN : M < N := (Nat.lt_succ_self M).trans (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
  obtain ⟨S, hS⟩ := subEqOne_11 hIsNonarchimedeanEqHeightOne hNMembership hMN hIsPrimitiveRootEqMapOfInjective_2
  refine ⟨E.toSubfield, v, hIsNonarchimedeanEqHeightOne, hEvalIdentity_8, hadj finiteIndexInProof_22 (by simp), ?_, ?_, S, hS⟩
  · intro a ha
    have h : a = algebraMap F E j := Subtype.ext (ha.trans (halg j).symm)
    rw [h]
    exact hvj
  · intro a ha
    have h : a = (p : E) := Subtype.ext (by rw [ha]; simp)
    rw [h]
    exact hvp

end Arithmetic.Variants.ModularFormHeights
