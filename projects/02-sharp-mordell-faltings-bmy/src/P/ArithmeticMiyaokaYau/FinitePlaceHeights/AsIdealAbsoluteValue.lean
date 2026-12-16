import P.ArithmeticMiyaokaYau.FinitePlaceHeights.FinitePlaceInf

noncomputable section

namespace Arithmetic.Parshin.PluricanonicalDegree

open Module NumberField DynamicalSetting
open scoped Classical

namespace closedSubmodule

theorem oneBound_12 {K : Type*} [Field K] (f : AbsoluteValue K ℝ)
    (hf : IsNonarchimedean f) {x : K} (hx : IsIntegral ℤ x) : f x ≤ 1 := by
  obtain ⟨p, hm, hp⟩ := hx
  by_contra h
  push_neg at h
  have logHeightLeFinrank : Polynomial.aeval x p = 0 := by rwa [Polynomial.aeval_def]
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_smul] at logHeightLeFinrank
  have hxm : x ^ p.natDegree = -∑ i ∈ Finset.range p.natDegree, p.coeff i • x ^ i :=
    eq_neg_of_add_eq_zero_right logHeightLeFinrank
  rcases Nat.eq_zero_or_pos p.natDegree with h0 | hpos
  · rw [h0] at logHeightLeFinrank
    simp at logHeightLeFinrank
  obtain ⟨b, hb, hle⟩ := hf.finset_image_add_of_nonempty (g := fun i => p.coeff i • x ^ i)
    (Finset.nonempty_range_iff.mpr hpos.ne')
  have hc : f (p.coeff b : K) ≤ 1 :=
    hf.apply_intCast_le_one (map_zero_le f 1) (map_one f) (map_neg_eq_map f)
  have h1 : f (x ^ p.natDegree) ≤ f x ^ b := by
    rw [hxm, AbsoluteValue.map_neg]
    refine hle.trans ?_
    simp only [zsmul_eq_mul, map_mul, map_pow]
    calc f (p.coeff b : K) * f x ^ b ≤ 1 * f x ^ b :=
          mul_le_mul_of_nonneg_right hc (pow_nonneg (f.nonneg x) _)
      _ = f x ^ b := one_mul _
  have h2 : f x ^ b < f x ^ p.natDegree := pow_lt_pow_right₀ h (Finset.mem_range.mp hb)
  rw [map_pow] at h1
  linarith

variable {F : Type} [Field F] [NumberField F]

def idealIdentity_3 (f : AbsoluteValue F ℝ) (hf : IsNonarchimedean f) (hle : ∀ y : 𝓞 F, f y ≤ 1) :
    Ideal (𝓞 F) where
  carrier := {y | f y < 1}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, map_add] at *
    exact lt_of_le_of_lt (hf _ _) (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' c a ha := by
    simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul] at *
    calc f c * f a ≤ 1 * f a := mul_le_mul_of_nonneg_right (hle c) (f.nonneg _)
      _ < 1 := by rw [one_mul]; exact ha

theorem idealIdentityIsPrime_2 (f : AbsoluteValue F ℝ) (hf : IsNonarchimedean f)
    (hle : ∀ y : 𝓞 F, f y ≤ 1) : (idealIdentity_3 f hf hle).IsPrime where
  ne_top' := by
    rw [Ideal.ne_top_iff_one]
    show ¬ f ((1 : 𝓞 F) : F) < 1
    simp
  mem_or_mem' {a b} hab := by
    show f a < 1 ∨ f b < 1
    have hab' : f a * f b < 1 := by
      have : f ((a * b : 𝓞 F) : F) < 1 := hab
      simpa using this
    by_contra h
    push_neg at h
    have : 1 ≤ f a * f b := by nlinarith
    linarith

theorem valuationEqAlgebraMap (P : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) {π : 𝓞 F}
    (hπ : π ∈ P.asIdeal) (hAsIdealNotMem : π ∉ P.asIdeal ^ 2) {x : 𝓞 F} (hx : x ≠ 0) :
    ∃ (k : ℕ) (s z : 𝓞 F), s ∉ P.asIdeal ∧ z ∉ P.asIdeal ∧ s * x = π ^ k * z := by
  classical
  have hex : ∃ n, x ∉ P.asIdeal ^ n := by
    by_contra h
    push_neg at h
    have hm : x ∈ ⨅ n : ℕ, P.asIdeal ^ n := Submodule.mem_iInf _ |>.mpr h
    rw [Ideal.iInf_pow_eq_bot_of_isDomain P.asIdeal P.isPrime.ne_top] at hm
    exact hx ((Submodule.mem_bot _).mp hm)
  have hN : x ∉ P.asIdeal ^ Nat.find hex := Nat.find_spec hex
  have inlInr : Nat.find hex ≠ 0 := by
    intro h
    apply hN
    rw [h, pow_zero]
    simp
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero inlInr
  have hxk : x ∈ P.asIdeal ^ k := by
    by_contra h
    exact Nat.find_min hex (by omega : k < Nat.find hex) h
  rw [hk] at hN
  have hdvd : P.asIdeal ∣ Ideal.span {π} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hπ)
  obtain ⟨J, hJImpl⟩ := hdvd
  have hJP : ¬ J ≤ P.asIdeal := by
    intro h
    apply hAsIdealNotMem
    have : Ideal.span {π} ≤ P.asIdeal ^ 2 := by
      rw [hJImpl, pow_two]
      exact Ideal.mul_mono_right h
    exact this (Ideal.mem_span_singleton_self π)
  have hJLeLog : ¬ J ^ k ≤ P.asIdeal := fun h => hJP (Ideal.IsPrime.le_of_pow_le h)
  obtain ⟨s, hsJImpl, hsP⟩ := Set.not_subset.mp hJLeLog
  have hsx : s * x ∈ Ideal.span {π ^ k} := by
    have : J ^ k * P.asIdeal ^ k = Ideal.span {π ^ k} := by
      rw [← mul_pow, mul_comm, ← hJImpl, Ideal.span_singleton_pow]
    rw [← this]
    exact Ideal.mul_mem_mul hsJImpl hxk
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp hsx
  refine ⟨k, s, z, hsP, fun hzPImpl => ?_, by rw [← hz, mul_comm]⟩
  have hmem : s * x ∈ P.asIdeal ^ (k + 1) := by
    rw [← hz, pow_succ']
    exact Ideal.mul_mem_mul hzPImpl (Ideal.pow_mem_pow hπ k)
  rcases Ideal.IsPrime.mul_mem_pow _ hmem with h | h
  · exact hsP h
  · exact hN h

theorem valueImpl (P : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) (f : AbsoluteValue F ℝ)
    (hle : ∀ y : 𝓞 F, f y ≤ 1) (hlt : ∀ y : 𝓞 F, f y < 1 ↔ y ∈ P.asIdeal)
    {π x s z : 𝓞 F} {k : ℕ} (hs : s ∉ P.asIdeal) (hz : z ∉ P.asIdeal)
    (h : s * x = π ^ k * z) :
    f x = f π ^ k := by
  have h1 : ∀ y : 𝓞 F, y ∉ P.asIdeal → f y = 1 := fun y hy =>
    le_antisymm (hle y) (not_lt.mp fun h' => hy ((hlt y).mp h'))
  have := congrArg (fun y : 𝓞 F => f (y : F)) h
  push_cast at this
  simp only [map_mul, map_pow] at this
  rw [h1 s hs, h1 z hz] at this
  simpa using this

end closedSubmodule

theorem closedSubmodule : ArithmeticCondition_58 := by
  intro F _ _ _ v hvImpl ⟨n, hn0Impl, hn⟩
  let w : AbsoluteValue F ℝ := v.comp (algebraMap F AlgebraicClosureCarrier).injective
  have hw : ∀ a : F, w a = v (up a) := fun a => rfl
  have hIsNonarchimedeanIdentity : IsNonarchimedean w := fun a b => by
    simp only [hw, map_add]
    exact hvImpl _ _
  have hle : ∀ y : 𝓞 F, w y ≤ 1 := fun y =>
    closedSubmodule.oneBound_12 w hIsNonarchimedeanIdentity (RingOfIntegers.isIntegral_coe y)
  have hprime := closedSubmodule.idealIdentityIsPrime_2 w hIsNonarchimedeanIdentity hle
  have hNeInProof : closedSubmodule.idealIdentity_3 w hIsNonarchimedeanIdentity hle ≠ ⊥ := by
    intro h
    have hmem : (n : 𝓞 F) ∈ closedSubmodule.idealIdentity_3 w hIsNonarchimedeanIdentity hle := by
      show w ((n : 𝓞 F) : F) < 1
      rw [hw]
      simpa using hn
    rw [h, Submodule.mem_bot] at hmem
    exact hn0Impl (by exact_mod_cast hmem)
  let P : IsDedekindDomain.HeightOneSpectrum (𝓞 F) := ⟨_, hprime, hNeInProof⟩
  let l : FinitePlace F := FinitePlace.mk P
  have valuationInProof_86 : ∀ y : 𝓞 F, w y < 1 ↔ y ∈ P.asIdeal := fun y => Iff.rfl
  have hll : ∀ y : 𝓞 F, l.1 y ≤ 1 := fun y => FinitePlace.norm_le_one F P y
  have hlt : ∀ y : 𝓞 F, l.1 y < 1 ↔ y ∈ P.asIdeal := fun y =>
    FinitePlace.norm_lt_one_iff_mem F P y
  obtain ⟨π, primrecSuccPolynomial, hAsIdealNotMem⟩ := Ideal.exists_mem_pow_notMem_pow_succ P.asIdeal P.ne_bot
    P.isPrime.ne_top 1
  rw [pow_one] at primrecSuccPolynomial
  have hValueNeZero : π ≠ 0 := by
    rintro rfl
    exact hAsIdealNotMem (Submodule.zero_mem _)
  have hIdealIdentity_10 : (π : F) ≠ 0 := by exact_mod_cast hValueNeZero
  have hValuationDistinct_5 : 0 < w π ∧ w π < 1 := ⟨w.pos hIdealIdentity_10, (valuationInProof_86 π).mpr primrecSuccPolynomial⟩
  have hExpIdentity_14 : 0 < l.1 π ∧ l.1 π < 1 := ⟨l.1.pos hIdealIdentity_10, (hlt π).mpr primrecSuccPolynomial⟩
  have key : ∀ a : F, l.1 a < 1 → w a < 1 := by
    intro a ha
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    obtain ⟨c, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) a
    have hd0Impl : d ≠ 0 := nonZeroDivisors.ne_zero hd
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp at ha0
    obtain ⟨toSubringInProof, sc, zc, hscImpl, hzcImpl, hc⟩ := closedSubmodule.valuationEqAlgebraMap P primrecSuccPolynomial hAsIdealNotMem hc0
    obtain ⟨detBound, sd, cardIdentityEqZero, hsdImpl, distMvPolynomial, hdd⟩ := closedSubmodule.valuationEqAlgebraMap P primrecSuccPolynomial hAsIdealNotMem hd0Impl
    have lc := closedSubmodule.valueImpl P l.1 hll hlt hscImpl hzcImpl hc
    have ld := closedSubmodule.valueImpl P l.1 hll hlt hsdImpl distMvPolynomial hdd
    have analyticAtEqDet := closedSubmodule.valueImpl P w hle valuationInProof_86 hscImpl hzcImpl hc
    have wd := closedSubmodule.valueImpl P w hle valuationInProof_86 hsdImpl distMvPolynomial hdd
    rw [map_div₀, lc, ld, div_lt_one (pow_pos hExpIdentity_14.1 _)] at ha
    have hk : detBound < toSubringInProof := (pow_lt_pow_iff_right_of_lt_one₀ hExpIdentity_14.1 hExpIdentity_14.2).mp ha
    rw [map_div₀, analyticAtEqDet, wd, div_lt_one (pow_pos hValuationDistinct_5.1 _)]
    exact pow_lt_pow_right_of_lt_one₀ hValuationDistinct_5.1 hValuationDistinct_5.2 hk
  have hnt : l.1.IsNontrivial := ⟨π, hIdealIdentity_10, hExpIdentity_14.2.ne⟩
  have heq := AbsoluteValue.isEquiv_of_lt_one_imp hnt key
  obtain ⟨c, hc, hfunImpl⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp heq
  exact ⟨l, hvImpl, c, hc, fun a => (congrFun hfunImpl a).symm⟩

end Arithmetic.Parshin.PluricanonicalDegree
