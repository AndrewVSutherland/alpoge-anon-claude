module
public import P.SerreUniformityBounds.JInvariantValuations.ArithmeticVariantsCondition3

@[expose] public section

noncomputable section

namespace Arithmetic.Variants.ModularFormHeights

open AbcStatement Corollaries IsDedekindDomain NumberField Real Module
open scoped Classical

namespace ArithmeticVariantsCondition_92

variable {F : Type} [Field F] [NumberField F]

lemma vAddIffValuation_8 {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0) :
    vAdd v x = 0 ↔ v.valuation F x = 1 := by
  have h0 : v.valuation F x ≠ 0 := by simpa using hx
  constructor
  · intro h
    have h' : WithZero.log (v.valuation F x) = 0 := by
      unfold vAdd at h; omega
    rw [← WithZero.exp_log h0, h', WithZero.exp_zero]
  · intro h
    simp [vAdd, h]

lemma vAddIffValuation_3 {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0) :
    0 ≤ vAdd v x ↔ v.valuation F x ≤ 1 := by
  have h0 : v.valuation F x ≠ 0 := by simpa using hx
  unfold vAdd
  rw [neg_nonneg, WithZero.log_le_iff_le_exp h0, WithZero.exp_zero]

lemma vAddIdentity_2 {v : HeightOneSpectrum (𝓞 F)} {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    vAdd v (x * y) = vAdd v x + vAdd v y := by
  have hx0 : v.valuation F x ≠ 0 := by simpa using hx
  have hy0 : v.valuation F y ≠ 0 := by simpa using hy
  unfold vAdd
  rw [map_mul, WithZero.log_mul hx0 hy0]
  ring

lemma vAddIdentity_18 {v : HeightOneSpectrum (𝓞 F)} {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    vAdd v (x / y) = vAdd v x - vAdd v y := by
  have hx0 : v.valuation F x ≠ 0 := by simpa using hx
  have hy0 : v.valuation F y ≠ 0 := by simpa using hy
  unfold vAdd
  rw [map_div₀, WithZero.log_div hx0 hy0]
  ring

lemma vAddIdentity_3 (v : HeightOneSpectrum (𝓞 F)) (x : F) (n : ℕ) :
    vAdd v (x ^ n) = n * vAdd v x := by
  unfold vAdd
  rw [map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

lemma valuationLeOne_3 (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) : v.valuation F (n : F) ≤ 1 := by
  simpa using v.valuation_le_one (n : 𝓞 F)

lemma vAddNonneg (v : HeightOneSpectrum (𝓞 F)) {n : ℕ} (hn : n ≠ 0) : 0 ≤ vAdd v (n : F) :=
  (vAddIffValuation_3 (by exact_mod_cast hn)).2 (valuationLeOne_3 v n)

lemma valuationEqOne_123 {v : HeightOneSpectrum (𝓞 F)} {p : ℕ} (hp : p ≠ 0)
    (h : v.valuation F ((6 * p : ℕ) : F) = 1) : v.valuation F (1728 : F) = 1 := by
  have valuationInProof_87 : vAdd v ((6 * p : ℕ) : F) = 0 :=
    (vAddIffValuation_8 (by exact_mod_cast Nat.mul_ne_zero (by norm_num) hp)).2 h
  have hPowEqRpowNonneg_7 : ((6 * p : ℕ) : F) = 2 * 3 * (p : F) := by push_cast; ring
  have hPowIdentity_936 : (1728 : F) = 2 ^ 6 * 3 ^ 3 := by norm_num
  have h2 : 0 ≤ vAdd v (2 : F) := by simpa using vAddNonneg (F := F) v (n := 2) (by norm_num)
  have h3 : 0 ≤ vAdd v (3 : F) := by simpa using vAddNonneg (F := F) v (n := 3) (by norm_num)
  have hpn := vAddNonneg (F := F) v hp
  have n2Impl : (2 : F) ≠ 0 := by norm_num
  have toNNRealSubmodule : (3 : F) ≠ 0 := by norm_num
  have valuationIdentity_7 : (p : F) ≠ 0 := by exact_mod_cast hp
  rw [hPowEqRpowNonneg_7, vAddIdentity_2 (mul_ne_zero n2Impl toNNRealSubmodule) valuationIdentity_7, vAddIdentity_2 n2Impl toNNRealSubmodule] at valuationInProof_87
  refine (vAddIffValuation_8 (by norm_num)).1 ?_
  rw [hPowIdentity_936, vAddIdentity_2 (pow_ne_zero _ n2Impl) (pow_ne_zero _ toNNRealSubmodule), vAddIdentity_3, vAddIdentity_3]
  omega

lemma addBound_650 {k : ℕ} {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ 0 ∨ b ≠ 0)
    (hk : k = 2 ∨ k = 10 ∧ (3 : ℤ) ∣ a) : (1 : ℝ) ≤ a / 3 + b / 2 + (arithmeticVariants_15 k a b : ℝ) / 24 := by
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
  unfold arithmeticVariants_15
  split_ifs with h1 h2 h3
  · have : (b : ℝ) = 1 := by exact_mod_cast h1
    push_cast; linarith
  · have : (a : ℝ) = 1 := by exact_mod_cast h2.2
    push_cast; linarith
  · have : (a : ℝ) = 2 := by exact_mod_cast h3.2
    push_cast; linarith
  · have : 3 ≤ a ∨ 2 ≤ b := by omega
    rcases this with h | h
    · have : (3 : ℝ) ≤ a := by exact_mod_cast h
      push_cast; linarith
    · have : (2 : ℝ) ≤ b := by exact_mod_cast h
      push_cast; linarith

lemma valuationBound_80 (v : HeightOneSpectrum (𝓞 F)) {j : F} (hj : j ≠ 0) (hj' : j - 1728 ≠ 0) {m k : ℕ}
    (hm : v.valuation F (m : F) = 1 → v.valuation F (1728 : F) = 1)
    (hk : v.valuation F (m : F) = 1 → 0 ≤ vAdd v j → k = 2 ∨ k = 10 ∧ (3 : ℤ) ∣ vAdd v j) :
    (if v.valuation F (j / 1728) ≠ 1 ∨ v.valuation F (j / 1728 - 1) ≠ 1 then (1 : ℝ) else 0) ≤
      (if v.valuation F (m : F) ≠ 1 then (1 : ℝ) else 0) + (if 1 < v.valuation F j then (1 : ℝ) else 0) +
        (((max 0 (vAdd v j) : ℤ) : ℝ) / 3 + ((max 0 (vAdd v (j - 1728)) : ℤ) : ℝ) / 2 +
          (valuationVAdd m k j v : ℝ) / 24) := by
  have hL : (if v.valuation F (j / 1728) ≠ 1 ∨ v.valuation F (j / 1728 - 1) ≠ 1 then (1 : ℝ) else 0) ≤ 1 := by
    split_ifs <;> norm_num
  have hA : (0 : ℝ) ≤ (if v.valuation F (m : F) ≠ 1 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  have hB : (0 : ℝ) ≤ (if 1 < v.valuation F j then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  have hZImpl : (0 : ℝ) ≤ ((max 0 (vAdd v j) : ℤ) : ℝ) := by exact_mod_cast le_max_left _ _
  have hZ' : (0 : ℝ) ≤ ((max 0 (vAdd v (j - 1728)) : ℤ) : ℝ) := by exact_mod_cast le_max_left _ _
  have hG : (0 : ℝ) ≤ (valuationVAdd m k j v : ℝ) := by positivity
  by_cases h6Impl : v.valuation F (m : F) = 1
  swap
  · rw [ite_eq_left h6Impl]; linarith
  by_cases valuationWithZero_4 : 1 < v.valuation F j
  · rw [ite_eq_left valuationWithZero_4]; linarith
  have hint : v.valuation F j ≤ 1 := not_lt.1 valuationWithZero_4
  have h1728 := hm h6Impl
  have ha : 0 ≤ vAdd v j := (vAddIffValuation_3 hj).2 hint
  have hb : 0 ≤ vAdd v (j - 1728) := by
    refine (vAddIffValuation_3 hj').2 ((Valuation.map_sub _ _ _).trans ?_)
    rw [h1728]
    exact max_le hint le_rfl
  have hSphereMembership : valuationVAdd m k j v = arithmeticVariants_15 k (vAdd v j) (vAdd v (j - 1728)) := by
    unfold valuationVAdd
    rw [ite_eq_left (⟨h6Impl, ha⟩ : _ ∧ _)]
  rw [hSphereMembership, max_eq_right ha, max_eq_right hb]
  by_cases hab : vAdd v j = 0 ∧ vAdd v (j - 1728) = 0
  · have e1 : v.valuation F (j / 1728) = 1 := by
      rw [map_div₀, h1728, div_one]
      exact (vAddIffValuation_8 hj).1 hab.1
    have e2 : v.valuation F (j / 1728 - 1) = 1 := by
      have : j / 1728 - 1 = (j - 1728) / 1728 := by field_simp
      rw [this, map_div₀, h1728, div_one]
      exact (vAddIffValuation_8 hj').1 hab.2
    rw [ite_eq_right (by simp [e1, e2])]
    have ha' : (0 : ℝ) ≤ vAdd v j := by exact_mod_cast ha
    have hb' : (0 : ℝ) ≤ vAdd v (j - 1728) := by exact_mod_cast hb
    have hg' : (0 : ℝ) ≤ (arithmeticVariants_15 k (vAdd v j) (vAdd v (j - 1728)) : ℝ) := by positivity
    linarith
  · have hab' : vAdd v j ≠ 0 ∨ vAdd v (j - 1728) ≠ 0 := by tauto
    have := addBound_650 ha hb hab' (hk h6Impl ha)
    linarith


lemma valuationBound_88 (v : HeightOneSpectrum (𝓞 F)) {j : F} (hj : j ≠ 0) (hj' : j - 1728 ≠ 0) {m k : ℕ}
    (hm : v.valuation F (m : F) = 1 → v.valuation F (1728 : F) = 1)
    (hk : v.valuation F (m : F) = 1 → 0 ≤ vAdd v j → k = 2 ∨ k = 10 ∧ (3 : ℤ) ∣ vAdd v j) :
    (if v.valuation F (j / 1728) ≠ 1 ∨ v.valuation F (j / 1728 - 1) ≠ 1 then (1 : ℝ) else 0) *
        log (Ideal.absNorm v.asIdeal) ≤
      (if v.valuation F (m : F) ≠ 1 then (1 : ℝ) else 0) * log (Ideal.absNorm v.asIdeal) +
        (if 1 < v.valuation F j then (1 : ℝ) else 0) * log (Ideal.absNorm v.asIdeal) +
        ((max 0 (vAdd v j) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) / 3 +
        ((max 0 (vAdd v (j - 1728)) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) / 2 +
        (valuationVAdd m k j v : ℝ) * log (Ideal.absNorm v.asIdeal) / 24 := by
  have h := mul_le_mul_of_nonneg_right (valuationBound_80 v hj hj' hm hk)
    (Real.log_natCast_nonneg (Ideal.absNorm v.asIdeal))
  calc _ ≤ _ := h
    _ = _ := by ring

lemma infiniteHeightOneSpectrum : Infinite (HeightOneSpectrum (𝓞 F)) := by
  have hinj := FaithfulSMul.algebraMap_injective ℤ (𝓞 F)
  have hoverImpl : ∀ q : Nat.Primes, ∃ Q : Ideal (𝓞 F), Q.IsPrime ∧ Ideal.under ℤ Q = Ideal.span {((q : ℕ) : ℤ)} := by
    intro q
    have : (Ideal.span {((q : ℕ) : ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime (by exact_mod_cast q.2.ne_zero)).mpr (Nat.prime_iff_prime_int.mp q.2)
    refine Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain _ ?_
    rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]
    exact bot_le
  choose Q hQ hAevalEqZero_3 using hoverImpl
  have hmem : ∀ q : Nat.Primes, algebraMap ℤ (𝓞 F) ((q : ℕ) : ℤ) ∈ Q q := fun q => by
    rw [← Ideal.mem_comap]
    change _ ∈ Ideal.under ℤ (Q q)
    rw [hAevalEqZero_3 q]
    exact Ideal.mem_span_singleton_self _
  let e : Nat.Primes → HeightOneSpectrum (𝓞 F) := fun q => ⟨Q q, hQ q, fun h => by
    have := hmem q
    rw [h, Ideal.mem_bot] at this
    exact q.2.ne_zero (by exact_mod_cast hinj (this.trans (map_zero _).symm))⟩
  refine Infinite.of_injective e fun q r h => ?_
  have hspanImpl : Ideal.span {((q : ℕ) : ℤ)} = Ideal.span {((r : ℕ) : ℤ)} := by
    rw [← hAevalEqZero_3 q, ← hAevalEqZero_3 r]
    exact congrArg (fun v : HeightOneSpectrum (𝓞 F) => Ideal.under ℤ v.asIdeal) h
  rw [Ideal.span_singleton_eq_span_singleton, Int.associated_iff_natAbs] at hspanImpl
  exact Subtype.ext (by simpa using hspanImpl)

lemma logPos_4 (v : HeightOneSpectrum (𝓞 F)) : 0 < log (Ideal.absNorm v.asIdeal) := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by exact_mod_cast NumberField.HeightOneSpectrum.absNorm_ne_zero v
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  exact Real.log_pos (by exact_mod_cast Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨h0, h1⟩)

lemma logarithmicRadicalEqZero {x : F}
    (h : ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1) : logarithmicRadical x = 0 := by
  have := infiniteHeightOneSpectrum (F := F)
  unfold logarithmicRadical
  rw [finsum_of_infinite_support, zero_div]
  refine Set.infinite_univ.mono fun v _ => ?_
  rw [Function.mem_support, finsum_eq_if, ite_eq_left (h v)]
  exact (logPos_4 v).ne'

lemma valuationEqOne_62 {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0)
    (h : v ∉ HeightOneSpectrum.Support (𝓞 F) x ∪ HeightOneSpectrum.Support (𝓞 F) x⁻¹) :
    v.valuation F x = 1 := by
  have h1 : ¬ 1 < v.valuation F x := fun hh => h (Or.inl hh)
  have h2 : ¬ 1 < v.valuation F x⁻¹ := fun hh => h (Or.inr hh)
  rw [map_inv₀] at h2
  have h0 : 0 < v.valuation F x := zero_lt_iff.mpr (by simpa using hx)
  exact le_antisymm (not_lt.1 h1) ((inv_le_one₀ h0).1 (not_lt.1 h2))

omit [NumberField F] in
lemma sumIdentity_538 (s : Finset (HeightOneSpectrum (𝓞 F))) (f : HeightOneSpectrum (𝓞 F) → ℝ)
    (hf : ∀ v, v ∉ s → f v = 0) : ∑ᶠ v, f v = ∑ v ∈ s, f v :=
  finsum_eq_sum_of_support_subset f fun v hvImpl => by
    by_contra h
    exact hvImpl (hf v (by simpa using h))

omit [NumberField F] in
lemma sumIdentity_463 (s : Finset (HeightOneSpectrum (𝓞 F))) (P : HeightOneSpectrum (𝓞 F) → Prop)
    [DecidablePred P] (g : HeightOneSpectrum (𝓞 F) → ℝ) (hP : ∀ v, v ∉ s → ¬ P v) :
    (∑ᶠ (v) (_ : P v), g v) = ∑ v ∈ s, (if P v then (1 : ℝ) else 0) * g v := by
  rw [sumIdentity_538 s _ fun v hvImpl => by rw [finsum_eq_if]; simp [hP v hvImpl]]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [finsum_eq_if]
  split_ifs <;> simp

lemma valuationIdentity_142 {v : HeightOneSpectrum (𝓞 F)} {j : F} (h1728 : v.valuation F (1728 : F) = 1)
    (h1 : v.valuation F j = 1) (h2 : v.valuation F (j - 1728) = 1) :
    v.valuation F (j / 1728) = 1 ∧ v.valuation F (j / 1728 - 1) = 1 := by
  refine ⟨by rw [map_div₀, h1728, div_one, h1], ?_⟩
  have : j / 1728 - 1 = (j - 1728) / 1728 := by field_simp
  rw [this, map_div₀, h1728, div_one, h2]

end ArithmeticVariantsCondition_92

open ArithmeticVariantsCondition_92 in
theorem logLogLeLog : ArithmeticVariantsCondition_92 := by
  intro algebraMapInProof_158 F _ _ W p k hΔ hp hk valuationWithZero_4 hSphereMembership
  have hp0 : p ≠ 0 := by omega
  have hValueEqZero_17 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hLogEqLogNonneg_2 : log 3 ≤ log p := Real.log_le_log (by norm_num) hValueEqZero_17
  have hLogIdentity_5 : 0 < log 3 := Real.log_pos (by norm_num)
  have hFinrankIdentity : 0 ≤ ht (jInv W) := by unfold ht; positivity
  have hrhs : 0 ≤ (23 / 24 + 1 / (p : ℝ)) * ht (jInv W) + 50 * log p := by
    have : 0 ≤ (23 / 24 + 1 / (p : ℝ)) * ht (jInv W) := by positivity
    linarith
  set j := jInv W with hJInvEqPow
  by_cases hj : j = 0
  · rw [logarithmicRadicalEqZero fun v => Or.inl (by simp [hj])]
    exact hrhs
  by_cases hj' : j - 1728 = 0
  · have h0 : j / 1728 - 1 = 0 := by rw [sub_eq_zero.1 hj']; norm_num
    rw [logarithmicRadicalEqZero fun v =>              Or.inr (by simp [h0])]
    exact hrhs
  have hc4Impl : W.c₄ ≠ 0 := fun h => hj (by simp [hJInvEqPow, jInv, h])
  have hk' : ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F ((6 * p : ℕ) : F) = 1 → 0 ≤ vAdd v j →
      k = 2 ∨ k = 10 ∧ (3 : ℤ) ∣ vAdd v j := by
    intro v h6Impl ha
    rcases hk with hk | ⟨hk, h3⟩
    · exact Or.inl hk
    · refine Or.inr ⟨hk, ?_⟩
      have e : vAdd v j = 3 * vAdd v W.c₄ - vAdd v W.Δ := by
        rw [hJInvEqPow, jInv, vAddIdentity_18 (pow_ne_zero _ hc4Impl) hΔ, vAddIdentity_3]
        push_cast
        ring
      rw [e]
      exact dvd_sub (dvd_mul_right _ _) (h3 v h6Impl ha)
  have hc0 : ((6 * p : ℕ) : F) ≠ 0 := by exact_mod_cast Nat.mul_ne_zero (by norm_num) hp0
  set s := (((HeightOneSpectrum.Support.finite (𝓞 F) j).union (HeightOneSpectrum.Support.finite (𝓞 F) j⁻¹)).union
    (((HeightOneSpectrum.Support.finite (𝓞 F) (j - 1728)).union
      (HeightOneSpectrum.Support.finite (𝓞 F) (j - 1728)⁻¹)).union
      ((HeightOneSpectrum.Support.finite (𝓞 F) ((6 * p : ℕ) : F)).union
        (HeightOneSpectrum.Support.finite (𝓞 F) ((6 * p : ℕ) : F)⁻¹)))).toFinset with hs
  have hout : ∀ v, v ∉ s → v.valuation F j = 1 ∧ v.valuation F (j - 1728) = 1 ∧
      v.valuation F ((6 * p : ℕ) : F) = 1 := by
    intro v hvImpl
    rw [hs, Set.Finite.mem_toFinset] at hvImpl
    exact ⟨valuationEqOne_62 hj fun h => hvImpl (Or.inl h),
      valuationEqOne_62 hj' fun h => hvImpl (Or.inr (Or.inl h)),
      valuationEqOne_62 hc0 fun h => hvImpl (Or.inr (Or.inr h))⟩
  have subalgebraInProof_4 := sumIdentity_463 s (fun v => v.valuation F (j / 1728) ≠ 1 ∨ v.valuation F (j / 1728 - 1) ≠ 1)
    (fun v => log (Ideal.absNorm v.asIdeal)) fun v hvImpl => by
      obtain ⟨h1, h2, h3⟩ := hout v hvImpl
      have := valuationIdentity_142 (valuationEqOne_123 hp0 h3) h1 h2
      simp [this.1, this.2]
  have ContainsSpecialLinearCharZero := sumIdentity_463 s (fun v => v.valuation F ((6 * p : ℕ) : F) ≠ 1)
    (fun v => log (Ideal.absNorm v.asIdeal)) fun v hvImpl h => h (hout v hvImpl).2.2
  have EB := sumIdentity_463 s (fun v => 1 < v.valuation F j)
    (fun v => log (Ideal.absNorm v.asIdeal)) fun v hvImpl => by simp [(hout v hvImpl).1]
  have hUXY := sumIdentity_538 s
    (fun v => ((max 0 (vAdd v j) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) fun v hvImpl => by
      simp [(vAddIffValuation_8 hj).2 (hout v hvImpl).1]
  have hSumIdentityIdentity_6 := sumIdentity_538 s
    (fun v => ((max 0 (vAdd v (j - 1728)) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) fun v hvImpl => by
      simp [(vAddIffValuation_8 hj').2 (hout v hvImpl).2.1]
  have hSumIdentityIdentity := sumIdentity_538 s
    (fun v => (valuationVAdd (6 * p) k j v : ℝ) * log (Ideal.absNorm v.asIdeal)) fun v hvImpl => by
      obtain ⟨h1, h2, h3⟩ := hout v hvImpl
      have ha := (vAddIffValuation_8 hj).2 h1
      have hb := (vAddIffValuation_8 hj').2 h2
      have : valuationVAdd (6 * p) k j v = 0 := by
        unfold valuationVAdd
        rw [ite_eq_left (⟨h3, ha.ge⟩ : _ ∧ _), ha, hb]
        simp [arithmeticVariants_15]
      simp [this]
  obtain ⟨hInlIdentity_24, hsub, hM⟩ := algebraMapInProof_158 F j (6 * p) (by omega)
  obtain ⟨hAbsoluteValue_2, -, -⟩ := algebraMapInProof_158 F (j - 1728) 1 le_rfl
  unfold heightOneSpectrumValuation_3 at valuationWithZero_4
  rw [ContainsSpecialLinearCharZero] at hM
  rw [EB] at valuationWithZero_4
  rw [hUXY] at hInlIdentity_24
  rw [hSumIdentityIdentity_6] at hAbsoluteValue_2
  rw [hSumIdentityIdentity] at hSphereMembership
  have key := Finset.sum_le_sum (s := s) fun v _ =>
    valuationBound_88 v hj hj' (m := 6 * p) (k := k) (valuationEqOne_123 hp0) (hk' v)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_div] at key
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have valuationInProof_87 : log ((6 * p : ℕ) : ℝ) = log 6 + log p := by
    push_cast
    exact Real.log_mul (by norm_num) (by positivity)
  have h6Impl : log 6 ≤ 2 * log 3 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hLogIdentity_117 : log 3456 ≤ 8 * log 3 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  rw [valuationInProof_87] at hM
  unfold logarithmicRadical
  rw [subalgebraInProof_4, add_mul]
  have hsplit : ∀ a b c d e D : ℝ,
      (a + b + c / 3 + d / 2 + e / 24) / D = a / D + b / D + c / D / 3 + d / D / 2 + e / D / 24 := by
    intros; ring
  have hkeyImpl := div_le_div_of_nonneg_right key hd.le
  rw [hsplit] at hkeyImpl
  linarith

end Arithmetic.Variants.ModularFormHeights
