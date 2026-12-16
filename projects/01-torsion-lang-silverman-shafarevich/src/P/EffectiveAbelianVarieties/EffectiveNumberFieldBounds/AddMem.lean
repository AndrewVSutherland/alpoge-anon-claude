import P.EffectiveAbelianVarieties.EffectiveNumberFieldBounds.ComputableMonotone

namespace ComputableAlgebraicNumbers

def PadicAlgClCondition_2 (k : Type) [Field k] (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (ι : k →+* PadicAlgCl p) (z : k), z ≠ 0 → ∃ m : ℤ, ‖ι z‖ = (p : ℝ) ^ m

end ComputableAlgebraicNumbers

namespace ComputableAlgebraicNumbers.PadicAlgClNormedFieldTheory

open NumberField IsDedekindDomain WithZero

section Ultra
variable {Ω : Type*} [NormedField Ω] [IsUltrametricDist Ω] {a b : Ω} {c : ℝ}

theorem normLtC (ha : ‖a‖ < c) (hb : ‖b‖ < c) : ‖a + b‖ < c :=
  (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt ha hb)

theorem add_memInProof (ha : ‖a‖ ≤ c) (hb : ‖b‖ ≤ c) : ‖a + b‖ ≤ c :=
  (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)

theorem valuationLtOne_19 (ha : ‖a‖ < c) (hb : ‖b‖ < c) : ‖a - b‖ < c := by
  rw [sub_eq_add_neg]; exact normLtC ha (by rwa [norm_neg])

theorem coordLeWithZero (ha : ‖a‖ ≤ c) (hb : ‖b‖ ≤ c) : ‖a - b‖ ≤ c := by
  rw [sub_eq_add_neg]; exact add_memInProof ha (by rwa [norm_neg])

theorem normIdentity_7 (h : ‖a - b‖ < ‖a‖) : ‖b‖ = ‖a‖ := by
  refine le_antisymm ?_ (not_lt.1 fun h' => ?_)
  · simpa using coordLeWithZero (le_refl ‖a‖) h.le
  · simpa using normLtC h h'

theorem infinitePlaceLeLogHeight {ι : Type*} (s : Finset ι) {f : ι → Ω} (hc : 0 ≤ c) (h : ∀ i ∈ s, ‖f i‖ ≤ c) :
    ‖∑ i ∈ s, f i‖ ≤ c :=
  Finset.sum_induction f (fun x => ‖x‖ ≤ c) (fun _ _ => add_memInProof) (by simpa using hc) h

theorem sumEqRange_2 {ι : Type*} (s : Finset ι) {f : ι → Ω} (hc : 0 < c) (h : ∀ i ∈ s, ‖f i‖ < c) :
    ‖∑ i ∈ s, f i‖ < c :=
  Finset.sum_induction f (fun x => ‖x‖ < c) (fun _ _ => normLtC) (by simpa using hc) h

theorem normLeOneInProof_2 (hx : IsIntegral ℤ a) : ‖a‖ ≤ 1 := by
  have := (Valuation.integer.integers (NormedField.valuation (K := Ω))).mem_of_integral
    (hx.tower_top)
  exact_mod_cast (Valuation.mem_integer_iff _ _).1 this

end Ultra

variable {p : ℕ} [hp : Fact p.Prime]

theorem padicAlgClEqNorm (n : ℤ) : ‖(n : PadicAlgCl p)‖ = ‖(n : ℚ_[p])‖ := by
  rw [← PadicAlgCl.norm_extends]; simp

theorem idealEqFinrank_3 (n : ℕ) : ‖(n : PadicAlgCl p)‖ = ‖(n : ℚ_[p])‖ := by
  rw [← PadicAlgCl.norm_extends]; simp

theorem padicAlgClIdentity : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by rw [idealEqFinrank_3, Padic.norm_p]

theorem pStrictBound : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt

theorem padicAlgClIff {n : ℕ} : ‖(n : PadicAlgCl p)‖ < 1 ↔ p ∣ n := by
  rw [idealEqFinrank_3, Padic.norm_natCast_lt_one_iff]

variable {k : Type} [Field k] [NumberField k] (ι : k →+* PadicAlgCl p)

omit [NumberField k] in
theorem natAbsIsNonarchimedean (x : 𝓞 k) : ‖ι x‖ ≤ 1 := normLeOneInProof_2 (x.isIntegral_coe.map ι.toIntAlgHom)

def isPrimeIffEval : HeightOneSpectrum (𝓞 k) where
  asIdeal :=
    { carrier := {x | ‖ι x‖ < 1}
      add_mem' := fun {a b} ha hb => by
        change ‖ι ((a + b : 𝓞 k) : k)‖ < 1
        push_cast
        rw [map_add]
        exact normLtC ha hb
      zero_mem' := by simp
      smul_mem' := fun a b hb => by
        change ‖ι ((a * b : 𝓞 k) : k)‖ < 1
        push_cast
        rw [map_mul, norm_mul]
        exact mul_lt_one_of_nonneg_of_lt_one_right (natAbsIsNonarchimedean ι a) (norm_nonneg _) hb }
  isPrime := by
    refine ⟨(Ideal.ne_top_iff_one _).2 fun h => ?_, fun {a b} h => ?_⟩
    · have : ‖ι ((1 : 𝓞 k) : k)‖ < 1 := h
      simp at this
    · have h1 : ‖ι ((a * b : 𝓞 k) : k)‖ < 1 := h
      push_cast at h1
      rw [map_mul, norm_mul] at h1
      by_contra h2
      have ⟨h3, h4⟩ := not_or.1 h2
      exact absurd h1 (not_lt.2 (one_le_mul_of_one_le_of_one_le (not_lt.1 h3) (not_lt.1 h4)))
  ne_bot := by
    intro h
    have h1 : ‖ι ((p : 𝓞 k) : k)‖ < 1 := by
      rw [show ((p : 𝓞 k) : k) = p from map_natCast (algebraMap (𝓞 k) k) p, map_natCast,
        padicAlgClIff]
    have h2 : (p : 𝓞 k) ∈ (⊥ : Ideal (𝓞 k)) := h ▸ h1
    exact hp.out.ne_zero (by exact_mod_cast Ideal.mem_bot.1 h2)

theorem asIdealIffNorm {x : 𝓞 k} : x ∈ (isPrimeIffEval ι).asIdeal ↔ ‖ι x‖ < 1 := Iff.rfl

theorem asIdealIffNorm_2 {x : 𝓞 k} : x ∉ (isPrimeIffEval ι).asIdeal ↔ ‖ι x‖ = 1 := by
  rw [asIdealIffNorm, not_lt]
  exact ⟨fun h => le_antisymm (natAbsIsNonarchimedean ι x) h, fun h => h.ge⟩

theorem asIdealIff_3 {n : ℕ} : (n : 𝓞 k) ∈ (isPrimeIffEval ι).asIdeal ↔ p ∣ n := by
  rw [asIdealIffNorm, show ((n : 𝓞 k) : k) = n from map_natCast (algebraMap (𝓞 k) k) n, map_natCast,
    padicAlgClIff]

theorem normEqMul {z : k} (h : (isPrimeIffEval ι).valuation k z ≤ 1) :
    ∃ n d : 𝓞 k, ‖ι d‖ = 1 ∧ z * d = n := by
  obtain ⟨n, d, e⟩ := (isPrimeIffEval ι).exists_primeCompl_mul_eq_of_integer z h
  exact ⟨n, d, (asIdealIffNorm_2 ι).1 d.2, e⟩

theorem valuationIffNorm_2 {z : k} : (isPrimeIffEval ι).valuation k z ≤ 1 ↔ ‖ι z‖ ≤ 1 := by
  constructor
  · intro h
    obtain ⟨n, d, hd, e⟩ := normEqMul ι h
    have := natAbsIsNonarchimedean ι n
    rwa [← e, map_mul, norm_mul, hd, mul_one] at this
  · intro h
    by_contra h1
    have h2 : (isPrimeIffEval ι).valuation k z⁻¹ < 1 := by
      rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ (not_le.1 h1)
    have hz : z ≠ 0 := by rintro rfl; simp at h1
    obtain ⟨n, d, hd, e⟩ := normEqMul ι h2.le
    have h3 : (isPrimeIffEval ι).valuation k (n : k) < 1 := by
      rw [← e, map_mul]
      exact mul_lt_one_of_lt_of_le h2 ((isPrimeIffEval ι).valuation_le_one d)
    have h4 : ‖ι n‖ < 1 := ((isPrimeIffEval ι).valuation_lt_one_iff_mem n).1 h3
    rw [← e, map_mul, norm_mul, hd, mul_one, map_inv₀, norm_inv,
      inv_lt_one₀ (norm_pos_iff.2 ((map_ne_zero ι).2 hz))] at h4
    exact absurd h (not_le.2 h4)

theorem finitePlaceEqAlgebraMap {z : k} (h : ‖ι z‖ ≤ 1) : ∃ n d : 𝓞 k, ‖ι d‖ = 1 ∧ z * d = n :=
  normEqMul ι ((valuationIffNorm_2 ι).2 h)

theorem normIdentity_45 {z w : k} (hw : w ≠ 0) (hz : z ≠ 0)
    (h : (isPrimeIffEval ι).valuation k z = (isPrimeIffEval ι).valuation k w) : ‖ι z‖ = ‖ι w‖ := by
  have key : ∀ {z w : k}, w ≠ 0 → (isPrimeIffEval ι).valuation k z = (isPrimeIffEval ι).valuation k w →
      ‖ι z‖ ≤ ‖ι w‖ := fun {z w} hw h => by
    have : ‖ι (z / w)‖ ≤ 1 := (valuationIffNorm_2 ι).1 (by
      rw [map_div₀, h, div_self ((map_ne_zero _).2 hw)])
    rwa [map_div₀, norm_div, div_le_one (norm_pos_iff.2 ((map_ne_zero ι).2 hw))] at this
  exact le_antisymm (key hw h) (key hz h.symm)

theorem normEqLog_2 {z π : k} (hπ : (isPrimeIffEval ι).valuation k π = exp (-1 : ℤ)) (hz : z ≠ 0) :
    ‖ι z‖ = ‖ι π‖ ^ (-log ((isPrimeIffEval ι).valuation k z)) := by
  have h0 : π ≠ 0 := by rintro rfl; simp at hπ; exact exp_ne_zero hπ.symm
  rw [← norm_zpow, ← map_zpow₀]
  refine normIdentity_45 ι (zpow_ne_zero _ h0) hz ?_
  rw [map_zpow₀, hπ, ← exp_zsmul, smul_eq_mul, neg_mul_neg, mul_one,
    exp_log ((map_ne_zero _).2 hz)]

theorem valuationEqExp_3 {v : HeightOneSpectrum (𝓞 k)} {x : 𝓞 k} (h1 : x ∈ v.asIdeal)
    (h2 : x ∉ v.asIdeal ^ 2) : v.valuation k (x : k) = exp (-1 : ℤ) := by
  have h0 : v.intValuation x ≠ 0 := v.intValuation_ne_zero x (by rintro rfl; simp at h2)
  rw [← pow_one v.asIdeal, ← v.intValuation_le_pow_iff_mem] at h1
  rw [← v.intValuation_le_pow_iff_mem] at h2
  rw [show v.valuation k (x : k) = v.intValuation x from v.valuation_of_algebraMap x]
  rw [← exp_log h0, exp_le_exp] at h1 h2
  rw [← exp_log h0]
  congr 1
  omega

theorem normIdentity_80 (h : PadicAlgClCondition_2 k p) {π : k} (hπ : (isPrimeIffEval ι).valuation k π = exp (-1 : ℤ)) :
    ‖ι π‖ = (p : ℝ)⁻¹ := by
  have h0 : π ≠ 0 := by rintro rfl; simp at hπ; exact exp_ne_zero hπ.symm
  obtain ⟨a, ha⟩ := h ι π h0
  have h1 := normEqLog_2 ι hπ (Nat.cast_ne_zero.2 hp.out.ne_zero : (p : k) ≠ 0)
  rw [map_natCast, padicAlgClIdentity, ha, ← zpow_mul, ← zpow_neg_one,
    zpow_right_inj₀ (zero_lt_one.trans pStrictBound) pStrictBound.ne'] at h1
  have h2 : ‖ι π‖ ≤ 1 := (valuationIffNorm_2 ι).1 (by rw [hπ, ← exp_zero, exp_le_exp]; norm_num)
  rw [ha, zpow_le_one_iff_right₀ pStrictBound] at h2
  rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one h1.symm with rfl | rfl
  · omega
  · rw [ha, zpow_neg_one]

theorem asIdealIdeal (h : ¬ (p : ℤ) ∣ discr k) : PadicAlgClCondition_2 k p := by
  intro ι z hz
  have h1 : (p : 𝓞 k) ∉ (isPrimeIffEval ι).asIdeal ^ 2 := by
    intro h2
    have : (Ideal.span {(p : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 hp.out).irreducible
    have h3 := pow_sub_one_dvd_differentIdeal ℤ (p := Ideal.span {(p : ℤ)}) (isPrimeIffEval ι).asIdeal 2
      (by simpa using hp.out.ne_zero) (by
        rw [Ideal.map_span, Set.image_singleton, Ideal.dvd_span_singleton, map_natCast]; exact h2)
    have h4 : (discr k : 𝓞 k) ∈ (isPrimeIffEval ι).asIdeal := by
      simpa using Ideal.le_of_dvd h3 (discr_mem_differentIdeal k (𝓞 k))
    rw [asIdealIffNorm, show ((discr k : 𝓞 k) : k) = discr k from map_intCast (algebraMap (𝓞 k) k) _,
      map_intCast, padicAlgClEqNorm, Padic.norm_intCast_lt_one_iff] at h4
    exact h h4
  have h2 := normEqLog_2 ι (valuationEqExp_3 ((asIdealIff_3 ι).2 dvd_rfl) h1) hz
  rw [show ((p : 𝓞 k) : k) = p from map_natCast (algebraMap (𝓞 k) k) p, map_natCast, padicAlgClIdentity,
    inv_zpow'] at h2
  exact ⟨_, h2⟩

theorem normLtOne : ∃ N : ℕ, N ≠ 0 ∧ ¬ p ∣ N ∧ p ∣ N + 1 ∧
    ∀ z : k, ‖ι z‖ = 1 → ‖ι z ^ N - 1‖ < 1 := by
  have := (isPrimeIffEval ι).isMaximal
  let _ := Ideal.Quotient.field (isPrimeIffEval ι).asIdeal
  have : Finite (𝓞 k ⧸ (isPrimeIffEval ι).asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ (isPrimeIffEval ι).ne_bot
  let _ := Fintype.ofFinite (𝓞 k ⧸ (isPrimeIffEval ι).asIdeal)
  have h1 : 1 < Fintype.card (𝓞 k ⧸ (isPrimeIffEval ι).asIdeal) := Fintype.one_lt_card
  have h2 : p ∣ Fintype.card (𝓞 k ⧸ (isPrimeIffEval ι).asIdeal) := by
    rw [← asIdealIff_3 ι, ← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact FiniteField.cast_card_eq_zero _
  set q := Fintype.card (𝓞 k ⧸ (isPrimeIffEval ι).asIdeal) with hq
  have h3 : ∀ x : 𝓞 k, ‖ι x‖ = 1 → ‖ι x ^ (q - 1) - 1‖ < 1 := by
    intro x hx
    have h4 := FiniteField.pow_card_sub_one_eq_one (Ideal.Quotient.mk (isPrimeIffEval ι).asIdeal x)
      fun h => (asIdealIffNorm_2 ι).2 hx (Ideal.Quotient.eq_zero_iff_mem.1 h)
    rw [← map_pow, ← map_one (Ideal.Quotient.mk (isPrimeIffEval ι).asIdeal), Ideal.Quotient.eq,
      asIdealIffNorm] at h4
    simpa using h4
  refine ⟨q - 1, by omega, fun h => ?_, by rwa [Nat.sub_add_cancel h1.le], fun z hz => ?_⟩
  · have := Nat.dvd_sub h2 h
    rw [show q - (q - 1) = 1 by omega, Nat.dvd_one] at this
    exact hp.out.ne_one this
  · obtain ⟨n, d, hd, e⟩ := finitePlaceEqAlgebraMap ι hz.le
    have hn : ‖ι n‖ = 1 := by rw [← e, map_mul, norm_mul, hz, hd, mul_one]
    have h4 := valuationLtOne_19 (h3 n hn) (h3 d hd)
    rw [← e, map_mul, show (ι z * ι d) ^ (q - 1) - 1 - (ι d ^ (q - 1) - 1) =
      (ι z ^ (q - 1) - 1) * ι d ^ (q - 1) by ring, norm_mul, norm_pow, hd, one_pow, mul_one] at h4
    exact h4

end ComputableAlgebraicNumbers.PadicAlgClNormedFieldTheory
