module
public import P.EffectiveHeightBounds.WittVectorHeights.ComputableCondition
public import P.EffectiveHeightBounds.WittVectorHeights.HeightEqFinrank

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial NumberField Height Module depthInProof IsDedekindDomain

private lemma logLeLogHeight_6 (r : ℚ) : Real.log r.den ≤ logHeight ![(1 : ℚ), r] := by
  rw [logHeight_swap, ← logHeight₁_eq_logHeight, Rat.logHeight₁_eq_log_max]
  apply Real.log_le_log (by exact_mod_cast r.den_pos)
  exact_mod_cast le_max_right _ _

private lemma logLeLogHeight_2 (r : ℚ) :
    Real.log (max 1 |(r : ℝ)|) ≤ logHeight ![(1 : ℚ), r] := by
  rw [logHeight_swap, ← logHeight₁_eq_logHeight, Rat.logHeight₁_eq_log_max]
  apply Real.log_le_log (by positivity)
  have hd : (1 : ℝ) ≤ r.den := by exact_mod_cast r.den_pos
  have habs : |(r : ℝ)| ≤ |(r.num : ℝ)| := by
    rw [Rat.cast_def, abs_div, abs_of_pos (by positivity : (0 : ℝ) < r.den)]
    exact div_le_self (abs_nonneg _) hd
  push_cast
  rw [Nat.cast_natAbs, Int.cast_abs]
  exact max_le (le_max_of_le_right hd) (le_max_of_le_left habs)

private lemma oneLeLog_10 {ι : Type} [Fintype ι] (r : ι → ℚ) (S : Finset ℕ) (c₀ : ℕ)
    (hS : ∀ q ∈ S, q.Prime)
    (hvImpl : ∀ q ∈ S, ∀ i, padicValNat q (r i).den ≤ padicValNat q c₀) (B : ℝ)
    (hB : ∀ i, logHeight ![(1 : ℚ), r i] ≤ B) :
    ∃ n : ℕ, 0 < n ∧ (∀ q ∈ S, padicValNat q n ≤ padicValNat q c₀) ∧
      Real.log n ≤ Fintype.card ι * B ∧
      ∀ i, ∃ N : ℤ, (N : ℚ) / n = r i ∧ Arithmetic.intLogHeight N ≤ (Fintype.card ι + 1) * B := by
  classical
  set n := Finset.univ.lcm (fun i => (r i).den) with hn
  have hLcmDistinct : ∀ s : Finset ι, s.lcm (fun i => (r i).den) ≠ 0 := fun s => by
    rw [Ne, Finset.lcm_eq_zero_iff]; simp [Rat.den_ne_zero]
  have hn0Impl : 0 < n := Nat.pos_of_ne_zero (hLcmDistinct _)
  have hdvd : ∀ i, (r i).den ∣ n := fun i => Finset.dvd_lcm (Finset.mem_univ i)
  have differentiableOnEqExp : Real.log n ≤ Fintype.card ι * B := by
    have hle : n ≤ ∏ i, (r i).den :=
      Nat.le_of_dvd (Finset.prod_pos fun i _ => (r i).den_pos) (Finset.lcm_dvd_prod _ _)
    calc Real.log n ≤ Real.log ((∏ i, (r i).den : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast hn0Impl) (by exact_mod_cast hle)
      _ = ∑ i, Real.log (r i).den := by
          push_cast; rw [Real.log_prod]; intro i _; have := (r i).den_pos; positivity
      _ ≤ ∑ _i : ι, B := Finset.sum_le_sum fun i _ => (logLeLogHeight_6 _).trans (hB i)
      _ = _ := by simp
  refine ⟨n, hn0Impl, ?_, differentiableOnEqExp, ?_⟩
  · intro q hq
    have hp := hS q hq
    have key : ∀ s : Finset ι,
        (s.lcm fun i => (r i).den).factorization q ≤ padicValNat q c₀ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.lcm_insert]
        change (Nat.lcm (r a).den (s.lcm fun i => (r i).den)).factorization q ≤ _
        rw [Nat.factorization_lcm (r a).den_ne_zero (hLcmDistinct s), Finsupp.sup_apply]
        exact max_le (by rw [Nat.factorization_def _ hp]; exact hvImpl q hq a) ih
    rw [← Nat.factorization_def _ hp]; exact key _
  · intro i
    obtain ⟨k, hk⟩ := hdvd i
    have hden : ((r i).den : ℝ) ≠ 0 := by exact_mod_cast (r i).den_ne_zero
    have hLogBound : (((k : ℤ) * (r i).num : ℤ) : ℝ) = n * (r i : ℝ) := by
      rw [hk, Rat.cast_def]; push_cast; field_simp
    refine ⟨k * (r i).num, ?_, ?_⟩
    · have : ((((k : ℤ) * (r i).num : ℤ) : ℚ) / n : ℚ) = r i := by
        have hProdEqDerivation : ((r i).den : ℚ) ≠ 0 := by exact_mod_cast (r i).den_ne_zero
        have hk0Impl : (k : ℚ) ≠ 0 := by
          rintro h; simp only [Nat.cast_eq_zero] at h; subst h; simp at hk; omega
        rw [hk]; push_cast
        rw [mul_comm ((r i).den : ℚ), mul_div_mul_left _ _ hk0Impl, Rat.num_div_den]
      exact this
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0Impl
      have hmax : max 1 |(((k : ℤ) * (r i).num : ℤ) : ℝ)| ≤ n * max 1 |(r i : ℝ)| := by
        rw [hLogBound, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < n)]
        exact max_le (by nlinarith [le_max_left (1 : ℝ) |(r i : ℝ)|])
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))
      unfold Arithmetic.intLogHeight
      calc Real.log (max 1 |(((k : ℤ) * (r i).num : ℤ) : ℝ)|)
          ≤ Real.log (n * max 1 |(r i : ℝ)|) := Real.log_le_log (by positivity) hmax
        _ = Real.log n + Real.log (max 1 |(r i : ℝ)|) := by
            rw [Real.log_mul (by positivity) (by positivity)]
        _ ≤ Fintype.card ι * B + B := add_le_add differentiableOnEqExp ((logLeLogHeight_2 _).trans (hB i))
        _ = _ := by ring

private lemma padicValNatLeM {q : ℕ} [hq : Fact q.Prime] {r : ℚ} {m : ℕ}
    (h : r ≠ 0 → -(m : ℤ) ≤ padicValRat q r) : padicValNat q r.den ≤ m := by
  by_cases hd : q ∣ r.den
  · have hr : r ≠ 0 := by
      rintro rfl; simp only [Rat.den_zero, Nat.dvd_one] at hd; exact hq.out.ne_one hd
    have hnum : ¬ q ∣ r.num.natAbs := fun hn =>
      hq.out.ne_one ((Nat.Coprime.coprime_dvd_left hn r.reduced).eq_one_of_dvd hd)
    have h1 := h hr
    have h0 : padicValInt q r.num = 0 :=
      padicValInt.eq_zero_of_not_dvd (by rwa [Int.natCast_dvd])
    simp only [padicValRat, h0] at h1
    omega
  · rw [padicValNat.eq_zero_of_not_dvd hd]; exact Nat.zero_le _

section hbcInProof_2

variable {K : Type} [Field K] [NumberField K]

private lemma valuationLeOne_4 {x : K} (hx : IsIntegral ℤ x)
    (w : HeightOneSpectrum (𝓞 K)) : w.valuation K x ≤ 1 := by
  have : x = algebraMap (𝓞 K) K (⟨x, hx⟩ : 𝓞 K) := rfl
  rw [this]; exact w.valuation_le_one _

private lemma valuationIdentity_21 {q m : ℕ} (hq : q.Prime) (hm : ¬ q ∣ m)
    (w : HeightOneSpectrum (𝓞 K)) (hw : (q : 𝓞 K) ∈ w.asIdeal) : w.valuation K m = 1 := by
  have hcop : IsCoprime (q : ℤ) (m : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hq).mpr hm)
  obtain ⟨a, b, hab⟩ := hcop.map (Int.castRingHom (𝓞 K))
  simp only [eq_intCast, Int.cast_natCast] at hab
  rw [show (m : K) = algebraMap (𝓞 K) K (m : 𝓞 K) by simp, w.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_one_iff]
  intro hmw
  have : (1 : 𝓞 K) ∈ w.asIdeal :=
    hab ▸ add_mem (w.asIdeal.mul_mem_left _ hw) (w.asIdeal.mul_mem_left _ hmw)
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr this)

private lemma valuationIff_22 {q : ℕ} (k : ℕ) (w : HeightOneSpectrum (𝓞 K))
    (hw : (q : 𝓞 K) ∉ w.asIdeal) : w.valuation K ((q : K) ^ k) = 1 := by
  rw [map_pow, show (q : K) = algebraMap (𝓞 K) K (q : 𝓞 K) by simp, w.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_one_iff.mpr hw, one_pow]

private lemma isIntegralDivisibility {q : ℕ} (hq : q.Prime) {x : K}
    (hx : ∀ w : HeightOneSpectrum (𝓞 K), (q : 𝓞 K) ∈ w.asIdeal → w.valuation K x ≤ 1) :
    ∃ m : ℕ, ¬ q ∣ m ∧ IsIntegral ℤ ((m : K) * x) := by
  have halg : IsAlgebraic ℤ x :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨y, hy0, hy⟩ := halg.exists_integral_multiple
  obtain ⟨k, m, hm, hymImpl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hy0) q
    hq.ne_one
  refine ⟨m, hm, ?_⟩
  have hyv : ∀ w : HeightOneSpectrum (𝓞 K), w.valuation K ((y.natAbs : K) * x) ≤ 1 := by
    intro w
    have h := valuationLeOne_4 hy w
    rw [zsmul_eq_mul] at h
    rcases Int.natAbs_eq y with hy' | hy'
    · rw [hy'] at h; simpa using h
    · rw [hy'] at h; simpa using h
  have hint : ∀ w : HeightOneSpectrum (𝓞 K), w.valuation K ((m : K) * x) ≤ 1 := by
    intro w
    by_cases hw : (q : 𝓞 K) ∈ w.asIdeal
    · rw [map_mul, valuationIdentity_21 hq hm w hw, one_mul]; exact hx w hw
    · have h2 := hyv w
      rw [hymImpl] at h2; push_cast at h2
      rwa [mul_assoc, map_mul, valuationIff_22 k w hw, one_mul] at h2
  obtain ⟨z, hz⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K _ hint
  rw [← hz]; exact z.isIntegral_coe

private lemma valuationLeOne_26 {q m : ℕ} (hq : q.Prime) (hm : ¬ q ∣ m) {x : K}
    (hx : IsIntegral ℤ ((m : K) * x)) (w : HeightOneSpectrum (𝓞 K))
    (hw : (q : 𝓞 K) ∈ w.asIdeal) : w.valuation K x ≤ 1 := by
  have h := valuationLeOne_4 hx w
  rwa [map_mul, valuationIdentity_21 hq hm w hw, one_mul] at h

end hbcInProof_2

private lemma valuationLeOne_19 {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] {q : ℕ} (hq : q.Prime) {x : L}
    (hx : ∀ w : HeightOneSpectrum (𝓞 L'), (q : 𝓞 L') ∈ w.asIdeal →
      w.valuation L' (algebraMap L L' x) ≤ 1)
    (v : HeightOneSpectrum (𝓞 L)) (hvImpl : (q : 𝓞 L) ∈ v.asIdeal) : v.valuation L x ≤ 1 := by
  obtain ⟨m, hm, hint⟩ := isIntegralDivisibility hq hx
  have : IsIntegral ℤ ((m : L) * x) := by
    rw [← isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ L L') (algebraMap L L').injective]
    simpa using hint
  exact valuationLeOne_26 hq hm this v hvImpl

private lemma minpolyIdentity_3 {K : Type} [Field K] [NumberField K] {θ : K}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) : (minpoly ℚ θ).natDegree = finrank ℚ K := by
  rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral θ), hθ,
    IntermediateField.finrank_top']

private lemma cIdentity_2 {K : Type} [Field K] [NumberField K] {θ : K}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {c c' : Fin (finrank ℚ K) → ℚ}
    (h : ∑ k, (c k : K) * θ ^ (k : ℕ) = ∑ k, (c' k : K) * θ ^ (k : ℕ)) : c = c' := by
  have hli := (linearIndependent_pow (K := ℚ) θ).comp (Fin.cast (minpolyIdentity_3 hθ).symm)
    (Fin.cast_injective _)
  have := Fintype.linearIndependent_iff.mp hli (fun k => c k - c' k) (by
    simp only [Function.comp_apply, Fin.val_cast, sub_smul, Finset.sum_sub_distrib, Rat.smul_def]
    exact sub_eq_zero.mpr h)
  funext k; exact sub_eq_zero.mp (this k)

private lemma minpolyEqOne {K : Type} [Field K] [NumberField K] (θ : 𝓞 K) (k : ℕ) :
    ((minpoly ℚ (θ : K)).coeff k).den = 1 := by
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ θ.isIntegral_coe, Polynomial.coeff_map]
  simp

private lemma minpolyEqFinrank {K : Type} [Field K] [NumberField K] {θ : K}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {n : ℤ} {N : Fin (finrank ℚ K) → ℤ}
    (hN : ∀ k, (N k : ℚ) / n = (minpoly ℚ θ).coeff k) :
    minpoly ℚ θ = polynomialInProof_10 (finrank ℚ K) n N := by
  conv_lhs => rw [(minpoly.monic (Algebra.IsIntegral.isIntegral θ)).as_sum]
  rw [minpolyIdentity_3 hθ, polynomialInProof_10, ← Fin.sum_univ_eq_sum_range
    (fun k => Polynomial.C ((minpoly ℚ θ).coeff k) * Polynomial.X ^ k)]
  simp only [hN]

private lemma sumCongrInProof {K : Type} [Field K] [CharZero K] {m : ℕ} {θ : K} {n : ℤ}
    {N : Fin m → ℤ} {c : Fin m → ℚ} {α : K} (hα : α = ∑ k, (c k : K) * θ ^ (k : ℕ))
    (hN : ∀ k, (N k : ℚ) / n = c k) : PadicValNatCondition θ n N α := by
  rw [PadicValNatCondition, hα]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← hN k]; push_cast; rfl

private lemma valuationLeOne_5 {K : Type} [Field K] [NumberField K] {σ : Type}
    (w : HeightOneSpectrum (𝓞 K)) (P : MvPolynomial σ ℤ) (x : σ → K)
    (hx : ∀ i, w.valuation K (x i) ≤ 1) : w.valuation K (aeval x P) ≤ 1 := by
  have : aeval x P ∈ (w.valuation K).integer := by
    rw [aeval_def]
    exact eval₂_mem (fun i _ => by rw [eq_intCast]; exact intCast_mem _ _)
      (fun i => (Valuation.mem_integer_iff _ _).mpr (hx i))
  exact this

private lemma padicValNatIdentity_2 {K : Type} [Field K] [NumberField K] {S : Finset ℕ} {c₀ : ℕ}
    (hS : ∀ q ∈ S, q.Prime) {θ : 𝓞 K} (hθ : IntermediateField.adjoin ℚ {(θ : K)} = ⊤)
    (hidx : ∀ q ∈ S, padicValNat q (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index ≤
      padicValNat q c₀)
    (hbc : ∀ (q : Nat.Primes) (α : K), (∀ w : HeightOneSpectrum (𝓞 K),
      ((q : ℕ) : 𝓞 K) ∈ w.asIdeal → w.valuation K α ≤ 1) →
      ∃ c : Fin (finrank ℚ K) → ℚ, α = ∑ k, (c k : K) * (θ : K) ^ (k : ℕ) ∧
        ∀ k, c k ≠ 0 → -(padicValNat (q : ℕ)
          (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index : ℤ) ≤ padicValRat (q : ℕ) (c k))
    {C₁ : ℝ} (hch : ∀ α : K, ∃ c : Fin (finrank ℚ K) → ℚ,
      α = ∑ k, (c k : K) * (θ : K) ^ (k : ℕ) ∧ ∀ k, logHeight ![(1 : ℚ), c k] ≤
        C₁ * (logHeight ![(1 : K), (θ : K)] + logHeight ![(1 : K), α] + 1))
    (α : K) (hα : ∀ q ∈ S, ∀ w : HeightOneSpectrum (𝓞 K), (q : 𝓞 K) ∈ w.asIdeal →
      w.valuation K α ≤ 1) :
    ∃ c : Fin (finrank ℚ K) → ℚ, α = ∑ k, (c k : K) * (θ : K) ^ (k : ℕ) ∧
      (∀ k, ∀ q ∈ S, padicValNat q (c k).den ≤ padicValNat q c₀) ∧
      ∀ k, logHeight ![(1 : ℚ), c k] ≤
        C₁ * (logHeight ![(1 : K), (θ : K)] + logHeight ![(1 : K), α] + 1) := by
  obtain ⟨c, hc, hCLeH⟩ := hch α
  refine ⟨c, hc, fun k q hq => ?_, hCLeH⟩
  obtain ⟨c', hc', hcvImpl⟩ := hbc ⟨q, hS q hq⟩ α (hα q hq)
  have hcc : c = c' := cIdentity_2 hθ (hc.symm.trans hc')
  have : Fact q.Prime := ⟨hS q hq⟩
  exact (padicValNatLeM (by rw [hcc]; exact hcvImpl k)).trans (hidx q hq)

private lemma hLeMax_2 {h C X : ℝ} {f d : ℕ} (hf : 0 < f) (hfd : f ≤ d)
    (hX : 0 ≤ X) (H : h / f ≤ C * X) : h ≤ d * (max C 0 * X) := by
  have hf' : (0 : ℝ) < f := by exact_mod_cast hf
  have h1 : h ≤ (max C 0 * X) * f := by
    rw [div_le_iff₀ hf'] at H
    exact H.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hX) hf'.le)
  have h2 : (max C 0 * X) * f ≤ (max C 0 * X) * d :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hfd) (mul_nonneg (le_max_right _ _) hX)
  linarith

private lemma mulLeMax_5 {C Y Y' : ℝ} (hY : 0 ≤ Y) (ecInProof_3 : Y ≤ Y') :
    C * Y ≤ max C 0 * Y' :=
  (mul_le_mul_of_nonneg_right (le_max_left _ _) hY).trans
    (mul_le_mul_of_nonneg_left ecInProof_3 (le_max_right _ _))

private lemma logHeightBound_37 {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] (x : L) :
    logHeight ![(1 : L), x] ≤ logHeight ![(1 : L'), algebraMap L L' x] := by
  have hdegImpl : finrank ℚ L * finrank L L' = finrank ℚ L' := Module.finrank_mul_finrank ℚ L L'
  have hFinrankEqFinrankPos_3 : 0 < finrank ℚ L' := Module.finrank_pos
  have hrel : 1 ≤ finrank L L' :=
    Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hdegImpl; omega
  have hvImpl : ![(1 : L'), algebraMap L L' x] = algebraMap L L' ∘ ![(1 : L), x] := by
    funext i; fin_cases i <;> simp
  rw [hvImpl, Arithmetic.MatrixConditionSubmonoidSingleData.heightEqFinrank]
  exact le_mul_of_one_le_left (logHeight_nonneg _) (by exact_mod_cast hrel)

private lemma computableGtAdd_13 {F : ℕ → ℕ} (hF : Computable F) :
    Computable fun N : ℕ => ((4 + 3 * N) * (N + 1) + 1) * (F N * (2 * N * N + 1)) := by
  have hM : Primrec fun N : ℕ => (4 + 3 * N) * (N + 1) + 1 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp
      (Primrec.nat_add.comp (Primrec.const 4) (Primrec.nat_mul.comp (Primrec.const 3) Primrec.id))
      (Primrec.nat_add.comp Primrec.id (Primrec.const 1))) (Primrec.const 1)
  have hB : Primrec fun N : ℕ => 2 * N * N + 1 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
      Primrec.id) (Primrec.const 1)
  exact Primrec.nat_mul.to_comp.comp hM.to_comp (Primrec.nat_mul.to_comp.comp hF hB.to_comp)

theorem hclosureComputable : ComputableConditionCondition_23 := by
  rintro ⟨MvPolynomialSubringCondition_2, -, hBC⟩ ⟨FC, hclosureImpl, hCLeH_2⟩
  refine ⟨fun N _ => ((4 + 3 * N) * (N + 1) + 1) * (FC N * (2 * N * N + 1)),
    (computableGtAdd_13 hclosureImpl).comp Computable.fst, ?_⟩
  intro 𝒞 N g d K naturalInProof_85 c₀ a₀ α hsize _ hDLeN _ hgood_5 L L' _ _ _ _ _ t y subringMvPowerSeries S hS hgood hvalid hprim
    hPolynomialIdentity_8 intermediateFieldAdjoin_53 hptImpl hG hA
  obtain ⟨-, -, -, -, -, -, hNBound_7, hNBound_9, hNatDegreeEqLtSuccSelf, -⟩ := hsize
  have hC₁ := hCLeH_2 N d hDLeN
  have hC₂ := hBC N d 0 hDLeN (Nat.zero_le _)
  generalize hbcInProof_10 : ((FC N : ℕ) : ℝ) = C₁ at hC₁
  generalize hHahnSeries : ((naturalInProof_85 : ℕ) : ℝ) = C₀ at hPolynomialIdentity_8 intermediateFieldAdjoin_53 hptImpl hG hA
  set M : ℕ := (4 + Fintype.card 𝒞.θ + Fintype.card 𝒞.η + Fintype.card 𝒞.Φ) * (d + 1) with hM
  beta_reduce
  set hcoordEachInl : ℕ := ((4 + 3 * N) * (N + 1) + 1) * (FC N * (2 * N * N + 1)) with logHeightInProof_9
  have hdegImpl : finrank ℚ L * finrank L L' = finrank ℚ L' := Module.finrank_mul_finrank ℚ L L'
  have hFinrankEqFinrankPos_3 : 0 < finrank ℚ L' := Module.finrank_pos
  have hAbsPosIdentity : 0 < finrank ℚ L := Module.finrank_pos
  have hrel : 0 < finrank L L' := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hdegImpl; omega
  have hFinrankEqHgood : finrank ℚ L' ≤ d := hgood.1
  have hDifferentiableOnStrictBound : finrank ℚ L ≤ d := (hdegImpl ▸ Nat.le_mul_of_pos_right _ hrel).trans hFinrankEqHgood
  set X := logHeightFinrank t + 1 with hAlgebraMapEqEval
  have hX1 : 1 ≤ X := by
    have : 0 ≤ logHeightFinrank t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
    linarith
  have hClosedBallMembership : 0 ≤ X := by linarith
  set C₀' := max C₀ 0 with hMaxEqLeMaxRight_6
  set C₁' := max C₁ 0 with hNegAbsLeIdentity_2
  have hLeMaxRightIdentity_11 : 0 ≤ C₀' := le_max_right _ _
  have hLeMaxRightIdentity_16 : 0 ≤ C₁' := le_max_right _ _
  have hconst : ((M : ℝ) + 1) * (C₁' * (2 * d * C₀' + 1)) ≤ hcoordEachInl := by
    have hMN : M ≤ (4 + 3 * N) * (N + 1) := by
      rw [hM]; exact Nat.mul_le_mul (by omega) (by omega)
    have hMaxEqLeftIdentity : C₁' = FC N := by rw [hNegAbsLeIdentity_2, ← hbcInProof_10]; exact max_eq_left (Nat.cast_nonneg _)
    have hByIdentity_221 : C₀' ≤ N := by
      rw [hMaxEqLeMaxRight_6, ← hHahnSeries]; exact max_le (by exact_mod_cast hgood_5) (Nat.cast_nonneg _)
    have hHLInProof : (d : ℝ) ≤ N := by exact_mod_cast hDLeN
    have hLeTransIdentity_35 : (M : ℝ) ≤ (4 + 3 * N) * (N + 1) := by exact_mod_cast hMN
    rw [hMaxEqLeftIdentity, logHeightInProof_9]; push_cast
    gcongr
  set T : ℝ := d * (C₀' * X) with hT
  have hT0Impl : 0 ≤ T := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hLeMaxRightIdentity_11 hClosedBallMembership)
  obtain ⟨hHeightOneSpectrumMemAsIdeal, hHvalid_3, -, hG0Impl, -⟩ := hvalid
  obtain ⟨⟨θ, hNormEqFactor, hHlocMon⟩, ⟨θ', hMapDivIdentity_5, hHlocMon_2⟩, hSqImpl⟩ := hprim
  rw [hMapDivIdentity_5] at hHeightOneSpectrumMemAsIdeal hPolynomialIdentity_8
  rw [hNormEqFactor] at hHvalid_3 intermediateFieldAdjoin_53
  have hLogHeightIdentity_10 : logHeight ![(1 : L'), (θ' : L')] ≤ T := hLeMax_2 hFinrankEqFinrankPos_3 hFinrankEqHgood hClosedBallMembership hPolynomialIdentity_8
  have hLogHeightIdentity_9 : logHeight ![(1 : L), (θ : L)] ≤ T := hLeMax_2 hAbsPosIdentity hDifferentiableOnStrictBound hClosedBallMembership intermediateFieldAdjoin_53
  have hBallMembership_9 : ∀ v, logHeight ![(1 : L'), subringMvPowerSeries.valuationIdentity_4 t y v] ≤ T :=
    fun v => hLeMax_2 hFinrankEqFinrankPos_3 hFinrankEqHgood hClosedBallMembership (hptImpl v)
  have hHG : logHeight ![(1 : L'), subringMvPowerSeries.G] ≤ T := hLeMax_2 hFinrankEqFinrankPos_3 hFinrankEqHgood hClosedBallMembership hG
  have zeroRe_2 : ∀ f, logHeight ![(1 : L'), subringMvPowerSeries.A f] ≤ T :=
    fun f => hLeMax_2 hFinrankEqFinrankPos_3 hFinrankEqHgood hClosedBallMembership (hA f)
  have eNNRealOfReal_12 : ∀ a, logHeight ![(1 : L), subringMvPowerSeries.s * t a] ≤ T :=
    fun a => (logHeightBound_37 (L' := L') _).trans (hBallMembership_9 (Sum.inl a))
  have hLogHeightEqBy_5 : logHeight ![(1 : L'), algebraMap L L' (θ : L)] ≤ T := by
    have hvImpl : ![(1 : L'), algebraMap L L' (θ : L)] = algebraMap L L' ∘ ![(1 : L), (θ : L)] := by
      funext i; fin_cases i <;> simp
    rw [hvImpl, Arithmetic.MatrixConditionSubmonoidSingleData.heightEqFinrank]
    calc (finrank L L' : ℝ) * logHeight ![(1 : L), (θ : L)]
        = logHeight ![(1 : L), (θ : L)] * finrank ℚ L * finrank L L' / finrank ℚ L := by
          field_simp
      _ = logHeight ![(1 : L), (θ : L)] / finrank ℚ L * finrank ℚ L' := by
          rw [← hdegImpl]; push_cast; ring
      _ ≤ T := by
          have h1 := intermediateFieldAdjoin_53
          have h2 : logHeight ![(1 : L), (θ : L)] / finrank ℚ L * finrank ℚ L' ≤
              C₀ * X * finrank ℚ L' :=
            mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
          have h3 : C₀ * X * finrank ℚ L' ≤ C₀' * X * d :=
            mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hClosedBallMembership)
              (by exact_mod_cast hFinrankEqHgood) (Nat.cast_nonneg _) (mul_nonneg hLeMaxRightIdentity_11 hClosedBallMembership)
          rw [hT]; linarith
  have hHeightOneSpectrumMemAsIdeal_2 : ∀ q ∈ S, ∀ w : HeightOneSpectrum (𝓞 L'), (q : 𝓞 L') ∈ w.asIdeal →
      w.valuation L' subringMvPowerSeries.G ≤ 1 := by
    intro q hq w hw
    obtain ⟨hlowImpl, hAddBound_17, -, hMulIdentity_29⟩ := hSqImpl q hq
    obtain ⟨f₀, hf₀⟩ := (hMulIdentity_29 w hw).2
    have hW : w.valuation L' (aeval (subringMvPowerSeries.valuationIdentity_4 t y) (𝒞.W f₀)) ≤ 1 :=
      valuationLeOne_5 w _ _ fun v => by
        rcases v with a | j
        · exact (hlowImpl w hw).1 a
        · exact hAddBound_17 j w hw
    have hmul : subringMvPowerSeries.G * subringMvPowerSeries.omega t y f₀ = aeval (subringMvPowerSeries.valuationIdentity_4 t y) (𝒞.W f₀) := by
      rw [PadicValNatData.omega]; field_simp
    rw [← hmul, map_mul, hf₀, mul_one] at hW
    exact hW
  have hHeightOneSpectrumMembership : ∀ a, ∀ q ∈ S, ∀ v : HeightOneSpectrum (𝓞 L), (q : 𝓞 L) ∈ v.asIdeal →
      v.valuation L (subringMvPowerSeries.s * t a) ≤ 1 :=
    fun a q hq => valuationLeOne_19 (hS q hq) fun w hw => ((hSqImpl q hq).1 w hw).1 a
  have hbc := (hC₂ L hDifferentiableOnStrictBound).2 θ hHvalid_3
  have hbc' := (hC₂ L' hFinrankEqHgood).2 θ' hHeightOneSpectrumMemAsIdeal
  have hch := (hC₁ L hDifferentiableOnStrictBound (θ : L) hHvalid_3).2
  have hch' := (hC₁ L' hFinrankEqHgood (θ' : L') hHeightOneSpectrumMemAsIdeal).2
  obtain ⟨countablePolynomial, hcP, hCountablePolynomialHbc_2, hCountablePolynomialHbc⟩ := padicValNatIdentity_2 hS hHeightOneSpectrumMemAsIdeal hHlocMon_2 hbc' hch'
    (algebraMap L L' (θ : L)) fun q hq w hw =>
      valuationLeOne_4 (θ.isIntegral_coe.algebraMap) w
  choose algebraMapInProof hAlgebraMapLeT algebraMapInProof_194 algebraMapInProof_192 using fun a =>
    padicValNatIdentity_2 hS hHvalid_3 hHlocMon hbc hch (subringMvPowerSeries.s * t a) (hHeightOneSpectrumMembership a)
  choose cH hCLeH hbcInProof_9 hbcInProof_7 using fun j =>
    padicValNatIdentity_2 hS hHeightOneSpectrumMemAsIdeal hHlocMon_2 hbc' hch' (subringMvPowerSeries.valuationIdentity_4 t y (Sum.inr j))
      fun q hq => (hSqImpl q hq).2.1 j
  obtain ⟨cG, rangeConst, hRangeConstHbc_2, hRangeConstHbc⟩ := padicValNatIdentity_2 hS hHeightOneSpectrumMemAsIdeal hHlocMon_2 hbc' hch' subringMvPowerSeries.G hHeightOneSpectrumMemAsIdeal_2
  choose isAdicCompleteIdeal_2 hCNotMemAdjoin hbcInProof_4 hbcInProof_6 using fun f =>
    padicValNatIdentity_2 hS hHeightOneSpectrumMemAsIdeal hHlocMon_2 hbc' hch' (subringMvPowerSeries.A f) fun q hq => (hSqImpl q hq).2.2.1 f
  let r : depthInProof_7 𝒞 (finrank ℚ L) (finrank ℚ L') → ℚ :=
    Sum.elim (fun _ => 1) (Sum.elim (fun k => (minpoly ℚ (θ : L)).coeff k)
      (Sum.elim (fun k => (minpoly ℚ (θ' : L')).coeff k) (Sum.elim countablePolynomial
        (Sum.elim (fun p => algebraMapInProof p.1 p.2) (Sum.elim (fun p => cH p.1 p.2)
          (Sum.elim cG (fun p => isAdicCompleteIdeal_2 p.1 p.2)))))))
  set B : ℝ := C₁' * (2 * T + 1) with hB
  have hB0 : 0 ≤ B := mul_nonneg hLeMaxRightIdentity_16 (by linarith)
  have hY : ∀ {h₁ h₂ : ℝ}, 0 ≤ h₁ → 0 ≤ h₂ → h₁ ≤ T → h₂ ≤ T → C₁ * (h₁ + h₂ + 1) ≤ B :=
    fun hValueNonneg_60 hValueNonneg_76 hbcInProof_3 hbcInProof_8 => mulLeMax_5 (by linarith) (by linarith)
  have hvImpl : ∀ q ∈ S, ∀ i, padicValNat q (r i).den ≤ padicValNat q c₀ := by
    intro q hq i
    rcases i with _ | k | k | k | ⟨a, k⟩ | ⟨j, k⟩ | k | ⟨f, k⟩
    · simp [r]
    · simp [r, minpolyEqOne]
    · simp [r, minpolyEqOne]
    · exact hCountablePolynomialHbc_2 k q hq
    · exact algebraMapInProof_194 a k q hq
    · exact hbcInProof_9 j k q hq
    · exact hRangeConstHbc_2 k q hq
    · exact hbcInProof_4 f k q hq
  have hbasisInr : ∀ i, logHeight ![(1 : ℚ), r i] ≤ B := by
    intro i
    rcases i with _ | k | k | k | ⟨a, k⟩ | ⟨j, k⟩ | k | ⟨f, k⟩
    · simp only [r, Sum.elim_inl]
      rw [← logHeight₁_eq_logHeight, logHeight₁_one]; exact hB0
    · exact ((hC₁ L hDifferentiableOnStrictBound (θ : L) hHvalid_3).1 k).trans (by
        have := hY (logHeight_nonneg _) (le_refl 0) hLogHeightIdentity_9 hT0Impl
        simpa using this)
    · exact ((hC₁ L' hFinrankEqHgood (θ' : L') hHeightOneSpectrumMemAsIdeal).1 k).trans (by
        have := hY (logHeight_nonneg _) (le_refl 0) hLogHeightIdentity_10 hT0Impl
        simpa using this)
    · exact (hCountablePolynomialHbc k).trans (hY (logHeight_nonneg _) (logHeight_nonneg _) hLogHeightIdentity_10 hLogHeightEqBy_5)
    · exact (algebraMapInProof_192 a k).trans (hY (logHeight_nonneg _) (logHeight_nonneg _) hLogHeightIdentity_9 (eNNRealOfReal_12 a))
    · exact (hbcInProof_7 j k).trans
        (hY (logHeight_nonneg _) (logHeight_nonneg _) hLogHeightIdentity_10 (hBallMembership_9 (Sum.inr j)))
    · exact (hRangeConstHbc k).trans (hY (logHeight_nonneg _) (logHeight_nonneg _) hLogHeightIdentity_10 hHG)
    · exact (hbcInProof_6 f k).trans (hY (logHeight_nonneg _) (logHeight_nonneg _) hLogHeightIdentity_10 (zeroRe_2 f))
  obtain ⟨n, hn0Impl, hValuationLeOne, naturalInProof_40, hN⟩ := oneLeLog_10 r S c₀ hS hvImpl B hbasisInr
  choose N hLogBound hbcInProof_5 using hN
  have hNBound_4 : N (Sum.inl ()) = n := by
    have h := hLogBound (Sum.inl ())
    have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn0Impl.ne'
    simp only [r, Sum.elim_inl, div_eq_one_iff_eq hn'] at h
    exact_mod_cast h
  let ζ : depthInProof 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ :=
    Sum.elim (fun p => bif p.1 then 0 else N p.2) 0
  have hden : ζ (den false) = n := hNBound_4
  have hcoord : ∀ i, (ζ (Sum.inl (false, i)) : ℚ) / (ζ (den false) : ℚ) = r i := fun i => by
    rw [hden]; exact_mod_cast hLogBound i
  have hcard : (Fintype.card (depthInProof_7 𝒞 (finrank ℚ L) (finrank ℚ L')) : ℝ) ≤ M := by
    have : Fintype.card (depthInProof_7 𝒞 (finrank ℚ L) (finrank ℚ L')) ≤ M := by
      simp only [depthInProof_7, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_unit, hM]
      have h1 := Nat.mul_le_mul_left (Fintype.card 𝒞.θ) hDifferentiableOnStrictBound
      have h2 := Nat.mul_le_mul_left (Fintype.card 𝒞.η) hFinrankEqHgood
      have h3 := Nat.mul_le_mul_left (Fintype.card 𝒞.Φ) hFinrankEqHgood
      nlinarith
    exact_mod_cast this
  have hfinalImpl : ((Fintype.card (depthInProof_7 𝒞 (finrank ℚ L) (finrank ℚ L')) : ℝ) + 1) * B ≤
      hcoordEachInl * X := by
    have hPowEqLeTrans_3 : 2 * T + 1 ≤ (2 * d * C₀' + 1) * X := by
      rw [hT]; nlinarith
    have hBX : B ≤ C₁' * (2 * d * C₀' + 1) * X := by
      rw [hB, mul_assoc]; exact mul_le_mul_of_nonneg_left hPowEqLeTrans_3 hLeMaxRightIdentity_16
    calc _ ≤ ((M : ℝ) + 1) * (C₁' * (2 * d * C₀' + 1) * X) :=
          mul_le_mul (by linarith) hBX hB0 (by positivity)
      _ = ((M : ℝ) + 1) * (C₁' * (2 * d * C₀' + 1)) * X := by ring
      _ ≤ hcoordEachInl * X := mul_le_mul_of_nonneg_right hconst hClosedBallMembership
  refine ⟨ζ, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hden]; exact_mod_cast hn0Impl
  · rw [hMapDivIdentity_5]; exact minpolyEqFinrank hHeightOneSpectrumMemAsIdeal fun k => hcoord _
  · rw [hNormEqFactor]; exact minpolyEqFinrank hHvalid_3 fun k => hcoord _
  · rw [hMapDivIdentity_5, hNormEqFactor]; exact sumCongrInProof hcP fun k => hcoord _
  · intro a; rw [hNormEqFactor]; exact sumCongrInProof (hAlgebraMapLeT a) fun k => hcoord _
  · intro j; rw [hMapDivIdentity_5]; exact sumCongrInProof (hCLeH j) fun k => hcoord _
  · rw [hMapDivIdentity_5]; exact sumCongrInProof rangeConst fun k => hcoord _
  · intro f; rw [hMapDivIdentity_5]; exact sumCongrInProof (hCNotMemAdjoin f) fun k => hcoord _
  · intro q hq
    rw [hden]
    simpa [padicValInt] using hValuationLeOne q hq
  · rw [hden]; push_cast
    calc Real.log n ≤ _ * B := naturalInProof_40
      _ ≤ (Fintype.card (depthInProof_7 𝒞 (finrank ℚ L) (finrank ℚ L')) + 1) * B :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hB0
      _ ≤ _ := hfinalImpl
  · intro l hl
    rcases l with ⟨c', i⟩ | l
    · simp only [inlInProof_9] at hl
      subst hl
      exact (hbcInProof_5 i).trans hfinalImpl
    · exact hl.elim

end Arithmetic.AbelianHeights
