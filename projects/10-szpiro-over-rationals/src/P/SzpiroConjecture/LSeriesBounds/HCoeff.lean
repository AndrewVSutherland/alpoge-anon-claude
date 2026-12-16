module
public import P.SzpiroConjecture.LSeriesBounds.QualitativeNaturalAbcCondition

@[expose] public section

namespace Corollaries

open AbcStatement Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private lemma oneLeLog_15 (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    1 ≤ log (maxInProof_4 (W.map (Int.castRingHom ℂ))) := by
  have hrel : (1728 : ℝ) * W.Δ = (W.c₄ : ℝ) ^ 3 - (W.c₆ : ℝ) ^ 2 := by
    exact_mod_cast W.c_relation
  have hLe_59 : (1 : ℝ) ≤ |(W.Δ : ℝ)| := by
    have h : (1 : ℤ) ≤ |W.Δ| := Int.one_le_abs hΔ
    exact_mod_cast h
  have hsize : maxInProof_4 (W.map (Int.castRingHom ℂ)) =
      max (|(W.c₄ : ℝ)| ^ 3) (|(W.c₆ : ℝ)| ^ 2) := by
    simp [maxInProof_4, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, Complex.norm_intCast]
  have hbig : (864 : ℝ) ≤ maxInProof_4 (W.map (Int.castRingHom ℂ)) := by
    rw [hsize]
    have h1 : (1728 : ℝ) ≤ |(W.c₄ : ℝ) ^ 3 - (W.c₆ : ℝ) ^ 2| := by
      rw [← hrel, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1728)]
      linarith
    have h2 := abs_sub ((W.c₄ : ℝ) ^ 3) ((W.c₆ : ℝ) ^ 2)
    rw [abs_pow, abs_pow] at h2
    by_contra h
    rw [not_le, max_lt_iff] at h
    linarith [h.1, h.2]
  rw [le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

open scoped Classical in
private lemma nBound_4 (W : WeierstrassCurve ℚ) {A B : ℤ}
    (e : W.toAffine.Point ≃+ ShortWeierstrassPoint A B) (N : ℕ)
    (hN : ∀ s : Finset (ShortWeierstrassPoint A B), (∀ P ∈ s, IsOfFinAddOrder P) → s.card ≤ N) :
    cardTorsion W ≤ N := by
  unfold cardTorsion
  by_cases hfin : Finite (AddCommGroup.torsion W.toAffine.Point)
  · obtain ⟨_⟩ := nonempty_fintype (AddCommGroup.torsion W.toAffine.Point)
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    have hinj : Function.Injective
        (fun x : AddCommGroup.torsion W.toAffine.Point => e (x : W.toAffine.Point)) :=
      e.injective.comp Subtype.val_injective
    rw [← Finset.card_image_of_injective _ hinj]
    apply hN
    intro P hP
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨n, hn, hx⟩ := (x.2 : IsOfFinAddOrder (x : W.toAffine.Point)).exists_nsmul_eq_zero
    exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, hn, by rw [← map_nsmul, hx, map_zero]⟩
  · have : Infinite (AddCommGroup.torsion W.toAffine.Point) := not_finite_iff_infinite.1 hfin
    rw [Nat.card_eq_zero_of_infinite]
    exact Nat.zero_le _

private lemma nDvdNatAbs {n m : ℕ} {q : ℚ} {k : ℤ} (hn : n ≠ 0) (hm : m ≠ 0)
    (hq : q ≠ 0) (hk : (m : ℚ) * q = k)
    (hvImpl : ∀ p : ℕ, p.Prime → p ∣ n → (padicValNat p n : ℤ) ≤ padicValRat p q) :
    n ∣ k.natAbs := by
  have hk0Impl : k ≠ 0 := by
    rintro rfl
    have : (m : ℚ) * q ≠ 0 := mul_ne_zero (by exact_mod_cast hm) hq
    exact this (by exact_mod_cast hk)
  rw [← Nat.factorization_le_iff_dvd hn (Int.natAbs_ne_zero.mpr hk0Impl), Finsupp.le_def]
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
    by_cases hpn : p ∣ n
    · have := Fact.mk hp
      have h1 := hvImpl p hp hpn
      have h2 : padicValRat p k = padicValRat p m + padicValRat p q := by
        rw [← hk, padicValRat.mul (by exact_mod_cast hm) hq]
      rw [padicValRat.of_int, padicValRat.of_nat] at h2
      have h3 : padicValInt p k = padicValNat p k.natAbs := rfl
      omega
    · rw [padicValNat.eq_zero_of_not_dvd hpn]
      exact Nat.zero_le _
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma logLePow_14 {M : ℝ} (hM : 1 ≤ M) {δ : ℝ} (hδ : 0 < δ) :
    log (2 * M) ^ 2 ≤ 16 * 2 ^ (δ / 2) / δ ^ 2 * M ^ (δ / 2) := by
  have hX : 0 ≤ log (2 * M) := log_nonneg (by linarith)
  have h := log_le_rpow_div (x := 2 * M) (ε := δ / 4) (by linarith) (by positivity)
  have he : δ / 4 * ((2 : ℕ) : ℝ) = δ / 2 := by push_cast; ring
  have hsq : ((2 * M) ^ (δ / 4)) ^ 2 = 2 ^ (δ / 2) * M ^ (δ / 2) := by
    rw [← rpow_natCast, ← rpow_mul (by linarith), he, mul_rpow (by norm_num) (by linarith)]
  calc log (2 * M) ^ 2 ≤ ((2 * M) ^ (δ / 4) / (δ / 4)) ^ 2 := pow_le_pow_left₀ hX h 2
    _ = 16 / δ ^ 2 * ((2 * M) ^ (δ / 4)) ^ 2 := by field_simp; ring
    _ = 16 * 2 ^ (δ / 2) / δ ^ 2 * M ^ (δ / 2) := by rw [hsq]; ring

private lemma addPos_3 {l : ℕ} (hl : 2 ≤ l) {a : ℤ} (h : a ^ 2 ≤ 4 * l) :
    0 < (l : ℤ) + 1 - a ∧ (l : ℤ) + 1 - a ≤ 3 * l := by
  have hl' : (2 : ℤ) ≤ l := by exact_mod_cast hl
  constructor
  · by_contra hc
    nlinarith
  · by_contra hc
    nlinarith

private lemma lDivisibility_2 {W : WeierstrassCurve ℤ} {l : ℕ} (hl : l.Prime)
    (hΔ : W.Δ ≠ 0) (h : (l : ℤ) ∣ W.Δ) : l ∣ corollariesInProof_3 W := by
  have hmem : l ∈ W.Δ.natAbs.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hl, Int.natCast_dvd.mp h, Int.natAbs_ne_zero.mpr hΔ⟩
  unfold corollariesInProof_3 natAbsPrimeFactors
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hmem)
  split_ifs
  · exact dvd_pow_self l two_ne_zero
  · exact dvd_rfl

private lemma latticeIffMul (L : PeriodPair) :
    ∃ Ω : ℝ, ∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ n : ℤ, x = n * Ω := by
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ∀ z ∈ L.lattice, ‖z‖ < ε → z = 0 := by
    have hopen : IsOpen ({0} : Set L.lattice) := isOpen_discrete _
    rw [Metric.isOpen_iff] at hopen
    obtain ⟨ε, hε, hsub⟩ := hopen 0 rfl
    refine ⟨ε, hε, fun z hz hDistEqBy_8 => ?_⟩
    have hmem : (⟨z, hz⟩ : L.lattice) ∈ Metric.ball (0 : L.lattice) ε := by
      rw [Metric.mem_ball, Subtype.dist_eq]
      simpa using hDistEqBy_8
    have h0 := hsub hmem
    simpa using congrArg Subtype.val h0
  let H : AddSubgroup ℝ := L.lattice.toAddSubgroup.comap Complex.ofRealHom.toAddMonoidHom
  have hH : ∀ x : ℝ, x ∈ H ↔ (x : ℂ) ∈ L.lattice := fun x => Iff.rfl
  have hd : Disjoint (H : Set ℝ) (Set.Ioo 0 ε) := by
    rw [Set.disjoint_left]
    rintro x hx ⟨hx0, hXBound_4⟩
    have hx' : (x : ℂ) ∈ L.lattice := (hH x).1 hx
    have h0 := hball _ hx' (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]; exact hXBound_4)
    exact hx0.ne' (by exact_mod_cast h0)
  obtain ⟨b, hb⟩ := AddSubgroup.cyclic_of_isolated_zero hε hd
  refine ⟨b, fun x => ?_⟩
  rw [← hH, hb, AddSubgroup.mem_closure_singleton]
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n, zsmul_eq_mul _ _⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, zsmul_eq_mul _ _⟩

open scoped Classical in
private lemma baseChangeLeTwoCubic (hCoeffInProof_10 : WeierstrassCurveIsGloballyMinimal) (hCoeff : WeierstrassCurveCondition)
    (hCoeffInProof_14 : WeierstrassCurveCuspFormCondition) (hCoeffInProof_15 : CuspFormIteratedDerivCondition_2) (hCoeffInProof_17 : WeierstrassCurveIsGloballyMinimal_8)
    (hCompInProof_8 : WeierstrassCurveIsGloballyMinimal_11) (stdAddCharInProof_10 : IsOfFinAddOrderCardCondition_2) (updateInProof_19 : WeierstrassCurveIsGloballyMinimal_9) (r k : ℕ) (δ : ℝ)
    (hδ : 0 < δ) : ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K → ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
      (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ), IsGloballyMinimalCastRingHom W L f →
      DifferentiableLSeriesCondition (W.baseChange ℚ).LFunction G → NatAbsMinCondition f G θ →
      ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
        ‖iteratedDeriv r G 1‖ * (cardTorsion (W.baseChange ℚ) : ℝ) ^ 2 ≤
          K * (corollariesInProof_3 W : ℝ) ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) *
            twoCubicInProof (W.map (Int.castRingHom ℝ)) * canonicalHeightsPoly (W.baseChange ℚ) P := by
  obtain ⟨C₁, hC₁⟩ := hCoeffInProof_15 r (δ / 2) (by linarith)
  obtain ⟨c₂, hc₂, hC₂⟩ := hCoeffInProof_17 (δ / 2) (by linarith)
  obtain ⟨c₃, hc₃, hValuePos_31⟩ := updateInProof_19 k
  obtain ⟨N₀, hN₀⟩ := stdAddCharInProof_10
  obtain ⟨_, _, hSM⟩ := hCompInProof_8
  have hCmax : 0 ≤ max C₁ 0 := le_max_right _ _
  have hPowEqPowLePowRight_16 : 0 < c₂ * c₃ := mul_pos hc₂ hc₃
  refine ⟨max C₁ 0 * (N₀ : ℝ) ^ 2 / (c₂ * c₃), ?_⟩
  intro K hK W L M f G θ hCoeffInProof_9 hG hθ P hP
  obtain ⟨hΔ, hminImpl, -, hM, hf⟩ := hCoeffInProof_9
  have hE := hCoeffInProof_10 W hΔ hminImpl
  have hcent := hC₁ M f _ G θ hM hf hE.2.1 (hCoeff W _ hE) hG hθ
  have hdvd := hCoeffInProof_14 W M f _ hΔ hE hf
  obtain ⟨A, B, e, hdisc, -, -, -⟩ := hSM W hΔ hminImpl
  have hT : cardTorsion (W.baseChange ℚ) ≤ N₀ := nBound_4 _ e N₀ (hN₀ A B hdisc)
  have mvPowerSeriesPderiv := (hC₂ W hΔ hminImpl).1
  have hR := hValuePos_31 W hΔ hminImpl P hP
  have differentiableOnEqExp := oneLeLog_15 W hΔ
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hN1 : (1 : ℝ) ≤ corollariesInProof_3 W := by exact_mod_cast Nat.pos_of_dvd_of_pos hdvd hM
  have hNpos : (0 : ℝ) < corollariesInProof_3 W := by linarith
  have hR' : c₃ ≤ canonicalHeightsPoly (W.baseChange ℚ) P := by
    have h1 : (1 : ℝ) ≤ log (maxInProof_4 (W.map (Int.castRingHom ℂ))) ^ k := one_le_pow₀ differentiableOnEqExp
    nlinarith
  have hValuationEqBy_18 : c₂ ≤ (corollariesInProof_3 W : ℝ) ^ (1 / 2 + δ) * twoCubicInProof (W.map (Int.castRingHom ℝ)) := by
    have hsplit : (corollariesInProof_3 W : ℝ) ^ (1 / 2 + δ) * (corollariesInProof_3 W : ℝ) ^ (-(1 / 2 + δ / 2)) =
        (corollariesInProof_3 W : ℝ) ^ (δ / 2) := by
      rw [← rpow_add hNpos]
      congr 1
      ring
    have h1 : (1 : ℝ) ≤ (corollariesInProof_3 W : ℝ) ^ (δ / 2) := one_le_rpow hN1 (by linarith)
    calc c₂ ≤ c₂ * (corollariesInProof_3 W : ℝ) ^ (δ / 2) := le_mul_of_one_le_right hc₂.le h1
      _ = (corollariesInProof_3 W : ℝ) ^ (1 / 2 + δ) *
            (c₂ * (corollariesInProof_3 W : ℝ) ^ (-(1 / 2 + δ / 2))) := by
          rw [← hsplit]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left mvPowerSeriesPderiv (rpow_nonneg hNpos.le _)
  have hPR : c₂ * c₃ ≤ (corollariesInProof_3 W : ℝ) ^ (1 / 2 + δ) *
      twoCubicInProof (W.map (Int.castRingHom ℝ)) * canonicalHeightsPoly (W.baseChange ℚ) P :=
    mul_le_mul hValuationEqBy_18 hR' hc₃.le (hc₂.le.trans hValuationEqBy_18)
  have hMp : 0 ≤ (M : ℝ) ^ (θ + δ) := rpow_nonneg (by linarith) _
  have hPowEqRpowNonneg_3 : (M : ℝ) ^ (θ + δ / 2) ≤ (M : ℝ) ^ (θ + δ) :=
    rpow_le_rpow_of_exponent_le hM1 (by linarith)
  have h1 : ‖iteratedDeriv r G 1‖ ≤ max C₁ 0 * (M : ℝ) ^ (θ + δ) :=
    hcent.trans (mul_le_mul (le_max_left _ _) hPowEqRpowNonneg_3 (rpow_nonneg (by linarith) _) hCmax)
  have h2 : (cardTorsion (W.baseChange ℚ) : ℝ) ^ 2 ≤ (N₀ : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hT) 2
  have hK0 : 0 ≤ max C₁ 0 * (N₀ : ℝ) ^ 2 / (c₂ * c₃) :=
    div_nonneg (mul_nonneg hCmax (sq_nonneg _)) hPowEqPowLePowRight_16.le
  calc ‖iteratedDeriv r G 1‖ * (cardTorsion (W.baseChange ℚ) : ℝ) ^ 2
      ≤ max C₁ 0 * (M : ℝ) ^ (θ + δ) * (N₀ : ℝ) ^ 2 :=
        mul_le_mul h1 h2 (sq_nonneg _) (mul_nonneg hCmax hMp)
    _ = max C₁ 0 * (N₀ : ℝ) ^ 2 / (c₂ * c₃) * (c₂ * c₃) * (M : ℝ) ^ (θ + δ) := by
        rw [div_mul_cancel₀ _ hPowEqPowLePowRight_16.ne']
        ring
    _ ≤ K * ((corollariesInProof_3 W : ℝ) ^ (1 / 2 + δ) * twoCubicInProof (W.map (Int.castRingHom ℝ)) *
          canonicalHeightsPoly (W.baseChange ℚ) P) * (M : ℝ) ^ (θ + δ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hK hPR hPowEqPowLePowRight_16.le (hK0.trans hK)) hMp
    _ = _ := by ring

private lemma padicValNatLePadicValRat (hCoeffInProof_10 : WeierstrassCurveIsGloballyMinimal) (hCoeff : WeierstrassCurveCondition)
    (hCoeffInProof_11 : WeierstrassCurvePrimeCondition) (hCoeffInProof_14 : WeierstrassCurveCuspFormCondition) (hCoeffInProof_13 : WeierstrassCurvePeriodPairCondition_5)
    (hCV : WeierstrassCurveCuspFormCondition_2) (argumentInProof_2 : PrimeLogCondition) (hCoeffInProof_15 : CuspFormIteratedDerivCondition_2)
    (hdescInProof_3 : WeierstrassCurveIsGloballyMinimal_8) (δ : ℝ) (hδ : 0 < δ) :
    ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K → ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
      (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ), IsGloballyMinimalCastRingHom W L f →
      DifferentiableLSeriesCondition (W.baseChange ℚ).LFunction G → NatAbsMinCondition f G θ → ∀ Ω : ℝ,
      (∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ n : ℤ, x = n * Ω) → ∀ r : ℚ, G 1 = r * Ω → G 1 ≠ 0 →
      ∀ n : ℕ, n ≠ 0 → (∀ p : ℕ, p.Prime → p ∣ n → (padicValNat p n : ℤ) ≤ padicValRat p r) →
        (n : ℝ) ≤ K * (corollariesInProof_3 W : ℝ) ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) := by
  obtain ⟨C₁, hC₁⟩ := hCoeffInProof_13
  obtain ⟨C₂, hC₂⟩ := argumentInProof_2
  obtain ⟨C₃, hValuePos_31⟩ := hCoeffInProof_15 0 (δ / 4) (by positivity)
  obtain ⟨c₄, hc₄, hValueNonneg_45⟩ := hdescInProof_3 (δ / 4) (by positivity)
  refine ⟨3 * max C₁ 0 * max C₂ 0 * (16 * 2 ^ (δ / 2) / δ ^ 2) * max C₃ 0 / c₄, ?_⟩
  intro K hK W L M f G θ hW hG hθ Ω mvPowerSeriesPderiv r hr hG1Impl n hn0Impl hn
  obtain ⟨hΔ, hminImpl, hL, hM, hf⟩ := hW
  set a : ℕ → ℤ := ⇑(W.baseChange ℚ).LFunction with ha
  have hE : PrimeCardZModCondition W a := hCoeffInProof_10 W hΔ hminImpl
  have hR : DivisorsCardCondition a := hCoeff W a hE
  obtain ⟨c, hc1, hcCImpl, hcP⟩ := hC₁ W L M f a hΔ hL hM hE hf
  obtain ⟨l, hlpImpl, hMDivisibility_2, hContDiffAtIdentity⟩ := hC₂ M hM
  have hNM : corollariesInProof_3 W ∣ M := hCoeffInProof_14 W M f a hΔ hE hf
  have integerInProof_29 : ¬ (l : ℤ) ∣ W.Δ := fun h => hMDivisibility_2 (dvd_trans (lDivisibility_2 hlpImpl hΔ h) hNM)
  obtain ⟨γ, hγ, aevalInProof_90⟩ := hCV W M l f a G hM hE hf hG hlpImpl hMDivisibility_2 integerInProof_29
  obtain ⟨htposImpl, htle⟩ := addPos_3 hlpImpl.two_le ((hCoeffInProof_11 W l hlpImpl).1 integerInProof_29)
  set t : ℤ := (l : ℤ) + 1 - cardZMod W l with ht
  have hmem := hcP γ hγ I
  rw [← aevalInProof_90] at hmem
  have hRealEqTrue : (((c : ℝ) * t * r * Ω : ℝ) : ℂ) ∈ L.lattice := by
    convert hmem using 1
    rw [hr]
    push_cast
    ring
  obtain ⟨k, hk⟩ := (mvPowerSeriesPderiv _).mp hRealEqTrue
  have hValuePos_34 : Ω ≠ 0 := by
    rintro rfl
    apply hG1Impl
    rw [hr]
    simp
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply hG1Impl
    rw [hr]
    simp
  have hValueEqZero_15 : (c : ℝ) * t * r = k := mul_right_cancel₀ hValuePos_34 (by rw [hk])
  set m : ℕ := c * t.toNat with hm
  have hmt : (m : ℤ) = c * t := by
    rw [hm]
    push_cast
    rw [Int.toNat_of_nonneg htposImpl.le]
  have hMultiplicityEqBy : (m : ℝ) = c * t := by exact_mod_cast hmt
  have hm0 : m ≠ 0 := by
    rw [hm]
    exact Nat.mul_ne_zero (by omega) (by omega)
  have hLogIdentity_18 : (m : ℚ) * r = k := by
    have : ((m : ℚ) : ℝ) * (r : ℝ) = ((k : ℚ) : ℝ) := by
      push_cast
      rw [hMultiplicityEqBy]
      exact hValueEqZero_15
    exact_mod_cast this
  have hdvd := nDvdNatAbs hn0Impl hm0 hr0 hLogIdentity_18 hn
  have hk0Impl : k ≠ 0 := by
    rintro rfl
    have : (m : ℚ) * r ≠ 0 := mul_ne_zero (by exact_mod_cast hm0) hr0
    exact this (by rw [hLogIdentity_18]; simp)
  have hnk : (n : ℝ) ≤ |(k : ℝ)| := by
    have h1 := Nat.le_of_dvd (Int.natAbs_pos.mpr hk0Impl) hdvd
    have h2 : (n : ℤ) ≤ |k| := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h1
    exact_mod_cast h2
  have hPolynomialDvdG : ‖G 1‖ = |(r : ℝ)| * |Ω| := by
    rw [hr, norm_mul, ← Complex.ofReal_ratCast, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
  have hValuePos_45 : 0 < |Ω| := abs_pos.mpr hValuePos_34
  have appLeStep : (n : ℝ) ≤ m * ‖G 1‖ * |Ω|⁻¹ := by
    have injRingHom : |(k : ℝ)| = m * |(r : ℝ)| := by
      rw [← hValueEqZero_15, ← hMultiplicityEqBy, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hProductIdentity : |Ω| ≠ 0 := hValuePos_45.ne'
    have heq : (m : ℝ) * ‖G 1‖ * |Ω|⁻¹ = |(k : ℝ)| := by
      rw [hPolynomialDvdG, injRingHom]
      field_simp
    rw [heq]
    exact hnk
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0Impl : (0 : ℝ) < M := by linarith
  have hX : 0 < log (2 * (M : ℝ)) := log_pos (by linarith)
  have hMaxEqLeMaxRight_12 : 0 ≤ max C₁ 0 := le_max_right _ _
  have hMaxEqLeMaxRight_17 : 0 ≤ max C₂ 0 := le_max_right _ _
  have hMaxEqLeMaxRight_14 : 0 ≤ max C₃ 0 := le_max_right _ _
  have hmb : (m : ℝ) ≤
      3 * max C₁ 0 * max C₂ 0 * (16 * 2 ^ (δ / 2) / δ ^ 2 * (M : ℝ) ^ (δ / 2)) := by
    have addBound_7 : (t : ℝ) ≤ 3 * l := by exact_mod_cast htle
    have hMaxIdentity_31 : (c : ℝ) ≤ max C₁ 0 * log (2 * M) :=
      hcCImpl.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hX.le)
    have hMaxIdentity_58 : (l : ℝ) ≤ max C₂ 0 * log (2 * M) :=
      hContDiffAtIdentity.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hX.le)
    have hclImpl : (c : ℝ) * l ≤ (max C₁ 0 * log (2 * M)) * (max C₂ 0 * log (2 * M)) :=
      mul_le_mul hMaxIdentity_31 hMaxIdentity_58 (Nat.cast_nonneg _) (mul_nonneg hMaxEqLeMaxRight_12 hX.le)
    have differentiableOnEqExp := logLePow_14 hM1 hδ
    rw [hMultiplicityEqBy]
    calc (c : ℝ) * t ≤ c * (3 * l) := mul_le_mul_of_nonneg_left addBound_7 (Nat.cast_nonneg _)
      _ = 3 * (c * l) := by ring
      _ ≤ 3 * ((max C₁ 0 * log (2 * M)) * (max C₂ 0 * log (2 * M))) := by linarith
      _ = 3 * max C₁ 0 * max C₂ 0 * log (2 * M) ^ 2 := by ring
      _ ≤ 3 * max C₁ 0 * max C₂ 0 * (16 * 2 ^ (δ / 2) / δ ^ 2 * (M : ℝ) ^ (δ / 2)) :=
          mul_le_mul_of_nonneg_left differentiableOnEqExp (by positivity)
  have hBaseMembership : ‖G 1‖ ≤ max C₃ 0 * (M : ℝ) ^ (θ + δ / 4) := by
    have := hValuePos_31 M f a G θ hM hf hE.2.1 hR hG hθ
    rw [iteratedDeriv_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg hM0Impl.le _))
  have hN1 : (1 : ℝ) ≤ corollariesInProof_3 W := by
    have := Nat.pos_of_dvd_of_pos hNM hM
    exact_mod_cast this
  have inlInr : (0 : ℝ) < corollariesInProof_3 W := by linarith
  have hCorollariesEqBy : |Ω|⁻¹ ≤ (corollariesInProof_3 W : ℝ) ^ (1 / 2 + δ / 4) / c₄ := by
    have submoduleSpanInProof_52 : (Ω : ℂ) ∈ L.lattice := (mvPowerSeriesPderiv Ω).mpr ⟨1, by simp⟩
    have h1 := (hValueNonneg_45 W hΔ hminImpl).2 L hL (Ω : ℂ) submoduleSpanInProof_52 (Complex.ofReal_ne_zero.mpr hValuePos_34)
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    have h4 : 0 < c₄ * (corollariesInProof_3 W : ℝ) ^ (-(1 / 2 + δ / 4)) := by positivity
    calc |Ω|⁻¹ ≤ (c₄ * (corollariesInProof_3 W : ℝ) ^ (-(1 / 2 + δ / 4)))⁻¹ := inv_anti₀ h4 h1
      _ = (corollariesInProof_3 W : ℝ) ^ (1 / 2 + δ / 4) / c₄ := by
        rw [rpow_neg inlInr.le]
        field_simp
  have hpowImpl : (M : ℝ) ^ (θ + 3 * δ / 4) = (M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (θ + δ / 4) := by
    rw [← rpow_add hM0Impl]
    congr 1
    ring
  have hK0 : 0 ≤ 3 * max C₁ 0 * max C₂ 0 * (16 * 2 ^ (δ / 2) / δ ^ 2) * max C₃ 0 / c₄ := by
    positivity
  have hNLeP : (corollariesInProof_3 W : ℝ) ^ (1 / 2 + δ / 4) ≤ (corollariesInProof_3 W : ℝ) ^ (1 / 2 + δ) :=
    rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hMp : (M : ℝ) ^ (θ + 3 * δ / 4) ≤ (M : ℝ) ^ (θ + δ) :=
    rpow_le_rpow_of_exponent_le hM1 (by linarith)
  calc (n : ℝ) ≤ m * ‖G 1‖ * |Ω|⁻¹ := appLeStep
    _ ≤ (3 * max C₁ 0 * max C₂ 0 * (16 * 2 ^ (δ / 2) / δ ^ 2 * (M : ℝ) ^ (δ / 2))) *
          (max C₃ 0 * (M : ℝ) ^ (θ + δ / 4)) *
            ((corollariesInProof_3 W : ℝ) ^ (1 / 2 + δ / 4) / c₄) := by
        apply mul_le_mul (mul_le_mul hmb hBaseMembership (norm_nonneg _) (le_trans (Nat.cast_nonneg _) hmb))
          hCorollariesEqBy (inv_nonneg.mpr hValuePos_45.le)
        exact mul_nonneg (le_trans (Nat.cast_nonneg _) hmb) (le_trans (norm_nonneg _) hBaseMembership)
    _ = 3 * max C₁ 0 * max C₂ 0 * (16 * 2 ^ (δ / 2) / δ ^ 2) * max C₃ 0 / c₄ *
          (corollariesInProof_3 W : ℝ) ^ (1 / 2 + δ / 4) * (M : ℝ) ^ (θ + 3 * δ / 4) := by
        rw [hpowImpl]
        ring
    _ ≤ K * (corollariesInProof_3 W : ℝ) ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) :=
        mul_le_mul (mul_le_mul hK hNLeP (rpow_nonneg inlInr.le _) (hK0.trans hK)) hMp
          (rpow_nonneg hM0Impl.le _) (mul_nonneg (hK0.trans hK) (rpow_nonneg inlInr.le _))

theorem hCoeffInProof_4 : CorollariesCondition_393 := by
  intro hCoeffInProof_10 hCoeff hCoeffInProof_11 hCoeffInProof_14 hCoeffInProof_13 hCV argumentInProof_2 hCoeffInProof_15 hdescInProof_3 hCompInProof_8 stdAddCharInProof_10 updateInProof_19 r k δ hδ
  obtain ⟨K₁, hK₁⟩ :=
    baseChangeLeTwoCubic hCoeffInProof_10 hCoeff hCoeffInProof_14 hCoeffInProof_15 hdescInProof_3 hCompInProof_8 stdAddCharInProof_10 updateInProof_19 r k δ hδ
  obtain ⟨K₂, hK₂⟩ :=
    padicValNatLePadicValRat hCoeffInProof_10 hCoeff hCoeffInProof_11 hCoeffInProof_14 hCoeffInProof_13 hCV argumentInProof_2 hCoeffInProof_15 hdescInProof_3 δ hδ
  refine ⟨max 1 (max K₁ K₂), le_max_left _ _, ?_⟩
  intro W L M f G θ B hCoeffInProof_9 hG hθ hB
  have hle₁ : K₁ ≤ max 1 (max K₁ K₂) := (le_max_left _ _).trans (le_max_right _ _)
  have hle₂ : K₂ ≤ max 1 (max K₁ K₂) := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨fun P hP => ?_, fun hG1Impl => ?_⟩
  · rw [hB]
    exact hK₁ _ hle₁ W L M f G θ hCoeffInProof_9 hG hθ P hP
  · obtain ⟨Ω, mvPowerSeriesPderiv⟩ := latticeIffMul L
    refine ⟨Ω, mvPowerSeriesPderiv, fun s hs n hn hvImpl => ?_⟩
    rw [hB]
    exact hK₂ _ hle₂ W L M f G θ hCoeffInProof_9 hG hθ Ω mvPowerSeriesPderiv s hs hG1Impl n hn hvImpl

end Corollaries
