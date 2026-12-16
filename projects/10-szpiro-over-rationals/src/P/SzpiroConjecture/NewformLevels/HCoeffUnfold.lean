module
public import P.SzpiroConjecture.NewformLevels.ComputableMaxCondition

@[expose] public section

namespace Corollaries

open AbcStatement Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private theorem oneLeLog_15 (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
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

private theorem nBound_4 (W : WeierstrassCurve ℚ) {A B : ℤ}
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

private lemma logLePow_14 {M : ℝ} (hM : 1 ≤ M) (n : ℕ) {δ : ℝ}
    (hδ : δ = 1 / ((n : ℝ) + 1)) :
    log (2 * M) ^ 2 ≤ 32 * ((n : ℝ) + 1) ^ 2 * M ^ (δ / 2) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hValueNonneg : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one (by linarith)]; exact hn1
  have hX : 0 ≤ log (2 * M) := log_nonneg (by linarith)
  have h := log_le_rpow_div (x := 2 * M) (ε := δ / 4) (by linarith) (by positivity)
  have he : δ / 4 * ((2 : ℕ) : ℝ) = δ / 2 := by push_cast; ring
  have hsq : ((2 * M) ^ (δ / 4)) ^ 2 = 2 ^ (δ / 2) * M ^ (δ / 2) := by
    rw [← rpow_natCast, ← rpow_mul (by linarith), he, mul_rpow (by norm_num) (by linarith)]
  have h2 : (2 : ℝ) ^ (δ / 2) ≤ 2 := by
    calc (2 : ℝ) ^ (δ / 2) ≤ 2 ^ (1 : ℝ) :=
          rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := rpow_one 2
  have hinv : 16 / δ ^ 2 = 16 * ((n : ℝ) + 1) ^ 2 := by
    rw [hδ]
    field_simp
  calc log (2 * M) ^ 2 ≤ ((2 * M) ^ (δ / 4) / (δ / 4)) ^ 2 := pow_le_pow_left₀ hX h 2
    _ = 16 / δ ^ 2 * ((2 * M) ^ (δ / 4)) ^ 2 := by field_simp; ring
    _ = 16 * ((n : ℝ) + 1) ^ 2 * (2 ^ (δ / 2) * M ^ (δ / 2)) := by rw [hsq, hinv]
    _ ≤ 16 * ((n : ℝ) + 1) ^ 2 * (2 * M ^ (δ / 2)) := by gcongr
    _ = 32 * ((n : ℝ) + 1) ^ 2 * M ^ (δ / 2) := by ring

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
private lemma baseChangeLeTwoCubic {C : ℕ → ℕ → ℕ} {P R : ℕ → ℕ} {s t : ℕ} (hCoeffInProof_10 : WeierstrassCurveIsGloballyMinimal)
    (hCoeff : WeierstrassCurveCondition) (hCoeffInProof_14 : WeierstrassCurveCuspFormCondition) (hCoeffInProof_15 : CuspFormIteratedDerivCondition_3 C)
    (hdescInProof_3 : WeierstrassCurveIsGloballyMinimal_7 P) (hCompInProof_8 : WeierstrassCurveIsGloballyMinimal_28 s) (stdAddCharInProof_10 : IsOfFinAddOrderCardCondition t)
    (updateInProof_19 : WeierstrassCurveIsGloballyMinimal_23 R) (r k n : ℕ) {δ : ℝ} (hδ : δ = 1 / ((n : ℝ) + 1)) (K : ℝ)
    (hK : (corollariesInProof_106 C P R t r k n : ℝ) ≤ K) (W : WeierstrassCurve ℤ) (L : PeriodPair)
    (M : ℕ) (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ) (hCoeffInProof_9 : IsGloballyMinimalCastRingHom W L f)
    (hG : DifferentiableLSeriesCondition (W.baseChange ℚ).LFunction G) (hθ : NatAbsMinCondition f G θ)
    (Q : Fin k → (W.baseChange ℚ).toAffine.Point) (hQ : LinearIndependent ℤ Q) :
    ‖iteratedDeriv r G 1‖ * (cardTorsion (W.baseChange ℚ) : ℝ) ^ 2 ≤
      K * (corollariesInProof_3 W : ℝ) ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) *
        twoCubicInProof (W.map (Int.castRingHom ℝ)) * canonicalHeightsPoly (W.baseChange ℚ) Q := by
  obtain ⟨hΔ, hminImpl, -, hM, hf⟩ := hCoeffInProof_9
  have hE := hCoeffInProof_10 W hΔ hminImpl
  have hidx : 1 / (((2 * n + 1 : ℕ) : ℝ) + 1) = δ / 2 := by
    rw [hδ]
    push_cast
    field_simp
    ring
  have hcent := hCoeffInProof_15 r (2 * n + 1) M f _ G θ hM hf hE.2.1 (hCoeff W _ hE) hG hθ
  rw [hidx] at hcent
  have hdvd := hCoeffInProof_14 W M f _ hΔ hE hf
  obtain ⟨A, B, e, hdisc, -, -, -⟩ := hCompInProof_8 W hΔ hminImpl
  have hT : cardTorsion (W.baseChange ℚ) ≤ t := nBound_4 _ e t (stdAddCharInProof_10 A B hdisc)
  have mvPowerSeriesPderiv := (hdescInProof_3 (2 * n + 1) W hΔ hminImpl).1
  rw [hidx] at mvPowerSeriesPderiv
  have hR := updateInProof_19 k W hΔ hminImpl Q hQ
  have differentiableOnEqExp := oneLeLog_15 W hΔ
  have hValueNonneg : 0 < δ := by
    rw [hδ]
    positivity
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hN1 : (1 : ℝ) ≤ corollariesInProof_3 W := by exact_mod_cast Nat.pos_of_dvd_of_pos hdvd hM
  have hNpos : (0 : ℝ) < corollariesInProof_3 W := by linarith
  set Ω := twoCubicInProof (W.map (Int.castRingHom ℝ))
  set ρ := canonicalHeightsPoly (W.baseChange ℚ) Q
  set N := (corollariesInProof_3 W : ℝ)
  have hMulEqLeTrans_3 : 1 ≤ (R k : ℝ) * ρ := le_trans (one_le_pow₀ differentiableOnEqExp) hR
  have hMem_49 : 1 ≤ (P (2 * n + 1) : ℝ) * (N ^ (1 / 2 + δ) * Ω) := by
    have hsplit : N ^ (1 / 2 + δ) * N ^ (-(1 / 2 + δ / 2)) = N ^ (δ / 2) := by
      rw [← rpow_add hNpos]
      congr 1
      ring
    have h1 : (1 : ℝ) ≤ N ^ (δ / 2) := one_le_rpow hN1 (by linarith)
    calc (1 : ℝ) ≤ N ^ (1 / 2 + δ) * N ^ (-(1 / 2 + δ / 2)) := by rw [hsplit]; exact h1
      _ ≤ N ^ (1 / 2 + δ) * ((P (2 * n + 1) : ℝ) * Ω) :=
          mul_le_mul_of_nonneg_left mvPowerSeriesPderiv (rpow_nonneg hNpos.le _)
      _ = _ := by ring
  have hX : 0 < N ^ (1 / 2 + δ) * Ω := by
    by_contra hc
    rw [not_lt] at hc
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (P (2 * n + 1))) hc
    linarith
  have hρ : 0 < ρ := by
    by_contra hc
    rw [not_lt] at hc
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (R k)) hc
    linarith
  have hMp : 0 ≤ (M : ℝ) ^ (θ + δ) := rpow_nonneg (by linarith) _
  have h1 : ‖iteratedDeriv r G 1‖ ≤ (C r (2 * n + 1) : ℝ) * (M : ℝ) ^ (θ + δ) :=
    hcent.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hM1 (by linarith))
      (Nat.cast_nonneg _))
  have h2 : (cardTorsion (W.baseChange ℚ) : ℝ) ^ 2 ≤ (t : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hT) 2
  have hY : 0 ≤ N ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) * Ω * ρ := by
    have h : N ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) * Ω * ρ =
        N ^ (1 / 2 + δ) * Ω * ρ * (M : ℝ) ^ (θ + δ) := by ring
    rw [h]
    exact mul_nonneg (mul_nonneg hX.le hρ.le) hMp
  calc ‖iteratedDeriv r G 1‖ * (cardTorsion (W.baseChange ℚ) : ℝ) ^ 2
      ≤ (C r (2 * n + 1) : ℝ) * (M : ℝ) ^ (θ + δ) * (t : ℝ) ^ 2 :=
        mul_le_mul h1 h2 (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hMp)
    _ ≤ (C r (2 * n + 1) : ℝ) * (M : ℝ) ^ (θ + δ) * (t : ℝ) ^ 2 *
          (((P (2 * n + 1) : ℝ) * (N ^ (1 / 2 + δ) * Ω)) * ((R k : ℝ) * ρ)) :=
        le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hMem_49 hMulEqLeTrans_3)
    _ = (corollariesInProof_106 C P R t r k n : ℝ) *
          (N ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) * Ω * ρ) := by
        unfold corollariesInProof_106
        push_cast
        ring
    _ ≤ K * (N ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) * Ω * ρ) := mul_le_mul_of_nonneg_right hK hY
    _ = _ := by ring

private lemma padicValNatLePadicValRat {m l : ℕ} {C : ℕ → ℕ → ℕ} {P : ℕ → ℕ} (hCoeffInProof_10 : WeierstrassCurveIsGloballyMinimal)
    (hCoeff : WeierstrassCurveCondition) (hCoeffInProof_11 : WeierstrassCurvePrimeCondition) (hCoeffInProof_14 : WeierstrassCurveCuspFormCondition)
    (hCoeffInProof_13 : WeierstrassCurvePeriodPairCondition_7 m) (hCV : WeierstrassCurveCuspFormCondition_2) (argumentInProof_2 : PrimeLogCondition_4 l)
    (hCoeffInProof_15 : CuspFormIteratedDerivCondition_3 C) (hdescInProof_3 : WeierstrassCurveIsGloballyMinimal_7 P) (n : ℕ) {δ : ℝ}
    (hδ : δ = 1 / ((n : ℝ) + 1)) (K : ℝ) (hK : (corollariesInProof_84 m l C P n : ℝ) ≤ K)
    (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ)
    (θ : ℝ) (hW : IsGloballyMinimalCastRingHom W L f) (hG : DifferentiableLSeriesCondition (W.baseChange ℚ).LFunction G)
    (hθ : NatAbsMinCondition f G θ) (Ω : ℝ) (mvPowerSeriesPderiv : ∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ j : ℤ, x = j * Ω)
    (r : ℚ) (hr : G 1 = r * Ω) (hG1Impl : G 1 ≠ 0) (q : ℕ) (hq0Impl : q ≠ 0)
    (hq : ∀ p : ℕ, p.Prime → p ∣ q → (padicValNat p q : ℤ) ≤ padicValRat p r) :
    (q : ℝ) ≤ K * (corollariesInProof_3 W : ℝ) ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) := by
  obtain ⟨hΔ, hminImpl, hL, hM, hf⟩ := hW
  set a : ℕ → ℤ := ⇑(W.baseChange ℚ).LFunction
  have hE : PrimeCardZModCondition W a := hCoeffInProof_10 W hΔ hminImpl
  have hR : DivisorsCardCondition a := hCoeff W a hE
  obtain ⟨c, hc1, hcCImpl, hcP⟩ := hCoeffInProof_13 W L M f a hΔ hL hM hE hf
  obtain ⟨p₀, hlpImpl, hMDivisibility_2, hContDiffAtIdentity⟩ := argumentInProof_2 M hM
  have hNM : corollariesInProof_3 W ∣ M := hCoeffInProof_14 W M f a hΔ hE hf
  have integerInProof_29 : ¬ (p₀ : ℤ) ∣ W.Δ := fun h =>
    hMDivisibility_2 (dvd_trans (lDivisibility_2 hlpImpl hΔ h) hNM)
  obtain ⟨γ, hγ, aevalInProof_90⟩ := hCV W M p₀ f a G hM hE hf hG hlpImpl hMDivisibility_2 integerInProof_29
  obtain ⟨htposImpl, htle⟩ := addPos_3 hlpImpl.two_le ((hCoeffInProof_11 W p₀ hlpImpl).1 integerInProof_29)
  set t : ℤ := (p₀ : ℤ) + 1 - cardZMod W p₀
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
  set u : ℕ := c * t.toNat with hu
  have hut : (u : ℤ) = c * t := by
    rw [hu]
    push_cast
    rw [Int.toNat_of_nonneg htposImpl.le]
  have hSpecEqFromSpec : (u : ℝ) = c * t := by exact_mod_cast hut
  have hu0 : u ≠ 0 := by
    rw [hu]
    exact Nat.mul_ne_zero (by omega) (by omega)
  have hLogIdentity_18 : (u : ℚ) * r = k := by
    have : ((u : ℚ) : ℝ) * (r : ℝ) = ((k : ℚ) : ℝ) := by
      push_cast
      rw [hSpecEqFromSpec]
      exact hValueEqZero_15
    exact_mod_cast this
  have hdvd := nDvdNatAbs hq0Impl hu0 hr0 hLogIdentity_18 hq
  have hk0Impl : k ≠ 0 := by
    rintro rfl
    have : (u : ℚ) * r ≠ 0 := mul_ne_zero (by exact_mod_cast hu0) hr0
    exact this (by rw [hLogIdentity_18]; simp)
  have hEquivIdentity_2 : (q : ℝ) ≤ |(k : ℝ)| := by
    have h1 := Nat.le_of_dvd (Int.natAbs_pos.mpr hk0Impl) hdvd
    have h2 : (q : ℤ) ≤ |k| := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h1
    exact_mod_cast h2
  have hPolynomialDvdG : ‖G 1‖ = |(r : ℝ)| * |Ω| := by
    rw [hr, norm_mul, ← Complex.ofReal_ratCast, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
  have hValuePos_45 : 0 < |Ω| := abs_pos.mpr hValuePos_34
  have hSizeIdentity_3 : (q : ℝ) ≤ u * ‖G 1‖ * |Ω|⁻¹ := by
    have hku : |(k : ℝ)| = u * |(r : ℝ)| := by
      rw [← hValueEqZero_15, ← hSpecEqFromSpec, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hProductIdentity : |Ω| ≠ 0 := hValuePos_45.ne'
    have heq : (u : ℝ) * ‖G 1‖ * |Ω|⁻¹ = |(k : ℝ)| := by
      rw [hPolynomialDvdG, hku]
      field_simp
    rw [heq]
    exact hEquivIdentity_2
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0Impl : (0 : ℝ) < M := by linarith
  have hX : 0 < log (2 * (M : ℝ)) := log_pos (by linarith)
  have hValueNonneg : 0 < δ := by
    rw [hδ]
    positivity
  have hidx : 1 / (((4 * n + 3 : ℕ) : ℝ) + 1) = δ / 4 := by
    rw [hδ]
    push_cast
    field_simp
    ring
  have hubImpl : (u : ℝ) ≤ 3 * m * l * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2)) := by
    have addBound_7 : (t : ℝ) ≤ 3 * p₀ := by exact_mod_cast htle
    have hclImpl : (c : ℝ) * p₀ ≤ (m * log (2 * M)) * (l * log (2 * M)) :=
      mul_le_mul hcCImpl hContDiffAtIdentity (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hX.le)
    have differentiableOnEqExp := logLePow_14 hM1 n hδ
    rw [hSpecEqFromSpec]
    calc (c : ℝ) * t ≤ c * (3 * p₀) := mul_le_mul_of_nonneg_left addBound_7 (Nat.cast_nonneg _)
      _ = 3 * (c * p₀) := by ring
      _ ≤ 3 * ((m * log (2 * M)) * (l * log (2 * M))) := by linarith
      _ = 3 * m * l * log (2 * M) ^ 2 := by ring
      _ ≤ 3 * m * l * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2)) :=
          mul_le_mul_of_nonneg_left differentiableOnEqExp (by positivity)
  have hBaseMembership : ‖G 1‖ ≤ (C 0 (4 * n + 3) : ℝ) * (M : ℝ) ^ (θ + δ / 4) := by
    have := hCoeffInProof_15 0 (4 * n + 3) M f a G θ hM hf hE.2.1 hR hG hθ
    rw [iteratedDeriv_zero, hidx] at this
    exact this
  have hN1 : (1 : ℝ) ≤ corollariesInProof_3 W := by
    have := Nat.pos_of_dvd_of_pos hNM hM
    exact_mod_cast this
  have inlInr : (0 : ℝ) < corollariesInProof_3 W := by linarith
  have hCorollariesEqBy : |Ω|⁻¹ ≤ (P (4 * n + 3) : ℝ) * (corollariesInProof_3 W : ℝ) ^ (1 / 2 + δ / 4) := by
    have submoduleSpanInProof_52 : (Ω : ℂ) ∈ L.lattice := (mvPowerSeriesPderiv Ω).mpr ⟨1, by simp⟩
    have h1 := (hdescInProof_3 (4 * n + 3) W hΔ hminImpl).2 L hL (Ω : ℂ) submoduleSpanInProof_52 (Complex.ofReal_ne_zero.mpr hValuePos_34)
    rw [hidx, Complex.norm_real, Real.norm_eq_abs] at h1
    have honeImpl : 1 ≤ (corollariesInProof_3 W : ℝ) ^ (1 / 2 + δ / 4) * ((P (4 * n + 3) : ℝ) * |Ω|) := by
      have h2 : (corollariesInProof_3 W : ℝ) ^ (1 / 2 + δ / 4) *
          (corollariesInProof_3 W : ℝ) ^ (-(1 / 2 + δ / 4)) = 1 := by
        rw [← rpow_add inlInr]
        simp
      calc (1 : ℝ) = (corollariesInProof_3 W : ℝ) ^ (1 / 2 + δ / 4) *
            (corollariesInProof_3 W : ℝ) ^ (-(1 / 2 + δ / 4)) := h2.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (rpow_nonneg inlInr.le _)
    calc |Ω|⁻¹ = |Ω|⁻¹ * 1 := (mul_one _).symm
      _ ≤ |Ω|⁻¹ * ((corollariesInProof_3 W : ℝ) ^ (1 / 2 + δ / 4) * ((P (4 * n + 3) : ℝ) * |Ω|)) :=
          mul_le_mul_of_nonneg_left honeImpl (inv_nonneg.mpr hValuePos_45.le)
      _ = (P (4 * n + 3) : ℝ) * (corollariesInProof_3 W : ℝ) ^ (1 / 2 + δ / 4) := by
          field_simp
  have hpowImpl : (M : ℝ) ^ (θ + 3 * δ / 4) = (M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (θ + δ / 4) := by
    rw [← rpow_add hM0Impl]
    congr 1
    ring
  have hK0 : 0 ≤ (corollariesInProof_84 m l C P n : ℝ) := Nat.cast_nonneg _
  have hNLeP : (corollariesInProof_3 W : ℝ) ^ (1 / 2 + δ / 4) ≤ (corollariesInProof_3 W : ℝ) ^ (1 / 2 + δ) :=
    rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hMp : (M : ℝ) ^ (θ + 3 * δ / 4) ≤ (M : ℝ) ^ (θ + δ) :=
    rpow_le_rpow_of_exponent_le hM1 (by linarith)
  calc (q : ℝ) ≤ u * ‖G 1‖ * |Ω|⁻¹ := hSizeIdentity_3
    _ ≤ (3 * m * l * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2))) *
          ((C 0 (4 * n + 3) : ℝ) * (M : ℝ) ^ (θ + δ / 4)) *
            ((P (4 * n + 3) : ℝ) * (corollariesInProof_3 W : ℝ) ^ (1 / 2 + δ / 4)) := by
        apply mul_le_mul (mul_le_mul hubImpl hBaseMembership (norm_nonneg _) (le_trans (Nat.cast_nonneg _) hubImpl))
          hCorollariesEqBy (inv_nonneg.mpr hValuePos_45.le)
        exact mul_nonneg (le_trans (Nat.cast_nonneg _) hubImpl) (le_trans (norm_nonneg _) hBaseMembership)
    _ = (corollariesInProof_84 m l C P n : ℝ) * (corollariesInProof_3 W : ℝ) ^ (1 / 2 + δ / 4) *
          (M : ℝ) ^ (θ + 3 * δ / 4) := by
        rw [hpowImpl]
        unfold corollariesInProof_84
        push_cast
        ring
    _ ≤ K * (corollariesInProof_3 W : ℝ) ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) :=
        mul_le_mul (mul_le_mul hK hNLeP (rpow_nonneg inlInr.le _) (hK0.trans hK)) hMp
          (rpow_nonneg hM0Impl.le _) (mul_nonneg (hK0.trans hK) (rpow_nonneg inlInr.le _))

theorem hCoeffUnfold : CorollariesCondition_262 := by
  intro m l C P R s t hCoeffInProof_10 hCoeff hCoeffInProof_11 hCoeffInProof_14 hCoeffInProof_13 hCV argumentInProof_2 hCoeffInProof_15 hdescInProof_3 hCompInProof_8 stdAddCharInProof_10 updateInProof_19
    r k n W L M f G θ B hCoeffInProof_9 hG hθ hB
  have hA : (corollariesInProof_106 C P R t r k n : ℝ) ≤ (corollariesInProof_169 m l C P R t r k n : ℝ) := by
    have h : corollariesInProof_106 C P R t r k n ≤ corollariesInProof_169 m l C P R t r k n := by
      unfold corollariesInProof_169
      omega
    exact_mod_cast h
  have hquotInProof_2 : (corollariesInProof_84 m l C P n : ℝ) ≤ (corollariesInProof_169 m l C P R t r k n : ℝ) := by
    have h : corollariesInProof_84 m l C P n ≤ corollariesInProof_169 m l C P R t r k n := by
      unfold corollariesInProof_169
      omega
    exact_mod_cast h
  refine ⟨fun Q hQ => ?_, fun hG1Impl => ?_⟩
  · rw [hB]
    exact baseChangeLeTwoCubic hCoeffInProof_10 hCoeff hCoeffInProof_14 hCoeffInProof_15 hdescInProof_3 hCompInProof_8 stdAddCharInProof_10 updateInProof_19 r k n rfl _ hA
      W L M f G θ hCoeffInProof_9 hG hθ Q hQ
  · obtain ⟨Ω, mvPowerSeriesPderiv⟩ := latticeIffMul L
    refine ⟨Ω, mvPowerSeriesPderiv, fun q hq j hj hvImpl => ?_⟩
    rw [hB]
    exact padicValNatLePadicValRat hCoeffInProof_10 hCoeff hCoeffInProof_11 hCoeffInProof_14 hCoeffInProof_13 hCV argumentInProof_2 hCoeffInProof_15 hdescInProof_3 n rfl _ hquotInProof_2
      W L M f G θ hCoeffInProof_9 hG hθ Ω mvPowerSeriesPderiv q hq hG1Impl j hj hvImpl

end Corollaries
