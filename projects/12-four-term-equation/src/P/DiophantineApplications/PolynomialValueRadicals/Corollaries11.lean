module
public import P.DiophantineApplications.PolynomialValueRadicals.HqLeTransLe
public import P.DiophantineApplications.PolynomialValueRadicals.HdHb
public import P.DiophantineApplications.PolynomialValueRadicals.AbcStatementLeB
public import P.DiophantineApplications.PolynomialValueRadicals.HeightOneSpectrumAsIdeal

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement

def corollariesInProof_102 (e H : ℕ) : ℕ :=
  e * corollariesInProof_54 e (e * H) + e * corollariesInProof_54 e H +
    (e + 1) * H * ((e + 1) * H + 1) ^ e + 1

theorem unfoldGcongrLe_8 {e e' H H' : ℕ} (he : e ≤ e') (hH : H ≤ H') :
    corollariesInProof_102 e H ≤ corollariesInProof_102 e' H' := by
  unfold corollariesInProof_102
  gcongr
  all_goals first
    | exact mulLeMulUnfoldLe he (Nat.mul_le_mul he hH)
    | exact mulLeMulUnfoldLe he hH
    | omega

theorem primrecInProof_14 : Primrec₂ corollariesInProof_102 := by
  have hpowImpl : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hE : Primrec fun q : ℕ × ℕ => q.1 := Primrec.fst
  have hR' : Primrec fun q : ℕ × ℕ => corollariesInProof_54 q.1 (q.1 * q.2) :=
    primrecInProof_5.comp hE (Primrec.nat_mul.comp hE Primrec.snd)
  have hR : Primrec fun q : ℕ × ℕ => corollariesInProof_54 q.1 q.2 :=
    primrecInProof_5.comp hE Primrec.snd
  have hA : Primrec fun q : ℕ × ℕ => (q.1 + 1) * q.2 :=
    Primrec.nat_mul.comp (Primrec.nat_add.comp hE (Primrec.const 1)) Primrec.snd
  have hM : Primrec fun q : ℕ × ℕ => (q.1 + 1) * q.2 * ((q.1 + 1) * q.2 + 1) ^ q.1 :=
    Primrec.nat_mul.comp hA (hpowImpl.comp (Primrec.nat_add.comp hA (Primrec.const 1)) hE)
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_mul.comp hE hR') (Primrec.nat_mul.comp hE hR)) hM) (Primrec.const 1)

private lemma valueNonneg_2 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma valueNonneg_40 {F : Type} [Field F] [NumberField F] (f : ℚ[X]) (x : F) :
    0 ≤ heightOneSpectrumValuation f x :=
  div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => log_natCast_nonneg _) (Nat.cast_nonneg _)

private lemma aevalLeLog {p g G Q : ℚ[X]} {N n : ℕ} (hn : n ≠ 0)
    (hQ : G ^ N = g.comp p * Q)
    (hnp : ∀ (F : Type) [Field F] [NumberField F] (x : F) (v : HeightOneSpectrum (𝓞 F)),
      (n : 𝓞 F) ∉ v.asIdeal → v.valuation F x ≤ 1 → v.valuation F (aeval x p) ≤ 1)
    (hNLeQ : ∀ (F : Type) [Field F] [NumberField F] (x : F) (v : HeightOneSpectrum (𝓞 F)),
      (n : 𝓞 F) ∉ v.asIdeal → v.valuation F x ≤ 1 → v.valuation F (aeval x Q) ≤ 1)
    {F : Type} [Field F] [NumberField F] (x : F) (hG : aeval x G ≠ 0) :
    heightOneSpectrumValuation g (aeval x p) ≤ heightOneSpectrumValuation G x + log n := by
  have hQf : {v : HeightOneSpectrum (𝓞 F) |
      1 < v.valuation F x ∨ v.valuation F (aeval x G) < 1}.Finite :=
    ((heightOneSpectrumLtValuation x).union (heightOneSpectrumStrictBound hG)).subset fun _ hvImpl => hvImpl
  have key := heightOneSpectrumBound_2
    (P := fun v => 1 < v.valuation F (aeval x p) ∨ v.valuation F (aeval (aeval x p) g) < 1)
    (Q := fun v => 1 < v.valuation F x ∨ v.valuation F (aeval x G) < 1)
    (R := fun v => (n : 𝓞 F) ∈ v.asIdeal) hQf (heightOneSpectrumMemAsIdeal_2 hn) (by
      intro v hvImpl
      refine (em ((n : 𝓞 F) ∈ v.asIdeal)).elim Or.inr fun hR => Or.inl ?_
      refine (em (1 < v.valuation F x)).elim Or.inl fun hx => Or.inr ?_
      have hx' : v.valuation F x ≤ 1 := not_lt.mp hx
      rcases hvImpl with hvImpl | hvImpl
      · exact absurd (hnp F x v hR hx') (not_le.mpr hvImpl)
      · have h1 : v.valuation F (aeval x (G ^ N)) < 1 := by
          rw [hQ, map_mul, aeval_comp, map_mul]
          exact mul_lt_one_of_lt_of_le hvImpl (hNLeQ F x v hR hx')
        rw [map_pow, map_pow] at h1
        by_contra h
        exact absurd h1 (not_lt.mpr (one_le_pow_of_one_le' (not_lt.mp h) N)))
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hc := heightOneSpectrumAsIdeal F n hn
  unfold heightOneSpectrumValuation
  refine (div_le_div_of_nonneg_right key hd).trans ?_
  rw [add_div]
  linarith

private lemma castRingHomEqNatDegree {P : ℚ[X]} {e H : ℕ} (h : NatDegreeCoeffCondition_2 P e H) :
    ∃ P' : ℤ[X], P'.map (Int.castRingHom ℚ) = P ∧ ∀ i, |P'.coeff i| ≤ (H : ℤ) := by
  obtain ⟨P', hP'⟩ := (mem_lifts P).1 ((lifts_iff_coeff_lifts P).2 fun n => by
    obtain ⟨z, -, hz⟩ := h.2 n
    exact ⟨z, by simpa using hz⟩)
  refine ⟨P', hP', fun i => ?_⟩
  obtain ⟨z, hHsizeIdentity_2, hz⟩ := h.2 i
  have h1 := congrArg (fun Q => Q.coeff i) hP'
  simp only [coeff_map, eq_intCast] at h1
  rwa [show P'.coeff i = z by exact_mod_cast h1.trans hz.symm]

private lemma valuationLeOne_96 {F : Type} [Field F] [NumberField F] (P : ℤ[X]) {x : F}
    (v : HeightOneSpectrum (𝓞 F)) (hx : v.valuation F x ≤ 1) :
    v.valuation F (aeval x (P.map (Int.castRingHom ℚ))) ≤ 1 := by
  rw [aeval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow, coeff_map]
  refine mul_le_one' ?_ (pow_le_one' hx i)
  have h : algebraMap ℚ F (Int.castRingHom ℚ (P.coeff i)) = algebraMap (𝓞 F) F (P.coeff i : 𝓞 F) := by
    simp
  rw [h]
  exact v.valuation_le_one _

private lemma valuationLeOne_82 {P G : ℚ[X]} {e M e' H' N : ℕ} (hP0 : P ≠ 0) (hP : NatDegreeCoeffCondition_2 P e M)
    (hG : NatDegreeCoeffCondition_2 G e' H') (hPG : P ∣ G ^ N) :
    ∃ (n : ℕ) (Q : ℚ[X]), 0 < n ∧ n ≤ M ∧ G ^ N = P * Q ∧
      ∀ (F : Type) [Field F] [NumberField F] (x : F) (v : HeightOneSpectrum (𝓞 F)),
        (n : 𝓞 F) ∉ v.asIdeal → v.valuation F x ≤ 1 → v.valuation F (aeval x Q) ≤ 1 := by
  obtain ⟨f, hf, hfM⟩ := castRingHomEqNatDegree hP
  obtain ⟨g, hg, -⟩ := castRingHomEqNatDegree (hG.pow N)
  have rEqZero : f ≠ 0 := by rintro rfl; exact hP0 (by rw [← hf, Polynomial.map_zero])
  have hcnImpl : ((f.content.natAbs : ℕ) : ℤ) = f.content :=
    Int.natAbs_of_nonneg (Int.nonneg_of_normalize_eq_self normalize_content)
  have hn0Impl : 0 < f.content.natAbs := Int.natAbs_pos.2 (mt content_eq_zero_iff.1 rEqZero)
  have hfnImpl : P = C ((f.content.natAbs : ℕ) : ℚ) * f.primPart.map (Int.castRingHom ℚ) := by
    rw [← hf]
    conv_lhs => rw [eq_C_content_mul_primPart f]
    rw [Polynomial.map_mul, map_C, ← hcnImpl]
    simp
  have hdvd : f.primPart.map (Int.castRingHom ℚ) ∣ g.map (Int.castRingHom ℚ) := by
    rw [hg]
    exact (Dvd.intro_left _ hfnImpl.symm).trans hPG
  obtain ⟨Q₁, hQ₁⟩ := (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ f.isPrimitive_primPart).2 hdvd
  refine ⟨f.content.natAbs, C ((f.content.natAbs : ℚ)⁻¹) * Q₁.map (Int.castRingHom ℚ), hn0Impl, ?_, ?_, ?_⟩
  · have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 rEqZero
    have h1 : f.content.natAbs ∣ f.leadingCoeff.natAbs := Int.natAbs_dvd_natAbs.2 (content_dvd_coeff _)
    have h2 := Nat.le_of_dvd (Int.natAbs_pos.2 hlc) h1
    have h3 : (f.leadingCoeff.natAbs : ℤ) ≤ M := by
      rw [Int.natCast_natAbs]
      exact hfM f.natDegree
    omega
  · have hc : C ((f.content.natAbs : ℕ) : ℚ) * C ((f.content.natAbs : ℚ)⁻¹) = 1 := by
      rw [← C_mul, mul_inv_cancel₀ (by exact_mod_cast hn0Impl.ne'), C_1]
    rw [← hg, hQ₁, Polynomial.map_mul, hfnImpl]
    calc _ = C ((f.content.natAbs : ℕ) : ℚ) * C ((f.content.natAbs : ℚ)⁻¹) *
          (f.primPart.map (Int.castRingHom ℚ) * Q₁.map (Int.castRingHom ℚ)) := by rw [hc, one_mul]
      _ = _ := by ring
  · intro F _ _ x v hn hx
    rw [map_mul, aeval_C, map_mul]
    refine mul_le_one' (le_of_eq ?_) (valuationLeOne_96 Q₁ v hx)
    have h1 : v.valuation F (algebraMap (𝓞 F) F (f.content.natAbs : 𝓞 F)) = 1 :=
      v.valuation_eq_one_iff_notMem.2 hn
    simp only [map_natCast] at h1
    simp only [map_inv₀, map_natCast, h1, inv_one]

theorem expSym_23 {p g G : ℚ[X]} {e H : ℕ} (hp1 : 1 ≤ p.natDegree)
    (hDerivativeIdentity_2 : g.comp p = derivative p * G) (hG0Impl : G ≠ 0) (hN : ∃ N : ℕ, g.comp p ∣ G ^ N) (hp : NatDegreeCoeffCondition_2 p e H)
    (hg : NatDegreeCoeffCondition_2 g e H) (hMvPolynomialEqZero : NatDegreeCoeffCondition_2 G e H) {ε expSym : ℝ} (hε0 : 0 < ε) (hExpSymNonneg : 0 ≤ expSym)
    (F : Type) [Field F] [NumberField F] (B : ℝ) (hB : -log 2 ≤ B)
    (hLogBound_36 : AevalNatDegreeCondition F g (ε / p.natDegree) (B + expSym)) : AevalNatDegreeCondition F G ε (B + (expSym + corollariesInProof_102 e H)) := by
  have hp0 : p ≠ 0 := fun h => by simp [h] at hp1
  have hp' : derivative p ≠ 0 := fun h => by have := derivative_eq_zero.mp h; omega
  have expInProof_149 : 1 ≤ H := by
    obtain ⟨z, hz, hPowEqPolynomial_2⟩ := hp.2 p.natDegree
    have hz0Impl : z ≠ 0 := by
      rintro rfl
      exact hp0 (leadingCoeff_eq_zero.1 (by rw [leadingCoeff, ← hPowEqPolynomial_2]; simp))
    exact_mod_cast (Int.one_le_abs hz0Impl).trans hz
  have hMulNeZeroDistinct_10 : g.comp p ≠ 0 := by rw [hDerivativeIdentity_2]; exact mul_ne_zero hp' hG0Impl
  obtain ⟨N, hN⟩ := hN
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = (e + 1) * H * ((e + 1) * H + 1) ^ e := ⟨_, rfl⟩
  obtain ⟨n, Q, hn0Impl, hNLeAdd, hQ, hNLeQ⟩ := valuationLeOne_82 hMulNeZeroDistinct_10 (hg.comp hp) hMvPolynomialEqZero hN
  rw [← hM] at hNLeAdd
  have hPolynomialConditionIdentity_3 : PolynomialCondition_2 (1 : ℚ[X]) e H := NatDegreeCoeffCondition_2.polynomialCondition ⟨by simp, fun i => ⟨if i = 0 then 1 else 0,
    by split_ifs <;> simp; omega, by simp only [coeff_one]; split_ifs <;> simp_all⟩⟩ expInProof_149
  have hc := fun x : F => aevalMax isCoprime_one_right (hp.polynomialCondition expInProof_149) hPolynomialConditionIdentity_3 F x
  have boundedDegree_138 := hqLeTransLe hp'
    (hp.derivPowerSeries.polynomialCondition (by simpa using Nat.mul_le_mul (hp1.trans hp.1) expInProof_149)) F
  have hK : ((corollariesInProof_102 e H : ℕ) : ℝ) =
      e * (corollariesInProof_54 e (e * H) : ℝ) + e * (corollariesInProof_54 e H : ℝ) + M + 1 := by
    rw [hM]; unfold corollariesInProof_102; push_cast; ring
  have hCastNonnegIdentity_12 : (0 : ℝ) ≤ corollariesInProof_54 e H := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have hR0Impl : 0 ≤ e * (corollariesInProof_54 e H : ℝ) ∧ 0 ≤ e * (corollariesInProof_54 e (e * H) : ℝ) :=
    ⟨mul_nonneg he0 hCastNonnegIdentity_12, mul_nonneg he0 (Nat.cast_nonneg _)⟩
  have differentiableOnEqExp : log 2 < 1 ∧ log (n : ℝ) ≤ M := ⟨by linarith [Real.log_two_lt_d9], by
    linarith [Real.log_le_sub_one_of_pos (x := (n : ℝ)) (by exact_mod_cast hn0Impl),
      (by exact_mod_cast hNLeAdd : (n : ℝ) ≤ M)]⟩
  have hnp : ∀ (F : Type) [Field F] [NumberField F] (x : F) (v : HeightOneSpectrum (𝓞 F)),
      (n : 𝓞 F) ∉ v.asIdeal → v.valuation F x ≤ 1 → v.valuation F (aeval x p) ≤ 1 := by
    intro F _ _ x v _ hx
    obtain ⟨P, hP, -⟩ := castRingHomEqNatDegree hp
    exact hP ▸ valuationLeOne_96 P v hx
  have hNatDegreeIdentity_17 : (G.natDegree : ℝ) ≤ e := by exact_mod_cast hMvPolynomialEqZero.1
  have hNatDegreeIdentity_28 : (g.natDegree : ℝ) ≤ e := by exact_mod_cast hg.1
  have hm0 : (0 : ℝ) < p.natDegree := by exact_mod_cast hp1
  have hnatImpl : g.natDegree * p.natDegree + 1 = p.natDegree + G.natDegree := by
    have h := congrArg natDegree hDerivativeIdentity_2
    rw [natDegree_comp, natDegree_mul hp' hG0Impl, natDegree_derivative] at h
    omega
  set a : ℝ := (g.natDegree : ℝ) - 1 - ε / p.natDegree with mvPowerSeriesSlice
  have hdegImpl : (G.natDegree : ℝ) - 1 - ε = p.natDegree * a := by
    have h := congrArg (Nat.cast (R := ℝ)) hnatImpl
    push_cast at h
    rw [mvPowerSeriesSlice]; field_simp; linarith
  have mulBoundInProof_34 : a ≤ e := by linarith [div_pos hε0 hm0]
  intro x hEvalNeZero
  have htx := valueNonneg_2 x
  have htc := valueNonneg_40 G x
  rw [hK]
  by_cases hx : aeval x (derivative p) = 0
  · have h2 : ((G.natDegree : ℝ) - 1 - ε) * ht x ≤ e * (corollariesInProof_54 e (e * H) : ℝ) :=
      calc ((G.natDegree : ℝ) - 1 - ε) * ht x ≤ G.natDegree * ht x := by nlinarith
        _ ≤ e * (corollariesInProof_54 e (e * H) : ℝ) := mul_le_mul hNatDegreeIdentity_17 (boundedDegree_138    x hx) htx he0
    linarith
  rw [hdegImpl]
  by_cases ha : 0 ≤ a
  · have hgx : aeval (aeval x p) g ≠ 0 := by rw [← aeval_comp, hDerivativeIdentity_2, map_mul]; exact mul_ne_zero hx hEvalNeZero
    have h1 : a * ht (aeval x p) ≤ heightOneSpectrumValuation    g (aeval x p) + (B + expSym) := hLogBound_36 (aeval x p) hgx
    have h2 := hc x
    simp only [map_one, div_one, natDegree_one, Nat.max_zero] at h2
    have h3 : (p.natDegree : ℝ) * ht x - corollariesInProof_54 e H ≤ ht (aeval x p) := by
      linarith [(abs_le.mp h2).1]
    have h4 := aevalLeLog hn0Impl.ne' hQ hnp     hNLeQ x hEvalNeZero
    have h5 : a * (p.natDegree * ht x - corollariesInProof_54 e H) ≤ a * ht (aeval x p) :=
      mul_le_mul_of_nonneg_left h3 ha
    have h6Impl : a * (corollariesInProof_54 e H : ℝ)      ≤ e * corollariesInProof_54 e H :=
      mul_le_mul_of_nonneg_right mulBoundInProof_34 hCastNonnegIdentity_12
    nlinarith
  · have h1 : (p.natDegree : ℝ) * a * ht x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hm0.le (not_le.mp ha).le) htx
    linarith

end Corollaries
