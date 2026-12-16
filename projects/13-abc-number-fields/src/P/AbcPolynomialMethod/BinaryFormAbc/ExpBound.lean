import P.NumberFieldHouses.BinaryFormHouses.ArithmeticCondition

noncomputable section
namespace Arithmetic.BinaryForms
open Polynomial NumberField Arithmetic.modularFormCard

private def absoluteValueInProof_5 {K : Type} [Field K] (σ : K →+* ℂ) : AbsoluteValue K ℝ where
  toFun x := ‖σ x‖
  map_mul' x y := by simp
  nonneg' x := norm_nonneg _
  eq_zero' x := by simp
  add_le' x y := by simpa using norm_add_le (σ x) (σ y)

private theorem abvLeX {K : Type} [Field K] (abv : AbsoluteValue K ℝ) (f g : K[X])
    (m n : ℕ)
    {x : ℝ} (hx : 0 ≤ x) (hf : ∀ k, abv (f.coeff k) ≤ x) (hg : ∀ k, abv (g.coeff k) ≤ x)
    (i j : Fin (m + n)) :
    abv (sylvester f g m n i j) ≤ x := by
  refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) j <;>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right] <;>
    split_ifs <;> simp [hf, hg, hx]

private theorem houseLeB {K : Type} [Field K] [NumberField K] (α : K) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ σ : K →+* ℂ, ‖σ α‖ ≤ r) : house α ≤ r :=
  (pi_norm_le_iff_of_nonneg hr).2 fun σ => h σ

private theorem factorialLeExp_2 (q : ℕ) (B' : ℝ) (hq : 1 ≤ q) (hB : 0 ≤ B') :
    ((q + (q - 1)).factorial : ℝ) * (q * Real.exp B') ^ (q + (q - 1)) ≤
      Real.exp (8 * q ^ 2 * (B' + 1)) := by
  set N := q + (q - 1)
  have hN2 : (N : ℝ) ≤ 2 * q := by
    have : N ≤ 2 * q := by omega
    exact_mod_cast this
  have hMulLeM : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hfac : (N.factorial : ℝ) ≤ (2 * q : ℝ) ^ N := by
    calc (N.factorial : ℝ) ≤ ((N ^ N : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_le_pow N
      _ = (N : ℝ) ^ N := by push_cast; ring
      _ ≤ (2 * q : ℝ) ^ N := by gcongr
  have hMulEqValuation : (2 * q : ℝ) ≤ Real.exp (2 * q) := by linarith [Real.add_one_le_exp (2 * q : ℝ)]
  have hq' : (q : ℝ) ≤ Real.exp q := by linarith [Real.add_one_le_exp (q : ℝ)]
  calc ((N.factorial : ℕ) : ℝ) * (q * Real.exp B') ^ N
      ≤ (2 * q : ℝ) ^ N * (q * Real.exp B') ^ N := by gcongr
    _ = (2 * q * q * Real.exp B') ^ N := by rw [← mul_pow]; ring
    _ ≤ (Real.exp (2 * q) * Real.exp q * Real.exp B') ^ N := by gcongr
    _ = Real.exp (N * (3 * q + B')) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (8 * q ^ 2 * (B' + 1)) := by
        apply Real.exp_le_exp.2
        have h3 : 0 ≤ 3 * (q : ℝ) + B' := by positivity
        calc (N : ℝ) * (3 * q + B') ≤ 2 * q * (3 * q + B') := by gcongr
          _ ≤ 8 * q ^ 2 * (B' + 1) := by
            nlinarith [mul_nonneg (mul_nonneg hB (by positivity : (0 : ℝ) ≤ q))
                (by linarith : (0 : ℝ) ≤ 4 * q - 1)]

theorem hcoefAlgebraMap : NumberFieldPolynomialCondition_4 := by
  intro F _ _ q f B' hq hdegImpl hsep hB hcoefImpl
  set φ := algebraMap (𝓞 F) F
  have hφ : Function.Injective φ := RingOfIntegers.coe_injective
  set submoduleZMod_2 := f.map φ with hFMemIntermediateField
  have hNatDegreeIdentity_3 : submoduleZMod_2.natDegree = q := by rw [hFMemIntermediateField, natDegree_map_eq_of_injective hφ, hdegImpl]
  have hDerivativeEqNatDegreeDerivative : (derivative submoduleZMod_2).natDegree = q - 1 := by rw [natDegree_derivative, hNatDegreeIdentity_3]
  obtain ⟨u, w, -, -, hidImpl⟩ := exists_mul_add_mul_eq_C_resultant (m := q) (n := q - 1) f
      (derivative f)
    hdegImpl.le ((natDegree_derivative_le f).trans (by rw [hdegImpl])) (Or.inl (by omega))
  have hmapImpl : φ (resultant f (derivative f) q (q - 1)) =
      resultant submoduleZMod_2 (derivative submoduleZMod_2) q (q - 1) := by
    rw [hFMemIntermediateField, derivative_map, resultant_map_map]
  refine ⟨resultant f (derivative f) q (q - 1), u, w, ?_, ?_, ?_⟩
  · intro h0
    have hNeInProof := resultant_ne_zero submoduleZMod_2 (derivative submoduleZMod_2) hsep
    rw [hNatDegreeIdentity_3, hDerivativeEqNatDegreeDerivative, ← hmapImpl, h0, map_zero] at hNeInProof
    exact hNeInProof rfl
  · rw [← hidImpl]; ring
  ·
    have hc : ∀ k, house (φ (f.coeff k)) ≤ Real.exp B' := by
      intro k
      have h1 := hcoefImpl k
      rw [varLocalHeight, Real.log_le_iff_le_exp (by positivity)] at h1
      exact (le_max_right _ _).trans h1
    set x : ℝ := q * Real.exp B' with hx
    have hMulLeM : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hx1 : 1 ≤ x := one_le_mul_of_one_le_of_one_le hMulLeM (Real.one_le_exp hB)
    have hcf : ∀ k, house (submoduleZMod_2.coeff k) ≤ x := by
      intro k
      rw [hFMemIntermediateField, coeff_map]
      calc house (φ (f.coeff k)) ≤ 1 * Real.exp B' := by rw [one_mul]; exact hc k
        _ ≤ x := mul_le_mul_of_nonneg_right hMulLeM (Real.exp_pos _).le
    have hcd : ∀ k, house ((derivative submoduleZMod_2).coeff k) ≤ x := by
      intro k
      rw [coeff_derivative]
      by_cases hk : k + 1 ≤ q
      · have hcast : ((k : F) + 1) = ((k + 1 : ℕ) : F) := by push_cast; ring
        rw [hcast, mul_comm, house_nat_mul]
        have hk' : ((k + 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast hk
        calc ((k + 1 : ℕ) : ℝ) * house (submoduleZMod_2.coeff (k + 1)) ≤ q * Real.exp B' :=
              mul_le_mul hk' (by rw [hFMemIntermediateField, coeff_map]; exact hc (k + 1)) (house_nonneg _)
                  (by positivity)
          _ = x := rfl
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
        simp only [house, map_zero, norm_zero]
        linarith
    have logMax_18 : house (φ (resultant f (derivative f) q (q - 1))) ≤
        ((q + (q - 1)).factorial : ℝ) * x ^ (q + (q - 1)) := by
      rw [hmapImpl]
      refine houseLeB _ (by positivity) fun σ => ?_
      have hdetImpl := Matrix.det_le (abv := absoluteValueInProof_5 σ)
          (A := sylvester submoduleZMod_2 (derivative submoduleZMod_2) q (q - 1)) (x := x)
        (abvLeX _ _ _ _ _ (by positivity)
          (fun k => (norm_embedding_le_house _ σ).trans (hcf k))
          (fun k => (norm_embedding_le_house _ σ).trans (hcd k)))
      simpa [absoluteValueInProof_5, resultant, nsmul_eq_mul] using hdetImpl
    have hpos : 0 < max 1 (house (φ (resultant f (derivative f) q (q - 1)))) := by positivity
    show Real.log (max 1 (house (φ _))) ≤ _
    rw [Real.log_le_iff_le_exp hpos]
    refine max_le ?_ ?_
    · exact Real.one_le_exp (by positivity)
    · exact logMax_18.trans (factorialLeExp_2 q B' hq hB)

end Arithmetic.BinaryForms

end

noncomputable section
namespace Arithmetic.BinaryForms
open MvPolynomial NumberField Arithmetic.modularFormCard

namespace NumberFieldMvPolynomialCondition_17
variable {F : Type} [Field F]

theorem rangeCoeffEqSupport (G : MvPolynomial (Fin 2) (𝓞 F)) (x y : 𝓞 F) :
    ((rangeCoeff G x y : 𝓞 F) : F) =
      ∑ m ∈ G.support, (G.coeff m : F) * ((x : F) ^ m 0 * (y : F) ^ m 1) := by
  rw [rangeCoeff, eval_eq']
  simp [Fin.prod_univ_two]

theorem addEqQ_2 {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) {m : Fin 2 →₀ ℕ} (hm : m ∈ G.support) : m 0 + m 1 = q := by
  have h := hG.degree_eq_sum_deg_support hm
  rw [Finset.sum_subset (Finset.subset_univ _)
    (fun i _ hi => Finsupp.notMem_support_iff.mp hi)] at h
  simpa [Fin.sum_univ_two] using h.symm

theorem supportLeTotalDegree {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) : G.support.card ≤ q + 1 := by
  have h := Finset.card_le_card_of_injOn (fun m : Fin 2 →₀ ℕ => m 1) (t := Finset.range (q + 1))
    (fun m hm => by
      have := addEqQ_2 hG hm
      simp only [Finset.coe_range, Set.mem_Iio]
      omega)
    (fun m hm m' hm' hmm => by
      have h1 := addEqQ_2 hG hm
      have h2 := addEqQ_2 hG hm'
      simp only at hmm
      ext i
      fin_cases i <;> simp <;> omega)
  simpa using h

variable [NumberField F]

theorem houseLeExp_2 {c : 𝓞 F} {B : ℝ} (h : varLocalHeight c ≤ B) : house (c : F) ≤ Real.exp B := by
  rw [varLocalHeight, Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))] at h
  exact le_trans (le_max_right _ _) h

theorem houseLeExp_7 {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)} {B : ℝ} (x y : 𝓞 F)
    (hG : G.IsHomogeneous q) (hB : ∀ i, varLocalHeight (G.coeff i) ≤ B) :
    house ((rangeCoeff G x y : 𝓞 F) : F) ≤
      (q + 1) * (Real.exp B * max 1 (max (house (x : F)) (house (y : F))) ^ q) := by
  set M := max 1 (max (house (x : F)) (house (y : F)))
  have hAevalEqRange : house (x : F) ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have toExtInProof_19 : house (y : F) ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have htermImpl : ∀ m ∈ G.support,
      house ((G.coeff m : F) * ((x : F) ^ m 0 * (y : F) ^ m 1)) ≤ Real.exp B * M ^ q := by
    intro m hm
    rw [← NumberFieldMvPolynomialCondition_17.addEqQ_2 hG hm, pow_add]
    refine le_trans (house_mul_le _ _) (mul_le_mul (houseLeExp_2 (hB m)) ?_
      (house_nonneg _) (Real.exp_pos B).le)
    refine le_trans (house_mul_le _ _) (mul_le_mul ?_ ?_ (house_nonneg _) (by positivity))
    · exact le_trans (house_pow _ _).le (pow_le_pow_left₀ (house_nonneg _) hAevalEqRange _)
    · exact le_trans (house_pow _ _).le (pow_le_pow_left₀ (house_nonneg _) toExtInProof_19 _)
  rw [rangeCoeffEqSupport]
  refine le_trans (house_sum_le_sum_house _ _) (le_trans (Finset.sum_le_card_nsmul _ _ _ htermImpl) ?_)
  rw [nsmul_eq_mul]
  gcongr
  exact_mod_cast supportLeTotalDegree hG

theorem logLeMax_3 (x y : 𝓞 F) :
    Real.log (max 1 (max (house (x : F)) (house (y : F)))) ≤ max (varLocalHeight x) (varLocalHeight y) := by
  rcases le_total (house (x : F)) (house (y : F)) with h | h
  · rw [max_eq_right h]
    exact le_max_right _ _
  · rw [max_eq_left h]
    exact le_max_left _ _

end NumberFieldMvPolynomialCondition_17

open NumberFieldMvPolynomialCondition_17 in
theorem maxHouse_2 : NumberFieldMvPolynomialCondition_17 := by
  intro F _ _ q G B x y hG hB0 hB
  set M := max 1 (max (house (x : F)) (house (y : F)))
  have hM : 1 ≤ M := le_max_left _ _
  have hq : (1 : ℝ) ≤ q + 1 := by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
  have hbig : 1 ≤ (q + 1) * (Real.exp B * M ^ q) :=
    one_le_mul_of_one_le_of_one_le hq
      (one_le_mul_of_one_le_of_one_le (Real.one_le_exp hB0) (one_le_pow₀ hM))
  have hle : max 1 (house ((rangeCoeff G x y : 𝓞 F) : F)) ≤ (q + 1) * (Real.exp B * M ^ q) :=
    max_le hbig (houseLeExp_7 x y hG hB)
  have differentiableOnEqExp := Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hle
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_pow] at differentiableOnEqExp
  have hMStrictBound : (q : ℝ) * Real.log M ≤ q * max (varLocalHeight x) (varLocalHeight y) :=
    mul_le_mul_of_nonneg_left (logLeMax_3 x y) (Nat.cast_nonneg q)
  have hvImpl : varLocalHeight (rangeCoeff G x y) = Real.log (max 1 (house ((rangeCoeff G x y : 𝓞 F) : F))) := rfl
  linarith
end Arithmetic.BinaryForms

end

noncomputable section
namespace Arithmetic.BinaryForms
open NumberField Module IsDedekindDomain Arithmetic.F

namespace NumberFieldMvPolynomialCondition_23
variable {F : Type} [Field F] [NumberField F]

def expBound (v : HeightOneSpectrum (𝓞 F)) : ℝ := Real.log (Ideal.absNorm v.asIdeal : ℝ)

theorem logNonneg_5 (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ expBound v := Real.log_natCast_nonneg _

theorem vMemT {y : 𝓞 F} (hy : y ≠ 0) :
    ∃ T : Finset (HeightOneSpectrum (𝓞 F)), ∀ v, y ∈ v.asIdeal → v ∈ T := by
  have h : (Ideal.span {y} : Ideal (𝓞 F)) ≠ 0 := mt Ideal.span_singleton_eq_bot.1 hy
  exact ⟨(Ideal.finite_factors h).toFinset, fun v hvImpl =>
    (Set.Finite.mem_toFinset _).2 (Ideal.dvd_span_singleton.2 hvImpl)⟩

open Classical in
theorem idealLeAsIdeal_2 {y : 𝓞 F} {T : Finset (HeightOneSpectrum (𝓞 F))}
    (h : ∀ v, y ∈ v.asIdeal → v ∈ T) :
    uniqueFactorizationMonoidInProof (Ideal.span {y}) ≤ ∑ v ∈ T, if y ∈ v.asIdeal then expBound v else 0 := by
  have e : ∑ v ∈ T.filter (fun v => y ∈ v.asIdeal), expBound v =
      ∑ P ∈ (T.filter fun v => y ∈ v.asIdeal).image (fun v => v.asIdeal),
          Real.log (Ideal.absNorm P : ℝ) := by
    rw [Finset.sum_image fun v _ w _ e => HeightOneSpectrum.ext e]
    rfl
  rw [← Finset.sum_filter, e, uniqueFactorizationMonoidInProof]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun P hP => ?_) fun P _ _ =>
      Real.log_natCast_nonneg _
  rw [Multiset.mem_toFinset] at hP
  have hp := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
  have hy : y ∈ P := Ideal.dvd_span_singleton.1
      (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP)
  exact Finset.mem_image.2 ⟨⟨P, Ideal.isPrime_of_prime hp, hp.ne_zero⟩,
      Finset.mem_filter.2 ⟨h _ hy, hy⟩, rfl⟩

open Classical in
theorem expBoundLeLog {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) (T : Finset (HeightOneSpectrum (𝓞 F)))
    {P : HeightOneSpectrum (𝓞 F) → Prop} (h : ∀ v, P v → I ≤ v.asIdeal) :
    ∑ v ∈ T, (if P v then expBound v else 0) ≤ Real.log (Ideal.absNorm I : ℝ) := by
  have h0 : ∀ {J : Ideal (𝓞 F)}, J ≠ ⊥ → Ideal.absNorm J ≠ 0 :=
      fun hJImpl => mt Ideal.absNorm_eq_zero_iff.1 hJImpl
  have h1 : ∏ v ∈ T.filter P, v.asIdeal ∣ I :=
    Finset.prod_dvd_of_coprime (fun v _ w _ ne => Ideal.isCoprime_iff_sup_eq.2
      (Ideal.IsMaximal.coprime_of_ne v.isMaximal w.isMaximal fun e => ne (HeightOneSpectrum.ext e)))
      fun v hvImpl => Ideal.dvd_iff_le.2 (h v (Finset.mem_filter.1 hvImpl).2)
  have h2 := Nat.le_of_dvd (Nat.pos_of_ne_zero (h0 hI)) (map_dvd Ideal.absNorm h1)
  rw [map_prod] at h2
  have h3 : ∀ v ∈ T.filter P, (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := fun v _ =>
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (h0 v.ne_bot))
  have h4 : ∑ v ∈ T.filter P, expBound v =
      Real.log (∏ v ∈ T.filter P, (Ideal.absNorm v.asIdeal : ℝ)) := by
    rw [Real.log_prod]
    · rfl
    · exact fun v hvImpl => (h3 v hvImpl).ne'
  rw [← Finset.sum_filter, h4]
  exact Real.log_le_log (Finset.prod_pos h3) (by exact_mod_cast h2)

theorem rangeCoeffMemAsIdeal (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (x y : 𝓞 F)
    (v : HeightOneSpectrum (𝓞 F))
    (h : v.intValuation (rangeCoeff G x y) < max (v.intValuation x) (v.intValuation y) ^ q) :
    rangeCoeff G x y ∈ v.asIdeal := by
  refine (v.intValuation_lt_one_iff_mem _).1 (h.trans_le (pow_le_one₀ zero_le ?_))
  exact max_le (v.intValuation_le_one x) (v.intValuation_le_one y)

theorem idealLeAsIdeal (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (x y : 𝓞 F)
    (v : HeightOneSpectrum (𝓞 F))
    (hvImpl : rangeCoeff G x y ∈ v.asIdeal)
    (h : ¬ v.intValuation (rangeCoeff G x y) < max (v.intValuation x) (v.intValuation y) ^ q) :
    Ideal.span {x, y} ≤ v.asIdeal := by
  have h1 := (v.intValuation_lt_one_iff_mem _).2 hvImpl
  have hm : max (v.intValuation x) (v.intValuation y) < 1 := by
    refine lt_of_le_of_ne (max_le (v.intValuation_le_one x) (v.intValuation_le_one y)) fun e => h ?_
    rw [e, one_pow]
    exact h1
  rw [Ideal.span_le]
  rintro _ (rfl | rfl)
  exacts [(v.intValuation_lt_one_iff_mem _).1 ((le_max_left _ _).trans_lt hm),
    (v.intValuation_lt_one_iff_mem _).1 ((le_max_right _ _).trans_lt hm)]

open Classical in
theorem finrankEqIntValuation (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (x y : 𝓞 F)
    {T : Finset (HeightOneSpectrum (𝓞 F))}
    (hT : ∀ v, v.intValuation (rangeCoeff G x y) < max (v.intValuation x) (v.intValuation y) ^ q →
        v ∈ T) :
    finrank ℚ F * heightOneSpectrumIntValuation q G x y = ∑ v ∈ T,
      if v.intValuation (rangeCoeff G x y) < max (v.intValuation x)
          (v.intValuation y) ^ q then expBound v else 0 := by
  have hd : (finrank ℚ F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  rw [heightOneSpectrumIntValuation, mul_div_cancel₀ _ hd, finsum_congr fun v => finsum_eq_if]
  refine finsum_eq_sum_of_support_subset _ fun v hvImpl => hT v ?_
  by_contra hb
  exact hvImpl (ite_eq_right hb)

end NumberFieldMvPolynomialCondition_23
open NumberFieldMvPolynomialCondition_23

theorem idealSpan_10 : NumberFieldMvPolynomialCondition_23 := by
  classical
  intro F _ _ q G x y hy h0
  obtain ⟨T, hT⟩ := vMemT h0
  have hJImpl : (Ideal.span {x, y} : Ideal (𝓞 F)) ≠ ⊥ := fun h => hy (Ideal.span_eq_bot.1 h y (by simp))
  have h1 := idealLeAsIdeal_2 hT
  have h2 := expBoundLeLog hJImpl T (P := fun v => Ideal.span {x, y} ≤ v.asIdeal) fun _ h => h
  rw [finrankEqIntValuation q G x y fun v h => hT v (rangeCoeffMemAsIdeal q G x y v h)]
  refine h1.trans (le_trans ?_ (add_le_add le_rfl h2))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  have w := logNonneg_5 v
  by_cases hvImpl : rangeCoeff G x y ∈ v.asIdeal
  · rw [ite_eq_left hvImpl]
    by_cases hp : v.intValuation (rangeCoeff G x y) < max (v.intValuation x) (v.intValuation y) ^ q
    · rw [ite_eq_left hp]
      split_ifs <;> linarith
    · rw [ite_eq_right hp, ite_eq_left (idealLeAsIdeal q G x y v hvImpl hp)]
      linarith
  · rw [ite_eq_right hvImpl]
    split_ifs <;> linarith

end Arithmetic.BinaryForms

end

noncomputable section
namespace Arithmetic.BinaryForms
open MvPolynomial NumberField IsDedekindDomain

namespace NumberFieldMvPolynomialCondition_19

theorem rangeCoeffIdentity_11 {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q)
    (c x y : R) : rangeCoeff G (c * x) (c * y) = c ^ q * rangeCoeff G x y := by
  have hptImpl : (![c * x, c * y] : Fin 2 → R) = fun i => c * ![x, y] i := by
    ext i; fin_cases i <;> rfl
  unfold rangeCoeff
  rw [hptImpl, eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegImpl : ∑ i ∈ d.support, d i = q := by
    have := hG (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdegImpl]
  ring

theorem intValuationIff {F : Type} [Field F] [NumberField F] {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)}
    (hG : G.IsHomogeneous q) {a b a₁ μ : 𝓞 F} (hb : b ≠ 0) (hμ : μ ≠ 0) (h : a₁ * b = μ * a)
    (v : HeightOneSpectrum (𝓞 F)) :
    v.intValuation (rangeCoeff G a₁ μ) < max (v.intValuation a₁) (v.intValuation μ) ^ q ↔
      v.intValuation (rangeCoeff G a b) < max (v.intValuation a) (v.intValuation b) ^ q := by
  have hvalImpl : b ^ q * rangeCoeff G a₁ μ = μ ^ q * rangeCoeff G a b := by
    rw [← rangeCoeffIdentity_11 hG, ← rangeCoeffIdentity_11 hG, mul_comm b a₁, h, mul_comm b μ]
  have e1 : v.intValuation b ^ q * v.intValuation (rangeCoeff G a₁ μ) =
      v.intValuation μ ^ q * v.intValuation (rangeCoeff G a b) := by
    simpa only [map_mul, map_pow] using congrArg v.intValuation hvalImpl
  have e2 : v.intValuation b * max (v.intValuation a₁) (v.intValuation μ) =
      v.intValuation μ * max (v.intValuation a) (v.intValuation b) := by
    rw [← max_mul_mul_left, ← max_mul_mul_left, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
        mul_comm b a₁, h,
      mul_comm b μ]
  have pb : 0 < v.intValuation b ^ q := zero_lt_iff.mpr
      (pow_ne_zero _ (v.intValuation_ne_zero _ hb))
  have hIntValuationEqZeroLtIff : 0 < v.intValuation μ ^ q := zero_lt_iff.mpr
      (pow_ne_zero _ (v.intValuation_ne_zero _ hμ))
  rw [← mul_lt_mul_iff_right₀ pb, e1, ← mul_pow, e2, mul_pow, mul_lt_mul_iff_right₀ hIntValuationEqZeroLtIff]

end NumberFieldMvPolynomialCondition_19

theorem unfoldFinsumCongr : NumberFieldMvPolynomialCondition_19 := by
  intro F _ _ q G a b a₁ μ hG hb hμ h
  unfold heightOneSpectrumIntValuation
  congr 1
  refine finsum_congr fun v => ?_
  rw [propext (NumberFieldMvPolynomialCondition_19.intValuationIff hG hb hμ h v)]

end Arithmetic.BinaryForms

end

noncomputable section
namespace Arithmetic.BinaryForms
open MvPolynomial NumberField IsDedekindDomain

namespace ArithmeticCondition_166

variable {F : Type} [Field F] [NumberField F]

theorem intValuationLeMax (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) (x y : 𝓞 F) :
    v.intValuation (x + j * y) ≤ max (v.intValuation x) (v.intValuation y) := by
  refine (Valuation.map_add _ _ _).trans (max_le_max le_rfl ?_)
  rw [map_mul]
  exact mul_le_of_le_one_left' (v.intValuation_le_one _)

theorem maxIdentity_37 (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) (x y : 𝓞 F) :
    max (v.intValuation (x + j * y)) (v.intValuation y) =
        max (v.intValuation x) (v.intValuation y) := by
  refine le_antisymm (max_le (intValuationLeMax v j x y) (le_max_right _ _))
      (max_le ?_ (le_max_right _ _))
  have h := intValuationLeMax v j (x + j * y) (-y)
  rw [Valuation.map_neg] at h
  simpa using h

end ArithmeticCondition_166

open ArithmeticCondition_166 in
theorem unfoldMaxIdentity : ArithmeticCondition_166 := by
  intro hS F _ _ q G j x y
  have hvalImpl := (hS (𝓞 F) (j : 𝓞 F) G).2.1 x y
  unfold heightOneSpectrumIntValuation
  simp only [hvalImpl, maxIdentity_37]

end Arithmetic.BinaryForms

end
