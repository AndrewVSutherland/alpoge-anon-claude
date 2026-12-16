import P.NumberFieldHouses.SlopeTwoReduction.SumMemAsIdeal
import P.NumberFieldHouses.BinaryFormHouses.Arithmetic
import P.NumberFieldHouses.SlopeTwoReduction.FinrankBoundValueNonneg
import P.NumberFieldHouses.SlopeTwoReduction.FinrankFinrankPos
import P.NumberFieldHouses.SlopeTwoReduction.ArithmeticAllDegreesForm2

noncomputable section
namespace Arithmetic.Flat
namespace ArithmeticFlatCondition_5
open NumberField IsDedekindDomain Module MvPolynomial Arithmetic.modularFormCard Arithmetic.AllDegreesForm
open Arithmetic.AllDegreesForm.BinaryForms.DataImpl (logInProof_25)
open scoped nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

theorem uNeIdeal_4 (hB : NumberFieldFractionalIdealCondition) (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    ∃ (u : 𝓞 F) (m : Ideal (𝓞 F)), u ≠ 0 ∧ Ideal.span {u} = I * m ∧
      (∀ w : InfinitePlace F, house (u : F) ≤ 3 * w (u : F)) ∧
      varLocalHeight u ≤ logInProof_25 F + Real.log (Ideal.absNorm I : ℝ) / finrank ℚ F ∧ 0 < Ideal.absNorm m ∧
      Real.log (Ideal.absNorm m : ℝ) ≤ finrank ℚ F * logInProof_25 F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ : 2 ≤ finrankExp F := (Arithmetic.AllDegreesForm.BinaryForms.DataImpl.finrankBoundValueNonneg F).2.1
  have hIdealEqPosOfNeZero_2 : 0 < Ideal.absNorm I := Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
  have hN : (0 : ℝ) < Ideal.absNorm I := Nat.cast_pos.2 hIdealEqPosOfNeZero_2
  have hN1 : (1 : ℝ) ≤ Ideal.absNorm I := Nat.one_le_cast.2 hIdealEqPosOfNeZero_2
  set t : ℝ := (Ideal.absNorm I : ℝ) ^ ((1 : ℝ) / finrank ℚ F) with adicAbvAddLeMax_2
  have ht : 0 < t := Real.rpow_pos_of_pos hN _
  have ht1Impl : 1 ≤ t := Real.one_le_rpow hN1 (by positivity)
  have htd : t ^ finrank ℚ F = Ideal.absNorm I := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, one_div_mul_cancel hd.ne', Real.rpow_one]
  obtain ⟨v, hSupportEqBy_2, hw⟩ := hB F (I : FractionalIdeal (𝓞 F)⁰ F) (fun _ => t)
    (FractionalIdeal.coeIdeal_ne_zero.2 hI) (fun _ => ht) (by
      rw [FractionalIdeal.coeIdeal_absNorm, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, htd]; simp)
  obtain ⟨u, hIntegerIdentity_2, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hSupportEqBy_2
  have hw1 : ∀ w : InfinitePlace F, 1 ≤ w (u : F) := fun w =>
    le_trans (by nlinarith) (hw w).1
  have hu0 : u ≠ 0 := by
    rintro rfl
    have := hw1 (Classical.arbitrary _)
    norm_num at this
  have hupImpl : ∀ w : InfinitePlace F, w (u : F) ≤ 3 * finrankExp F * t := fun w => (hw w).2
  have hB1 : 1 ≤ 3 * finrankExp F * t := by nlinarith
  have hLogIdentity_5 : Real.log (3 * finrankExp F * t) = logInProof_25 F + Real.log (Ideal.absNorm I : ℝ) / finrank ℚ F := by
    rw [Real.log_mul (by positivity) ht.ne', adicAbvAddLeMax_2, Real.log_rpow hN, Arithmetic.AllDegreesForm.BinaryForms.DataImpl.logInProof_25]
    ring
  have hh : house (u : F) ≤ 3 * finrankExp F * t := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun φ => ?_
    have e1 : (canonicalEmbedding F (u : F)) φ = φ (u : F) := by simp
    rw [e1]
    have := hupImpl (InfinitePlace.mk φ)
    rwa [InfinitePlace.apply] at this
  have hspImpl : Ideal.span {u} ≤ I := (Ideal.span_singleton_le_iff_mem _).2 hIntegerIdentity_2
  obtain ⟨m, hm⟩ := Ideal.dvd_iff_le.2 hspImpl
  have hubImpl : Ideal.span {u} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hmb : m ≠ ⊥ := by
    rintro rfl
    exact hubImpl (by rw [hm, Ideal.mul_bot])
  have hMatrixBound_9 : 0 < Ideal.absNorm m := Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
  refine ⟨u, m, hu0, hm, fun w => ?_, hLogIdentity_5 ▸ Arithmetic.AllDegreesForm.BinaryForms.DataImpl.NumberFieldLogCondition_4.logBound_238 u hB1 hupImpl, hMatrixBound_9, ?_⟩
  · have := (hw w).1
    nlinarith
  have hnorm := Arithmetic.AllDegreesForm.BinaryForms.DataImpl.NumberFieldLogCondition_4.idealLeFinrank u hupImpl
  rw [hm, map_mul, Nat.cast_mul, mul_pow, htd] at hnorm
  have hm' : (Ideal.absNorm m : ℝ) ≤ (3 * finrankExp F) ^ finrank ℚ F := by
    rw [mul_comm] at hnorm
    exact le_of_mul_le_mul_right (by linarith) hN
  calc Real.log (Ideal.absNorm m : ℝ) ≤ Real.log ((3 * finrankExp F) ^ finrank ℚ F) :=
        Real.log_le_log (Nat.cast_pos.2 hMatrixBound_9) hm'
    _ = finrank ℚ F * logInProof_25 F := by rw [Real.log_pow, Arithmetic.AllDegreesForm.BinaryForms.DataImpl.logInProof_25]

theorem logIdentity_33 (x : 𝓞 F) (hx : x ≠ 0) :
    Real.log (Ideal.absNorm (Ideal.span {x}) : ℝ) = finrank ℚ F * normFinrank x := by
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]
  exact Arithmetic.AllDegreesForm.BinaryForms.DataImpl.NumberFieldNormFinrankCondition.logEqFinrank x hx

theorem idealStrictBound_2 (x : 𝓞 F) (hx : x ≠ 0) : (0 : ℝ) < Ideal.absNorm (Ideal.span {x}) := by
  refine Nat.cast_pos.2 (Nat.pos_of_ne_zero ?_)
  rw [ne_eq, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
  exact hx

theorem logEqHeightOneSpectrum (S : Finset (HeightOneSpectrum (𝓞 F))) (e : HeightOneSpectrum (𝓞 F) → ℕ) {Δ Θ : 𝓞 F}
    (hΔ : Δ ≠ 0) (hΘ : Θ ≠ 0) :
    Real.log (Ideal.absNorm (Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S, w.asIdeal ^ e w)) : ℝ) =
      finrank ℚ F * normFinrank Δ + (finrank ℚ F * normFinrank Θ + ∑ w ∈ S, (e w : ℝ) * eNNRealLeMetric w) := by
  have hw : ∀ w : HeightOneSpectrum (𝓞 F), (0 : ℝ) < Ideal.absNorm w.asIdeal := fun w =>
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (by rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot))
  have hP : (Ideal.absNorm (∏ w ∈ S, w.asIdeal ^ e w) : ℝ) = ∏ w ∈ S, (Ideal.absNorm w.asIdeal : ℝ) ^ e w := by
    rw [map_prod, Nat.cast_prod]
    exact Finset.prod_congr rfl fun w _ => by rw [map_pow, Nat.cast_pow]
  have hPosOfMulPosRightIdentity : (0 : ℝ) < ∏ w ∈ S, (Ideal.absNorm w.asIdeal : ℝ) ^ e w :=
    Finset.prod_pos fun w _ => pow_pos (hw w) _
  rw [map_mul, map_mul, Nat.cast_mul, Nat.cast_mul, hP,
    Real.log_mul (idealStrictBound_2 Δ hΔ).ne' (mul_pos (idealStrictBound_2 Θ hΘ) hPosOfMulPosRightIdentity).ne',
    Real.log_mul (idealStrictBound_2 Θ hΘ).ne' hPosOfMulPosRightIdentity.ne', logIdentity_33 Δ hΔ, logIdentity_33 Θ hΘ,
    Real.log_prod (fun w _ => (pow_pos (hw w) _).ne')]
  congr 2
  exact Finset.sum_congr rfl fun w _ => by rw [Real.log_pow]; rfl

theorem heightOneSpectrumEqFilter {n k : ℕ} {ι κ Φ Ψ : Type} (c : UniformlyEncardCondition F n k ι κ Φ Ψ) :
    ∃ (e : HeightOneSpectrum (𝓞 F) → ℕ) (S' : Finset (HeightOneSpectrum (𝓞 F))),
      (∀ v, e v = c.up v - valuationIdentity v (aeval c.z (c.Λ (c.fin v)))) ∧ S' = c.S.filter (fun v => 0 < e v) :=
  ⟨_, _, fun _ => rfl, rfl⟩

end ArithmeticFlatCondition_5

open NumberField IsDedekindDomain Module MvPolynomial Arithmetic.modularFormCard Arithmetic.AllDegreesForm
open Arithmetic.AllDegreesForm.BinaryForms.DataImpl (logInProof_25)

open ArithmeticFlatCondition_5 in
theorem arithmeticAllDegreesForm_64 : ArithmeticFlatCondition_5 := by
  intro hB hR F _ _ ι κ Φ Ψ _ n k c Δ Θ hΔ hΘ hθ hdivImpl
  classical
  have hC := Arithmetic.AllDegreesForm.BinaryForms.DataImpl.finrankBoundValueNonneg F
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ : 2 ≤ finrankExp F := hC.2.1
  have hclImpl : 0 ≤ logInProof_25 F := by
    unfold Arithmetic.AllDegreesForm.BinaryForms.DataImpl.logInProof_25; exact Real.log_nonneg (by linarith)
  have hLogNonnegIdentity_2 : 0 ≤ varLocalHeight Δ := Real.log_nonneg (le_max_left _ _)
  have hLe_81 : logInProof_25 F + varLocalHeight Δ ≤ c.θ / 4 := by
    unfold Arithmetic.AllDegreesForm.BinaryForms.DataImpl.logInProof_25; linarith
  have hValuePos_26 : 0 ≤ c.θ := by linarith
  have hΛ : ∀ f, aeval c.z (c.Λ f) ≠ 0 := fun f => (c.lead f).2.1
  have hENNRealGt : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ eNNRealLeMetric v := fun v => Real.log_natCast_nonneg _
  obtain ⟨e, S', he, hS'⟩ := heightOneSpectrumEqFilter c
  have hHSIdentity_2 : S' ⊆ c.S := hS' ▸ Finset.filter_subset _ _
  have hε : ∀ v ∈ S', ∃ ε : 𝓞 F, 1 - ε ∈ v.asIdeal ^ e v ∧ (∀ w ∈ S', w ≠ v → ε ∈ w.asIdeal ^ e w) ∧
      ∀ y ∈ v.asIdeal ^ (multiplicity v.asIdeal (Ideal.span {aeval c.z (c.Λ (c.fin v))}) + e v),
        ε * y ∈ Ideal.span {aeval c.z (c.Λ (c.fin v))} * ∏ w ∈ S', w.asIdeal ^ e w :=
    fun v hvImpl => asIdealMembership_6 S' e hvImpl (hΛ _)
  choose! ε hSubMemPow hε2 hPowEqMinLeRight using hε
  have hP1 : 1 - ∑ v ∈ S', ε v ∈ ∏ w ∈ S', w.asIdeal ^ e w := sumMemAsIdeal S' e ε hSubMemPow hε2
  have hP0 : (∏ w ∈ S', w.asIdeal ^ e w) ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot]
    exact Finset.prod_ne_zero_iff.2 fun w _ => pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact w.ne_bot)
  have hIdealEqBot : ∀ x : 𝓞 F, x ≠ 0 → Ideal.span {x} ≠ ⊥ := fun x hx => by
    rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hI₁ : Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w) ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot] at hP0 ⊢
    refine mul_ne_zero ?_ (mul_ne_zero ?_ hP0)
    · rw [Ideal.zero_eq_bot]; exact hIdealEqBot Δ hΔ
    · rw [Ideal.zero_eq_bot]; exact hIdealEqBot Θ hΘ
  obtain ⟨U, m, hU0Impl, measurableSetInProof_34, hFlat_2, hUSubsetIcc, hm0, _⟩ := uNeIdeal_4 hB _ hI₁
  have hm : m ≠ ⊥ := by
    intro h; rw [h, Ideal.absNorm_bot] at hm0; exact lt_irrefl _ hm0
  have hI₂ : Ideal.span {Δ} ^ 2 * m ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot] at hm ⊢
    refine mul_ne_zero (pow_ne_zero _ ?_) hm
    rw [Ideal.zero_eq_bot]; exact hIdealEqBot Δ hΔ
  obtain ⟨M, m₂, hM0Impl, monicInProof_38, _, hHlist, _, _⟩ := uNeIdeal_4 hB _ hI₂
  have hIdealIdentity_11 : M ∈ Ideal.span {Δ} ^ 2 * m :=
    (Ideal.span_singleton_le_iff_mem _).1 (monicInProof_38 ▸ Ideal.mul_le_left)
  have hUmemImpl : U ∈ Ideal.span {Δ} :=
    (Ideal.span_singleton_le_iff_mem _).1 (measurableSetInProof_34 ▸ (Ideal.mul_le_left.trans Ideal.mul_le_left))
  have hIdealIdentity_44 : Δ ∣ U := Ideal.mem_span_singleton.1 hUmemImpl
  have hIdealIdentity_13 : Δ ∣ M := Ideal.mem_span_singleton.1 ((Ideal.mul_le_left.trans (Ideal.pow_le_self two_ne_zero)) hIdealIdentity_11)
  have hZeroEqBot_2 := logEqHeightOneSpectrum S' e hΔ hΘ
  have hArithmeticIdentity_22 := Arithmetic.AllDegreesForm.BinaryForms.DataImpl.finrankFinrankPos_5 F Δ Δ hΔ hΔ
  have hArithmeticIdentity_33 := Arithmetic.AllDegreesForm.BinaryForms.DataImpl.finrankFinrankPos_5 F Θ Θ hΘ hΘ
  have hLogBound_59 : Real.log (Ideal.absNorm (Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w)) : ℝ) ≤
      finrank ℚ F * normFinrank U := by
    have hsplit : (Ideal.absNorm (Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w) * m) : ℝ) =
        Ideal.absNorm (Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w)) * Ideal.absNorm m := by
      rw [map_mul Ideal.absNorm (Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w)) m, Nat.cast_mul]
    rw [← logIdentity_33 U hU0Impl, measurableSetInProof_34, hsplit,
      Real.log_mul (Nat.cast_pos.2 (Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff]))).ne'
        (Nat.cast_pos.2 hm0).ne']
    linarith [Real.log_natCast_nonneg (Ideal.absNorm m)]
  have hFinrankEqBy_26 : ∑ w ∈ S', (e w : ℝ) * eNNRealLeMetric w ≤ finrank ℚ F * (k ^ 3 * c.θ) := by
    have h1 : ∑ w ∈ S', (e w : ℝ) * eNNRealLeMetric w ≤ ∑ w ∈ c.S, (c.up w : ℝ) * eNNRealLeMetric w := by
      refine (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_right ?_ (hENNRealGt w)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hHSIdentity_2 fun w _ _ => mul_nonneg (Nat.cast_nonneg _) (hENNRealGt w))
      rw [he w]; exact_mod_cast Nat.sub_le _ _
    have h2 : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * |c.V v| :=
      Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
    linarith [c.bounded]
  have hNormFinrankIdentity : normFinrank Δ ≤ varLocalHeight Δ := hArithmeticIdentity_22.2.1
  refine ⟨U, M, hU0Impl, hM0Impl, hIdealIdentity_44, hIdealIdentity_13, ?_, hFlat_2, ?_, ?_, fun x => ?_⟩
  ·
    have h1 : Real.log (Ideal.absNorm (Ideal.span {Δ} ^ 2 * m) : ℝ) ≤ 2 * (finrank ℚ F * varLocalHeight Δ) + finrank ℚ F * logInProof_25 F := by
      rw [map_mul, map_pow, Nat.cast_mul, Nat.cast_pow, Real.log_mul (pow_pos (idealStrictBound_2 Δ hΔ) 2).ne'
        (Nat.cast_pos.2 hm0).ne', Real.log_pow, logIdentity_33 Δ hΔ]
      push_cast
      nlinarith [(by assumption : Real.log (Ideal.absNorm m : ℝ) ≤ finrank ℚ F * logInProof_25 F)]
    have h2 : Real.log (Ideal.absNorm (Ideal.span {Δ} ^ 2 * m) : ℝ) / finrank ℚ F ≤ 2 * varLocalHeight Δ + logInProof_25 F := by
      rw [div_le_iff₀ hd]; linarith
    linarith
  ·
    have h1 : Real.log (Ideal.absNorm (Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w)) : ℝ) /
        finrank ℚ F ≤ varLocalHeight Δ + normFinrank Θ + k ^ 3 * c.θ := by
      rw [div_le_iff₀ hd, hZeroEqBot_2]; nlinarith
    nlinarith
  ·
    have h1 : ∑ v ∈ c.S, ((c.up v : ℝ) - valuationIdentity v (aeval c.z (c.Λ (c.fin v)))) * eNNRealLeMetric v ≤
        ∑ w ∈ S', (e w : ℝ) * eNNRealLeMetric w := by
      rw [hS', Finset.sum_filter_of_ne (fun v _ h => Nat.pos_of_ne_zero fun h0 => h (by rw [h0]; simp))]
      refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right ?_ (hENNRealGt v)
      rw [he v, sub_le_iff_le_add]
      exact_mod_cast le_tsub_add
    nlinarith [hArithmeticIdentity_22.1]
  ·
    have hAevalIdentity_56 : ∀ f, ∃ θ' : 𝓞 F, Θ = aeval c.z (c.Λ f) * θ' := fun f =>
      (Finset.dvd_prod_of_mem (fun g => aeval c.z (c.Λ g)) (Finset.mem_univ f)).trans hdivImpl
    choose θ' hIcoMembership using hAevalIdentity_56
    have hkeyImpl : Ideal.span {Δ * U} = (Ideal.span {Δ} ^ 2 * m) * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w) := by
      rw [← Ideal.span_singleton_mul_span_singleton, measurableSetInProof_34]; ring
    have hmemU : ∀ y ∈ Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w, Δ * U ∣ M * y := fun y hy => by
      rw [← Ideal.mem_span_singleton, hkeyImpl]; exact Ideal.mul_mem_mul hIdealIdentity_11 hy
    have h0 : Δ * U ∣ M * Θ * x * (1 - ∑ v ∈ S', ε v) := by
      have : M * Θ * x * (1 - ∑ v ∈ S', ε v) = M * (Θ * (x * (1 - ∑ v ∈ S', ε v))) := by ring
      rw [this]
      exact hmemU _ (Ideal.mem_span_singleton_mul.2 ⟨_, Ideal.mul_mem_left _ x hP1, rfl⟩)
    obtain ⟨a, ha⟩ := h0
    have hOneBound_30 : ∀ v ∈ S', ∀ ψ ∈ c.use (c.fin v),
        Δ * U ∣ M * θ' (c.fin v) * x * ε v * aeval c.z (c.μ (c.fin v) ψ) := by
      intro v hvImpl ψ hψ
      have hvSImpl : v ∈ c.S := hHSIdentity_2 hvImpl
      have logHeightLeFinrank : 0 < e v := by
        have hv' : v ∈ c.S.filter (fun v => 0 < e v) := hS' ▸ hvImpl
        exact (Finset.mem_filter.1 hv').2
      have hupImpl : valuationIdentity v (aeval c.z (c.Λ (c.fin v))) + e v = c.up v := by
        have := he v; omega
      have valuationEvalSubring : aeval c.z (c.μ (c.fin v) ψ) ∈
          v.asIdeal ^ (multiplicity v.asIdeal (Ideal.span {aeval c.z (c.Λ (c.fin v))}) + e v) := by
        show _ ∈ v.asIdeal ^ (valuationIdentity v (aeval c.z (c.Λ (c.fin v))) + e v)
        rw [hupImpl]; exact c.finite v hvSImpl ψ hψ
      obtain ⟨π, hπ, hSumAlgEquivIdentity⟩ := Ideal.mem_span_singleton_mul.1 (hPowEqMinLeRight v hvImpl _ valuationEvalSubring)
      have : M * θ' (c.fin v) * x * ε v * aeval c.z (c.μ (c.fin v) ψ) = M * (Θ * (x * π)) := by
        rw [hIcoMembership (c.fin v)]; linear_combination (-(M * θ' (c.fin v) * x)) * hSumAlgEquivIdentity
      rw [this]
      exact hmemU _ (Ideal.mem_span_singleton_mul.2 ⟨_, Ideal.mul_mem_left _ x hπ, rfl⟩)
    obtain ⟨B, hB⟩ : ∃ B : Φ → 𝓞 F, B = fun f => ∑ v ∈ S' with c.fin v = f, M * θ' (c.fin v) * x * ε v :=
      ⟨_, rfl⟩
    have hsum : ∑ f, aeval c.z (c.Λ f) * B f = ∑ v ∈ S', M * Θ * x * ε v := by
      calc ∑ f, aeval c.z (c.Λ f) * B f
          = ∑ f, ∑ v ∈ S' with c.fin v = f, aeval c.z (c.Λ (c.fin v)) * (M * θ' (c.fin v) * x * ε v) := by
            refine Finset.sum_congr rfl fun f _ => ?_
            rw [hB, Finset.mul_sum]
            refine Finset.sum_congr rfl fun v hvImpl => ?_
            rw [(Finset.mem_filter.1 hvImpl).2]
        _ = ∑ v ∈ S', aeval c.z (c.Λ (c.fin v)) * (M * θ' (c.fin v) * x * ε v) :=
            Finset.sum_fiberwise_of_maps_to (fun v _ => Finset.mem_univ _) _
        _ = _ := Finset.sum_congr rfl fun v _ => by rw [hIcoMembership (c.fin v)]; ring
    have e1 : M * Θ * x = a * (Δ * U) + ∑ f, aeval c.z (c.Λ f) * B f := by
      rw [hsum, ← Finset.mul_sum]
      linear_combination ha
    have hZeroEqBot : ∀ f, Δ ∣ B f := fun f => by
      rw [hB]; exact Finset.dvd_sum fun v _ => ((hIdealIdentity_13.mul_right _).mul_right _).mul_right _
    have hMulLeB_3 : ∀ f, ∀ ψ ∈ c.use f, Δ * U ∣ B f * aeval c.z (c.μ f ψ) := by
      intro f ψ hψ
      rw [hB]; dsimp only
      rw [Finset.sum_mul]
      refine Finset.dvd_sum fun v hvImpl => ?_
      obtain ⟨hv1, rfl⟩ := Finset.mem_filter.1 hvImpl
      exact hOneBound_30 v hv1 ψ hψ
    have hMulNeMulNeZero_11 : Δ * U ≠ 0 := mul_ne_zero hΔ hU0Impl
    choose cf hcf using fun f => hR F (B f) (Δ * U) hMulNeMulNeZero_11
    refine ⟨Δ * a + ∑ f, cf f * Δ * aeval c.z (c.Λ f), fun f => B f - cf f * (Δ * U), ?_, ?_, fun f => ⟨?_, ?_, ?_⟩⟩
    · have e2 : ∑ f, (B f - cf f * (Δ * U)) * aeval c.z (c.Λ f) =
          ∑ f, aeval c.z (c.Λ f) * B f - (∑ f, cf f * Δ * aeval c.z (c.Λ f)) * U := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun f _ => by ring
      rw [e2, e1]; ring
    · exact dvd_add (dvd_mul_right _ _) (Finset.dvd_sum fun f _ => (dvd_mul_left Δ (cf f)).mul_right _)
    · exact dvd_sub (hZeroEqBot f) ((dvd_mul_right Δ U).mul_left _)
    · have hb1 : 1 ≤ finrankExp F * Real.exp (varLocalHeight Δ + varLocalHeight U) := by
        have hLogIdentity_25 : 0 ≤ varLocalHeight U := Real.log_nonneg (le_max_left _ _)
        have := Real.one_le_exp (add_nonneg hLogNonnegIdentity_2 hLogIdentity_25)
        nlinarith
      have hplImpl : ∀ w : InfinitePlace F, w ((B f - cf f * (Δ * U) : 𝓞 F) : F) ≤
          finrankExp F * Real.exp (varLocalHeight Δ + varLocalHeight U) := by
        intro w
        refine (hcf f w).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
        refine (Arithmetic.AllDegreesForm.BinaryForms.DataImpl.NumberFieldLogCondition_4.expBound_26 w (Δ * U)).trans ?_
        exact Real.exp_le_exp.2 ((Arithmetic.AllDegreesForm.BinaryForms.arithmeticAllDegreesForm_7 F Δ U).1)
      have h1 := Arithmetic.AllDegreesForm.BinaryForms.DataImpl.NumberFieldLogCondition_4.logBound_238 _ hb1 hplImpl
      rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp] at h1
      have h2 : Real.log (finrankExp F) ≤ logInProof_25 F := by
        unfold Arithmetic.AllDegreesForm.BinaryForms.DataImpl.logInProof_25
        exact Real.log_le_log (by linarith) (by linarith)
      linarith
    · intro ψ hψ
      rw [sub_mul]
      exact dvd_sub (hMulLeB_3 f ψ hψ) ((dvd_mul_left (Δ * U) (cf f)).mul_right _)

end Arithmetic.Flat
