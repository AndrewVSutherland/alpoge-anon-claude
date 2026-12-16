import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ExplicitFormulaBounds.IsGreatestIsSquare
import P.ClassFieldTheory.ExplicitFormulaBounds.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.ExplicitFormulaBounds.DiscrAbsDiscrGtTwo
import P.ClassFieldTheory.ExplicitFormulaBounds.HeightOneSpectrum
import P.ClassFieldTheory.ExplicitFormulaBounds.HeightOneSpectrum2
import P.ClassFieldTheory.ExplicitFormulaBounds.InjOnIntermediateField
import P.ClassFieldTheory.ExplicitFormulaBounds.WIdentity
import P.ClassFieldTheory.ExplicitFormulaBounds.AsIdealDvdDifferentIdeal
import P.ClassFieldTheory.IdealLSeries.LogBound

namespace DeductionImpl

open NumberField IsDedekindDomain IicPrimeCardCondition

noncomputable section

private theorem heightOneSpectrumBound_6 (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (x : ℝ) :
    {v ∈ S | (Ideal.absNorm v.asIdeal : ℝ) ≤ x}.Finite := by
  apply (InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumBound (K := F) ⌊x⌋₊).subset
  intro v hvImpl
  exact Nat.le_floor hvImpl.2

private theorem heightOneSpectrumDvdDifferentIdeal_2 (F : Type) [Field F] [NumberField F] :
    {w : HeightOneSpectrum (𝓞 F) | w.asIdeal ∣ differentIdeal ℤ (𝓞 F)}.Finite :=
  Ideal.finite_factors (differentIdeal_ne_bot)

private theorem hcEqDivIff {C T n z U A c B1Impl B2Impl StarIdentityConstantCoeffCondition : ℝ} (hC : 0 ≤ C) (hn : 0 < n) (hz : 0 < z)
    (hc : c * z = U * n) (habs : |A - StarIdentityConstantCoeffCondition / n| ≤ C * T / n) (hSuppLogBound : U ≤ A)
    (hAU : A ≤ U + B1Impl + B2Impl) (hB1 : n * B1Impl ≤ 2 * T) (hB2 : n * B2Impl ≤ 2 * T) :
    |c - 1 / z * StarIdentityConstantCoeffCondition| ≤ (C + 4) * (1 / z) * T := by
  have hc' : c = U * n / z := by rw [eq_div_iff hz.ne']; linarith
  have hsplit : c - 1 / z * StarIdentityConstantCoeffCondition = (n / z) * (U - StarIdentityConstantCoeffCondition / n) := by rw [hc']; field_simp
  have hdiff : |U - A| ≤ B1Impl + B2Impl := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  have hkeyImpl : |U - StarIdentityConstantCoeffCondition / n| ≤ C * T / n + (B1Impl + B2Impl) := by
    calc |U - StarIdentityConstantCoeffCondition / n| ≤ |U - A| + |A - StarIdentityConstantCoeffCondition / n| := abs_sub_le _ _ _
      _ ≤ (B1Impl + B2Impl) + C * T / n := add_le_add hdiff habs
      _ = C * T / n + (B1Impl + B2Impl) := by ring
  rw [hsplit, abs_mul, abs_of_nonneg (by positivity)]
  calc n / z * |U - StarIdentityConstantCoeffCondition / n| ≤ (n / z) * (C * T / n + (B1Impl + B2Impl)) := by gcongr
    _ = (C * T + (n * B1Impl + n * B2Impl)) / z := by field_simp
    _ ≤ (C * T + (2 * T + 2 * T)) / z := by gcongr
    _ = (C + 4) * (1 / z) * T := by field_simp; ring

private theorem mulBoundInProof_394 {n B1Impl oneLeMulOfOneLeOfOneLe_2 mvPolynomialBound_2 N T : ℝ} (hB1 : B1Impl ≤ oneLeMulOfOneLeOfOneLe_2 * mvPolynomialBound_2) (hN : N = oneLeMulOfOneLeOfOneLe_2 * n)
    (hn : 0 ≤ n) (hsx : 0 ≤ mvPolynomialBound_2) (hNBound_4 : 0 ≤ N) (hT2Impl : mvPolynomialBound_2 * N * 0.69 ≤ T) :
    n * B1Impl ≤ 2 * T := by
  have h1 : n * B1Impl ≤ mvPolynomialBound_2 * N := by rw [hN]; nlinarith
  have h2 : 0 ≤ mvPolynomialBound_2 * N := mul_nonneg hsx hNBound_4
  nlinarith

private theorem mulBoundInProof_327 {n B2Impl lE ℓ mvPolynomialBound_2 T logLeNatAbs : ℝ} (hB2 : B2Impl * logLeNatAbs ≤ lE) (hdisc : n * lE ≤ ℓ)
    (hn : 0 ≤ n) (hValueNonneg_130 : 0 ≤ B2Impl) (hlg : 0.69 < logLeNatAbs) (coefficientNormInProof : mvPolynomialBound_2 * ℓ ≤ T) (hsx : 1 ≤ mvPolynomialBound_2)
    (hℓ : 0 ≤ ℓ) : n * B2Impl ≤ 2 * T := by
  have h1 : n * B2Impl * logLeNatAbs ≤ ℓ := by nlinarith
  have h2 : n * B2Impl * 0.69 ≤ ℓ := by nlinarith [mul_nonneg hn hValueNonneg_130]
  nlinarith

theorem orderOfCard_2 {C : ℝ} (hC : 0 ≤ C) (h : NumberFieldIsGaloisCondition_27 C) :
    NumberFieldIsGaloisCondition_18 (C + 4) := by
  intro K L _ _ _ _ _ _ σ x hx
  have hab := h (intermediateFieldInProof_37 σ) L (mulIdentity_459 σ) (galIntermediateField σ) x hx
  set E := intermediateFieldInProof_37 σ with hE
  set n : ℕ := orderOf σ with hn
  set z : ℕ := Nat.card (Subgroup.centralizer ({σ} : Set Gal(L/K))) with hz
  set U : ℕ := (heightOneSpectrum_20 σ x).ncard with hU
  set S2Impl : Set (HeightOneSpectrum (𝓞 E)) :=
    {w ∈ heightOneSpectrum_4 (galIntermediateField σ) | (Ideal.absNorm w.asIdeal : ℝ) ≤ x} with hS2
  set heightOneSpectrum_39 : Set (HeightOneSpectrum (𝓞 E)) :=
    {w | (Ideal.absNorm w.asIdeal : ℝ) ≤ x ∧ ¬ (Ideal.absNorm w.asIdeal).Prime} with idealAbsNorm_18
  set heightOneSpectrum_40 : Set (HeightOneSpectrum (𝓞 E)) :=
    {w | w.asIdeal ∣ differentIdeal ℤ (𝓞 E)} with asIdealDifferentIdeal
  have hA : idealAbsNorm_3 (heightOneSpectrum_4 (galIntermediateField σ)) x = S2Impl.ncard := rfl
  have hUn : U * n = z * idealAbsNorm_3 (heightOneSpectrum_4 σ) x := ncardEqCard σ x
  have hnpos : 0 < n := orderOf_pos σ
  have hzpos : 0 < z := Nat.card_pos
  have hNcardInProof_3 : S2Impl.Finite := heightOneSpectrumBound_6 _ _ x
  have hSuppLogBound : U ≤ S2Impl.ncard := by
    rw [hU, ← (injOnIntermediateField σ x).ncard_image]
    apply Set.ncard_le_ncard _ hNcardInProof_3
    rintro _ ⟨Q, hQ, rfl⟩
    exact mapsToBound σ x hQ
  have hAU : S2Impl.ncard ≤ U + heightOneSpectrum_39.ncard + heightOneSpectrum_40.ncard := by
    have hsub : S2Impl ⊆ (heightOneSpectrum_16 E '' heightOneSpectrum_20 σ x ∪ heightOneSpectrum_39) ∪ heightOneSpectrum_40 := by
      rintro w ⟨hw, hwx⟩
      by_cases hp : (Ideal.absNorm w.asIdeal).Prime
      · by_cases hd : w.asIdeal ∣ differentIdeal ℤ (𝓞 E)
        · exact Or.inr hd
        · obtain ⟨Q, hQ, hAevalEqZero_2⟩ := wIdentity_20 w hw hp hd
          exact Or.inl (Or.inl ⟨Q, ⟨hQ.1, hQ.2.1, hQ.2.2.trans hwx⟩, hAevalEqZero_2⟩)
      · exact Or.inl (Or.inr ⟨hwx, hp⟩)
    have hfin : ((heightOneSpectrum_16 E '' heightOneSpectrum_20 σ x ∪ heightOneSpectrum_39) ∪ heightOneSpectrum_40).Finite :=
      (((biUnionSubset σ x).image _).union
        ((heightOneSpectrumBound_6 E Set.univ x).subset (fun w hw => ⟨trivial, hw.1⟩))).union
        (heightOneSpectrumDvdDifferentIdeal_2 E)
    calc S2Impl.ncard ≤ ((heightOneSpectrum_16 E '' heightOneSpectrum_20 σ x ∪ heightOneSpectrum_39) ∪ heightOneSpectrum_40).ncard :=
          Set.ncard_le_ncard hsub hfin
      _ ≤ (heightOneSpectrum_16 E '' heightOneSpectrum_20 σ x ∪ heightOneSpectrum_39).ncard + heightOneSpectrum_40.ncard := Set.ncard_union_le _ _
      _ ≤ (heightOneSpectrum_16 E '' heightOneSpectrum_20 σ x).ncard + heightOneSpectrum_39.ncard + heightOneSpectrum_40.ncard := by
          gcongr; exact Set.ncard_union_le _ _
      _ ≤ U + heightOneSpectrum_39.ncard + heightOneSpectrum_40.ncard := by
          gcongr; exact Set.ncard_image_le (biUnionSubset σ x)
  have hB1 : (heightOneSpectrum_39.ncard : ℝ) ≤ Module.finrank ℚ E * √x :=
    heightOneSpectrumLeFinrank E x (by linarith)
  have hB2 : (heightOneSpectrum_40.ncard : ℝ) * Real.log 2 ≤ cfInProof_3 E := heightOneSpectrumBound_3 E
  have helimInProof : isConjNcard σ = 1 / (z : ℝ) := cardIdentity_64 σ
  have hNcardInProof_2 : isConjNcard (galIntermediateField σ) = 1 / (n : ℝ) := by
    rw [cardIdentity_43 (mulIdentity_459 σ), cardEqOrderOf]
  have hNlt : (Module.finrank ℚ L : ℝ) = Module.finrank ℚ E * n := by
    rw [finrankIdentity_24 σ]; push_cast; ring
  have hdisc : (n : ℝ) * cfInProof_3 E ≤ cfInProof_3 L := by
    have := finrankBound_39 E L
    rwa [finrankEqOrderOf] at this
  have hℓ : 0 ≤ cfInProof_3 L := valueNonneg_94 L
  have hLogIdentity_3 : 0.69 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hLogIdentity_8 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hsx : 1 ≤ √x := Real.one_le_sqrt.mpr (by linarith)
  have hNBound_4 : 0 ≤ (Module.finrank ℚ L : ℝ) := Nat.cast_nonneg _
  set T := √x * (cfInProof_3 L + Module.finrank ℚ L * Real.log x) with hT
  have coefficientNormInProof : √x * cfInProof_3 L ≤ T := by
    rw [hT]; nlinarith [Real.sqrt_nonneg x, mul_nonneg hNBound_4 (le_trans (Real.log_nonneg (by norm_num)) hLogIdentity_8)]
  have hT2Impl : √x * Module.finrank ℚ L * 0.69 ≤ T := by
    rw [hT]; nlinarith [Real.sqrt_nonneg x, mul_nonneg (Real.sqrt_nonneg x) hNBound_4]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hLogLeR_2 : (0 : ℝ) < z := by exact_mod_cast hzpos
  have habs : |(S2Impl.ncard : ℝ) - StarIdentityConstantCoeffCondition x / n| ≤ C * T / n := by
    have e1 : isConjNcard (galIntermediateField σ) * StarIdentityConstantCoeffCondition x = StarIdentityConstantCoeffCondition x / n := by rw [hNcardInProof_2]; ring
    have e2 : C * isConjNcard (galIntermediateField σ) * √x *
        (cfInProof_3 L + Module.finrank ℚ L * Real.log x) = C * T / n := by rw [hNcardInProof_2, hT]; ring
    rw [← hA, ← e1, ← e2]; exact hab
  have hNcardIdentity : (U : ℝ) ≤ S2Impl.ncard := by exact_mod_cast hSuppLogBound
  have hNcardIdentity_2 : (S2Impl.ncard : ℝ) ≤ U + heightOneSpectrum_39.ncard + heightOneSpectrum_40.ncard := by exact_mod_cast hAU
  have hcz : (idealAbsNorm_3 (heightOneSpectrum_4 σ) x : ℝ) * z = U * n := by
    have : (U : ℝ) * n = z * idealAbsNorm_3 (heightOneSpectrum_4 σ) x := by exact_mod_cast hUn
    linarith
  have hNcardEqMulBound : (n : ℝ) * heightOneSpectrum_39.ncard ≤ 2 * T := mulBoundInProof_394 hB1 hNlt hnR.le (Real.sqrt_nonneg x) hNBound_4 hT2Impl
  have hNcardIdentity_3 : (n : ℝ) * heightOneSpectrum_40.ncard ≤ 2 * T :=
    mulBoundInProof_327 hB2 hdisc hnR.le (Nat.cast_nonneg _) hLogIdentity_3 coefficientNormInProof hsx hℓ
  rw [helimInProof]
  have hgoal : (C + 4) * (1 / (z : ℝ)) * √x * (cfInProof_3 L + Module.finrank ℚ L * Real.log x) =
      (C + 4) * (1 / (z : ℝ)) * T := by rw [hT]; ring
  rw [hgoal]
  exact hcEqDivIff hC hnR hLogLeR_2 hcz habs hNcardIdentity hNcardIdentity_2 hNcardEqMulBound hNcardIdentity_3

theorem hdWIdentity {C : ℝ} (hC : 0 ≤ C) (h : NumberFieldIsGaloisCondition_47 C) :
    NumberFieldIsGaloisCondition_43 C := by
  intro K L _ _ _ _ _ _ σ hn
  obtain ⟨w, hw, hp, hd, hle⟩ := h (intermediateFieldInProof_37 σ) L (mulIdentity_459 σ) (galIntermediateField σ) hn
  have hd' := asIdealDvdDifferentIdeal_2 (L := L) w hd
  obtain ⟨Q, hQ, hAevalEqZero_2⟩ := wIdentity_20 w hw hp hd'
  have hnorm := idealIdentity_55 hQ
  rw [hAevalEqZero_2] at hnorm
  refine ⟨heightOneSpectrum_16 K Q, ⟨Q.asIdeal, Q.isMaximal, rfl, hQ.1, hQ.2.1⟩, ?_, ?_⟩
  · show (Ideal.absNorm (Q.asIdeal.under (𝓞 K))).Prime
    rw [← hnorm]; exact hp
  · show (Ideal.absNorm (Q.asIdeal.under (𝓞 K)) : ℝ) ≤ C * cfInProof_3 L ^ 2
    rw [← hnorm]; exact hle

end

end DeductionImpl
