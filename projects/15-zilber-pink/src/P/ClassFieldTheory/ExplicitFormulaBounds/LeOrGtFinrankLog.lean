import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ExplicitFormulaBounds.IsGreatestIsSquare
import P.ClassFieldTheory.ExplicitFormulaBounds.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.ExplicitFormulaBounds.DiscrAbsDiscrGtTwo
import P.ClassFieldTheory.ExplicitFormulaBounds.HdWIdentity
import P.ClassFieldTheory.ExplicitFormulaBounds.HeightOneSpectrum
import P.ClassFieldTheory.ExplicitFormulaBounds.AsIdealDvdDifferentIdeal
import P.ClassFieldTheory.ExplicitFormulaBounds.HeightOneSpectrum2
import P.ClassFieldTheory.ExplicitFormulaBounds.InjOnIntermediateField
import P.ClassFieldTheory.ExplicitFormulaBounds.WIdentity
import P.ClassFieldTheory.ExplicitFormulaBounds.FinrankBound
import P.ClassFieldTheory.ExplicitFormulaBounds.LogBound3

namespace DeductionImpl
namespace VonMangoldtArithmeticFunctionTheory

open NumberField IsDedekindDomain

private theorem idealBound_37 (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (x : ℝ) :
    {v ∈ S | (Ideal.absNorm v.asIdeal : ℝ) ≤ x}.Finite := by
  apply (InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumBound (K := F) ⌊x⌋₊).subset
  intro v hvImpl
  exact Nat.le_floor hvImpl.2

private theorem heightOneSpectrumDvdDifferentIdeal (F : Type) [Field F] [NumberField F] :
    {w : HeightOneSpectrum (𝓞 F) | w.asIdeal ∣ differentIdeal ℤ (𝓞 F)}.Finite :=
  Ideal.finite_factors (differentIdeal_ne_bot)

private theorem hcEqDivIff_2 {C T n z U A c B1Impl B2Impl StarIdentityConstantCoeffCondition : ℝ} (hn : 0 < n) (hz : 0 < z)
    (hc : c * z = U * n) (habs : |A - StarIdentityConstantCoeffCondition / n| ≤ C * T / n) (hSuppLogBound : U ≤ A)
    (hAU : A ≤ U + B1Impl + B2Impl) (hB : n * B1Impl + n * B2Impl ≤ T / 2) :
    |c - 1 / z * StarIdentityConstantCoeffCondition| ≤ (C + 1 / 2) * (1 / z) * T := by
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
    _ ≤ (C * T + T / 2) / z := by gcongr
    _ = (C + 1 / 2) * (1 / z) * T := by field_simp

private theorem addBound_465 {n B1Impl B2Impl oneLeMulOfOneLeOfOneLe_2 lE mvPolynomialBound_2 N T logLeNatAbs ℓ lx : ℝ} (hB1 : B1Impl ≤ oneLeMulOfOneLeOfOneLe_2 * mvPolynomialBound_2)
    (hN : N = oneLeMulOfOneLeOfOneLe_2 * n) (hn : 0 ≤ n) (hsx : 31 ≤ mvPolynomialBound_2) (hNBound_4 : 0 ≤ N)
    (hB2 : B2Impl * logLeNatAbs ≤ lE) (hdisc : n * lE ≤ ℓ) (hValueNonneg_130 : 0 ≤ B2Impl) (hlg : 0.69 < logLeNatAbs)
    (hℓ : 0 ≤ ℓ) (hLogLeLx : 6.2 ≤ lx) (hT : T = mvPolynomialBound_2 * (ℓ + N * lx)) :
    n * B1Impl + n * B2Impl ≤ T / 2 := by
  have h1 : n * B1Impl ≤ mvPolynomialBound_2 * N := by rw [hN]; nlinarith
  have h2 : n * B2Impl * 0.69 ≤ ℓ := by nlinarith [mul_nonneg hn hValueNonneg_130]
  have h3 : 0 ≤ mvPolynomialBound_2 * N := mul_nonneg (by linarith) hNBound_4
  have h4 : mvPolynomialBound_2 * N * 6.2 ≤ mvPolynomialBound_2 * N * lx := by nlinarith
  have h5 : 31 * ℓ ≤ mvPolynomialBound_2 * ℓ := by nlinarith
  rw [hT]
  nlinarith

open IicPrimeCardCondition in
private theorem finrankLog_2 {C : ℝ} (h : NumberFieldIsGaloisCondition_27 C) (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (σ : Gal(L/K)) (x : ℝ)
    (hx0 : 1000 ≤ x) :
    |(idealAbsNorm_3 (heightOneSpectrum_4 σ) x : ℝ) - isConjNcard σ * StarIdentityConstantCoeffCondition x| ≤
      (C + 1 / 2) * isConjNcard σ * √x * (cfInProof_3 L + Module.finrank ℚ L * Real.log x) := by
  have hx : 2 ≤ x := by linarith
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
  have hNcardInProof_3 : S2Impl.Finite := idealBound_37 _ _ x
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
        ((idealBound_37 E Set.univ x).subset (fun w hw => ⟨trivial, hw.1⟩))).union
        (heightOneSpectrumDvdDifferentIdeal E)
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
  have hLogLeLx : 6.2 ≤ Real.log x := by
    have e : Real.log ((2 : ℝ) ^ 9) = 9 * Real.log 2 := by rw [Real.log_pow]; norm_num
    have : Real.log ((2 : ℝ) ^ 9) ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hsx : 31 ≤ √x := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hNBound_4 : 0 ≤ (Module.finrank ℚ L : ℝ) := Nat.cast_nonneg _
  set T := √x * (cfInProof_3 L + Module.finrank ℚ L * Real.log x) with hT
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
  have hB : (n : ℝ) * heightOneSpectrum_39.ncard + n * heightOneSpectrum_40.ncard ≤ T / 2 :=
    addBound_465 hB1 hNlt hnR.le hsx hNBound_4 hB2 hdisc (Nat.cast_nonneg _) hLogIdentity_3 hℓ hLogLeLx hT
  rw [helimInProof]
  have hgoal : (C + 1 / 2) * (1 / (z : ℝ)) * √x * (cfInProof_3 L + Module.finrank ℚ L * Real.log x) =
      (C + 1 / 2) * (1 / (z : ℝ)) * T := by rw [hT]; ring
  rw [hgoal]
  exact hcEqDivIff_2 hnR hLogLeR_2 hcz habs hNcardIdentity hNcardIdentity_2 hB

open IicPrimeCardCondition in
private theorem hwExp {C : ℝ} (hC : 3 / 2 ≤ C) (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (σ : Gal(L/K)) (x : ℝ)
    (hx : 2 ≤ x) (hx' : x ≤ 1000) :
    |(idealAbsNorm_3 (heightOneSpectrum_4 σ) x : ℝ) - isConjNcard σ * StarIdentityConstantCoeffCondition x| ≤
      (C + 1 / 2) * isConjNcard σ * √x * (cfInProof_3 L + Module.finrank ℚ L * Real.log x) := by
  have hcd : 0 ≤ isConjNcard σ := by unfold isConjNcard; positivity
  have hN1 : (1 : ℝ) ≤ Module.finrank ℚ L :=
    Nat.one_le_cast.mpr (Module.finrank_pos (R := ℚ) (M := L))
  have differentiableOnEqExp : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hsq : 0 ≤ √x := Real.sqrt_nonneg x
  have hℓ : 0 ≤ cfInProof_3 L := valueNonneg_94 L
  have hP := iicLeLog x hx (by linarith)
  have hcnt := finrankBound_58 σ x (by linarith)
  have isIntegralInProof_182 := logBound_204 x hx (by linarith)
  have hByIdentity_270 : 0 ≤ StarIdentityConstantCoeffCondition x := by
    unfold StarIdentityConstantCoeffCondition
    apply intervalIntegral.integral_nonneg hx
    intro u hu
    have : 0 < Real.log u := Real.log_pos (by linarith [hu.1])
    positivity
  have hc0 : (0 : ℝ) ≤ idealAbsNorm_3 (heightOneSpectrum_4 σ) x := Nat.cast_nonneg _
  have hM : 0 ≤ 3 / 2 * √x * Real.log x := by positivity
  have hFinrankEqMulNonneg_2 : 0 ≤ isConjNcard σ * Module.finrank ℚ L := mul_nonneg hcd (by linarith)
  have hA : (idealAbsNorm_3 (heightOneSpectrum_4 σ) x : ℝ) ≤
      isConjNcard σ * Module.finrank ℚ L * (3 / 2 * √x * Real.log x) :=
    hcnt.trans (mul_le_mul_of_nonneg_left hP hFinrankEqMulNonneg_2)
  have hB : isConjNcard σ * StarIdentityConstantCoeffCondition x ≤
      isConjNcard σ * Module.finrank ℚ L * (3 / 2 * √x * Real.log x) := by
    have h1 : isConjNcard σ * StarIdentityConstantCoeffCondition x ≤ isConjNcard σ * (3 / 2 * √x * Real.log x) :=
      mul_le_mul_of_nonneg_left isIntegralInProof_182 hcd
    nlinarith [mul_nonneg (mul_nonneg hcd hM) (sub_nonneg.mpr hN1)]
  have hR : isConjNcard σ * Module.finrank ℚ L * (3 / 2 * √x * Real.log x) ≤
      (C + 1 / 2) * isConjNcard σ * √x * (cfInProof_3 L + Module.finrank ℚ L * Real.log x) := by
    have e : (C + 1 / 2) * isConjNcard σ * √x * (cfInProof_3 L + Module.finrank ℚ L * Real.log x) -
        isConjNcard σ * Module.finrank ℚ L * (3 / 2 * √x * Real.log x) =
        (C + 1 / 2) * (isConjNcard σ * √x * cfInProof_3 L) +
          (C - 1) * (isConjNcard σ * √x * Module.finrank ℚ L * Real.log x) := by ring
    have h1 : 0 ≤ isConjNcard σ * √x * cfInProof_3 L := by positivity
    have h2 : 0 ≤ isConjNcard σ * √x * Module.finrank ℚ L * Real.log x := by positivity
    have h3 : 0 ≤ (C + 1 / 2) * (isConjNcard σ * √x * cfInProof_3 L) :=
      mul_nonneg (by linarith) h1
    have h4 : 0 ≤ (C - 1) * (isConjNcard σ * √x * Module.finrank ℚ L * Real.log x) :=
      mul_nonneg (by linarith) h2
    linarith
  have hMulEqMulNonneg_68 : 0 ≤ isConjNcard σ * StarIdentityConstantCoeffCondition x := mul_nonneg hcd hByIdentity_270
  rw [abs_sub_le_iff]
  constructor <;> linarith

theorem leOrGtFinrankLog {C : ℝ} (hC : 3 / 2 ≤ C) (h : NumberFieldIsGaloisCondition_27 C) :
    NumberFieldIsGaloisCondition_18 (C + 1 / 2) := by
  intro K L _ _ _ _ _ _ σ x hx
  rcases le_or_gt 1000 x with h1 | h1
  · exact finrankLog_2 h K L σ x h1
  · exact hwExp hC K L σ x hx h1.le

end VonMangoldtArithmeticFunctionTheory
end DeductionImpl

