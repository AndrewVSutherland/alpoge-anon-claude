module

public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.EntropyEstimates.ScaleWindowEstimates.MatrixLeCard
public import P.EntropyEstimates.ScaleWindowEstimates.CardLePow
public import P.EntropyEstimates.ScaleWindowEstimates.ExistsPrimeExp

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.PowLeOfLeOneInvAntiTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

theorem neZeroLeLog_5 (hH : NeZeroMeasurableConditionCondition) (c₁ : ℕ) : ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), padicAlgCl c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl hMap : ℕ),
      PairFilterLogUpdateCommData C c sc g ε Θ r κ m N ϖ i₀ kl hMap →
    ∀ 𝓔 : Finset (matrixInProof_2 κ m → ℤ), Function.Injective (matrixInProof_47 𝓔 N) →
    ∀ qInProof : ℝ, (∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ qInProof) → Real.log qInProof ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, qInProof * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : matrixInProof_2 κ m, w.AtTopMeasureCondition sc (Q α.2) (icoIndicator_2 g i₀ kl hMap α),
    ∀ (B : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q) (X : MixedSampleSpace → CoeffEvalCondition 𝓔 N), IsUniformLocal (pairVariables B X) →
      conePairing ((FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y (fun o => zMod_19 1 (B o) (X o)))
        (entropyFiltration w.A.toGaussianGeometry B) ≤ (sc.T ^ c₁)⁻¹ := by
  classical
  obtain ⟨cF, hHsnIdentity⟩ := ArtinLSeries.MatrixDimDimData.existsPrimeExp hH (c₁ + 1)
  refine ⟨10, cF + c₁ + 100, ?_⟩
  intro C c hC hc w sc g hE ε Θ r κ m N _ ϖ i₀ kl hMap hS 𝓔 hinj qInProof matrixInProof_955 hLogLePow_15 Q _ hQ hLogLePow_12 J B X hU
  have hε := hS.ε_pos
  have hAddNonneg_4 : (10 : ℝ) ≤ C := by exact_mod_cast hC
  obtain ⟨q₀, hExistsPrimeLtAndLeTwoMulExp, hLe_120, realInProof_141⟩ : ∃ q₀ : ℕ, q₀.Prime ∧ 4 / ε ≤ q₀ ∧ (q₀ : ℝ) ≤ 10 / ε := by
    have hn : ⌈4 / ε⌉₊ ≠ 0 := by
      have : 0 < 4 / ε := by positivity
      exact (Nat.ceil_pos.2 this).ne'
    obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul _ hn
    refine ⟨p, hp, ?_, ?_⟩
    · have h1 : 4 / ε ≤ (⌈4 / ε⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈4 / ε⌉₊ : ℝ) < p := by exact_mod_cast hlt
      linarith
    · have h1 : (⌈4 / ε⌉₊ : ℝ) < 4 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (p : ℝ) ≤ 2 * ⌈4 / ε⌉₊ := by exact_mod_cast hle
      have h3 : 2 ≤ 2 / ε := by
        rw [le_div_iff₀ hε]; nlinarith [hS.cardDepLe]
      have h4 : (10 : ℝ) / ε = 2 * (4 / ε) + 2 / ε := by ring
      linarith
  have hArtinLSeriesIdentity_4 : ∀ α : matrixInProof_2 κ m, ArtinLSeries.InvAntiPowLeOfLeOneTheory.UltrafilterTendstoTendstoCharZero cF sc g q₀ (i₀ - kl) (kl + hMap) m (icoIndicator_2 g i₀ kl hMap α) N :=
    fun α => ArtinLSeries.HgoalCoprimeOneLeftTheory.artinLSeries_37 hE hS hC (by omega) hExistsPrimeLtAndLeTwoMulExp hLe_120 realInProof_141 α
  have hEqInProof_35 : (10 : ℝ) ^ 12 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 12 ≤ 5000)) hE.subfieldIdentity_2.1
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hEqInProof_35
  have hT0Impl : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos coefficientNormInProof
  have isPreconnectedInProof_12 : sc.T ^ 100 ≤ sc.T ^ c := pow_le_pow_right₀ coefficientNormInProof (by omega)
  have hTBound_2 : 2 * sc.T ^ 10 ≤ sc.T ^ 100 := by
    have h1 : sc.T ^ 100 = sc.T ^ 90 * sc.T ^ 10 := by rw [← pow_add]
    have h2 : (2 : ℝ) ≤ sc.T ^ 90 := le_trans (by norm_num) (le_trans hEqInProof_35 (le_self_pow₀ coefficientNormInProof (by norm_num)))
    rw [h1]; nlinarith [pow_pos hT0Impl 10]
  have hN2 : (2 : ℝ) ≤ N := by
    have h1 : (1 : ℝ) ≤ (C : ℝ) / ε := by
      rw [le_div_iff₀ hε]
      linarith [hS.cardDepLe]
    have h2 : (1 : ℝ) ≤ ((C : ℝ) / ε) ^ r := one_le_pow₀ h1
    have h3 : sc.T ≤ sc.T ^ c := le_self_pow₀ coefficientNormInProof (by omega)
    have h4 := hS.posCardLe
    have h5 : (2 : ℝ) ≤ sc.T := le_trans (by norm_num) hEqInProof_35
    have h6Impl : sc.T ^ c ≤ ((C : ℝ) / ε) ^ r * sc.T ^ c := le_mul_of_one_le_left (by positivity) h2
    linarith
  have hByIdentity_126 : (N : ℝ) / 2 ≤ qInProof := by
    obtain ⟨dimInProof_29⟩ : Nonempty MixedSampleSpace := inferInstance
    have hκ' : 0 < κ := by
      rw [hS.hPowIdentity]
      exact Nat.ceil_pos.2 (by positivity)
    let α₁ : matrixInProof_2 κ m := (⟨0, hκ'⟩, 0)
    let e := (X dimInProof_29).1
    have hN1 : 1 ≤ N := by
      have : (1 : ℝ) ≤ N := by linarith
      exact_mod_cast this
    have hvalImpl : (((N - 1 : ℕ) : ZMod N)).val = N - 1 := ZMod.val_natCast_of_lt (by omega)
    have h1 := matrixInProof_955 (e, fun _ => 0) α₁
    have h2 := matrixInProof_955 (e, fun _ => ((N - 1 : ℕ) : ZMod N)) α₁
    simp only [matrixInProof_47, ZMod.val_zero, hvalImpl] at h1 h2
    push_cast [Nat.cast_sub hN1] at h1 h2
    set z : ℤ := (e : matrixInProof_2 κ m → ℤ) α₁
    rcases le_or_gt 0 z with hz | hz
    · have hz' : (0 : ℝ) ≤ z := by exact_mod_cast hz
      have h3 := le_abs_self ((N : ℝ) * z + ((N : ℝ) - 1))
      have h4 : (0 : ℝ) ≤ N * z := by positivity
      linarith
    · have hz' : (z : ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
      rw [add_zero] at h1
      have h3 := neg_le_abs ((N : ℝ) * z)
      have h4 : (N : ℝ) * z ≤ -N := by nlinarith
      linarith
  have polynomialCondition_12 : ∀ i, (N : ℝ) * sc.T ^ 10 ≤ Q i := by
    intro i
    refine le_trans ?_ (hQ i)
    have inlInr : (0 : ℝ) ≤ N := by linarith
    calc (N : ℝ) * sc.T ^ 10 = (N / 2) * (2 * sc.T ^ 10) := by ring
      _ ≤ qInProof * sc.T ^ c := by
        apply mul_le_mul hByIdentity_126 (hTBound_2.trans isPreconnectedInProof_12) (by positivity) (by linarith)
  have hLogEqMulLeMulOfNonnegLeft : ∀ i, Real.log (Q i) ≤ sc.T / 2 := by
    intro i
    refine (hLogLePow_12 i).trans ?_
    have : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
        _ = sc.T := Real.rpow_one _
    linarith
  have submoduleZMod_126 : ∀ α (B₀ : MixedSampleSpace → ZMod (Q α.2)) (X₀ : MixedSampleSpace → ZMod N), IsUniformLocal (pairVariables B₀ X₀) →
      conePairing ((J α).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (mvPolynomialPolynomial_2 B₀ (lieLeNorm X₀))) (entropyFiltration w.A.toGaussianGeometry B₀) ≤ (sc.T ^ (c₁ + 1))⁻¹ := by
    intro α B₀ X₀ hu
    obtain ⟨hR, hCoeffMemSubring, hp, hMulLeMulOfNonnegLeftIdentity_3, hAlgebraMapEqLL, hexpImpl, hmn, hst, hle1, hon, hsupp, hNatDegreeBound, -⟩ := hArtinLSeriesIdentity_4 α
    exact hHsnIdentity w sc g hR hCoeffMemSubring q₀ hp hMulLeMulOfNonnegLeftIdentity_3 (i₀ - kl) (kl + hMap) hAlgebraMapEqLL hexpImpl (icoIndicator_2 g i₀ kl hMap α) m hmn hst hle1 hon
      hsupp N hNatDegreeBound (Q α.2) (polynomialCondition_12 α.2) (hLogEqMulLeMulOfNonnegLeft α.2) (J α) B₀ X₀ hu
  have hMatrixIdentity_6 := ArtinLSeries.HgoalCoprimeOneLeftTheory.matrixLeCard_5 w (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (N := N) (B := B)
    (E := fun ω => (X ω).1) (Ξ := fun ω => (X ω).2) hU (fun e α => (N : ℤ) * e.1 α) submoduleZMod_126
  have hV : (fun ω α => B ω α + (((N : ℤ) * ((X ω).1 : matrixInProof_2 κ m → ℤ) α + (((X ω).2 α).val : ℤ) : ℤ) :
      ZMod (Q α.2))) = fun o => zMod_19 1 (B o) (X o) := by
    funext ω α
    simp [zMod_19, matrixInProof_47]
  rw [hV] at hMatrixIdentity_6
  have hΘ := hS.leTransLe
  have hLogLePow_14 : (Fintype.card (matrixInProof_2 κ m) : ℝ) ≤ sc.T := by
    have hcard : (Fintype.card (matrixInProof_2 κ m) : ℝ) = κ * (m + 1) := by
      simp [matrixInProof_2, Fintype.card_prod, Fintype.card_fin]
    rw [hcard]
    have h1 : (κ : ℝ) ≤ Θ := hS.realInProof_6
    have h2 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.hMLeR) hS.r_le
    have h3 : Θ ^ 3 ≤ Θ ^ c := pow_le_pow_right₀ (by linarith) (by omega)
    have h4 := hS.hPowBound_7
    have h5 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul h1 (by linarith) (by positivity) (by linarith)
    have h6Impl : Θ * (Θ + 1) ≤ Θ ^ 3 := by nlinarith
    linarith
  have hlast : sc.T * (sc.T ^ (c₁ + 1))⁻¹ = (sc.T ^ c₁)⁻¹ := by
    rw [pow_succ]
    field_simp
  calc _ ≤ (Fintype.card (matrixInProof_2 κ m) : ℝ) * (sc.T ^ (c₁ + 1))⁻¹ := hMatrixIdentity_6
    _ ≤ sc.T * (sc.T ^ (c₁ + 1))⁻¹ := mul_le_mul_of_nonneg_right hLogLePow_14 (by positivity)
    _ = (sc.T ^ c₁)⁻¹ := hlast

end ArtinLSeries.Filter.PowLeOfLeOneInvAntiTheory
