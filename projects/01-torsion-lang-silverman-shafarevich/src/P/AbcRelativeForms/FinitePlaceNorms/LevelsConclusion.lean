import P.AbcRelativeForms.FinitePlaceNorms.ArithmeticRelativeFormCondition

noncomputable section
namespace Arithmetic.RelativeForm
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof modularFormCard
open Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps
open AbcStatement (ht)
open Arithmetic.V.DegreeOneTransfer (specialize MvPolynomialDenCondition MvPolynomialIsHomogeneousCondition_5 LeadInlCarrier InrInlCarrier XIdentityGetCondition)
open Arithmetic.V.EffectiveForm (Bounded NumberFieldQuotOfSizeCondition)
open Arithmetic.V.EffectiveForm.ModelProximityRelations.EffectiveFormLiftCondition (hcoverInProof boundedDegree boundedDegree_12 evalDerivationLeMul)
open Fintype (card)

private theorem addLePow_119 {s : ℕ} (hs : 1 ≤ s) :
    s * s + 2 * s + 2 ≤ (s + 1) ^ 4 := by
  have h4 : 4 ≤ (s + 1) ^ 2 := by nlinarith
  have h : (s + 1) ^ 4 = (s + 1) ^ 2 * (s + 1) ^ 2 := by ring
  nlinarith [Nat.mul_le_mul_right ((s + 1) ^ 2) h4]

private theorem addLePow_99 (s : ℕ) : 2 * (s * s) + 10 * s + 6 ≤ 8 * (s + 1) ^ 2 := by
  nlinarith

private theorem powBoundInProof_409 {P : ℝ} (hP : 2 ≤ P) (X : ℕ) : (X : ℝ) ≤ P ^ X :=
  calc (X : ℝ) ≤ 2 ^ X := by exact_mod_cast X.lt_two_pow_self.le
    _ ≤ P ^ X := pow_le_pow_left₀ (by norm_num) hP X

private theorem oneLeMin {P ρ' δ : ℝ} {E T c N g : ℕ} (hP : 2 ≤ P)
    (hLamBound_4 : 1 ≤ P ^ E * ρ') (hOneBound_51 : 1 ≤ (g : ℝ) * δ) (hT : E + (c + 3 + (4 * N + 1) * g + 1) ≤ T) :
    1 ≤ P ^ T * min 1 (min (ρ' / (c + 3)) (δ / (4 * N + 1))) := by
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = c + 3 + (4 * N + 1) * g + 1 := ⟨_, rfl⟩
  rw [← hX] at hT
  have hP1 : 1 ≤ P := by linarith
  have hpreimageSub : 1 ≤ P ^ E := one_le_pow₀ hP1
  have hXR : (X : ℝ) = c + 3 + (4 * N + 1) * g + 1 := by rw [hX]; push_cast; ring
  have hPdimT : P ^ E * X ≤ P ^ T :=
    calc P ^ E * X ≤ P ^ E * P ^ X :=
          mul_le_mul_of_nonneg_left (powBoundInProof_409 hP X) (by positivity)
      _ = P ^ (E + X) := (pow_add _ _ _).symm
      _ ≤ P ^ T := pow_le_pow_right₀ hP1 hT
  have hδ : 0 < δ := by
    by_contra h
    have : (g : ℝ) * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g) (not_lt.mp h)
    linarith
  have hValuePos_38 : 0 < ρ' := by
    by_contra h
    have : P ^ E * ρ' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have hT0Impl : 0 ≤ P ^ T := by positivity
  rw [mul_min_of_nonneg _ _ hT0Impl, mul_min_of_nonneg _ _ hT0Impl, mul_one]
  refine le_min (one_le_pow₀ hP1) (le_min ?_ ?_)
  · have hc : (0 : ℝ) < c + 3 := by positivity
    rw [← mul_div_assoc, le_div_iff₀ hc, one_mul]
    have h1 : P ^ E * X * ρ' ≤ P ^ T * ρ' := mul_le_mul_of_nonneg_right hPdimT hValuePos_38.le
    have h2 : (X : ℝ) * 1 ≤ X * (P ^ E * ρ') :=
      mul_le_mul_of_nonneg_left hLamBound_4 (Nat.cast_nonneg X)
    have h3 : (0 : ℝ) ≤ (4 * N + 1) * g := by positivity
    linear_combination h1 + h2 + h3 - hXR
  · have hN : (0 : ℝ) < 4 * N + 1 := by positivity
    rw [← mul_div_assoc, le_div_iff₀ hN, one_mul]
    have h1 : P ^ E * X * δ ≤ P ^ T * δ := mul_le_mul_of_nonneg_right hPdimT hδ.le
    have h2 : 1 * ((X : ℝ) * δ) ≤ P ^ E * (X * δ) :=
      mul_le_mul_of_nonneg_right hpreimageSub (by positivity)
    have h3 : (0 : ℝ) ≤ (c + 3 + 1) * δ := by positivity
    have h4 : ((4 : ℝ) * N + 1) * 1 ≤ (4 * N + 1) * (g * δ) :=
      mul_le_mul_of_nonneg_left hOneBound_51 hN.le
    have h5 : (X : ℝ) * δ = (c + 3 + 1) * δ + (4 * N + 1) * (g * δ) := by rw [hXR]; ring
    linear_combination h1 + h2 + h3 + h4 - h5

theorem levelsConclusion : ArithmeticRelativeFormCondition_15 := by
  intro levels conclusion scale denominator a G G' hS trueGt merge matrixCard input levelsConclusion_2 quot
    γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e g Q δ C r hW hn hCardIdentity_20 hpostInProof idealSpan_48 hsize hcover hδ hC hr
  classical
  have hW : 𝒜.W.natDegree = 1 := hW
  have hg1 : 1 ≤ g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hδ; linarith
    · exact h
  have hValueNonneg : 0 < δ := by
    by_contra h
    have : (g : ℝ) * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g) (not_lt.mp h)
    linarith
  have hcard : card γ + card (σ ⊕ ν) ≤ g + a := by rw [Fintype.card_sum]; omega
  have hsq := addLePow_119 (s := g + a) (by omega)
  obtain ⟨den, cof, num, hDenCof, hInrIdentity_14, hBoundedDegreeIdentity_6, hpres⟩ :=
    matrixCard γ (σ ⊕ ν) ζ φ 𝒜 (n * k) e (g + n * k) hW (by omega) (boundedDegree_12 hcover (by omega))
  obtain ⟨infinitePlaceInProof_43, hgIImpl⟩ : ∃ infinitePlaceInProof_43 : ℕ, infinitePlaceInProof_43 = G (g + n * k) + (g + a) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℕ, H = hcoverInProof G (g + a) := ⟨_, rfl⟩
  obtain ⟨N, hMulBound_25, hN⟩ := merge ζ φ (n * k) (H + (g + a) + n * k) (H : ℝ) (by omega)
    (by exact_mod_cast (show H ≤ H + (g + a) + n * k by omega))
  obtain ⟨k', hk'⟩ : ∃ k' : ℕ, k' = G infinitePlaceInProof_43 + N + (g + a + 1) ^ 4 := ⟨_, rfl⟩
  obtain ⟨intermediateFieldInProof_7, hGLeM⟩ : ∃ intermediateFieldInProof_7 : ℕ, intermediateFieldInProof_7 = k' + G (g + n * k) + 8 * (g + a + 1) ^ 2 := ⟨_, rfl⟩
  have hlev := levels a G G' hS g n k (card γ) N (by omega) (by omega) (by omega) (hH ▸ hMulBound_25)
  rw [← hgIImpl, ← hk', ← hGLeM] at hlev
  have hCardEqMulLeMul : card φ * card ζ ≤ (g + a) * (g + a) := Nat.mul_le_mul (by omega) (by omega)
  have h8Impl := addLePow_99 (g + a)
  obtain ⟨ρ', hWideIdentity, hTrueGtDen⟩ := trueGt (Option γ) (LeadInlCarrier (σ ⊕ ν) φ) (InrInlCarrier ζ φ) (Option σ)
    den num LeadInlCarrier.isOfFinOrderEqValuationIdentity (.inr (.inr 0)) n k' e intermediateFieldInProof_7 Q r (by rw [Fintype.card_option]; omega) hn
    (by omega)
    (by
      simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool]
      have h2 : card φ * (2 * card ζ) = 2 * (card φ * card ζ) := by ring
      rw [h2]
      omega)
    (boundedDegree hDenCof (by omega)) (fun l => boundedDegree (hBoundedDegreeIdentity_6 l) (by omega)) hr
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = min 1 (min (ρ' / (card γ + 3)) (δ / (4 * N + 1))) :=
    ⟨_, rfl⟩
  have hGBound_2 : 1 ≤ ((Q : ℝ) + 2) ^ G' g * ρ := by
    rw [hρ]
    exact oneLeMin (by linarith [Nat.cast_nonneg (α := ℝ) Q]) hWideIdentity hδ hlev
  have hValuePos_38 : 0 < ρ' := by
    by_contra h
    have : ((Q : ℝ) + 2) ^ G intermediateFieldInProof_7 * ρ' ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have hToRealEqENNReal : (0 : ℝ) < card γ + 3 := by positivity
  have hToRealEqENNReal_2 : (0 : ℝ) < 4 * N + 1 := by positivity
  have kInProof : 0 < ρ := by rw [hρ]; positivity
  have algebraMapInProof_148 : ρ ≤ 1 := by rw [hρ]; exact min_le_left _ _
  have hElimIdentity_14 : ((card γ : ℝ) + 2) * ρ ≤ ρ' := by
    have h1 : ρ ≤ ρ' / (card γ + 3) := by
      rw [hρ]; exact (min_le_right _ _).trans (min_le_left _ _)
    have := (le_div_iff₀ hToRealEqENNReal).mp h1
    linarith
  have hMulEqLeMulOfOneLeLeft : 4 * (N : ℝ) * ρ ≤ δ := by
    have h1 : ρ ≤ δ / (4 * N + 1) := by
      rw [hρ]; exact (min_le_right _ _).trans (min_le_right _ _)
    have := (le_div_iff₀ hToRealEqENNReal_2).mp h1
    linarith
  have hFinrankEqBy_2 : (card (σ ⊕ ν) : ℝ) * C + 2 ≤ k' := by
    have h1 : (card (σ ⊕ ν) : ℝ) * C ≤ card (σ ⊕ ν) * g :=
      mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg _)
    have h2 : card (σ ⊕ ν) * g ≤ (g + a) * (g + a) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : ((card (σ ⊕ ν) * g + 2 : ℕ) : ℝ) ≤ k' := by
      exact_mod_cast (show card (σ ⊕ ν) * g + 2 ≤ k' by omega)
    push_cast at h3
    linarith
  have hcomapInProof_2 : 2 ≤ (k' : ℝ) * δ := by
    have h1 : ((2 * g : ℕ) : ℝ) ≤ k' := by exact_mod_cast (show 2 * g ≤ k' by omega)
    push_cast at h1
    nlinarith [mul_le_mul_of_nonneg_right h1 hValueNonneg.le]
  refine ⟨ρ, hGBound_2, conclusion scale denominator γ σ ν ζ φ 𝒜 I n k e k' (G infinitePlaceInProof_43) (G intermediateFieldInProof_7) (G' g) N den
    cof num δ C H r ρ ρ' hpres idealSpan_48 ?_ hN hTrueGtDen ?_ (by omega) (by omega) (by omega) (by omega)
    (by omega) hFinrankEqBy_2 (by omega) hcomapInProof_2 kInProof algebraMapInProof_148 hElimIdentity_14 hMulEqLeMulOfOneLeLeft⟩
  ·
    intro hφ p _ c' c hc himp τ s s' hs hτ k'' hk''
    exact input γ σ ν ζ φ 𝒜 n k e infinitePlaceInProof_43 den cof num hn hW hpres (by omega)
      (boundedDegree_12 hcover (by omega)) (boundedDegree hDenCof (by omega))
      (boundedDegree hInrIdentity_14 (by omega)) (fun l => boundedDegree (hBoundedDegreeIdentity_6 l) (by omega)) p c' c
      hc himp τ s s' hs hτ k'' hk''
  ·
    intro F _ _ J c t ϑ hJImpl hc ht' hValuePos_4
    have hcov := boundedDegree_12 hcover (show g ≤ g + a by omega)
    have hJ0Impl : (0 : ℝ) ≤ J := by linarith
    have hs0 : (0 : ℝ) ≤ ((g + a : ℕ) : ℝ) := Nat.cast_nonneg _
    have hle : J ≤ (((g + a : ℕ) : ℝ) + 1) * J := le_mul_of_one_le_left hJ0Impl (by linarith)
    have hMulEqMulLeMulOfNonnegRight : C * J ≤ (((g + a : ℕ) : ℝ) + 1) * J := by
      have : C ≤ ((g + a : ℕ) : ℝ) + 1 := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) a]
      exact mul_le_mul_of_nonneg_right this hJ0Impl
    rw [hH]
    exact ⟨fun f i => evalDerivationLeMul quot (hcov.2.2.1 f i) hcov.1 hcard hJImpl c t ϑ
        (fun i => (hc i).trans hle) (fun l => (ht' l).trans hMulEqMulLeMulOfNonnegRight) (hValuePos_4.trans hMulEqMulLeMulOfNonnegRight),
      fun f => evalDerivationLeMul quot (hcov.2.2.2 f) hcov.1 hcard hJImpl c t ϑ
        (fun i => (hc i).trans hle) (fun l => (ht' l).trans hMulEqMulLeMulOfNonnegRight) (hValuePos_4.trans hMulEqMulLeMulOfNonnegRight)⟩

end Arithmetic.RelativeForm
