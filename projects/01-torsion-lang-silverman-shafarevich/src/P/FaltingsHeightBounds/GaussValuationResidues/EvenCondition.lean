module
public import P.FaltingsHeightBounds.GaussValuationExtensions.ArithmeticAbelianHeightsCondition
public import P.FaltingsHeightBounds.GaussValuationExtensions.HclHmult

noncomputable section
namespace Arithmetic.AbelianHeights.Dual
open Module NumberField IsDedekindDomain Neron
open scoped NNReal ENNReal

namespace NnnormPowNnnormMulTheory

theorem logNonneg_85 (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))) :
    0 ≤ (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) / finrank ℚ K := by
  refine div_nonneg (add_nonneg (Finset.sum_nonneg fun w _ => Real.log_nonneg ?_) (Real.log_nonneg ?_))
    (Nat.cast_nonneg _)
  · have : Ideal.absNorm w.asIdeal ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  · have := Int.one_le_abs (NumberField.discr_ne_zero K)
    exact_mod_cast this

variable {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra AlgebraicClosureCarrier F]
  {a : L →+* AlgebraicClosureCarrier} {ψ : K →+* F} {g : ℕ}

theorem eNNRealEqCoeff (hL : TopFormModelCoordCondition) (hB : RelIndexCondition_2) (hψ : IsCompositumAlgebraMapCondition a ψ) (m : TopFormModel L K g)
    (σ : AlgebraicClosureCarrier →+* ℂ) : m.eNNReal (σ.comp a) = topFormModelCoeff σ (ψ m.coeff) (fun j => ψ (m.coord j)) := by
  obtain ⟨hbasis, hnorm⟩ := (hL L K g).1 m
  have hNeInProof : (m.coeff : K) ≠ 0 := by simpa using m.coeff_ne_zero
  rw [← hnorm (σ.comp a)]
  exact ((hB L K F a ψ hψ g _ _).2 hbasis hNeInProof σ).symm

theorem coeffGtCoord (hL : TopFormModelCoordCondition) (hB : RelIndexCondition_2) (hψ : IsCompositumAlgebraMapCondition a ψ) (m : TopFormModel L K g)
    (hm : m.Regular) : RelIndexCondition (ψ m.coeff) (fun j => ψ (m.coord j)) := by
  have hNeInProof : (m.coeff : K) ≠ 0 := by simpa using m.coeff_ne_zero
  refine ⟨(hB L K F a ψ hψ g (m.coeff : K) _).1.mp ((hL L K g).1 m).1, (map_ne_zero ψ).mpr hNeInProof, fun σ => ?_⟩
  rw [← eNNRealEqCoeff hL hB hψ m σ]
  exact hm _

end NnnormPowNnnormMulTheory

open NnnormPowNnnormMulTheory in
public theorem evenCondition : EvenCondition_2 := by
  intro hNlt hCoeffMemL hAB hSLImpl extInProof_5 linkInProof_4 hMC hAddOrderOfEqN hN hValuationIdentity_2 R C C₀ C₃ M₂ C₂ hZImpl hR hT hS0 hC
  intro n K _ A S hgood m hm
  have hX := logNonneg_85 K S
  rcases Nat.eq_zero_or_pos A.dim with h0 | hg
  · refine DepMatrixCondition.fractionalIdeal (hS0 n K A ((hValuationIdentity_2 K A).1 h0).1 S hgood m hm) ?_
    have := (hC A.dim n (finrank ℚ K)).2
    have : (C₀ A.dim n (finrank ℚ K) : ℝ) ≤ C₃ A.dim n (finrank ℚ K) := by exact_mod_cast this
    linarith
  obtain ⟨_, τ, μ, u, W, T, hμ, hτ, hW, hu, hzar, mvPolynomialInProof_1019⟩ := hZImpl n K A
  obtain ⟨hR0Impl, hEvalGt, primeCondition_23⟩ := hR A.dim n
  obtain ⟨F, Ψ, _, _, _, _, ψ, φ₀, x₀, x', φ₁, x₁, c, hψ, hspImpl, intermediateFieldAdjoin_53, hSequenceIdentity, hCenterMembership, hc, hloc, hExpBound_8⟩ :=
    hN A.dim μ (R A.dim n) hR0Impl K A (algebraMap K AlgebraicClosureCarrier) τ u W T hg hμ hEvalGt hτ hW hu hzar
  have hreg := coeffGtCoord hCoeffMemL hAB hψ m hm
  obtain ⟨c₁, hc₁⟩ := (hspImpl.2.2 _ _).1 hreg
  have hCoeffIdentity_102 : ∀ σ : AlgebraicClosureCarrier →+* ℂ, topFormModelCoeff σ (ψ m.coeff) (fun j => ψ (m.coord j)) =
      (‖σ c₁‖₊ : ℝ≥0∞) ^ 2 * topFormModelCoeff σ φ₀ x₀ := fun σ => (hspImpl.2.2 _ _).2 c₁ hreg.1 hreg.2.1 hc₁ σ
  have hValueNonneg_66 : c₁ ≠ 0 := by
    rintro rfl
    have := (hreg.2.2 (algebraMap AlgebraicClosureCarrier ℂ)).1
    rw [hCoeffIdentity_102] at this
    simp at this
  have hCoeffEqMul_2 : ∀ s : FieldPointAbsoluteValueStrictData, valuationInProof_3 s (ψ m.coeff) (fun j => ψ (m.coord j)) = s.v c₁ * valuationInProof_3 s φ₀ x₀ := by
    intro s
    rw [← (hNlt F F s A.dim φ₀ x₀).1 c₁ hValueNonneg_66]
    unfold valuationInProof_3
    rw [hc₁]
  have hmult : EventuallySmoothMultipliersCondition m :=
    hMC K A.functionField F (algebraMap K AlgebraicClosureCarrier) ψ hψ A.dim m (extInProof_5.1 F F (AlgHom.id AlgebraicClosureCarrier F) A.dim φ₀ x₀ _ _ c₁ hspImpl.2.1 hc₁)
  classical
  obtain ⟨L, _, _, a', y, F', _, _, ρ, ψ', hprop, hζ, hrel, hcone, hψ', hS, -⟩ :=
    hAddOrderOfEqN (8 * A.dim) (R A.dim n) hR0Impl W hEvalGt hW Ψ x' intermediateFieldAdjoin_53 (by omega) (insert φ₁ (Finset.univ.image x₁))
  obtain ⟨φ₁', hMemCoeMemInsertSelf⟩ := hS (Finset.mem_coe.2 (Finset.mem_insert_self _ _))
  choose x₁' hWithTopIdentity using fun i => hS (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem x₁ (Finset.mem_univ i))))
  have hx₁ : ψ' ∘ x₁' = x₁ := funext hWithTopIdentity
  have hIsTranscendenceBasisEqBy : BijectiveOfRealCondition L x₁' := (hAB L _ Ψ a' ψ' hψ' (8 * A.dim) φ₁' x₁').1.mpr (by rw [hx₁]; exact hSequenceIdentity.1)
  have hDim_8 : φ₁' ≠ 0 := by
    rintro rfl
    exact hSequenceIdentity.2.1 (by rw [← hMemCoeMemInsertSelf, map_zero])
  obtain ⟨⟨m', hDim_17, hDim_18⟩, -⟩ := (hCoeffMemL L _ (8 * A.dim)).2 φ₁' x₁' hIsTranscendenceBasisEqBy hDim_8
  have hQExpansionIdentity_2 : ψ' m'.coeff = φ₁ := by rw [hDim_17, hMemCoeMemInsertSelf]
  have hCoordEqInl : (fun j => ψ' (m'.coord j)) = x₁ := funext fun j => by rw [hDim_18, hWithTopIdentity]
  have hRegularEqBy : m'.Regular := by
    intro s
    obtain ⟨σ, rfl⟩ := (hSLImpl L a').2.2.1 s
    rw [eNNRealEqCoeff hCoeffMemL hAB hψ' m' σ, hQExpansionIdentity_2, hCoordEqInl]
    exact hSequenceIdentity.2.2 σ
  have hDimIdentity_24 : EventuallySmoothMultipliersCondition m' := hMC L _ Ψ a' ψ' hψ' (8 * A.dim) m' (by rw [hQExpansionIdentity_2, hCoordEqInl]; exact hCenterMembership)
  have hsbImpl := (hT (8 * A.dim)).2 (R A.dim n) hR0Impl primeCondition_23 W hW.1 L ((algebraMap AlgebraicClosureCarrier ℂ).comp a') y hprop hζ hrel F' ρ
    hcone m' hRegularEqBy hDimIdentity_24
  have hsb' := DepMatrixCondition.fractionalIdeal hsbImpl (add_le_add (mvPolynomialInProof_1019 S hgood L _ y hprop) le_rfl)
  have hcmp := linkInProof_4 K A.functionField F (algebraMap K AlgebraicClosureCarrier) ψ hψ L _ Ψ a' ψ' hψ' A.dim (8 * A.dim) 8 m m'
    (c * c₁ ^ 8) _ (by norm_num) (mul_ne_zero hc (pow_ne_zero _ hValueNonneg_66)) hm hRegularEqBy hmult (fun s => by
      rw [hQExpansionIdentity_2, hCoordEqInl, hCoeffEqMul_2 s, map_mul, map_pow, ENNReal.coe_mul, ENNReal.coe_pow, mul_pow,
        mul_comm (s.v c : ℝ≥0∞), mul_assoc]
      gcongr
      exact hloc s) (fun σ => by
      rw [eNNRealEqCoeff hCoeffMemL hAB hψ m σ, eNNRealEqCoeff hCoeffMemL hAB hψ' m' σ, hQExpansionIdentity_2, hCoordEqInl, hCoeffIdentity_102 σ, map_mul,
        map_pow, nnnorm_mul, nnnorm_pow, ENNReal.coe_mul, ENNReal.coe_pow]
      calc _ = ((‖σ c₁‖₊ : ℝ≥0∞) ^ 2) ^ 8 * ((‖σ c‖₊ : ℝ≥0∞) ^ 2 * topFormModelCoeff σ φ₁ x₁) := by ring
        _ ≤ ((‖σ c₁‖₊ : ℝ≥0∞) ^ 2) ^ 8 * topFormModelCoeff σ φ₀ x₀ ^ 8 := by gcongr; exact hExpBound_8 σ
        _ = _ := by ring) hsb'
  refine DepMatrixCondition.fractionalIdeal hcmp ?_
  have h1 := (hC A.dim n (finrank ℚ K)).1
  have h2 : (C A.dim n (finrank ℚ K) : ℝ) + C₂ (8 * A.dim) (R A.dim n) + 1 ≤ C₃ A.dim n (finrank ℚ K) := by
    exact_mod_cast h1
  have h3 : 0 ≤ 1 / (n + 1 : ℝ) * ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) /
    finrank ℚ K) := mul_nonneg (by positivity) hX
  have h4 : (0 : ℝ) ≤ C A.dim n (finrank ℚ K) := Nat.cast_nonneg _
  have h5 : (0 : ℝ) ≤ C₂ (8 * A.dim) (R A.dim n) := Nat.cast_nonneg _
  nlinarith
