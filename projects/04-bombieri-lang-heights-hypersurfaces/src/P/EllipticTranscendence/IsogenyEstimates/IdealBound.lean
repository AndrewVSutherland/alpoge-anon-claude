import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.AffineHeight
import P.EllipticTranscendence.IsogenyEstimates.RatFuncDenom
import P.EllipticTranscendence.IsogenyEstimates.TaylorExpansion
import P.EllipticTranscendence.IsogenyEstimates.AddValuationWithTop
import P.EllipticTranscendence.IsogenyEstimates.Subfield

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.G.OneLtAbsNormMaxSynthPendingDepthTheory

open IsogenyEstimates IsogenyEstimates.G NumberField IsDedekindDomain IntermediateField

theorem coreInProof_89 : G.NumberFieldHeightCondition_10 := by
  intro F _ _ y q
  have hy : coreInProof_40 y ≠ 0 := fun h => by have := congrFun h 0; simp [coreInProof_40] at this
  have hq : coreInProof_40 q ≠ 0 := fun h => by have := congrFun h 0; simp [coreInProof_40] at this
  let f : Fin 11 → Fin 6 × Fin 6 :=
    ![(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(0,1),(0,2),(0,3),(0,4),(0,5)]
  have hvImpl : Core.coreInProof_22 y q = (fun a : Fin 6 × Fin 6 => coreInProof_40 y a.1 * coreInProof_40 q a.2) ∘ f := by
    funext i; fin_cases i <;> simp [Core.coreInProof_22, coreInProof_40, f]
  rw [hvImpl, ← Height.logHeight_fun_mul_eq hy hq]
  exact Height.logHeight_comp_le f _

theorem affineHeightEqZero_2 {F : Type} [Field F] [CharZero F] {x : F} (hx : ¬ IsIntegral ℚ x) : affineHeightImpl x = 0 := by
  simp [affineHeightImpl, absLogHeight₁, absMulHeight₁, hx]

theorem isIntegralHaveI : G.CharZeroAffineHeightCondition := by
  intro F _ _ x
  by_cases hx : IsIntegral ℚ x
  · haveI : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hx
    haveI : NumberField ℚ⟮x⟯ := {}
    have hg : algebraMap ℚ⟮x⟯ F (AdjoinSimple.gen ℚ x) = x := AdjoinSimple.algebraMap_gen ℚ x
    have a1 := coreInProof_30 ℚ⟮x⟯ F (algebraMap ℚ⟮x⟯ F) (AdjoinSimple.gen ℚ x)
    have a2 := coreInProof_30 ℚ⟮x⟯ F (algebraMap ℚ⟮x⟯ F) (1 - AdjoinSimple.gen ℚ x)
    have a3 := coreInProof_30 ℚ⟮x⟯ F (algebraMap ℚ⟮x⟯ F) (AdjoinSimple.gen ℚ x)⁻¹
    rw [map_sub, map_one, hg] at a2
    rw [map_inv₀, hg] at a3
    rw [hg] at a1
    have b1Impl := coreInProof_45 ℚ⟮x⟯ (AdjoinSimple.gen ℚ x)
    have b2Impl := coreInProof_45 ℚ⟮x⟯ (1 - AdjoinSimple.gen ℚ x)
    have b3Impl := coreInProof_45 ℚ⟮x⟯ (AdjoinSimple.gen ℚ x)⁻¹
    have c := Height.logHeight₁_sub_le (1 : ℚ⟮x⟯) (AdjoinSimple.gen ℚ x)
    rw [Height.logHeight₁_one, totalWeight_eq_finrank, b1Impl, b2Impl] at c
    rw [Height.logHeight₁_inv, b1Impl] at b3Impl
    have hd : (0 : ℝ) < (Module.finrank ℚ ℚ⟮x⟯ : ℝ) := by exact_mod_cast Module.finrank_pos
    constructor
    · rw [a1, a2]
      have : (Module.finrank ℚ ℚ⟮x⟯ : ℝ) * affineHeightImpl (1 - AdjoinSimple.gen ℚ x) ≤
          (Module.finrank ℚ ℚ⟮x⟯ : ℝ) * (affineHeightImpl (AdjoinSimple.gen ℚ x) + Real.log 2) := by linarith
      exact le_of_mul_le_mul_left this hd
    · rw [a1, a3]
      exact (mul_left_cancel₀ hd.ne' b3Impl).symm
  · have h1 : ¬ IsIntegral ℚ (1 - x) := fun h => hx (by
      have := (isIntegral_one (R := ℚ) (B := F)).sub h
      simpa using this)
    have h2 : ¬ IsIntegral ℚ x⁻¹ := fun h => hx (by simpa using h.inv)
    rw [affineHeightEqZero_2 hx, affineHeightEqZero_2 h1, affineHeightEqZero_2 h2]
    exact ⟨by have := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num); linarith, rfl⟩

theorem finitePlaceMkEqIff : G.NumberFieldHeightOneSpectrum_38 := by
  intro F _ _
  exact ⟨FinitePlace.mk, fun a b h => FinitePlace.mk_eq_iff.1 h,
    fun w x => by rw [FinitePlace.mk_apply, FinitePlace.norm_embedding]⟩

section Ab
variable {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))

theorem coreIffValuation_2 (x : F) : Core.numberFieldHeightOneSpectrum w x = 1 ↔ w.valuation F x = 1 := by
  rw [Core.numberFieldHeightOneSpectrum, NumberField.HeightOneSpectrum.adicAbv_def]
  exact_mod_cast WithZeroMulInt.toNNReal_eq_one_iff (w.valuation F x)
    (NumberField.HeightOneSpectrum.absNorm_ne_zero w) (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w).ne'

theorem coreIffValuation (x : F) : Core.numberFieldHeightOneSpectrum w x ≤ 1 ↔ w.valuation F x ≤ 1 := by
  rw [Core.numberFieldHeightOneSpectrum, NumberField.HeightOneSpectrum.adicAbv_def]
  exact_mod_cast WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)

theorem coreLeIdeal (x : F) (h : Core.numberFieldHeightOneSpectrum w x < 1) : Core.numberFieldHeightOneSpectrum w x ≤ (Ideal.absNorm w.asIdeal : ℝ)⁻¹ := by
  by_cases hx : x = 0
  · subst hx
    unfold Core.numberFieldHeightOneSpectrum
    rw [map_zero]; positivity
  have hvImpl : w.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have he : (1 : ℝ) < (Ideal.absNorm w.asIdeal : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w
  rw [Core.numberFieldHeightOneSpectrum, NumberField.HeightOneSpectrum.adicAbv_def, WithZeroMulInt.toNNReal_neg_apply _ hvImpl] at h ⊢
  push_cast at h ⊢
  have hn := (zpow_lt_one_iff_right₀ he).1 h
  rw [← zpow_neg_one]
  exact zpow_le_zpow_right₀ he.le (by omega)

theorem coreLeAsIdeal (m : ℤ) : Core.numberFieldHeightOneSpectrum w (m : F) ≤ 1 ∧ ((m : 𝓞 F) ∈ w.asIdeal ↔ Core.numberFieldHeightOneSpectrum w (m : F) < 1) := by
  refine ⟨NumberField.HeightOneSpectrum.adicAbv_intCast_le_one F w m, ?_⟩
  have := w.adicAbv_coe_lt_one_iff (K := F) (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w) (m : 𝓞 F)
  rw [map_intCast] at this
  exact this.symm

theorem asIdealIff_11 (p : ℕ) (hp : p.Prime) (hAevalEqPow : (p : 𝓞 F) ∈ w.asIdeal) (m : ℤ) :
    (m : 𝓞 F) ∈ w.asIdeal ↔ (p : ℤ) ∣ m := by
  constructor
  · intro hm
    by_contra hnd
    have hc : IsCoprime (p : ℤ) m := (Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.1 hp)).2 hnd
    obtain ⟨a, b, hab⟩ := hc
    have h1 : ((a * p + b * m : ℤ) : 𝓞 F) ∈ w.asIdeal := by
      push_cast
      exact w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ hAevalEqPow) (w.asIdeal.mul_mem_left _ hm)
    rw [hab] at h1
    exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using h1))
  · rintro ⟨k, rfl⟩
    push_cast
    exact w.asIdeal.mul_mem_right _ hAevalEqPow

theorem idealBound_33 (p : ℕ) (hp : p.Prime) (hAevalEqPow : (p : 𝓞 F) ∈ w.asIdeal) :
    (p : ℝ) ≤ (Ideal.absNorm w.asIdeal : ℝ) := by
  have h1 : ((Ideal.absNorm w.asIdeal : ℤ) : 𝓞 F) ∈ w.asIdeal := by
    have := Ideal.absNorm_mem w.asIdeal
    simpa using this
  have h2 := (asIdealIff_11 w p hp hAevalEqPow _).1 h1
  have h3 : p ∣ Ideal.absNorm w.asIdeal := by exact_mod_cast h2
  have h4 : 0 < Ideal.absNorm w.asIdeal := lt_trans one_pos (NumberField.HeightOneSpectrum.one_lt_absNorm w)
  exact_mod_cast Nat.le_of_dvd h4 h3

theorem valuationIffCore : ∃ O : ValuationSubring F, ∀ x : F,
      (O.valuation x ≤ 1 ↔ Core.numberFieldHeightOneSpectrum w x ≤ 1) ∧ (O.valuation x = 1 ↔ Core.numberFieldHeightOneSpectrum w x = 1) := by
  refine ⟨(w.valuation F).valuationSubring, fun x => ?_⟩
  have he := Valuation.isEquiv_valuation_valuationSubring (w.valuation F)
  exact ⟨by rw [coreIffValuation]; exact (he.le_one_iff_le_one).symm, by rw [coreIffValuation_2]; exact (he.eq_one_iff_eq_one).symm⟩

end Ab

theorem idealBound_43 : G.NumberFieldHeightOneSpectrum_35 := by
  intro F _ _ w
  exact ⟨coreIffValuation_2 w, coreIffValuation w, coreLeIdeal w, coreLeAsIdeal w, fun p hp hAevalEqPow => ⟨idealBound_33 w p hp hAevalEqPow, asIdealIff_11 w p hp hAevalEqPow⟩, valuationIffCore w⟩



end IsogenyEstimates.G.OneLtAbsNormMaxSynthPendingDepthTheory

namespace IsogenyEstimates.G

theorem coreInProof_74 : NumberFieldHeightCondition_10 := OneLtAbsNormMaxSynthPendingDepthTheory.coreInProof_89

theorem adjoinSimple_4 : CharZeroAffineHeightCondition := OneLtAbsNormMaxSynthPendingDepthTheory.isIntegralHaveI

theorem adjoinSimple_3 : NumberFieldHeightOneSpectrum_38 := OneLtAbsNormMaxSynthPendingDepthTheory.finitePlaceMkEqIff

theorem idealBound_9 : NumberFieldHeightOneSpectrum_35 := OneLtAbsNormMaxSynthPendingDepthTheory.idealBound_43

end IsogenyEstimates.G
