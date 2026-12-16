module
public import P.FaltingsHeightBounds.GaussValuationExtensions.ArithmeticAbelianHeightsCondition
public import P.FaltingsHeightBounds.NeronModels.MvPowerSeriesCoeffMul

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Dual
open scoped NNReal
open Arithmetic.AbelianHeights.Neron.LogConditionCondition

namespace ConeCondition_2

variable {E : Type} [Field E] {g : ℕ} (u : Valuation E ℝ≥0)

def algebraicIndependentIdentity (P : MvPolynomial (Fin g) E) : ℝ≥0 := P.support.sup fun d => u (P.coeff d)

theorem coeffBound_27 (P : MvPolynomial (Fin g) E) (d : Fin g →₀ ℕ) : u (P.coeff d) ≤ algebraicIndependentIdentity u P := by
  by_cases hd : d ∈ P.support
  · exact Finset.le_sup (f := fun d => u (P.coeff d)) hd
  · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero]
    exact zero_le

theorem mvPowerSeries_44 (P : MvPolynomial (Fin g) E) :
    MvPowerSeriesCoeffCondition u (P : MvPowerSeries (Fin g) E) (algebraicIndependentIdentity u P) := by
  refine ⟨fun β => by rw [MvPolynomial.coeff_coe]; exact coeffBound_27 u P β, ?_⟩
  by_cases hP : P.support.Nonempty
  · obtain ⟨d, -, hd⟩ := Finset.exists_mem_eq_sup P.support hP fun d => u (P.coeff d)
    exact ⟨d, by rw [MvPolynomial.coeff_coe]; exact hd.symm⟩
  · have h0 : P = 0 := MvPolynomial.support_eq_empty.1 (Finset.not_nonempty_iff_eq_empty.1 hP)
    subst h0
    exact ⟨0, by simp [algebraicIndependentIdentity]⟩

theorem aEqB_95 {G : MvPowerSeries (Fin g) E} {a b : ℝ≥0} (ha : MvPowerSeriesCoeffCondition u G a)
    (hb : MvPowerSeriesCoeffCondition u G b) : a = b := by
  obtain ⟨α, hα⟩ := ha.2
  obtain ⟨β, hβ⟩ := hb.2
  refine le_antisymm ?_ ?_
  · rw [← hα]
    exact hb.1 α
  · rw [← hβ]
    exact ha.1 β

theorem supportIdentity_13 (P Q : MvPolynomial (Fin g) E) : algebraicIndependentIdentity u (P * Q) = algebraicIndependentIdentity u P * algebraicIndependentIdentity u Q := by
  have h1 := mvPowerSeries_44 u (P * Q)
  rw [MvPolynomial.coe_mul] at h1
  exact aEqB_95 u h1 (mvPowerSeriesCoeffMul E ℝ≥0 g u _ _ _ _ (mvPowerSeries_44 u P) (mvPowerSeries_44 u Q))

theorem addLeMax_56 (P Q : MvPolynomial (Fin g) E) : algebraicIndependentIdentity u (P + Q) ≤ max (algebraicIndependentIdentity u P) (algebraicIndependentIdentity u Q) :=
  Finset.sup_le fun d _ => by
    rw [MvPolynomial.coeff_add]
    exact (u.map_add _ _).trans (max_le_max (coeffBound_27 u P d) (coeffBound_27 u Q d))

theorem pEqZero_40 {P : MvPolynomial (Fin g) E} (h : algebraicIndependentIdentity u P = 0) : P = 0 :=
  MvPolynomial.ext _ _ fun d => by
    rw [MvPolynomial.coeff_zero]
    have hd := coeffBound_27 u P d
    rw [h] at hd
    exact u.zero_iff.1 (nonpos_iff_eq_zero.1 hd)

def valuationMvPolynomial : Valuation (MvPolynomial (Fin g) E) ℝ≥0 where
  toFun := algebraicIndependentIdentity u
  map_zero' := by simp [algebraicIndependentIdentity]
  map_one' := by
    classical
    rw [algebraicIndependentIdentity, ← MvPolynomial.C_1, MvPolynomial.C_apply, MvPolynomial.support_monomial, if_neg one_ne_zero,
      Finset.sup_singleton, MvPolynomial.coeff_monomial, if_pos rfl, map_one]
  map_mul' := supportIdentity_13 u
  map_add_le_max' := addLeMax_56 u

end ConeCondition_2

open ConeCondition_2 in
public theorem valuationMvPolynomial_2 : ConeConditionCondition := by
  intro E F _ _ _ g T u hT hadj
  let v₀ : Valuation (MvPolynomial (Fin g) E) ℝ≥0 := valuationMvPolynomial u
  have hS : nonZeroDivisors (MvPolynomial (Fin g) E) ≤ v₀.supp.primeCompl := fun x hx => by
    rw [Ideal.mem_primeCompl_iff, Valuation.mem_supp_iff]
    exact fun h0 => nonZeroDivisors.ne_zero hx (pEqZero_40 u h0)
  let v₁ := v₀.extendToLocalization hS (FractionRing (MvPolynomial (Fin g) E))
  let φ : F ≃ₐ[E] FractionRing (MvPolynomial (Fin g) E) :=
    (hT.aevalEquivField.trans ((IntermediateField.equivOfEq hadj).trans IntermediateField.topEquiv)).symm
  refine ⟨v₁.comap (φ : F →+* FractionRing (MvPolynomial (Fin g) E)), fun P => ?_⟩
  have hφ : φ (MvPolynomial.aeval T P) = algebraMap _ _ P := by
    apply φ.symm.injective
    rw [AlgEquiv.symm_apply_apply]
    simp [φ, hT.aevalEquivField_algebraMap_apply_coe]
  show v₁ (φ (MvPolynomial.aeval T P)) = _
  rw [hφ, Valuation.extendToLocalization_apply_map_apply]
  rfl

end Arithmetic.AbelianHeights.Dual
