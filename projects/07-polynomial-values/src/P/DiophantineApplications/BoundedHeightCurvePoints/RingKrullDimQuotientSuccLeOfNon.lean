module
public import P.DiophantineApplications.BoundedHeightCurvePoints.ArithmeticConditionCondition
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.KrullDimension.Field

@[expose] public section

noncomputable section
namespace Arithmetic.IntegerPointCounting.MvPolynomialPolynomialConstBallData
open Polynomial

namespace RingKrullDimMvPolynomialCondition

theorem zModEqG_2 (G : ℚ[X][X]) :
    MvPolynomial.aeval (![Polynomial.C Polynomial.X, Polynomial.X] : Fin 2 → ℚ[X][X]) (zMod_33 G) = G := by
  unfold zMod_33
  have h := Polynomial.hom_eval₂ G (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
    (MvPolynomial.aeval (![Polynomial.C Polynomial.X, Polynomial.X] : Fin 2 → ℚ[X][X])).toRingHom
    (MvPolynomial.X 1)
  have hC : ((MvPolynomial.aeval (![Polynomial.C Polynomial.X, Polynomial.X] : Fin 2 → ℚ[X][X])).toRingHom.comp
      (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))) = Polynomial.C := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_ <;> simp
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h hC
  rw [h, hC]
  simp

theorem zModNeZero_34 {G : ℚ[X][X]} (hG : G ≠ 0) : zMod_33 G ≠ 0 := by
  intro h
  apply hG
  rw [← zModEqG_2 G, h, map_zero]

theorem ringKrullDimIdentity : ringKrullDim (MvPolynomial (Fin 2) ℚ) = 2 := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
  simp

end RingKrullDimMvPolynomialCondition

open RingKrullDimMvPolynomialCondition in
theorem ringKrullDimQuotientSuccLeOfNon : RingKrullDimMvPolynomialCondition := by
  intro G hG
  have h := ringKrullDim_quotient_succ_le_of_nonZeroDivisor
    (mem_nonZeroDivisors_of_ne_zero (zModNeZero_34 hG))
  rw [ringKrullDimIdentity] at h
  generalize ringKrullDim (MvPolynomial (Fin 2) ℚ ⧸ Ideal.span {zMod_33 G}) = d at h ⊢
  induction d using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe a =>
    have ha : a + 1 ≤ 2 := WithBot.coe_le_coe.mp h
    have hb : a ≤ 1 := (ENat.add_le_add_iff_right ENat.one_ne_top).mp (by rwa [one_add_one_eq_two])
    exact_mod_cast hb

end Arithmetic.IntegerPointCounting.MvPolynomialPolynomialConstBallData
