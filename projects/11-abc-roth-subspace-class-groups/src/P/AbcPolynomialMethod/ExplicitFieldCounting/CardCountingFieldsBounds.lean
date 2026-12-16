import P.AbcPolynomialMethod.ExplicitFieldCounting.BirationalData
import P.AbcPolynomialMethod.ExplicitFieldCounting.Top

section

noncomputable section

namespace ExplicitBounds.CountingFieldsBounds.TowerConstants
open Arithmetic Arithmetic.V
namespace MvPolynomialBoundedDegreeCondition_22
open MvPolynomial Arithmetic.V.EffectiveForm

theorem aevalIdentity_553 {σ : Type} (e : σ → ℤ) (f : MvPolynomial σ ℤ) :
    aeval (fun l => (e l : ℚ)) f = ((aeval e f : ℤ) : ℚ) := by
  have h := aeval_algebraMap_apply (B := ℚ) e f
  simpa [Function.comp_def] using h

theorem aevalIdentity_697 {σ : Type} (e : σ → ℤ) (f : MvPolynomial σ ℤ) :
    aeval (fun l => (e l : ℝ)) f = ((aeval e f : ℤ) : ℝ) := by
  have h := aeval_algebraMap_apply (B := ℝ) e f
  simpa [Function.comp_def] using h

theorem aevalLeExp_3 {σ : Type} {c : ℕ} {f : MvPolynomial σ ℤ} (hf : Bounded c f) {L : ℝ}
    (hL : 0 ≤ L)
    {x : σ → ℝ} (hx : ∀ l, |x l| ≤ Real.exp L) : |aeval x f| ≤ Real.exp (c * (L + 1)) := by
  have hE : 1 ≤ Real.exp L := Real.one_le_exp hL
  have hmonImpl : ∀ d ∈ f.support, |∏ i ∈ d.support, x i ^ d i| ≤ Real.exp L ^ c := by
    intro d hd
    rw [Finset.abs_prod]
    calc (∏ i ∈ d.support, |x i ^ d i|) ≤ ∏ i ∈ d.support, Real.exp L ^ d i :=
          Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => by
            rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hx i) _)
      _ = Real.exp L ^ (∑ i ∈ d.support, d i) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ Real.exp L ^ c := pow_le_pow_right₀ hE ((le_totalDegree hd).trans hf.1)
  have hsum : (∑ d ∈ f.support, |((f.coeff d : ℤ) : ℝ)|) ≤ 2 ^ c := by
    have h2 : ((∑ d ∈ f.support, (f.coeff d).natAbs : ℕ) : ℝ) ≤ 2 ^ c := by exact_mod_cast hf.2
    simpa [Nat.cast_sum, Nat.cast_natAbs, Int.cast_abs] using h2
  calc |aeval x f| = |∑ d ∈ f.support, (f.coeff d : ℝ) * ∏ i ∈ d.support, x i ^ d i| := by
        rw [aeval_def, eval₂_eq]; simp only [algebraMap_int_eq, eq_intCast]
    _ ≤ ∑ d ∈ f.support, |(f.coeff d : ℝ)| * Real.exp L ^ c := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd => ?_)
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hmonImpl d hd) (abs_nonneg _)
    _ = (∑ d ∈ f.support, |(f.coeff d : ℝ)|) * Real.exp L ^ c := by rw [Finset.sum_mul]
    _ ≤ 2 ^ c * Real.exp L ^ c := mul_le_mul_of_nonneg_right hsum (by positivity)
    _ ≤ Real.exp 1 ^ c * Real.exp L ^ c := by
        gcongr; linarith [Real.add_one_le_exp (1 : ℝ)]
    _ = Real.exp (c * (L + 1)) := by
        rw [← mul_pow, ← Real.exp_add, ← Real.exp_nat_mul, add_comm 1 L]

theorem countingFieldsBoundsLeExp {c : ℕ} {L Λ : ℝ} (hL : 0 ≤ L) (hΛ : 0 ≤ Λ) :
    (2 * ((CountingFieldsBounds.DecideEqTrueAbsExpSubOneLeTheory.top c L Λ : ℝ) + 1) + 1) ≤ (4 * c * (L + 1) + 3) * Real.exp Λ :=
        by
  have hE : 1 ≤ Real.exp Λ := Real.one_le_exp hΛ
  have hN : (CountingFieldsBounds.DecideEqTrueAbsExpSubOneLeTheory.top c L Λ : ℝ) ≤ 2 * Real.exp Λ * (c * (L + 1)) :=
      Nat.floor_le (by positivity)
  have hc : (0 : ℝ) ≤ c * (L + 1) := by positivity
  nlinarith

end MvPolynomialBoundedDegreeCondition_22

open MvPolynomial Arithmetic.V.EffectiveForm MvPolynomialBoundedDegreeCondition_22

theorem cardCountingFieldsBounds : MvPolynomialBoundedDegreeCondition_22 := by
  classical
  intro c σ Φ _ ξ L Λ hξ hL0Impl hΛ
  refine ⟨Fintype.card (Φ → Option (Bool × Fin (CountingFieldsBounds.DecideEqTrueAbsExpSubOneLeTheory.top c L Λ + 1))),
    fun e => Fintype.equivFin _ fun i =>
        CountingFieldsBounds.DecideEqTrueAbsExpSubOneLeTheory.famBox_2 (CountingFieldsBounds.DecideEqTrueAbsExpSubOneLeTheory.top c L Λ) Λ (aeval e (ξ i)), ?_,
            ?_⟩
  · have hC : Fintype.card (Φ → Option (Bool × Fin (CountingFieldsBounds.DecideEqTrueAbsExpSubOneLeTheory.top c L Λ + 1))) =
        (2 * (CountingFieldsBounds.DecideEqTrueAbsExpSubOneLeTheory.top c L Λ + 1) + 1) ^ Fintype.card Φ := by
      rw [Fintype.card_fun, Fintype.card_option, Fintype.card_prod, Fintype.card_bool,
          Fintype.card_fin]
    rw [hC]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (countingFieldsBoundsLeExp hL0Impl hΛ) _
  · intro e e' prodMulDistribHprod hcell i
    have hlab := congrFun ((Fintype.equivFin _).injective hcell) i
    have hb : ∀ x : σ → ℤ, (∀ l, |(x l : ℝ)| ≤ Real.exp L) →
        |((aeval x (ξ i) : ℤ) : ℝ)| ≤ Real.exp (c * (L + 1)) := fun x hx => by
      rw [← aevalIdentity_697]; exact aevalLeExp_3 (hξ i) hL0Impl hx
    rw [aevalIdentity_553, aevalIdentity_553]
    push_cast
    exact CountingFieldsBounds.DecideEqTrueAbsExpSubOneLeTheory.expH0 hΛ (hb e fun l => (prodMulDistribHprod l).1)
        (hb e' fun l => (prodMulDistribHprod l).2) hlab

end ExplicitBounds.CountingFieldsBounds.TowerConstants
