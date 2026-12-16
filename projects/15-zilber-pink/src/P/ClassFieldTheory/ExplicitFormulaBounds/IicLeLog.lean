import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ExplicitFormulaBounds.IsGreatestIsSquare
import P.ClassFieldTheory.ExplicitFormulaBounds.CardValuationSubringCondition
import P.ClassFieldTheory.ExplicitFormulaBounds.AnalyticOrderNatAtCore
import P.ClassFieldTheory.ExplicitFormulaBounds.IicEqSum
import P.ClassFieldTheory.ExplicitFormulaBounds.SumLeLog
import P.ClassFieldTheory.ExplicitFormulaBounds.SumLeLog2
import P.ClassFieldTheory.ExplicitFormulaBounds.VonMangoldtArithmeticFunction
import P.ClassFieldTheory.ExplicitFormulaBounds.CoreLeLog2
import P.ClassFieldTheory.ExplicitFormulaBounds.CoreLeMul
import P.ClassFieldTheory.ExplicitFormulaBounds.CoreLeMin
import P.ClassFieldTheory.ExplicitFormulaBounds.CoreLeLog4
import P.ClassFieldTheory.ExplicitFormulaBounds.CoreIdentity
import P.ClassFieldTheory.ExplicitFormulaBounds.CoreLeLog
import P.ClassFieldTheory.ExplicitFormulaBounds.LSeriesLeMul
import P.ClassFieldTheory.ExplicitFormulaBounds.NormBound2

namespace DeductionImpl
namespace VonMangoldtArithmeticFunctionTheory

open Complex

private theorem summableGtAnalyticOrderNatAt_4 (F : ℂ → ℂ) (hd : Differentiable ℂ F) (hG : Core.ExpCondition_7 F)
    (hz : ∀ s : ℂ, F s = 0 → s.re = 1 / 2) (g : ℂ → ℝ) (C : ℝ)
    (hg0 : ∀ ρ : ℂ, F ρ = 0 → 0 ≤ g ρ) (hg : ∀ ρ : ℂ, F ρ = 0 → g ρ ≤ C * (1 / (1 + ρ.im ^ 2))) :
    Summable (fun ρ : {ρ : ℂ // F ρ = 0} => (analyticOrderNatAt F (ρ : ℂ) : ℝ) * g ρ) := by
  refine Summable.of_nonneg_of_le (fun ρ => mul_nonneg (by positivity) (hg0 ρ ρ.2)) (fun ρ => ?_)
    ((summableGtAnalyticOrderNatAt_3 F hd hG hz).mul_left C)
  have h1 := mul_le_mul_of_nonneg_left (hg ρ ρ.2)
    (by positivity : (0 : ℝ) ≤ (analyticOrderNatAt F (ρ : ℂ) : ℝ))
  calc _ ≤ _ := h1
    _ = C * ((analyticOrderNatAt F (ρ : ℂ) : ℝ) * (1 / (1 + (ρ : ℂ).im ^ 2))) := by ring

private theorem coreBound_4 (F : ℂ → ℂ) (g g' : ℂ → ℝ) (hg0 : ∀ ρ : ℂ, F ρ = 0 → 0 ≤ g ρ)
    (hgg : ∀ ρ : ℂ, F ρ = 0 → g ρ ≤ g' ρ)
    (hs : Summable (fun ρ : {ρ : ℂ // F ρ = 0} => (analyticOrderNatAt F (ρ : ℂ) : ℝ) * g' ρ)) :
    Core.analyticOrderNatAtInProof F g ≤ Core.analyticOrderNatAtInProof F g' := by
  have hle : ∀ ρ : {ρ : ℂ // F ρ = 0}, (analyticOrderNatAt F (ρ : ℂ) : ℝ) * g ρ ≤
      (analyticOrderNatAt F (ρ : ℂ) : ℝ) * g' ρ :=
    fun ρ => mul_le_mul_of_nonneg_left (hgg ρ ρ.2) (by positivity)
  exact Summable.tsum_le_tsum hle
    (Summable.of_nonneg_of_le (fun ρ => mul_nonneg (by positivity) (hg0 ρ ρ.2)) hle hs) hs

private theorem powLeNorm_8 (ρ : ℂ) (hρ : ρ.re = 1 / 2) : (1 + ρ.im ^ 2) / 4 ≤ ‖ρ‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, hρ]
  nlinarith [sq_nonneg ρ.im]

private theorem expLeRexp (ρ : ℂ) : 3 / 2 / ((3 / 2) ^ 2 + ρ.im ^ 2) ≤ 3 / 2 * (1 / (1 + ρ.im ^ 2)) := by
  rw [mul_one_div]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith [sq_nonneg ρ.im])

private theorem iicIdentity_6 {ι : Type*} (S : Finset ι) (w : ι → ℂ) (c : ι → ℕ → ℂ) (N : ℕ) (z : ℂ) :
    ∑ n ∈ Finset.Iic N, (∑ j ∈ S, w j * c j n) * (z - n) =
      ∑ j ∈ S, w j * ∑ n ∈ Finset.Iic N, c j n * (z - n) := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun n _ => by ring))

private theorem mulEqSupport_2 {ι : Type*} (S : Finset ι) (w R R' μ : ι → ℂ) (h t : ℂ) :
    (∑ j ∈ S, w j * R' j - ∑ j ∈ S, w j * R j) - h * (∑ j ∈ S, w j * μ j) * t =
      ∑ j ∈ S, w j * ((R' j - R j) - h * μ j * t) := by
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun j _ => by ring)

private theorem coreLeLog_6 {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) (c : ι → ℕ → ℂ)
    (m a b : ι → ℕ) (Q : ι → ℝ)
    (hF : ∀ j ∈ S, Core.DifferentiableExpCondition_3 (F j) (c j) (m j) (a j) (b j) (Q j))
    (hsym : Core.CardValuationSubringCondition (fun s => ∏ j ∈ S, F j s)) :
    ∑ j ∈ S, Core.analyticOrderNatAtInProof (F j) (fun ρ => 1 / ‖ρ * (ρ + 1)‖) ≤
      (∑ j ∈ S, Real.log (Q j)) + 3 * (∑ j ∈ S, ((a j + b j : ℕ) : ℝ)) +
        3 * (∑ j ∈ S, (m j : ℝ)) := by
  have hP := coreLeLog S F c m a b Q hF hsym (3 / 2) (by norm_num)
  have hj : ∀ j ∈ S, Core.analyticOrderNatAtInProof (F j) (fun ρ => 1 / ‖ρ * (ρ + 1)‖) ≤
      2 * Core.analyticOrderNatAtInProof (F j) (fun ρ => 3 / 2 / ((3 / 2) ^ 2 + ρ.im ^ 2)) := by
    intro j hjSImpl
    obtain ⟨hd, hG, hz, -⟩ := hF j hjSImpl
    have hs := summableGtAnalyticOrderNatAt_4 (F j) hd hG hz (fun ρ => 3 / 2 / ((3 / 2) ^ 2 + ρ.im ^ 2)) (3 / 2)
      (fun ρ _ => by positivity) (fun ρ _ => expLeRexp ρ)
    calc Core.analyticOrderNatAtInProof (F j) (fun ρ => 1 / ‖ρ * (ρ + 1)‖)
        ≤ Core.analyticOrderNatAtInProof (F j) (fun ρ => 2 * (3 / 2 / ((3 / 2) ^ 2 + ρ.im ^ 2))) :=
          coreBound_4 _ _ _ (fun ρ _ => by positivity) (fun ρ hρ => Core.normLePow_11 ρ (hz ρ hρ))
            ((hs.mul_left 2).congr (fun ρ => by ring))
      _ = 2 * Core.analyticOrderNatAtInProof (F j) (fun ρ => 3 / 2 / ((3 / 2) ^ 2 + ρ.im ^ 2)) := by
          unfold Core.analyticOrderNatAtInProof
          rw [← tsum_mul_left]
          congr 1
          funext ρ
          ring
  have hA : 0 ≤ ∑ j ∈ S, ((a j + b j : ℕ) : ℝ) := Finset.sum_nonneg (fun j _ => by positivity)
  have hM : 0 ≤ ∑ j ∈ S, (m j : ℝ) := Finset.sum_nonneg (fun j _ => by positivity)
  have differentiableOnEqExp : Real.log ((3 / 2 + 3 / 2) / (2 * Real.pi)) < 0 :=
    Real.log_neg (by positivity) (by rw [div_lt_one (by positivity)]; linarith [Real.pi_gt_three])
  have hvImpl : arithmeticFunctionVonMangoldt (1 / 2 + 3 / 2) ≤ 11 / 10 := arithmeticFunctionVonMangoldtLe _ (by norm_num)
  have hX := mul_le_mul_of_nonneg_left
    (by linarith : Real.log ((3 / 2 + 3 / 2) / (2 * Real.pi)) / 2 + arithmeticFunctionVonMangoldt (1 / 2 + 3 / 2) ≤ 11 / 10) hA
  have hnum : (1 : ℝ) / (3 / 2 + 1 / 2) + 1 / (3 / 2 - 1 / 2) = 3 / 2 := by norm_num
  rw [hnum] at hP
  calc ∑ j ∈ S, Core.analyticOrderNatAtInProof (F j) (fun ρ => 1 / ‖ρ * (ρ + 1)‖)
      ≤ ∑ j ∈ S, 2 * Core.analyticOrderNatAtInProof (F j) (fun ρ => 3 / 2 / ((3 / 2) ^ 2 + ρ.im ^ 2)) :=
        Finset.sum_le_sum hj
    _ = 2 * ∑ j ∈ S, Core.analyticOrderNatAtInProof (F j) (fun ρ => 3 / 2 / ((3 / 2) ^ 2 + ρ.im ^ 2)) := by
        rw [Finset.mul_sum]
    _ ≤ _ := by nlinarith [hP, hX]

private theorem iicLeLog_7 (F : ℂ → ℂ) (c : ℕ → ℂ) (m a b : ℕ) (Q : ℝ)
    (hF : Core.DifferentiableExpCondition_3 F c m a b Q) (x h T : ℝ) (hx : 2 ≤ x) (hh : 0 < h) (coefficientNormInProof : 1 ≤ T)
    (hT : 2 * (x + h) / h ≤ T) :
    ‖(∑ n ∈ Finset.Iic ⌊x + h⌋₊, c n * (((x + h : ℝ) : ℂ) - n) -
        ∑ n ∈ Finset.Iic ⌊x⌋₊, c n * ((x : ℂ) - n)) -
      (h : ℂ) * (m : ℂ) * ((x + h / 2 - 3 / 2 : ℝ) : ℂ)‖ ≤
      h * ((m : ℝ) * (Real.log (x + h) + 1) + ((a + b : ℕ) : ℝ) * (Real.log (x + h) + 3 / 2) +
        √(x + h) * Core.analyticOrderNatAtInProof F (fun ρ => min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2)) +
        4 * Core.analyticOrderNatAtInProof F (fun ρ => 1 / ‖ρ * (ρ + 1)‖)) := by
  obtain ⟨hd, hG, hz, -⟩ := id hF
  have hG' : Core.ExpCondition_7 F := hG
  have h2 : F 2 ≠ 0 := fun h0 => by
    have := hz 2 h0
    norm_num at this
  have hxh : 2 ≤ x + h := by linarith
  have hxy : x ≤ x + h := by linarith
  have hT0Impl : 0 ≤ T := by linarith
  rw [Core.iicEqSum F c m a b Q hF (x + h) hxh, Core.iicEqSum F c m a b Q hF x hx]
  have hS : ∀ z : ℝ, 2 ≤ z → Summable (fun ρ : {ρ : ℂ // F ρ = 0} =>
      (analyticOrderNatAt F (ρ : ℂ) : ℂ) * Core.coreInProof_7 z ρ) := fun z hz2 =>
    Core.summableGtAnalyticOrderNatAt_2 F hd hG' 2 h2 (Core.coreInProof_7 z) _
      (fun ρ hρ => Core.TsumDivConstTsumSubTheory.normBoundInProof_71 z hz2 ρ (hz ρ hρ))
  have hZImpl : Core.sumLePow F (Core.coreInProof_7 (x + h)) - Core.sumLePow F (Core.coreInProof_7 x) =
      Core.sumLePow F (fun ρ => Core.coreInProof_7 (x + h) ρ - Core.coreInProof_7 x ρ) := by
    unfold Core.sumLePow
    rw [← (hS _ hxh).tsum_sub (hS _ hx)]
    congr 1
    funext ρ
    ring
  have h1 : Core.coreInProof_7 (x + h) 1 - Core.coreInProof_7 x 1 = (h : ℂ) * ((x + h / 2 - 3 / 2 : ℝ) : ℂ) := by
    rw [coreEqAdd x (x + h) hx hxy]
    push_cast
    ring
  have key : ∀ colIdentityMemValuationSubring P1' P0 hKeyP1 E E' O O' Z Z' : ℂ, P1' - colIdentityMemValuationSubring = (h : ℂ) * ((x + h / 2 - 3 / 2 : ℝ) : ℂ) →
      ((m : ℂ) * (P1' + hKeyP1) - (a : ℂ) * E' - (b : ℂ) * O' - Z') -
        ((m : ℂ) * (colIdentityMemValuationSubring + P0) - (a : ℂ) * E - (b : ℂ) * O - Z) -
        (h : ℂ) * (m : ℂ) * ((x + h / 2 - 3 / 2 : ℝ) : ℂ) =
      (m : ℂ) * (hKeyP1 - P0) - (a : ℂ) * (E' - E) - (b : ℂ) * (O' - O) - (Z' - Z) := by
    intro colIdentityMemValuationSubring P1' P0 hKeyP1 E E' O O' Z Z' H
    linear_combination (m : ℂ) * H
  rw [key _ _ _ _ _ _ _ _ _ _ h1, hZImpl]
  have hM0Impl : ‖Core.coreInProof_7 (x + h) 0 - Core.coreInProof_7 x 0‖ ≤ h * (Real.log (x + h) + 1) := by
    have := coreLeLog_4 x (x + h) hx hxy
    rwa [add_sub_cancel_left] at this
  have hE : ‖∑' k : ℕ, Core.coreInProof_7 (x + h) (-(2 * (k : ℂ))) - ∑' k : ℕ, Core.coreInProof_7 x (-(2 * (k : ℂ)))‖ ≤
      h * (Real.log (x + h) + 1) := by
    have := coreLeLog_3 x (x + h) hx hxy
    rwa [add_sub_cancel_left] at this
  have hO : ‖∑' k : ℕ, Core.coreInProof_7 (x + h) (-(2 * (k : ℂ) + 1)) -
      ∑' k : ℕ, Core.coreInProof_7 x (-(2 * (k : ℂ) + 1))‖ ≤ 3 / 2 * h := by
    have := coreLeMul x (x + h) hx hxy
    rwa [add_sub_cancel_left] at this

  have hmn0 : ∀ ρ : ℂ, F ρ = 0 → 0 ≤ min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2) :=
    fun ρ _ => le_min (by positivity) (div_nonneg hT0Impl (sq_nonneg _))
  have hMinEqBy_3 : ∀ ρ : ℂ, F ρ = 0 → min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2) ≤ 4 * T * (1 / (1 + ρ.im ^ 2)) := by
    intro ρ hρ
    have hq := powLeNorm_8 ρ (hz ρ hρ)
    calc min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2) ≤ T / ‖ρ‖ ^ 2 := min_le_right _ _
      _ ≤ T / ((1 + ρ.im ^ 2) / 4) := div_le_div_of_nonneg_left hT0Impl (by positivity) hq
      _ = 4 * T * (1 / (1 + ρ.im ^ 2)) := by field_simp
  have hNormIdentity_43 : ∀ ρ : ℂ, F ρ = 0 → 0 ≤ 1 / ‖ρ * (ρ + 1)‖ := fun ρ _ => by positivity
  have hNormEqBy_36 : ∀ ρ : ℂ, F ρ = 0 → 1 / ‖ρ * (ρ + 1)‖ ≤ 3 * (1 / (1 + ρ.im ^ 2)) := by
    intro ρ hρ
    calc 1 / ‖ρ * (ρ + 1)‖ ≤ 2 * ((3 / 2) / ((3 / 2) ^ 2 + ρ.im ^ 2)) := Core.normLePow_11 ρ (hz ρ hρ)
      _ ≤ 2 * (3 / 2 * (1 / (1 + ρ.im ^ 2))) := by gcongr; exact expLeRexp ρ
      _ = 3 * (1 / (1 + ρ.im ^ 2)) := by ring
  have hsmImpl := summableGtAnalyticOrderNatAt_4 F hd hG' hz _ _ hmn0 hMinEqBy_3
  have hsi := summableGtAnalyticOrderNatAt_4 F hd hG' hz _ _ hNormIdentity_43 hNormEqBy_36
  have hΔ : ∀ ρ : ℂ, F ρ = 0 → ‖Core.coreInProof_7 (x + h) ρ - Core.coreInProof_7 x ρ‖ ≤
      h * (√(x + h) * min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2) + 4 / ‖ρ * (ρ + 1)‖) := by
    intro ρ hρ
    refine (coreLeMin x h hx hh ρ (hz ρ hρ)).trans ?_
    refine mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left
      (min_le_min_left _ (div_le_div_of_nonneg_right hT (sq_nonneg _))) (Real.sqrt_nonneg _)) _) hh.le
  have hlinImpl : Core.analyticOrderNatAtInProof F (fun ρ => h * (√(x + h) * min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2) + 4 / ‖ρ * (ρ + 1)‖)) =
      h * (√(x + h) * Core.analyticOrderNatAtInProof F (fun ρ => min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2)) +
        4 * Core.analyticOrderNatAtInProof F (fun ρ => 1 / ‖ρ * (ρ + 1)‖)) := by
    unfold Core.analyticOrderNatAtInProof
    calc _ = ∑' ρ : {ρ : ℂ // F ρ = 0}, ((h * √(x + h)) * ((analyticOrderNatAt F (ρ : ℂ) : ℝ) *
          min (1 / ‖(ρ : ℂ)‖) (T / ‖(ρ : ℂ)‖ ^ 2)) + (4 * h) * ((analyticOrderNatAt F (ρ : ℂ) : ℝ) *
          (1 / ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖))) := tsum_congr (fun ρ => by ring)
      _ = _ := by
          rw [(hsmImpl.mul_left _).tsum_add (hsi.mul_left _), tsum_mul_left, tsum_mul_left]
          ring
  have hsbImpl : Summable (fun ρ : {ρ : ℂ // F ρ = 0} => (analyticOrderNatAt F (ρ : ℂ) : ℝ) *
      (h * (√(x + h) * min (1 / ‖(ρ : ℂ)‖) (T / ‖(ρ : ℂ)‖ ^ 2) + 4 / ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖))) :=
    ((hsmImpl.mul_left (h * √(x + h))).add (hsi.mul_left (4 * h))).congr (fun ρ => by ring)
  have hzb : ‖Core.sumLePow F (fun ρ => Core.coreInProof_7 (x + h) ρ - Core.coreInProof_7 x ρ)‖ ≤
      h * (√(x + h) * Core.analyticOrderNatAtInProof F (fun ρ => min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2)) +
        4 * Core.analyticOrderNatAtInProof F (fun ρ => 1 / ‖ρ * (ρ + 1)‖)) := by
    rw [← hlinImpl]
    exact (Core.normBoundInProof_41 F _).trans (coreBound_4 F _ _ (fun ρ _ => norm_nonneg _) hΔ hsbImpl)
  have hL : 0 ≤ Real.log (x + h) := Real.log_nonneg (by linarith)
  calc _ ≤ ‖(m : ℂ) * (Core.coreInProof_7 (x + h) 0 - Core.coreInProof_7 x 0)‖ +
        ‖(a : ℂ) * (∑' k : ℕ, Core.coreInProof_7 (x + h) (-(2 * (k : ℂ))) - ∑' k : ℕ, Core.coreInProof_7 x (-(2 * (k : ℂ))))‖ +
        ‖(b : ℂ) * (∑' k : ℕ, Core.coreInProof_7 (x + h) (-(2 * (k : ℂ) + 1)) -
          ∑' k : ℕ, Core.coreInProof_7 x (-(2 * (k : ℂ) + 1)))‖ +
        ‖Core.sumLePow F (fun ρ => Core.coreInProof_7 (x + h) ρ - Core.coreInProof_7 x ρ)‖ :=
        (norm_sub_le _ _).trans (add_le_add_left ((norm_sub_le _ _).trans
          (add_le_add_left (norm_sub_le _ _) _)) _)
    _ ≤ (m : ℝ) * (h * (Real.log (x + h) + 1)) + (a : ℝ) * (h * (Real.log (x + h) + 1)) +
        (b : ℝ) * (3 / 2 * h) + h * (√(x + h) * Core.analyticOrderNatAtInProof F (fun ρ => min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2)) +
        4 * Core.analyticOrderNatAtInProof F (fun ρ => 1 / ‖ρ * (ρ + 1)‖)) := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast]
        gcongr
    _ ≤ _ := by
        push_cast
        nlinarith [mul_nonneg (Nat.cast_nonneg a : (0 : ℝ) ≤ a) hh.le,
          mul_nonneg (mul_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b) hh.le) hL]

theorem iicLeLog_2 {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) (c : ι → ℕ → ℂ)
    (m a b : ι → ℕ) (Q : ι → ℝ)
    (hF : ∀ j ∈ S, Core.DifferentiableExpCondition_3 (F j) (c j) (m j) (a j) (b j) (Q j))
    (hsym : Core.CardValuationSubringCondition (fun s => ∏ j ∈ S, F j s)) (w : ι → ℂ) (ω : ℝ)
    (hw : ∀ j ∈ S, ‖w j‖ ≤ ω) (x h T : ℝ) (hx : 2 ≤ x) (hh : 0 < h) (coefficientNormInProof : 1 ≤ T)
    (hT : 2 * (x + h) / h ≤ T) :
    ‖(∑ n ∈ Finset.Iic ⌊x + h⌋₊, (∑ j ∈ S, w j * c j n) * (((x + h : ℝ) : ℂ) - n) -
        ∑ n ∈ Finset.Iic ⌊x⌋₊, (∑ j ∈ S, w j * c j n) * ((x : ℂ) - n)) -
      (h : ℂ) * (∑ j ∈ S, w j * (m j : ℂ)) * ((x + h / 2 - 3 / 2 : ℝ) : ℂ)‖ ≤
      h * ω * (√(x + h) * factorialInProof_11 (∑ j ∈ S, Real.log (Q j)) (∑ j ∈ S, ((a j + b j : ℕ) : ℝ)) (∑ j ∈ S, (m j : ℝ)) T +
        4 * ((∑ j ∈ S, Real.log (Q j)) + 3 * (∑ j ∈ S, ((a j + b j : ℕ) : ℝ)) +
          3 * (∑ j ∈ S, (m j : ℝ))) +
        (∑ j ∈ S, (m j : ℝ)) * (Real.log (x + h) + 1) +
        (∑ j ∈ S, ((a j + b j : ℕ) : ℝ)) * (Real.log (x + h) + 3 / 2)) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨j0Impl, hj0⟩
  · simp [factorialInProof_11]
  have hω : 0 ≤ ω := (norm_nonneg _).trans (hw j0Impl hj0)
  rw [iicIdentity_6 S w c _ _, iicIdentity_6 S w c _ _]
  have e := mulEqSupport_2 S w (fun j => ∑ n ∈ Finset.Iic ⌊x⌋₊, c j n * ((x : ℂ) - n))
    (fun j => ∑ n ∈ Finset.Iic ⌊x + h⌋₊, c j n * (((x + h : ℝ) : ℂ) - n)) (fun j => (m j : ℂ)) (h : ℂ)
    ((x + h / 2 - 3 / 2 : ℝ) : ℂ)
  beta_reduce at e
  rw [e]
  have hB := fun j (hj : j ∈ S) => iicLeLog_7 (F j) (c j) (m j) (a j) (b j) (Q j) (hF j hj) x h T hx hh coefficientNormInProof hT
  have hZ1 := coreLeLog_5 S F c m a b Q hF hsym T coefficientNormInProof
  have hZ2 := coreLeLog_6 S F c m a b Q hF hsym
  calc _ ≤ ∑ j ∈ S, ‖w j * ((∑ n ∈ Finset.Iic ⌊x + h⌋₊, c j n * (((x + h : ℝ) : ℂ) - n) -
          ∑ n ∈ Finset.Iic ⌊x⌋₊, c j n * ((x : ℂ) - n)) - (h : ℂ) * (m j : ℂ) * ((x + h / 2 - 3 / 2 : ℝ) : ℂ))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ j ∈ S, ω * (h * ((m j : ℝ) * (Real.log (x + h) + 1) +
          ((a j + b j : ℕ) : ℝ) * (Real.log (x + h) + 3 / 2) +
          √(x + h) * Core.analyticOrderNatAtInProof (F j) (fun ρ => min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2)) +
          4 * Core.analyticOrderNatAtInProof (F j) (fun ρ => 1 / ‖ρ * (ρ + 1)‖))) := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        rw [norm_mul]
        exact mul_le_mul (hw j hj) (hB j hj) (norm_nonneg _) hω
    _ = h * ω * ((∑ j ∈ S, (m j : ℝ)) * (Real.log (x + h) + 1) +
          (∑ j ∈ S, ((a j + b j : ℕ) : ℝ)) * (Real.log (x + h) + 3 / 2) +
          √(x + h) * ∑ j ∈ S, Core.analyticOrderNatAtInProof (F j) (fun ρ => min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2)) +
          4 * ∑ j ∈ S, Core.analyticOrderNatAtInProof (F j) (fun ρ => 1 / ‖ρ * (ρ + 1)‖)) := by
        rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by ring)
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hh.le hω)
        nlinarith [mul_le_mul_of_nonneg_left hZ1 (Real.sqrt_nonneg (x + h))]

end VonMangoldtArithmeticFunctionTheory
end DeductionImpl
