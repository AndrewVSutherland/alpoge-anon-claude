import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ExplicitFormulaBounds.IsGreatestIsSquare
import P.ClassFieldTheory.ExplicitFormulaBounds.CardValuationSubringCondition
import P.ClassFieldTheory.ExplicitFormulaBounds.AnalyticOrderNatAtCore
import P.ClassFieldTheory.ExplicitFormulaBounds.VonMangoldtArithmeticFunction
import P.ClassFieldTheory.ExplicitFormulaBounds.CoreIdentity
import P.ClassFieldTheory.ExplicitFormulaBounds.MinLeIntegral
import P.ClassFieldTheory.ExplicitFormulaBounds.CoreLeLog3
import P.ClassFieldTheory.ExplicitFormulaBounds.CoreLeLog
import P.ClassFieldTheory.ExplicitFormulaBounds.LSeriesLeMul

namespace DeductionImpl
namespace VonMangoldtArithmeticFunctionTheory

open Complex

private lemma minLeIntegral_2 (T : ℝ) (hT : 1 ≤ T) (ρ : ℂ) (hρ : ρ.re = 1 / 2) :
    min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2) ≤
      2 / Real.pi * (∫ α in (1 : ℝ)..(2 * T), 1 / (α ^ 2 + ρ.im ^ 2)) +
        8 / Real.pi * ((3 / 2) / ((3 / 2) ^ 2 + ρ.im ^ 2)) +
        4 / Real.pi * ((2 * T) / ((2 * T) ^ 2 + ρ.im ^ 2)) := by
  have h2 : ‖ρ‖ ^ 2 = 1 / 4 + ρ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hρ]; ring
  have h1 : ‖ρ‖ = √(1 / 4 + ρ.im ^ 2) := by
    rw [← h2, Real.sqrt_sq (norm_nonneg _)]
  rw [h2, h1]
  have hk := minLeIntegral T (2 * T) ρ.im hT le_rfl
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have hd : (9 / 4 + ρ.im ^ 2) ≠ 0 := by positivity
  have hd' : ((3 / 2) ^ 2 + ρ.im ^ 2 : ℝ) ≠ 0 := by positivity
  have e : 12 / (Real.pi * (9 / 4 + ρ.im ^ 2)) =
      8 / Real.pi * ((3 / 2) / ((3 / 2) ^ 2 + ρ.im ^ 2)) := by
    field_simp; ring
  linarith

private lemma integralLePow (T γ : ℝ) (hT : 1 ≤ T) :
    (∫ α in (1 : ℝ)..(2 * T), 1 / (α ^ 2 + γ ^ 2)) ≤ (2 * T - 1) * (1 / (1 + γ ^ 2)) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1 : ℝ)) (b := 2 * T)
    (C := 1 / (1 + γ ^ 2)) (f := fun α : ℝ => 1 / (α ^ 2 + γ ^ 2)) (by
      intro x hx
      rw [Set.uIoc_of_le (by linarith)] at hx
      have hx1 : 1 < x := hx.1
      have hpos : 0 < x ^ 2 + γ ^ 2 := by positivity
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith)
  rw [abs_of_nonneg (by linarith)] at h
  calc (∫ α in (1 : ℝ)..(2 * T), 1 / (α ^ 2 + γ ^ 2))
      ≤ ‖∫ α in (1 : ℝ)..(2 * T), 1 / (α ^ 2 + γ ^ 2)‖ := Real.le_norm_self _
    _ ≤ 1 / (1 + γ ^ 2) * (2 * T - 1) := h
    _ = (2 * T - 1) * (1 / (1 + γ ^ 2)) := by ring

private lemma integralNonneg (T γ : ℝ) (hT : 1 ≤ T) :
    0 ≤ ∫ α in (1 : ℝ)..(2 * T), 1 / (α ^ 2 + γ ^ 2) :=
  intervalIntegral.integral_nonneg (by linarith) (fun u _ => by positivity)

private lemma powBoundInProof_418 (α γ : ℝ) (hα : 1 ≤ α) :
    α / (α ^ 2 + γ ^ 2) ≤ α * (1 / (1 + γ ^ 2)) := by
  rw [div_eq_mul_one_div]
  have : 0 < 1 + γ ^ 2 := by positivity
  gcongr
  nlinarith

private lemma coreBound_2 (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : Core.ExpCondition_7 F)
    (hz : ∀ s : ℂ, F s = 0 → s.re = 1 / 2) (T : ℝ) (hT : 1 ≤ T) :
    Core.analyticOrderNatAtInProof F (fun ρ => min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2)) ≤
      2 / Real.pi * Core.analyticOrderNatAtInProof F (fun ρ => ∫ α in (1 : ℝ)..(2 * T), 1 / (α ^ 2 + ρ.im ^ 2)) +
        8 / Real.pi * Core.analyticOrderNatAtInProof F (fun ρ => (3 / 2) / ((3 / 2) ^ 2 + ρ.im ^ 2)) +
        4 / Real.pi * Core.analyticOrderNatAtInProof F (fun ρ => (2 * T) / ((2 * T) ^ 2 + ρ.im ^ 2)) := by
  have hs := summableGtAnalyticOrderNatAt_3 F hF hG hz
  have hw : ∀ ρ : {ρ : ℂ // F ρ = 0}, (0 : ℝ) ≤ (analyticOrderNatAt F (ρ : ℂ) : ℝ) :=
    fun ρ => Nat.cast_nonneg _
  have hk0Impl : ∀ (β γ : ℝ), 0 < β → 0 ≤ β / (β ^ 2 + γ ^ 2) := fun β γ hβ => by positivity
  have frameInProof_97 : Summable (fun ρ : {ρ : ℂ // F ρ = 0} => (analyticOrderNatAt F (ρ : ℂ) : ℝ) *
      ∫ α in (1 : ℝ)..(2 * T), 1 / (α ^ 2 + (ρ : ℂ).im ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun ρ => mul_nonneg (hw ρ) (integralNonneg T _ hT))
      (fun ρ => ?_) (hs.mul_left (2 * T - 1))
    calc _ ≤ (analyticOrderNatAt F (ρ : ℂ) : ℝ) * ((2 * T - 1) * (1 / (1 + (ρ : ℂ).im ^ 2))) :=
          mul_le_mul_of_nonneg_left (integralLePow T _ hT) (hw ρ)
      _ = _ := by ring
  have submoduleMatrix_6 : ∀ β : ℝ, 1 ≤ β → Summable (fun ρ : {ρ : ℂ // F ρ = 0} =>
      (analyticOrderNatAt F (ρ : ℂ) : ℝ) * (β / (β ^ 2 + (ρ : ℂ).im ^ 2))) := by
    intro β hβ
    refine Summable.of_nonneg_of_le (fun ρ => mul_nonneg (hw ρ) (hk0Impl β _ (by linarith)))
      (fun ρ => ?_) (hs.mul_left β)
    calc _ ≤ (analyticOrderNatAt F (ρ : ℂ) : ℝ) * (β * (1 / (1 + (ρ : ℂ).im ^ 2))) :=
          mul_le_mul_of_nonneg_left (powBoundInProof_418 β _ hβ) (hw ρ)
      _ = _ := by ring
  have s1 := submoduleMatrix_6 (3 / 2) (by norm_num)
  have s2 := submoduleMatrix_6 (2 * T) (by linarith)
  have hMulLeftIdentity := ((frameInProof_97.mul_left (2 / Real.pi)).add (s1.mul_left (8 / Real.pi))).add
    (s2.mul_left (4 / Real.pi))
  have hle : ∀ ρ : {ρ : ℂ // F ρ = 0},
      (analyticOrderNatAt F (ρ : ℂ) : ℝ) * min (1 / ‖(ρ : ℂ)‖) (T / ‖(ρ : ℂ)‖ ^ 2) ≤
        2 / Real.pi * ((analyticOrderNatAt F (ρ : ℂ) : ℝ) *
            ∫ α in (1 : ℝ)..(2 * T), 1 / (α ^ 2 + (ρ : ℂ).im ^ 2)) +
          8 / Real.pi * ((analyticOrderNatAt F (ρ : ℂ) : ℝ) *
            ((3 / 2) / ((3 / 2) ^ 2 + (ρ : ℂ).im ^ 2))) +
          4 / Real.pi * ((analyticOrderNatAt F (ρ : ℂ) : ℝ) *
            ((2 * T) / ((2 * T) ^ 2 + (ρ : ℂ).im ^ 2))) := by
    intro ρ
    have h := minLeIntegral_2 T hT ρ (hz ρ ρ.2)
    calc _ ≤ (analyticOrderNatAt F (ρ : ℂ) : ℝ) *
          (2 / Real.pi * (∫ α in (1 : ℝ)..(2 * T), 1 / (α ^ 2 + (ρ : ℂ).im ^ 2)) +
            8 / Real.pi * ((3 / 2) / ((3 / 2) ^ 2 + (ρ : ℂ).im ^ 2)) +
            4 / Real.pi * ((2 * T) / ((2 * T) ^ 2 + (ρ : ℂ).im ^ 2))) :=
          mul_le_mul_of_nonneg_left h (hw ρ)
      _ = _ := by ring
  have hT0Impl : 0 ≤ T := by linarith
  have sg : Summable (fun ρ : {ρ : ℂ // F ρ = 0} =>
      (analyticOrderNatAt F (ρ : ℂ) : ℝ) * min (1 / ‖(ρ : ℂ)‖) (T / ‖(ρ : ℂ)‖ ^ 2)) :=
    Summable.of_nonneg_of_le (fun ρ => mul_nonneg (hw ρ) (le_min (by positivity) (by positivity)))
      hle hMulLeftIdentity
  unfold Core.analyticOrderNatAtInProof
  calc _ ≤ _ := Summable.tsum_le_tsum hle sg hMulLeftIdentity
    _ = _ := by
      rw [Summable.tsum_add ((frameInProof_97.mul_left _).add (s1.mul_left _)) (s2.mul_left _),
        Summable.tsum_add (frameInProof_97.mul_left _) (s1.mul_left _), tsum_mul_left, tsum_mul_left,
        tsum_mul_left]

theorem coreLeLog_5 {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) (c : ι → ℕ → ℂ)
    (m a b : ι → ℕ) (Q : ι → ℝ)
    (hF : ∀ j ∈ S, Core.DifferentiableExpCondition_3 (F j) (c j) (m j) (a j) (b j) (Q j))
    (hsym : Core.CardValuationSubringCondition (fun s => ∏ j ∈ S, F j s)) (T : ℝ) (hT : 1 ≤ T) :
    ∑ j ∈ S, Core.analyticOrderNatAtInProof (F j) (fun ρ => min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2)) ≤
      factorialInProof_11 (∑ j ∈ S, Real.log (Q j)) (∑ j ∈ S, ((a j + b j : ℕ) : ℝ)) (∑ j ∈ S, (m j : ℝ)) T := by
  have key : ∀ j ∈ S, Core.analyticOrderNatAtInProof (F j) (fun ρ => min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2)) ≤
      2 / Real.pi * Core.analyticOrderNatAtInProof (F j)
          (fun ρ => ∫ α in (1 : ℝ)..(2 * T), 1 / (α ^ 2 + ρ.im ^ 2)) +
        8 / Real.pi * Core.analyticOrderNatAtInProof (F j) (fun ρ => (3 / 2) / ((3 / 2) ^ 2 + ρ.im ^ 2)) +
        4 / Real.pi * Core.analyticOrderNatAtInProof (F j) (fun ρ => (2 * T) / ((2 * T) ^ 2 + ρ.im ^ 2)) := by
    intro j hj
    obtain ⟨hd, hG, hz, -⟩ := hF j hj
    exact coreBound_2 (F j) hd hG hz T hT
  have hI := coreLeLog_2 S F c m a b Q hF hsym (2 * T) (by linarith)
  have h1 := coreLeLog S F c m a b Q hF hsym (3 / 2) (by norm_num)
  have h2 := coreLeLog S F c m a b Q hF hsym (2 * T) (by linarith)
  have v1 := arithmeticFunctionVonMangoldtLe (1 / 2 + 3 / 2) (by norm_num)
  have v2 := arithmeticFunctionVonMangoldtLe (1 / 2 + 2 * T) (by linarith)
  have hπ : 0 < Real.pi := Real.pi_pos
  have differentiableOnEqExp : Real.log ((3 / 2 + 3 / 2) / (2 * Real.pi)) ≤ 0 :=
    Real.log_nonpos (by positivity) (by rw [div_le_one (by positivity)]; linarith [Real.pi_gt_three])
  have hA : (0 : ℝ) ≤ ∑ j ∈ S, ((a j + b j : ℕ) : ℝ) := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hM : (0 : ℝ) ≤ ∑ j ∈ S, (m j : ℝ) := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have e1 : (1 / (3 / 2 + 1 / 2) + 1 / (3 / 2 - 1 / 2) : ℝ) = 3 / 2 := by norm_num
  rw [e1] at h1
  have hA1 := mul_le_mul_of_nonneg_left
    (show Real.log ((3 / 2 + 3 / 2) / (2 * Real.pi)) / 2 + arithmeticFunctionVonMangoldt (1 / 2 + 3 / 2) ≤ 3 / 2 by linarith) hA
  have hA2 := mul_le_mul_of_nonneg_left
    (show Real.log ((2 * T + 3 / 2) / (2 * Real.pi)) / 2 + arithmeticFunctionVonMangoldt (1 / 2 + 2 * T) ≤
      Real.log ((2 * T + 3 / 2) / (2 * Real.pi)) / 2 + 11 / 10 by linarith) hA
  have b1Impl := mul_le_mul_of_nonneg_left hI (le_of_lt (div_pos two_pos hπ))
  have c2 : (∑ j ∈ S, Core.analyticOrderNatAtInProof (F j) (fun ρ => (3 / 2) / ((3 / 2) ^ 2 + ρ.im ^ 2))) ≤
      (∑ j ∈ S, Real.log (Q j)) / 2 + 3 / 2 * (∑ j ∈ S, (m j : ℝ)) +
        3 / 2 * (∑ j ∈ S, ((a j + b j : ℕ) : ℝ)) := by linarith
  have c3Impl : (∑ j ∈ S, Core.analyticOrderNatAtInProof (F j) (fun ρ => (2 * T) / ((2 * T) ^ 2 + ρ.im ^ 2))) ≤
      (∑ j ∈ S, Real.log (Q j)) / 2 +
        (∑ j ∈ S, (m j : ℝ)) * (1 / (2 * T + 1 / 2) + 1 / (2 * T - 1 / 2)) +
        (∑ j ∈ S, ((a j + b j : ℕ) : ℝ)) *
          (Real.log ((2 * T + 3 / 2) / (2 * Real.pi)) / 2 + 11 / 10) := by linarith
  have b2Impl := mul_le_mul_of_nonneg_left c2 (le_of_lt (div_pos (by norm_num : (0:ℝ) < 8) hπ))
  have b3Impl := mul_le_mul_of_nonneg_left c3Impl (le_of_lt (div_pos (by norm_num : (0:ℝ) < 4) hπ))
  calc _ ≤ ∑ j ∈ S, (2 / Real.pi * Core.analyticOrderNatAtInProof (F j)
          (fun ρ => ∫ α in (1 : ℝ)..(2 * T), 1 / (α ^ 2 + ρ.im ^ 2)) +
        8 / Real.pi * Core.analyticOrderNatAtInProof (F j) (fun ρ => (3 / 2) / ((3 / 2) ^ 2 + ρ.im ^ 2)) +
        4 / Real.pi * Core.analyticOrderNatAtInProof (F j) (fun ρ => (2 * T) / ((2 * T) ^ 2 + ρ.im ^ 2))) :=
        Finset.sum_le_sum key
    _ = 2 / Real.pi * ∑ j ∈ S, Core.analyticOrderNatAtInProof (F j)
          (fun ρ => ∫ α in (1 : ℝ)..(2 * T), 1 / (α ^ 2 + ρ.im ^ 2)) +
        8 / Real.pi * ∑ j ∈ S, Core.analyticOrderNatAtInProof (F j) (fun ρ => (3 / 2) / ((3 / 2) ^ 2 + ρ.im ^ 2)) +
        4 / Real.pi * ∑ j ∈ S, Core.analyticOrderNatAtInProof (F j)
          (fun ρ => (2 * T) / ((2 * T) ^ 2 + ρ.im ^ 2)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
          Finset.mul_sum]
    _ ≤ _ := by
        unfold factorialInProof_11
        linarith

end VonMangoldtArithmeticFunctionTheory
end DeductionImpl
