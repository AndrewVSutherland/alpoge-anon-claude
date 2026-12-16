module
public import P.ResidueConePoints.ProfileSpans.ValuePos

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone.CoeMaxCoeMinTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0

theorem measurableCondition_4 {n n' : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (h : n ≤ n') : MeasurableCondition n' a :=
  ⟨ha.1, ha.2.1, ha.2.2.1, fun m hm => ha.2.2.2 m (h.trans hm)⟩

theorem minEqPow (x y : ℝ≥0) :
    ((x : ℝ) - ((min x ((x + y) / 2) : ℝ≥0) : ℝ)) ^ 2 = ((x - y : ℝ≥0) : ℝ) ^ 2 / 4 := by
  rw [NNReal.coe_min, NNReal.coe_sub_def]
  simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat]
  rcases le_total (x : ℝ) y with h | h
  · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    ring

theorem maxEqPow (x y : ℝ≥0) :
    ((y : ℝ) - ((max y ((x + y) / 2) : ℝ≥0) : ℝ)) ^ 2 = ((x - y : ℝ≥0) : ℝ) ^ 2 / 4 := by
  rw [NNReal.coe_max, NNReal.coe_sub_def]
  simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat]
  rcases le_total (x : ℝ) y with h | h
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    ring

theorem midEqZ {X : Type*} [MetricSpace X] [IsCompleteCAT0 X] {x x' z : X} {g : ℝ} (h₁ : dist x z ^ 2 = g / 2)
    (h₂ : dist x' z ^ 2 = g / 2) (h₃ : 2 * g ≤ dist x x' ^ 2) : mid x x' = z := by
  have hcnImpl := dist_sq_geodesicPoint_le x x' z (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [dist_comm z x, dist_comm z x', h₁, h₂] at hcnImpl
  have hsq : dist z (geodesicPoint x x' (1 / 2)) ^ 2 ≤ 0 := by nlinarith
  have h0 : dist z (geodesicPoint x x' (1 / 2)) = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hsq (sq_nonneg _))
  exact (dist_eq_zero.1 h0).symm

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}

theorem distEqFinrankZMod_4 {a a' c c' : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (ha' : MeasurableCondition n a') (hc : MeasurableCondition n c)
    (hc' : MeasurableCondition n c') {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal (pairVariables E₁ E₂)) :
    dist (spanRange S n a E₁ ⊞₂ spanRange S n c E₂) (spanRange S n a' E₁ ⊞₂ spanRange S n c' E₂) ^ 2 =
      finrankZMod p n a a' + finrankZMod p n c c' := by
  have h₁ : IsUniformLocal E₁ := hE.computableGt
  have h₂ : IsUniformLocal E₂ := hE.snd
  have f₁ := S.coneMatrixCondition (n := n) h₁
  have f₂ := S.coneMatrixCondition (n := n) h₂
  have m₁ := coneSpanRange S (E := E₁) ha
  have m₁' := coneSpanRange S (E := E₁) ha'
  have m₂ := coneSpanRange S (E := E₂) hc
  have m₂' := coneSpanRange S (E := E₂) hc'
  obtain ⟨d, -, -⟩ := distIdentity_2 (IsUniformLocal.pEqZero hE) (f₁.2 _ m₁).1 (f₁.2 _ m₁').1 (f₁.2 _ (f₁.1.box _ m₁ _ m₁')).1
    (f₁.2 _ m₁).2 (f₁.2 _ m₁').2 (f₂.2 _ m₂).2 (f₂.2 _ m₂').2
  rw [d, distEqFinrankZMod S ha ha' h₁, distEqFinrankZMod S hc hc' h₂]

end ZeroFreeHalfPlane.Cone.CoeMaxCoeMinTheory
