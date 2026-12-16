module

public import P.IntegralSubmoduleSystems.IntegralModelReduction.SumLeValuationIdentity2
public import P.IntegralSubmoduleSystems.IntegralModelReduction.StepLeOnePoint2
public import P.IntegralSubmoduleSystems.IntegralModelReduction.DistLeStep2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction BinaryForms

variable {A : ArithmeticGaussianGeometry} (P : Nat.Primes)

theorem distLeOnePoint {k : ℕ} (D : BinaryForms.Data A.M k) (hk : 2 ≤ k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀) {q : ℕ} (hq : 1 ≤ q)
    {u u' : ℤ} (hIdealGtElim : ((P : ℕ) : ℤ) ∣ u - u') (hu : D.subalgebraMvPolynomial ((u : ℚ), 1)) (hu' : D.subalgebraMvPolynomial ((u' : ℚ), 1)) :
    dist ((A.pl P).isUnitIffEval ((k : ℝ≥0)⁻¹ • (D.saturatedFiltration.fiber ((u : ℚ), 1)).shiftByNegFirstMoment))
        ((A.pl P).isUnitIffEval ((k : ℝ≥0)⁻¹ • (D.saturatedFiltration.fiber ((u' : ℚ), 1)).shiftByNegFirstMoment)) ^ 2 ≤
      4 * (8 * q * R₀ + 4 * (R₀ + 1) * ValuationLamCondition P D.saturatedFiltration (u : ZMod P) q / (q * k) + 20 * (R₀ + 1)) := by
  have hkInProof : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨i, hi⟩ := stepLeOnePoint P D u hq (R₀ + 1)
  generalize hsdef : u + ((P : ℕ) : ℤ) * ((i : ℕ) : ℤ) = s at hi
  generalize hIdef : (∫ a, relGrpOver_3 P (D.saturatedFiltration.step a) s (2 * ((R₀ + 1 : ℕ) : ℝ))) = I at hi
  have hI0 : 0 ≤ I := by
    rw [← hIdef]
    exact MeasureTheory.integral_nonneg fun a => valueNonneg_109 P _ _ _
  have hAevalGtElim : (0 : ℝ) ≤ 4 * R₀ + 2 * I / k := by positivity
  have side : ∀ t : ℤ, D.subalgebraMvPolynomial ((t : ℚ), 1) → ((P : ℕ) : ℤ) ∣ s - t →
      dist ((A.pl P).isUnitIffEval ((k : ℝ≥0)⁻¹ • (D.saturatedFiltration.fiber ((t : ℚ), 1)).shiftByNegFirstMoment))
        ((A.pl P).isUnitIffEval ((k : ℝ≥0)⁻¹ • (D.saturatedFiltration.fiber ((s : ℚ), 1)).shiftByNegFirstMoment)) ^ 2 ≤ 4 * R₀ + 2 * I / k := by
    intro t ht hP
    by_cases hst : s = t
    · subst hst
      simpa using hAevalGtElim
    · rw [← hIdef]
      exact distLeStep P D hk hR hst hP ht
  have hu1 : ((P : ℕ) : ℤ) ∣ s - u := ⟨(i : ℕ), by rw [← hsdef]; ring⟩
  have hu2 : ((P : ℕ) : ℤ) ∣ s - u' := by
    have : s - u' = (s - u) + (u - u') := by ring
    rw [this]
    exact dvd_add hu1 hIdealGtElim
  have ha := side u hu hu1
  have hb := side u' hu' hu2
  have htriImpl := dist_triangle_right ((A.pl P).isUnitIffEval ((k : ℝ≥0)⁻¹ • (D.saturatedFiltration.fiber ((u : ℚ), 1)).shiftByNegFirstMoment))
    ((A.pl P).isUnitIffEval ((k : ℝ≥0)⁻¹ • (D.saturatedFiltration.fiber ((u' : ℚ), 1)).shiftByNegFirstMoment))
    ((A.pl P).isUnitIffEval ((k : ℝ≥0)⁻¹ • (D.saturatedFiltration.fiber ((s : ℚ), 1)).shiftByNegFirstMoment))
  have hd0Impl := dist_nonneg (x := (A.pl P).isUnitIffEval ((k : ℝ≥0)⁻¹ • (D.saturatedFiltration.fiber ((u : ℚ), 1)).shiftByNegFirstMoment))
    (y := (A.pl P).isUnitIffEval ((k : ℝ≥0)⁻¹ • (D.saturatedFiltration.fiber ((u' : ℚ), 1)).shiftByNegFirstMoment))
  have ha0 := dist_nonneg (x := (A.pl P).isUnitIffEval ((k : ℝ≥0)⁻¹ • (D.saturatedFiltration.fiber ((u : ℚ), 1)).shiftByNegFirstMoment))
    (y := (A.pl P).isUnitIffEval ((k : ℝ≥0)⁻¹ • (D.saturatedFiltration.fiber ((s : ℚ), 1)).shiftByNegFirstMoment))
  have hb0Impl := dist_nonneg (x := (A.pl P).isUnitIffEval ((k : ℝ≥0)⁻¹ • (D.saturatedFiltration.fiber ((u' : ℚ), 1)).shiftByNegFirstMoment))
    (y := (A.pl P).isUnitIffEval ((k : ℝ≥0)⁻¹ • (D.saturatedFiltration.fiber ((s : ℚ), 1)).shiftByNegFirstMoment))
  generalize dist ((A.pl P).isUnitIffEval ((k : ℝ≥0)⁻¹ • (D.saturatedFiltration.fiber ((u : ℚ), 1)).shiftByNegFirstMoment))
    ((A.pl P).isUnitIffEval ((k : ℝ≥0)⁻¹ • (D.saturatedFiltration.fiber ((u' : ℚ), 1)).shiftByNegFirstMoment)) = d at htriImpl hd0Impl ⊢
  generalize dist ((A.pl P).isUnitIffEval ((k : ℝ≥0)⁻¹ • (D.saturatedFiltration.fiber ((u : ℚ), 1)).shiftByNegFirstMoment))
    ((A.pl P).isUnitIffEval ((k : ℝ≥0)⁻¹ • (D.saturatedFiltration.fiber ((s : ℚ), 1)).shiftByNegFirstMoment)) = a at htriImpl ha ha0
  generalize dist ((A.pl P).isUnitIffEval ((k : ℝ≥0)⁻¹ • (D.saturatedFiltration.fiber ((u' : ℚ), 1)).shiftByNegFirstMoment))
    ((A.pl P).isUnitIffEval ((k : ℝ≥0)⁻¹ • (D.saturatedFiltration.fiber ((s : ℚ), 1)).shiftByNegFirstMoment)) = b at htriImpl hb hb0Impl
  have hsq : d ^ 2 ≤ 4 * (4 * R₀ + 2 * I / k) := by
    have h1 : d ^ 2 ≤ (a + b) ^ 2 := pow_le_pow_left₀ hd0Impl htriImpl 2
    nlinarith [sq_nonneg (a - b)]
  refine hsq.trans ?_
  have hCardLeR : (D.sumR : ℝ) ≤ k * R₀ := by exact_mod_cast mulBoundInProof_11 D hR
  have h1 : 2 * I / k ≤ 2 * ((4 * q ^ 2 * D.sumR + 2 * ((R₀ + 1 : ℕ) : ℝ) * ValuationLamCondition P D.saturatedFiltration (u : ZMod P) q) / q) / k := by
    gcongr
  have h2 : 2 * ((4 * q ^ 2 * D.sumR + 2 * ((R₀ + 1 : ℕ) : ℝ) * ValuationLamCondition P D.saturatedFiltration (u : ZMod P) q) / q) / k =
      8 * q * (D.sumR / k) + 4 * (R₀ + 1) * ValuationLamCondition P D.saturatedFiltration (u : ZMod P) q / (q * k) := by
    push_cast
    field_simp
    ring
  have h3 : (D.sumR : ℝ) / k ≤ R₀ := by rw [div_le_iff₀ hkInProof]; linarith
  have h4 : 8 * (q : ℝ) * (D.sumR / k) ≤ 8 * q * R₀ := by gcongr
  have h5 : (0 : ℝ) ≤ R₀ := Nat.cast_nonneg _
  nlinarith [h1, h2, h4]

end ZeroFreeHalfPlane
