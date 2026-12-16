module

public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.PrimesIsCoprimeCondition
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.RangeEqLog
public import P.LocalDegreesAtPrimes.PadicLogBounds.LogNonneg

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.ModelCondition
open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry

variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A)

theorem logNonneg_87 (R : ℕ) : 0 ≤ (R : ℝ) ^ 2 * Real.log (2 * R) := by
  apply mul_nonneg (by positivity)
  have h : (2 * (R : ℝ)) = ((2 * R : ℕ) : ℝ) := by push_cast; ring
  rw [h]; exact Real.log_natCast_nonneg _

theorem logLogNonneg_2 {C : ℝ} (hC : 200 ≤ C) : d.PrimesIsCoprimeCondition C := by
  intro k E p ν 𝔓 hc hp hd hν
  have hm : 200 * (E.sumR : ℝ) ^ 2 * Real.log (2 * E.sumR) ≤ C * E.sumR ^ 2 * Real.log (2 * E.sumR) := by
    have := logNonneg_87 E.sumR
    nlinarith
  refine ⟨?_, fun v₀ hv₀ hlt => ?_⟩
  · have h := IsCoprimePadicValIntTheory.infinitePlaceLeLogHeight d E ν hc hp hd hν (fun _ => 0)
      (fun j hj => IsCoprimePadicValIntTheory.integralIdentityLeStep d E hc hp hj)
    simp only [Finset.sum_const_zero, add_zero] at h
    unfold padicValIntLog
    linarith
  · have h := IsCoprimePadicValIntTheory.infinitePlaceLeLogHeight d E ν hc hp hd hν
      (fun j => d.supportGtLog (subInProof_37 (E.z v₀) (E.R v₀)) (matrixInProof_110 (p.2 / p.1) (E.R v₀))
          ((E.ringHomBound (atTopElim p)).step (E.sumR - j)) -
        FiniteMassSubmoduleSystem.rank ((E.ringHomBound (atTopElim p)).step (E.sumR - j)) * (E.R v₀ * Real.log |((p.2 / p.1 : ℚ) : ℝ)|))
      (fun j hj => IsCoprimePadicValIntTheory.integralIdentityLeStep_2 d E hp hv₀ hlt hj)
    have hs := IsCoprimePadicValIntTheory.rangeEqLog d (IsCoprimePadicValIntTheory.onePointInfty E hp) (E.z v₀) (E.R v₀) (p.2 / p.1)
    rw [hs] at h
    unfold padicValIntLog
    nlinarith

end ZeroFreeHalfPlane.ModelCondition
