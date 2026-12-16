module
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem matrixBound_91 (w : PairMemDomUpperData) {sc : UltrafilterTendstoAtTopRepData} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J J' : w.AtTopMeasureCondition sc q a)
    {X X' : MixedSampleSpace → ZMod q} (hX : IsUniformLocal X) (hX' : IsUniformLocal X') {Γ : Type} [Fintype Γ]
    (f : ZMod q → Γ) (hf : Real.log (Fintype.card Γ) ≤ sc.T) :
    conePairing (J.Y X) (entropyFiltration w.A.toGaussianGeometry (f ∘ X)) ≤ conePairing (J'.Y X') (entropyFiltration w.A.toGaussianGeometry (f ∘ X')) + 40 * sc.e * √sc.T := by
  have homogeneousComponentMemMove : conePairing (J.Y X) (entropyFiltration w.A.toGaussianGeometry (f ∘ X)) = conePairing (J.Y X') (entropyFiltration w.A.toGaussianGeometry (f ∘ X')) :=
    Eqv.lowIdentity (x := J.Y) (y := fun E : MixedSampleSpace → ZMod q => entropyFiltration w.A.toGaussianGeometry (f ∘ E)) J.eqv
      (fun g E hE => locIdentity g (hE.1.comp f)) hX' hX
  have hpr : eventProbability (fun ω => lieLeNorm X' ω ≠ lieLeNorm X' ω) ≤ sc.τ / 2 := by
    have h0 : eventProbability (fun ω => lieLeNorm X' ω ≠ lieLeNorm X' ω) = 0 := by simp [eventProbability]
    rw [h0]; linarith [sc.valuePos_2]
  have hdist : dist (J.Y X') (J'.Y X') ≤ 20 * sc.e := PairMemDomUpperData.AtTopMeasureCondition.distLeMul_12 w J J' hX' hX' hpr
  have hH : H (f ∘ X') ≤ sc.T := by
    have h1 : H (f ∘ X') ≤ H X' := logIdentityCardBoundLe hX'.1 (fun ω ω' h => by simp [Function.comp, h])
    rw [hX'.H, ZMod.card] at h1
    exact h1.trans J.hCardBound
  have hT0Impl : 0 ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have sqrtLog_7 : radius (entropyFiltration w.A.toGaussianGeometry (f ∘ X')) ≤ √sc.T := by
    rw [← Real.sqrt_sq (valueNonneg _), radius_sq_entropyFiltration_eq_entropy (hX'.1.comp f)]
    exact Real.sqrt_le_sqrt hH
  have hsub : |conePairing (entropyFiltration w.A.toGaussianGeometry (f ∘ X')) (J.Y X') - conePairing (entropyFiltration w.A.toGaussianGeometry (f ∘ X')) (J'.Y X')| ≤
      radius (entropyFiltration w.A.toGaussianGeometry (f ∘ X')) * dist (J.Y X') (J'.Y X') := matrixLeDist_2 _ _ _
  rw [matrixIdentity (entropyFiltration _ _) (J.Y X'), matrixIdentity (entropyFiltration _ _) (J'.Y X')] at hsub
  have he : 0 ≤ sc.e := sc.valuePos.le
  have hs : 0 ≤ √sc.T := Real.sqrt_nonneg _
  have hprodImpl : radius (entropyFiltration w.A.toGaussianGeometry (f ∘ X')) * dist (J.Y X') (J'.Y X') ≤ √sc.T * (20 * sc.e) :=
    mul_le_mul sqrtLog_7 hdist dist_nonneg hs
  have := (le_abs_self _).trans hsub
  rw [homogeneousComponentMemMove]
  nlinarith [mul_nonneg he hs]

end ZeroFreeHalfPlane
