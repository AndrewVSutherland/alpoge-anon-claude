module
public import P.GaloisReductionEstimates.EquivariantFamilies.ComapSubmodule

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Base.PowRpowInvNatCastSetoidTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem aLePow_5 {a T : ℝ} (n : ℕ) (hn : n ≠ 0) (ha : 0 ≤ a) (h : a ^ n ≤ T) : a ≤ T ^ ((n : ℝ)⁻¹) :=
  calc a = (a ^ n) ^ ((n : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast ha hn).symm
    _ ≤ T ^ ((n : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg ha n) h (by positivity)

theorem unfoldSetoidGt {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ Δ Δ' : Type} (X : MixedSampleSpace → Γ) (f : Γ → Δ) (f' : Γ → Δ')
    (h : ∀ a a', f a = f a' ↔ f' a = f' a') :
    entropyFiltration w.A.toGaussianGeometry (fun o => f (X o)) = entropyFiltration w.A.toGaussianGeometry (fun o => f' (X o)) := by
  unfold entropyFiltration
  congr 2
  exact Setoid.ext fun o o' => h (X o) (X o')

theorem expBound_85 {lo : ℝ} {Q : ℕ} (hQ : 0 < (Q : ℝ)) (h : lo ≤ Real.log Q) : Real.exp lo ≤ Q := by
  rw [← Real.exp_log hQ]
  exact Real.exp_le_exp.2 h

end ArtinLSeries.Base.PowRpowInvNatCastSetoidTheory
