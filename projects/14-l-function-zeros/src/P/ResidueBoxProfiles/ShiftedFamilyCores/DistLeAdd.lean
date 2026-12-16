module

public import P.ResidueBoxProfiles.ShiftedFamilyCores.CorePrimes

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ShiftedCoefficientFamilies.ResProjTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FamilyOperations ArtinLSeries.ShiftedCoefficientFamilies ArtinLSeries.ShiftedCoefficientFamilies.SysCoreTheory

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem distLeAdd_42 {P : Nat.Primes} {Γ : Type} {Z : MixedSampleSpace → Γ} {x t ρ : (w.A.res P).M.F} (hρ : IsFixedByStabilizer Z ρ)
    {ε m : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) (hm : 0 ≤ m) (hp : dist (projFixedByStabilizer Z x) t ≤ ε)
    (hx : dist x ρ ≤ m + 4 * ε) (hxn : radius t ^ 2 + m ^ 2 - 2 * ε * m ≤ radius x ^ 2) :
    dist ρ t ^ 2 ≤ 20 * ε * (m + radius t + 1) := by
  have hc := submoduleMatrixIsClosed (X := (w.A.res P).M.F) Z
  obtain ⟨-, -, -, -, h5⟩ := projIdentity hc.1 hc.2 x
  have key := h5 ρ hρ
  have hSpanIdentity : projFixedByStabilizer Z x = IsCompleteCAT0.proj {y | IsFixedByStabilizer Z y} x := rfl
  rw [← hSpanIdentity, show conePairing x ρ = (radius x ^ 2 + radius ρ ^ 2 - dist x ρ ^ 2) / 2 from rfl] at key
  set p := projFixedByStabilizer Z x with optionEquivLeftInProof_9
  have hpn : radius p ≤ radius t + ε := by
    have := dist_triangle p t 0
    simp only [radius] at *
    linarith
  have hpn0 : 0 ≤ radius p := dist_nonneg
  have hCoreEqBy_2 : 0 ≤ radius t := dist_nonneg
  have hd0Impl : 0 ≤ dist x ρ := dist_nonneg
  have hd2Impl : dist x ρ ^ 2 ≤ (m + 4 * ε) ^ 2 := pow_le_pow_left₀ hd0Impl hx 2
  have hp2 : radius p ^ 2 ≤ (radius t + ε) ^ 2 := pow_le_pow_left₀ hpn0 hpn 2
  have ha : dist ρ p ^ 2 ≤ 2 * ε * radius t + 10 * ε * m + 17 * ε ^ 2 := by nlinarith
  have htriImpl := dist_triangle ρ p t
  have hb0Impl : 0 ≤ dist p t := dist_nonneg
  have ha0 : 0 ≤ dist ρ p := dist_nonneg
  have hsq : dist ρ t ^ 2 ≤ 2 * dist ρ p ^ 2 + 2 * ε ^ 2 := by
    have h1 : dist ρ t ^ 2 ≤ (dist ρ p + dist p t) ^ 2 := pow_le_pow_left₀ dist_nonneg htriImpl 2
    nlinarith [sq_nonneg (dist ρ p - dist p t)]
  nlinarith

end ArtinLSeries.ShiftedCoefficientFamilies.ResProjTheory
