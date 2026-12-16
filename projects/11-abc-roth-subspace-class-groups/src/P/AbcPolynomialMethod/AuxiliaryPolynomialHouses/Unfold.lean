import P.AbcPolynomialMethod.AuxiliaryPolynomialHouses.Kappa

noncomputable section
namespace ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace

theorem addLeX_2 {N q d t : ℕ} {S E restrictDegreeInProof_2 submoduleCompletionLen x J : ℝ} (hN : 2 ≤ N) (hd : 1 ≤ d) (hJImpl : 0 < J)
    (hvol : S * J - E ≤ -((d : ℝ) * J / ((t : ℝ) + 1)))
    (hψ : ((d : ℝ) * (2 * kappa11 N q d t * eD N q d t + kappa11 N q d t) - kappa9 N q t * S - d * N * kappa8 N
        q - d) * J ≤ restrictDegreeInProof_2)
    (hu : kappa9 N q t * E - kappa9 N q t * d * J / (4 * ((t : ℝ) + 1)) - 6 * d * N * kappa8 N q * J ≤ submoduleCompletionLen)
    (hx : restrictDegreeInProof_2 + submoduleCompletionLen ≤ x) :
    ((d : ℝ) * (2 * kappa11 N q d t * eD N q d t + kappa11 N q d t + 1) + 1) * J ≤ x := by
  have ht : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hl : (kappa9 N q t : ℝ) = 16 * N * kappa8 N q * ((t : ℝ) + 1) := by
    simp only [kappa9]; push_cast; ring
  have hEquivIdentity : (1 : ℝ) ≤ kappa8 N q := by
    have : 0 < kappa8 N q := by unfold kappa8; positivity
    exact_mod_cast this
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (kappa9 N q t : ℝ) * (S * J + d * J / ((t : ℝ) + 1)) ≤ kappa9 N q t * E :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : (kappa9 N q t : ℝ) * (d * J / ((t : ℝ) + 1)) = 16 * N * kappa8 N q * d * J := by
    rw [hl]; field_simp
  have h3 : (kappa9 N q t : ℝ) * d * J / (4 * ((t : ℝ) + 1)) = 4 * N * kappa8 N q * d * J := by
    rw [hl]; field_simp; ring
  have hNsImpl : (2 : ℝ) ≤ N * kappa8 N q := by nlinarith
  have h4 : 2 * ((d : ℝ) * J) ≤ (N * kappa8 N q) * ((d : ℝ) * J) :=
    mul_le_mul_of_nonneg_right hNsImpl (by positivity)
  have h5 : J ≤ (d : ℝ) * J := by nlinarith
  nlinarith [h1, h2, h3, h4, h5]

theorem unfoldInProof_6 : ExplicitBoundsCondition_18 := by
  intro N q d t u S E restrictDegreeInProof_2 submoduleCompletionLen x J hN hd hJImpl hvol hψ hu hx
  have hkeyImpl := addLeX_2 hN hd hJImpl hvol hψ hu hx
  have hT : (1 : ℝ) ≤ explicitBounds_8 N q d t := by
    have : 0 < explicitBounds_8 N q d t := by unfold explicitBounds_8; positivity
    exact_mod_cast this
  have hK : (1 : ℝ) ≤ primeWittVector N q d t u := by
    have : 0 < primeWittVector N q d t u := by unfold primeWittVector; positivity
    exact_mod_cast this
  have hxJ : (d : ℝ) * (2 * kappa11 N q d t * eD N q d t + kappa11 N q d t + 1) + 1 ≤ x / J := by
    rw [le_div_iff₀ hJImpl]; exact hkeyImpl
  have hk1Impl : 1 / (primeWittVector N q d t u : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]; exact hK
  have hm := mul_le_mul_of_nonneg_left hxJ (by linarith : (0 : ℝ) ≤ explicitBounds_8 N q d t)
  refine ⟨by simp only [explicitBounds_19]; positivity, ?_⟩
  simp only [explicitBounds_19, explicitBounds_18]
  nlinarith [hm, hk1Impl, hT]

end ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
