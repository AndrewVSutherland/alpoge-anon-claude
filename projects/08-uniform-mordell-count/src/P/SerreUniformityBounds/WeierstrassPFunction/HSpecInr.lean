module
public import P.SerreUniformityBounds.WeierstrassPFunction.CorollariesCondition2

@[expose] public section

namespace Corollaries

open AbcStatement PowerSeries WeierstrassCurve Filter Topology

private lemma constantCoeffIdentity_6 (f : ℂ → ℂ) :
    constantCoeff (powerSeries_3 f) = f 0 := by
  simp [powerSeries_3]

private lemma hahnSeriesEqPolynomial (x : ℂ⟦X⟧) (q : Polynomial ℂ) :
    HahnSeries.ofPowerSeries ℤ ℂ (Polynomial.aeval x q) =
      Polynomial.aeval (HahnSeries.ofPowerSeries ℤ ℂ x) q := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr => simp [hq, hr]
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, algebraMap_eq, map_mul, HahnSeries.ofPowerSeries_C,
      HahnSeries.C_eq_algebraMap, map_pow, mul_eq_mul_right_iff, pow_eq_zero_iff', ne_eq]
    left
    ext n
    simp [HahnSeries.algebraMap_apply', HahnSeries.algebraMap_apply]

private lemma lDivisibility_4 {p : ℕ} {j₀ a b : ℤ} {l : ℕ} {θ : ℂ} (hp : p.Prime)
    (h : CorollariesCondition_11 p j₀ a b l θ) : ¬ p ∣ l := by
  intro hl
  have hl' : (p : ℤ) ∣ (l : ℤ) := Int.natCast_dvd_natCast.mpr hl
  have h1 : (p : ℤ) ∣ 1 := by
    rcases h with ⟨⟨-, -, -, h⟩ | ⟨-, -, -, h⟩, -⟩
    · exact (Int.dvd_add_right (dvd_pow hl' two_ne_zero)).mp h
    · exact (Int.dvd_add_right (dvd_add (dvd_pow hl' two_ne_zero) hl')).mp h
  have : p ∣ 1 := by exact_mod_cast h1
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

theorem hSpecInr : CorollariesCondition_392 := by
  intro hCompInProof_12 hSpec hMod memStabilizerIff linkInProof_4 skelInProof_7 computableInProof_172 p j₀ a b l θ T x₁ toAffinePoint_54 φ hp hPBound lmulCharpoly_4
    hT hx₁ hPBound_18 matrixZMod_46 hφ
  classical
  have hj : j₀ = 0 ∨ j₀ = 1728 := by
    rcases lmulCharpoly_4 with ⟨⟨h, -⟩ | ⟨h, -⟩, -⟩
    · exact Or.inr h
    · exact Or.inl h
  choose! f hf using hCompInProof_12 j₀ p T x₁ hj hp hPBound hT hx₁
  obtain ⟨F, S, hF, matrixInProof_959, hPolynomialEqZero_2, hGLeJ, hDetIdentityDistinct, hS⟩ := hSpec j₀ p T f hj hp hPBound hT hf
  obtain ⟨hSelfOfNhds_4, -, hSelfOfNhds_3⟩ := hS.self_of_nhds
  have hlpImpl : 0 < l % p := Nat.pos_of_ne_zero fun h ↦
    lDivisibility_4 hp lmulCharpoly_4 (Nat.dvd_of_mod_eq_zero h)
  have hModLtIdentity : l % p < p := Nat.mod_lt _ hp.pos
  have hSubmoduleLeH : l • T = (l % p) • T := by rw [← hT, mod_addOrderOf_nsmul]
  have toBlocksInProof_2 : l • S 0 = (l % p) • S 0 := by rw [← hSelfOfNhds_4, mod_addOrderOf_nsmul]
  have hPowerSeriesIdentity_18 : x₁ = powerSeries_3 (f 1) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [← hx₁, ← (hf 1 one_pos hp.one_lt).2, one_smul]
  have hPowerSeriesIdentity_16 : toAffinePoint_54 = powerSeries_3 (f (l % p)) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [← hPBound_18, ← (hf _ hlpImpl hModLtIdentity).2, hSubmoduleLeH]
  have hLogBound_36 : (l • S 0).xRep 0 = corollariesInProof_9 j₀ θ ((S 0).xRep 0) := by
    have h1 := hSelfOfNhds_3 1 one_pos hp.one_lt
    rw [one_smul] at h1
    rw [toBlocksInProof_2, hSelfOfNhds_3 _ hlpImpl hModLtIdentity, h1, ← constantCoeffIdentity_6 (f (l % p)), ← hPowerSeriesIdentity_16, matrixZMod_46,
      hPowerSeriesIdentity_18, constantCoeffIdentity_6]
  obtain ⟨τ, τ₀, A, B, C', D, isSymmInProof_32, hSiegelEqBy, hCardLeG, inlInProof_57, hdetImpl, hMulLeAdd, hfix, hHahnSeries_50⟩ :=
    hMod j₀ p S f a b l θ hj hp hPBound lmulCharpoly_4 (fun k hk hk' ↦ (hf k hk hk').1)
      (hS.mono fun t ht ↦ ⟨ht.1, ht.2.2⟩) hLogBound_36
  have hDetEqLtOfLtOfLe : 0 < A * D - B * C' := by rw [hdetImpl]; exact_mod_cast hp.pos
  obtain ⟨ψ, hAnalyticAtEqContDiffAtImplicit, finsuppSingle_54, hHahnSeries_34, hiso⟩ := memStabilizerIff j₀ τ₀ A B C' D hj isSymmInProof_32 hSiegelEqBy hMulLeAdd hDetEqLtOfLtOfLe hfix
  have hdefImpl := skelInProof_7 (j₀ : ℂ) ψ τ₀ A B C' D isSymmInProof_32 hDetEqLtOfLtOfLe hMulLeAdd hAnalyticAtEqContDiffAtImplicit hHahnSeries_34 hiso
  have hDerivIdentity_3 := computableInProof_172 (j₀ : ℂ) (deriv ψ 0) ψ hAnalyticAtEqContDiffAtImplicit finsuppSingle_54 rfl hdefImpl
  have hG0Impl : jInv (weierstrassCurve_2 j₀ (0 : ℂ)) = j₀ := by
    rw [← hHahnSeries_50.self_of_nhds.1, inlInProof_57, hMulLeAdd]
  have hValuationEqLeMaxRight : Tendsto τ (𝓝 0) (𝓝 τ₀) := inlInProof_57 ▸ hCardLeG.tendsto
  have hByIdentity_200 : ∀ᶠ t in 𝓝 (0 : ℂ),
      F t = (j₀ : ℂ) + ψ ((fun t : ℂ ↦ jInv (weierstrassCurve_2 j₀ t)) t - j₀) := by
    filter_upwards [hS, hHahnSeries_50, hValuationEqLeMaxRight.eventually hHahnSeries_34] with t h1 h2 h3
    rw [h1.2.1, ← h2.2, h3, h2.1]
  have htrunc : ∀ μ : ℕ, ∃ g : ℂ⟦X⟧, powerSeries_3 F - C (j₀ : ℂ) -
      Polynomial.aeval (powerSeries_3 (fun t : ℂ ↦ jInv (weierstrassCurve_2 j₀ t)) - C (j₀ : ℂ))
        (trunc μ φ) =
      (powerSeries_3 (fun t : ℂ ↦ jInv (weierstrassCurve_2 j₀ t)) - C (j₀ : ℂ)) ^ μ * g := by
    intro μ
    obtain ⟨g, hg⟩ := hφ.2 μ
    refine ⟨g, HahnSeries.ofPowerSeries_injective (Γ := ℤ) ?_⟩
    have hc : HahnSeries.ofPowerSeries ℤ ℂ (C (j₀ : ℂ)) = (j₀ : LaurentSeries ℂ) := by
      rw [show C (j₀ : ℂ) = ((j₀ : ℤ) : ℂ⟦X⟧) from map_intCast C j₀, map_intCast]
    simp only [map_sub, map_mul, map_pow, hahnSeriesEqPolynomial, matrixInProof_959, hGLeJ, hc]
    exact hg
  have hCompDerIdentity := linkInProof_4 (j₀ : ℂ) F (fun t : ℂ ↦ jInv (weierstrassCurve_2 j₀ t)) ψ φ hF hPolynomialEqZero_2 hAnalyticAtEqContDiffAtImplicit hG0Impl
    hDetIdentityDistinct hByIdentity_200 htrunc
  rw [hCompDerIdentity, hDerivIdentity_3.2.1]
  exact hDerivIdentity_3

end Corollaries
