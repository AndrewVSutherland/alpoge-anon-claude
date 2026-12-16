module
public import P.SzpiroConjecture.ManinConstantBounds.CorollariesCondition2
public import P.SzpiroConjecture.ManinConstantBounds.Additive

@[expose] public section

namespace Corollaries

open AbcStatement Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

theorem hconstLattice : CorollariesCondition_182 := by
  intro C hC additiveInProof_4 additiveInProof_3 W L M f a hΔ hL hM hCoeffInProof_10 hCoeffsIdentity
  obtain ⟨m, hm1, hMulEqDivLeIff, hm⟩ := additiveInProof_4 W M f a hM hCoeffInProof_10 hCoeffsIdentity
  have hconst := (additiveInProof_3 M f a hM hCoeffsIdentity).2.2.1
  obtain ⟨t, ht1Impl, htBImpl, ht⟩ := CorollariesCondition_93.oneLeMul_6 (periodicQParam a) (Gamma1 M) L.lattice
    (fun γ hγ => hconst γ (Gamma1_in_Gamma0 M hγ)) (C * log (2 * M))
    (fun t δ hδ hinj => hC W L M M f a hΔ hL hM dvd_rfl hCoeffInProof_10 hCoeffsIdentity t δ hδ hinj)
  refine ⟨m * t, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_, ?_⟩
  · have hm' : (m : ℝ) ≤ 60 := by exact_mod_cast hMulEqDivLeIff
    have ht0Impl : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    push_cast
    nlinarith
  · intro γ hγ τ
    obtain ⟨γ', hγ', h⟩ := hm γ hγ
    have key := ht γ' hγ' τ
    rw [← h] at key
    push_cast
    convert key using 1
    ring

end Corollaries
