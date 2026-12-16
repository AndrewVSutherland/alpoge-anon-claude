module
public import P.EllipticGaloisImages.WeierstrassAffinePoints.AlgebraMapEqVAdd
public import P.EllipticGaloisImages.WeierstrassAffinePoints.ZModEqAffine
public import P.EllipticGaloisImages.WeierstrassAffinePoints.ZModAlgebraMap
public import P.EllipticGaloisImages.WeierstrassAffinePoints.VAddBound2
public import P.EllipticGaloisImages.WeierstrassAffinePoints.OneLeVAdd

@[expose] public section

namespace Corollaries

open IsDedekindDomain NumberField WeierstrassCurve Module

theorem finrankFinrankPos_34 (hTB : FInProof_2) : NumberFieldWeierstrassCurveCondition_48 := by
  intro F _ _ W p v hΔ hp hpvImpl hj hscImpl
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  rcases lt_or_ge p 5 with hPBound | hPBound
  · omega
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e, he, hs⟩ := hscImpl
  obtain ⟨ρ, hρ, hsum⟩ := algebraMapEqVAdd_2 hTB W p hΔ (by omega) e he hs
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F (AlgebraicClosure F) W.Δ)
    (by norm_num : 0 < 12)
  obtain ⟨L, _, _, _, _, ι, affineInProof, eL, hSymmetric, hmapImpl, hELeL, hsL⟩ :=
    zModEqAffine F W p e he.1 hs u
  have hinj : Function.Injective ι := ι.toRingHom.injective
  have hIntegrableIdentity : affineInProof ^ 12 = algebraMap F L W.Δ := by
    apply hinj
    rw [map_pow, hSymmetric, hu, AlgHom.commutes]
  have isIntegralIntermediateField_3 : ∀ c, algebraMap F L (ρ c) = icoTwoCubic (W.baseChange L) p (eL (zMod_53 p c)) := by
    intro c
    apply hinj
    rw [AlgHom.commutes, hρ c, ← hmapImpl, twoCubicBaseChange F L (AlgebraicClosure F) W ι p]
  obtain ⟨P, W', e', hD⟩ :=
    zModAlgebraMap W hΔ p hPBound v hpvImpl hj affineInProof hIntegrableIdentity eL hELeL hsL ρ isIntegralIntermediateField_3 (hsum v)
  have zModCastHom_3 := vAddBound_8 hD
  have hordImpl := (oneLeVAdd_3 v hp hpvImpl).2
  have : (p : ℤ) ≤ 144 * (finrank ℚ F : ℤ) + 1 := by omega
  exact_mod_cast this

end Corollaries
