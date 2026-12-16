module
public import P.EllipticGaloisImages.LargeImageFrames.FiniteDimensionalLeIndex
public import P.EllipticGaloisImages.LargeImageFrames.FiniteDimensionalLeKer
public import P.EllipticGaloisImages.LargeImageFrames.AddOrderOfBound

@[expose] public section

namespace Corollaries.LargeModPImage

open Corollaries AbcStatement NumberField Module Matrix
open scoped MatrixGroups Classical

theorem pBound_6 {B : ℕ → ℕ} (hB : NumberFieldWeierstrassCurveCondition_2 B) {F : Type} [Field F]
    [NumberField F] {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hW : PeriodPairLatticeCondition_2 W) {p : ℕ} [Fact p.Prime]
    {e : (Fin 2 → ZMod p) →+ AlgebraMapCarrier W} (he : InjectiveRangeCondition W p e)
    (H : Subgroup (GL (Fin 2) (ZMod p))) {v : Fin 2 → ZMod p} (hvImpl : v ≠ 0)
    (hH : ∀ g ∈ H, ∃ c : ZMod p, (g : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v = c • v) {m : ℕ}
    (hm : finrank ℚ F * (H.comap (algebraicClosureZMod_2 he)).index ≤ m) : p ≤ B m := by
  classical
  obtain ⟨E, hEfin, hE⟩ := finiteDimensionalLeKer he
  have hESImpl : E.fixingSubgroup ≤ H.comap (algebraicClosureZMod_2 he) := fun σ hσ => by
    have h1 : algebraicClosureZMod_2 he σ = 1 := MonoidHom.mem_ker.mp (hE hσ)
    rw [Subgroup.mem_comap, h1]
    exact H.one_mem
  obtain ⟨F', hAlgebraMapDiscriminant, hMvPolynomialEqBy_2, hFixingSubgroup_8⟩ := finiteDimensionalLeIndex E _ hESImpl
  have hpvImpl : p • v = 0 := by
    ext i
    simp
  have hT : addOrderOf (e v) = p := by
    rw [addOrderOf_injective e he.1 v]
    exact addOrderOf_eq_prime hpvImpl hvImpl
  have hstab : ∀ σ ∈ F'.fixingSubgroup, pointsAlgebraicClosure W σ (e v) ∈ AddSubgroup.zmultiples (e v) := by
    intro σ hσ
    obtain ⟨c, hc⟩ := hH _ (hFixingSubgroup_8 hσ)
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨(c.val : ℤ), ?_⟩
    rw [matrixIdentity_318 he σ v, hc, natCast_zsmul, ← map_nsmul,
      ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  have key := addOrderOfBound_2 hB hΔ hW F' (e v) hstab
    (le_trans (Nat.mul_le_mul_left _ hMvPolynomialEqBy_2) hm)
  rwa [hT] at key

end Corollaries.LargeModPImage
