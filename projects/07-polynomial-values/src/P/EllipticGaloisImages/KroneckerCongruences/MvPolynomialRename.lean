module
public import P.EllipticGaloisImages.KroneckerCongruences.MatrixIdentity
public import P.EllipticGaloisImages.KroneckerCongruences.OfComplexIdentity

@[expose] public section
namespace Corollaries

open UpperHalfPlane MvPolynomial
open scoped MatrixGroups

private theorem castIdentity_2 (p : ℕ) (M N : Matrix (Fin 2) (Fin 2) ℤ) :
    (M * N).map ((↑) : ℤ → ZMod p) = M.map ((↑) : ℤ → ZMod p) * N.map ((↑) : ℤ → ZMod p) :=
  Matrix.map_mul (f := Int.castRingHom (ZMod p))

private def zMod_211 (p : ℕ) (g : SL(2, ℤ)) : (Fin 2 → ZMod p) ≃ (Fin 2 → ZMod p) where
  toFun v := (g.1.map ((↑) : ℤ → ZMod p)).mulVec v
  invFun v := ((g⁻¹ : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec v
  left_inv v := by
    simp only [Matrix.mulVec_mulVec, ← castIdentity_2, ← Matrix.SpecialLinearGroup.coe_mul,
      inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    simp
  right_inv v := by
    simp only [Matrix.mulVec_mulVec, ← castIdentity_2, ← Matrix.SpecialLinearGroup.coe_mul,
      mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    simp

private theorem zModZMod_3 (p : ℕ) (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) :
    zMod_211 p g v = (g.1.map ((↑) : ℤ → ZMod p)).mulVec v := rfl

private theorem zModDistinct_12 {M : Type*} [AddCommMonoid M] (p : ℕ) [NeZero p]
    (g : SL(2, ℤ)) (f : (Fin 2 → ZMod p) → M) :
    ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0), f (zMod_211 p g a) =
      ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0), f a := by
  refine Finset.sum_equiv (zMod_211 p g) (fun a => ?_) (fun _ _ => rfl)
  have h0 : zMod_211 p g 0 = 0 := by simp [zModZMod_3]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  exact not_congr ⟨fun h => by rw [h, h0], fun h => (zMod_211 p g).injective (h.trans h0.symm)⟩

theorem mvPolynomialRename_12 (hW : PrimeZModCondition_2) (k : Fin 3) (p l : ℕ) [Fact p.Prime] (hl : l.Prime)
    (g : SL(2, ℤ)) (τ : ℍ) :
    mvPolynomialZMod_2 k p l (g • τ) =
      MvPolynomial.rename (Option.map ((g.1.map ((↑) : ℤ → ZMod p)).mulVec ·))
        (mvPolynomialZMod_2 k p l τ) := by
  obtain ⟨e, he⟩ := matrixIdentity_582 l hl g
  change _ = rename (Option.map (zMod_211 p g)) _
  simp only [mvPolynomialZMod_2]
  rw [map_sub (rename (R := ℂ) (Option.map (zMod_211 p g))),
    map_mul (rename (R := ℂ) (Option.map (zMod_211 p g)))]
  congr 1
  · rw [map_prod]
    refine Fintype.prod_equiv e _ _ fun B => ?_
    obtain ⟨γ, hγ⟩ := he B
    rw [map_sub (rename (R := ℂ) (Option.map (zMod_211 p g))), rename_X, Option.map_none, map_sum,
      ← zModDistinct_12 p g]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul (rename (R := ℂ) (Option.map (zMod_211 p g))), rename_X, rename_C, Option.map_some,
      zModZMod_3]
    congr 2
    rw [ofComplexIdentity_8 hl.pos hγ, Matrix.mulVec_mulVec, ← castIdentity_2, hγ,
      castIdentity_2, ← Matrix.mulVec_mulVec]
    exact congrArg _ (hW k p γ _ _)
  · congr 1
    · rw [map_sub (rename (R := ℂ) (Option.map (zMod_211 p g))), rename_X, Option.map_none,
        map_sum, ← zModDistinct_12 p g]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul (rename (R := ℂ) (Option.map (zMod_211 p g))), rename_X, rename_C,
        Option.map_some, zModZMod_3]
      congr 2
      exact congrArg (fun z => (_ * z) ^ l) (hW k p g _ _)
    · rw [map_sub (rename (R := ℂ) (Option.map (zMod_211 p g))),
        map_pow (rename (R := ℂ) (Option.map (zMod_211 p g))), rename_X,
        Option.map_none, map_sum, ← zModDistinct_12 p g]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul (rename (R := ℂ) (Option.map (zMod_211 p g))),
        map_pow (rename (R := ℂ) (Option.map (zMod_211 p g))), rename_X,
        rename_C, Option.map_some, zModZMod_3, ← Matrix.mulVec_smul]
      congr 2
      exact congrArg _ (hW k p g _ _)

end Corollaries
