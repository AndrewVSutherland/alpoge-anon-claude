module

public import P.EllipticGaloisImages.SL2LiftCounting.ZModStdAddChar
public import P.EllipticGaloisImages.SL2LiftCounting.StdAddCharIdentity


@[expose] public section

namespace ZMod

private noncomputable def zMod_237 {m n : ℕ} (hmn : m.Coprime n) :
    (ZMod (m * n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ :=
  (Units.mapEquiv (chineseRemainder hmn).toMulEquiv).trans MulEquiv.prodUnits

private lemma zModEqCastHom {m n : ℕ} (hmn : m.Coprime n) (x : (ZMod (m * n))ˣ) :
    (((zMod_237 hmn x).1 : (ZMod m)ˣ) : ZMod m) =
      castHom (dvd_mul_right m n) (ZMod m) (x : ZMod (m * n)) := by
  simp [zMod_237, MulEquiv.prodUnits, chineseRemainder, Prod.fst_zmod_cast]

private lemma zModEqCastHom_2 {m n : ℕ} (hmn : m.Coprime n) (x : (ZMod (m * n))ˣ) :
    (((zMod_237 hmn x).2 : (ZMod n)ˣ) : ZMod n) =
      castHom (dvd_mul_left n m) (ZMod n) (x : ZMod (m * n)) := by
  simp [zMod_237, MulEquiv.prodUnits, chineseRemainder, Prod.snd_zmod_cast]

private lemma stdAddCharIdentity_2 {m n : ℕ} [NeZero m] [NeZero n] (hmn : m.Coprime n)
    (y : ZMod (m * n)) :
    stdAddChar y =
      stdAddChar (castHom (dvd_mul_right m n) (ZMod m) y * (n : ZMod m)⁻¹) *
        stdAddChar (castHom (dvd_mul_left n m) (ZMod n) y * (m : ZMod n)⁻¹) := by
  have key := stdAddCharIdentity hmn (y.val : ℤ)
  simp only [Int.cast_natCast, natCast_zmod_val] at key
  rw [key, castHom_apply, castHom_apply, cast_eq_val, cast_eq_val]

theorem mulEqZMod {m n : ℕ} [NeZero m] [NeZero n] (hmn : m.Coprime n)
    (h k : ℤ) :
    zModStdAddChar_6 (m * n) h k =
      zModStdAddChar_6 m (h * (n : ZMod m)⁻¹) (k * (n : ZMod m)⁻¹) *
        zModStdAddChar_6 n (h * (m : ZMod n)⁻¹) (k * (m : ZMod n)⁻¹) := by
  rw [zModStdAddChar_6, zModStdAddChar_6, zModStdAddChar_6, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (zMod_237 hmn).toEquiv _ _ fun x => ?_
  simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
  rw [stdAddCharIdentity_2 hmn, ← Prod.fst_inv, ← Prod.snd_inv, ← map_inv,
    zModEqCastHom, zModEqCastHom, zModEqCastHom_2,
    zModEqCastHom_2]
  simp only [map_add, map_mul, map_intCast]
  congr 2 <;> ring

end ZMod
