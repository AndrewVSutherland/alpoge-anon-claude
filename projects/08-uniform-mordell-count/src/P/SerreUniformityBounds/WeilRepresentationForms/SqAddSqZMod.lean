module
public import P.SerreUniformityBounds.WeilRepresentationForms.ArithmeticVariantsCondition4

@[expose] public section

namespace Arithmetic.Variants.ModularFormHeights

open Matrix

namespace PrimeZModCondition_44

variable {p : ℕ} [Fact p.Prime]

def zMod_218 (a b t : ZMod p) : Fin 3 → ZMod p :=
  ![(1 + t ^ 2) * a - 2 * (a + b * t), (1 + t ^ 2) * b - 2 * t * (a + b * t), 1 + t ^ 2]

theorem zModNeZero_14 (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 :=
  Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; exact hp)

theorem zModEqZero_25 {a b : ZMod p} (hab : a ^ 2 + b ^ 2 = -1) (t : ZMod p) :
    zMod_218 a b t ⬝ᵥ zMod_218 a b t = 0 := by
  simp only [zMod_218, dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one,
    cons_val_two, head_cons, tail_cons]
  linear_combination (1 + t ^ 2) ^ 2 * hab

theorem zModLinearCombination {a b : ZMod p} (hab : a ^ 2 + b ^ 2 = -1) {t : ZMod p}
    (hm : a + b * t = 0) (hs : 1 + t ^ 2 = 0) : False := by
  have h : (-1 : ZMod p) = 0 := by linear_combination -hab + (a - b * t) * hm + b ^ 2 * hs
  exact neg_ne_zero.mpr one_ne_zero h

theorem zModNeZero_50 (hp : p ≠ 2) {a b : ZMod p} (hab : a ^ 2 + b ^ 2 = -1) (t : ZMod p) :
    zMod_218 a b t ≠ 0 := by
  intro h
  have h0 : (1 + t ^ 2) * a - 2 * (a + b * t) = 0 := by simpa [zMod_218] using congrFun h 0
  have h2 : 1 + t ^ 2 = 0 := by simpa [zMod_218] using congrFun h 2
  have hMulLtN : 2 * (a + b * t) = 0 := by linear_combination -h0 + a * h2
  exact zModLinearCombination hab ((mul_eq_zero.mp hMulLtN).resolve_left (zModNeZero_14 hp)) h2

theorem zModDistinct_17 (hp : p ≠ 2) {a b : ZMod p} (hab : a ^ 2 + b ^ 2 = -1)
    {t t' : ZMod p} (httImpl : t ≠ t') (c : ZMod p) : zMod_218 a b t' ≠ c • zMod_218 a b t := by
  intro h
  have h0 : (1 + t' ^ 2) * a - 2 * (a + b * t') = c * ((1 + t ^ 2) * a - 2 * (a + b * t)) := by
    simpa [zMod_218] using congrFun h 0
  have h1 : (1 + t' ^ 2) * b - 2 * t' * (a + b * t') =
      c * ((1 + t ^ 2) * b - 2 * t * (a + b * t)) := by
    simpa [zMod_218] using congrFun h 1
  have h2 : 1 + t' ^ 2 = c * (1 + t ^ 2) := by simpa [zMod_218] using congrFun h 2
  have htwo := zModNeZero_14 hp
  have hm : a + b * t' = c * (a + b * t) := by
    have hMulLtN : 2 * (a + b * t' - c * (a + b * t)) = 0 := by linear_combination -h0 + a * h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hMulLtN).resolve_left htwo)
  have hcmImpl : c * (a + b * t) = 0 := by
    have h2InProof_4 : 2 * (c * (a + b * t)) * (t' - t) = 0 := by
      linear_combination -h1 + b * h2 - 2 * t' * hm
    have hAddIdentity_295 : 2 * (c * (a + b * t)) = 0 :=
      (mul_eq_zero.mp h2InProof_4).resolve_right (sub_ne_zero.mpr httImpl.symm)
    exact (mul_eq_zero.mp hAddIdentity_295).resolve_left htwo
  rcases mul_eq_zero.mp hcmImpl with hc | hm0
  · exact zModNeZero_50 hp hab t' (by rw [h, hc, zero_smul])
  · have hm' : a + b * t' = 0 := by rw [hm, hcmImpl]
    have hb : b * (t' - t) = 0 := by linear_combination hm' - hm0
    have hb0Impl : b = 0 := (mul_eq_zero.mp hb).resolve_right (sub_ne_zero.mpr httImpl.symm)
    have ha0 : a = 0 := by linear_combination hm0 - t * hb0Impl
    have h : (-1 : ZMod p) = 0 := by linear_combination -hab + a * ha0 + b * hb0Impl
    exact neg_ne_zero.mpr one_ne_zero h

end PrimeZModCondition_44

theorem zModSqAddSq : PrimeZModCondition_44 := by
  intro p _ hp
  obtain ⟨a, b, hab⟩ := ZMod.sq_add_sq p (-1)
  exact ⟨PrimeZModCondition_44.zMod_218 a b,
    fun t => ⟨PrimeZModCondition_44.zModNeZero_50 hp hab t, PrimeZModCondition_44.zModEqZero_25 hab t⟩,
    fun t t' c httImpl => PrimeZModCondition_44.zModDistinct_17 hp hab httImpl c⟩

end Arithmetic.Variants.ModularFormHeights
