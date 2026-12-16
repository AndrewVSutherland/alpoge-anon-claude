module
public import P.SerreUniformityBounds.WeilRepresentationForms.CorollariesCondition

@[expose] public section

noncomputable section

namespace Corollaries

open Matrix
open scoped MatrixGroups

namespace NumberFieldIdealSheafDataCondition

variable {p : ℕ} [Fact p.Prime]

def addCharZMod_2 (p : ℕ) [Fact p.Prime] : AddChar (ZMod p) ℂ :=
  (ZMod.stdAddChar (N := p)).mulShift (48 : ZMod p)⁻¹

theorem addCharMulShiftApplyEq (t : ZMod p) : addCharZMod_2 p t = zModStdAddChar_4 t := by
  simp [addCharZMod_2, zModStdAddChar_4, AddChar.mulShift_apply]

theorem addEqMul_12 (u v : ZMod p) : zModStdAddChar_4 (u + v) = zModStdAddChar_4 u * zModStdAddChar_4 v := by
  simp only [← addCharMulShiftApplyEq, AddChar.map_add_eq_mul]

theorem zModNeZero_51 (hp : 5 ≤ p) : (48 : ZMod p) ≠ 0 := by
  intro h
  have hd : p ∣ 48 := (ZMod.natCast_eq_zero_iff 48 p).1 (by exact_mod_cast h)
  have hle : p ≤ 48 := Nat.le_of_dvd (by norm_num) hd
  have hpr := (Fact.out : p.Prime)
  interval_cases p <;> simp_all (config := {decide := true})

theorem zModNeZero_43 (hp : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  apply zModNeZero_51 hp
  have : (48 : ZMod p) = 2 * 24 := by norm_num
  rw [this, h, zero_mul]

theorem ringCharDistinct (hp : 5 ≤ p) : ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  omega

theorem isPrimitiveInProof_3 (hp : 5 ≤ p) : (addCharZMod_2 p).IsPrimitive := by
  intro a ha
  rw [addCharZMod_2, AddChar.mulShift_mulShift]
  exact ZMod.isPrimitive_stdAddChar p (mul_ne_zero (inv_ne_zero (zModNeZero_51 hp)) ha)

def mulCharZMod (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) ℂ :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

theorem quadraticCharIdentity (a : ZMod p) : mulCharZMod p a = (quadraticChar (ZMod p) a : ℂ) := by
  simp [mulCharZMod, MulChar.ringHomComp_apply]

theorem isQuadratic : (mulCharZMod p).IsQuadratic :=
  (quadraticChar_isQuadratic (ZMod p)).comp _

theorem oneDistinct (hp : 5 ≤ p) : mulCharZMod p ≠ 1 := by
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' (ringCharDistinct hp)
  intro h
  have := congrArg (fun χ : MulChar (ZMod p) ℂ => χ a) h
  simp [quadraticCharIdentity, ha, MulChar.one_apply a.isUnit] at this
  norm_num at this

theorem mulEqOne_101 {a : ZMod p} (ha : a ≠ 0) : mulCharZMod p a * mulCharZMod p a = 1 := by
  rw [quadraticCharIdentity, ← Int.cast_mul, ← sq, quadraticChar_sq_one ha, Int.cast_one]

theorem mapMulMulInvCancelEq {a : ZMod p} (ha : a ≠ 0) : mulCharZMod p a⁻¹ = mulCharZMod p a := by
  have h1 : mulCharZMod p a * mulCharZMod p a⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ ha, map_one]
  calc mulCharZMod p a⁻¹ = mulCharZMod p a * mulCharZMod p a * mulCharZMod p a⁻¹ := by
        rw [mulEqOne_101 ha, one_mul]
    _ = mulCharZMod p a := by rw [mul_assoc, h1, mul_one]

def algebraicIndependentIdentity (p : ℕ) [Fact p.Prime] : ℂ := gaussSum (mulCharZMod p) (addCharZMod_2 p)

theorem powEqMul_119 (hp : 5 ≤ p) : algebraicIndependentIdentity p ^ 2 = mulCharZMod p (-1) * p := by
  have h := gaussSum_sq (oneDistinct hp) isQuadratic (isPrimitiveInProof_3 hp)
  rw [ZMod.card] at h
  exact h

theorem valueNeZero_479 (hp : 5 ≤ p) : algebraicIndependentIdentity p ≠ 0 := by
  intro h
  have h2 := powEqMul_119 hp
  rw [h, zero_pow two_ne_zero] at h2
  have hm1 : mulCharZMod p (-1) ≠ 0 := by
    intro h0
    have := mulEqOne_101 (p := p) (neg_ne_zero.mpr one_ne_zero)
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact mul_ne_zero hm1 hp0 h2.symm

theorem zModIdentity_293 (hp : 5 ≤ p) (β : ZMod p) :
    ∑ z : ZMod p, zModStdAddChar_4 (z * β) = if β = 0 then (p : ℂ) else 0 := by
  simp_rw [← addCharMulShiftApplyEq]
  rw [AddChar.sum_mulShift β (isPrimitiveInProof_3 hp), ZMod.card]
  split_ifs <;> simp

theorem zModIdentity_251 (hp : 5 ≤ p) (f : ZMod p → ℂ) :
    ∑ z : ZMod p, f (z ^ 2) = ∑ t : ZMod p, (mulCharZMod p t + 1) * f t := by
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := fun z : ZMod p => z ^ 2)]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hc := quadraticChar_card_sqrts (ringCharDistinct hp) t
  rw [Finset.sum_congr rfl (g := fun _ => f t) (fun z hz => by rw [(Finset.mem_filter.1 hz).2]),
    Finset.sum_const, nsmul_eq_mul, quadraticCharIdentity]
  congr 1
  have : ((Finset.univ.filter fun z : ZMod p => z ^ 2 = t).card : ℤ) = quadraticChar (ZMod p) t + 1 := by
    rw [← hc, Set.toFinset_ofPred]
  exact_mod_cast this

theorem zModEqMul_9 (hp : 5 ≤ p) {α : ZMod p} (hα : α ≠ 0) :
    ∑ z : ZMod p, zModStdAddChar_4 (α * z ^ 2) = mulCharZMod p α * algebraicIndependentIdentity p := by
  rw [zModIdentity_251 hp (fun t => zModStdAddChar_4 (α * t))]
  simp_rw [add_mul, one_mul, Finset.sum_add_distrib]
  have h0 : ∑ t : ZMod p, zModStdAddChar_4 (α * t) = 0 := by
    simp_rw [mul_comm α]
    rw [zModIdentity_293 hp, ite_eq_right_iff.2 fun h => absurd h hα]
  have h1 : ∑ t : ZMod p, mulCharZMod p t * zModStdAddChar_4 (α * t) =
      gaussSum (mulCharZMod p) ((addCharZMod_2 p).mulShift (Units.mk0 α hα)) := by
    simp [gaussSum, AddChar.mulShift_apply, addCharMulShiftApplyEq]
  rw [h0, add_zero, h1, gaussSum_mulShift_eq, isQuadratic.inv, algebraicIndependentIdentity]
  rfl

theorem zModIdentity_290 (hp : 5 ≤ p) : ∑ z : ZMod p, zModStdAddChar_4 (z ^ 2) = algebraicIndependentIdentity p := by
  simpa using zModEqMul_9 hp (α := 1) one_ne_zero

theorem starEqMul_3 (hp : 5 ≤ p) : star (algebraicIndependentIdentity p) = mulCharZMod p (-1) * algebraicIndependentIdentity p := by
  rw [← zModEqMul_9 hp (neg_ne_zero.mpr one_ne_zero), ← zModIdentity_290 hp, star_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← addCharMulShiftApplyEq, ← addCharMulShiftApplyEq, neg_one_mul, AddChar.map_neg_eq_conj]
  rfl


theorem mul_apply' (s g : SL(2, ZMod p)) (i j : Fin 2) : (s * g) i j = s i 0 * g 0 j + s i 1 * g 1 j := by
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

theorem intermediateFieldIdentity_4 (g : SL(2, ZMod p)) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have := g.2
  rwa [Matrix.det_fin_two] at this

theorem powIdentity_639 (hp : 5 ≤ p) : (algebraicIndependentIdentity p)⁻¹ ^ 2 * p = mulCharZMod p (-1) := by
  have hm := mulEqOne_101 (p := p) (neg_ne_zero.mpr one_ne_zero)
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [inv_pow, powEqMul_119 hp, mul_inv, mul_assoc, inv_mul_cancel₀ hp0, mul_one]
  calc (mulCharZMod p (-1))⁻¹ = (mulCharZMod p (-1))⁻¹ * (mulCharZMod p (-1) * mulCharZMod p (-1)) := by
        rw [hm, mul_one]
    _ = mulCharZMod p (-1) := by
        rw [← mul_assoc, inv_mul_cancel₀ (left_ne_zero_of_mul_eq_one hm), one_mul]

def matrixZMod_43 (g : SL(2, ZMod p)) : Matrix (ZMod p) (ZMod p) ℂ := Matrix.of fun x y =>
  if g 1 0 = 0 then
    (if y = g 0 0 * x then mulCharZMod p (g 0 0) * zModStdAddChar_4 (g 0 0 * g 0 1 * x ^ 2) else 0)
  else (algebraicIndependentIdentity p)⁻¹ * mulCharZMod p (g 1 0) * zModStdAddChar_4 ((g 0 0 * x ^ 2 - 2 * x * y + g 1 1 * y ^ 2) / g 1 0)

theorem matrixZModEqPow_12 {g : SL(2, ZMod p)} (hg : g 1 0 = 0) (x y : ZMod p) :
    matrixZMod_43 g x y =
      if y = g 0 0 * x then mulCharZMod p (g 0 0) * zModStdAddChar_4 (g 0 0 * g 0 1 * x ^ 2) else 0 := by
  simp [matrixZMod_43, hg]

theorem matrixZModEqPow_8 {g : SL(2, ZMod p)} (hg : g 1 0 ≠ 0) (x y : ZMod p) :
    matrixZMod_43 g x y = (algebraicIndependentIdentity p)⁻¹ * mulCharZMod p (g 1 0) *
      zModStdAddChar_4 ((g 0 0 * x ^ 2 - 2 * x * y + g 1 1 * y ^ 2) / g 1 0) := by
  simp [matrixZMod_43, hg]

theorem matrixZModEqPow_11 {s : SL(2, ZMod p)} (hs : s 1 0 = 0) (K : Matrix (ZMod p) (ZMod p) ℂ)
    (x y : ZMod p) : (matrixZMod_43 s * K) x y =
      mulCharZMod p (s 0 0) * zModStdAddChar_4 (s 0 0 * s 0 1 * x ^ 2) * K (s 0 0 * x) y := by
  simp [Matrix.mul_apply, matrixZModEqPow_12 hs, ite_mul, zero_mul, Finset.sum_ite_eq']

theorem matrixZModIdentity_58 {s : SL(2, ZMod p)} (hs : s 1 0 = 0) (g : SL(2, ZMod p)) :
    matrixZMod_43 (s * g) = matrixZMod_43 s * matrixZMod_43 g := by
  have hds := intermediateFieldIdentity_4 s
  rw [hs, mul_zero, sub_zero] at hds
  have ha : s 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hds
  have hd : s 1 1 = (s 0 0)⁻¹ := eq_inv_of_mul_eq_one_right hds
  have mulIdentity_22 : (s * g) 0 0 = s 0 0 * g 0 0 + s 0 1 * g 1 0 := mul_apply' s g 0 0
  have hPermIdentity : (s * g) 0 1 = s 0 0 * g 0 1 + s 0 1 * g 1 1 := mul_apply' s g 0 1
  have subNeZero : (s * g) 1 0 = (s 0 0)⁻¹ * g 1 0 := by rw [mul_apply', hs, hd, zero_mul, zero_add]
  have e11 : (s * g) 1 1 = (s 0 0)⁻¹ * g 1 1 := by rw [mul_apply', hs, hd, zero_mul, zero_add]
  ext x y
  rw [matrixZModEqPow_11 hs]
  by_cases hg : g 1 0 = 0
  · have torsionPoints := intermediateFieldIdentity_4 g
    rw [hg, mul_zero, sub_zero] at torsionPoints
    have hsg : (s * g) 1 0 = 0 := by rw [subNeZero, hg, mul_zero]
    rw [matrixZModEqPow_12 hsg, matrixZModEqPow_12 hg, mulIdentity_22, hPermIdentity, hg, mul_zero, add_zero]
    by_cases hy : y = s 0 0 * g 0 0 * x
    · have hy' : y = g 0 0 * (s 0 0 * x) := by rw [hy]; ring
      rw [ite_eq_left_of_eq_true _ _ (eq_true hy), ite_eq_left_of_eq_true _ _ (eq_true hy'), map_mul]
      have : zModStdAddChar_4 (s 0 0 * g 0 0 * (s 0 0 *  g 0 1 + s 0 1 * g 1 1) * x ^ 2) =
          zModStdAddChar_4 (s 0 0 * s 0 1 * x ^ 2) * zModStdAddChar_4 (g 0 0 * g 0 1 * (s 0 0 * x) ^ 2) := by
        rw [← addEqMul_12]
        congr 1
        linear_combination s 0 0 * s 0 1 * x ^ 2 * torsionPoints
      rw [this]
      ring
    · have hy' : ¬ y = g 0 0 * (s 0 0 * x) := fun h => hy (by rw [h]; ring)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hy), ite_eq_right_of_eq_false _ _ (eq_false hy'), mul_zero]
  · have hNeInProof : (s * g) 1 0 ≠ 0 := by rw [subNeZero]; exact mul_ne_zero (inv_ne_zero ha) hg
    rw [matrixZModEqPow_8 hNeInProof, matrixZModEqPow_8          hg, mulIdentity_22, subNeZero, e11, map_mul, mapMulMulInvCancelEq ha]
    have : zModStdAddChar_4 (((s 0 0 * g 0 0 +     s 0 1 * g 1 0) * x ^ 2 - 2 * x * y + (s 0 0)⁻¹ * g 1 1 * y ^ 2) /
        ((s 0 0)⁻¹ * g 1 0)) = zModStdAddChar_4    (s 0 0 * s 0 1 * x ^ 2) *
          zModStdAddChar_4 ((g 0 0 * (s 0 0 *      x) ^ 2 - 2 * (s 0 0 * x) * y + g 1 1 * y ^ 2) / g 1 0) := by
      rw [← addEqMul_12]
      congr 1
      field_simp
      ring
    rw [this]
    ring

def zMod_243 (p : ℕ) [Fact p.Prime] : SL(2, ZMod p) := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

theorem zModIdentity_334 : (zMod_243 p) 0 0 = 0 ∧ (zMod_243 p) 0 1 = -1 ∧ (zMod_243 p) 1 0 = 1 ∧
    (zMod_243 p) 1 1 = 0 := by
  simp [zMod_243]

theorem matrixZModIdentity_51 (hp : 5 ≤ p) (g : SL(2, ZMod p)) :
    matrixZMod_43 (zMod_243 p * g) = matrixZMod_43 (zMod_243 p) * matrixZMod_43 g := by
  obtain ⟨hFieldSimpOneNeZero_2, hMapDivIdentity_6, hSymbol_11, hFieldSimpOneNeZero⟩ := zModIdentity_334 (p := p)
  have hw : ∀ x z : ZMod p, matrixZMod_43 (zMod_243 p) x z = (algebraicIndependentIdentity p)⁻¹ * zModStdAddChar_4 (-2 * x * z) := by
    intro x z
    rw [matrixZModEqPow_8 (by rw [hSymbol_11]; exact one_ne_zero), hFieldSimpOneNeZero_2, hSymbol_11, hFieldSimpOneNeZero, map_one, mul_one]
    congr 2
    ring
  have mulIdentity_22 : (zMod_243 p * g) 0 0 = - g 1 0 := by rw [mul_apply', hFieldSimpOneNeZero_2, hMapDivIdentity_6]; ring
  have hPermIdentity : (zMod_243 p * g) 0 1 = - g 1 1 := by rw [mul_apply', hFieldSimpOneNeZero_2, hMapDivIdentity_6]; ring
  have subNeZero : (zMod_243 p * g) 1 0 = g 0 0 := by rw [mul_apply', hSymbol_11, hFieldSimpOneNeZero]; ring
  have e11 : (zMod_243 p * g) 1 1 = g 0 1 := by rw [mul_apply', hSymbol_11, hFieldSimpOneNeZero]; ring
  have hG := valueNeZero_479 hp
  have torsionPoints := intermediateFieldIdentity_4 g
  ext x y
  simp only [Matrix.mul_apply, hw]
  by_cases hc : g 1 0 = 0
  ·
    rw [hc, mul_zero, sub_zero] at torsionPoints
    have ha : g 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one torsionPoints
    rw [matrixZModEqPow_8 (by rw [subNeZero]; exact ha), mulIdentity_22, subNeZero, e11]
    simp only [matrixZModEqPow_12 hc, mul_ite, mul_zero]
    have hz : ∀ z : ZMod p, (y = g 0 0 * z) ↔ (z = (g 0 0)⁻¹ * y) := by
      intro z
      constructor
      · intro h; rw [h, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
      · intro h; rw [h, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
    simp only [hz, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hc, neg_zero, zero_mul, zero_sub]
    have : zModStdAddChar_4 ((-(2 * x * y) + g 0 1 * y ^ 2) / g 0 0) =
        zModStdAddChar_4 (-2 * x * ((g 0 0)⁻¹ * y)) * zModStdAddChar_4 (g 0 0 * g 0 1 * ((g 0 0)⁻¹ * y) ^ 2) := by
      rw [← addEqMul_12]
      congr 1
      field_simp
    rw [this]
    ring
  · by_cases ha : g 0 0 = 0
    ·
      rw [matrixZModEqPow_12 (by rw [subNeZero]; exact ha), mulIdentity_22, hPermIdentity]
      simp only [matrixZModEqPow_8 hc]
      have key : ∀ z : ZMod p, (algebraicIndependentIdentity p)⁻¹ * zModStdAddChar_4 (-2 * x * z) * ((algebraicIndependentIdentity p)⁻¹ * mulCharZMod p (g 1 0) *
          zModStdAddChar_4 ((g 0 0 * z ^ 2 - 2 * z * y + g 1 1 * y ^ 2) / g 1 0)) =
          (algebraicIndependentIdentity p)⁻¹ ^ 2 * mulCharZMod p (g 1 0) * zModStdAddChar_4 (g 1 1 * y ^ 2 / g 1 0) *
            zModStdAddChar_4 (z * (-2 * x - 2 * y / g 1 0)) := by
        intro z
        have : zModStdAddChar_4 (-2 * x * z) * zModStdAddChar_4 ((g 0 0 * z ^ 2 - 2 * z * y + g 1 1 * y ^ 2) / g 1 0) =
            zModStdAddChar_4 (g 1 1 * y ^ 2 / g 1 0) * zModStdAddChar_4 (z * (-2 * x - 2 * y / g 1 0)) := by
          rw [← addEqMul_12, ← addEqMul_12]
          congr 1
          rw [ha]
          field_simp
          ring
        linear_combination (algebraicIndependentIdentity p)⁻¹ ^ 2 * mulCharZMod p (g 1 0) * this
      simp only [key]
      rw [← Finset.mul_sum, zModIdentity_293 hp]
      have h2 := zModNeZero_43 hp
      have hcondImpl : (-2 * x - 2 * y / g 1 0 = 0) ↔ (y = -g 1 0 * x) := by
        have hr : -2 * x - 2 * y / g 1 0 = -(2 * (g 1 0 * x + y)) / g 1 0 := by
          field_simp
          ring
        rw [hr, neg_div, neg_eq_zero, div_eq_zero_iff, or_iff_left hc, mul_eq_zero, or_iff_right h2]
        constructor
        · intro h; linear_combination h
        · intro h; linear_combination h
      by_cases hy : y = -g 1 0 * x
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hy), ite_eq_left_of_eq_true _ _ (eq_true (hcondImpl.2 hy)), hy]
        have hχ : mulCharZMod p (-g 1 0) = mulCharZMod p (-1) * mulCharZMod p (g 1 0) := by
          rw [← map_mul, neg_one_mul]
        have hψ : g 1 1 * (-g 1 0 * x) ^ 2 / g 1 0 = -g 1 0 * -g 1 1 * x ^ 2 := by
          field_simp
        rw [hχ, hψ, ← powIdentity_639 hp]
        ring
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hy), ite_eq_right_of_eq_false _ _ (eq_false (fun h => hy (hcondImpl.1 h))),
          mul_zero]
    ·
      rw [matrixZModEqPow_8 (by rw [subNeZero]; exact ha), mulIdentity_22, subNeZero, e11]
      simp only [matrixZModEqPow_8 hc]
      have hb : g 0 1 = (g 0 0 * g 1 1 - 1) / g 1 0 := by
        rw [eq_div_iff hc]
        linear_combination -torsionPoints
      have key : ∀ z : ZMod p, (algebraicIndependentIdentity p)⁻¹ * zModStdAddChar_4 (-2 * x * z) * ((algebraicIndependentIdentity p)⁻¹ * mulCharZMod p (g 1 0) *
          zModStdAddChar_4 ((g 0 0 * z ^ 2 - 2 * z * y + g 1 1 * y ^ 2) / g 1 0)) =
          (algebraicIndependentIdentity p)⁻¹ ^ 2 * mulCharZMod p (g 1 0) *
            zModStdAddChar_4 ((-g 1 0 * x ^ 2 - 2 * x * y + g 0 1 * y ^ 2) / g 0 0) *
            zModStdAddChar_4 (g 0 0 / g 1 0 * (z - (g 1 0 * x + y) / g 0 0) ^ 2) := by
        intro z
        have : zModStdAddChar_4 (-2 * x * z) * zModStdAddChar_4 ((g 0 0 * z ^ 2 - 2 * z * y + g 1 1 * y ^ 2) / g 1 0) =
            zModStdAddChar_4 ((-g 1 0 * x ^ 2 - 2 * x * y + g 0 1 * y ^ 2) / g 0 0) *
              zModStdAddChar_4 (g 0 0 / g 1 0 * (z - (g 1 0 * x + y) / g 0 0) ^ 2) := by
          rw [← addEqMul_12, ← addEqMul_12]
          congr 1
          rw [hb]
          field_simp
          ring
        linear_combination (algebraicIndependentIdentity p)⁻¹ ^ 2 * mulCharZMod p (g 1 0) * this
      simp only [key]
      rw [← Finset.mul_sum]
      have hshift : ∑ z : ZMod p, zModStdAddChar_4 (g 0 0 / g 1 0 * (z - (g 1 0 * x + y) / g 0 0) ^ 2) =
          ∑ z : ZMod p, zModStdAddChar_4 (g 0 0 / g 1 0 * z ^ 2) :=
        Fintype.sum_equiv (Equiv.subRight ((g 1 0 * x + y) / g 0 0)) _ _ (fun z => rfl)
      have hχ : mulCharZMod p (g 0 0 / g 1 0) = mulCharZMod p (g 0 0) * mulCharZMod p (g 1 0) := by
        rw [div_eq_mul_inv, map_mul, mapMulMulInvCancelEq hc]
      rw [hshift, zModEqMul_9 hp (div_ne_zero ha hc), hχ]
      have hcc := mulEqOne_101 hc
      calc (algebraicIndependentIdentity p)⁻¹ * mulCharZMod p (g 0 0) *
            zModStdAddChar_4 ((-g 1 0 * x ^ 2 - 2 * x * y + g 0 1 * y ^ 2) / g 0 0)
          = (algebraicIndependentIdentity p)⁻¹ * mulCharZMod p (g 0 0) *
            zModStdAddChar_4 ((-g 1 0 * x ^ 2 - 2 * x * y + g 0 1 * y ^ 2) / g 0 0) *
              ((mulCharZMod p (g 1 0) * mulCharZMod p (g 1 0)) * ((algebraicIndependentIdentity p)⁻¹ * algebraicIndependentIdentity p)) := by
            rw [hcc, inv_mul_cancel₀ hG, mul_one, mul_one]
        _ = _ := by ring

def zMod_267 (t b : ZMod p) (ht : t ≠ 0) : SL(2, ZMod p) :=
  ⟨!![t, b; 0, t⁻¹], by simp [Matrix.det_fin_two, ht]⟩

theorem aevalAevalEqEvalEval {g : SL(2, ZMod p)} (hc : g 1 0 ≠ 0) :
    ∃ u v : SL(2, ZMod p), u 1 0 = 0 ∧ v 1 0 = 0 ∧ g = u * (zMod_243 p * v) := by
  refine ⟨zMod_267 1 (g 0 0 / g 1 0) one_ne_zero, zMod_267 (g 1 0) (g 1 1) hc, by simp [zMod_267],
    by simp [zMod_267], ?_⟩
  have torsionPoints := intermediateFieldIdentity_4 g
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [mul_apply'] <;> simp [zMod_267, zMod_243]
  · field_simp
  · field_simp
    linear_combination -torsionPoints

theorem matrixZModIdentity_43 (hp : 5 ≤ p) (g h : SL(2, ZMod p)) :
    matrixZMod_43 (g * h) = matrixZMod_43 g * matrixZMod_43 h := by
  by_cases hc : g 1 0 = 0
  · exact matrixZModIdentity_58 hc h
  · obtain ⟨u, v, hu, hvImpl, rfl⟩ := aevalAevalEqEvalEval hc
    simp only [mul_assoc, matrixZModIdentity_58 hu, matrixZModIdentity_58 hvImpl, matrixZModIdentity_51 hp]

theorem zModEqOne_8 : zModStdAddChar_4 (0 : ZMod p) = 1 := by
  rw [← addCharMulShiftApplyEq, AddChar.map_zero_eq_one]

theorem matrixZModEqOne_5 : matrixZMod_43 (1 : SL(2, ZMod p)) = 1 := by
  have h : (1 : SL(2, ZMod p)) 1 0 = 0 := by simp
  ext x y
  rw [matrixZModEqPow_12 h]
  simp [Matrix.one_apply, eq_comm, zModEqOne_8]

theorem matrixSpecialLinearGroupEq (g : SL(2, ZMod p)) : g⁻¹ 0 0 = g 1 1 ∧ g⁻¹ 0 1 = -g 0 1 ∧ g⁻¹ 1 0 = -g 1 0 ∧
    g⁻¹ 1 1 = g 0 0 := by
  simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

theorem starIdentity_59 (a : ZMod p) : star (mulCharZMod p a) = mulCharZMod p a := by
  rw [quadraticCharIdentity]
  simp

theorem starIdentity_56 (t : ZMod p) : star (zModStdAddChar_4 t) = zModStdAddChar_4 (-t) := by
  rw [← addCharMulShiftApplyEq, ← addCharMulShiftApplyEq, AddChar.map_neg_eq_conj]
  rfl

theorem starEqMul_4 (hp : 5 ≤ p) : star (algebraicIndependentIdentity p)⁻¹ = mulCharZMod p (-1) * (algebraicIndependentIdentity p)⁻¹ := by
  have hm := mulEqOne_101 (p := p) (neg_ne_zero.mpr one_ne_zero)
  rw [star_inv₀, starEqMul_3 hp, mul_inv]
  congr 1
  exact inv_eq_of_mul_eq_one_right hm

theorem matrixZModIdentity_46 (hp : 5 ≤ p) (g : SL(2, ZMod p)) : (matrixZMod_43 g)ᴴ = matrixZMod_43 g⁻¹ := by
  obtain ⟨hPowBound_172, hLinearMapKer, powBoundInProof_48, powStrictBound_4⟩ := matrixSpecialLinearGroupEq g
  have torsionPoints := intermediateFieldIdentity_4 g
  ext x y
  rw [Matrix.conjTranspose_apply]
  by_cases hc : g 1 0 = 0
  · have hci : g⁻¹ 1 0 = 0 := by rw [powBoundInProof_48, hc, neg_zero]
    rw [hc, mul_zero, sub_zero] at torsionPoints
    have ha : g 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one torsionPoints
    have hd : g 1 1 = (g 0 0)⁻¹ := eq_inv_of_mul_eq_one_right torsionPoints
    rw [matrixZModEqPow_12 hc, matrixZModEqPow_12       hci, hPowBound_172, hLinearMapKer, hd, mapMulMulInvCancelEq ha]
    by_cases hx : x = g 0 0 * y
    · have hy : y = (g 0 0)⁻¹ * x := by rw [hx, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hx), ite_eq_left_of_eq_true _ _ (eq_true hy), star_mul',
        starIdentity_59, starIdentity_56,                hx]
      congr 2
      field_simp
    · have hy : ¬ y = (g 0 0)⁻¹ * x := fun h => hx (by rw [h, ← mul_assoc, mul_inv_cancel₀ ha, one_mul])
      rw [ite_eq_right_of_eq_false _ _ (eq_false hx), ite_eq_right_of_eq_false _ _ (eq_false hy), star_zero]
  · have hci : g⁻¹ 1 0 ≠ 0 := by rw [powBoundInProof_48]; exact neg_ne_zero.mpr hc
    rw [matrixZModEqPow_8 hc, matrixZModEqPow_8       hci, hPowBound_172, powBoundInProof_48, powStrictBound_4, star_mul', star_mul', starEqMul_4 hp,
      starIdentity_59, starIdentity_56]
    have hχ : mulCharZMod p (-g 1     0) = mulCharZMod p (-1) * mulCharZMod p (g 1 0) := by
      rw [← map_mul, neg_one_mul]
    rw [hχ]
    have : -((g 0 0 * y ^ 2 - 2 * y * x + g 1 1 * x ^ 2) / g 1 0) =
        (g 1 1 * x ^ 2 - 2 * x * y + g 0 0 * y ^ 2) / -g 1 0 := by
      rw [div_neg, neg_inj]
      ring
    rw [this]
    ring

theorem matrixZModEqOne_4 (hp : 5 ≤ p) (g : SL(2, ZMod p)) :
    matrixZMod_43 g * (matrixZMod_43 g)ᴴ = 1 := by
  rw [matrixZModIdentity_46 hp, ← matrixZModIdentity_43 hp, mul_inv_cancel, matrixZModEqOne_5]

theorem subringMembership_24 (t : ZMod p) : zModStdAddChar_4 t ∈ subringInProof_6 p := by
  have h : ∀ u : ZMod p, (ZMod.stdAddChar u : ℂ) = ZMod.stdAddChar (1 : ZMod p) ^ u.val := by
    intro u
    have e : ((u.val : ℕ) : ZMod p) = u.val • (1 : ZMod p) := (nsmul_one _).symm
    conv_lhs => rw [← ZMod.natCast_zmod_val u, e]
    exact AddChar.map_nsmul_eq_pow _ _ _
  unfold zModStdAddChar_4 subringInProof_6
  rw [h ((48 : ZMod p)⁻¹ * t)]
  exact pow_mem (Subring.subset_closure (Set.mem_singleton (ZMod.stdAddChar (1 : ZMod p) : ℂ))) _

theorem subringMembership_102 (a : ZMod p) : mulCharZMod p a ∈ subringInProof_6 p := by
  rw [quadraticCharIdentity]
  exact intCast_mem _ _

theorem subringMembership_73 : algebraicIndependentIdentity p ∈ subringInProof_6 p := by
  refine Subring.sum_mem _ fun a _ => Subring.mul_mem _ (subringMembership_102 a) ?_
  rw [addCharMulShiftApplyEq]
  exact subringMembership_24 a

theorem powEqMul_78 (hp : 5 ≤ p) : (p : ℂ) ^ 2 * (algebraicIndependentIdentity p)⁻¹ = p * mulCharZMod p (-1) * algebraicIndependentIdentity p := by
  have hG2Impl := powEqMul_119 hp
  have hm := mulEqOne_101 (p := p) (neg_ne_zero.mpr one_ne_zero)
  rw [mul_comm, inv_mul_eq_iff_eq_mul₀ (valueNeZero_479 hp)]
  linear_combination (-(p : ℂ) * mulCharZMod p (-1)) * hG2Impl - (p : ℂ) ^ 2 * hm

theorem matrixZModMemSubring (hp : 5 ≤ p) (g : SL(2, ZMod p)) (x y : ZMod p) :
    (p : ℂ) ^ 2 * matrixZMod_43 g x y ∈ subringInProof_6 p := by
  have hpmImpl : ((p : ℂ) ^ 2) ∈ subringInProof_6 p := Subring.pow_mem _ (natCast_mem _ p) _
  by_cases hc : g 1 0 = 0
  · rw [matrixZModEqPow_12 hc]
    split_ifs
    · exact Subring.mul_mem _ hpmImpl (Subring.mul_mem _ (subringMembership_102 _) (subringMembership_24 _))
    · rw [mul_zero]
      exact Subring.zero_mem _
  · rw [matrixZModEqPow_8 hc, ← mul_assoc, ← mul_assoc, powEqMul_78 hp]
    refine Subring.mul_mem _ (Subring.mul_mem _ (Subring.mul_mem _ (Subring.mul_mem _
      (natCast_mem _ p) (subringMembership_102 _)) subringMembership_73) (subringMembership_102 _)) (subringMembership_24 _)

def zModMatrix_13 (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ where
  toFun := matrixZMod_43
  map_one' := matrixZModEqOne_5
  map_mul' := matrixZModIdentity_43 hp

theorem mapOne_2 (hp : 5 ≤ p) : SubringZModCondition (zModMatrix_13 p hp) :=
  ⟨fun g => matrixZModEqOne_4 hp g, fun g x y => matrixZModMemSubring hp g x y,
    fun g hg => ⟨(algebraicIndependentIdentity p)⁻¹ * mulCharZMod p (g 1 0), fun x y => matrixZModEqPow_8 hg x y⟩,
    fun g hg => ⟨mulCharZMod p (g 0 0), fun h => by rw [h, map_one], fun x y => matrixZModEqPow_12 hg x y⟩⟩

end NumberFieldIdealSheafDataCondition

theorem mapOne : NumberFieldIdealSheafDataCondition := fun p _ hp => ⟨NumberFieldIdealSheafDataCondition.zModMatrix_13 p hp, NumberFieldIdealSheafDataCondition.mapOne_2 hp⟩


end Corollaries
