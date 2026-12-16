module
public import P.EllipticGaloisImages.FrickeFunctions.PrimeZModCondition

@[expose] public section

namespace Corollaries

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

private lemma upperHalfPlaneIdentity_4 : (UpperHalfPlane.ρ : ℂ) = ⟨-1 / 2, √3 / 2⟩ := rfl

private lemma upperHalfPlaneIffAdd (g : SL(2, ℤ)) :
    g • UpperHalfPlane.ρ = UpperHalfPlane.ρ ↔ g 0 1 = -g 1 0 ∧ g 1 1 = g 0 0 + g 1 0 := by
  have hdetImpl : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.det_coe
    rwa [Matrix.det_fin_two] at this
  rw [← UpperHalfPlane.coe_inj, coe_specialLinearGroup_apply]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  generalize g 0 0 = a, g 0 1 = b, g 1 0 = c, g 1 1 = d at hdetImpl ⊢
  have hs : (0 : ℝ) < √3 := by positivity
  have hsq : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hden : (c : ℂ) * (UpperHalfPlane.ρ : ℂ) + d ≠ 0 := by
    intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [upperHalfPlaneIdentity_4, add_re, mul_re, intCast_re, intCast_im, zero_mul, sub_zero, zero_re,
      add_im, mul_im, add_zero, zero_im, mul_eq_zero, Int.cast_eq_zero, div_eq_zero_iff,
      Nat.ofNat_nonneg, sqrt_eq_zero, OfNat.ofNat_ne_zero, or_self, or_false] at h1 h2
    subst h2
    simp only [Int.cast_zero, zero_mul, zero_add, Int.cast_eq_zero] at h1
    subst h1
    simp at hdetImpl
  rw [div_eq_iff hden, Complex.ext_iff]
  simp only [upperHalfPlaneIdentity_4, add_re, mul_re, intCast_re, intCast_im, zero_mul, sub_zero, add_im, mul_im,
    add_zero]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : ((a : ℝ) - (d - c)) * √3 = 0 := by linear_combination 2 * h2
    have ha : (a : ℝ) - (d - c) = 0 := (mul_eq_zero.mp h3).resolve_right hs.ne'
    have hb : (b : ℝ) + c = 0 := by linear_combination h1 + (1 / 2) * ha - ((c : ℝ) / 4) * hsq
    constructor
    · exact_mod_cast (eq_neg_of_add_eq_zero_left hb)
    · have : (d : ℝ) = a + c := by linear_combination -ha
      exact_mod_cast this
  · rintro ⟨rfl, rfl⟩
    push_cast
    constructor
    · linear_combination ((c : ℝ) / 4) * hsq
    · ring

private lemma powIff_36 {a c : ℤ} :
    a ^ 2 + a * c + c ^ 2 = 1 ↔
      (a, c) ∈ ({(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)} : Finset (ℤ × ℤ)) := by
  constructor
  · intro h
    have ha1Impl : -1 ≤ a := by nlinarith [sq_nonneg (a + 2 * c)]
    have ha2Impl : a ≤ 1 := by nlinarith [sq_nonneg (a + 2 * c)]
    have hc1 : -1 ≤ c := by nlinarith [sq_nonneg (2 * a + c)]
    have hc2Impl : c ≤ 1 := by nlinarith [sq_nonneg (2 * a + c)]
    interval_cases a <;> interval_cases c <;> simp_all
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      norm_num

theorem cardIdentity_138 :
    Nat.card {g : SL(2, ℤ) // g • UpperHalfPlane.ρ = UpperHalfPlane.ρ} = 6 := by
  let S : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)}
  let e : {g : SL(2, ℤ) // g • UpperHalfPlane.ρ = UpperHalfPlane.ρ} ≃ {p : ℤ × ℤ // p ∈ S} :=
    { toFun := fun g => ⟨(g.1 0 0, g.1 1 0), by
        have hdetImpl : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
          have := g.1.det_coe
          rwa [Matrix.det_fin_two] at this
        obtain ⟨hb, hd⟩ := (upperHalfPlaneIffAdd g.1).mp g.2
        rw [hb, hd] at hdetImpl
        exact powIff_36.mp (by linear_combination hdetImpl)⟩
      invFun := fun p => ⟨⟨!![p.1.1, -p.1.2; p.1.2, p.1.1 + p.1.2], by
          rw [Matrix.det_fin_two_of]
          linear_combination powIff_36.mpr p.2⟩,
        (upperHalfPlaneIffAdd _).mpr (by simp)⟩
      left_inv := fun g => by
        obtain ⟨hb, hd⟩ := (upperHalfPlaneIffAdd g.1).mp g.2
        apply Subtype.ext
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hb, hd]
      right_inv := fun p => by simp }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  rfl

end Corollaries
