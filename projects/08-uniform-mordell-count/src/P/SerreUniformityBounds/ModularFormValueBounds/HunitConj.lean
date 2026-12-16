module
public import P.SerreUniformityBounds.ModularFormValueBounds.ArithmeticVariantsCondition2

@[expose] public section

namespace Arithmetic.Variants.ModularFormHeights

open Corollaries ComplexConjugate
open scoped MatrixGroups

namespace PrimeZModCondition_17

private theorem conjEqPow_2 {w : ℂ} {n : ℕ} (hn : n ≠ 0) (hw : w ^ n = 1) :
    conj w = w ^ (n - 1) := by
  have hnorm : ‖w‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hw hn
  have hw0 : w ≠ 0 := by
    intro h
    simp [h] at hnorm
  have h1 : w * conj w = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  have h2 : w * w ^ (n - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn), hw]
  exact mul_left_cancel₀ hw0 (h1.trans h2.symm)

private theorem zModEqOne_5 (p : ℕ) [Fact p.Prime] : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self, AddChar.map_zero_eq_one]

private theorem conjIdentity_29 (p : ℕ) [Fact p.Prime] (σ : ℂ ≃+* ℂ) {e : ℂ}
    (he : e ∈ subringInProof_6 p) : σ (conj e) = conj (σ e) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have key : Set.EqOn ((σ : ℂ →+* ℂ).comp (starRingEnd ℂ)) ((starRingEnd ℂ).comp (σ : ℂ →+* ℂ))
      {(ZMod.stdAddChar (1 : ZMod p) : ℂ)} := by
    intro w hw
    rw [Set.mem_singleton_iff] at hw
    subst hw
    have hσ : σ (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
      rw [← map_pow, zModEqOne_5, map_one]
    simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply]
    rw [conjEqPow_2 hp (zModEqOne_5 p), map_pow, conjEqPow_2 hp hσ]
  exact RingHom.eqOn_set_closure key he

private theorem conjIdentity_26 (p : ℕ) [Fact p.Prime] (σ : ℂ ≃+* ℂ) {e : ℂ}
    (he : (p : ℂ) ^ 2 * e ∈ subringInProof_6 p) : σ (conj e) = conj (σ e) := by
  have hp : ((p : ℂ) ^ 2) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have h := conjIdentity_29 p σ he
  simp only [map_mul, map_pow, map_natCast] at h
  exact mul_left_cancel₀ hp h

end PrimeZModCondition_17

open PrimeZModCondition_17 in
theorem hunitConj : PrimeZModCondition_17 := by
  intro p _ ρ hρ σ g x y
  obtain ⟨hunit, hint, -, -⟩ := hρ
  have mulLeAdd : ∑ z, ρ g x z * conj (ρ g x z) = 1 := by
    have h := congrFun (congrFun (hunit g) x) x
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
  have hSumIdentity_41 : ∑ z, ((‖σ (ρ g x z)‖ ^ 2 : ℝ) : ℂ) = 1 := by
    have h := congrArg σ mulLeAdd
    rw [map_sum, map_one] at h
    rw [← h]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_mul, conjIdentity_26 p σ (hint g x z), Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hRealEqTrue : ∑ z, ‖σ (ρ g x z)‖ ^ 2 = 1 := by
    exact_mod_cast hSumIdentity_41
  have hle : ‖σ (ρ g x y)‖ ^ 2 ≤ 1 :=
    hRealEqTrue ▸ Finset.single_le_sum (fun z _ => sq_nonneg ‖σ (ρ g x z)‖) (Finset.mem_univ y)
  nlinarith [norm_nonneg (σ (ρ g x y))]

end Arithmetic.Variants.ModularFormHeights
