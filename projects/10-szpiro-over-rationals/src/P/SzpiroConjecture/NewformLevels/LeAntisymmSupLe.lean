module
public import P.SzpiroConjecture.ManinConstantBounds.CorollariesCondition

public import P.SzpiroConjecture.NewformLevels.CorollariesCondition

@[expose] public section

namespace Corollaries

open CongruenceSubgroup Matrix
open scoped MatrixGroups

private lemma iffGamma0MemZMod (N : ℕ) (g : SL(2, ℤ)) : g ∈ Gamma0 N ↔ (N : ℤ) ∣ g 1 0 := by
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]

private lemma matrixIdentity_983 (N : ℕ) :
    ((matrixDetFinTwo N : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; (N : ℤ), 1] := rfl

private lemma matrixEqMul_69 (N n : ℕ) :
    ((matrixDetFinTwo N ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; (N : ℤ) * n, 1] := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ]
    change ((matrixDetFinTwo N ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
      ((matrixDetFinTwo N : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = _
    rw [ih, matrixIdentity_983]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring

private lemma powEqAdd_32 (N n : ℕ) (g : SL(2, ℤ)) :
    (matrixDetFinTwo N ^ n * g) 1 0 = (N : ℤ) * n * g 0 0 + g 1 0 := by
  change (((matrixDetFinTwo N ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
    (g : Matrix (Fin 2) (Fin 2) ℤ)) 1 0 = _
  rw [matrixEqMul_69]
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma powMemMul_16 (N p : ℕ) [Fact p.Prime] (g : SL(2, ℤ)) (hg : g ∈ Gamma0 N)
    (ha : ((g 0 0 : ℤ) : ZMod p) ≠ 0) : ∃ n : ℕ, matrixDetFinTwo N ^ n * g ∈ Gamma0 (p * N) := by
  obtain ⟨c, hc⟩ := (iffGamma0MemZMod N g).1 hg
  set n : ℕ := (-(c : ZMod p) * ((g 0 0 : ℤ) : ZMod p)⁻¹).val with hn
  have hk : (p : ℤ) ∣ (n : ℤ) * g 0 0 + c := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hn, ZMod.natCast_zmod_val, inv_mul_cancel_right₀ ha, neg_add_cancel]
  refine ⟨n, ?_⟩
  rw [iffGamma0MemZMod, powEqAdd_32, hc]
  obtain ⟨m, hm⟩ := hk
  exact ⟨m, by push_cast; linear_combination (N : ℤ) * hm⟩

private lemma modularGroupMembership_2 (M : ℕ) : ModularGroup.T ∈ Gamma0 M := by
  rw [iffGamma0MemZMod, ModularGroup.coe_T]
  simp

private lemma modularGroupNeZero (p : ℕ) [Fact p.Prime] (g : SL(2, ℤ))
    (ha : ((g 0 0 : ℤ) : ZMod p) = 0) : (((ModularGroup.T * g) 0 0 : ℤ) : ZMod p) ≠ 0 := by
  have hdetImpl : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.det_coe
    rwa [Matrix.det_fin_two] at this
  have hcast := congrArg (Int.cast : ℤ → ZMod p) hdetImpl
  change (((((ModularGroup.T : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
    (g : Matrix (Fin 2) (Fin 2) ℤ)) 0 0 : ℤ) : ZMod p) ≠ 0
  rw [ModularGroup.coe_T]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, one_mul]
  intro h
  push_cast at h hcast
  rw [ha, zero_add] at h
  rw [ha, h] at hcast
  simp at hcast

theorem leAntisymmSupLe : PrimeSubgroupCondition_5 := by
  intro N p hp
  have := Fact.mk hp
  apply le_antisymm
  · refine sup_le ?_ ?_
    · intro g hg
      rw [iffGamma0MemZMod] at hg ⊢
      exact dvd_trans ⟨p, by push_cast; ring⟩ hg
    · rw [Subgroup.zpowers_le, iffGamma0MemZMod, matrixIdentity_983]
      simp
  · intro g hg
    set H := Gamma0 (p * N) ⊔ Subgroup.zpowers (matrixDetFinTwo N)
    have hvImpl : ∀ n : ℕ, matrixDetFinTwo N ^ n ∈ H := fun n =>
      Subgroup.mem_sup_right (Subgroup.npow_mem_zpowers _ n)
    have hG : ∀ x ∈ Gamma0 (p * N), x ∈ H := fun x hx => Subgroup.mem_sup_left hx
    by_cases ha : ((g 0 0 : ℤ) : ZMod p) = 0
    · have hExpIdentity_3 : ModularGroup.T * g ∈ Gamma0 N :=
        (Gamma0 N).mul_mem (modularGroupMembership_2 N) hg
      obtain ⟨n, hn⟩ := powMemMul_16 N p _ hExpIdentity_3 (modularGroupNeZero p g ha)
      have hg' : g = ModularGroup.T⁻¹ *
          ((matrixDetFinTwo N ^ n)⁻¹ * (matrixDetFinTwo N ^ n * (ModularGroup.T * g))) := by group
      rw [hg']
      exact H.mul_mem (H.inv_mem (hG _ (modularGroupMembership_2 _)))
        (H.mul_mem (H.inv_mem (hvImpl n)) (hG _ hn))
    · obtain ⟨n, hn⟩ := powMemMul_16 N p g hg ha
      have hg' : g = (matrixDetFinTwo N ^ n)⁻¹ * (matrixDetFinTwo N ^ n * g) := by group
      rw [hg']
      exact H.mul_mem (H.inv_mem (hvImpl n)) (hG _ hn)

end Corollaries
