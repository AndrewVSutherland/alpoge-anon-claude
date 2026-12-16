module
public import P.SzpiroConjecture.FixedLocusForms.CorollariesCondition

@[expose] public section

namespace Corollaries

open AbcStatement Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

private lemma mulIdentity_1489 (A B : SL(2, ℤ)) :
    (A * B⁻¹) 1 0 = A 1 0 * B 1 1 - A 1 1 * B 1 0 := by
  simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private lemma modularGroupIdentity_13 (β : SL(2, ℤ)) (j : ℕ) :
    (β * ModularGroup.T ^ j) 1 0 = β 1 0 ∧ (β * ModularGroup.T ^ j) 1 1 = β 1 0 * j + β 1 1 := by
  have hT := ModularGroup.coe_T_zpow (j : ℤ)
  rw [zpow_natCast] at hT
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  rw [show ((ModularGroup.T ^ j : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, (j : ℤ); 0, 1] from hT]
  simp

private lemma iffGamma0MemZMod_2 (M : ℕ) (A : SL(2, ℤ)) : A ∈ Gamma0 M ↔ (M : ℤ) ∣ A 1 0 := by
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem matrixDetFinTwo_2 : PrimeRangeCondition_2 := by
  intro N p g β hp h00Impl h10Impl hPowEqPowNonneg_8 hg γ hγ
  have hdetImpl : β 0 0 * β 1 1 - β 0 1 * β 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact β.2
  have coprimeCard : ¬ (p : ℤ) ∣ N := by
    rintro ⟨k, hk⟩
    obtain ⟨m, hm⟩ := hPowEqPowNonneg_8
    rw [h00Impl, h10Impl, hm, hk] at hdetImpl
    have h1 : (p : ℤ) ∣ 1 := ⟨m + β 0 1 * k, by linear_combination -hdetImpl⟩
    exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h1)
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hcop : IsCoprime (p : ℤ) N := (Irreducible.coprime_iff_not_dvd hpp.irreducible).mpr coprimeCard
  have hdvd : ∀ A : SL(2, ℤ), A ∈ Gamma0 (p * N) ↔ (p : ℤ) ∣ A 1 0 ∧ (N : ℤ) ∣ A 1 0 := by
    intro A
    rw [iffGamma0MemZMod_2]
    push_cast
    exact ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
      fun h => hcop.mul_dvd h.1 h.2⟩
  have : Fact p.Prime := ⟨hp⟩
  let rep : Option (Fin p) → SL(2, ℤ) := fun i => i.elim 1 (fun j => β * ModularGroup.T ^ (j : ℕ))
  have hRepIdentity_4 : rep none = 1 := rfl
  have hRepEqModularGroup : ∀ j : Fin p, rep (some j) = β * ModularGroup.T ^ (j : ℕ) := fun _ => rfl
  have hrep : ∀ i, rep i ∈ Gamma0 N := by
    rintro (_ | j)
    · exact (Gamma0 N).one_mem
    · rw [iffGamma0MemZMod_2]
      simp only [hRepEqModularGroup, modularGroupIdentity_13, h10Impl]
      exact dvd_neg.mpr dvd_rfl
  have hsep : ∀ i i', rep i * (rep i')⁻¹ ∈ Gamma0 (p * N) → i = i' := by
    intro i i' hii'
    obtain ⟨h, -⟩ := (hdvd _).mp hii'
    rw [mulIdentity_1489] at h
    rcases i with _ | j <;> rcases i' with _ | j'
    · rfl
    · simp [hRepIdentity_4, hRepEqModularGroup, modularGroupIdentity_13, h10Impl] at h
      exact absurd h coprimeCard
    · simp [hRepIdentity_4, hRepEqModularGroup, modularGroupIdentity_13, h10Impl] at h
      exact absurd h coprimeCard
    · simp only [hRepEqModularGroup, modularGroupIdentity_13, h10Impl] at h
      have h' : (p : ℤ) ∣ N * (N * (((j' : ℕ) : ℤ) - ((j : ℕ) : ℤ))) := by
        convert h using 1; ring
      rcases hpp.dvd_or_dvd h' with h2 | h2
      · exact absurd h2 coprimeCard
      rcases hpp.dvd_or_dvd h2 with h3 | h3
      · exact absurd h3 coprimeCard
      have h4 := Int.eq_zero_of_abs_lt_dvd h3 (abs_lt.mpr ⟨by omega, by omega⟩)
      exact congrArg some (Fin.ext (by omega))
  have hex : ∀ δ ∈ Gamma0 N, ∃ i, δ * (rep i)⁻¹ ∈ Gamma0 (p * N) := by
    intro δ hδ
    rw [iffGamma0MemZMod_2] at hδ
    by_cases hc : (p : ℤ) ∣ δ 1 0
    · exact ⟨none, by rw [hRepIdentity_4, inv_one, mul_one, hdvd]; exact ⟨hc, hδ⟩⟩
    have hc' : ((δ 1 0 : ℤ) : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    let j : Fin p := ⟨(((δ 1 1 : ℤ) : ZMod p) * ((δ 1 0 : ℤ) : ZMod p)⁻¹).val, ZMod.val_lt _⟩
    refine ⟨some j, ?_⟩
    rw [hdvd, mulIdentity_1489]
    simp only [hRepEqModularGroup, modularGroupIdentity_13, h10Impl]
    refine ⟨?_, ?_⟩
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have h11Impl : ((β 1 1 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hPowEqPowNonneg_8
      have hj : (((j : ℕ) : ℤ) : ZMod p) = ((δ 1 1 : ℤ) : ZMod p) * ((δ 1 0 : ℤ) : ZMod p)⁻¹ := by
        rw [Int.cast_natCast]
        exact ZMod.natCast_zmod_val _
      rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_add, Int.cast_mul, h11Impl, hj]
      push_cast
      linear_combination (-(N : ZMod p) * ((δ 1 1 : ℤ) : ZMod p)) * mul_inv_cancel₀ hc'
    · exact dvd_sub (dvd_mul_of_dvd_left hδ _) (dvd_mul_of_dvd_right (dvd_neg.mpr dvd_rfl) _)
  have hsum : g + ∑ j ∈ Finset.range p, g ∣[(2 : ℤ)] (β * ModularGroup.T ^ j) =
      ∑ i : Option (Fin p), g ∣[(2 : ℤ)] rep i := by
    rw [Fintype.sum_option, hRepIdentity_4, SlashAction.slash_one, Finset.sum_range]
    rfl
  rw [hsum, SlashAction.sum_slash]
  choose f hf using fun i => hex _ (mul_mem (hrep i) hγ)
  have htermImpl : ∀ i, (g ∣[(2 : ℤ)] rep i) ∣[(2 : ℤ)] γ = g ∣[(2 : ℤ)] rep (f i) := by
    intro i
    rw [← SlashAction.slash_mul, ← inv_mul_cancel_right (rep i * γ) (rep (f i)),
      SlashAction.slash_mul, hg _ (hf i)]
  have hinj : Function.Injective f := by
    intro i i' h
    apply hsep
    have hmem := mul_mem (hf i) (inv_mem (hf i'))
    rw [h] at hmem
    convert hmem using 1
    group
  simp_rw [htermImpl]
  exact Equiv.sum_comp (Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj))
    (fun i => g ∣[(2 : ℤ)] rep i)

end Corollaries
