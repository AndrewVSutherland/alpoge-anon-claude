module
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Complex

private lemma expIdentity_205 (M : ℕ) :
    expInProof_17 M 1 = exp (2 * Real.pi * I / ((M ^ 2 : ℕ) : ℂ)) := by
  simp [expInProof_17]

private lemma isPrimitiveRoot_15 {M : ℕ} (hM : 0 < M) :
    IsPrimitiveRoot (expInProof_17 M 1) (M ^ 2) := by
  rw [expIdentity_205]
  exact isPrimitiveRoot_exp _ (pow_ne_zero 2 hM.ne')

private lemma isPrimitiveRootIdentity_3 {M : ℕ} (hM : 0 < M) {L : Type} [Field L] (i : L →+* ℂ)
    {isOfFinOrderInProof_8 : L} (isPrimitiveRoot_16 : IsPrimitiveRoot isOfFinOrderInProof_8 (M ^ 2)) :
    ∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2) ∧ i ζ = expInProof_17 M 1 := by
  have : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  have hi : IsPrimitiveRoot (i isOfFinOrderInProof_8) (M ^ 2) := isPrimitiveRoot_16.map_of_injective i.injective
  obtain ⟨j, -, hj⟩ :=
    hi.eq_pow_of_pow_eq_one (isPrimitiveRoot_15 hM).pow_eq_one
  have hmapImpl : i (isOfFinOrderInProof_8 ^ j) = expInProof_17 M 1 := by rw [map_pow, hj]
  refine ⟨isOfFinOrderInProof_8 ^ j, ?_, hmapImpl⟩
  refine IsPrimitiveRoot.of_map_of_injective (f := i) ?_ i.injective
  rw [hmapImpl]
  exact isPrimitiveRoot_15 hM

private lemma coprimeIdentity_2 {M : ℕ} (hM : 0 < M) {z : ℂ}
    (hz : IsPrimitiveRoot z (M ^ 2)) :
    ∃ k : ℕ, Nat.Coprime k M ∧ z = expInProof_17 M k := by
  obtain ⟨k, -, hk, hLogLeZ_2⟩ := (isPrimitiveRoot_iff z (M ^ 2) (pow_ne_zero 2 hM.ne')).1 hz
  refine ⟨k, Nat.Coprime.coprime_dvd_right (dvd_pow_self M two_ne_zero) hk, ?_⟩
  rw [← hLogLeZ_2, expInProof_17, mul_div_assoc]

theorem coprimeIdentityMapOfInjective : IsPrimitiveRootExpCondition := by
  intro M hM L _ i s ⟨isOfFinOrderInProof_8, isPrimitiveRoot_16⟩
  obtain ⟨ζ, hζ, hIsPrimitiveRoot⟩ := isPrimitiveRootIdentity_3 hM i isPrimitiveRoot_16
  obtain ⟨k, hk, hCoprimeIdentityMapOfInjective⟩ := coprimeIdentity_2 hM (hζ.map_of_injective s.injective)
  refine ⟨⟨ζ, hIsPrimitiveRoot⟩, k, hk, fun ζ' hζ' => ?_⟩
  rw [i.injective (hζ'.trans hIsPrimitiveRoot.symm), hCoprimeIdentityMapOfInjective]

end Arithmetic.AbelianHeights
