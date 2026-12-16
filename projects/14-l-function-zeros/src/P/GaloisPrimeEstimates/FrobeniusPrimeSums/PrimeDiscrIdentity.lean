module

public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.IsCyclotomicExtensionGalEquivZMod
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.CardIdealEqFinrank

@[expose] public section

namespace ZeroFreeHalfPlane.EvalDistinctExpSymCondition

open NumberField

namespace GalEquivZModSmulOfPowEqApplyOfPowTheory

theorem isCyclotomicExtensionEqP (N : ℕ) [NeZero N] {p : ℕ} (coprimeCard : ¬ p ∣ N)
    (c : CyclotomicField N ℚ ≃ₐ[ℚ] CyclotomicField N ℚ) {P : Ideal (𝓞 (CyclotomicField N ℚ))}
    (hP : P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 (CyclotomicField N ℚ)))
    (hc : IsArithFrobAt ℤ c P) :
    ((IsCyclotomicExtension.Rat.galEquivZMod N (CyclotomicField N ℚ) c : (ZMod N)ˣ) : ZMod N) =
      p := by
  obtain ⟨hPp, hXDistinct⟩ := hP
  have hζ := (IsCyclotomicExtension.zeta_spec N ℚ (CyclotomicField N ℚ)).toInteger_isPrimitiveRoot
  have hunder : P.under ℤ = Ideal.span {(p : ℤ)} := hXDistinct.over.symm
  have hN : ((N : ℕ) : 𝓞 (CyclotomicField N ℚ)) ∉ P := by
    intro h
    have h' : ((N : ℕ) : ℤ) ∈ P.under ℤ := by
      show _ ∈ Ideal.comap _ P
      rw [Ideal.mem_comap]
      simpa using h
    rw [hunder, Ideal.mem_span_singleton] at h'
    exact coprimeCard (Int.natCast_dvd_natCast.mp h')
  have h1 := hc.apply_of_pow_eq_one hζ.pow_eq_one hN
  rw [hunder, Int.card_ideal_quot, MulSemiringAction.toAlgHom_apply,
    IsCyclotomicExtension.Rat.galEquivZMod_smul_of_pow_eq N _ c hζ.pow_eq_one,
    (hζ.isOfFinOrder (NeZero.ne _)).pow_eq_pow_iff_modEq, ← hζ.eq_orderOf,
    ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val] at h1
  exact h1

end GalEquivZModSmulOfPowEqApplyOfPowTheory

theorem primeDiscrIdentity_2 (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) {p : ℕ}
    (hp : p.Prime) (coprimeCard : ¬ p ∣ N) (hd : ¬ (p : ℤ) ∣ discr (CyclotomicField N ℚ)) :
    ∑ c, isCyclotomicExtensionGalEquivZMod N χ c * (frobeniusWeight (CyclotomicField N ℚ) c p : ℂ) = χ p := by
  classical
  have key : ∀ c, isCyclotomicExtensionGalEquivZMod N χ c * (frobeniusWeight (CyclotomicField N ℚ) c p : ℂ) =
      χ p * (frobeniusWeight (CyclotomicField N ℚ) c p : ℂ) := by
    intro c
    by_cases h : frobeniusWeight (CyclotomicField N ℚ) c p = 0
    · simp [h]
    · have h0 : Nat.card {P : Ideal (𝓞 (CyclotomicField N ℚ)) //
          P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 (CyclotomicField N ℚ)) ∧
          IsArithFrobAt ℤ c P} ≠ 0 := by
        intro h0
        apply h
        simp only [frobeniusWeight, hp, hd, not_false_eq_true, and_self, ↓reduceIte, h0,
          Nat.cast_zero, zero_div]
      obtain ⟨⟨P, hP, hc⟩⟩ := (Nat.card_ne_zero.mp h0).1
      rw [isCyclotomicExtensionGalEquivZMod, GalEquivZModSmulOfPowEqApplyOfPowTheory.isCyclotomicExtensionEqP N coprimeCard c hP hc]
  rw [Finset.sum_congr rfl fun c _ => key c, ← Finset.mul_sum, ← Complex.ofReal_sum,
    primeDiscrEqOne (CyclotomicField N ℚ) hp hd, Complex.ofReal_one, mul_one]

end ZeroFreeHalfPlane.EvalDistinctExpSymCondition
