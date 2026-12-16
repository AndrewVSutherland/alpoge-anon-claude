import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ExplicitFormulaBounds.IsGreatestIsSquare
import P.ClassFieldTheory.ExplicitFormulaBounds.HeightOneSpectrum
import P.ClassFieldTheory.ArtinReciprocity.InertiaIffRamificationIdx
import P.ClassFieldTheory.ExplicitFormulaBounds.HeightOneSpectrum2

namespace DeductionImpl
namespace IicPrimeCardCondition

open NumberField IsDedekindDomain
open scoped Pointwise

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem wIdentity_20 {σ : Gal(L/K)} (w : HeightOneSpectrum (𝓞 (intermediateFieldInProof_37 σ)))
    (hw : w ∈ heightOneSpectrum_4 (galIntermediateField σ)) (hp : (Ideal.absNorm w.asIdeal).Prime)
    (hd : ¬ w.asIdeal ∣ differentIdeal ℤ (𝓞 (intermediateFieldInProof_37 σ))) :
    ∃ Q ∈ heightOneSpectrum_20 σ (Ideal.absNorm w.asIdeal), heightOneSpectrum_16 (intermediateFieldInProof_37 σ) Q = w := by
  obtain ⟨Q, isMaximalInProof_12, hAevalEqZero_2, hIE, hFE⟩ := hw
  have hw1 : w.asIdeal.ramificationIdx ℤ = 1 := by
    rw [dvd_differentIdeal_iff, not_not] at hd
    exact w.asIdeal.ramificationIdx_eq_one ℤ
  have hMulEqMulComm : Q.ramificationIdx (𝓞 (intermediateFieldInProof_37 σ)) = 1 :=
    (inertiaIffRamificationIdx (K := intermediateFieldInProof_37 σ) (L := L)).mp hIE
  have : Q.LiesOver w.asIdeal := ⟨hAevalEqZero_2.symm⟩
  have hAevalNePoint : Q.ramificationIdx ℤ = 1 := by
    rw [Ideal.ramificationIdx_tower (R := ℤ) w.asIdeal Q, hw1, hMulEqMulComm]
  have comapAlgebraMap_11 : Q.ramificationIdx (𝓞 K) = 1 := by
    have h := Ideal.ramificationIdx_tower (R := ℤ) (Q.under (𝓞 K)) Q
    rw [hAevalNePoint] at h
    exact (mul_eq_one.mp h.symm).2
  have hIK : Q.inertia Gal(L/K) = ⊥ := inertiaIffRamificationIdx.mpr comapAlgebraMap_11
  have hvw : w.asIdeal.under (𝓞 K) = Q.under (𝓞 K) := by rw [← hAevalEqZero_2, Ideal.under_under]
  have : w.asIdeal.LiesOver (Q.under (𝓞 K)) := ⟨hvw.symm⟩
  have hN : Ideal.absNorm (Q.under (𝓞 K)) = Ideal.absNorm w.asIdeal := by
    have h := Ideal.absNorm_pow_inertiaDeg (Q.under (𝓞 K)) w.asIdeal
    exact ((hp.pow_eq_iff).mp h).1
  have hcard : Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) =
      Nat.card (𝓞 (intermediateFieldInProof_37 σ) ⧸ Q.under (𝓞 (intermediateFieldInProof_37 σ))) := by
    rw [hAevalEqZero_2, ← Submodule.cardQuot_apply, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply,
      ← Ideal.absNorm_apply, hN]
  have tagInProof_11 : IsArithFrobAt (𝓞 K) σ Q := by
    intro x
    have h := hFE x
    rw [hcard]
    convert h using 2
    exact RingOfIntegers.ext (conjActEq σ (x : L)).symm
  refine ⟨⟨Q, isMaximalInProof_12.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q⟩, ⟨hIK, tagInProof_11, ?_⟩, ?_⟩
  · show (Ideal.absNorm (Q.under (𝓞 K)) : ℝ) ≤ (Ideal.absNorm w.asIdeal : ℝ)
    rw [hN]
  · exact HeightOneSpectrum.ext hAevalEqZero_2

end

end IicPrimeCardCondition
end DeductionImpl
