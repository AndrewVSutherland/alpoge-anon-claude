module

public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.DisjointUnion
public import P.GaloisPrimeEstimates.WitnessUpdates.SubEqSubmoduleSystem

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem idealIdentity_134 (p : valuationSubringInProof L) (a : 𝓞 L) :
    p.1.ι a ^ Ideal.absNorm p.1.isPrimeIffEval = p.1.ι a := by
  classical
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  obtain ⟨hN, -, -⟩ := ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.idealEqLogIdeal p
  haveI hmax : (RingHom.ker p.1.ι).IsMaximal := (ringHomKer_2 (L := L) (p.1.P : ℕ) p.1.ι).1
  letI : Field (𝓞 L ⧸ RingHom.ker p.1.ι) := Ideal.Quotient.field _
  have hcard : Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = Ideal.absNorm p.1.isPrimeIffEval := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    rfl
  have hNeInProof : Ideal.absNorm p.1.isPrimeIffEval ≠ 0 := by
    rw [hN]
    exact pow_ne_zero _ p.1.P.2.ne_zero
  haveI : Finite (𝓞 L ⧸ RingHom.ker p.1.ι) := Nat.finite_of_card_ne_zero (hcard ▸ hNeInProof)
  letI : Fintype (𝓞 L ⧸ RingHom.ker p.1.ι) := Fintype.ofFinite _
  have h1 := FiniteField.pow_card (Ideal.Quotient.mk (RingHom.ker p.1.ι) a)
  rw [← Nat.card_eq_fintype_card, hcard] at h1
  have h2 := congrArg (RingHom.kerLift p.1.ι) h1
  rwa [map_pow, RingHom.kerLift_mk] at h2

theorem frameEqPow (E : LocalResolutionData L) (k : ℕ) (a : 𝓞 L) :
    E.p.1.ι ((E.frameInProof ^ k) • a) = E.p.1.ι a ^ ((E.p.1.P : ℕ) ^ k) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_smul, E.frob, ih, ← pow_mul, ← pow_succ]

theorem oneIdentity_306 (E : LocalResolutionData L) (ρ : L ≃ₐ[ℚ] L) (h : ∀ a : 𝓞 L, E.p.1.ι (ρ • a) = E.p.1.ι a) :
    ρ = 1 := by
  haveI : Fact (E.p.1.P : ℕ).Prime := ⟨E.p.1.P.2⟩
  obtain ⟨σ₀, -, huniq⟩ := powIdentity_36 (L := L) (E.p.1.P : ℕ) E.p.2 E.p.1.ι
  have h1 : ∀ x : 𝓞 L, E.p.1.ι ((ρ * E.frameInProof) • x) = E.p.1.ι x ^ (E.p.1.P : ℕ) := fun x => by
    rw [mul_smul, h, E.frob]
  have h2 : ρ * E.frameInProof = 1 * E.frameInProof :=
    ((huniq _ h1).trans (huniq _ E.frob).symm).trans (one_mul _).symm
  exact mul_right_cancel h2

theorem frameEqCard_2 (E : LocalResolutionData L) (f : ℕ) (hf : Ideal.absNorm E.p.1.isPrimeIffEval = E.P ^ f) :
    E.frameInProof ^ f = 1 ∧ f ≤ Fintype.card E.w.D := by
  obtain ⟨hN, -, hle⟩ := ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.idealEqLogIdeal E.p
  have hfd : logIdeal_5 L E.p.1.P E.p.1.isPrimeIffEval = f :=
    Nat.pow_right_injective E.p.1.P.2.two_le (hN.symm.trans hf)
  refine ⟨E.oneIdentity_306 _ fun a => ?_, ?_⟩
  · rw [frameEqPow]
    have h := idealIdentity_134 E.p a
    rwa [hf] at h
  · rw [← Module.finrank_eq_card_basis E.w.b, ← hfd]
    exact hle

theorem frameIdentity_7 (E : LocalResolutionData L) (τ τ' : L ≃ₐ[ℚ] L)
    (h : RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ'))) :
    ∃ c : ℕ, τ' = E.frameInProof ^ c * τ := by
  haveI : Fact (E.p.1.P : ℕ).Prime := ⟨E.p.1.P.2⟩
  have hm := (Set.ext_iff.mp (algebraicClosureEqRange (L := L) (E.p.1.P : ℕ)
    (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)))
    (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ'))).mp h.symm
  obtain ⟨i, hi⟩ := hm
  have hptImpl : ∀ a : 𝓞 L, E.p.1.ι (τ' • a) = E.p.1.ι ((E.frameInProof ^ (i : ℕ) * τ) • a) := fun a => by
    have hx := RingHom.congr_fun hi a
    simp only [RingHom.comp_apply, MulSemiringAction.toRingHom_apply, iterateFrobenius_def] at hx
    rw [mul_smul, frameEqPow, ← hx]
  refine ⟨i, ?_⟩
  have hρ := E.oneIdentity_306 (τ' * (E.frameInProof ^ (i : ℕ) * τ)⁻¹) fun b => by
    rw [mul_smul, hptImpl, smul_inv_smul]
  exact mul_inv_eq_one.mp hρ

end ArtinLSeries.LocalResolutionData

end

