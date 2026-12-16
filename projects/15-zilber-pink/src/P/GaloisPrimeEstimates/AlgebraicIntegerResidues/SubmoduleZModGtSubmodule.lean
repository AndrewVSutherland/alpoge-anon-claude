module
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.SubmoduleZMod2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.IsGaloisNeZeroTheory_6
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c : ℕ}
  {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
  {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14]
  {N : ℕ} [NeZero N] {AlgebraicNumbersImpl : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] (divisorsImage : NeZeroAlgebraicNumbersNoneData w sc g c σ₀ σ₁ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl)

private theorem valueNonneg_62 (A : MixedSampleSpace → Prop) : 0 ≤ eventProbability A := measureReal_nonneg

theorem submoduleZModGtSubmodule (P : Nat.Primes) (n : ℕ) {ε δ : ℝ} (v : ℤ)
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) (hE : w.ScCondition P n ε E divisorsImage.V)
    (hδ : eventProbability (fun o => w.submoduleInProof_5 1 (submoduleZMod_4 divisorsImage v) o ≠ w.submoduleInProof_5 1 divisorsImage.X o + (v : 𝓞 L) * w.submoduleInProof_5 1 (divisorsImage.U (.inr divisorsImage.j)) o) ≤ δ) :
    w.ScCondition P n (2 * ε + δ) (submoduleZMod_64 divisorsImage E (v : ZMod ((P : ℕ) ^ n))) fun α => w.submoduleInProof_5 1 (submoduleZMod_13 divisorsImage v α) := by
  set s : ZMod ((P : ℕ) ^ n) := (v : ZMod ((P : ℕ) ^ n)) with hs
  let e : (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) ≃
      (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
    { toFun := fun f i => Option.elim i.1 (f i + s * f (some (.inr divisorsImage.j), i.2)) fun _ => f i
      invFun := fun f i => Option.elim i.1 (f i - s * f (some (.inr divisorsImage.j), i.2)) fun _ => f i
      left_inv := by
        intro f
        funext i
        rcases i with ⟨_ | γ, τ'⟩ <;> simp
      right_inv := by
        intro f
        funext i
        rcases i with ⟨_ | γ, τ'⟩ <;> simp }
  refine ⟨?_, ?_⟩
  · convert ExportDependsOnTheory.submoduleIndep hE.1 e
    all_goals first | rfl | (classical exact inferInstance)
  · rintro (_ | γ) τ'
    · have hA := hE.2 none τ'
      have hB := hE.2 (some (.inr divisorsImage.j)) τ'
      have hsub : ∀ o, submoduleZMod_64 divisorsImage E s (none, τ') o ≠ w.fractionRingAlgebraMap P n (τ' • w.submoduleInProof_5 1 (submoduleZMod_13 divisorsImage v none) o) →
          (E (none, τ') o ≠ w.fractionRingAlgebraMap P n (τ' • divisorsImage.V none o) ∨
            E (some (.inr divisorsImage.j), τ') o ≠ w.fractionRingAlgebraMap P n (τ' • divisorsImage.V (some (.inr divisorsImage.j)) o)) ∨
          w.submoduleInProof_5 1 (submoduleZMod_4 divisorsImage v) o ≠ w.submoduleInProof_5 1 divisorsImage.X o + (v : 𝓞 L) * w.submoduleInProof_5 1 (divisorsImage.U (.inr divisorsImage.j)) o := by
        intro o h
        by_contra hc
        push_neg at hc
        obtain ⟨⟨h1, h2⟩, h3⟩ := hc
        apply h
        show E (none, τ') o + s * E (some (.inr divisorsImage.j), τ') o = w.fractionRingAlgebraMap P n (τ' • w.submoduleInProof_5 1 (submoduleZMod_4 divisorsImage v) o)
        have hvImpl : τ' • ((v : 𝓞 L)) = (v : 𝓞 L) := by
          first
            | (rw [← zsmul_one, smul_comm, smul_one])
            | simp
        rw [h3, h1, h2, smul_add, smul_mul', map_add, hvImpl]
        congr 1
        rw [hs, ← zsmul_eq_mul, ← map_zsmul, zsmul_eq_mul]
        rfl
      have hE0 : 0 ≤ ε := le_trans (valueNonneg_62 _) hA
      calc eventProbability (fun o => submoduleZMod_64 divisorsImage E s (none, τ') o ≠ w.fractionRingAlgebraMap P n (τ' • w.submoduleInProof_5 1 (submoduleZMod_13 divisorsImage v none) o))
          ≤ eventProbability (fun o => (E (none, τ') o ≠ w.fractionRingAlgebraMap P n (τ' • divisorsImage.V none o) ∨
              E (some (.inr divisorsImage.j), τ') o ≠ w.fractionRingAlgebraMap P n (τ' • divisorsImage.V (some (.inr divisorsImage.j)) o)) ∨
              w.submoduleInProof_5 1 (submoduleZMod_4 divisorsImage v) o ≠ w.submoduleInProof_5 1 divisorsImage.X o + (v : 𝓞 L) * w.submoduleInProof_5 1 (divisorsImage.U (.inr divisorsImage.j)) o) :=
            measureReal_mono (fun o h => hsub o h)
        _ ≤ eventProbability (fun o => E (none, τ') o ≠ w.fractionRingAlgebraMap P n (τ' • divisorsImage.V none o)) +
              eventProbability (fun o => E (some (.inr divisorsImage.j), τ') o ≠ w.fractionRingAlgebraMap P n (τ' • divisorsImage.V (some (.inr divisorsImage.j)) o)) +
              eventProbability (fun o => w.submoduleInProof_5 1 (submoduleZMod_4 divisorsImage v) o ≠ w.submoduleInProof_5 1 divisorsImage.X o + (v : 𝓞 L) * w.submoduleInProof_5 1 (divisorsImage.U (.inr divisorsImage.j)) o) := by
            refine le_trans (measureReal_union_le _ _) ?_
            exact add_le_add (measureReal_union_le _ _) le_rfl
        _ ≤ 2 * ε + δ := by linarith
    · have hA := hE.2 (some γ) τ'
      have hValueNonneg : 0 ≤ δ := le_trans (valueNonneg_62 _) hδ
      have hE0 : 0 ≤ ε := le_trans (valueNonneg_62 _) hA
      have heq : (fun o => submoduleZMod_64 divisorsImage E s (some γ, τ') o ≠ w.fractionRingAlgebraMap P n (τ' • w.submoduleInProof_5 1 (submoduleZMod_13 divisorsImage v (some γ)) o)) =
          fun o => E (some γ, τ') o ≠ w.fractionRingAlgebraMap P n (τ' • divisorsImage.V (some γ) o) := rfl
      rw [heq]
      linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl.IsGaloisNeZeroTheory_6
