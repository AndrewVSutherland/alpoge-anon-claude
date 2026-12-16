module
public import P.GaloisPrimeEstimates.ProfileRealization.LamMatrix
public import P.ResidueBoxProfiles.RationalPointProperty.DistEqCone

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem zModLePow_2 (w : PairMemDomUpperData L) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {X : (α : σ) → MixedSampleSpace → expIdentity w.D (q α)} (hX : IsUniformLocal fun o α => X α o) {P : Nat.Primes} (hP : P ∈ w.submoduleAddSubmonoid)
    {n : ℕ} [NeZero ((P : ℕ) ^ n)] (hm : ∀ α, (P : ℕ) ^ n ≤ q α) :
    ∃ E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n), IsUniformLocal (fun o α => E α o) ∧
      ∀ α, eventProbability (fun o => E α o ≠ w.fractionRingAlgebraMap P n (w.submoduleInProof_5 β (X α) o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q α := by
  have hZImpl : Loc (fun _ : MixedSampleSpace => ()) := ⟨∅, fun _ _ _ => rfl⟩
  have hind : Indep (fun o α => X α o) (fun _ : MixedSampleSpace => ()) := by
    refine ⟨hX.1, hZImpl, fun c z => ?_⟩
    cases z
    simp [eventProbability]
  obtain ⟨Θ, _, _, _, E, Q, dec, -, hdec, hGt_9, -, hpr⟩ := expIdentityLePow w (β := β) hX hZImpl hind hP hm
  refine ⟨E, ?_, fun α => ?_⟩
  · have hbal_2 : SubmoduleCondition_3 (fun (x : (α : σ) → ZMod ((P : ℕ) ^ n) × Θ α) (α : σ) => (x α).1) := by
      intro c
      have e : {x : (α : σ) → ZMod ((P : ℕ) ^ n) × Θ α // (fun α => (x α).1) = c} ≃ ((α : σ) → Θ α) :=
        { toFun := fun x α => (x.1 α).2
          invFun := fun b => ⟨fun α => (c α, b α), rfl⟩
          left_inv := fun x => by
            obtain ⟨x, hx⟩ := x
            subst hx
            rfl
          right_inv := fun b => rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_pi, Fintype.card_pi,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun α _ => ?_
      rw [Fintype.card_prod, mul_comm]
    exact hGt_9.comp hbal_2
  · refine le_trans ?_ (hpr α)
    unfold eventProbability
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro o ho
    simp only [Set.mem_setOf_eq] at ho ⊢
    intro heq
    apply ho
    show E α o = w.fractionRingAlgebraMap P n (lieLeNorm (w.linearIndependentMemSubmodule β) (X α o))
    rw [heq, hdec]

theorem PairMemDomUpperData.distEqCone_2 (w : PairMemDomUpperData L) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    {A B : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, MeasurableCondition n (A α)) (hB : ∀ α, MeasurableCondition n (B α))
    {E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal fun o α => E α o) :
    dist (w.derivationInProof.lNeCard P n A E) (w.derivationInProof.lNeCard P n B E) ^ 2 = ∑ α, Cone.finrankZMod (P : ℕ) n (A α) (B α) := by
  exact w.derivationInProof.distEqCone_2 hP hA hB hE

end ZeroFreeHalfPlane.Field.QuantitativeImpl
