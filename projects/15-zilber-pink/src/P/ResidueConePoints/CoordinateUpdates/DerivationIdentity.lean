module
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.SubmoduleZMod2
public import P.ResidueConePoints.CoordinateUpdates.FoldrCone
public import P.ResidueConePoints.CoordinateUpdates.RealUpdateOfNe
public import P.ResidueConePoints.CoordinateUpdates.UpdateHconv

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

open Classical in
theorem derivationIdentity_74 (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) (n : ℕ) (hb : ∀ i, MeasurableCondition n (divisorsImage.b i))
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) (hE : IsUniformLocal fun o i => E i o)
    (s : ZMod ((P : ℕ) ^ n)) :
    w.derivationInProof.lNeCard P n divisorsImage.b (submoduleZMod_64 divisorsImage E s) =
      w.derivationInProof.lNeCard P n divisorsImage.b (submoduleZMod_3 E (none, divisorsImage.τ) (some (.inr divisorsImage.j), divisorsImage.τ) s) := by
  rw [PairMemDomUpperData.coreIdentity_2 _ P hP, PairMemDomUpperData.coreIdentity_2 _ P hP]
  congr 1
  let H : Finset (L ≃ₐ[ℚ] L) → Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n) :=
    fun T i o => if i.1 = none ∧ i.2 ∈ T then E i o + s * E (some (.inr divisorsImage.j), i.2) o else E i o
  have hNeInProof : ∀ τ' : L ≃ₐ[ℚ] L,
      ((none, τ') : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ≠ (some (.inr divisorsImage.j), τ') := by
    intro τ' h
    simp at h
  have h1 : H {divisorsImage.τ} = submoduleZMod_3 E (none, divisorsImage.τ) (some (.inr divisorsImage.j), divisorsImage.τ) s := by
    funext i o
    rcases i with ⟨_ | γ, τ'⟩
    · by_cases h : τ' = divisorsImage.τ
      · subst h; simp [H, submoduleZMod_3]
      · simp [H, submoduleZMod_3, Function.update_apply, h]
    · simp [H, submoduleZMod_3, Function.update_apply]
  have step : ∀ (T : Finset (L ≃ₐ[ℚ] L)) (a : L ≃ₐ[ℚ] L), a ∉ T → a ≠ divisorsImage.τ →
      H (insert divisorsImage.τ (insert a T)) = submoduleZMod_3 (H (insert divisorsImage.τ T)) (none, a) (some (.inr divisorsImage.j), a) s := by
    intro T a haTImpl hRingHomIdentity_7
    funext i o
    rcases i with ⟨_ | γ, τ'⟩
    · by_cases h : τ' = a
      · subst h; simp [H, submoduleZMod_3, haTImpl, hRingHomIdentity_7]
      · simp [H, submoduleZMod_3, Function.update_apply, h]
    · simp [H, submoduleZMod_3, Function.update_apply]
  have key : ∀ T : Finset (L ≃ₐ[ℚ] L), divisorsImage.τ ∉ T →
      (IsUniformLocal fun o i => H (insert divisorsImage.τ T) i o) ∧
        Cone.lNeCard (w.derivationInProof.sys P hP) n divisorsImage.b (fun o i => H (insert divisorsImage.τ T) i o) =
          Cone.lNeCard (w.derivationInProof.sys P hP) n divisorsImage.b (fun o i => H {divisorsImage.τ} i o) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨?_, rfl⟩
      simp only [insert_empty_eq, h1]
      exact ZeroFreeHalfPlane.MeasurableIndicatorConstIffMemMapTheory.updateGt hE (hNeInProof divisorsImage.τ) s
    | @insert a T haTImpl ih =>
      intro hτ
      have hRingHomIdentity_7 : a ≠ divisorsImage.τ := fun h => hτ (h ▸ Finset.mem_insert_self a T)
      have ih' := ih fun h => hτ (Finset.mem_insert_of_mem h)
      rw [step T a haTImpl hRingHomIdentity_7]
      refine ⟨ZeroFreeHalfPlane.MeasurableIndicatorConstIffMemMapTheory.updateGt ih'.1 (hNeInProof a) s, ?_⟩
      rw [← ih'.2]
      have hcondImpl : ∀ m, ∀ μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange (P : ℕ),
          divisorsImage.b (none, a) (m + ((0 : Fin 2) : ℕ)) μ ≤ divisorsImage.b (some (.inr divisorsImage.j), a) m μ := by
        intro m μ _
        simp [NeZeroAlgebraicNumbersNoneData.b, divisorsImage.eq a hRingHomIdentity_7]
      have hsh := Cone.updateIdentity (w.derivationInProof.sys P hP) hb (hNeInProof a) (0 : Fin 2) hcondImpl 1 s ih'.1
      rw [← hsh]
      congr 1
      funext o i
      by_cases hi : i = (none, a)
      · subst hi; simp [submoduleZMod_3]
      · simp [submoduleZMod_3, Function.update_apply, hi]
  have hallImpl : submoduleZMod_64 divisorsImage E s = H (insert divisorsImage.τ (Finset.univ.erase divisorsImage.τ)) := by
    funext i o
    rcases i with ⟨_ | γ, τ'⟩
    · simp [H, submoduleZMod_64]
    · simp [H, submoduleZMod_64]
  rw [hallImpl, (key _ (Finset.notMem_erase _ _)).2, h1]

open Classical in
theorem derivationIdentity_26 (P : Nat.Primes) (hP : 7 ≤ (P : ℕ))
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n)) (hE : IsUniformLocal fun o i => E i o)
    (s : ZMod ((P : ℕ) ^ sc.n)) :
    w.derivationInProof.lNeCard P sc.n divisorsImage.b (submoduleZMod_64 divisorsImage E s) =
      w.derivationInProof.lNeCard P sc.n divisorsImage.b (submoduleZMod_3 E (none, divisorsImage.τ) (some (.inr divisorsImage.j), divisorsImage.τ) s) := by
  have hb : ∀ i, MeasurableCondition sc.n (divisorsImage.b i) := by
    intro i
    obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := divisorsImage.of_applyInProof i
    refine ⟨fun m => ?_, ⟨divisorsImage.matrixInProof_19.toNNReal * B, fun m μ => mul_le_mul_of_nonneg_left (hB m μ) (zero_le)⟩,
      fun m μ => mul_le_mul_of_nonneg_left (hd m μ) (zero_le), fun m hm' => ?_⟩
    · exact (hm m).const_mul _
    · funext μ
      simp [NeZeroAlgebraicNumbersNoneData.b, hz m hm']
  exact derivationIdentity_74 divisorsImage P hP sc.n hb E hE s

end ZeroFreeHalfPlane.Field.QuantitativeImpl.IsGaloisNeZeroTheory_6
