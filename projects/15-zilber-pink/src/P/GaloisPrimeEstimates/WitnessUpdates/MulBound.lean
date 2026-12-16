module
public import P.GaloisPrimeEstimates.WitnessUpdates.SubmoduleExpIdentity
public import P.GaloisPrimeEstimates.ResidueVariableParts.ExpIdentityTopBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisNeZeroTheory_4
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem quantitativeEq_4 {w : PairMemDomUpperData L} {tEq : UltrafilterTendstoAtTopRepData} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ]
    {SubmoduleMemPtsCondition : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ} (U : w.NeZeroCardLogPartData tEq σ κ SubmoduleMemPtsCondition β c) {N₁ N₂ : κ → ℕ} (h₁ : U.IntegralIdentityLogCondition N₁)
    (h₂ : U.IntegralIdentityLogCondition N₂) {X₁ : ∀ α, MixedSampleSpace → expIdentity w.D (N₁ α)} {X₂ : ∀ α, MixedSampleSpace → expIdentity w.D (N₂ α)} (hN : N₁ = N₂)
    (hX : HEq X₁ X₂) : U.rationalPointEqOne N₁ h₁ X₁ = U.rationalPointEqOne N₂ h₂ X₂ := by
  subst hN
  cases hX
  rfl

theorem submoduleIdentity_178 (w : PairMemDomUpperData L) {n n' : ℕ} (e : n = n') (X : MixedSampleSpace → expIdentity w.D n)
    (h : (MixedSampleSpace → expIdentity w.D n) = (MixedSampleSpace → expIdentity w.D n')) : w.submoduleInProof_5 1 (cast h X) = w.submoduleInProof_5 1 X := by
  subst e
  rfl

theorem quantitativeEq_5 {κ : Type} [DecidableEq κ] {S : Finset κ} {N N' : κ → ℕ} {α : κ} (h : α ∈ S) :
    quantitativeInProof_12 S N N' α = N' α := by
  simp [quantitativeInProof_12, h]

theorem quantitativeEq_3 {κ : Type} [DecidableEq κ] {S : Finset κ} {N N' : κ → ℕ} {α : κ} (h : α ∉ S) :
    quantitativeInProof_12 S N N' α = N α := by
  simp [quantitativeInProof_12, h]

theorem unfoldCastHeq (w : PairMemDomUpperData L) {κ : Type} [DecidableEq κ] {S : Finset κ} {N N' : κ → ℕ}
    (Y : ∀ α, MixedSampleSpace → expIdentity w.D (N α)) (Y' : ∀ α, MixedSampleSpace → expIdentity w.D (N' α)) {α : κ} (h : α ∈ S) :
    HEq (submoduleExpIdentity_14 w S Y Y' α) (Y' α) := by
  unfold submoduleExpIdentity_14
  split
  · exact cast_heq _ _
  · contradiction

theorem unfoldCastHeq_2 (w : PairMemDomUpperData L) {κ : Type} [DecidableEq κ] {S : Finset κ} {N N' : κ → ℕ}
    (Y : ∀ α, MixedSampleSpace → expIdentity w.D (N α)) (Y' : ∀ α, MixedSampleSpace → expIdentity w.D (N' α)) {α : κ} (h : α ∉ S) :
    HEq (submoduleExpIdentity_14 w S Y Y' α) (Y α) := by
  unfold submoduleExpIdentity_14
  split
  · contradiction
  · exact cast_heq _ _

theorem submoduleIdentity_167 (w : PairMemDomUpperData L) {κ : Type} [DecidableEq κ] {S : Finset κ} {N N' : κ → ℕ}
    (Y : ∀ α, MixedSampleSpace → expIdentity w.D (N α)) (Y' : ∀ α, MixedSampleSpace → expIdentity w.D (N' α)) {α : κ} (h : α ∈ S) :
    w.submoduleInProof_5 1 (submoduleExpIdentity_14 w S Y Y' α) = w.submoduleInProof_5 1 (Y' α) := by
  unfold submoduleExpIdentity_14
  split
  · exact submoduleIdentity_178 w (quantitativeEq_5 h).symm _ _
  · contradiction

theorem submoduleIdentity_188 (w : PairMemDomUpperData L) {κ : Type} [DecidableEq κ] {S : Finset κ} {N N' : κ → ℕ}
    (Y : ∀ α, MixedSampleSpace → expIdentity w.D (N α)) (Y' : ∀ α, MixedSampleSpace → expIdentity w.D (N' α)) {α : κ} (h : α ∉ S) :
    w.submoduleInProof_5 1 (submoduleExpIdentity_14 w S Y Y' α) = w.submoduleInProof_5 1 (Y α) := by
  unfold submoduleExpIdentity_14
  split
  · contradiction
  · exact submoduleIdentity_178 w (quantitativeEq_3 h).symm _ _

theorem mulBoundInProof_87 (hH : NeZeroMeasurableConditionCondition L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (realInProof : ℝ) (σ : L ≃ₐ[ℚ] L) (p : valuationSubringInProof L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ) (N N' : κ → ℕ) [∀ α, NeZero (N α)]
      [∀ α, NeZero (N' α)] (hN : ∀ α, K.CardLogCondition (N α)) (hN' : ∀ α, K.CardLogCondition (N' α))
      (Y : ∀ α, MixedSampleSpace → expIdentity w.D (N α)) (Y' : ∀ α, MixedSampleSpace → expIdentity w.D (N' α)) (rootsInProof : κ → ℕ) [∀ α, NeZero (rootsInProof α)]
      (Z : ∀ α, MixedSampleSpace → expIdentity w.D (rootsInProof α)), (∀ α, K.CardLogCondition (rootsInProof α)) → (∀ α, rootsInProof α * K.Γ ≤ 2 * N α) →
      (∀ (S : Finset κ) (α₀ : κ), α₀ ∉ S → IsUniformLocal (fun o => ((fun α => submoduleExpIdentity_14 w S Y Y' α o), Z α₀ o))) →
      (∀ S : Finset κ, IsUniformLocal (fun o α => submoduleExpIdentity_14 w S Y Y' α o)) →
    ∀ m : 𝓞 L, p.1.ι (σ • m) = 0 → Real.log (1 + NumberField.house (m : L)) ≤ sc.T ^ 2 →
      (∀ α, eventProbability (fun o => w.submoduleInProof_5 1 (Y' α) o ≠ w.submoduleInProof_5 1 (Y α) o + m * w.submoduleInProof_5 1 (Z α) o) ≤ sc.τ / 4) →
      dist (w.resInProof p (K.U.rationalPointEqOne N' (K.inlInrLeSelfPow hN') Y')) (w.resInProof p (K.U.rationalPointEqOne N (K.inlInrLeSelfPow hN) Y)) ≤
        Fintype.card κ * (2 * (4 * sc.T ^ (-9 : ℤ))) := by
  obtain ⟨c₂, hc₂⟩ := existsValuationSubringNeZero hH
  refine ⟨c₂, fun c hc cF w sc g realInProof σ p κ _ _ K N N' _ _ hN hN' Y Y' rootsInProof _ Z hZs hZN extInProof hU2Impl m hm houseInProof_8 hY => ?_⟩
  have hS : ∀ (S : Finset κ) (α : κ), K.CardLogCondition (quantitativeInProof_12 S N N' α) := fun S α => by
    unfold quantitativeInProof_12
    split_ifs
    exacts [hN' α, hN α]
  have key : ∀ S : Finset κ,
      dist (w.resInProof p (K.U.rationalPointEqOne (quantitativeInProof_12 S N N') (K.inlInrLeSelfPow (hS S)) (submoduleExpIdentity_14 w S Y Y')))
        (w.resInProof p (K.U.rationalPointEqOne N (K.inlInrLeSelfPow hN) Y)) ≤ S.card * (2 * (4 * sc.T ^ (-9 : ℤ))) := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · rw [quantitativeEq_4 K.U (K.inlInrLeSelfPow (hS ∅)) (K.inlInrLeSelfPow hN)
        (funext fun α => quantitativeEq_3 (Finset.notMem_empty α))
        (Function.hfunext rfl fun α α' h => by
          cases h
          exact unfoldCastHeq_2 w Y Y' (Finset.notMem_empty α))]
      simp
    · intro a S ha ih
      have hstepImpl := hc₂ c hc cF w sc g realInProof σ p κ K a (quantitativeInProof_12 S N N') (quantitativeInProof_12 (insert a S) N N')
        (K.inlInrLeSelfPow (hS S)) (K.inlInrLeSelfPow (hS _)) (hS S) (hS _)
        (fun α hα => by simp [quantitativeInProof_12, hα]) (submoduleExpIdentity_14 w S Y Y') (submoduleExpIdentity_14 w (insert a S) Y Y')
        (fun α hα => by
          by_cases hMemLpIdentity : α ∈ S
          · exact (unfoldCastHeq w Y Y' (Finset.mem_insert_of_mem hMemLpIdentity)).trans
              (unfoldCastHeq w Y Y' hMemLpIdentity).symm
          · exact (unfoldCastHeq_2 w Y Y' (by simp [hα, hMemLpIdentity])).trans
              (unfoldCastHeq_2 w Y Y' hMemLpIdentity).symm)
        (rootsInProof a) (Z a) (hZs a) (by rw [quantitativeEq_3 ha]; exact hZN a) (extInProof S a ha) (hU2Impl _) m hm houseInProof_8
        (by
          rw [submoduleIdentity_167 w Y Y' (Finset.mem_insert_self a S), submoduleIdentity_188 w Y Y' ha]
          exact hY a)
      calc _ ≤ _ := dist_triangle _ (w.resInProof p (K.U.rationalPointEqOne (quantitativeInProof_12 S N N') (K.inlInrLeSelfPow (hS S))
              (submoduleExpIdentity_14 w S Y Y'))) _
        _ ≤ 2 * (4 * sc.T ^ (-9 : ℤ)) + S.card * (2 * (4 * sc.T ^ (-9 : ℤ))) := add_le_add hstepImpl ih
        _ = (insert a S).card * (2 * (4 * sc.T ^ (-9 : ℤ))) := by
          rw [Finset.card_insert_of_notMem ha]
          push_cast
          ring
  have h := key Finset.univ
  rw [quantitativeEq_4 K.U (K.inlInrLeSelfPow (hS _)) (K.inlInrLeSelfPow hN')
    (funext fun α => quantitativeEq_5 (Finset.mem_univ α))
    (Function.hfunext rfl fun α α' h => by
      cases h
      exact unfoldCastHeq w Y Y' (Finset.mem_univ α))] at h
  simpa [Finset.card_univ] using h

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisNeZeroTheory_4
