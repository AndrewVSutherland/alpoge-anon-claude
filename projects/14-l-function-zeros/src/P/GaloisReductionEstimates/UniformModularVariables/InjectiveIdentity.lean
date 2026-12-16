module
public import Mathlib
public import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.GaussianModelRealization.PartitionPaths.ProductSubmodules

@[expose] public section

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.CardEqOfBijectiveInvFunEqTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

open Classical in
private def rangeInvFun {A B : Type} [Nonempty B] (ψ : B → A) (x : A × B) : B :=
  if x.1 ∈ Set.range ψ then Function.invFun ψ x.1 else x.2

private theorem cardRange_2 {A B : Type} [Fintype A] [Fintype B] [Nonempty B] (ψ : B → A)
    (hψ : Function.Injective ψ) : SubmoduleCondition_3 (rangeInvFun ψ) := by
  classical
  intro c
  have hSLeUniv : Nat.card {x : A × B // rangeInvFun ψ x = c} = Fintype.card A := by
    let φ : {x : A × B // rangeInvFun ψ x = c} → A := fun x =>
      if x.1.1 ∈ Set.range ψ then ψ x.1.2 else x.1.1
    have hφ : Function.Bijective φ := by
      constructor
      · rintro ⟨⟨a, b⟩, hx⟩ ⟨⟨a', b'⟩, hx'⟩ h
        by_cases ha : a ∈ Set.range ψ <;> by_cases ha' : a' ∈ Set.range ψ
        · dsimp only [φ] at h
          simp only [ha, ha', ↓reduceIte] at h
          have hb : ψ b = ψ b' := h
          have hb' : b = b' := hψ hb
          have h1 : Function.invFun ψ a = c := by simpa [rangeInvFun, ha] using hx
          have h2 : Function.invFun ψ a' = c := by simpa [rangeInvFun, ha'] using hx'
          have h1Impl : a = ψ c := by rw [← h1]; exact (Function.invFun_eq ha).symm
          have h2' : a' = ψ c := by rw [← h2]; exact (Function.invFun_eq ha').symm
          subst hb' h1Impl h2'
          rfl
        · dsimp only [φ] at h
          simp only [ha, ha', ↓reduceIte] at h
          have h' : ψ b = a' := h
          exact absurd ⟨b, h'⟩ ha'
        · dsimp only [φ] at h
          simp only [ha, ha', ↓reduceIte] at h
          have h' : a = ψ b' := h
          exact absurd ⟨b', h'.symm⟩ ha
        · dsimp only [φ] at h
          simp only [ha, ha', ↓reduceIte] at h
          have h' : a = a' := h
          have hb : b = c := by simpa [rangeInvFun, ha] using hx
          have hb' : b' = c := by simpa [rangeInvFun, ha'] using hx'
          subst h' hb hb'
          rfl
      · intro a
        by_cases ha : a ∈ Set.range ψ
        · obtain ⟨b, rfl⟩ := ha
          have hc : rangeInvFun ψ (ψ c, b) = c := by
            simp only [rangeInvFun, Set.mem_range_self, ite_true]
            exact Function.leftInverse_invFun hψ c
          refine ⟨⟨(ψ c, b), hc⟩, ?_⟩
          simp [φ]
        · have hc : rangeInvFun ψ (a, c) = c := by simp only [rangeInvFun, ha, ↓reduceIte]
          refine ⟨⟨(a, c), hc⟩, ?_⟩
          simp only [φ, ha, ↓reduceIte]
    rw [Nat.card_eq_of_bijective φ hφ, Nat.card_eq_fintype_card]
  rw [hSLeUniv, Fintype.card_prod]

theorem existsSubmoduleRange {A B : Type} [Fintype A] [Fintype B] [Nonempty B] (ψ : B → A)
    (hψ : Function.Injective ψ) {G : MixedSampleSpace → A} (hG : IsUniformLocal G) :
    ∃ V : MixedSampleSpace → B, IsUniformLocal V ∧ ∀ ω, G ω ∈ Set.range ψ → ψ (V ω) = G ω := by
  classical
  obtain ⟨F, hF, hFG⟩ := isRatLeSqrt B hG.1
  have pairInProof_27 : IsUniformLocal (pairVariables G F) := indepIff.2 ⟨hG, hF, hFG.symm⟩
  refine ⟨rangeInvFun ψ ∘ pairVariables G F, pairInProof_27.comp (cardRange_2 ψ hψ), fun ω hω => ?_⟩
  simp only [Function.comp, rangeInvFun, hω, ↓reduceIte]
  exact Function.invFun_eq hω

theorem rangeEqCard_4 {A B : Type} [Fintype A] [Fintype B] [Nonempty B] (ψ : B → A)
    (hψ : Function.Injective ψ) {G : MixedSampleSpace → A} (hG : IsUniformLocal G) :
    eventProbability (fun ω => G ω ∉ Set.range ψ) = 1 - (Fintype.card B : ℝ) / Fintype.card A := by
  classical
  have hcomp := ExportDependsOnTheory.filterIdentity_3 hG.1 (fun a => a ∉ Set.range ψ) (s := Finset.univ)
    (fun ω => Finset.mem_univ _)
  rw [hcomp]
  simp only [hG.2, Finset.sum_const, nsmul_eq_mul]
  have hBA : Fintype.card B ≤ Fintype.card A := Fintype.card_le_of_injective ψ hψ
  have hA : 0 < Fintype.card A := lt_of_lt_of_le Fintype.card_pos hBA
  have hrange : (Finset.univ.filter fun a : A => a ∈ Set.range ψ).card = Fintype.card B := by
    have : (Finset.univ.filter fun a : A => a ∈ Set.range ψ) = Finset.univ.image ψ := by
      ext a
      simp [eq_comm]
    rw [this, Finset.card_image_of_injective _ hψ, Finset.card_univ]
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset A))
    (fun a => a ∈ Set.range ψ)
  rw [hrange, Finset.card_univ] at hsplit
  have hcard : ((Finset.univ.filter fun a : A => a ∉ Set.range ψ).card : ℝ) =
      (Fintype.card A : ℝ) - Fintype.card B := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) hsplit
    simp only [Nat.cast_add] at h
    linarith
  have hA' : (0 : ℝ) < Fintype.card A := by exact_mod_cast hA
  have hfin : ((Finset.univ.filter fun a : A => a ∉ Set.range ψ).card : ℝ) * (1 / Fintype.card A) =
      1 - (Fintype.card B : ℝ) / Fintype.card A := by
    rw [hcard]
    field_simp
  convert hfin using 4
  ext a
  simp

theorem injectiveIdentity_9 {A Γ : Type} [Fintype A] [DecidableEq Γ] (f : A → Γ) (k : ℕ)
    (hk : ∀ γ, k ≤ Fintype.card {a // f a = γ}) :
    ∃ ψ : Γ × Fin k → A, Function.Injective ψ ∧ ∀ x, f (ψ x) = x.1 := by
  have hembImpl : ∀ γ, Nonempty (Fin k ↪ {a // f a = γ}) := fun γ =>
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact hk γ)
  let emb : ∀ γ, Fin k ↪ {a // f a = γ} := fun γ => (hembImpl γ).some
  refine ⟨fun x => (emb x.1 x.2).1, ?_, fun x => (emb x.1 x.2).2⟩
  rintro ⟨γ, i⟩ ⟨γ', i'⟩ h
  have hγ : γ = γ' := by
    have h1 := (emb γ i).2
    have h2 := (emb γ' i').2
    simp only at h
    rw [← h1, ← h2, h]
  subst hγ
  have : emb γ i = emb γ i' := Subtype.ext h
  rw [(emb γ).injective this]

end ArtinLSeries.BoxTileEstimates.CardEqOfBijectiveInvFunEqTheory
