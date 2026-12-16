module

public import P.ArtinLFunctions.BrauerInduction.SubgroupCondition5Add
public import P.ArtinLFunctions.BrauerInduction.Subtype
public import P.ArtinLFunctions.BrauerInduction.IndexSubgroup
public import P.ArtinLFunctions.BrauerInduction.FinrankEqCharacter
public import P.ArtinLFunctions.BrauerInduction.SubgroupConditionGt
public import P.ArtinLFunctions.BrauerInduction.NormalLeSubgroup
public import P.ArtinLFunctions.BrauerInduction.SNeCharacter
public import P.ArtinLFunctions.BrauerInduction.CharacterIdentity

@[expose] public section

namespace ArtinLSeries

open scoped Classical

open Module

private theorem characterIdentity_4 {H W : Type} [Group H] [AddCommGroup W]
    [Module ℂ W] [Subsingleton W] (τ : Representation ℂ H W) :
    τ.character = fun _ => 0 := by
  funext h
  have : τ h = 0 := LinearMap.ext fun x => Subsingleton.elim _ _
  rw [Representation.character, this, map_zero]

private theorem cardFiniteDimensional (n : ℕ) : ∀ (H : Type) [Group H] [Fintype H], Nat.card H ≤ n →
    SubgroupPrimeCondition_2 H → ∀ (m : ℕ) (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (τ : Representation ℂ H W), finrank ℂ W ≤ m → SubgroupCondition_5 τ.character := by
  induction n with
  | zero =>
    intro H _ _ hc
    have := Nat.card_pos (α := H)
    omega
  | succ n ihn =>
    intro H _ _ hc hH m
    induction m with
    | zero =>
      intro W _ _ _ τ hm
      have : Subsingleton W := Module.finrank_zero_iff.mp (show finrank ℂ W = 0 by omega)
      rw [characterIdentity_4]
      exact subgroupConditionGt_2
    | succ m hHdiff =>
      intro W _ _ _ τ hm
      by_cases hW : Nontrivial W
      swap
      · have : Subsingleton W := not_nontrivial_iff_subsingleton.mp hW
        rw [characterIdentity_4]
        exact subgroupConditionGt_2
      by_cases hirr : NontrivialSubmoduleCondition τ
      swap
      · obtain ⟨W₁, W₂, _, _, _, _, _, _, τ₁, τ₂, h₁, h₂, hsum⟩ :=
          finrankEqCharacter τ hW hirr
        have := (hHdiff W₁ τ₁ (by omega)).add (hHdiff W₂ τ₂ (by omega))
        convert this using 1
        funext h
        exact hsum h
      by_cases galInProof_11 : Function.Injective τ
      swap
      · obtain ⟨Q, _, _, π, τ', hπ, hQ, rfl⟩ := surjectiveIdentity τ galInProof_11
        have hNatDegreeEqLeAntisymm : Nat.card Q ≤ n := by
          rw [Nat.card_eq_fintype_card] at hc ⊢
          omega
        have := ihn Q hNatDegreeEqLeAntisymm (hH.indexSubgroup π hπ) (finrank ℂ W) W τ' le_rfl
        exact this.subgroupConditionGt π hπ
      by_cases hc' : ∀ a b : H, a * b = b * a
      · obtain ⟨ψ, hψ⟩ := characterIdentity_2 τ hirr hc'
        rw [show τ.character = fun h => (ψ h : ℂ) from funext hψ]
        exact subgroupConditionGt_3 ψ
      push_neg at hc'
      obtain ⟨A, hA, hasCompactSupportInProof_5, hnc⟩ := normalLeSubgroup hH hc'
      obtain ⟨S, W', _, _, _, τ', hS, hχ⟩ := sNeCharacter τ hirr galInProof_11 A hA hasCompactSupportInProof_5 hnc
      have hSn : Nat.card S ≤ n := by
        have h1 : Nat.card S ≤ Nat.card H := Subgroup.card_le_card_group S
        have h2 : Nat.card S ≠ Nat.card H := fun h => hS (Subgroup.card_eq_iff_eq_top S |>.mp h)
        omega
      have := ihn S hSn (hH.projectiveVarietiesIdentity S) (finrank ℂ W') W' τ' le_rfl
      rw [show τ.character = subtypeToMonoidHom S τ'.character from funext hχ]
      exact this.subtypeToMonoidHom S

theorem subgroupConditionCharacter {H : Type} [Group H] [Fintype H] (hH : SubgroupPrimeCondition_2 H)
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (τ : Representation ℂ H W) : SubgroupCondition_5 τ.character :=
  cardFiniteDimensional _ H le_rfl hH _ W τ le_rfl

end ArtinLSeries
