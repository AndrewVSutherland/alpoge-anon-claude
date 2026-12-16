import Mathlib
import P.SiegelModularVarieties.NoetherianClosedSets.BinaryPolynomial
set_option autoImplicit false

namespace SiegelModularVarieties.F

variable {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {subMembershipSubalgebra : Set A → Prop}

private theorem dimBound_15 {W T : Set A} (hT : subMembershipSubalgebra T) (hWT : W ⊆ T) :
    defect X 𝓕 subMembershipSubalgebra W ≤ (dim X 𝓕 T : ℤ) - dim X 𝓕 W := by
  unfold defect
  have h : sInf {n | ∃ S, subMembershipSubalgebra S ∧ W ⊆ S ∧ dim X 𝓕 S = n} ≤ dim X 𝓕 T :=
    Nat.sInf_le ⟨T, hT, hWT, rfl⟩
  omega

private theorem dimIdentity_21
    (hmono : ∀ W W', W ⊆ W' → dim X 𝓕 W ≤ dim X 𝓕 W')
    (hIsLeastSubsetS : ∀ W, Subvariety X 𝓕 W → ∃ S, IsLeast {S | subMembershipSubalgebra S ∧ W ⊆ S} S) {W : Set A}
    (hW : Subvariety X 𝓕 W) :
    ∃ T, subMembershipSubalgebra T ∧ W ⊆ T ∧ (∀ T', subMembershipSubalgebra T' → W ⊆ T' → T ⊆ T') ∧
      defect X 𝓕 subMembershipSubalgebra W = (dim X 𝓕 T : ℤ) - dim X 𝓕 W := by
  obtain ⟨T, ⟨hT, hWT⟩, hlowImpl⟩ := hIsLeastSubsetS W hW
  refine ⟨T, hT, hWT, fun T' h₁ h₂ => hlowImpl ⟨h₁, h₂⟩, ?_⟩
  unfold defect
  have hNeInProof : ({n | ∃ S, subMembershipSubalgebra S ∧ W ⊆ S ∧ dim X 𝓕 S = n} : Set ℕ).Nonempty :=
    ⟨_, T, hT, hWT, rfl⟩
  obtain ⟨S, hS, hBallMembership_2, hSn⟩ := Nat.sInf_mem hNeInProof
  have h₁ : sInf {n | ∃ S, subMembershipSubalgebra S ∧ W ⊆ S ∧ dim X 𝓕 S = n} ≤ dim X 𝓕 T :=
    Nat.sInf_le ⟨T, hT, hWT, rfl⟩
  have h₂ : dim X 𝓕 T ≤ dim X 𝓕 S := hmono _ _ (hlowImpl ⟨hS, hBallMembership_2⟩)
  have h₃ : sInf {n | ∃ S, subMembershipSubalgebra S ∧ W ⊆ S ∧ dim X 𝓕 S = n} = dim X 𝓕 T := by omega
  rw [h₃]

theorem submoduleMatrix_57 : submoduleMatrix → submoduleMatrix_16 := by
  intro h1 A X 𝓕 subMembershipSubalgebra hN hS0 hadmissible_2 S V hS hV hadmissible
  obtain ⟨-, -, -, hmono, hsvImpl⟩ := h1 A X 𝓕 hN
  have hlt : ∀ W W', Subvariety X 𝓕 W → Subvariety X 𝓕 W' → W ⊂ W' →
      dim X 𝓕 W < dim X 𝓕 W' := fun W W' hW hW' h => (hsvImpl W hW).2 W' hW' h
  refine ⟨{Q | Optimal X 𝓕 subMembershipSubalgebra V Q ∧ Atypical X 𝓕 subMembershipSubalgebra S V Q},
    (hadmissible_2 V hV).subset fun Q hQ => hQ.1, fun Q hQ => hQ.2, ?_⟩
  rintro W ⟨T, hT, -, hUU_2, hdim⟩
  have hW : Subvariety X 𝓕 W := hUU_2.prop.1
  have hWV : W ⊆ V := fun x hx => (hUU_2.prop.2 hx).1
  have hWT : W ⊆ T := fun x hx => (hUU_2.prop.2 hx).2
  have hMulBound_36 : defect X 𝓕 subMembershipSubalgebra W < (dim X 𝓕 S : ℤ) - dim X 𝓕 V := by
    have := dimBound_15 (X := X) (𝓕 := 𝓕) hT hWT
    omega
  set D : Set ℕ := {d | ∃ W', Subvariety X 𝓕 W' ∧ W ⊆ W' ∧ W' ⊆ V ∧
    defect X 𝓕 subMembershipSubalgebra W' ≤ defect X 𝓕 subMembershipSubalgebra W ∧ dim X 𝓕 W' = d}
  have hDne : D.Nonempty := ⟨_, W, hW, subset_rfl, hWV, le_rfl, rfl⟩
  have hBddAboveEqDim : BddAbove D := ⟨dim X 𝓕 V, by
    rintro _ ⟨W', -, -, hWInProof_6, -, rfl⟩
    exact hmono _ _ hWInProof_6⟩
  obtain ⟨U, hU, hWU, hUV, hGamIdentity_2, hdU⟩ := Nat.sSup_mem hDne hBddAboveEqDim
  have hopt : Optimal X 𝓕 subMembershipSubalgebra V U := by
    refine ⟨hU, hUV, fun U' hU' hUU' hUHUU => ?_⟩
    by_contra hcon
    rw [not_lt] at hcon
    have hmem : dim X 𝓕 U' ∈ D := ⟨U', hU', hWU.trans hUU'.subset, hUHUU, hcon.trans hGamIdentity_2, rfl⟩
    have h₁ := le_csSup hBddAboveEqDim hmem
    have h₂ := hlt _ _ hU hU' hUU'
    omega
  obtain ⟨T', hT', hUT', hIsLeastSubsetS, hHTHUT⟩ := dimIdentity_21 hmono hS0.2 hU
  refine ⟨U, ⟨hopt, T', hT', hIsLeastSubsetS S hS (hUV.trans hadmissible),
    ⟨⟨hU, Set.subset_inter hUV hUT'⟩, ?_⟩, ?_⟩, hWU⟩
  · rintro Y ⟨hY, hUU⟩ hUY
    by_contra hPosIdentity_2
    have hss : U ⊂ Y := ⟨hUY, hPosIdentity_2⟩
    have h₁ := hopt.2.2 Y hY hss (hUU.trans Set.inter_subset_left)
    have h₂ := dimBound_15 (X := X) (𝓕 := 𝓕) hT'
      (hUU.trans Set.inter_subset_right)
    have h₃ := hlt _ _ hU hY hss
    omega
  · omega

end SiegelModularVarieties.F
