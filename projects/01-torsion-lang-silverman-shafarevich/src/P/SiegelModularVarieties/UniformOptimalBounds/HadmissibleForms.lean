import P.SiegelModularVarieties.UniformOptimalBounds.SubMembershipSubmoduleCondition
set_option autoImplicit false

namespace SiegelOptimalBounds.X
open SiegelModularVarieties
variable {g : ℕ} {𝓕 : Set (Pt g → ℂ)} {Γ : Subgroup (submoduleAddSubmonoid g)}

theorem bddAboveMonotone_2 (h : ClosedConditionArithmeticAction 𝓕 Γ) (W : Set (Pt g)) : BddAbove (monotoneInProof_2 𝓕 W) :=
  h.2.2.1.bddAbove.mono (by
    rintro _ ⟨c, c1, c2⟩
    refine ⟨c, c1, fun i => ⟨(c2 i).1, ?_⟩⟩
    obtain ⟨T, -, e⟩ := (c2 i).1.1
    rw [e]; exact Set.sep_subset _ _)

theorem dimBound_9 (h : ClosedConditionArithmeticAction 𝓕 Γ) (W W' : Set (Pt g)) (s : W ⊆ W') : dim 𝓕 W ≤ dim 𝓕 W' :=
  csSup_le_csSup' (bddAboveMonotone_2 h W') fun _ ⟨c, c1, c2⟩ => ⟨c, c1, fun i => ⟨(c2 i).1, (c2 i).2.trans s⟩⟩

theorem dimStrictBound (h : ClosedConditionArithmeticAction 𝓕 Γ) (W W' : Set (Pt g)) (hW : ClosedCondition 𝓕 W) (hW' : ClosedCondition 𝓕 W') (s : W ⊂ W') :
    dim 𝓕 W < dim 𝓕 W' := by
  obtain ⟨c, c1, c2⟩ : dim 𝓕 W ∈ monotoneInProof_2 𝓕 W := Nat.sSup_mem
    ⟨0, fun _ => W, Subsingleton.strictMono (α := Fin 1) _, fun _ => ⟨hW, subset_rfl⟩⟩ (bddAboveMonotone_2 h W)
  refine le_csSup (bddAboveMonotone_2 h W') ⟨Fin.snoc c W', Fin.strictMono_iff_lt_succ.2 fun i => ?_, fun i => ?_⟩
  · induction i using Fin.lastCases with
    | last => rw [Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last]; exact (c2 _).2.trans_ssubset s
    | cast i => rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact c1 Fin.castSucc_lt_succ
  · induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact ⟨hW', subset_rfl⟩
    | cast i => rw [Fin.snoc_castSucc]; exact ⟨(c2 i).1, (c2 i).2.trans s.subset⟩

theorem dimBound_15 {W T : Set (Pt g)} (hT : ArithmeticActionCondition Γ T) (hWT : W ⊆ T) :
    polynomialMvPolynomial_2 𝓕 Γ W ≤ (dim 𝓕 T : ℤ) - dim 𝓕 W := by
  unfold polynomialMvPolynomial_2
  have h : sInf {n | ∃ S, ArithmeticActionCondition Γ S ∧ W ⊆ S ∧ dim 𝓕 S = n} ≤ dim 𝓕 T :=
    Nat.sInf_le ⟨T, hT, hWT, rfl⟩
  omega

theorem dimIdentity_21
    (hmono : ∀ W W', W ⊆ W' → dim 𝓕 W ≤ dim 𝓕 W')
    (hIsLeastSubsetS : ∀ W, ClosedCondition 𝓕 W → ∃ S, IsLeast {S | ArithmeticActionCondition Γ S ∧ W ⊆ S} S) {W : Set (Pt g)}
    (hW : ClosedCondition 𝓕 W) :
    ∃ T, ArithmeticActionCondition Γ T ∧ W ⊆ T ∧ (∀ T', ArithmeticActionCondition Γ T' → W ⊆ T' → T ⊆ T') ∧
      polynomialMvPolynomial_2 𝓕 Γ W = (dim 𝓕 T : ℤ) - dim 𝓕 W := by
  obtain ⟨T, ⟨hT, hWT⟩, hlowImpl⟩ := hIsLeastSubsetS W hW
  refine ⟨T, hT, hWT, fun T' h₁ h₂ => hlowImpl ⟨h₁, h₂⟩, ?_⟩
  unfold polynomialMvPolynomial_2
  have hNeInProof : ({n | ∃ S, ArithmeticActionCondition Γ S ∧ W ⊆ S ∧ dim 𝓕 S = n} : Set ℕ).Nonempty :=
    ⟨_, T, hT, hWT, rfl⟩
  obtain ⟨S, hS, hBallMembership_2, hSn⟩ := Nat.sInf_mem hNeInProof
  have h₁ : sInf {n | ∃ S, ArithmeticActionCondition Γ S ∧ W ⊆ S ∧ dim 𝓕 S = n} ≤ dim 𝓕 T :=
    Nat.sInf_le ⟨T, hT, hWT, rfl⟩
  have h₂ : dim 𝓕 T ≤ dim 𝓕 S := hmono _ _ (hlowImpl ⟨hS, hBallMembership_2⟩)
  have h₃ : sInf {n | ∃ S, ArithmeticActionCondition Γ S ∧ W ⊆ S ∧ dim 𝓕 S = n} = dim 𝓕 T := by omega
  rw [h₃]

theorem valuationIdentity_6 (h : ClosedConditionArithmeticAction 𝓕 Γ) {S V : Set (Pt g)} (hS : ArithmeticActionCondition Γ S) (hadmissible : V ⊆ S) :
    ∀ W, MaximalClosedConditionCondition 𝓕 Γ S V W → ∃ Q, (ClosedConditionCondition 𝓕 Γ V Q ∧ MaximalClosedConditionCondition 𝓕 Γ S V Q) ∧ W ⊆ Q := by
  have hmono := dimBound_9 h
  have hlt := dimStrictBound h
  rintro W ⟨T, hT, -, hUU_2, hdim⟩
  have hW : ClosedCondition 𝓕 W := hUU_2.prop.1
  have hWV : W ⊆ V := fun x hx => (hUU_2.prop.2 hx).1
  have hWT : W ⊆ T := fun x hx => (hUU_2.prop.2 hx).2
  have hMulBound_36 : polynomialMvPolynomial_2 𝓕 Γ W < (dim 𝓕 S : ℤ) - dim 𝓕 V := by
    have := dimBound_15 (𝓕 := 𝓕) hT hWT
    omega
  set D : Set ℕ := {d | ∃ W', ClosedCondition 𝓕 W' ∧ W ⊆ W' ∧ W' ⊆ V ∧
    polynomialMvPolynomial_2 𝓕 Γ W' ≤ polynomialMvPolynomial_2 𝓕 Γ W ∧ dim 𝓕 W' = d}
  have hDne : D.Nonempty := ⟨_, W, hW, subset_rfl, hWV, le_rfl, rfl⟩
  have hBddAboveEqDim : BddAbove D := ⟨dim 𝓕 V, by
    rintro _ ⟨W', -, -, hWInProof_6, -, rfl⟩
    exact hmono _ _ hWInProof_6⟩
  obtain ⟨U, hU, hWU, hUV, hGamIdentity_2, hdU⟩ := Nat.sSup_mem hDne hBddAboveEqDim
  have hopt : ClosedConditionCondition 𝓕 Γ V U := by
    refine ⟨hU, hUV, fun U' hU' hUU' hUHUU => ?_⟩
    by_contra hcon
    rw [not_lt] at hcon
    have hmem : dim 𝓕 U' ∈ D := ⟨U', hU', hWU.trans hUU'.subset, hUHUU, hcon.trans hGamIdentity_2, rfl⟩
    have h₁ := le_csSup hBddAboveEqDim hmem
    have h₂ := hlt _ _ hU hU' hUU'
    omega
  obtain ⟨T', hT', hUT', hIsLeastSubsetS, hHTHUT⟩ := dimIdentity_21 hmono h.2.2.2 hU
  refine ⟨U, ⟨hopt, T', hT', hIsLeastSubsetS S hS (hUV.trans hadmissible),
    ⟨⟨hU, Set.subset_inter hUV hUT'⟩, ?_⟩, ?_⟩, hWU⟩
  · rintro Y ⟨hY, hUU⟩ hUY
    by_contra hPosIdentity_2
    have hss : U ⊂ Y := ⟨hUY, hPosIdentity_2⟩
    have h₁ := hopt.2.2 Y hY hss (hUU.trans Set.inter_subset_left)
    have h₂ := dimBound_15 (𝓕 := 𝓕) hT'
      (hUU.trans Set.inter_subset_right)
    have h₃ := hlt _ _ hU hY hss
    omega
  · omega

theorem hadmissibleForms_2 {M κ : ℕ} {C : ℕ → ℕ → ℕ}
    (hs : ∀ Γ : Subgroup (submoduleAddSubmonoid g), (∀ γ : submoduleAddSubmonoid g, CoreCondition M γ.1 1 → γ ∈ Γ) → ClosedConditionArithmeticAction (formsImpl Γ) Γ) (h : NumberFieldFinrankCondition_5 g M C κ) :
    SubgroupCoreConditionCondition_3 g M C κ := fun Γ hΓ S V hS hV hadmissible δ D e K he hK hc => by
  obtain ⟨f1, f2, f3Impl⟩ := (h Γ hΓ V hV).2 δ D e K he hK hc
  exact ⟨{Q | ClosedConditionCondition (formsImpl Γ) Γ V Q ∧ MaximalClosedConditionCondition (formsImpl Γ) Γ S V Q}, f1.subset fun _ a => a.1,
    le_trans (Nat.cast_le.2 (Set.ncard_le_ncard (fun _ a => a.1) f1)) f2, fun Q a => ⟨a.2, f3Impl Q a.1⟩,
    valuationIdentity_6 (hs Γ hΓ) hS hadmissible⟩

theorem hadmissibleForms (hZImpl : SubgroupFormsCondition) (h : ComputableNumberFieldCondition) : SubMembershipSubmoduleCondition := fun g M h0 h1 =>
  hadmissibleForms_2 (fun Γ hΓ => (hZImpl g Γ ⟨M, h0, hΓ⟩).1) (h g M h0 h1)

end SiegelOptimalBounds.X
