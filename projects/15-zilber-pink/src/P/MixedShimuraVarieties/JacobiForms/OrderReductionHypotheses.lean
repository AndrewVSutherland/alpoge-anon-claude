import Mathlib
import P.SiegelModularVarieties.LieNormalizers.ClsSubfield

set_option autoImplicit false

namespace OptimalSubvarieties.K.CsSupLeCsSupUnionEqRightTheory

open SiegelModularVarieties

section Gen
variable {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)}

theorem wSubsetX_2 {W : Set A} (h : F.ClosedImpl X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun τ hτ => hτ.1

theorem closedInProof_35 {Y Z : Set A} (hY : F.ClosedImpl X 𝓕 Y) (hZImpl : F.ClosedImpl X 𝓕 Z) : F.ClosedImpl X 𝓕 (Y ∩ Z) := by
  obtain ⟨T1, h1, rfl⟩ := hY
  obtain ⟨T2Impl, h2, rfl⟩ := hZImpl
  refine ⟨T1 ∪ T2Impl, Set.union_subset h1 h2, ?_⟩
  ext τ
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_union]
  constructor
  · rintro ⟨⟨hx, ha⟩, -, hb⟩
    exact ⟨hx, fun f hf => hf.elim (ha f) (hb f)⟩
  · rintro ⟨hx, h⟩
    exact ⟨⟨hx, fun f hf => h f (Or.inl hf)⟩, hx, fun f hf => h f (Or.inr hf)⟩

theorem monotoneInclusion {W₁ W₂ : Set A} (h : W₁ ⊆ W₂) : F.chains X 𝓕 W₁ ⊆ F.chains X 𝓕 W₂ := by
  rintro n ⟨c, hc, hcs⟩
  exact ⟨c, hc, fun i => ⟨(hcs i).1, (hcs i).2.trans h⟩⟩

theorem zeroMembership {W : Set A} (hW : F.Subvariety X 𝓕 W) : 0 ∈ F.chains X 𝓕 W :=
  ⟨fun _ => W, fun i j hij => absurd hij (by rw [Fin.lt_def]; have := i.2; have := j.2; omega), fun _ => ⟨hW, subset_rfl⟩⟩

theorem dimBound_9 {W₁ W₂ : Set A} (hb : BddAbove (F.chains X 𝓕 W₂)) (hW₁ : F.Subvariety X 𝓕 W₁) (h : W₁ ⊆ W₂) :
    F.dim X 𝓕 W₁ ≤ F.dim X 𝓕 W₂ :=
  csSup_le_csSup hb ⟨0, zeroMembership hW₁⟩ (monotoneInclusion h)

theorem sInfEqDim {subMembershipSubalgebra : Set A → Prop} (hb : BddAbove (F.chains X 𝓕 X)) (hsvImpl : ∀ S, subMembershipSubalgebra S → F.Subvariety X 𝓕 S)
    {W S0 : Set A} (h : IsLeast {S | subMembershipSubalgebra S ∧ W ⊆ S} S0) :
    sInf {n | ∃ S, subMembershipSubalgebra S ∧ W ⊆ S ∧ F.dim X 𝓕 S = n} = F.dim X 𝓕 S0 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨S0, h.1.1, h.1.2, rfl⟩
  · refine le_csInf ⟨F.dim X 𝓕 S0, S0, h.1.1, h.1.2, rfl⟩ ?_
    rintro n ⟨S, hS, hBallMembership_2, rfl⟩
    exact dimBound_9 (hb.mono (monotoneInclusion (wSubsetX_2 (hsvImpl S hS).1))) (hsvImpl S0 h.1.1) (h.2 ⟨hS, hBallMembership_2⟩)

end Gen

structure OrderReductionHypotheses {A A' : Type} (X : Set A) (𝓕 : Set (A → ℂ)) (X' : Set A') (𝓕' : Set (A' → ℂ)) (φ : Set A → Set A') :
    Prop where
  U : ∀ W W₁, φ (W ∪ W₁) = φ W ∪ φ W₁
  e : φ ∅ = ∅
  B : Set.BijOn φ {W | F.ClosedImpl X 𝓕 W} {W' | F.ClosedImpl X' 𝓕' W' ∧ W' ⊆ φ X}
  Uc : ∀ W W₁, F.ClosedImpl X 𝓕 W → F.ClosedImpl X 𝓕 W₁ → F.ClosedImpl X 𝓕 (W ∪ W₁)
  c0 : F.ClosedImpl X 𝓕 ∅
  mvPolynomialBound_4 : F.ClosedImpl X 𝓕 X

section Iso
variable {A A' : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {X' : Set A'} {𝓕' : Set (A' → ℂ)} {φ : Set A → Set A'}
  (h : OrderReductionHypotheses X 𝓕 X' 𝓕' φ)
include h

theorem mono {W W₁ : Set A} (hs : W ⊆ W₁) : φ W ⊆ φ W₁ := by
  have e := h.U W W₁
  rw [Set.union_eq_right.2 hs] at e
  rw [e]
  exact Set.subset_union_left

theorem reflImpl {W W₁ : Set A} (hW : F.ClosedImpl X 𝓕 W) (hW₁ : F.ClosedImpl X 𝓕 W₁) (hs : φ W ⊆ φ W₁) : W ⊆ W₁ := by
  have e : φ (W ∪ W₁) = φ W₁ := by rw [h.U, Set.union_eq_right.2 hs]
  have e2 : W ∪ W₁ = W₁ := h.B.injOn (h.Uc W W₁ hW hW₁) hW₁ e
  rw [← e2]
  exact Set.subset_union_left

theorem iffMonoRefl {W W₁ : Set A} (hW : F.ClosedImpl X 𝓕 W) (hW₁ : F.ClosedImpl X 𝓕 W₁) : W ⊂ W₁ ↔ φ W ⊂ φ W₁ := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨mono h h1, fun h3 => h2 (reflImpl h hW₁ hW h3)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨reflImpl h hW hW₁ h1, fun h3 => h2 (mono h h3)⟩

theorem evalDistinct {W : Set A} (hW : F.ClosedImpl X 𝓕 W) : F.ClosedImpl X' 𝓕' (φ W) ∧ φ W ⊆ φ X := h.B.mapsTo hW

theorem surjectiveMvPolynomial {W' : Set A'} (hW' : F.ClosedImpl X' 𝓕' W') (hs : W' ⊆ φ X) : ∃ W, F.ClosedImpl X 𝓕 W ∧ φ W = W' := by
  obtain ⟨W, hW, e⟩ := h.B.surjOn ⟨hW', hs⟩
  exact ⟨W, hW, e⟩

theorem evalIff_8 {W : Set A} (hW : F.ClosedImpl X 𝓕 W) : W.Nonempty ↔ (φ W).Nonempty := by
  rw [Set.nonempty_iff_ne_empty, Set.nonempty_iff_ne_empty, not_iff_not]
  constructor
  · rintro rfl
    exact h.e
  · intro e
    rw [← h.e] at e
    exact h.B.injOn hW h.c0 e

theorem closedConditionIff {W : Set A} (hW : F.ClosedImpl X 𝓕 W) : F.Subvariety X 𝓕 W ↔ F.Subvariety X' 𝓕' (φ W) := by
  constructor
  · rintro ⟨-, hNeInProof, hirr⟩
    refine ⟨(evalDistinct h hW).1, (evalIff_8 h hW).1 hNeInProof, fun Y' Z' hY' hZ' hs => ?_⟩
    have hdimLe_2 := (evalDistinct h h.mvPolynomialBound_4).1
    obtain ⟨Y, hY, hDifferentiableOnIdentity⟩ := surjectiveMvPolynomial h (closedInProof_35 hY' hdimLe_2) Set.inter_subset_right
    obtain ⟨Z, hZImpl, hZe⟩ := surjectiveMvPolynomial h (closedInProof_35 hZ' hdimLe_2) Set.inter_subset_right
    have indepInProof_42 : φ W ⊆ φ X := (evalDistinct h hW).2
    have h1 : φ W ⊆ φ (Y ∪ Z) := by
      rw [h.U, hDifferentiableOnIdentity, hZe]
      intro a ha
      rcases hs ha with h' | h'
      · exact Or.inl ⟨h', indepInProof_42 ha⟩
      · exact Or.inr ⟨h', indepInProof_42 ha⟩
    rcases hirr Y Z hY hZImpl (reflImpl h hW (h.Uc Y Z hY hZImpl) h1) with h3 | h3
    · left
      exact (mono h h3).trans (hDifferentiableOnIdentity ▸ Set.inter_subset_left)
    · right
      exact (mono h h3).trans (hZe ▸ Set.inter_subset_left)
  · rintro ⟨-, hNeInProof, hirr⟩
    refine ⟨hW, (evalIff_8 h hW).2 hNeInProof, fun Y Z hY hZImpl hs => ?_⟩
    have h1 := mono h hs
    rw [h.U] at h1
    rcases hirr (φ Y) (φ Z) (evalDistinct h hY).1 (evalDistinct h hZImpl).1 h1 with h3 | h3
    · exact Or.inl (reflImpl h hW hY h3)
    · exact Or.inr (reflImpl h hW hZImpl h3)

theorem monotoneIdentity_3 {W : Set A} (hW : F.ClosedImpl X 𝓕 W) : F.chains X 𝓕 W = F.chains X' 𝓕' (φ W) := by
  ext n
  constructor
  · rintro ⟨c, hc, hcs⟩
    refine ⟨φ ∘ c, fun i j hij => ?_, fun i => ⟨(closedConditionIff h (hcs i).1.1).1 (hcs i).1, mono h (hcs i).2⟩⟩
    exact (iffMonoRefl h (hcs i).1.1 (hcs j).1.1).1 (hc hij)
  · rintro ⟨c', hc', hcs'⟩
    have hd : ∀ i, ∃ D, F.ClosedImpl X 𝓕 D ∧ φ D = c' i := fun i =>
      surjectiveMvPolynomial h (hcs' i).1.1 ((hcs' i).2.trans (evalDistinct h hW).2)
    choose d hdc hde using hd
    refine ⟨d, fun i j hij => (iffMonoRefl h (hdc i) (hdc j)).2 (by rw [hde, hde]; exact hc' hij), fun i =>
      ⟨(closedConditionIff h (hdc i)).2 (by rw [hde]; exact (hcs' i).1), reflImpl h (hdc i) hW (by rw [hde]; exact (hcs' i).2)⟩⟩

theorem trdegEqAlgebraicIndependent {W : Set A} (hW : F.ClosedImpl X 𝓕 W) : F.dim X 𝓕 W = F.dim X' 𝓕' (φ W) := by
  unfold F.dim
  rw [monotoneIdentity_3 h hW]

end Iso

theorem injectivePolynomial : OptimalSubvarieties.BijOnClosedCondition := by
  intro A A' X 𝓕 subMembershipSubalgebra X' 𝓕' setInProof_3 φ hN' hS' hPowerSeries hU h0 hB hUc rangeCondition_9 hIsCompactIdentity_3
  classical
  have hXc : F.ClosedImpl X 𝓕 X := ((hIsCompactIdentity_3 X).1 hPowerSeries).1
  have h : OrderReductionHypotheses X 𝓕 X' 𝓕' φ := ⟨hU, h0, hB, hUc, rangeCondition_9, hXc⟩
  have hHcs_3 : setInProof_3 (φ X) := ((hIsCompactIdentity_3 X).1 hPowerSeries).2
  have hsvImpl : ∀ S, subMembershipSubalgebra S → F.Subvariety X 𝓕 S := fun S hS =>
    (closedConditionIff h ((hIsCompactIdentity_3 S).1 hS).1).2 (hS'.1 _ ((hIsCompactIdentity_3 S).1 hS).2)
  have hIsLeastSubsetS : ∀ W, F.Subvariety X 𝓕 W → ∃ S0, IsLeast {S | subMembershipSubalgebra S ∧ W ⊆ S} S0 ∧
      IsLeast {S' | setInProof_3 S' ∧ φ W ⊆ S'} (φ S0) ∧ F.ClosedImpl X 𝓕 S0 := by
    intro W hW
    obtain ⟨S', hHS_5⟩ := hS'.2 (φ W) ((closedConditionIff h hW.1).1 hW)
    have hMonoIdentity_42 : S' ⊆ φ X := hHS_5.2 ⟨hHcs_3, mono h (wSubsetX_2 hW.1)⟩
    obtain ⟨S0, hHS_7, hMvPolynomialIdentity_57⟩ := surjectiveMvPolynomial h (hS'.1 S' hHS_5.1.1).1 hMonoIdentity_42
    have hS0 : subMembershipSubalgebra S0 := (hIsCompactIdentity_3 S0).2 ⟨hHS_7, hMvPolynomialIdentity_57 ▸ hHS_5.1.1⟩
    refine ⟨S0, ⟨⟨hS0, reflImpl h hW.1 hHS_7 (hMvPolynomialIdentity_57 ▸ hHS_5.1.2)⟩, ?_⟩, hMvPolynomialIdentity_57 ▸ hHS_5, hHS_7⟩
    rintro S ⟨hS, hBallMembership_2⟩
    have hSc := ((hIsCompactIdentity_3 S).1 hS).1
    exact reflImpl h hHS_7 hSc (hMvPolynomialIdentity_57 ▸ hHS_5.2 ⟨((hIsCompactIdentity_3 S).1 hS).2, mono h hBallMembership_2⟩)
  have hbdd : BddAbove (F.chains X 𝓕 X) := by
    rw [monotoneIdentity_3 h hXc]
    exact hN'.bdd.mono (monotoneInclusion (wSubsetX_2 (evalDistinct h hXc).1))
  have hN : F.EmptyClosedUnionDimData X 𝓕 := by
    refine ⟨rangeCondition_9, hUc, fun 𝒞 hNeInProof hclImpl => ?_, hbdd⟩
    obtain ⟨Y', hY'⟩ := hN'.wf (φ '' 𝒞) (hNeInProof.image φ) (by rintro _ ⟨Y, hY, rfl⟩; exact (evalDistinct h (hclImpl Y hY)).1)
    obtain ⟨⟨Y, hY, rfl⟩, hminImpl⟩ := hY'
    exact ⟨Y, hY, fun Z hZImpl hZY => reflImpl h (hclImpl Y hY) (hclImpl Z hZImpl) (hminImpl ⟨Z, hZImpl, rfl⟩ (mono h hZY))⟩
  have hdefImpl : ∀ W, F.Subvariety X 𝓕 W → F.defect X 𝓕 subMembershipSubalgebra W = F.defect X' 𝓕' setInProof_3 (φ W) := by
    intro W hW
    obtain ⟨S0, hl, hl', hHS_7⟩ := hIsLeastSubsetS W hW
    unfold F.defect
    rw [sInfEqDim hbdd hsvImpl hl, sInfEqDim hN'.bdd hS'.1 hl', trdegEqAlgebraicIndependent h hHS_7, trdegEqAlgebraicIndependent h hW.1]
  refine ⟨hN, ⟨hsvImpl, fun W hW => (hIsLeastSubsetS W hW).elim fun S0 hS0 => ⟨S0, hS0.1⟩⟩, monotoneIdentity_3 h hXc, fun hopt V hV => ?_⟩
  have hBoundedDegreeIdentity_14 : ∀ W, F.Optimal X 𝓕 subMembershipSubalgebra V W → F.Optimal X' 𝓕' setInProof_3 (φ V) (φ W) := by
    rintro W ⟨hW, hWV, hmax⟩
    refine ⟨(closedConditionIff h hW.1).1 hW, mono h hWV, fun W'' hScInProof_3 hlt hle => ?_⟩
    obtain ⟨W₂, hEvalDistinct_22, rfl⟩ := surjectiveMvPolynomial h hScInProof_3.1 (hle.trans (evalDistinct h hV.1).2)
    have hW₂ := (closedConditionIff h hEvalDistinct_22).2 hScInProof_3
    have := hmax W₂ hW₂ ((iffMonoRefl h hW.1 hEvalDistinct_22).2 hlt) (reflImpl h hEvalDistinct_22 hV.1 hle)
    rwa [hdefImpl W hW, hdefImpl W₂ hW₂] at this
  refine Set.Finite.of_finite_image (f := φ) ((hopt (φ V) ((closedConditionIff h hV.1).1 hV) (evalDistinct h hV.1).2).subset ?_) ?_
  · rintro _ ⟨W, hW, rfl⟩
    exact hBoundedDegreeIdentity_14 W hW
  · intro W hW W₁ hW₁ e
    exact h.B.injOn hW.1.1 hW₁.1.1 e

end OptimalSubvarieties.K.CsSupLeCsSupUnionEqRightTheory
