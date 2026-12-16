module
public import P.EffectiveFaltingsCosets.ExplicitCosetBounds.CorollariesLogCotangentCondition
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.Specialises

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial Arithmetic.V.EffectiveForm

namespace CorollariesLogCotangentCondition_28

def sNeToFinset {F : Type} [Field F] [NumberField F] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) F}
    (hρ : Homogeneous ρ) (ω : LogForms ρ) (G : ω.GroupLaw) (hs : ω.ValuationIdentityElimCondition) (hc : ω.Closed) (E : Type) [Field E]
    [Algebra F E] [IsAlgClosure F E] : UltrafilterTendstoTendstoCharZero where
  k := F
  r := r
  ι := ι
  ρ := ρ
  homogeneous := hρ
  ω := ω
  G := G
  spanning := hs
  closed := hc
  E := E

theorem elimInProof_151 {F : Type} [Field F] [NumberField F] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) F}
    (hρ : Homogeneous ρ) (ω : LogForms ρ) (G : ω.GroupLaw) (hs : ω.ValuationIdentityElimCondition) (hc : ω.Closed) (E : Type) [Field E]
    [Algebra F E] [IsAlgClosure F E] (σ : ι' → MvPolynomial (Fin (r + 1)) F) :
    (sNeToFinset hρ ω G hs hc E).AevalDerivationCondition (Sum.elim ρ σ) ω.c := by
  let S := sNeToFinset hρ ω G hs hc E
  refine ⟨fun (a i : Fin S.ω.g) => if a = i then (1 : S.E) else 0, fun L _ _ _ _ o x ho hx aevalInProof_84 => ?_⟩
  have hinImpl : S.ω.AevalCondition o x := ⟨ho, hx, fun i => aevalInProof_84 (Sum.inl i)⟩
  refine ⟨hinImpl, fun D => ⟨fun a => ?_, fun i b hb => ?_⟩⟩
  · symm
    refine (Fintype.sum_eq_single a fun b hb => ?_).trans ?_
    · have h : ¬ a = b := fun h => hb h.symm
      simp only [h, if_false, zero_smul]
    · simp only [if_true, one_smul]
      rfl
  · exact LogForms.valueEqAeval S.homogeneous hinImpl hb i (D.restrictScalars S.k)

end CorollariesLogCotangentCondition_28

open CorollariesLogCotangentCondition_28 in
theorem submoduleCompletionHcard : CorollariesLogCotangentCondition_28 := by
  intro G hG g F _ _ r ι ι' _ _ ρ hρ ω submoduleCompletion hs hc σ hσ hcard hNatDegreeStrictBound_2 hSqrtIdentity E _ _ _ z P hP subringInProof_502
  have hσ' : Homogeneous (Sum.elim ρ σ) := by
    rintro (i | i)
    exacts [hρ i, hσ i]
  have hcardImpl : Fintype.card (ι ⊕ ι') + r + ω.g ≤ g := by
    rw [Fintype.card_sum]; omega
  have hd : ∀ i, (Sum.elim ρ σ i).totalDegree ≤ g := by
    rintro (i | i)
    exacts [hNatDegreeStrictBound_2 i, hSqrtIdentity i]
  have hcd : ∀ a b l, (ω.c a b l).totalDegree ≤ g := fun a b l =>
    ((ω.homogeneous a b l).totalDegree_le).trans (by omega)
  have hon : P.subringInProof_3 (Sum.elim ρ σ) := by
    rintro (i | i)
    exacts [P.2.1 i, subringInProof_502 i]
  rcases hG (sNeToFinset hρ ω submoduleCompletion hs hc E) g ω.g (ι ⊕ ι') (Sum.elim ρ σ) ω.c hσ' (elimInProof_151 hρ ω submoduleCompletion hs hc E σ) hcardImpl
    hd hcd z P hP hon with ⟨H, hH, algebraMapInProof_158⟩ | h
  · exact Or.inl ⟨H, hH, fun b hb i => algebraMapInProof_158 b hb (Sum.inr i)⟩
  · refine Or.inr (h.trans (le_of_eq ?_))
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, atSum, add_assoc]
    rfl

end Corollaries.LogCotangent
