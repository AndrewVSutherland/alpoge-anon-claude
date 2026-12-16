module
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.MulEqPow

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.CorollariesLogCotangentCondition_5
open MvPolynomial
variable {S : Type} [Fintype S] [DecidableEq S] {r : ℕ} {k : Type} [Field k] {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k}

private theorem emptyIdentity_10 {ω : LogForms ρ} {L : Type} [Field L] [Algebra k L]
    {o' : Fin (dim S r + 1)} {x : Fin (dim S r + 1) → L} (hx : (eqnsInProof S ω).AevalCondition o' x) :
    ∃ o, o' = oneLeValuation S r (o, none) ∧ ω.Λ o = ∅ := by
  obtain ⟨h1, h2⟩ := dimEqEmptyIffForallNotMem (S := S) (Λ := ω.Λ) hx.1
  refine ⟨((oneLeValuation S r).symm o').1, ?_, h2⟩
  rw [← h1, Prod.mk.eta, Equiv.apply_symm_apply]

private theorem ackBoundDen {L : Type} [Field L] [Algebra k L] {x : Fin (dim S r + 1) → L}
    (hx : ∀ i, aeval x (eqns (S := S) ρ i) = 0) {o : Fin (r + 1)} (ho : x (oneLeValuation S r (o, none)) = 1) (s : S)
    (t : Fin 2) : x (oneLeValuation S r (o, ackBound s t)) * x (oneLeValuation S r (o, den s t)) = 1 := by
  obtain ⟨h0, -, h2⟩ := mulEqPow_16 hx o s
  rw [ho, one_pow] at h0 h2
  fin_cases t
  · simpa [ackBound, den] using h0
  · simpa [ackBound, den] using h2

private theorem aevalConditionGt_2 {ω : LogForms ρ} {L : Type} [Field L] [Algebra k L] {x : Fin (dim S r + 1) → L}
    {o : Fin (r + 1)} (hx : (eqnsInProof S ω).AevalCondition (oneLeValuation S r (o, none)) x) (hΛ : ω.Λ o = ∅) :
    ω.AevalCondition o (fun l => x (oneLeValuation S r (l, none))) := by
  refine ⟨hΛ, hx.2.1, fun i => ?_⟩
  simpa [eqns, aeval_rename, Function.comp_def] using hx.2.2 (.inr (.inl (i, none)))

theorem emptyIdentityCard {ω : LogForms ρ} (h : ω.ValuationIdentityElimCondition) : (eqnsInProof S ω).ValuationIdentityElimCondition := by
  intro L _ _ o' x hx D hD
  obtain ⟨o, rfl, hEmptyIdentity⟩ := emptyIdentity_10 hx
  have hx1 := hx.2.1
  have hrel := ackBoundDen hx.2.2 hx1
  have hDz : ∀ l, D (x (oneLeValuation S r (l, none))) = 0 := by
    refine h L o _ (aevalConditionGt_2 hx hEmptyIdentity) D fun a => ?_
    simpa [valueIdentity_14 ω a o hx1] using hD (cardInProof_48 S ω.g (.inl a))
  have hnum : ∀ s t, D (x (oneLeValuation S r (o, ackBound s t))) = 0 := by
    intro s t
    have h0 := hD (cardInProof_48 S ω.g (.inr (s, t)))
    rw [valueEqDen ω s t o hx1] at h0
    exact (mul_eq_zero.mp h0).resolve_left (right_ne_zero_of_mul_eq_one (hrel s t))
  have hden : ∀ s t, D (x (oneLeValuation S r (o, den s t))) = 0 := by
    intro s t
    have h0 := congrArg D (hrel s t)
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, hnum, smul_zero, add_zero, smul_eq_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left (left_ne_zero_of_mul_eq_one (hrel s t))
  have hcol : ∀ κ, D (x (oneLeValuation S r (o, κ))) = 0 := by
    rintro (_ | ⟨s, t⟩)
    · exact hDz o
    · fin_cases t
      · exact hnum s 0
      · exact hden s 0
      · exact hnum s 1
      · exact hden s 1
  intro j
  obtain ⟨⟨l, κ⟩, rfl⟩ := (oneLeValuation S r).surjective j
  rw [mulIdentity_387 hx.2.2 hx1 l κ, Derivation.leibniz, hDz, hcol, smul_zero, smul_zero, add_zero]

theorem closedInProof_15 {ω : LogForms ρ} (h : ω.Closed) : (eqnsInProof S ω).Closed := by
  intro L _ _ o' x hx a D D'
  obtain ⟨o, rfl, hEmptyIdentity⟩ := emptyIdentity_10 hx
  have hx1 := hx.2.1
  obtain ⟨e, rfl⟩ := (cardInProof_48 S ω.g).surjective a
  rcases e with a | ⟨s, t⟩
  · simp only [valueIdentity_14 ω a o hx1]
    exact h L o _ (aevalConditionGt_2 hx hEmptyIdentity) a D D'
  · have hrel := ackBoundDen hx.2.2 hx1 s t
    simp only [valueEqDen ω s t o hx1]
    set v := x (oneLeValuation S r (o, ackBound s t))
    set u := x (oneLeValuation S r (o, den s t))
    have e1 := congrArg D hrel
    have e2 := congrArg D' hrel
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at e1 e2
    rw [Derivation.commutator_apply, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul]
    linear_combination (u * D' v) * e1 - (u * D v) * e2 - (D u * D' v - D' u * D v) * hrel

end Corollaries.LogCotangent.CorollariesLogCotangentCondition_5
