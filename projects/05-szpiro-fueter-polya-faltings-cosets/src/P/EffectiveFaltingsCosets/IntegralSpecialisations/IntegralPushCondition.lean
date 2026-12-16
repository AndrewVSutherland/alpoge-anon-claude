module
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.CorollariesLogCotangentCondition

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial

namespace CorollariesLogCotangentCondition_24
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : LogForms ρ}
  {G : ω.GroupLaw} {E : Type} [Field E] [Algebra k E]

def CardSubmoduleCondition_3 (Γ : AddSubgroup (G.Point E)) (σ : ι' → MvPolynomial (Fin (r + 1)) E) (o : Fin (r + 1))
    (I : Ideal (MvPolynomial (Fin (r + 1)) E)) (P : G.Point E) : Prop :=
  P ∈ Γ ∧ P.subringInProof_3 σ ∧ ∃ x, P.SrcCompatAevalIffTgtData x ∧ x o = 1 ∧ ∀ q ∈ I, eval x q = 0

def IntegralPushCondition (Γ : AddSubgroup (G.Point E)) (σ : ι' → MvPolynomial (Fin (r + 1)) E) (o : Fin (r + 1))
    (I : Ideal (MvPolynomial (Fin (r + 1)) E)) : Prop :=
  ∃ s : Finset (G.Point E × AddSubgroup (G.Point E)), (∀ c ∈ s, ∀ P, P - c.1 ∈ c.2 → P ∈ Γ ∧ P.subringInProof_3 σ) ∧
    ∀ P, CardSubmoduleCondition_3 Γ σ o I P → ∃ c ∈ s, P - c.1 ∈ c.2

variable {Γ : AddSubgroup (G.Point E)} {σ : ι' → MvPolynomial (Fin (r + 1)) E} {o : Fin (r + 1)}

theorem hsInProof {I J : Ideal (MvPolynomial (Fin (r + 1)) E)} (hJImpl : IntegralPushCondition Γ σ o J)
    (h : ∀ P, CardSubmoduleCondition_3 Γ σ o I P → CardSubmoduleCondition_3 Γ σ o J P) : IntegralPushCondition Γ σ o I := by
  obtain ⟨s, hs, hs'⟩ := hJImpl
  exact ⟨s, hs, fun P hP => hs' P (h P hP)⟩

theorem hsHt {I J J' : Ideal (MvPolynomial (Fin (r + 1)) E)} (hJImpl : IntegralPushCondition Γ σ o J)
    (hJ' : IntegralPushCondition Γ σ o J') (h : ∀ P, CardSubmoduleCondition_3 Γ σ o I P → CardSubmoduleCondition_3 Γ σ o J P ∨ CardSubmoduleCondition_3 Γ σ o J' P) : IntegralPushCondition Γ σ o I := by
  classical
  obtain ⟨s, hs, hs'⟩ := hJImpl
  obtain ⟨s', ht, ht'⟩ := hJ'
  refine ⟨s ∪ s', fun c hc => ?_, fun P hP => ?_⟩
  · rcases Finset.mem_union.1 hc with hc | hc
    exacts [hs c hc, ht c hc]
  · rcases h P hP with hP | hP
    · obtain ⟨c, hc, hPc⟩ := hs' P hP
      exact ⟨c, Finset.mem_union_left _ hc, hPc⟩
    · obtain ⟨c, hc, hPc⟩ := ht' P hP
      exact ⟨c, Finset.mem_union_right _ hc, hPc⟩

theorem absurdSubmodule : IntegralPushCondition Γ σ o ⊤ :=
  ⟨∅, by simp, fun _ ⟨_, _, x, _, _, hx⟩ => absurd (hx 1 Submodule.mem_top) (by simp)⟩

theorem evalIffRingHom (I : Ideal (MvPolynomial (Fin (r + 1)) E)) (x : Fin (r + 1) → E) :
    (∀ q ∈ I, eval x q = 0) ↔ I ≤ RingHom.ker (eval x) :=
  ⟨fun h _ hq => RingHom.mem_ker.2 (h _ hq), fun h _ hq => RingHom.mem_ker.1 (h hq)⟩

theorem coeffGtCoord_2 (hstepImpl : ∀ I : Ideal (MvPolynomial (Fin (r + 1)) E), I.IsPrime →
      (∀ q, (∀ P x, P ∈ Γ → P.subringInProof_3 σ → P.SrcCompatAevalIffTgtData x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) → eval x q = 0) → q ∈ I) →
      IntegralPushCondition Γ σ o I) (I : Ideal (MvPolynomial (Fin (r + 1)) E)) : IntegralPushCondition Γ σ o I := by
  classical
  induction I using IsNoetherian.induction with
  | hgt I IH =>
  let J : Ideal (MvPolynomial (Fin (r + 1)) E) := ⨅ (x : Fin (r + 1) → E)
    (_ : ∃ P, P ∈ Γ ∧ P.subringInProof_3 σ ∧ P.SrcCompatAevalIffTgtData x ∧ x o = 1 ∧ ∀ q ∈ I, eval x q = 0), RingHom.ker (eval x)
  have hJImpl : ∀ q, q ∈ J ↔
      ∀ P x, P ∈ Γ → P.subringInProof_3 σ → P.SrcCompatAevalIffTgtData x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) → eval x q = 0 := by
    intro q
    simp only [J, Submodule.mem_iInf, RingHom.mem_ker]
    constructor
    · intro h P x h1 h2 h3 h4 h5
      exact h x ⟨P, h1, h2, h3, h4, h5⟩
    · rintro h x ⟨P, h1, h2, h3, h4, h5⟩
      exact h P x h1 h2 h3 h4 h5
  have hIJ : I ≤ J := fun q hq => (hJImpl q).2 fun P x _ _ _ _ h5 => h5 q hq
  rcases hIJ.lt_or_eq with hlt | heq
  · refine hsInProof (IH J hlt) ?_
    rintro P ⟨h1, h2, x, h3, h4, h5⟩
    exact ⟨h1, h2, x, h3, h4, fun q hq => (hJImpl q).1 hq P x h1 h2 h3 h4 h5⟩
  have hvan : ∀ q, (∀ P x, P ∈ Γ → P.subringInProof_3 σ → P.SrcCompatAevalIffTgtData x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) →
      eval x q = 0) → q ∈ I := fun q h => heq ▸ (hJImpl q).2 h
  by_cases htop : I = ⊤
  · subst htop
    exact absurdSubmodule
  by_cases hprime : Ideal.IsPrime I
  · exact hstepImpl I hprime hvan
  obtain ⟨f, g, hfg, hf, hg⟩ : ∃ f g, f * g ∈ I ∧ f ∉ I ∧ g ∉ I := by
    by_contra h
    push_neg at h
    refine hprime ⟨htop, fun {f g} hfg => ?_⟩
    by_contra hc
    push_neg at hc
    exact hc.2 (h f g hfg hc.1)
  have hlt : ∀ f, f ∉ I → I < I ⊔ Ideal.span {f} := fun f hf =>
    SetLike.lt_iff_le_and_exists.2 ⟨le_sup_left, f, Ideal.mem_sup_right (Ideal.subset_span rfl), hf⟩
  refine hsHt (IH _ (hlt f hf)) (IH _ (hlt g hg)) ?_
  rintro P ⟨h1, h2, x, h3, h4, h5⟩
  have hx : eval x f = 0 ∨ eval x g = 0 := by
    rw [← mul_eq_zero, ← map_mul]
    exact h5 _ hfg
  have hI := (evalIffRingHom I x).1 h5
  rcases hx with hx | hx
  · exact Or.inl ⟨h1, h2, x, h3, h4, (evalIffRingHom _ x).2
      (sup_le hI ((Ideal.span_singleton_le_iff_mem _).2 (RingHom.mem_ker.2 hx)))⟩
  · exact Or.inr ⟨h1, h2, x, h3, h4, (evalIffRingHom _ x).2
      (sup_le hI ((Ideal.span_singleton_le_iff_mem _).2 (RingHom.mem_ker.2 hx)))⟩

theorem haveIIsAlgClosed_2 {p : ∀ {r : ℕ}, (Fin (r + 1) → Finset (Fin (r + 1))) → Prop}
    (hC : NumberFieldMvPolynomialCondition_105 p) (hAnalyticAtLeMax : CharZeroMvPolynomialCondition) [NumberField k] (hρ : Homogeneous ρ) (G : ω.GroupLaw)
    (hS : ω.ValuationIdentityElimCondition) (hClosureMembership : ω.Closed) (hp : p ω.Λ) [IsAlgClosure k E] {σ : ι' → MvPolynomial (Fin (r + 1)) E}
    (hσ : Homogeneous σ) {Γ : AddSubgroup (G.Point E)} (hΓ : Γ.FG) {o : Fin (r + 1)} (ho : ω.Λ o = ∅)
    {I : Ideal (MvPolynomial (Fin (r + 1)) E)}
    (hvan : ∀ q, (∀ P x, P ∈ Γ → P.subringInProof_3 σ → P.SrcCompatAevalIffTgtData x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) → eval x q = 0) → q ∈ I)
    {K : Type} [Field K] [Algebra E K] [Algebra k K] [IsScalarTower k E K] (ξ : Fin (r + 1) → K)
    (hξ : ∀ q, aeval ξ q = 0 ↔ q ∈ I) (hadj : IntermediateField.adjoin E (Set.range ξ) = ⊤) :
    IntegralPushCondition Γ σ o I := by
  classical
  haveI : IsAlgClosed E := IsAlgClosure.isAlgClosed k
  by_cases hNeInProof : ∃ s₀, CardSubmoduleCondition_3 Γ σ o I s₀
  swap
  · exact ⟨∅, by simp, fun P hP => (hNeInProof ⟨P, hP⟩).elim⟩
  obtain ⟨s₀, hs₀⟩ := hNeInProof
  have hmem : ∀ q : MvPolynomial (Fin (r + 1)) E, (∀ P x, P ∈ Γ → P.subringInProof_3 σ → P.SrcCompatAevalIffTgtData x → x o = 1 →
      (∀ q' ∈ I, eval x q' = 0) → eval x q = 0) → aeval ξ q = 0 := fun q h => (hξ q).2 (hvan q h)
  have applyNonneg_2 : ξ o = 1 := by
    have := hmem (X o - 1) fun P x _ _ _ h4 _ => by simp [h4]
    simpa [sub_eq_zero] using this
  have hAevalIdentity_64 : ∀ i, aeval ξ (ρ i) = 0 := by
    intro i
    rw [← MvPolynomial.aeval_map_algebraMap E]
    refine hmem _ fun P x _ _ h3 _ _ => ?_
    rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
    exact h3.aevalIffEval hρ i
  have hIn : ω.AevalCondition o ξ := ⟨ho, applyNonneg_2, hAevalIdentity_64⟩
  have hdenseImpl : ∀ q : MvPolynomial (Fin (r + 1)) E, aeval ξ q ≠ 0 → ∃ γ ∈ Γ, ∃ x, γ.SrcCompatAevalIffTgtData x ∧ eval x q ≠ 0 ∧
      ∀ q' : MvPolynomial (Fin (r + 1)) E, aeval ξ q' = 0 → eval x q' = 0 := by
    intro q hq
    have evalRenameInProof : q ∉ I := fun h => hq ((hξ q).2 h)
    have h := mt (hvan q) evalRenameInProof
    push_neg at h
    obtain ⟨P, x, h1, -, h3, -, h5, h6Impl⟩ := h
    exact ⟨P, h1, x, h3, h6Impl, fun q' hq' => h5 q' ((hξ q').1 hq')⟩
  have hconst := hC k r ι ρ hρ ω G hS hClosureMembership hp E K o ξ hIn hadj Γ hΓ hdenseImpl
  obtain ⟨P₀, hP₀⟩ := LogForms.Point.existsPoint (ω := ω) hρ hAevalIdentity_64 ⟨o, ho, by rw [applyNonneg_2]; exact one_ne_zero⟩
  have memFieldRange_3 := hAnalyticAtLeMax k r ι ρ hρ ω G hS E K o ξ P₀ hIn hP₀ hadj hconst
  have hspec : ∀ P, CardSubmoduleCondition_3 Γ σ o I P → LogForms.Point.Specialises E P₀ P := by
    rintro P ⟨-, -, x, h3, h4, h5⟩
    refine (LogForms.Point.aevalEqZero_5 (E := E) hP₀ h3 applyNonneg_2 h4).2 fun q hq => ?_
    rw [MvPolynomial.aeval_def, Algebra.algebraMap_self]
    exact h5 q ((hξ q).1 hq)
  have aevalInProof_87 : LogForms.Point.subringInProof_3 P₀ σ := (hP₀.subringIffEval hσ).2 fun i => hmem (σ i) fun P x _ h2 h3 _ _ => by
    have := (h3.subringIffEval hσ).1 h2 i
    rwa [MvPolynomial.aeval_def, Algebra.algebraMap_self] at this
  have realInProof_68 := hspec s₀ hs₀
  let H : AddSubgroup (G.Point E) :=
    { carrier := {b | b ∈ Γ ∧ LogForms.Point.Specialises E P₀ (s₀ + b)}
      zero_mem' := ⟨Γ.zero_mem, by simpa using realInProof_68⟩
      add_mem' := fun {a b} ha hb => ⟨Γ.add_mem ha.1 hb.1, by
        have := memFieldRange_3 _ _ _ ha.2 realInProof_68 hb.2
        rwa [show s₀ + a - s₀ + (s₀ + b) = s₀ + (a + b) by abel] at this⟩
      neg_mem' := fun {a} ha => ⟨Γ.neg_mem ha.1, by
        have := memFieldRange_3 _ _ _ realInProof_68 ha.2 realInProof_68
        rwa [show s₀ - (s₀ + a) + s₀ = s₀ + -a by abel] at this⟩ }
  have hcancelImpl : ∀ P : G.Point E, s₀ + (P - s₀) = P := fun P => by abel
  refine ⟨{(s₀, H)}, ?_, fun P hP => ⟨(s₀, H), Finset.mem_singleton_self _, Γ.sub_mem hP.1 hs₀.1, ?_⟩⟩
  · simp only [Finset.mem_singleton]
    rintro c rfl P ⟨h1, h2⟩
    rw [hcancelImpl] at h2
    refine ⟨by simpa [hcancelImpl] using Γ.add_mem hs₀.1 h1, fun i => ?_⟩
    obtain ⟨e, he⟩ := hσ i
    exact h2 (σ i) e he (aevalInProof_87 i)
  · show LogForms.Point.Specialises E P₀ (s₀ + (P - s₀))
    rw [hcancelImpl]
    exact hspec P hP

theorem mvPolynomialFractionRing_5 {p : ∀ {r : ℕ}, (Fin (r + 1) → Finset (Fin (r + 1))) → Prop}
    (hC : NumberFieldMvPolynomialCondition_105 p) (hAnalyticAtLeMax : CharZeroMvPolynomialCondition) [NumberField k] (hρ : Homogeneous ρ) (G : ω.GroupLaw)
    (hS : ω.ValuationIdentityElimCondition) (hClosureMembership : ω.Closed) (hp : p ω.Λ) [IsAlgClosure k E] {σ : ι' → MvPolynomial (Fin (r + 1)) E}
    (hσ : Homogeneous σ) {Γ : AddSubgroup (G.Point E)} (hΓ : Γ.FG) {o : Fin (r + 1)} (ho : ω.Λ o = ∅)
    (I : Ideal (MvPolynomial (Fin (r + 1)) E)) [I.IsPrime]
    (hvan : ∀ q, (∀ P x, P ∈ Γ → P.subringInProof_3 σ → P.SrcCompatAevalIffTgtData x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) → eval x q = 0) → q ∈ I) :
    IntegralPushCondition Γ σ o I := by
  let A := MvPolynomial (Fin (r + 1)) E ⧸ I
  let ξ : Fin (r + 1) → FractionRing A := fun l => algebraMap A (FractionRing A) (Ideal.Quotient.mk I (X l))
  have h1 : ∀ q, aeval ξ q = algebraMap A (FractionRing A) (Ideal.Quotient.mk I q) := by
    intro q
    have : (IsScalarTower.toAlgHom E A (FractionRing A)).comp (Ideal.Quotient.mkₐ E I) = aeval ξ :=
      MvPolynomial.algHom_ext fun l => by simp [ξ]; rfl
    rw [← this]
    rfl
  refine haveIIsAlgClosed_2 hC hAnalyticAtLeMax hρ G hS hClosureMembership hp hσ hΓ ho hvan ξ (fun q => ?_) ?_
  · rw [h1, map_eq_zero_iff _ (IsFractionRing.injective A (FractionRing A)), Ideal.Quotient.eq_zero_iff_mem]
  · refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) z
    have hmem : ∀ c : A, algebraMap A (FractionRing A) c ∈ IntermediateField.adjoin E (Set.range ξ) := by
      intro c
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective c
      rw [← h1]
      refine IntermediateField.algebra_adjoin_le_adjoin E _ ?_
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨q, rfl⟩
    exact div_mem (hmem a) (hmem b)

end CorollariesLogCotangentCondition_24

theorem pointAddSubgroup : CorollariesLogCotangentCondition_24 := by
  intro p hC hAnalyticAtLeMax k _ _ r ι ι' ρ hρ ω G hS hClosureMembership hp E _ _ _ σ hσ Γ hΓ
  classical
  have hcov : ∀ o, ω.Λ o = ∅ → CorollariesLogCotangentCondition_24.IntegralPushCondition Γ σ o ⊥ := fun o ho =>
    CorollariesLogCotangentCondition_24.coeffGtCoord_2 (fun I _ hvan => CorollariesLogCotangentCondition_24.mvPolynomialFractionRing_5 hC hAnalyticAtLeMax hρ G hS hClosureMembership hp hσ hΓ ho I hvan) ⊥
  let s : Finset (G.Point E × AddSubgroup (G.Point E)) :=
    Finset.univ.biUnion fun o => if h : ω.Λ o = ∅ then (hcov o h).choose else ∅
  refine ⟨s, fun P => ⟨fun ⟨hDvdPowSelfIdentity, subringInProof_502⟩ => ?_, fun ⟨c, hc, hPc⟩ => ?_⟩⟩
  · obtain ⟨o, x, ⟨ho, hxo, -⟩, hx⟩ := LogForms.Point.existsPointSmul hρ (P : ω.Point E)
    obtain ⟨c, hc, hPc⟩ := (hcov o ho).choose_spec.2 P
      ⟨hDvdPowSelfIdentity, subringInProof_502, x, hx, hxo, fun q hq => by rw [Ideal.mem_bot.1 hq, map_zero]⟩
    exact ⟨c, Finset.mem_biUnion.2 ⟨o, Finset.mem_univ _, by rw [dif_pos ho]; exact hc⟩, hPc⟩
  · obtain ⟨o, -, ho'⟩ := Finset.mem_biUnion.1 hc
    split_ifs at ho' with ho
    · exact (hcov o ho).choose_spec.1 c ho' P hPc
    · simp at ho'

end Corollaries.LogCotangent
