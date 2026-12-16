module
public import P.EffectiveFaltingsCosets.FiniteRankCosets.MvPolynomialHomogeneousCondition
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.IntegralPushCondition

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial CorollariesLogCotangentCondition_24 Pointwise

namespace CorollariesLogCotangentCondition_22
variable (S : UltrafilterTendstoTendstoCharZero)

theorem aevalIff_14 {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] {P : S.G.Point L}
    {x : Fin (S.r + 1) → L} (h : P.SrcCompatAevalIffTgtData x) {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ} (hq : q.IsHomogeneous e) :
    aeval P.1.rep q = 0 ↔ aeval x q = 0 := by
  have := h.subringIffEval (σ := fun _ : Unit => q) (fun _ => ⟨e, hq⟩)
  simpa [LogForms.Point.subringInProof_3] using this

theorem haveIIsAlgClosed_2 (hAnalyticAtLeMax : PointPrimeConditionCondition_2) (hsatImpl : S.G.PrimeCondition_9) {ι' : Type}
    {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.E} (hσ : Homogeneous σ) {Γ Γ₀ : AddSubgroup (S.G.Point S.E)}
    (hoInProof : Γ₀.FG) (hdivImpl : ∀ γ ∈ Γ, ∃ n : ℕ, n ≠ 0 ∧ n • γ ∈ Γ₀) {o : Fin (S.r + 1)} (ho : S.ω.Λ o = ∅)
    {I : Ideal (MvPolynomial (Fin (S.r + 1)) S.E)}
    (hvan : ∀ q, (∀ P x, P ∈ Γ → P.subringInProof_3 σ → P.SrcCompatAevalIffTgtData x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) → eval x q = 0) → q ∈ I)
    {K : Type} [Field K] [Algebra S.E K] [Algebra S.k K] [IsScalarTower S.k S.E K] (ξ : Fin (S.r + 1) → K)
    (hξ : ∀ q, aeval ξ q = 0 ↔ q ∈ I) (hadj : IntermediateField.adjoin S.E (Set.range ξ) = ⊤) :
    IntegralPushCondition Γ σ o I := by
  classical
  by_cases hNeInProof : ∃ s₀, CardSubmoduleCondition_3 Γ σ o I s₀
  swap
  · exact ⟨∅, by simp, fun P hP => (hNeInProof ⟨P, hP⟩).elim⟩
  obtain ⟨s₀, hs₀⟩ := hNeInProof
  have hmem : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, (∀ P x, P ∈ Γ → P.subringInProof_3 σ → P.SrcCompatAevalIffTgtData x → x o = 1 →
      (∀ q' ∈ I, eval x q' = 0) → eval x q = 0) → aeval ξ q = 0 := fun q h => (hξ q).2 (hvan q h)
  have applyNonneg_2 : ξ o = 1 := by
    have := hmem (X o - 1) fun P x _ _ _ h4 _ => by simp [h4]
    simpa [sub_eq_zero] using this
  have hAevalIdentity_64 : ∀ i, aeval ξ (S.ρ i) = 0 := by
    intro i
    rw [← MvPolynomial.aeval_map_algebraMap S.E]
    refine hmem _ fun P x _ _ h3 _ _ => ?_
    rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
    exact h3.aevalIffEval S.homogeneous i
  have hIn : S.ω.AevalCondition o ξ := ⟨ho, applyNonneg_2, hAevalIdentity_64⟩
  obtain ⟨P₀, hP₀⟩ := LogForms.Point.existsPoint (ω := S.ω) S.homogeneous hAevalIdentity_64 ⟨o, ho, by rw [applyNonneg_2]; exact one_ne_zero⟩
  have hspec : ∀ P, CardSubmoduleCondition_3 Γ σ o I P → P ∈ S.supportMatrix P₀ := by
    rintro P ⟨-, -, x, h3, h4, h5⟩
    refine (LogForms.Point.aevalEqZero_5 (E := S.E) hP₀ h3 applyNonneg_2 h4).2 fun q hq => ?_
    rw [MvPolynomial.aeval_def, Algebra.algebraMap_self]
    exact h5 q ((hξ q).1 hq)
  have hgen : S.GeneratesInProof P₀ := ⟨o, ξ, hIn, hP₀, hadj⟩
  have hclImpl : S.MvPolynomialIsHomogeneousCondition_8 {p ∈ S.supportMatrix P₀ | ∃ n : ℕ, n ≠ 0 ∧ n • p ∈ Γ₀} P₀ := by
    intro q e hq h
    rw [aevalIff_14 S hP₀ hq]
    refine hmem q fun P x h1 h2 h3 h4 h5 => ?_
    have hP := h P ⟨hspec P ⟨h1, h2, x, h3, h4, h5⟩, hdivImpl P h1⟩
    rwa [aevalIff_14 S h3 hq, MvPolynomial.aeval_def, Algebra.algebraMap_self] at hP
  have memFieldRange_3 := hAnalyticAtLeMax S K P₀ hsatImpl hgen Γ₀ hoInProof hclImpl
  have hstab : ∀ b ∈ S.addSubgroupPoint P₀, ∀ p ∈ S.supportMatrix P₀, b + p ∈ S.supportMatrix P₀ := by
    intro b hb p hp
    have h := Set.vadd_mem_vadd_set (a := b) hp
    rwa [AddAction.mem_stabilizer_iff.1 hb, vadd_eq_add] at h
  have aevalInProof_87 : LogForms.Point.subringInProof_3 P₀ σ := (hP₀.subringIffEval hσ).2 fun i => hmem (σ i) fun P x _ h2 h3 _ _ => by
    have := (h3.subringIffEval hσ).1 h2 i
    rwa [MvPolynomial.aeval_def, Algebra.algebraMap_self] at this
  have realInProof_68 := hspec s₀ hs₀
  let H : AddSubgroup (S.G.Point S.E) :=
    { carrier := {b | b ∈ Γ ∧ s₀ + b ∈ S.supportMatrix P₀}
      zero_mem' := ⟨Γ.zero_mem, by simpa using realInProof_68⟩
      add_mem' := fun {a b} ha hb => ⟨Γ.add_mem ha.1 hb.1, by
        have := hstab _ (memFieldRange_3 _ ha.2 _ realInProof_68) _ hb.2
        rwa [show s₀ + a - s₀ + (s₀ + b) = s₀ + (a + b) by abel] at this⟩
      neg_mem' := fun {a} ha => ⟨Γ.neg_mem ha.1, by
        have := hstab _ (memFieldRange_3 _ realInProof_68 _ ha.2) _ realInProof_68
        rwa [show s₀ - (s₀ + a) + s₀ = s₀ + -a by abel] at this⟩ }
  have hcancelImpl : ∀ P : S.G.Point S.E, s₀ + (P - s₀) = P := fun P => by abel
  refine ⟨{(s₀, H)}, ?_, fun P hP => ⟨(s₀, H), Finset.mem_singleton_self _, Γ.sub_mem hP.1 hs₀.1, ?_⟩⟩
  · simp only [Finset.mem_singleton]
    rintro c rfl P ⟨h1, h2⟩
    rw [hcancelImpl] at h2
    have h2' : P₀.Specialises S.E P := h2
    refine ⟨by simpa [hcancelImpl] using Γ.add_mem hs₀.1 h1, fun i => ?_⟩
    obtain ⟨e, he⟩ := hσ i
    exact h2' (σ i) e he (aevalInProof_87 i)
  · show s₀ + (P - s₀) ∈ S.supportMatrix P₀
    rw [hcancelImpl]
    exact hspec P hP

theorem mvPolynomialFractionRing_5 (hAnalyticAtLeMax : PointPrimeConditionCondition_2) (hsatImpl : S.G.PrimeCondition_9) {ι' : Type}
    {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.E} (hσ : Homogeneous σ) {Γ Γ₀ : AddSubgroup (S.G.Point S.E)}
    (hoInProof : Γ₀.FG) (hdivImpl : ∀ γ ∈ Γ, ∃ n : ℕ, n ≠ 0 ∧ n • γ ∈ Γ₀) {o : Fin (S.r + 1)} (ho : S.ω.Λ o = ∅)
    (I : Ideal (MvPolynomial (Fin (S.r + 1)) S.E)) [I.IsPrime]
    (hvan : ∀ q, (∀ P x, P ∈ Γ → P.subringInProof_3 σ → P.SrcCompatAevalIffTgtData x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) → eval x q = 0) → q ∈ I) :
    IntegralPushCondition Γ σ o I := by
  let A := MvPolynomial (Fin (S.r + 1)) S.E ⧸ I
  let ξ : Fin (S.r + 1) → FractionRing A := fun l => algebraMap A (FractionRing A) (Ideal.Quotient.mk I (X l))
  have h1 : ∀ q, aeval ξ q = algebraMap A (FractionRing A) (Ideal.Quotient.mk I q) := by
    intro q
    have : (IsScalarTower.toAlgHom S.E A (FractionRing A)).comp (Ideal.Quotient.mkₐ S.E I) = aeval ξ :=
      MvPolynomial.algHom_ext fun l => by simp [ξ]; rfl
    rw [← this]
    rfl
  refine haveIIsAlgClosed_2 S hAnalyticAtLeMax hsatImpl hσ hoInProof hdivImpl ho hvan ξ (fun q => ?_) ?_
  · rw [h1, map_eq_zero_iff _ (IsFractionRing.injective A (FractionRing A)), Ideal.Quotient.eq_zero_iff_mem]
  · refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) z
    have hmem : ∀ c : A, algebraMap A (FractionRing A) c ∈ IntermediateField.adjoin S.E (Set.range ξ) := by
      intro c
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective c
      rw [← h1]
      refine IntermediateField.algebra_adjoin_le_adjoin S.E _ ?_
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨q, rfl⟩
    exact div_mem (hmem a) (hmem b)

end CorollariesLogCotangentCondition_22

theorem cutPresentation_2 : CorollariesLogCotangentCondition_22 := by
  intro hAnalyticAtLeMax k _ _ r ι ι' ρ hρ ω G hS hClosureMembership hsatImpl E _ _ _ σ hσ Γ Γ₀ hoInProof hdivImpl
  classical
  let S : UltrafilterTendstoTendstoCharZero :=
    { k := k, r := r, ι := ι, ρ := ρ, homogeneous := hρ, ω := ω, G := G, spanning := hS, closed := hClosureMembership, E := E }
  have hcov : ∀ o, ω.Λ o = ∅ → IntegralPushCondition Γ σ o ⊥ := fun o ho =>
    coeffGtCoord_2 (fun I _ hvan => CorollariesLogCotangentCondition_22.mvPolynomialFractionRing_5 S hAnalyticAtLeMax hsatImpl hσ hoInProof hdivImpl ho I hvan) ⊥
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
