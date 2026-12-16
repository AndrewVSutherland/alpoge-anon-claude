import P.SiegelModularVarieties.UniformOptimalBounds.SubMembershipSubgroupCondition
import P.SiegelModularVarieties.UniformOptimalBounds.FinSuccEquivOptionCongr
import P.SiegelModularVarieties.UniformOptimalBounds.SpanBoundIndex
import P.SiegelModularVarieties.UniformOptimalBounds.ClosedCondition

set_option autoImplicit false
noncomputable section
namespace SiegelOptimalBounds.X
open SiegelModularVarieties MvPolynomial hAddIdentity_13
variable {g M : ℕ}

theorem univMembership_6 {ι : Type} {δ : ℕ} (Z : ι → Set (Pt g)) (h : ∀ i, MvPolynomialEvalCondition_9 Set.univ M δ (Z i)) (s : Finset ι) :
    MvPolynomialEvalCondition_9 Set.univ M (s.card * δ) (⋃ i ∈ s, Z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨{1}, by rintro _ rfl; exact ⟨⟨0, zero_le, isHomogeneous_one _ _⟩, fun _ => trivial⟩, by simp⟩
  | insert a s ha ih =>
    obtain ⟨𝒢, a1, a2⟩ := ih
    obtain ⟨𝒢', b1Impl, b2Impl⟩ := h a
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha, a2, b2Impl]
    refine ⟨{R | ∃ P ∈ 𝒢, ∃ Q ∈ 𝒢', R = P * Q}, ?_, Set.ext fun τ => ⟨?_, fun c => ?_⟩⟩
    · rintro _ ⟨P, hP, Q, hQ, rfl⟩
      obtain ⟨m, m1, prodEqMul⟩ := (a1 P hP).1
      obtain ⟨n, n1, n2Impl⟩ := (b1Impl Q hQ).1
      exact ⟨⟨m + n, by rw [add_mul, one_mul]; exact add_le_add m1 n1, prodEqMul.mul n2Impl⟩, fun _ => trivial⟩
    · rintro (c | c) <;> refine ⟨c.1, ?_⟩ <;> rintro _ ⟨P, hP, Q, hQ, rfl⟩ <;> rw [map_mul]
      exacts [mul_eq_zero_of_right _ (c.2 Q hQ), mul_eq_zero_of_left (c.2 P hP) _]
    · refine or_iff_not_imp_left.2 fun d => ⟨c.1, fun P hP => by_contra fun e => d ⟨c.1, fun Q hQ => ?_⟩⟩
      exact (mul_eq_zero.1 ((map_mul _ P Q).symm.trans (c.2 _ ⟨P, hP, Q, hQ, rfl⟩))).resolve_left e

theorem univInProof_31 (f : subgroupRingAut) {𝒯} (hl : MatrixZModCondition g M 𝒯) {Γ : Subgroup (submoduleAddSubmonoid g)} (hΓ : ∀ γ : submoduleAddSubmonoid g, CoreCondition M γ.1 1 → γ ∈ Γ) {ω R : ℕ}
    (hR : ContainsSpecialLinearImpl R) (hM : M ^ (2 * g) ≤ R) (hM' : M ≤ R) (hω : ω ≤ R) {W : Set (Pt g)} (hW : ClosedCondition (formsImpl Γ) W)
    (hd : MvPolynomialEvalCondition_10 Set.univ M (dim (formsImpl Γ) W) ω W) : MvPolynomialEvalCondition_9 Set.univ M (iteratedTower 12 R) W := by
  classical
  have hno := (f.coeffX_2 _ _ _ _ _ (f.coeffX_7 g M 𝒯 hl)).1
  obtain ⟨-, -, hidx, -, hclImpl, hinv, -, -⟩ := f.submoduleMatrix_17 g M 𝒯 hl
  have ia : naturalInProof_48.HWCondition (fun (γ : submoduleAddSubmonoid g) τ => arithmeticActionImpl γ.1 τ) Γ (pNeEval g) := fun τ hτ =>
    ⟨arithmeticActionEqLinearMap f.coeffX τ, fun γ _ => ⟨arithmeticActionMembership f.coeffX γ hτ, fun δ _ => arithmeticActionIdentity_12 f.coeffX δ γ hτ⟩⟩
  have arrGt : naturalInProof_48.ClosedCondition_2 (fun (γ : submoduleAddSubmonoid g) τ => arithmeticActionImpl γ.1 τ) Γ (pNeEval g) (F.isHomogeneousIdentity (spanBound M)) := fun W hW =>
    ⟨arithmeticActionIdentity_39 f.coeffX hidx hinv Γ hW, fun γ _ => hclImpl γ W hW⟩
  obtain ⟨Y, hY, rfl⟩ := naturalInProof_48.closedConditionIdentity (f.coeffX_13 g M 𝒯 hl Γ hΓ) f.submoduleMatrix_13 hno ia arrGt hW
  have hs := naturalInProof_48.wSubsetX hY.1
  have e : dim (formsImpl Γ) _ = U.zilberPinkConjectureEqToL M Y := naturalInProof_48.dimIdentity_2 (f.coeffX_13 g M 𝒯 hl Γ hΓ) f.submoduleMatrix_13 hno ia arrGt hY
  rw [e] at hd
  have c := U.SubringContainsSpecialLinear.univInProof_25 f.submoduleMatrix_25 f.coeffX_3 f.coeffX_2 f.coeffX_7 hl hR hM hω hY fun c => by
    obtain ⟨n, P, p1, p2, p3Impl, primrecGtPair⟩ := hd c
    exact ⟨n, P, p1, p2, p3Impl, fun τ h => primrecGtPair τ (naturalInProof_48.wInclusion ia hs h)⟩
  have := Fintype.ofFinite (submoduleAddSubmonoid g ⧸ adjoinLeSubmodule g M)
  have st : ∀ s ∈ adjoinLeSubmodule g M, ∀ τ ∈ Y, arithmeticActionImpl s.1 τ ∈ Y := fun s h τ h' => (hinv Y hY.1).le ⟨s, h, τ, h', rfl⟩
  obtain ⟨𝒢, a1, a2⟩ := univMembership_6 (fun q : submoduleAddSubmonoid g ⧸ adjoinLeSubmodule g M => arithmeticActionImpl q.out.1 '' Y) (fun q => univArithmeticAction f.submoduleMatrix_17 f.coeffX hl _ c)
    (Finset.univ.filter fun q => ∃ γ ∈ Γ, q = γ)
  refine ⟨𝒢, fun P h => ?_, Eq.trans (Set.ext fun τ => ?_) a2⟩
  · obtain ⟨⟨n, a, b⟩, d⟩ := a1 P h
    refine ⟨⟨n, a.trans (Le.mul (j := 11) (Le.lamInProof_2 ((Finset.card_le_univ _).trans
      (Nat.card_eq_fintype_card.symm.trans_le (indexBound f.submoduleMatrix_17 f.coeffX hl))) ?_) (fun _ => le_rfl) hR), b⟩, d⟩
    exact Le.pow (j := 9) (Le.mul (j := 8) (.subInProof_2 hM) (Le.mul (j := 7) .ackBound (Le.pow (j := 5) (.subInProof_2 hM') .ackBound)))
      (.subInProof_2 hM)
  · simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨γ, h, τ', h', rfl⟩
      obtain ⟨s, k⟩ := QuotientGroup.mk_out_eq_mul (adjoinLeSubmodule g M) γ
      refine ⟨γ, ⟨γ, h, rfl⟩, _, st _ (inv_mem s.2) τ' h', ?_⟩
      rw [← arithmeticActionIdentity_12 f.coeffX _ _ (hs h'), k, mul_inv_cancel_right]
    · rintro ⟨_, ⟨γ, h, rfl⟩, τ', h', rfl⟩
      obtain ⟨s, k⟩ := QuotientGroup.mk_out_eq_mul (adjoinLeSubmodule g M) γ
      exact ⟨γ, h, _, st _ s.2 τ' h', by rw [k, arithmeticActionIdentity_12 f.coeffX _ _ (hs h')]⟩

theorem univMaxIdentity (f : subgroupRingAut) (hg : SubMembershipValuationCondition) (h : ComputableNumberFieldCondition) : SubMembershipSubgroupCondition_6 :=
  fun g M h0 h1 Γ hΓ V hV δ D K hK hc W hW =>
  univInProof_31 f (hg g M h0 h1).maxIdentity hΓ (ω := submoduleInProof g M δ 1 * D) (Nat.le_add_left _ _)
    (((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _))
    ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
    (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)) hW.1
    fun c => by
      obtain ⟨n, P, p1, p2, p3Impl, primrecGtPair⟩ := (((h g M h0 h1 Γ hΓ V hV).2 δ D 1 K one_pos hK hc).2.2 W hW).1 c
      exact ⟨n, P, by rwa [Nat.cast_one, div_one, Real.rpow_one, ← Nat.cast_mul] at p1, p2, ⟨p3Impl.1, fun _ => trivial⟩, primrecGtPair⟩

end SiegelOptimalBounds.X
