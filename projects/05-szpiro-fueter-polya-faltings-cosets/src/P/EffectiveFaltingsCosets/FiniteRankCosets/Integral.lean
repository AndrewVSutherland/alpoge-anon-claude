module
public import P.EffectiveFaltingsCosets.FiniteRankCosets.MvPolynomialIsHomogeneousCondition
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.NNeAddSubgroup

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GPointConditionCondition_5
open MvPolynomial

variable (S : UltrafilterTendstoTendstoCharZero)

theorem existsValuationSubringAlgebraMap_3 {H₀ : AddSubgroup (S.G.Point S.E)} (hfi : (H₀.addSubgroupOf ⊤).FiniteIndex) :
    ∃ R : Set (S.G.Point S.E), R.Finite ∧ ∀ p, ∃ c ∈ R, -c + p ∈ H₀ := by
  have : Finite (↥(⊤ : AddSubgroup (S.G.Point S.E)) ⧸ H₀.addSubgroupOf ⊤) :=
    AddSubgroup.finite_quotient_of_finiteIndex
  refine ⟨Set.range fun a : ↥(⊤ : AddSubgroup (S.G.Point S.E)) ⧸ H₀.addSubgroupOf ⊤ =>
    ((Quotient.out a : ↥(⊤ : AddSubgroup (S.G.Point S.E))) : S.G.Point S.E), Set.finite_range _, fun p => ?_⟩
  let a : ↥(⊤ : AddSubgroup (S.G.Point S.E)) ⧸ H₀.addSubgroupOf ⊤ :=
    QuotientAddGroup.mk ⟨p, AddSubgroup.mem_top p⟩
  refine ⟨_, ⟨a, rfl⟩, ?_⟩
  have h : (QuotientAddGroup.mk (Quotient.out a) : ↥(⊤ : AddSubgroup (S.G.Point S.E)) ⧸ H₀.addSubgroupOf ⊤) =
      QuotientAddGroup.mk ⟨p, AddSubgroup.mem_top p⟩ := Quotient.out_eq a
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at h
  simpa using h

theorem existsPushNot_3 {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    {Z : S.G.Point K₀} (hZImpl : S.supportMatrix Z = Set.univ) {R : Set (S.G.Point S.E)} (hR : R.Finite)
    (A : S.G.Point S.E → Set (S.G.Point S.E)) (hcov : ∀ p, ∃ c ∈ R, p ∈ A c) : ∃ c ∈ R, S.MvPolynomialIsHomogeneousCondition_8 (A c) Z := by
  classical
  by_contra hno
  push Not at hno
  have hq : ∀ c ∈ R, ∃ (q : MvPolynomial (Fin (S.r + 1)) S.E) (e : ℕ), q.IsHomogeneous e ∧
      (∀ p ∈ A c, aeval p.1.rep q = 0) ∧ aeval Z.1.rep q ≠ 0 := by
    intro c hc
    have h := hno c hc
    unfold UltrafilterTendstoTendstoCharZero.MvPolynomialIsHomogeneousCondition_8 at h
    push Not at h
    exact h
  choose! q e hqe hqv hAlgebraMapIdentity_19 using hq
  have hallImpl : S.MvPolynomialIsHomogeneousCondition_8 Set.univ Z := hZImpl ▸ (UltrafilterTendstoTendstoCharZero.supportMatrixIffSpecialises S Z Z).2 fun _ _ _ h => h
  have h0 := hallImpl (∏ c ∈ hR.toFinset, q c) (∑ c ∈ hR.toFinset, e c)
    (IsHomogeneous.prod _ _ _ fun c hc => hqe c (hR.mem_toFinset.1 hc)) fun p _ => by
      obtain ⟨c, hc, hcp⟩ := hcov p
      rw [map_prod]
      exact Finset.prod_eq_zero (hR.mem_toFinset.2 hc) (hqv c hc p hcp)
  rw [map_prod] at h0
  exact (Finset.prod_ne_zero_iff.2 fun c hc => hAlgebraMapIdentity_19 c (hR.mem_toFinset.1 hc)) h0

theorem addSubgroupPoint_2 (hCE : AddSubgroupPointCondition) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    [IsScalarTower S.k S.E K₀] {Z : S.G.Point K₀} (hZImpl : S.supportMatrix Z = Set.univ) :
    NumberFieldCondition (⊤ : AddSubgroup (S.G.Point S.E)) := by
  obtain ⟨H₀, -, hfi, hdivImpl, K₁, _, _, _, _, Z₀, -, dependsOnInProof_13⟩ := hCE S ⊤ fun _ _ => AddSubgroup.mem_top _
  obtain ⟨R, hR, hcov⟩ := existsValuationSubringAlgebraMap_3 S hfi
  obtain ⟨c, -, hclImpl⟩ := existsPushNot_3 S hZImpl hR (fun c => S.supportMatrix (Z₀ + S.const K₁ c)) fun p => by
    obtain ⟨c, hc, hcp⟩ := hcov p
    refine ⟨c, hc, ?_⟩
    rw [UltrafilterTendstoTendstoCharZero.MemVaddSetIffNegVaddMemVaddMemVaddTheory.supportMatrixIdentity_2, dependsOnInProof_13, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
    exact hcp
  have hspImpl := (UltrafilterTendstoTendstoCharZero.supportMatrixIffSpecialises S _ Z).1 hclImpl
  have hmem : ∀ p, -c + p ∈ H₀ := fun p => by
    have hZp : p ∈ S.supportMatrix Z := hZImpl ▸ Set.mem_univ p
    have hp : p ∈ S.supportMatrix (Z₀ + S.const K₁ c) := fun q e hq h => hZp q e hq (hspImpl q e hq h)
    rw [UltrafilterTendstoTendstoCharZero.MemVaddSetIffNegVaddMemVaddMemVaddTheory.supportMatrixIdentity_2, dependsOnInProof_13, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] at hp
    exact hp
  have hallImpl : ∀ p, p ∈ H₀ := fun p => by
    have h := H₀.sub_mem (hmem p) (hmem 0)
    rwa [add_zero, add_sub_cancel_left] at h
  intro m hm s _
  obtain ⟨s', -, hs'⟩ := hdivImpl m hm s (hallImpl s)
  exact ⟨s', AddSubgroup.mem_top s', hs'⟩

theorem integralInProof_20 (hΛ : ∀ b, S.ω.Λ b = ∅) (O : ValuationSubring S.E) (p : S.G.Point S.E) :
    S.Integral O p := by
  obtain ⟨o, -, ho⟩ := Finset.exists_max_image Finset.univ (fun l => O.valuation (p.1.rep l)) Finset.univ_nonempty
  have hNeInProof : p.1.rep o ≠ 0 := by
    intro h0
    apply (LogForms.Point.repInProof p).lamNeZero
    funext l
    have h := ho l (Finset.mem_univ l)
    rw [h0, map_zero] at h
    exact (Valuation.zero_iff _).1 (le_antisymm h zero_le)
  refine (UltrafilterTendstoTendstoCharZero.isIntegralIffMonic S O (LogForms.Point.repInProof p)).2 ⟨o, hΛ o, hNeInProof, fun l => ?_⟩
  rw [← O.valuation_le_one_iff, map_div₀]
  exact div_le_one_of_le₀ (ho l (Finset.mem_univ l)) zero_le

end Corollaries.LogCotangent.GPointConditionCondition_5
