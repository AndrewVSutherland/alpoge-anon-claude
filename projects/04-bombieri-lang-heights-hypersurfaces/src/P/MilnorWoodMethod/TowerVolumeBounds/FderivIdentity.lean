import P.MilnorWoodMethod.TowerVolumeBounds.OrderOneCentersIsolated
import P.MilnorWoodMethod.TowerVolumeBounds.MulMemIdeal
import P.MilnorWoodMethod.TowerVolumeBounds.MvPolynomialEvalCondition
import P.MilnorWoodMethod.TowerVolumeBounds.IndicatorMemSum
import P.MilnorWoodMethod.TowerVolumeBounds.ConnectedComponentInConnected

noncomputable section

open Filter Topology

namespace Arithmetic.MilnorWood.Core

open TopologicalSpaceCondition_3.EquivNatSumOfFintypeCardSymEqTheory TopologicalSpaceCondition_3.TendstoFinsetProdContinuousWithinTheory TopologicalSpaceCondition_3.DifferentiableApplyDifferentiableTheory
  TopologicalSpaceCondition_3.NhdsWithinLeOfMemSubsetConnectedTheory

private lemma mvPolynomialIdentity_541 {m : ℕ} (u : MvPolynomial (Fin m) ℂ) (ξ mvPolynomialInProof_1018 : Fin m → ℂ) :
    MvPolynomial.eval (ξ - mvPolynomialInProof_1018) (MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C (mvPolynomialInProof_1018 k)) u) =
      MvPolynomial.eval ξ u := by
  induction u using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p k hp => rw [map_mul, map_mul, hp, map_mul]; simp

private lemma fderivIdentityContinuousWithinAt (hL : ModelCondition) (hT : TaylorExpansionImpl) (hF : TopologicalSpaceNcardCondition) (hP : TopologicalSpaceMvPolynomial_6) (hI : MvPolynomialIdealCondition_7)
    {n c μ : ℕ} {X : Type} [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (hU : U.MvPolynomialEvalCondition) (hsep : U.MvPolynomialTotalDegreeCondition_7 c)
    {x : X} (hx : x ∈ U.Ω) (hfin : (U.algebraMapIdentity c x μ).Finite) : U.ExpSymSubmoduleValuationSubringData c x μ := by
  have hS := hL.fderivIdentity_2 (n + 1) X U hU
  have hp : ContinuousWithinAt U.p U.Ω x := hS.1 x hx
  have hcont : ∀ f, U.OpensDifferentiableAtToMulData f → ContinuousWithinAt f U.Ω x := fun f hf => hS.2.2.2.2.2.1 f hf x hx
  obtain ⟨-, r, g, hg, hbase⟩ := hF (n + 1) c μ X U hU hsep x hx
  have primeFactorsInProof_6 : U.ContinuousOnClosedBallCondition ((c : ℝ) • U.α) :=
    Submodule.smul_mem _ _ (Submodule.subset_span (hL.detIdentityZeroLeOne (n + 1) X U hU).2.2.2.2.2.2.1)
  have hmodImpl : ∀ i, U.MvPolynomialEvalCondition_3 (g i) := fun i =>
    ((hL.sliceInProof (n + 1) X U hU).2 _ primeFactorsInProof_6).2.2.1 _ (Or.inr (hg i).1)
  obtain ⟨e, u, hu, hrel⟩ := hP (n + 1) r X U g hU hmodImpl (hbase ▸ hfin) x hx
  refine ⟨2 * ((n + 1) * e), fun l => ?_⟩
  rcases Nat.eq_zero_or_pos (l * μ) with hD | hD
  · refine ⟨fun _ _ => 0, fun _ => differentiableOnConstMem _, fun a _ => funext fun i => ?_⟩
    exact absurd i.2 (by simp [hD])
  have hl : 0 < l := Nat.pos_of_ne_zero (by rintro rfl; simp at hD)
  have hMulEqLeMulOfPosLeft : μ ≤ l * μ := Nat.le_mul_of_pos_left μ hl
  obtain ⟨coefficientNormInProof, hT2Impl, -⟩ := hT (n + 1) (l * μ) X U hU x hx
  have hAddIdentity_276 := (hT (n + 1) μ X U hU x hx).2.1
  choose G hG using fun i => coefficientNormInProof (g i) (hg i).1.1
  have hGT : ∀ i, MvPolynomialEvalCondition_32 U x (l * μ) (g i) (G i) := hG
  have hIdealIdentity_83 : ∀ i, G i ∈ Ideal.span (Set.range MvPolynomial.X) ^ μ := fun i => (hAddIdentity_276 (G i)).1
    (andSelfMemNhdsWithin_2 (fun z _ => sub_sub_cancel _ _) (subGt_12 (hg i).2 (continuousWithinAtContinuousWithin hp hMulEqLeMulOfPosLeft (hG i))))
  have hspanImpl : Ideal.span (Set.range G) ^ l ≤ Ideal.span (Set.range MvPolynomial.X) ^ (l * μ) := by
    calc Ideal.span (Set.range G) ^ l ≤ (Ideal.span (Set.range MvPolynomial.X) ^ μ) ^ l :=
          Ideal.pow_right_mono (Ideal.span_le.2 (Set.range_subset_iff.2 hIdealIdentity_83)) l
      _ = Ideal.span (Set.range MvPolynomial.X) ^ (l * μ) := by rw [← pow_mul, mul_comm]
  set J : Ideal (MvPolynomial (Fin (n + 1)) ℂ) := Ideal.span (Set.range MvPolynomial.X) ^ (l * μ) with hJImpl
  obtain ⟨u', hu'⟩ : ∃ u', u' = MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C (U.p x k)) u :=
    ⟨_, rfl⟩
  have hCoeffEqHu : MvPolynomial.constantCoeff u' ≠ 0 := by
    have h := mvPolynomialIdentity_541 u (U.p x) (U.p x)
    rw [sub_self, MvPolynomial.eval_zero, ← hu'] at h
    rw [h]
    exact hu
  obtain ⟨v, hvImpl⟩ := mulMemIdeal_6 u' hCoeffEqHu (l * μ)
  have hXe : ∀ k, MvPolynomial.X k ^ e ∈ Ideal.span (Set.range G) ⊔ J := by
    intro k
    obtain ⟨a, ha, hk⟩ := hrel k
    choose A hA using fun i => coefficientNormInProof (a i) (ha i)
    have hsum : MvPolynomialEvalCondition_32 U x (l * μ) (fun z => ∑ i, a i z * g i z) (∑ i, A i * G i) :=
      sumGt_34 Finset.univ fun i _ => mulGt_34 hp (hcont _ (hg i).1.1) (hA i) (hGT i)
    obtain ⟨P, hPdef⟩ : ∃ P, P = u' * MvPolynomial.X k ^ e - ∑ i, A i * G i := ⟨_, rfl⟩
    have hPJ : P ∈ J := (hT2Impl P).1 (by
      refine andSelfMemNhdsWithin_2 (fun z hz => ?_) hsum
      show (∑ i, a i z * g i z) - _ = _
      rw [← hk z hz, hPdef, map_sub, map_mul, hu', mvPolynomialIdentity_541]
      simp)
    have heq : MvPolynomial.X k ^ e =
        v * ∑ i, A i * G i + (v * P - (u' * v - 1) * MvPolynomial.X k ^ e) := by
      rw [hPdef]; ring
    rw [heq]
    refine Submodule.add_mem_sup ?_ ?_
    · exact Ideal.mul_mem_left _ _
        (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
    · exact J.sub_mem (J.mul_mem_left _ hPJ) (J.mul_mem_right _ hvImpl)
  obtain ⟨ι, hInjectiveEqIsFractionRing, hHcont⟩ := injectiveLtD n (l * μ)
  have key := hI (n + 1) r e l ((n + 1) * e) G J hspanImpl hXe le_rfl
  choose q' hq' hdiff using fun j => key (MvPolynomial.monomial (ι j) 1)
  have hRealEqTrue : ∀ q ∈ Submodule.span ℂ {h | ∃ (β : Fin r → ℕ) (s : MvPolynomial (Fin (n + 1)) ℂ),
      ∑ i, β i ≤ l ∧ s.totalDegree ≤ (n + 1) * e ∧ h = s * ∏ i, G i ^ β i},
      ∃ F ∈ U.isBoundedAtImInftyGtModularForm (((l * c + 2 * ((n + 1) * e) : ℕ) : ℝ) • U.α), MvPolynomialEvalCondition_32 U x (l * μ) F q := by
    intro q hq
    induction hq using Submodule.span_induction with
    | mem h hh =>
      obtain ⟨β, s, hβ, hs, rfl⟩ := hh
      refine ⟨_, fMembership_8 ?_ (indicatorMemSum (fun i => (hg i).1) β s (U.p x) hs), ?_⟩
      · exact Nat.add_le_add_right (Nat.mul_le_mul_right c hβ) _
      · exact mulGt_34 hp (continuousWithinAtGtProd (fun i => hcont _ (hg i).1.1) β)
          (arithmeticCore (fun z hz => (Set.indicator_of_mem hz _).symm) (mvPolynomialGt_28 s))
          (prodGt_45 hp (fun i => hcont _ (hg i).1.1) hGT β)
    | zero => exact ⟨_, differentiableOnConstMem _, eventuallyOfForallGt⟩
    | add q₁ q₂ _ _ h₁ h₂ =>
      obtain ⟨F₁, hF₁, hT₁⟩ := h₁
      obtain ⟨F₂, hF₂, hT₂⟩ := h₂
      exact ⟨_, addMembership_17 hF₁ hF₂, addGt_70 hT₁ hT₂⟩
    | smul a q _ h =>
      obtain ⟨F, hF, eReal_10⟩ := h
      exact ⟨_, mulMembership_30 a hF, mulGt_52 a eReal_10⟩
  choose F modelInProof_49 onePointZMod_41 using fun j => hRealEqTrue (q' j) (hq' j)
  refine ⟨F, modelInProof_49, fun a ha => ?_⟩
  have hSumMemUniv : MvPolynomialEvalCondition_32 U x (l * μ) (fun z => ∑ j, a j * F j z) (∑ j, a j • q' j) :=
    sumGt_34 Finset.univ fun j _ => mulGt_52 (a j) (onePointZMod_41 j)
  have hvan : U.IsLocalRingMaximalIdealCondition (fun z => ∑ j, a j * F j z) x (l * μ) :=
    andSelfMemNhdsWithin_2 (fun z _ => by simp [Finset.sum_apply]) ha
  have hSumIdentity_50 : ∑ j, a j • q' j ∈ J :=
    (hT2Impl _).1 (andSelfMemNhdsWithin_2 (fun z _ => sub_sub_cancel _ _) (subGt_12 hvan hSumMemUniv))
  refine aEqZero_24 ι hInjectiveEqIsFractionRing hHcont a ?_
  have hsplit : ∑ j, MvPolynomial.monomial (ι j) (a j) =
      ∑ j, a j • q' j + ∑ j, a j • (MvPolynomial.monomial (ι j) 1 - q' j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_sub, add_sub_cancel, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hsplit]
  exact J.add_mem hSumIdentity_50 (J.sum_mem fun j _ => Submodule.smul_of_tower_mem _ (a j) (hdiff j))

theorem fderivIdentity_53 : TaylorExpansionCondition_6 := by
  intro hL hT hF hP hI n c μ X _ U hU hsep x hx hfin
  have hJImpl := fderivIdentityContinuousWithinAt hL hT hF hP hI U hU hsep hx hfin
  exact ⟨hJImpl, connectedComponentInConnected hL.fderivIdentity_2 hU hx hJImpl⟩

end Arithmetic.MilnorWood.Core
