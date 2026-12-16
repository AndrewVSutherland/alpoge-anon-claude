import P.SmallPlaneModels.PlaneModelReduction.JLeCard
import P.SmallPlaneModels.PlaneModelReduction.AlgebraMapLeFinrank
import P.SmallPlaneModels.PlaneModelReduction.ValuationIdentity
import P.SmallPlaneModels.PlaneModelReduction.IsIntegralAdjoin
import P.SmallPlaneModels.PlaneModelReduction.Submodule
import P.SmallPlaneModels.PlaneModelReduction.Monomial

noncomputable section
namespace ExplicitBounds.PlaneModelReduction
open Arithmetic Arithmetic.PlaneModel
open NumberField Polynomial IntermediateField Module WithZero Arithmetic.D
private theorem MvPolynomialPolynomialConstBallData.eIdentity_18 {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω] (submonoidEnd_2 : MvPolynomialPolynomialConstBallData Ω)
    {v : Place Ω}
    {b b' : AlgebraicNumbers} {e e' : ℕ} (h : submonoidEnd_2.Over v b e) (h' : submonoidEnd_2.Over v b' e') : e = e' := by
  have hlt : ∀ k : ℕ, 0 < k → WithZero.exp (-k : ℤ) < 1 := fun k hk => by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  have hbbImpl : b = b' := by
    by_contra hNeInProof
    have h1 : v.1 (algebraMap AlgebraicNumbers Ω (b' - b)) = 1 := v.2.2 _ (sub_ne_zero.mpr (Ne.symm hNeInProof))
    have h2 : algebraMap AlgebraicNumbers Ω (b' - b) = (submonoidEnd_2.t - algebraMap AlgebraicNumbers Ω b) - (submonoidEnd_2.t - algebraMap AlgebraicNumbers Ω
        b') := by
      rw [map_sub]; ring
    have h3 := v.1.map_sub (submonoidEnd_2.t - algebraMap AlgebraicNumbers Ω b) (submonoidEnd_2.t - algebraMap AlgebraicNumbers Ω b')
    rw [← h2, h1, h.2, h'.2] at h3
    exact absurd h3 (not_le.mpr (max_lt (hlt e h.1) (hlt e' h'.1)))
  subst hbbImpl
  have h4 := WithZero.exp_injective (h.2.symm.trans h'.2)
  omega

theorem unfoldHderivLift : OverCondition := by
  classical
  unfold OverCondition NumberFieldModelCondition_2
  intro overInProof_24 hderivLift hPK hU hN K _ _ δ Λ M i Ω _ _ submonoidEnd_2 y hg
  obtain ⟨hd1Impl, hNatDegreeBound_3⟩ := M.oneBound_50 i submonoidEnd_2 y hg
  have hδ : 1 ≤ δ := hd1Impl.trans hNatDegreeBound_3
  obtain ⟨hfin, hcard⟩ := M.valuationIdentityLePow i submonoidEnd_2 y overInProof_24 hU hg
  have hchoice : ∀ v : Place Ω, ∃ e : ℕ, ∃ W : Submodule AlgebraicNumbers (Fin (2 * δ ^ 3 + 1) × Fin δ → AlgebraicNumbers),
      v ∈ submonoidEnd_2.valuationIdentity_19 → (∃ b, submonoidEnd_2.Over v b e) ∧ W ≠ ⊤ ∧
        ∀ c ∉ W, v.1 (submonoidEnd_2.d (M.submoduleInProof_89 i submonoidEnd_2 y c)) = exp (e - 1 : ℤ) := by
    intro v
    by_cases hvImpl : v ∈ submonoidEnd_2.valuationIdentity_19
    · obtain ⟨b, e, hov, he⟩ := hvImpl
      obtain ⟨W, hW, hWcImpl⟩ := M.algebraicNumbersNeSubmodule i submonoidEnd_2 y overInProof_24 hderivLift hPK hU hg hov he
      exact ⟨e, W, fun _ => ⟨⟨b, hov⟩, hW, hWcImpl⟩⟩
    · exact ⟨0, ⊤, fun h => absurd h hvImpl⟩
  choose iooCarrier WF hF using hchoice
  have hε : Function.Injective fun p : Fin (2 * δ ^ 3 + 1) × Fin δ => (p.2 : ℕ) + δ * p.1 := by
    intro p q hpq
    simp only at hpq
    have hp2 := p.2.isLt
    have hq2Impl := q.2.isLt
    have h2 : (p.2 : ℕ) = q.2 := by
      have := congrArg (· % δ) hpq
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp2, Nat.mod_eq_of_lt hq2Impl] using this
    have h1 : (p.1 : ℕ) = q.1 := by
      have := congrArg (· / δ) hpq
      simpa [Nat.add_mul_div_left _ _ (by omega : 0 < δ), Nat.div_eq_of_lt hp2,
          Nat.div_eq_of_lt hq2Impl] using this
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  have hsup : (Finset.univ.sup fun p : Fin (2 * δ ^ 3 + 1) × Fin δ => (p.2 : ℕ) + δ * p.1) ≤
      δ * (2 * δ ^ 3 + 1) := by
    refine Finset.sup_le fun p _ => ?_
    have h1 : (p.1 : ℕ) ≤ 2 * δ ^ 3 := Nat.lt_succ_iff.mp p.1.isLt
    have h2 := p.2.isLt
    have h3 := Nat.mul_le_mul_left δ h1
    nlinarith
  obtain ⟨j, hj, hjW⟩ := jLeCard (F := AlgebraicNumbers) _ hε hfin.toFinset WF
    (fun v hvImpl => (hF v (hfin.mem_toFinset.mp hvImpl)).2.1)
  have hj' : j ≤ 2 * δ ^ 4 * (δ * (2 * δ ^ 3 + 1)) := by
    refine hj.trans (Nat.mul_le_mul ?_ hsup)
    rw [← Set.ncard_eq_toFinset_card _ hfin]
    exact hcard
  set w := M.submoduleInProof_89 i submonoidEnd_2 y (fun p => (j : AlgebraicNumbers) ^ ((p.2 : ℕ) + δ * p.1)) with hw
  have hIntegrableOnGtRexp : w = submonoidEnd_2.aevalElim (valueImpl ((algebraMap AlgebraicNumbers Ω).comp i) submonoidEnd_2.t y (C M.R)) δ (2 * δ ^ 4)
      (valueImpl ((algebraMap AlgebraicNumbers Ω).comp i) submonoidEnd_2.t y (monomialInProof K δ j) /
        valueImpl ((algebraMap AlgebraicNumbers Ω).comp i) submonoidEnd_2.t y (C M.Δ)) := by
    simp only [hw, ModelInProof.submoduleInProof_89, valueEqSum, Algebra.smul_def, map_pow, map_natCast]
  obtain ⟨A', hSubmonoidEndMonomial, hInsertOnePoint⟩ := hN K δ Λ _ M i Ω submonoidEnd_2 y (monomialInProof K δ j) hg (sizedMonomial δ j)
  dsimp only at hInsertOnePoint
  have hweqImpl := hIntegrableOnGtRexp.trans hInsertOnePoint
  have hIsIntegralIdentity_10 : IsIntegral (Algebra.adjoin AlgebraicNumbers {submonoidEnd_2.t}) w := by
    rw [hIntegrableOnGtRexp]
    exact M.isIntegralAdjoin_7 i submonoidEnd_2 y overInProof_24 hPK hN hg (sizedMonomial δ j)
  have hIsIntegralIdentity_2 := M.isIntegralIsDominant i submonoidEnd_2 y hg
  have := submonoidEnd_2.finite
  obtain ⟨hFinitePlaceIdentity_5, hCardEqCardFilterLe⟩ := algebraMapLeFinrank (k := AlgebraicNumbers) submonoidEnd_2.t y w hg.2.1
  have hdegImpl : finrank AlgebraicNumbers⟮submonoidEnd_2.t⟯ Ω ^ 2 ≤ δ ^ 2 := Nat.pow_le_pow_left hNatDegreeBound_3 2
  have hIicFilter : ∀ v ∈ submonoidEnd_2.valuationIdentity_19,
      {c : AlgebraicNumbers | v.1 (submonoidEnd_2.d w + c • submonoidEnd_2.d y) < exp (iooCarrier v - 1 : ℤ)}.Subsingleton := fun v hvImpl =>
    algebraicNumbersLtExp v _ _ _
      ((hF v hvImpl).2.2 _ (hjW v (hfin.mem_toFinset.mpr hvImpl)))
  let bindEqAlgebraMap : Place Ω → Finset AlgebraicNumbers := fun v =>
    if h : {c : AlgebraicNumbers | v.1 (submonoidEnd_2.d w + c • submonoidEnd_2.d y) < exp (iooCarrier v - 1 : ℤ)}.Finite then h.toFinset else ∅
  have hbF : ∀ v ∈ hfin.toFinset, (bindEqAlgebraMap v).card ≤ 1 := by
    intro v hvImpl
    have hs := hIicFilter v (hfin.mem_toFinset.mp hvImpl)
    simp only [bindEqAlgebraMap, hs.finite, ↓reduceDIte]
    rw [Finset.card_le_one]
    intro a ha b hb
    exact hs ((Set.Finite.mem_toFinset _).mp ha) ((Set.Finite.mem_toFinset _).mp hb)
  set supportLeLog := hFinitePlaceIdentity_5.toFinset ∪ hfin.toFinset.biUnion bindEqAlgebraMap with hUnivGtGood
  have hCardEqBy_59 : supportLeLog.card ≤ δ ^ 2 + 2 * δ ^ 4 := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · rw [← Set.ncard_eq_toFinset_card _ hFinitePlaceIdentity_5]
      exact hCardEqCardFilterLe.trans hdegImpl
    · refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ 1 hbF).trans ?_)
      rw [smul_eq_mul, mul_one, ← Set.ncard_eq_toFinset_card _ hfin]
      exact hcard
  have hlt : supportLeLog.card < ((Finset.range (δ ^ 2 + 2 * δ ^ 4 + 1)).image fun n : ℕ =>
      (n : AlgebraicNumbers)).card := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    omega
  obtain ⟨c0, hExistsMemNotMemOfCardLtCard_3, hc0⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨c, hcrImpl, rfl⟩ := Finset.mem_image.mp hExistsMemNotMemOfCardLtCard_3
  have hc : c ≤ δ ^ 2 + 2 * δ ^ 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hcrImpl)
  have hcP : AlgebraicNumbers⟮submonoidEnd_2.t, w + (c : Ω) * y⟯ = ⊤ := by
    by_contra h
    refine hc0 (Finset.mem_union_left _ (hFinitePlaceIdentity_5.mem_toFinset.mpr ?_))
    simpa [map_natCast] using h
  have hCBound_2 : ∀ v ∈ submonoidEnd_2.valuationIdentity_19, ¬ v.1 (submonoidEnd_2.d w + (c : AlgebraicNumbers) • submonoidEnd_2.d y) < exp (iooCarrier v - 1 : ℤ) := by
    intro v hvImpl h
    refine hc0 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, hfin.mem_toFinset.mpr hvImpl, ?_⟩))
    simp only [bindEqAlgebraMap, (hIicFilter v hvImpl).finite, ↓reduceDIte]
    exact (Set.Finite.mem_toFinset _).mpr h
  have hΛ : 0 ≤ Λ := by
    obtain ⟨-, hgcImpl⟩ := M.sized.1
    exact (Real.log_nonneg (le_max_left _ _)).trans ((hgcImpl 0).2 0)
  have hSizedLogIdentity := sizedLog c hδ hSubmonoidEndMonomial M.sized.2.2.1
  have hD : valueImpl ((algebraMap AlgebraicNumbers Ω).comp i) submonoidEnd_2.t y (C M.Δ) ≠ 0 := by
    have hinj : Function.Injective (i.comp (algebraMap (𝓞 K) K)) :=
      i.injective.comp (IsFractionRing.injective (𝓞 K) K)
    have h1 : valueImpl ((algebraMap AlgebraicNumbers Ω).comp i) submonoidEnd_2.t y (C M.Δ) =
        aeval submonoidEnd_2.t (M.Δ.map (i.comp (algebraMap (𝓞 K) K))) := by
      rw [aeval_def, eval₂_map]
      simp only [valueImpl, eval₂_C, coe_eval₂RingHom]
      rfl
    rw [h1]
    intro h0
    exact M.ne_zero ((Polynomial.map_eq_zero_iff hinj).mp
        (transcendental_iff.mp submonoidEnd_2.transcendental _ h0))
  have hIsUniformInducingValIdentity : valueImpl ((algebraMap AlgebraicNumbers Ω).comp i) submonoidEnd_2.t y
      (A' + C (C (c : 𝓞 K)) * X * C M.Δ ^ (2 * δ ^ 5 + 1)) =
      valueImpl ((algebraMap AlgebraicNumbers Ω).comp i) submonoidEnd_2.t y A' +
        (c : Ω) * y * valueImpl ((algebraMap AlgebraicNumbers Ω).comp i) submonoidEnd_2.t y (C M.Δ) ^ (2 * δ ^ 5 + 1) := by
    simp only [valueImpl, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_pow, coe_eval₂RingHom,
        map_natCast,
      eval₂_natCast]
  refine ⟨A' + C (C (c : 𝓞 K)) * X * C M.Δ ^ (2 * δ ^ 5 + 1), ?_, ?_⟩
  · unfold SizedImpl at hSizedLogIdentity ⊢
    exact ⟨hSizedLogIdentity.1, fun k => ⟨(hSizedLogIdentity.2 k).1, fun l =>
      ((hSizedLogIdentity.2 k).2 l).trans (logLePow_25 hδ hΛ hj' hc)⟩⟩
  dsimp only
  rw [hIsUniformInducingValIdentity, add_div, mul_div_assoc, div_self (pow_ne_zero _ hD), mul_one, ← hweqImpl]
  have hsint : IsIntegral (Algebra.adjoin AlgebraicNumbers {submonoidEnd_2.t}) (w + (c : Ω) * y) :=
    hIsIntegralIdentity_10.add ((isIntegral_natCast c).mul hIsIntegralIdentity_2)
  refine ⟨hsint, hcP, ?_⟩
  intro v b e hvImpl he
  have hVrEqExp : v ∈ submonoidEnd_2.valuationIdentity_19 := ⟨b, e, hvImpl, he⟩
  obtain ⟨⟨b', hv'⟩, -, hAlgebraMapCoeff⟩ := hF v hVrEqExp
  have heq : iooCarrier v = e := MvPolynomialPolynomialConstBallData.eIdentity_18 submonoidEnd_2 hv' hvImpl
  have hds : submonoidEnd_2.d (w + (c : Ω) * y) = submonoidEnd_2.d w + (c : AlgebraicNumbers) • submonoidEnd_2.d y := by
    rw [Derivation.map_add, ← map_natCast (algebraMap AlgebraicNumbers Ω) c, ← Algebra.smul_def,
        Derivation.map_smul]
  have hgeImpl := hCBound_2 v hVrEqExp
  rw [heq, not_lt, ← hds] at hgeImpl
  refine le_antisymm ?_ hgeImpl
  refine submonoidEnd_2.expBound_28 hderivLift hvImpl (submonoidEnd_2.valuationLeOne_4 ?_ hsint)
  have ht : submonoidEnd_2.t = (submonoidEnd_2.t - algebraMap AlgebraicNumbers Ω b) + algebraMap AlgebraicNumbers Ω b := by ring
  rw [ht]
  refine (v.1.map_add _ _).trans (max_le ?_ ?_)
  · rw [hvImpl.2, ← WithZero.exp_zero, WithZero.exp_le_exp]
    omega
  · by_cases hb : b = 0
    · simp [hb]
    · rw [v.2.2 b hb]

end ExplicitBounds.PlaneModelReduction
