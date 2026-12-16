import P.CurvesOverFunctionFields.CurveUltraproducts.Frames

namespace Arithmetic.Parshin.UnivFilterCondition.NotLeIffExistsEventuallyNotTheory

open Arithmetic.FunctionFieldCurves
open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]

theorem valuationIdentityIdentity_4 (L : CardInjectiveSupportMonomialPrimes) {a : F} (ha : a ≠ 0) (R : PlaceImpl k F) : evalLePow k a R = R.valuationIdentity a := by
  unfold evalLePow EqnLocallyOpensToBaseData.wittVector_11
  split_ifs with h
  · rfl
  · exact absurd (L.ratFunc_4 k F a ha) h

theorem valuationIdentityIff_12 (L : CardInjectiveSupportMonomialPrimes) (R : PlaceImpl k F) {a : F} (ha : a ≠ 0) :
    R.valuationIdentity a < 0 ↔ a ∉ R.R := by
  rw [L.placeCondition_2 k F R a, PlaceImpl.oneLeFinrank]
  constructor
  · rintro h (h' | h')
    · exact ha h'
    · omega
  · intro h
    by_contra h'
    exact h (Or.inr (by omega))

omit [IrreducibleSubmoduleCondition k F] in
theorem maxBound_119 (D : EqnLocallyOpensToBaseData k F) {R R' : PlaceImpl k F} (h : R ≠ R') :
    max 0 (-D R) + max 0 (-D R') ≤ D.sumMax := by
  unfold EqnLocallyOpensToBaseData.sumMax
  rw [Finsupp.sum_of_support_subset D (Finset.subset_union_left (s₂ := {R, R'}))
    (fun _ n => max 0 (-n)) (fun _ _ => by simp)]
  rw [← Finset.sum_pair (f := fun x => max 0 (-D x)) h]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
    (fun _ _ _ => le_max_left _ _)

omit [IrreducibleSubmoduleCondition k F] in
theorem maxBound_69 (D : EqnLocallyOpensToBaseData k F) (R : PlaceImpl k F) : max 0 (-D R) ≤ D.sumMax := by
  unfold EqnLocallyOpensToBaseData.sumMax
  rw [Finsupp.sum_of_support_subset D (Finset.subset_union_left (s₂ := {R}))
    (fun _ n => max 0 (-n)) (fun _ _ => by simp)]
  rw [← Finset.sum_singleton (fun x => max 0 (-D x)) R]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
    (fun _ _ _ => le_max_left _ _)

theorem valuationIdentityNeg (L : CardInjectiveSupportMonomialPrimes) {a : F} (ha : a ≠ 0) (h : 0 < (evalLePow k a).sumMax) :
    ∃ R : PlaceImpl k F, R.valuationIdentity a < 0 := by
  by_contra hNeInProof
  push Not at hNeInProof
  apply h.ne'
  unfold EqnLocallyOpensToBaseData.sumMax Finsupp.sum
  refine Finset.sum_eq_zero fun R _ => ?_
  dsimp only
  rw [valuationIdentityIdentity_4 L ha]
  have := hNeInProof R
  omega

theorem existsRangeAdjoinLe (L : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k F) (N : ℕ) (hN : 2 * (genusImpl k F : ℤ) ≤ N) :
    ∃ f : F, f ≠ 0 ∧ P.valuationIdentity f = -N ∧ ∀ R, R ≠ P → R.oneLeFinrank 0 f := by
  have hdegImpl : EqnLocallyOpensToBaseData.asIdealEqP (Finsupp.single P (N : ℤ)) = N := by simp [EqnLocallyOpensToBaseData.asIdealEqP]
  have h1 := L.ratFunc_14 k F (Finsupp.single P (N : ℤ)) P (by rw [hdegImpl]; exact hN)
  have hnle : ¬ pImpl k (Finsupp.single P (N : ℤ)) ≤
      pImpl k (Finsupp.single P (N : ℤ) - Finsupp.single P 1) := by
    intro hle
    have := L.ratFunc_5 k F (Finsupp.single P (N : ℤ) - Finsupp.single P 1)
    have := Submodule.finrank_mono hle
    omega
  obtain ⟨f, hfE, hFinrankEqRelfinrank⟩ := SetLike.not_le_iff_exists.mp hnle
  rw [L.placeCondition] at hfE hFinrankEqRelfinrank
  push Not at hFinrankEqRelfinrank
  obtain ⟨R, hR⟩ := hFinrankEqRelfinrank
  by_cases hRP : R = P
  · subst hRP
    have h2 := hfE R
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same] at hR h2
    simp only [PlaceImpl.oneLeFinrank, not_or] at hR h2
    have h4 := h2.resolve_left hR.1
    refine ⟨f, hR.1, by omega, fun R' hR' => ?_⟩
    have h3 := hfE R'
    simpa [Finsupp.single_apply, Ne.symm hR'] using h3
  · exfalso
    apply hR
    have h3 := hfE R
    simpa [Finsupp.single_apply, Ne.symm hRP] using h3

theorem maxIdentity_59 (L : CardInjectiveSupportMonomialPrimes) {f : F} (hf : f ≠ 0) (P : PlaceImpl k F) (N : ℕ)
    (hP : P.valuationIdentity f = -N) (hR : ∀ R, R ≠ P → R.oneLeFinrank 0 f) : (evalLePow k f).sumMax = N := by
  unfold EqnLocallyOpensToBaseData.sumMax Finsupp.sum
  rw [Finset.sum_eq_single P]
  · dsimp only
    rw [valuationIdentityIdentity_4 L hf, hP]
    omega
  · intro R _ hRP
    dsimp only
    rw [valuationIdentityIdentity_4 L hf]
    rcases hR R hRP with h | h
    · exact absurd h hf
    · omega
  · intro hP'
    rw [Finsupp.notMem_support_iff.mp hP']
    simp

end Arithmetic.Parshin.UnivFilterCondition.NotLeIffExistsEventuallyNotTheory

namespace Arithmetic.Parshin.UnivFilterCondition

open Arithmetic.FunctionFieldCurves Arithmetic.Parshin Filter NotLeIffExistsEventuallyNotTheory

theorem rootSharpMordellConjecture_6 : MatrixConditionIndepCondition := by
  intro L hC hD I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hL P
  have : ∀ i, Nonempty (PlaceImpl k (F i)) := fun i => by
    have := L.ratFunc_8 k (F i)
    infer_instance
  set N : ℕ := max 1 (2 * genusImpl k₀ F₀)
  have hN1 : 1 ≤ N := le_max_left _ _
  have hN2 : 2 * genusImpl k₀ F₀ ≤ N := le_max_right _ _
  obtain ⟨f, rEqZero, hfP, hfR⟩ := existsRangeAdjoinLe L P N (by exact_mod_cast hN2)
  have hnc : ∀ c, f ≠ algebraMap k₀ F₀ c := by
    intro c hc
    by_cases h0 : c = 0
    · exact rEqZero (by rw [hc, h0, map_zero])
    · have := L.ratFunc k₀ F₀ P c h0
      rw [← hc, hfP] at this
      omega
  have hFinrankIdentity_16 := (L.sumMax k₀ F₀ f hnc).2
  rw [maxIdentity_59 L rEqZero P N hfP hfR] at hFinrankIdentity_16
  have hpdi : ∀ᶠ i in U, Φ i f ≠ 0 ∧ (evalLePow k (Φ i f)).sumMax = N := by
    filter_upwards [hD I U k₀ F₀ k F φ Φ hL f hnc] with i hi
    refine ⟨fun h => hi.1 0 (by rw [h, map_zero]), ?_⟩
    rw [(L.sumMax k (F i) (Φ i f) hi.1).2, hi.2, hFinrankIdentity_16]
  have hfnot : f ∉ P.R := (valuationIdentityIff_12 L P rEqZero).mp (by rw [hfP]; omega)
  have key : ∀ Q : ∀ i, PlaceImpl k (F i), (∀ᶠ i in U, (Q i).valuationIdentity (Φ i f) < 0) →
      IsHomogeneousTendstoCondition U Φ Q P ∧ ∀ᶠ i in U, 0 < (Q i).valuationIdentity (Φ i P.aevalIff_4) ∧
        (Q i).valuationIdentity (Φ i f) = -(N : ℤ) * (Q i).valuationIdentity (Φ i P.aevalIff_4) := by
    intro Q hQ
    have hnot : ∀ᶠ i in U, Φ i f ∉ (Q i).R := by
      filter_upwards [hQ, hpdi] with i h1 h2
      exact (valuationIdentityIff_12 L (Q i) h2.1).mp h1
    have hT : IsHomogeneousTendstoCondition U Φ Q P := by
      rcases (hC I U k₀ F₀ k F φ Φ hL Q).1 with transcendentalAlgebraMap_9 | ⟨P', hP'⟩
      · obtain ⟨i, h1, h2⟩ := ((transcendentalAlgebraMap_9 f).and hnot).exists
        exact absurd h1 h2
      · have logHeightInProof_11 : P' = P := by
          by_contra hNeInProof
          have hm : f ∈ P'.R := (L.placeCondition_2 k₀ F₀ P' f).mpr (hfR P' hNeInProof)
          obtain ⟨i, h1, h2⟩ := (((hP' f).mp hm).and hnot).exists
          exact absurd h1 h2
        exact logHeightInProof_11 ▸ hP'
    refine ⟨hT, ?_⟩
    filter_upwards [(hC I U k₀ F₀ k F φ Φ hL Q).2 P hT f] with i hi
    exact ⟨hi.1, by rw [hi.2.1, hfP]⟩
  have hallImpl : ∀ᶠ i in U, ∀ R : PlaceImpl k (F i), R.valuationIdentity (Φ i f) < 0 →
      0 < R.valuationIdentity (Φ i P.aevalIff_4) ∧ R.valuationIdentity (Φ i f) = -(N : ℤ) * R.valuationIdentity (Φ i P.aevalIff_4) := by
    refine filterUpwardsEpsilon U (fun i (R : PlaceImpl k (F i)) => R.valuationIdentity (Φ i f) < 0 →
      0 < R.valuationIdentity (Φ i P.aevalIff_4) ∧ R.valuationIdentity (Φ i f) = -(N : ℤ) * R.valuationIdentity (Φ i P.aevalIff_4)) fun Q' => ?_
    by_cases h : ∀ᶠ i in U, (Q' i).valuationIdentity (Φ i f) < 0
    · filter_upwards [(key Q' h).2] with i hi _
      exact hi
    · filter_upwards [Ultrafilter.eventually_not.mpr h] with i hi hneg
      exact absurd hneg hi
  let Q : ∀ i, PlaceImpl k (F i) := fun i => Classical.epsilon fun R : PlaceImpl k (F i) => R.valuationIdentity (Φ i f) < 0
  have hQ : ∀ᶠ i in U, (Q i).valuationIdentity (Φ i f) < 0 := by
    filter_upwards [hpdi] with i hi
    exact Classical.epsilon_spec (valuationIdentityNeg L hi.1 (by rw [hi.2]; omega))
  have hfin : ∀ᶠ i in U, (Q i).valuationIdentity (Φ i P.aevalIff_4) = 1 ∧
      ∀ R : PlaceImpl k (F i), R.valuationIdentity (Φ i f) < 0 → R = Q i := by
    filter_upwards [hQ, hallImpl, hpdi] with i hq ha hp
    obtain ⟨e1, he1⟩ := ha (Q i) hq
    have hle := maxBound_69 (evalLePow k (Φ i f)) (Q i)
    rw [valuationIdentityIdentity_4 L hp.1, hp.2, he1] at hle
    have hle' := (le_max_right _ _).trans hle
    refine ⟨by nlinarith, fun R hR => ?_⟩
    by_contra hNeInProof
    obtain ⟨e2, he2Impl⟩ := ha R hR
    have h2 := maxBound_119 (evalLePow k (Φ i f)) hNeInProof
    rw [valuationIdentityIdentity_4 L hp.1, valuationIdentityIdentity_4 L hp.1, hp.2, he1, he2Impl] at h2
    have h3 := (add_le_add (le_max_right _ _) (le_max_right _ _)).trans h2
    nlinarith
  refine ⟨Q, (key Q hQ).1, hfin.mono fun i hi => hi.1, fun Q' hT' => ?_⟩
  have hnot : ∀ᶠ i in U, Φ i f ∉ (Q' i).R :=
    Ultrafilter.eventually_not.mpr fun h => hfnot ((hT' f).mpr h)
  filter_upwards [hnot, hfin, hpdi] with i h1 h2 h3
  exact h2.2 _ ((valuationIdentityIff_12 L (Q' i) h3.1).mpr h1)

end Arithmetic.Parshin.UnivFilterCondition
