import Mathlib
import P.EllipticTranscendence.UnlikelyIntersections.PhiPiecewise
import P.EllipticTranscendence.PeriodLattices.ToFunConst
import P.EllipticTranscendence.PeriodLattices.EqZeroOrPosAbsurd
import P.EllipticTranscendence.UnlikelyIntersections.ValuationBound
import P.EllipticTranscendence.PeriodLattices.Hcomap

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open MvPolynomial JInvariantUnlikelyIntersections UnlikelyIntersections ModularRelationBounds

namespace ModularOptimalSubvarieties.LeAleph0IffSetCountableHginjTheory

noncomputable section

theorem isAlgebraicLeFinrank_2 {E : IntermediateField ℚ ℂ} (K0 : IntermediateField E ℂ) [FiniteDimensional E K0]
    (z : ℂ) (P : Polynomial ℂ) (hP : P ≠ 0) (hc : ∀ j, P.coeff j ∈ K0) (hz : P.eval z = 0) :
    IsAlgebraic E z ∧ (minpoly E z).natDegree ≤ Module.finrank E K0 * P.natDegree := by
  have hl : P ∈ Polynomial.lifts (algebraMap K0 ℂ) :=
    (Polynomial.lifts_iff_coeff_lifts P).2 fun j => ⟨⟨_, hc j⟩, rfl⟩
  obtain ⟨P', rfl⟩ := (Polynomial.mem_lifts _).1 hl
  have hPolynomialDistinct : P' ≠ 0 := fun h => hP (by rw [h, Polynomial.map_zero])
  have hz' : Polynomial.aeval z P' = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact hz
  have halg : IsAlgebraic K0 z := ⟨P', hPolynomialDistinct, hz'⟩
  have hint : IsIntegral K0 z := halg.isIntegral
  have : FiniteDimensional K0 (IntermediateField.adjoin K0 {z}) :=
    IntermediateField.adjoin.finiteDimensional hint
  have h := JInvariantUnlikelyIntersections.C.MaxSynthPendingDepthAddLeftCancelTheory.finrankPos K0 (IntermediateField.adjoin K0 {z}) z
    (IntermediateField.mem_adjoin_simple_self K0 z)
  refine ⟨h.1, h.2.trans (Nat.mul_le_mul_left _ ?_)⟩
  rw [IntermediateField.adjoin.finrank hint,
    Polynomial.natDegree_map_eq_of_injective (algebraMap K0 ℂ).injective]
  exact Polynomial.natDegree_le_of_dvd (minpoly.dvd K0 z hz') hPolynomialDistinct

theorem intermediateFieldEqAlgebraMap {F E : IntermediateField ℚ ℂ} (hFE : F ≤ E) (K₀ : IntermediateField F ℂ)
    [FiniteDimensional F K₀] : ∃ K0 : IntermediateField E ℂ, FiniteDimensional E K0 ∧
      Module.finrank E K0 ≤ Module.finrank F K₀ ∧ ∀ y ∈ K₀, y ∈ K0 := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F K₀
  have hFa : IsIntegral F (α : ℂ) := (IsIntegral.of_finite F α).map K₀.val
  let ι : F →+* E := (IntermediateField.inclusion hFE).toRingHom
  have hcomp : (algebraMap E ℂ).comp ι = algebraMap F ℂ := RingHom.ext fun _ => rfl
  have hpmImpl : ((minpoly F (α : ℂ)).map ι).Monic := (minpoly.monic hFa).map ι
  have logHeightLeFinrank : Polynomial.aeval (α : ℂ) ((minpoly F (α : ℂ)).map ι) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← Polynomial.aeval_def]
    exact minpoly.aeval F _
  have hEa : IsIntegral E (α : ℂ) := ⟨_, hpmImpl, by rw [← Polynomial.aeval_def]; exact logHeightLeFinrank⟩
  refine ⟨IntermediateField.adjoin E {(α : ℂ)}, IntermediateField.adjoin.finiteDimensional hEa, ?_, ?_⟩
  · rw [IntermediateField.adjoin.finrank hEa]
    calc (minpoly E (α : ℂ)).natDegree ≤ ((minpoly F (α : ℂ)).map ι).natDegree :=
          Polynomial.natDegree_le_of_dvd (minpoly.dvd E _ logHeightLeFinrank) hpmImpl.ne_zero
      _ = (minpoly F (α : ℂ)).natDegree := Polynomial.natDegree_map_eq_of_injective ι.injective _
      _ ≤ Module.finrank F K₀ := by
          rw [show minpoly F (α : ℂ) = minpoly F α from
            minpoly.algebraMap_eq (algebraMap K₀ ℂ).injective α]
          haveI : Module.Free F K₀ := Module.Free.of_divisionRing F K₀
          exact minpoly.natDegree_le α
  · intro y hy
    have h1 : (⟨y, hy⟩ : K₀) ∈ IntermediateField.adjoin F {α} := by rw [hα]; exact IntermediateField.mem_top
    have h2 : y ∈ (IntermediateField.adjoin F {α}).map K₀.val :=
      (IntermediateField.mem_map _).2 ⟨⟨y, hy⟩, h1, rfl⟩
    rw [IntermediateField.adjoin_map, Set.image_singleton] at h2
    have h4 : (IntermediateField.adjoin F {(α : ℂ)}).toSubfield ≤
        (IntermediateField.adjoin E {(α : ℂ)}).toSubfield := by
      rw [IntermediateField.adjoin_toSubfield]
      refine Subfield.closure_le.2 ?_
      rintro z (⟨w, rfl⟩ | hz)
      · exact (IntermediateField.adjoin E {(α : ℂ)}).algebraMap_mem ⟨w, hFE w.2⟩
      · exact IntermediateField.subset_adjoin E _ hz
    exact h4 h2

theorem mvPolynomialEqF {σ : Type} (k : IntermediateField ℚ ℂ) {F : MvPolynomial σ ℂ} (h : ∀ m, F.coeff m ∈ k) :
    ∃ F' : MvPolynomial σ k, MvPolynomial.map (algebraMap k ℂ) F' = F :=
  (mem_range_map_iff_coeffs_subset (f := algebraMap k ℂ)).2 fun _ hz =>
    (mem_coeffs_iff.1 hz).elim fun m e => ⟨⟨_, h m⟩, e.2.symm⟩

theorem toRingHomIdentity (k1Impl L : IntermediateField ℚ ℂ) {n : ℕ} (x : Fin n → ℂ) {MonotoneCharZeroCondition : Type} (g : MonotoneCharZeroCondition → Fin n)
    (hind : AlgebraicIndependent k1Impl fun s => x (g s)) (l : Fin n) (hl : ∀ s, g s ≠ l)
    (G : MvPolynomial (Fin n) ℂ) (hG0Impl : G ≠ 0) (hk : ∀ m, G.coeff m ∈ k1Impl) (hL : ∀ m, G.coeff m ∈ L)
    (hvImpl : ∀ j ∈ G.vars, j = l ∨ ∃ s, g s = j) (hxL : ∀ s, x (g s) ∈ L) :
    ∃ P : Polynomial ℂ, P ≠ 0 ∧ P.natDegree ≤ G.totalDegree ∧ (∀ j, P.coeff j ∈ L) ∧
      P.eval (x l) = aeval x G := by
  classical
  obtain ⟨f, hfX, hfC, rEqZero⟩ : ∃ f : Fin n → Polynomial ℂ, f l = Polynomial.X ∧
      (∀ s, f (g s) = Polynomial.C (x (g s))) ∧ ∀ j, j ≠ l → (¬ ∃ s, g s = j) → f j = 0 :=
    ⟨fun j => if j = l then Polynomial.X else if ∃ s, g s = j then Polynomial.C (x j) else 0,
      by simp, fun s => by simp [hl s], fun j h1 h2 => by simp [h1, h2]⟩
  have hf1 : ∀ j, (f j).natDegree ≤ 1 := fun j => by
    by_cases h1 : j = l
    · rw [h1, hfX]; exact Polynomial.natDegree_X_le
    by_cases h2 : ∃ s, g s = j
    · obtain ⟨s, rfl⟩ := h2; rw [hfC, Polynomial.natDegree_C]; exact zero_le_one
    · rw [rEqZero j h1 h2, Polynomial.natDegree_zero]; exact zero_le_one
  have hFLNePolynomial : ∀ j, f j ∈ Polynomial.lifts (algebraMap L ℂ) := fun j => by
    by_cases h1 : j = l
    · rw [h1, hfX]; exact Polynomial.X_mem_lifts _
    by_cases h2 : ∃ s, g s = j
    · obtain ⟨s, rfl⟩ := h2; rw [hfC]; exact Polynomial.C_mem_lifts (algebraMap L ℂ) ⟨_, hxL s⟩
    · rw [rEqZero j h1 h2]; exact zero_mem _
  have hexpImpl : aeval f G = ∑ d ∈ G.support, Polynomial.C (G.coeff d) * ∏ i ∈ d.support, f i ^ d i := by
    rw [aeval_def, eval₂_eq, Polynomial.algebraMap_eq]
  refine ⟨aeval f G, ?_, ?_, ?_, ?_⟩
  ·
    have hginj : Function.Injective g := Function.Injective.of_comp (f := x) hind.injective
    let y' : Option MonotoneCharZeroCondition → Fin n := fun o => o.elim l g
    have hy' : Function.Injective y' := by
      rintro (_ | a) (_ | b) h
      · rfl
      · exact absurd h.symm (hl b)
      · exact absurd h (hl a)
      · exact congrArg some (hginj h)
    have hVrEqExp : (G.vars : Set (Fin n)) ⊆ Set.range y' := fun j hj => by
      rcases hvImpl j hj with rfl | ⟨s, rfl⟩
      · exact ⟨none, rfl⟩
      · exact ⟨some s, rfl⟩
    obtain ⟨Q, hQ⟩ := exists_rename_eq_of_vars_subset_range G y' hy' hVrEqExp
    have realInProof_53 : ∀ m, Q.coeff m ∈ k1Impl := fun m => by
      rw [← coeff_rename_mapDomain y' hy' Q m, hQ]; exact hk _
    obtain ⟨Q', rfl⟩ := mvPolynomialEqF k1Impl realInProof_53
    let φ : MvPolynomial MonotoneCharZeroCondition k1Impl →ₐ[k1Impl] ℂ := aeval fun s => x (g s)
    have hφ : Function.Injective φ := algebraicIndependent_iff_injective_aeval.1 hind
    have hhom : (aeval (f ∘ y') : MvPolynomial (Option MonotoneCharZeroCondition) k1Impl →ₐ[k1Impl] Polynomial ℂ) =
        (Polynomial.mapAlgHom φ).comp (optionEquivLeft k1Impl MonotoneCharZeroCondition).toAlgHom := by
      apply MvPolynomial.algHom_ext
      rintro (_ | s)
      · simp [y', hfX]
      · simp [y', hfC, φ]
    have key : aeval f G = Polynomial.map (φ : MvPolynomial MonotoneCharZeroCondition k1Impl →+* ℂ) (optionEquivLeft k1Impl MonotoneCharZeroCondition Q') := by
      rw [← hQ, aeval_rename, aeval_map_algebraMap, hhom]
      rfl
    intro h0
    rw [key] at h0
    have h1 : optionEquivLeft k1Impl MonotoneCharZeroCondition Q' = 0 :=
      Polynomial.map_injective (φ : MvPolynomial MonotoneCharZeroCondition k1Impl →+* ℂ) hφ (by rw [h0, Polynomial.map_zero])
    have h2 : Q' = 0 := (optionEquivLeft k1Impl MonotoneCharZeroCondition).injective (by rw [h1, map_zero])
    exact hG0Impl (by rw [← hQ, h2, map_zero, map_zero])
  · rw [hexpImpl]
    refine Polynomial.natDegree_sum_le_of_forall_le (s := G.support) _ fun d hd => ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_prod_le (s := d.support) (f := fun i => f i ^ d i)).trans ?_)
    refine (Finset.sum_le_sum fun i _ => Polynomial.natDegree_pow_le.trans
      ((Nat.mul_le_mul_left (d i) (hf1 i)).trans (le_of_eq (mul_one _)))).trans ?_
    exact le_totalDegree hd
  · have hmem : aeval f G ∈ Polynomial.lifts (algebraMap L ℂ) := by
      rw [hexpImpl]
      exact sum_mem fun d _ => mul_mem (Polynomial.C_mem_lifts (algebraMap L ℂ) ⟨_, hL d⟩)
        (prod_mem fun i _ => pow_mem (hFLNePolynomial i) _)
    intro j
    obtain ⟨c, hc⟩ := (Polynomial.lifts_iff_coeff_lifts _).1 hmem j
    rw [← hc]; exact c.2
  · have h1 : ∀ Q : MvPolynomial (Fin n) ℂ,
        Polynomial.eval (x l) (aeval f Q) = aeval (fun j => (f j).eval (x l)) Q := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p i hp => simp [hp]
    rw [h1, aeval_def, aeval_def]
    apply MvPolynomial.eval₂_congr
    intro i c hi hc
    have hviImpl : i ∈ G.vars := (mem_vars i).2 ⟨c, (mem_support_iff).2 hc, hi⟩
    rcases hvImpl i hviImpl with rfl | ⟨s, rfl⟩
    · rw [hfX, Polynomial.eval_X]
    · rw [hfC, Polynomial.eval_C]

theorem hrankIntermediateField_2 (memRestrictScalars : ModularRelationBounds.AlgebraicIndependentIsAlgebraic_2) : IntermediateFieldIdealCondition := by
  intro A B n e D K q hA hU hFG he hq hDS
  classical
  obtain ⟨r, t, K₀, ht, hfin, hrank, hK⟩ := hFG
  have hIff_2 : ∀ y : ℂ, y ∈ K → y ∈ K₀ := fun y hy => by
    rw [← hK] at hy; exact (IntermediateField.mem_restrictScalars ℚ).1 hy
  have hG : ∀ S : Finset (Fin n), ∃ G : MvPolynomial (Fin n) ℂ, S.card = UnlikelyIntersections.trdegMvPolynomial q + 1 →
      G ∈ q ∧ G ≠ 0 ∧ G.totalDegree ≤ e ∧ G.vars ⊆ S ∧ ∀ m, G.coeff m ∈ (K : Set ℂ) := fun S => by
    by_cases hS : S.card = UnlikelyIntersections.trdegMvPolynomial q + 1
    · obtain ⟨G, h1, h2, h3, h4, h5⟩ := hDS S hS
      exact ⟨G, fun _ => ⟨h1, h2, h3, h4, h5⟩⟩
    · exact ⟨0, fun h => absurd h hS⟩
  choose SubringMvPolynomialCondition hGf using hG
  obtain ⟨valuationLtIsAlgebraic, hgs⟩ : q.FG := IsNoetherian.noetherian q
  let CsImpl : Finset ℂ := (valuationLtIsAlgebraic.biUnion fun g => g.coeffs) ∪
    ((Finset.univ : Finset (Finset (Fin n))).biUnion fun S => (SubringMvPolynomialCondition S).coeffs) ∪ Finset.univ.image t
  let subringMvPolynomial : Set ℂ := (algebraicClosure ℚ ℂ : Set ℂ) ∪ (CsImpl : Set ℂ)
  let k1Impl : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ subringMvPolynomial
  have hAddIdentity_10 : subringMvPolynomial.Countable :=
    ((Algebraic.countable ℚ ℂ).mono fun z hz => (mem_algebraicClosure_iff).1 hz).union CsImpl.countable_toSet
  have hk1Impl : Countable k1Impl := by
    have e : (k1Impl : Set ℂ) = (Subfield.closure (Set.range (algebraMap ℚ ℂ) ∪ subringMvPolynomial) : Set ℂ) := by
      show ((k1Impl.toSubfield : Subfield ℂ) : Set ℂ) = _
      rw [IntermediateField.adjoin_toSubfield]
    have h1 := Subfield.cardinalMk_closure_le_max (Set.range (algebraMap ℚ ℂ) ∪ subringMvPolynomial)
    have h2 : Cardinal.mk ↥(Set.range (algebraMap ℚ ℂ) ∪ subringMvPolynomial) ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.2 ((Set.countable_range _).union hAddIdentity_10)
    have h3 : ((k1Impl : Set ℂ)).Countable := by
      rw [e]
      exact Cardinal.le_aleph0_iff_set_countable.1 (h1.trans (max_le h2 le_rfl))
    exact h3.to_subtype
  have hCardEqCardLeUniv : ∀ z ∈ subringMvPolynomial, z ∈ k1Impl := fun z hz => IntermediateField.subset_adjoin ℚ subringMvPolynomial hz
  have hFinrankEqBy_2 : ∀ z ∈ CsImpl, z ∈ k1Impl := fun z hz => hCardEqCardLeUniv z (Or.inr (Finset.mem_coe.2 hz))
  have hk : ∀ g ∈ valuationLtIsAlgebraic, g ∈ Set.range (MvPolynomial.map (algebraMap k1Impl ℂ)) := by
    intro g hg
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    exact ⟨⟨c, hFinrankEqBy_2 c (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.2 ⟨g, hg, hc⟩)))⟩, rfl⟩
  have hEBound_2 : ∀ S m, (SubringMvPolynomialCondition S).coeff m ∈ k1Impl := fun S m => by
    by_cases h0 : (SubringMvPolynomialCondition S).coeff m = 0
    · rw [h0]; exact zero_mem _
    · exact hFinrankEqBy_2 _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨S, Finset.mem_univ _, coeff_mem_coeffs m h0⟩)))
  have mulIdentity_19 : ∀ i, t i ∈ k1Impl := fun i =>
    hFinrankEqBy_2 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem t (Finset.mem_univ i)))
  have realInProof_53 : ∀ z, IsCMImpl z → z ∈ k1Impl := fun z hz => hCardEqCardLeUniv z (Or.inl (UnlikelyIntersections.Z.EffectiveCaseTorsionCondition.xMemAlgebraicClosure hz))
  obtain ⟨x, hx, ⟨MonotoneCharZeroCondition, hSC, y, hcard, hind⟩, hrel⟩ := UnlikelyIntersections.Z.CoeImPosOneCoeTheory.mvPolynomialIdentity_10
    UnlikelyIntersections.Z.InfiniteIffLeERkIffTheory.faithfulSMulFaithfulSMulIffAlgebra UnlikelyIntersections.Z.InfiniteIffLeERkIffTheory.isAlgebraicAdjoin_13 k1Impl hk1Impl q hq valuationLtIsAlgebraic hgs hk
  have hInjectiveIdentity_12 : Function.Injective y := Function.Injective.of_comp (f := x) hind.injective
  haveI : Fintype MonotoneCharZeroCondition := Fintype.ofFinite MonotoneCharZeroCondition
  let eSImpl : MonotoneCharZeroCondition ≃ Fin (Fintype.card MonotoneCharZeroCondition) := Fintype.equivFin MonotoneCharZeroCondition
  let u : Fin (Fintype.card MonotoneCharZeroCondition) → ℂ := fun j => x (y (eSImpl.symm j))
  let t2 : Fin (Fintype.card MonotoneCharZeroCondition + r) → ℂ := fun j => Sum.elim u t (finSumFinEquiv.symm j)
  have hu : AlgebraicIndependent k1Impl u := hind.comp eSImpl.symm eSImpl.symm.injective
  have ht2Impl : AlgebraicIndependent ℚ t2 :=
    (ht.sumElim_of_tower (S := k1Impl) (fun z ⟨i, hi⟩ => ⟨⟨t i, mulIdentity_19 i⟩, hi⟩) hu).comp _
      finSumFinEquiv.symm.injective
  let E : IntermediateField ℚ ℂ := JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8 t2
  have hmemE : ∀ j, t2 j ∈ E := fun j => IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩
  have hxE : ∀ s, x (y s) ∈ E := fun s => by
    have := hmemE (finSumFinEquiv (Sum.inl (eSImpl s)))
    simpa [t2, u] using this
  have hEMembership_3 : ∀ i, t i ∈ E := fun i => by
    have := hmemE (finSumFinEquiv (Sum.inr i))
    simpa [t2] using this
  have hFE : JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8 t ≤ E :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact hEMembership_3 i)
  obtain ⟨K0, hMemRestrictScalars_4, hLogIdentity_165, hMemRestrictScalars⟩ := intermediateFieldEqAlgebraMap hFE K₀
  have hAlgebraMapMemIdentity_4 : ∀ z ∈ E, z ∈ K0 := fun z hz => K0.algebraMap_mem ⟨z, hz⟩
  have hPolynomialEqBy_7 : ∀ a ∈ K0, ∀ j, (Polynomial.X - Polynomial.C a).coeff j ∈ K0 := by
    intro a ha j
    rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
    refine sub_mem ?_ ?_ <;> split_ifs <;> first | exact one_mem K0 | exact zero_mem K0 | exact ha
  have halg : ∀ l, IsAlgebraic E (x l) ∧ (minpoly E (x l)).natDegree ≤ D * e := by
    intro l
    by_cases hl : ∃ s, y s = l
    · obtain ⟨s, rfl⟩ := hl
      obtain ⟨h1, h2⟩ := isAlgebraicLeFinrank_2 K0 (x (y s)) (Polynomial.X - Polynomial.C (x (y s)))
        (Polynomial.X_sub_C_ne_zero _) (hPolynomialEqBy_7 _ (hAlgebraMapMemIdentity_4 _ (hxE s))) (by simp)
      refine ⟨h1, h2.trans ?_⟩
      rw [Polynomial.natDegree_X_sub_C, mul_one]
      exact hLogIdentity_165.trans (hrank.trans (Nat.le_mul_of_pos_right D he))
    · push_neg at hl
      have hLogBound_44 : l ∉ Finset.univ.image y := by simpa using hl
      have hS : (insert l (Finset.univ.image y)).card = UnlikelyIntersections.trdegMvPolynomial q + 1 := by
        rw [Finset.card_insert_of_notMem hLogBound_44, Finset.card_image_of_injective _ hInjectiveIdentity_12,
          Finset.card_univ, ← hcard, Nat.card_eq_fintype_card]
      obtain ⟨hGLeMul_2, hG0Impl, differentiableAtInProof_33, hEqInProof_36, hGK⟩ := hGf _ hS
      obtain ⟨P, hP0, hNatDegreeLeN, hPc, hPe⟩ := toRingHomIdentity k1Impl (K0.restrictScalars ℚ) x y hind l hl _ hG0Impl
        (hEBound_2 _) (fun m => (IntermediateField.mem_restrictScalars ℚ).2 (hMemRestrictScalars _ (hIff_2 _ (hGK m))))
        (fun j hj => by
          rcases Finset.mem_insert.1 (hEqInProof_36 hj) with h | h
          · exact Or.inl h
          · obtain ⟨s, -, hs⟩ := Finset.mem_image.1 h
            exact Or.inr ⟨s, hs⟩)
        (fun s => (IntermediateField.mem_restrictScalars ℚ).2 (hAlgebraMapMemIdentity_4 _ (hxE s)))
      have hz : P.eval (x l) = 0 := hPe.trans (hx _ hGLeMul_2)
      obtain ⟨h1, h2⟩ := isAlgebraicLeFinrank_2 K0 (x l) P hP0
        (fun j => (IntermediateField.mem_restrictScalars ℚ).1 (hPc j)) hz
      exact ⟨h1, h2.trans (Nat.mul_le_mul (hLogIdentity_165.trans hrank) (hNatDegreeLeN.trans differentiableAtInProof_33))⟩
  have hL := memRestrictScalars (A : ℝ) B (by exact_mod_cast hA) hU (Fintype.card MonotoneCharZeroCondition + r) t2 ht2Impl (D * e)
  have key : (((2 * A * D * e) ^ zilberPinkHeightsIdentity B : ℕ) : ℝ) = (2 * (A : ℝ) * ((D * e : ℕ) : ℝ)) ^ zilberPinkHeightsIdentity B := by
    push_cast; ring
  refine ⟨fun i c hc hallImpl => ?_, fun i k N ⟨z, hz, hznImpl⟩ hIdealIdentity_41 => ?_⟩
  · have hxi : x i = c := hallImpl x hx
    have h := (hL.2 (x i) (halg i).1 (halg i).2 (by rw [hxi]; exact hc)).1
    rw [hxi, ← key] at h
    exact h
  · have hM : DiscriminantCondition N (x i) (x k) := hIdealIdentity_41 x hx
    have hnc : ¬ IsCMImpl (x i) := by
      intro hcmImpl
      have hmem := realInProof_53 _ hcmImpl
      have h0 : aeval x (X i - C (⟨x i, hmem⟩ : k1Impl) : MvPolynomial (Fin n) k1Impl) = 0 := by simp
      have h1 := hz _ (hrel _ h0)
      have h2 : z i = x i := by simpa [sub_eq_zero] using h1
      exact hznImpl (h2 ▸ hcmImpl)
    have h := hL.1 (x i) (x k) N (halg i).1 (halg k).1 (halg i).2 (halg k).2 hnc hM
    rw [← key] at h
    exact_mod_cast h

end

end ModularOptimalSubvarieties.LeAleph0IffSetCountableHginjTheory

namespace ModularOptimalSubvarieties

theorem memRestrictScalarsMap : ModularRelationBounds.AlgebraicIndependentIsAlgebraic_2 → IntermediateFieldIdealCondition := ModularOptimalSubvarieties.LeAleph0IffSetCountableHginjTheory.hrankIntermediateField_2

end ModularOptimalSubvarieties
