import Mathlib
import P.EllipticTranscendence.UnlikelyIntersections.ElimInlMap
import P.EllipticTranscendence.UnlikelyIntersections.AwayLeadingCoeff
import P.EllipticTranscendence.UnlikelyIntersections.MemRestrictScalarsMap
import P.EllipticTranscendence.UnlikelyIntersections.ValuationBound
import P.EllipticTranscendence.PeriodLattices.ToFunConst

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularOptimalSubvarieties.G

open JInvariantUnlikelyIntersections UnlikelyIntersections ModularRelationBounds MvPolynomial
open UnlikelyIntersections.Z (OfFunCondition_3 DepTauCardDepData mvPolynomialInProof_169)
open DimFinrankCondition_2 (aevalLeMul)

theorem countableLeD {D : ℕ} {K : IntermediateField ℚ ℂ} (h : IntermediateFieldAdjoinCondition D K) : Countable K ∧ 1 ≤ D := by
  obtain ⟨r, t, K₀, -, hf, hD, rfl⟩ := h
  have : Countable (JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8 t) := R.countableIntermediateField (Set.countable_range t)
  have h1 : Countable K₀ := (Module.finBasis (JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8 t) K₀).equivFun.injective.countable
  exact ⟨h1, le_trans Module.finrank_pos hD⟩

theorem monotoneInProof_8 {m n : ℕ} (h : m ≤ n) : ex m ≤ ex n := succPowLePowRightLe 3 (by omega)
theorem valuePos_29 (n : ℕ) : 1 ≤ ex n := le_trans (by omega) (xBound 3 (n + 8))
theorem powEqI {m n a b : ℕ} (h : m ≤ n) (h' : a ≤ b) : ex m ^ a ≤ ex n ^ b :=
  (Nat.pow_le_pow_left (monotoneInProof_8 h) _).trans (Nat.pow_le_pow_right (valuePos_29 n) h')

variable {A B D n δ v : ℕ} {ν : ℕ → ℕ}

theorem frameInProof_33 (h : OrderReductionHypotheses A B ν n) {a b : ℕ} (hab : a ≤ b) :
    (4 * A * D * ν a) ^ (2 * zilberPinkHeightsIdentity B) ≤ (4 * A * D * ν b) ^ (2 * zilberPinkHeightsIdentity B) :=
  Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (h.mono hab)) _

theorem aLePow_17 (h : OrderReductionHypotheses A B ν n) (hD : 1 ≤ D) (a : ℕ) : a ≤ (4 * A * D * ν a) ^ (2 * zilberPinkHeightsIdentity B) := by
  have h1 : 2 * zilberPinkHeightsIdentity B ≠ 0 := by unfold zilberPinkHeightsIdentity; positivity
  have h2 : 0 < 4 * A * D := Nat.mul_pos (Nat.mul_pos (by norm_num) h.one) hD
  exact ((h.le a).trans (Nat.le_mul_of_pos_left _ h2)).trans (Nat.le_self_pow h1 _)

theorem orderReductionHypotheses_5 (h : OrderReductionHypotheses A B ν n) {m : ℕ} (hm : m ≤ n) : OrderReductionHypotheses A B ν m :=
  ⟨h.one, h.abc, h.mono, h.le, fun k hk => h.finrankEqSubmodule k (hk.trans hm)⟩

theorem memRestrictTotalDegree_3 {m X Y : ℕ} {e : Fin m → Fin n} (he : Function.Injective e) {x : Fin n → ℂ} (h : IsNeronIsProperCondition X (x ∘ e))
    (hX : X ≤ Y) : IsNeronIsProperCondition Y x := by
  obtain ⟨i, k, N, hN, h1, h2⟩ := h
  exact ⟨e i, e k, N, hN.trans hX, h1, fun h' => h2 (he h')⟩

theorem vBound_2 {K : IntermediateField ℚ ℂ} {y : Fin n → ℂ} (h : mvPolynomialInProof_2 K δ v y) : aevalLeMul K y ≤ v := by
  by_contra hc
  obtain ⟨I, hI, hi, -⟩ := R.valuationEqOne_4 (k := K) y
  obtain ⟨S, hS, hc⟩ := Finset.exists_subset_card_eq (s := I) (n := v + 1) (by omega)
  obtain ⟨G, g1, -, continuousLinearMapInProof, subgroupInProof_2⟩ := h S hc
  exact g1 (R.valueEqZero_113 hi (fun i h => hS (continuousLinearMapInProof i h)) subgroupInProof_2)

theorem aevalEqZero_23 (phi : MvPolynomialAevalCondition_5) {K : IntermediateField ℚ ℂ} {ξ x : Fin n → ℂ}
    (h : ∀ G : MvPolynomial (Fin n) K, aeval ξ G = 0 → aeval x G = 0) {N : ℕ} {i a : Fin n}
    (hN : DiscriminantCondition N (ξ i) (ξ a)) : DiscriminantCondition N (x i) (x a) := by
  have h1 : 1 ≤ N := by
    obtain ⟨τ, τ', e, -⟩ := hN
    refine Nat.pos_of_ne_zero fun h0 => τ'.ne_zero ?_
    rw [e, h0, Nat.cast_zero, zero_mul]
  obtain ⟨Φ, -, hΦ⟩ := phi N h1
  have e : ∀ y : Fin n → ℂ, aeval y (rename ![i, a] (map (algebraMap ℚ K) Φ)) = aeval ![y i, y a] Φ := fun y => by
    rw [aeval_rename, aeval_map_algebraMap, show y ∘ ![i, a] = ![y i, y a] from funext fun j => by fin_cases j <;> rfl]
  exact (hΦ _ _).1 ((e x).symm.trans (h _ ((e ξ).trans ((hΦ _ _).2 hN))))

theorem existsEquivFinAlgebraicIndependent {K : IntermediateField ℚ ℂ} (h : IntermediateFieldAdjoinCondition D K) {ι : Type} [Fintype ι] {u : ι → ℂ}
    (hu : AlgebraicIndependent K u) : ∃ K', IntermediateFieldAdjoinCondition D K' ∧ K ≤ K' ∧ ∀ i, u i ∈ K' := by
  obtain ⟨r, t, K₀, ht, hf, hD, rfl⟩ := h
  let e := Fintype.equivFin (ι ⊕ Fin r)
  have h1 : AlgebraicIndependent ℚ (Sum.elim u t) := ht.sumElim_of_tower (S := K₀.restrictScalars ℚ) (by
    rintro _ ⟨j, rfl⟩
    exact ⟨⟨t j, K₀.algebraMap_mem ⟨t j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩⟩, rfl⟩) hu
  have hm : ∀ s, Sum.elim u t s ∈ JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8 (Sum.elim u t ∘ e.symm) := fun s =>
    IntermediateField.subset_adjoin _ _ ⟨e s, by simp⟩
  obtain ⟨K0, a, b, c⟩ := LeAleph0IffSetCountableHginjTheory.intermediateFieldEqAlgebraMap (F := JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8 t) (E := JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8 (Sum.elim u t ∘ e.symm))
    (IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨j, rfl⟩; exact hm (.inr j))) K₀
  exact ⟨K0.restrictScalars ℚ, ⟨_, _, K0, h1.comp _ e.symm.injective, a, b.trans hD, rfl⟩, c,
    fun i => K0.algebraMap_mem ⟨_, hm (.inl i)⟩⟩

theorem mvPolynomialInProof_869 {K K' : IntermediateField ℚ ℂ} (hK : K ≤ K') {x : Fin n → ℂ} {I : Finset (Fin n)}
    (hI : AlgebraicIndependent K fun i : I => x i) (hm : ∀ i : I, x i ∈ K') (h : mvPolynomialInProof_2 K δ (v + I.card) x) (hδ : 1 ≤ δ) :
    mvPolynomialInProof_2 K' δ v x := by
  intro S hS
  by_cases hd : Disjoint S I
  swap
  · obtain ⟨i, h1, h2⟩ := Finset.not_disjoint_iff.1 hd
    refine ⟨X i - C ⟨x i, hm ⟨i, h2⟩⟩, fun h0 => ?_, (totalDegree_sub_C_le _ _).trans ((totalDegree_X i).le.trans hδ),
      fun j hj => ?_, by simp⟩
    · have := congrArg (aeval (fun _ => x i + 1) : MvPolynomial (Fin n) K' →ₐ[K'] ℂ) h0
      simp at this
    · have := vars_sub_subset _ hj
      simp only [vars_X, vars_C, Finset.union_empty, Finset.mem_singleton] at this
      exact this ▸ h1
  obtain ⟨G, g1, g2, continuousLinearMapInProof, subgroupInProof_2⟩ := h (S ∪ I) (by rw [Finset.card_union_of_disjoint hd]; omega)
  letI : Algebra K K' := (IntermediateField.inclusion hK).toAlgebra
  haveI : IsScalarTower K K' ℂ := .of_algebraMap_eq fun _ => rfl
  have h1 : AlgebraicIndependent K fun i : I => (⟨x i, hm i⟩ : K') :=
    AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom K K' ℂ) hI
  let g : Fin n → Fin n ⊕ I := fun i => if h : i ∈ I then .inr ⟨i, h⟩ else .inl i
  have hg : Function.Injective g := Function.LeftInverse.injective (g := Sum.elim id Subtype.val) fun i => by
    simp only [g]; split_ifs <;> rfl
  have h2 := (h1.sumElim_comp (algebraicIndependent_X (Fin n) K')).comp g hg
  generalize hf : Sum.elim X (algebraMap K' (MvPolynomial (Fin n) K') ∘ fun i : I => (⟨x i, hm i⟩ : K')) ∘ g = f at h2
  have f1 : ∀ i (h : i ∈ I), f i = C ⟨x i, hm ⟨i, h⟩⟩ := fun i h => by rw [← hf]; simp [g, h]
  have f2 : ∀ i, i ∉ I → f i = X i := fun i h => by rw [← hf]; simp [g, h]
  have e : bind₁ f (map (algebraMap K K') G) = aeval f G := by rw [← aeval_eq_bind₁, aeval_map_algebraMap]
  refine ⟨aeval f G, fun h0 => g1 (h2.eq_zero_of_aeval_eq_zero G h0), ?_, fun j hj => ?_, ?_⟩
  · refine (mem_restrictTotalDegree _ _ _).1 (R.aevalMembership_8 (fun e => (restrictTotalDegree (Fin n) K' e).restrictScalars K)
      ((mem_restrictTotalDegree _ _ _).2 totalDegree_one.le)
      ((mem_restrictTotalDegree _ _ _).2 (totalDegree_one.le.trans zero_le_one))
      (fun a b p q hp hq => (mem_restrictTotalDegree _ _ _).2 ((totalDegree_mul p q).trans
        (add_le_add ((mem_restrictTotalDegree _ _ _).1 hp) ((mem_restrictTotalDegree _ _ _).1 hq))))
      f (fun i => (mem_restrictTotalDegree _ _ _).2 ?_) g2)
    by_cases hi : i ∈ I
    · rw [f1 i hi, totalDegree_C]; exact zero_le_one
    · rw [f2 i hi, totalDegree_X]
  · rw [← e] at hj
    obtain ⟨i, hi, hj⟩ := mem_vars_bind₁ _ _ hj
    by_cases hi' : i ∈ I
    · rw [f1 i hi', vars_C] at hj; simp at hj
    · rw [f2 i hi', vars_X, Finset.mem_singleton] at hj
      exact hj ▸ (Finset.mem_union.1 (continuousLinearMapInProof i (vars_map _ _ hi))).resolve_right hi'
  · rw [← e, aeval_bind₁, aeval_map_algebraMap, ← subgroupInProof_2]
    congr 2
    funext i
    by_cases hi : i ∈ I
    · rw [f1 i hi, aeval_C]; rfl
    · rw [f2 i hi, aeval_X]

end ModularOptimalSubvarieties.G

namespace ModularOptimalSubvarieties

open JInvariantUnlikelyIntersections UnlikelyIntersections ModularRelationBounds MvPolynomial G UnlikelyIntersections.Z.EffectiveCaseTorsionCondition
open UnlikelyIntersections.Z (OfFunCondition_3 DepTauCardDepData mvPolynomialInProof_169)
open DimFinrankCondition_2 (aevalLeMul)

theorem coreInProof_78 : Core True → Core False := by
  intro h A B ν n δ D r v K x hy hK hδ _ hs hr hlt
  obtain ⟨I, hc, hI, ha⟩ := R.valuationEqOne_4 (k := K) x
  obtain ⟨K', h1, h2, h3⟩ := existsEquivFinAlgebraicIndependent hK hI
  obtain ⟨w, rfl⟩ : ∃ w, v = w + I.card := ⟨v - I.card, by have := vBound_2 hs; omega⟩
  refine h A B ν n δ D r w K' x hy h1 hδ (fun _ i => isAlgebraicInProof_26 _ K' (fun z hz => ?_) (ha i))
    (mvPolynomialInProof_869 h2 hI h3 hs (by omega)) hr (by omega)
  exact (IntermediateField.adjoin_le_iff (T := IntermediateField.extendScalars h2)).2
    (by rintro _ ⟨j, rfl⟩; exact h3 j) hz

theorem coreInProof_69 : Core False → IdealMvPolynomialCondition_5 := by
  intro h A B ν n δ D K p q hy hK hδ hp hq hpq hd hlt
  have hMemRestrictTotalDegree_2 := UnlikelyIntersections.Z.CoeImPosOneCoeTheory.fractionRing_2
  have hMemRestrictTotalDegree := UnlikelyIntersections.Z.CoeImPosOneCoeTheory.fractionRing
  obtain ⟨T', hT⟩ := existsUnivInrSInfMem p
  obtain ⟨x, hx, hr, hg⟩ := hMemRestrictTotalDegree_2 n q hq K (countableLeD hK).1
  obtain ⟨b1Impl, b2Impl⟩ := hMemRestrictTotalDegree n q hq x hx hg
  have hxp := degreeBoundInProof_2 hpq hx
  let e : Fin T'.card → Fin n := fun a => T'.equivFin.symm a
  have he : Function.Injective e := Subtype.val_injective.comp T'.equivFin.symm.injective
  have hm : T'.card ≤ n := by simpa using T'.card_le_univ
  have hspImpl : CardIsCMCondition (mvPolynomialAeval_3 q) (sInf {r | CardIsCMCondition (mvPolynomialAeval_3 q) r}) := Nat.sInf_mem (s := {r | CardIsCMCondition (mvPolynomialAeval_3 q) r}) ⟨n, univInr_2 _⟩
  have htd : trdegMvPolynomial q ≤ aevalLeMul K (mulIdentity_44 T' x) := by
    have := hr.trans (rangeBound_32 UnlikelyIntersections.S.ERkEqToENatCRankEqTheory.algebraicIndependentMatroid UnlikelyIntersections.Z.InfiniteIffLeERkIffTheory.eqZeroOrPosAbsurd_4 hT.1 hxp K)
    rw [← DimFinrankCondition_2.subIff.rangeIdentity_34] at this
    exact_mod_cast this
  have hst : mvPolynomialInProof_2 K δ (trdegMvPolynomial p) (mulIdentity_44 T' x) := fun S hS => by
    obtain ⟨G, g0Impl, g1, g2, continuousLinearMapInProof, subgroupInProof_2⟩ := hd (S.image e) (by rw [Finset.card_image_of_injective _ he, hS])
    obtain ⟨G', rfl⟩ := LeAleph0IffSetCountableHginjTheory.mvPolynomialEqF K subgroupInProof_2
    refine (R.imageIff he (y := x)).1 ⟨G', fun h0 => g1 (by rw [h0, map_zero]), ?_,
      fun i hi => continuousLinearMapInProof (by rwa [vars_map_of_injective _ (algebraMap K ℂ).injective]),
      (aeval_map_algebraMap ℂ x G').symm.trans (hxp _ g0Impl)⟩
    rwa [totalDegree, support_map_of_injective _ (algebraMap K ℂ).injective] at g2
  obtain ⟨i, k, N, hN, hR⟩ := h A B ν _ δ D _ (trdegMvPolynomial p) K (mulIdentity_44 T' x) (orderReductionHypotheses_5 hy hm) hK hδ False.elim hst
    (mulIdentity_612 hT.1 hxp ((b2Impl _).1 hspImpl)) (by unfold polynomialMvPolynomial_2 at hlt; rw [← hT.2] at hlt; omega)
  exact ⟨e i, e k, N, hN.trans (frameInProof_33 hy (Nat.pow_le_pow_right (by omega) (powEqI hm (by omega)))), b1Impl N _ _ hR.1,
    fun hallImpl => cardCardIffMem hMemRestrictTotalDegree_2 hMemRestrictTotalDegree p hp T' hT (e i) (T'.equivFin.symm i).2 (e k) (T'.equivFin.symm k).2 N
      fun y hy => ⟨hallImpl y hy, fun h' => hR.2 (he h')⟩⟩

theorem coreInProof_81 : ModelClosedConditionCondition_2 → IntermediateFieldSubgroupCondition → IntermediateFieldDisjointCondition → MvPolynomialAevalCondition_5 → Core True := by
  intro k2Impl acc wz phi A B ν n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro δ D r v K x hy hK hδ ha hs hr hlt
  classical
  have ha := ha trivial
  have h0 : aevalLeMul K x ≤ 0 := SubmoduleDimCondition.submoduleSubmodule_2.cardBound_32 x (Empty.elim) fun i => SubmoduleDimCondition.submoduleSubmodule_2.intermediateFieldIffIsAlgebraic.2 ((ha i).tower_top _)
  have e1 : ex n ≤ ex n ^ (n + 1) := Nat.le_self_pow (by omega) _
  have e2 : δ ≤ δ ^ ex n := Nat.le_self_pow (by have := valuePos_29 n; omega) _
  have e3Impl : δ ^ ex n ≤ δ ^ ex n ^ (n + 1) := Nat.pow_le_pow_right (by omega) e1
  unfold mvPolynomialInProof_2 subalgebraInProof_9 at hs
  choose! SubringMvPolynomialCondition g1 g2 continuousLinearMapInProof subgroupInProof_2 using hs
  let subgroupInProof_8 := (Finset.univ.filter fun S : Finset (Fin n) => S.card = v + 1).image SubringMvPolynomialCondition
  rcases k2Impl A B ν n δ D r K x subgroupInProof_8 hy hK hδ ha hr (by omega) (fun G hG => by
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hG
    exact ⟨g2 S (Finset.mem_filter.1 hS).2, subgroupInProof_2 S (Finset.mem_filter.1 hS).2⟩) with
    ht | ⟨σ, T, subgroupEquiv_3, a, p, hT, hsh, hp, hacc, hj⟩
  · exact memRestrictTotalDegree_3 Function.injective_id ht (frameInProof_33 hy (e2.trans e3Impl))
  obtain ⟨k, x', J, T1, I, hk, pos, hc, hG, hspImpl⟩ := acc n K subgroupInProof_8 T subgroupEquiv_3 a p (countableLeD hK).1 hp hsh.2.1
    (fun i hi => (hsh.2.2.2 i hi).1) hacc
  obtain ⟨ξ, ⟨d1, d2, d3⟩, hl, hw⟩ := wz n δ K k x' J T1 I hk pos hδ
  have sp : ∀ G : MvPolynomial (Fin n) K, aeval ξ G = 0 → aeval x G = 0 := fun G h => by
    have := hspImpl G (d1 G h)
    rw [hj, ← comp_aeval_apply] at this
    exact (map_eq_zero σ).1 this
  have hvImpl : aevalLeMul K ξ ≤ v := vBound_2 (δ := δ) fun S hS => ⟨SubringMvPolynomialCondition S, g1 S hS, g2 S hS, continuousLinearMapInProof S hS,
    d2 _ (g2 S hS) (hG _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hS⟩)))⟩
  by_cases hc' : ∃ i, i ∉ J ∧ ∃ b, i ≠ b ∧ ∃ N, DiscriminantCondition N (ξ i) (ξ b)
  · obtain ⟨i, hi, b, hNeInProof, N, hN⟩ := hc'
    exact ⟨i, b, N, ((hl i b N hi hN).trans e3Impl).trans (aLePow_17 hy (countableLeD hK).2 _), aevalEqZero_23 phi sp hN,
      fun h => absurd h hNeInProof⟩
  have h1 := hw Jᶜ disjoint_compl_left fun i hi b _ hNeInProof N hN => hc' ⟨i, Finset.mem_compl.1 hi, b, hNeInProof, N, hN⟩
  rw [Finset.card_compl, Fintype.card_fin] at h1
  have hJImpl : J.card < n := by
    obtain ⟨i, hi⟩ := pos.ne
    simpa using Finset.card_lt_univ_of_notMem (s := J) fun h => pos.ind.transcendental ⟨i, hi⟩ ((pos.mem i).1 h)
  let e : Fin J.card → Fin n := fun s => J.equivFin.symm s
  have he : Function.Injective e := Subtype.val_injective.comp J.equivFin.symm.injective
  have hej : ∀ s, e s ∈ J := fun s => (J.equivFin.symm s).2
  refine memRestrictTotalDegree_3 he (ih J.card hJImpl (δ ^ ex n) D ((J \ subgroupEquiv_3).image a).card (aevalLeMul K fun i : J => ξ i) K (x ∘ e)
    (orderReductionHypotheses_5 hy hJImpl.le) hK (hδ.trans e2) (fun _ i => ha _) (fun S hS => ?_) ?_ (by omega)) (frameInProof_33 hy ?_)
  · rcases d3 (S.image e) with hi | ⟨G, u1, primrecGtUnpair, wittVector, u4⟩
    · have := SubmoduleDimCondition.submoduleSubmodule_2.cardBound_31 (fun i : J => ξ i) (fun s : S.image e => ⟨s, by
        obtain ⟨s', -, h⟩ := Finset.mem_image.1 s.2
        exact h ▸ hej s'⟩) hi
      rw [Fintype.card_coe, Finset.card_image_of_injective _ he] at this
      omega
    · exact (R.imageIff he).1 ⟨G, u1, primrecGtUnpair, wittVector, sp G u4⟩
  · have : Nonempty (Fin J.card) := ⟨⟨0, by omega⟩⟩
    have hc : ∀ b ∈ (J \ subgroupEquiv_3).image a, ∃ s : Fin J.card, e s ∉ subgroupEquiv_3 ∧ a (e s) = b := fun b hb => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hb
      have : e (J.equivFin ⟨i, (Finset.mem_sdiff.1 hi).1⟩) = i := by simp [e]
      exact ⟨_, this.symm ▸ (Finset.mem_sdiff.1 hi).2, congrArg a this⟩
    choose! c c1 c2 using hc
    refine (cardIff_6 _ _).2 ⟨((J \ subgroupEquiv_3).image a).image c, Finset.card_image_le, fun i => ?_⟩
    by_cases hi : e i ∈ subgroupEquiv_3
    · exact Or.inl ((hsh.1 _).1 hi)
    have hb : a (e i) ∈ (J \ subgroupEquiv_3).image a := Finset.mem_image_of_mem _ (Finset.mem_sdiff.2 ⟨hej i, hi⟩)
    obtain ⟨submoduleMatrix, n1⟩ := (hsh.2.2.2 _ (c1 _ hb)).2.2
    obtain ⟨N2, n2Impl⟩ := (hsh.2.2.2 _ hi).2.2
    rw [c2 _ hb] at n1
    exact Or.inr ⟨_, Finset.mem_image_of_mem _ hb, existsHyNPos (JInvariantUnlikelyIntersections.J.hyNPos_2 _ _ _ n1) n2Impl⟩
  · rw [← pow_mul, pow_succ' (ex n)]
    exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (powEqI hJImpl.le hJImpl))

end ModularOptimalSubvarieties
