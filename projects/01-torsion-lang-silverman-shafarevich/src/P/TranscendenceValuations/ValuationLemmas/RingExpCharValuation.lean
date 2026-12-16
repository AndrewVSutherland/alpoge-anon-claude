import P.TranscendenceValuations.ValuationLemmas.EvalIdentity
import P.TranscendenceValuations.ValuationLemmas.Coord

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuationHeightToolkit.DerivationMvPowerSeriesCondition
open MvPolynomial IntermediateField ValuationLemmas
noncomputable section
variable {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω] {O V : ValuationSubring Ω} {E : IntermediateField k Ω} {m : ℕ}

abbrev degreeOfEqMinpoly (E : IntermediateField k Ω) (O : ValuationSubring Ω) (w : ι → Ω) : Subalgebra k Ω :=
  Algebra.adjoin k (((E : Set Ω) ∩ O) ∪ Set.range w)

theorem valuationIff_47 {a : Ω} : V.valuation a < 1 ↔ a = 0 ∨ a⁻¹ ∉ V :=
  V.mem_nonunits_iff.symm.trans V.mem_nonunits_iff_or
theorem valuationEqOne {a : Ω} (h : a ∈ V) (h' : ¬ V.valuation a < 1) : V.valuation a = 1 :=
  le_antisymm ((V.valuation_le_one_iff a).2 h) (not_lt.1 h')
theorem valuationLtOne_17 {a b : Ω} (h : V.valuation a < 1) (h' : b ∈ V) : V.valuation (a * b) < 1 := by
  rw [map_mul]; exact (mul_le_of_le_one_right' ((V.valuation_le_one_iff b).2 h')).trans_lt h
theorem aevalMemO_15 {t : ι → Ω} (hO : Over k O) (ht : ∀ i, t i ∈ O) (P : MvPolynomial ι k) : aeval t P ∈ O :=
  uMemO hO ht (isIntegralAeval t P)
theorem valuationEqOne_130 {x : ι → Ω} {D : Ideal (MvPolynomial ι k)} (h : OverValuationCondition O x D) {g} (hg : g ∉ D) :
    O.valuation (aeval x g) = 1 := valuationEqOne (aevalMemO_15 h.1 h.2.1 g) fun e => hg ((h.2.2 g).2 e)
theorem valuationLtOne_112 {x : ι → Ω} (hx : ∀ i, x i ∈ O) {P : MvPolynomial ι Ω} (h : ∀ α, O.valuation (P.coeff α) < 1) :
    O.valuation (eval x P) < 1 := by
  rw [eval_eq]
  exact O.valuation.map_sum_lt one_ne_zero fun α _ => valuationLtOne_17 (h α) (prod_mem fun i _ => pow_mem (hx i) _)
theorem valuationLtOne_84 {w : ι → Ω} : MvPolynomialCoeffCondition_4 V E w ↔ ∀ Q : MvPolynomial ι Ω, subringMvPolynomial_2 Q E → subringMvPolynomial_2 Q V →
    V.valuation (eval w Q) < 1 → ∀ α, V.valuation (Q.coeff α) < 1 := by
  constructor
  · intro h Q h1 h2 h3 α
    obtain ⟨Q, rfl⟩ := mvPolynomialIff_2.1 h1
    rw [coeff_map]
    exact h Q (fun α => by have := h2 α; rwa [coeff_map] at this) (by rwa [evalEqAeval] at h3) α
  · intro h Q h1 h2 α
    have := h _ (mvPolynomialIff_2.2 ⟨Q, rfl⟩) (fun α => by rw [coeff_map]; exact h1 α) (by rwa [evalEqAeval]) α
    rwa [coeff_map] at this
theorem isLocalRingIffValuation_3 (a : V) : IsLocalRing.residue V a = 0 ↔ V.valuation a < 1 :=
  (IsLocalRing.residue_eq_zero_iff a).trans (V.valuation_lt_one_iff a)
def evalEqZero_2 (E : IntermediateField k Ω) (O : ValuationSubring Ω) : O.comap (algebraMap E Ω) →+* Ω :=
  (algebraMap E Ω).comp (O.comap (algebraMap E Ω)).subtype
theorem evalIff_67 (hO : Over k O) {w : ι → Ω} {a : Ω} : a ∈ degreeOfEqMinpoly E O w ↔ ∃ P, eval₂Hom (evalEqZero_2 E O) w P = a := by
  constructor
  · intro h
    induction h using Algebra.adjoin_induction with
    | mem a h =>
      rcases h with h | ⟨i, rfl⟩
      · exact ⟨C ⟨⟨a, h.1⟩, h.2⟩, eval₂Hom_C _ _ _⟩
      · exact ⟨X i, eval₂Hom_X' _ _ _⟩
    | algebraMap c => exact ⟨C ⟨algebraMap k E c, hO c⟩, eval₂Hom_C _ _ _⟩
    | add a b _ _ h1 h2 => obtain ⟨P, rfl⟩ := h1; obtain ⟨Q, rfl⟩ := h2; exact ⟨P + Q, map_add _ _ _⟩
    | mul a b _ _ h1 h2 => obtain ⟨P, rfl⟩ := h1; obtain ⟨Q, rfl⟩ := h2; exact ⟨P * Q, map_mul _ _ _⟩
  · rintro ⟨P, rfl⟩
    induction P using MvPolynomial.induction_on with
    | C a => rw [eval₂Hom_C]; exact Algebra.subset_adjoin (Or.inl ⟨a.1.2, a.2⟩)
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p n hp => rw [map_mul, eval₂Hom_X']; exact mul_mem hp (Algebra.subset_adjoin (Or.inr ⟨n, rfl⟩))
theorem aevalEqEval_25 (w : ι → Ω) (P) :
    aeval w (MvPolynomial.map (O.comap (algebraMap E Ω)).subtype P) = eval₂Hom (evalEqZero_2 E O) w P := by
  rw [aeval_def, eval₂_map]; rfl
theorem mvPolynomialIff_11 (hO : Over k O) {w : ι → Ω} {a : Ω} :
    a ∈ degreeOfEqMinpoly E O w ↔ ∃ P : MvPolynomial ι E, (∀ α, (P.coeff α : Ω) ∈ O) ∧ a = aeval w P := by
  rw [evalIff_67 hO]
  constructor
  · rintro ⟨P, rfl⟩
    exact ⟨_, fun α => by rw [coeff_map]; exact (P.coeff α).2, (aevalEqEval_25 w P).symm⟩
  · rintro ⟨P, h, rfl⟩
    obtain ⟨P, rfl⟩ := injectiveEqIsPushout (O.comap (algebraMap E Ω)).subtype P fun α => ⟨⟨_, h α⟩, rfl⟩
    exact ⟨P, (aevalEqEval_25 w P).symm⟩
attribute [local instance] MvPolynomial.algebraMvPolynomial in
theorem isIntegrallyClosedMvPolynomial_4 {K : Type} [Field K] (A : ValuationSubring K) : IsIntegrallyClosed (MvPolynomial ι A) := by
  have hi : Function.Injective (algebraMap (MvPolynomial ι A) (MvPolynomial ι K)) :=
    map_injective _ (IsFractionRing.injective A K)
  haveI := (faithfulSMul_iff_algebraMap_injective _ _).2 hi
  haveI : IsIntegrallyClosedIn (MvPolynomial ι A) (MvPolynomial ι K) := isIntegrallyClosedIn_iff.2 ⟨hi, fun {p} hp =>
    injectiveEqIsPushout _ p fun α => IsIntegrallyClosed.isIntegral_iff.1 (MvPolynomial.isIntegral_iff_isIntegral_coeff.1 hp α)⟩
  exact .of_isIntegrallyClosed_of_isIntegrallyClosedIn _ (MvPolynomial ι K)
theorem isIntegrallyClosedInProof_11 (hO : Over k O) {w : Fin m → Ω} (hw : AlgebraicIndependent E w) : IsIntegrallyClosed (degreeOfEqMinpoly E O w) := by
  haveI := isIntegrallyClosedMvPolynomial_4 (ι := Fin m) (O.comap (algebraMap E Ω))
  refine IsIntegrallyClosed.of_equiv (RingEquiv.ofBijective ((eval₂Hom (evalEqZero_2 E O) w).codRestrict (degreeOfEqMinpoly E O w)
    fun P => (evalIff_67 hO).2 ⟨P, rfl⟩) ⟨fun P Q h => ?_, fun a => ?_⟩)
  · refine map_injective (O.comap (algebraMap E Ω)).subtype Subtype.val_injective (hw ?_)
    rw [aevalEqEval_25, aevalEqEval_25]; exact congrArg Subtype.val h
  · obtain ⟨P, hP⟩ := (evalIff_67 hO).1 a.2
    exact ⟨P, Subtype.ext hP⟩
theorem existsValuationSubring_5 (O : ValuationSubring Ω) {w : Fin m → Ω} (hw : AlgebraicIndependent E w) :
    ∃ V : ValuationSubring Ω, (∀ a ∈ E, a ∈ V ↔ a ∈ O) ∧ (∀ a, w a ∈ V) ∧ MvPolynomialCoeffCondition_4 V E w := by
  obtain ⟨V, h1, h2⟩ := comapEqMvPolynomial (O.comap (algebraMap E Ω)) w hw
  refine ⟨V, fun a ha => SetLike.ext_iff.1 h1 ⟨a, ha⟩, fun a => (V.valuation_le_one_iff _).1 ?_, fun P _ h α => ?_⟩
  · have := h2 (X a)
    rw [aeval_X, support_X, Finset.sup_singleton] at this
    simp [this]
  · by_cases hα : α ∈ P.support
    · rw [h2] at h
      exact (Finset.le_sup (f := fun α => V.valuation (algebraMap E Ω (P.coeff α))) hα).trans_lt h
    · rw [notMem_support_iff.1 hα]; simp
theorem valuationIffMaximalIdeal (h : ∀ a ∈ E, a ∈ V ↔ a ∈ O) {a : Ω} (ha : a ∈ E) : V.valuation a < 1 ↔ O.valuation a < 1 := by
  rw [valuationIff_47, valuationIff_47, h _ (inv_mem ha)]
theorem existsBelow [IsAlgClosed Ω] (hO : Over k O) {x : ι → Ω} (hx : ∀ i, x i ∈ O) (ha : Algebra.IsAlgebraic (fderivIdentity_3 k x) Ω)
    (w : Fin m → MvPolynomial ι k) (hw : AlgebraicIndependent E fun a => aeval x (w a))
    (hi : ∀ j, IsIntegral (degreeOfEqMinpoly E O fun a => aeval x (w a)) (x j)) : ∃ V, MvPolynomialAevalCondition_7 E O V x m ∧ BelowInProof k x V O := by
  obtain ⟨V, h1, h2, h3⟩ := existsValuationSubring_5 O hw
  have hV : Over k V := fun a => (h1 _ (E.algebraMap_mem a)).2 (hO a)
  have hw' : ∀ a, aeval x (w a) ∈ O := fun a => aevalMemO_15 hO hx _
  have hn := isIntegrallyClosedInProof_11 hO hw
  have hm := fun a => mvPolynomialIff_11 (E := E) hO (w := fun a => aeval x (w a)) (a := a)
  have hE : ∀ a ∈ E, a ∈ O → a ∈ degreeOfEqMinpoly E O fun a => aeval x (w a) := fun a b c => Algebra.subset_adjoin (Or.inl ⟨b, c⟩)
  have hR : ∀ a, aeval x (w a) ∈ degreeOfEqMinpoly E O fun a => aeval x (w a) := fun a => Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)
  have hs : ∀ W : ValuationSubring Ω, (∀ a ∈ E, a ∈ O → a ∈ W) → (∀ a, aeval x (w a) ∈ W) →
      ∀ a ∈ degreeOfEqMinpoly E O fun a => aeval x (w a), a ∈ W := fun W b1Impl b2Impl a ha => by
    obtain ⟨P, hP, rfl⟩ := (hm a).1 ha
    rw [aeval_def, eval₂_eq]
    exact sum_mem fun α _ => mul_mem (b1Impl _ (P.coeff α).2 (hP α)) (prod_mem fun i _ => pow_mem (b2Impl i) _)
  have hVarsSubsetV := hs V (fun a b c => (h1 a b).2 c) h2
  have hAintInProof := hs O (fun _ _ c => c) hw'
  generalize (degreeOfEqMinpoly E O fun a => aeval x (w a)) = R at *
  have e : coeffIffRange k (fun r : R => (r : Ω)) = R := by
    rw [coeffIffRange, show Set.range (fun x : R => (x : Ω)) = R from Subtype.range_coe]; exact Algebra.adjoin_eq R
  have e' : ∀ a : Ω, IsIntegral (coeffIffRange k fun r : R => (r : Ω)) a ↔ IsIntegral R a := fun a => by rw [e]
  have hi' := fun j => (e' _).2 (hi j)
  have ha' := isAlgebraicInProof_29 (isAlgebraicFderivIdentity_2 hi' ha)
  rw [e] at ha'
  obtain ⟨τ, t1, t2⟩ := valuationLtOne R hn ha' hVarsSubsetV hAintInProof fun a h hvImpl => by
    obtain ⟨P, hP, rfl⟩ := (hm a).1 h
    rw [← evalEqAeval]
    refine valuationLtOne_112 hw' fun α => ?_
    rw [coeff_map]
    exact (valuationIffMaximalIdeal h1 (P.coeff α).2).1 (h3 P (fun α => (h1 _ (P.coeff α).2).2 (hP α)) hvImpl α)
  have t3Impl : ∀ a ∈ R, τ.symm a = a := fun a h => τ.symm_apply_eq.2 (t1 a h).symm
  have univPiFinset : ∀ a ∈ E, τ.symm a = a := fun a h => (O.mem_or_inv_mem a).elim (fun c => t3Impl a (hE a h c)) fun c =>
    inv_injective (by rw [← map_inv₀]; exact t3Impl _ (hE _ (inv_mem h) c))
  have ltOfLeOfNeSubAddCancel := fun a h => isIntegralAdjoin_4 (k := k) (y := fun r : R => (r : Ω)) (τ := τ.symm) (fun r => t3Impl _ r.2) (b := a) h
  have powBoundInProof_10 : ∀ a ∈ E, a ∈ V.comap (τ.symm : Ω →+* Ω) ↔ a ∈ V := fun a h => by
    show τ.symm a ∈ V ↔ _
    rw [univPiFinset a h]
  refine ⟨V.comap (τ.symm : Ω →+* Ω), ⟨fun a h => (powBoundInProof_10 a h).trans (h1 a h),
    fun j => uMemO hV (fun r => hVarsSubsetV _ r.2) (ltOfLeOfNeSubAddCancel _ (hi' j)), w, fun P b1Impl b2Impl α => ?_⟩, fun a h hvImpl => ?_⟩
  · have b3Impl := fun α => (powBoundInProof_10 _ (P.coeff α).2).1 (b1Impl α)
    refine (valuationIffMaximalIdeal powBoundInProof_10 (P.coeff α).2).2 (h3 P b3Impl ?_ α)
    rw [← t3Impl _ ((hm _).2 ⟨P, fun α => (h1 _ (P.coeff α).2).1 (b3Impl α), rfl⟩)]
    exact (comapIffValuation_13 _ _ _).1 b2Impl
  · have := t2 _ ((e' _).1 (ltOfLeOfNeSubAddCancel _ (isIntegralInProof_28 hi' h))) ((comapIffValuation_13 _ _ _).1 hvImpl)
    simpa using this
theorem den {x : ι → Ω} (s : Finset Ω) (hs : ∀ a ∈ s, IsAlgebraic (fderivIdentity_3 k x) a) : ∃ g : MvPolynomial ι k, aeval x g ≠ 0 ∧
    ∀ (O : ValuationSubring Ω) (D), OverValuationCondition O x D → g ∉ D → ∀ a ∈ s, a ∈ O ∧ (a ≠ 0 → O.valuation a = 1) := by
  classical
  have H : ∀ a : Ω, IsAlgebraic (fderivIdentity_3 k x) a → ∃ g : MvPolynomial ι k, aeval x g ≠ 0 ∧
      ∀ (O : ValuationSubring Ω) (D), OverValuationCondition O x D → g ∉ D → a ∈ O := fun a ha => by
    obtain ⟨b, h1, h2⟩ := (isAlgebraic_adjoin_iff.1 ha).exists_integral_multiple
    obtain ⟨g, hg⟩ := rangeIffCoeff.1 b.2
    refine ⟨g, fun e => h1 (Subtype.ext (hg.symm.trans e)), fun O D c1 c2 => ?_⟩
    have : O.valuation ((b : Ω) * a) ≤ 1 := (O.valuation_le_one_iff _).2 (uMemO c1.1 c1.2.1 h2)
    rwa [map_mul, ← hg, valuationEqOne_130 c1 c2, one_mul, O.valuation_le_one_iff] at this
  choose! g h1 h2 using H
  refine ⟨∏ a ∈ s, g a * g a⁻¹, ?_, fun O D c1 c2 a ha => ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun a ha => by
      rw [map_mul]; exact mul_ne_zero (h1 a (hs a ha)) (h1 _ (hs a ha).inv)
  · have c3Impl : g a * g a⁻¹ ∉ D := fun h => c2 (D.mem_of_dvd (Finset.dvd_prod_of_mem (fun a => g a * g a⁻¹) ha) h)
    have ofNatCond := h2 a (hs a ha) O D c1 fun h => c3Impl (D.mul_mem_right _ h)
    exact ⟨ofNatCond, fun h0 => valuationEqOne ofNatCond fun h => (valuationIff_47.1 h).elim h0 fun h =>
      h (h2 _ (hs a ha).inv O D c1 fun h => c3Impl (D.mul_mem_left _ h))⟩
theorem gNotMemIsIntegral [Infinite k] [Fintype ι] {x : ι → Ω} (ha : Algebra.IsAlgebraic (fderivIdentity_3 k x) Ω)
    (hm : algebraicIndependentEqZero E (Set.range x) = m) : ∃ (g : MvPolynomial ι k) (w : Fin m → MvPolynomial ι k), aeval x g ≠ 0 ∧
      (AlgebraicIndependent E fun a => aeval x (w a)) ∧ ∀ (O : ValuationSubring Ω) (D), OverValuationCondition O x D → g ∉ D →
        ∀ j, IsIntegral (degreeOfEqMinpoly E O fun a => aeval x (w a)) (x j) := by
  obtain ⟨c, -, hc⟩ := spanBound_3 (k := k) (K := E) x m hm 1 one_ne_zero
  have e : (fun a => ∑ i, c (a, i) • x i) = fun a => aeval x (∑ i, c (a, i) • X i : MvPolynomial ι k) := by
    funext a; simp
  rw [e] at hc
  have hw := algebraicIndependent_17 (hm.ge.trans (submatrixLeTrace (by rintro _ ⟨i, rfl⟩; exact isAlgebraicFderivIdentity (hc i))))
  choose p p1 p2 using hc
  choose q hq using fun j n => rangeIffCoeff.1 ((p j).coeff n).2
  have hf : (⋃ j, ⋃ n ∈ ((p j).support : Set ℕ), (fun α => ((q j n).coeff α : Ω)) '' (q j n).support).Finite :=
    Set.finite_iUnion fun j => (Finset.finite_toSet _).biUnion fun n _ => (Finset.finite_toSet _).image _
  obtain ⟨g, h1, h2⟩ := den (x := x) hf.toFinset fun a _ => ha.1 a
  refine ⟨g, _, h1, hw, fun O D c1 c2 j => ?_⟩
  obtain ⟨r, r1, -, r2⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (f := algebraMap (degreeOfEqMinpoly E O fun a => aeval x (∑ i, c (a, i) • X i : MvPolynomial ι k)) Ω)
    ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => by
      rw [Polynomial.coeff_map]
      by_cases hn : n ∈ (p j).support
      · refine ⟨⟨_, (mvPolynomialIff_11 c1.1).2 ⟨q j n, fun α => ?_, rfl⟩⟩, hq j n⟩
        by_cases hα : α ∈ (q j n).support
        · exact (h2 O D c1 c2 _ (hf.mem_toFinset.2 (Set.mem_iUnion.2 ⟨j, Set.mem_biUnion hn ⟨α, hα, rfl⟩⟩))).1
        · rw [notMem_support_iff.1 hα]; exact zero_mem _
      · rw [Polynomial.notMem_support_iff.1 hn, map_zero]; exact ⟨0, map_zero _⟩) ((p1 j).map (algebraMap _ Ω))
  exact ⟨r, r2, by rw [Polynomial.eval₂_eq_eval_map, r1, ← Polynomial.eval₂_eq_eval_map, p2]⟩
theorem algebraicIndependent_51 {w : ι → Ω} (hw : MvPolynomialCoeffCondition_4 V E w) : AlgebraicIndependent E w := by
  refine algebraicIndependent_iff.2 fun P hP => ?_
  by_contra h0
  obtain ⟨β, h1, h2⟩ := P.support.exists_max_image (fun α => V.valuation (P.coeff α : Ω)) (support_nonempty.2 h0)
  have h3 := mem_support_iff.1 h1
  have h4 : 0 < V.valuation (P.coeff β : Ω) := zero_lt_iff.2 (by simpa using h3)
  have := hw (C (P.coeff β)⁻¹ * P) (fun α => (V.valuation_le_one_iff _).1 (by
    rw [coeff_C_mul]
    push_cast
    rw [map_mul, map_inv₀, inv_mul_le_one₀ h4]
    by_cases hα : α ∈ P.support
    · exact h2 α hα
    · rw [notMem_support_iff.1 hα]; simp)) (by rw [map_mul, hP]; simp) β
  rw [coeff_C_mul, inv_mul_cancel₀ h3] at this
  simp at this
theorem isAlgebraicFderivIdentity_3 {x : ι → Ω} {u : Fin m → ι} (hw : MvPolynomialCoeffCondition_4 V E (x ∘ u)) (hm : algebraicIndependentEqZero E (Set.range x) = m)
    (ha : Algebra.IsAlgebraic (fderivIdentity_3 k x) Ω) : Algebra.IsAlgebraic (E ⊔ fderivIdentity_3 k (x ∘ u) : IntermediateField k Ω) Ω := by
  refine ⟨fun a => isAlgebraicIntermediateField_2 (adjoinIsAlgebraic ?_) (ha.1 a)⟩
  intro b hb
  refine isAlgebraicInProof_28 (fun c hc => ?_) (isAlgebraicFderivIdentity_4 (algebraicIndependent_51 hw) hm (fun i => ⟨u i, rfl⟩) hb)
  rw [← restrictScalars_adjoin_eq_sup]; exact hc
theorem valuationSubringValuation_4 [Fintype ι] (h : ∀ a ∈ E, a ∈ O) {x : ι → Ω} (hm : algebraicIndependentEqZero E (Set.range x) = m) {g : MvPolynomial ι k}
    (hg : aeval x g ≠ 0) : KInProof E O x m g := by
  have ht : ∀ a : Ω, (⊤ : ValuationSubring Ω).valuation a < 1 ↔ a = 0 := fun a => by
    rw [valuationIff_47]; exact or_iff_left (not_not.2 (ValuationSubring.mem_top _))
  obtain ⟨u, hu⟩ := submoduleEqTop_5 hm.ge
  refine ⟨⊤, ⟨fun a ha => iff_of_true (ValuationSubring.mem_top _) (h a ha), fun _ => ValuationSubring.mem_top _,
    fun a => X (u a), fun P _ hP α => ?_⟩, valuationEqOne (ValuationSubring.mem_top _) fun e => hg ((ht _).1 e)⟩
  simp only [aeval_X] at hP
  rw [hu.eq_zero_of_aeval_eq_zero P ((ht _).1 hP)]
  simp
theorem comapIff_2 (τ : Ω ≃ₐ[k] Ω) (x : ι → Ω) (D : Ideal (MvPolynomial ι k)) :
    OverValuationCondition (O.comap (τ : Ω →+* Ω)) x D ↔ OverValuationCondition O (τ ∘ x) D := by
  refine and_congr (forall_congr' fun c => ?_) (and_congr Iff.rfl (forall_congr' fun P => ?_))
  · show τ _ ∈ O ↔ _
    rw [τ.commutes]
  · rw [comapIffValuation_13, ← ValuationLemmas.mvPolynomialIdentity_18]; rfl
theorem toRingHomIdentity_2 {τ : Ω ≃ₐ[k] Ω} (hτ : BelowValuationSubringCondition τ E) {x : ι → Ω} {g : MvPolynomial ι k}
    (h : KInProof E (O.comap (τ : Ω →+* Ω)) x m g) : KInProof E O (τ ∘ x) m g := by
  obtain ⟨V, ⟨h1, h2, w, h3⟩, h4⟩ := h
  have hE : ∀ a ∈ E, τ.symm a ∈ E := fun a ha => (hτ _).1 (by simpa using ha)
  have e : ∀ P : MvPolynomial ι k, τ.symm (aeval (τ ∘ x) P) = aeval x P := fun P => by
    rw [← ValuationLemmas.mvPolynomialIdentity_18, τ.symm_apply_apply]
  refine ⟨V.comap (τ.symm : Ω →+* Ω), ⟨fun a ha => (h1 _ (hE a ha)).trans ?_, fun j => ?_, w,
    valuationLtOne_84.2 fun Q b1Impl b2Impl b3Impl α => ?_⟩, valuationEqOne ?_ fun h => ?_⟩
  · show τ (τ.symm a) ∈ O ↔ _
    rw [τ.apply_symm_apply]
  · show τ.symm (τ (x j)) ∈ V
    rw [τ.symm_apply_apply]; exact h2 j
  · have := valuationLtOne_84.1 h3 (MvPolynomial.map (τ.symm : Ω →+* Ω) Q) (fun α => by rw [coeff_map]; exact hE _ (b1Impl α))
      (fun α => by rw [coeff_map]; exact b2Impl α) (by
        rw [show (fun a => aeval x (w a)) = τ.symm ∘ fun a => aeval (τ ∘ x) (w a) from funext fun a => (e _).symm,
          evalIdentity_130]
        exact (comapIffValuation_13 _ _ _).1 b3Impl) α
    rw [coeff_map] at this
    exact (comapIffValuation_13 _ _ _).2 this
  · show τ.symm _ ∈ V
    rw [e]; exact (V.valuation_le_one_iff _).1 h4.le
  · have : V.valuation (τ.symm _) < 1 := (comapIffValuation_13 _ _ _).1 h
    rw [e] at this
    exact this.ne h4
theorem cenImpl [PerfectField k] {x : ι → Ω} (s : Set Ω) (hs : s.Finite) (h : ∀ a ∈ s, RingExpCharProveClosedDistance (fderivIdentity_3 k x) a) :
    ∃ g : MvPolynomial ι k, aeval x g ≠ 0 ∧ ∀ (O O' : ValuationSubring Ω) (D), OverValuationCondition O x D → OverValuationCondition O' x D → g ∉ D →
      ∀ a ∈ Algebra.adjoin k s, a ∈ O ∧ (O.valuation a < 1 ↔ O'.valuation a < 1) := by
  classical
  haveI : ExpChar Ω (ringExpChar k) := expChar_of_injective_algebraMap (algebraMap k Ω).injective _
  have H : ∀ a ∈ s, ∃ (γ : MvPolynomial ι k) (r : ℕ) (β : MvPolynomial ι k), aeval x γ ≠ 0 ∧
      a ^ ringExpChar k ^ r * aeval x γ = aeval x β := fun a ha => by
    obtain ⟨r, hr⟩ := h a ha
    obtain ⟨β, γ, e⟩ := (mem_adjoin_range_iff _ _ _).1 hr
    by_cases h0 : aeval x γ = 0
    · exact ⟨1, r, 0, by simp, by rw [e, h0]; simp⟩
    · exact ⟨γ, r, β, h0, by rw [e, div_mul_cancel₀ _ h0]⟩
  choose! γ hγ using H
  refine ⟨∏ a ∈ hs.toFinset, γ a, ?_, fun O O' D c1 c2 c3Impl a ha => ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun a ha => by obtain ⟨_, _, h, -⟩ := hγ a (hs.mem_toFinset.1 ha); exact h
  have hD := (isPrimeLeD c1).1
  let T : Ω → ℕ → Prop := fun a r => ∃ γ ∉ D, ∃ β : MvPolynomial ι k, a ^ ringExpChar k ^ r * aeval x γ = aeval x β
  have up : ∀ a r t, T a r → T a (r + t) := by
    rintro a r t ⟨γ, h1, β, h2⟩
    exact ⟨γ ^ ringExpChar k ^ t, fun h => h1 (hD.mem_of_pow_mem _ h), β ^ ringExpChar k ^ t, by
      rw [pow_add, pow_mul, map_pow, map_pow, ← mul_pow, h2]⟩
  have hT : ∃ r, T a r := by
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨r, β, -, e⟩ := hγ a ha
      exact ⟨r, γ a, fun h => c3Impl (D.mem_of_dvd (Finset.dvd_prod_of_mem γ (hs.mem_toFinset.2 ha)) h), β, e⟩
    | algebraMap c => exact ⟨0, 1, (Ideal.ne_top_iff_one _).1 hD.ne_top, C c, by simp⟩
    | add a b _ _ h1 h2 =>
      obtain ⟨r, h1⟩ := h1
      obtain ⟨t, h2⟩ := h2
      obtain ⟨γ, a1, β, a2⟩ := up a r t h1
      obtain ⟨γ', b1Impl, β', b2Impl⟩ := up b t r h2
      refine ⟨r + t, γ * γ', fun h => (hD.mem_or_mem h).elim a1 b1Impl, β * γ' + β' * γ, ?_⟩
      rw [add_pow_expChar_pow, map_add, map_mul, map_mul, map_mul, ← a2, ← b2Impl, add_comm t r]; ring
    | mul a b _ _ h1 h2 =>
      obtain ⟨r, h1⟩ := h1
      obtain ⟨t, h2⟩ := h2
      obtain ⟨γ, a1, β, a2⟩ := up a r t h1
      obtain ⟨γ', b1Impl, β', b2Impl⟩ := up b t r h2
      refine ⟨r + t, γ * γ', fun h => (hD.mem_or_mem h).elim a1 b1Impl, β * β', ?_⟩
      rw [mul_pow, map_mul, map_mul, ← a2, ← b2Impl, add_comm t r]; ring
  obtain ⟨r, γ, h1, β, h2⟩ := hT
  have hq := (pow_pos (expChar_pos k (ringExpChar k)) r).ne'
  have K : ∀ O : ValuationSubring Ω, OverValuationCondition O x D → a ∈ O ∧ (O.valuation a < 1 ↔ β ∈ D) := fun O c => by
    have := congrArg O.valuation h2
    rw [map_mul, valuationEqOne_130 c h1, mul_one, map_pow] at this
    rw [c.2.2, ← this, pow_lt_one_iff_of_nonneg zero_le hq, ← O.valuation_le_one_iff,
      ← pow_le_one_iff_of_nonneg zero_le hq, this, O.valuation_le_one_iff]
    exact ⟨aevalMemO_15 c.1 c.2.1 β, Iff.rfl⟩
  exact ⟨(K O c1).1, (K O c1).2.trans (K O' c2).2.symm⟩
theorem aevalEqMvPolynomial (hO : Over k O) {x : ι → Ω} (hx : ∀ i, x i ∈ O) : ∃ D : Ideal (MvPolynomial ι k), OverValuationCondition O x D := 
  ⟨{ carrier := {P | O.valuation (aeval x P) < 1}
     add_mem' := fun h h' => by rw [Set.mem_setOf_eq, map_add]; exact O.valuation.map_add_lt h h'
     zero_mem' := by simp
     smul_mem' := fun c P h => by
       rw [Set.mem_setOf_eq, smul_eq_mul, map_mul, mul_comm]; exact valuationLtOne_17 h (aevalMemO_15 hO hx c) },
    hO, hx, fun _ => Iff.rfl⟩
theorem addMemValuationLeOneIff (hO : Over k O) {x : ι → Ω} {z : ι → k} (h : ∀ i, O.valuation (x i - algebraMap k Ω (z i)) < 1) :
    OverValuationCondition O x (colLeSpan k z) := by
  have hx : ∀ i, x i ∈ O := fun i => by
    have := add_mem ((O.valuation_le_one_iff _).1 (h i).le) (hO (z i))
    rwa [sub_add_cancel] at this
  have H : ∀ P : MvPolynomial ι k, O.valuation (aeval x P - algebraMap k Ω (aeval z P)) < 1 := fun P => by
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq =>
      rw [map_add, map_add, map_add, add_sub_add_comm]; exact O.valuation.map_add_lt hp hq
    | mul_X p n hp =>
      have := O.valuation.map_add_lt (valuationLtOne_17 hp (hx n)) (valuationLtOne_17 (h n) (hO (aeval z p)))
      rw [map_mul, map_mul, map_mul, aeval_X, aeval_X]
      convert this using 2; ring
  refine ⟨hO, hx, fun P => ⟨fun hP => ?_, fun hP => ?_⟩⟩
  · have := H P
    rwa [show aeval z P = 0 from hP, map_zero, sub_zero] at this
  · have := O.valuation.map_sub_lt hP (H P)
    rw [sub_sub_cancel, valuationIff_47, ← map_inv₀] at this
    exact (map_eq_zero _).1 (this.resolve_right fun h => h (hO _))
theorem dIdentity_18 {x : ι → Ω} {D D' : Ideal (MvPolynomial ι k)} (h : OverValuationCondition O x D) (h' : OverValuationCondition O x D') : D = D' :=
  Ideal.ext fun P => (h.2.2 P).trans (h'.2.2 P).symm
theorem dBound_7 {x : ι → Ω} {D D' : Ideal (MvPolynomial ι k)} (h : OverValuationCondition V x D) (h' : OverValuationCondition O x D') (hb : BelowInProof k x V O) :
    D ≤ D' := fun P hP => (h'.2.2 P).2 (hb _ (isIntegralAeval x P) ((h.2.2 P).1 hP))

end
end ValuationHeightToolkit.DerivationMvPowerSeriesCondition
