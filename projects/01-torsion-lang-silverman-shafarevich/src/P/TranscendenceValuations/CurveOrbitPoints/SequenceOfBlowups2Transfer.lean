import P.TranscendenceValuations.CurveOrbitPoints.TransitionMap3
import P.TranscendenceValuations.CurveOrbitPoints.Split
import P.TranscendenceValuations.CurveOrbitPoints.LogHeightEvalLeConsVal

namespace FunctionFieldHeights
open MvPolynomial NumberField Height Filter
variable {U : Ultrafilter ℕ} {Φ : Type} [Field Φ] [Algebra AlgebraicClosureCarrier Φ] [IrreducibleSubmoduleCondition AlgebraicClosureCarrier Φ]

theorem SequenceOfBlowups_2.transfer (hL : NumberFieldFinitePlaceCondition_47) (σ : SequenceOfBlowups_2 U Φ) {t : Φ} (ht : Transcendental AlgebraicClosureCarrier t) (C : Finset AlgebraicClosureCarrier)
    (S S₀ : Finset (PlaceImpl AlgebraicClosureCarrier Φ)) (hS : ∀ v : PlaceImpl AlgebraicClosureCarrier Φ, ∀ c ∈ C, v.WithTopCondition (t - algebraMap AlgebraicClosureCarrier Φ c) 1 → v ∈ S ∨ v ∈ S₀)
    (G : Finset Φ) (hG : ∀ g ∈ G, ∀ v : PlaceImpl AlgebraicClosureCarrier Φ, v.WithTopCondition t 0 → v.WithTopCondition g 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ G' : Finset Φ, ∀ (K : Subfield AlgebraicClosureCarrier) [NumberField K], (∀ g ∈ G', g ∈ σ.subfieldInProof_21 K) → ∀ T₀ : Finset (FinitePlace K),
      ∀ᶠ n in U, ∃ T : Finset (FinitePlace K), Disjoint T T₀ ∧
        ((C.card : ℝ) - 2 - S₀.card / asIdealEqP AlgebraicClosureCarrier t - ε) * logHeight₁ (σ.polynomialInProof K n t) ≤ eNNRealLeMetric T ∧
        ∀ w ∈ T, ∃ v ∈ S, ∀ g ∈ G, ∀ M : ℕ, v.WithTopCondition g M → w (σ.polynomialInProof K n g) ≤ (idealEqLog w)⁻¹ ^ M := by
  classical
  have hNeInProof : ∀ c, t - algebraMap AlgebraicClosureCarrier Φ c ≠ 0 := fun c => sub_ne_zero.2 (transcendentalIffAlgebraMap.1 ht c)
  have hfin : ∀ (v : PlaceImpl AlgebraicClosureCarrier Φ) c, v.WithTopCondition (t - algebraMap AlgebraicClosureCarrier Φ c) 1 → v.WithTopCondition t 0 := fun v c h => by
    simpa using (h.mono zero_le_one).add (v.algebraMapInProof_4 c)
  obtain ⟨c₀, haux⟩ := subringInProof_7.existsPrimeCharP (σ := σ) ht
  obtain ⟨M, hM⟩ := exists_nat_gt (max 0 (c₀ / (ε / 3)))
  have hM0Impl : (0 : ℝ) < M := (le_max_left _ _).trans_lt hM
  have hM1 : c₀ ≤ M * (ε / 3) := (div_le_iff₀ (by positivity)).1 ((le_max_right _ _).trans hM.le)
  obtain ⟨A, G₁, hA0Impl, phiInProof_4, hA⟩ := haux (S₀.filter fun v => v.WithTopCondition t 0) M fun v hvImpl => (Finset.mem_filter.1 hvImpl).2
  obtain ⟨G₂, hG₂⟩ := subringInProof_7.subringGt_8 fun c : C => (subringInProof_7.polynomialLePow_3 (σ := σ) ht (hNeInProof c) ((S ∪ S₀).filter fun v => v.WithTopCondition t 0)
    (fun v hvImpl => Finset.mem_filter.2 ⟨Finset.mem_union.2 (hS v c c.2 hvImpl), hfin v c hvImpl⟩)
    (fun v hvImpl => (Finset.mem_filter.1 hvImpl).2) (insert A G) (Finset.forall_mem_insert _ _ _ |>.2 ⟨hA0Impl, hG⟩)).depGt
    (subringInProof_7.mvPolynomialEqZero_30 ![t, algebraMap AlgebraicClosureCarrier Φ c, t - algebraMap AlgebraicClosureCarrier Φ c] (X 2) (X 0 - X 1) (by simp))
  refine ⟨insert t (C.image (algebraMap AlgebraicClosureCarrier Φ)) ∪ (G₁ ∪ G₂), fun K _ hK T₀ => ?_⟩
  have hAevalGt_2 := hK t (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
  have hKC : ∀ c ∈ C, c ∈ K := fun c hc => σ.algebraMapIff_19.1
    (hK _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hc))))
  obtain ⟨c₁, h1⟩ := hA K fun g hg => hK g (Finset.mem_union_right _ (Finset.mem_union_left _ hg))
  obtain ⟨T₁, h2⟩ := hG₂ K fun g hg => hK g (Finset.mem_union_right _ (Finset.mem_union_right _ hg))
  obtain ⟨c₂, h3⟩ := hL K (C.image (transitionMapImpl K)) (ε / 3) (by positivity)
  choose T₂ hT₂ using fun c : AlgebraicClosureCarrier => subringInProof_7.oneBound_209 (transitionMapImpl K c)
  rw [Finset.card_image_of_injOn fun c hc c' hc' e => by rw [← transitionMapEqC (hKC c hc), ← transitionMapEqC (hKC c' hc'), e]] at h3
  have hTendstoEqBy := σ.tendstoGtLogHeight ht K hAevalGt_2
  filter_upwards [h1, h2, eventually_all.2 fun c : C => subringInProof_7.polynomialEqTransitionMap σ K c,
    eventually_all.2 fun c : C => hTendstoEqBy.eventually_gt_atTop (logHeight₁ (transitionMapImpl K c)),
    hTendstoEqBy.eventually_ge_atTop ((c₂ + eNNRealLeMetric (T₀ ∪ (T₁ ∪ C.biUnion T₂)) + c₁ / M) / (ε / 3))] with n e1 e2 e3Impl e4 e5
  obtain ⟨T, hT, hT'⟩ := h3 (σ.polynomialInProof K n t) fun h => by
    obtain ⟨c, hc, e⟩ := Finset.mem_image.1 h
    exact (e4 ⟨c, hc⟩).ne (congrArg _ e)
  obtain ⟨T', hmem⟩ : ∃ T' : Finset (FinitePlace K), ∀ w, w ∈ T' ↔ w ∈ T ∧ w ∉ T₀ ∧
      ∃ v ∈ S, ∀ g ∈ G, ∀ M : ℕ, v.WithTopCondition g M → w (σ.polynomialInProof K n g) ≤ (idealEqLog w)⁻¹ ^ M := ⟨T.filter _, fun w => Finset.mem_filter⟩
  refine ⟨T', Finset.disjoint_left.2 fun w hw => ((hmem w).1 hw).2.1, ?_, fun w hw => ((hmem w).1 hw).2.2⟩
  have k := sumBound_125 Finset.univ T ![fun w => w ∈ T', fun w => w ∈ T₀ ∪ (T₁ ∪ C.biUnion T₂),
      fun w => w (σ.polynomialInProof K n A) ≤ (idealEqLog w)⁻¹ ^ M]
    ![eNNRealLeMetric T', eNNRealLeMetric (T₀ ∪ (T₁ ∪ C.biUnion T₂)), logHeight₁ (σ.polynomialInProof K n A) / M] (fun w hw => by
      by_cases hb : w ∈ T₀ ∪ (T₁ ∪ C.biUnion T₂)
      · exact ⟨1, Finset.mem_univ _, hb⟩
      simp only [Finset.mem_union, Finset.mem_biUnion, not_or, not_exists, not_and] at hb
      obtain ⟨_, ha, hlt⟩ := hT' w hw
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 ha
      have hint : w (σ.polynomialInProof K n t) ≤ 1 := by
        have := w.add_le (σ.polynomialInProof K n t - transitionMapImpl K c) (transitionMapImpl K c)
        rw [sub_add_cancel] at this
        exact this.trans (max_le hlt.le (hT₂ c w (hb.2.2 c hc)))
      obtain ⟨k1Impl, k2Impl⟩ := e2 w hb.2.1 hint ⟨c, hc⟩
      have k3 : σ.polynomialInProof K n (t - algebraMap AlgebraicClosureCarrier Φ c) = σ.polynomialInProof K n t - σ.polynomialInProof K n (algebraMap AlgebraicClosureCarrier Φ c) := by simpa using k2Impl
      obtain ⟨v, hvImpl, hFInProof_4⟩ := k1Impl (by rwa [k3, e3Impl ⟨c, hc⟩])
      obtain ⟨hv1, hv2Impl⟩ := Finset.mem_filter.1 hvImpl
      rcases Finset.mem_union.1 hv1 with h | h
      · exact ⟨0, Finset.mem_univ _, (hmem w).2 ⟨hw, hb.1, v, h, fun g hg => hFInProof_4 g (Finset.mem_insert_of_mem hg)⟩⟩
      · exact ⟨2, Finset.mem_univ _, hFInProof_4 A (Finset.mem_insert_self _ _) M (phiInProof_4 v (Finset.mem_filter.2 ⟨h, hv2Impl⟩))⟩)
    fun i _ T'' _ hp => by
      fin_cases i
      exacts [sumLeSumOfSubsetOfNonnegLogNonnegLe hp, sumLeSumOfSubsetOfNonnegLogNonnegLe hp, (le_div_iff₀' hM0Impl).2 (mulLeLogHeight e1.1 M T'' hp)]
  simp only [Fin.sum_univ_three, Matrix.cons_val] at k
  have hh := zero_le_logHeight₁ (σ.polynomialInProof K n t)
  have k4 : ((S₀.filter fun v => v.WithTopCondition t 0).card : ℝ) / asIdealEqP AlgebraicClosureCarrier t ≤ S₀.card / asIdealEqP AlgebraicClosureCarrier t :=
    div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (Nat.cast_nonneg _)
  have k5 : logHeight₁ (σ.polynomialInProof K n A) / M ≤ (S₀.card / asIdealEqP AlgebraicClosureCarrier t + ε / 3) * logHeight₁ (σ.polynomialInProof K n t) + c₁ / M := by
    rw [div_le_iff₀' hM0Impl, mul_add, mul_div_cancel₀ _ hM0Impl.ne', ← mul_assoc, mul_add]
    exact e1.2.trans (add_le_add (mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left k4 hM0Impl.le) hM1) hh) le_rfl)
  rw [div_le_iff₀ (by positivity)] at e5
  linarith

theorem SequenceOfBlowups_2.polynomialLePow_2 (hL : NumberFieldFinitePlaceCondition_47) (σ : SequenceOfBlowups_2 U Φ) {t : Φ} (ht : Transcendental AlgebraicClosureCarrier t)
    (S : Finset (PlaceImpl AlgebraicClosureCarrier Φ)) (hS : ∀ v ∈ S, v.WithTopCondition t 0)
    (G : Finset Φ) (hG : ∀ g ∈ G, ∀ v : PlaceImpl AlgebraicClosureCarrier Φ, v.WithTopCondition t 0 → v.WithTopCondition g 0) :
    ∃ G' : Finset Φ, ∀ (K : Subfield AlgebraicClosureCarrier) [NumberField K], (∀ g ∈ G', g ∈ σ.subfieldInProof_21 K) → ∀ T₀ : Finset (FinitePlace K),
      ∀ᶠ n in U, ∃ T : Finset (FinitePlace K), Disjoint T T₀ ∧
        ((S.card : ℝ) / asIdealEqP AlgebraicClosureCarrier t - 3) * logHeight₁ (σ.polynomialInProof K n t) ≤ eNNRealLeMetric T ∧
        ∀ w ∈ T, ∃ v ∈ S, ∀ g ∈ G, ∀ M : ℕ, v.WithTopCondition g M → w (σ.polynomialInProof K n g) ≤ (idealEqLog w)⁻¹ ^ M := by
  classical
  choose! r hr using fun v (hvImpl : v ∈ S) => v.bNeMvPolynomial (hS v hvImpl)
  have hNeInProof : ∀ c, t - algebraMap AlgebraicClosureCarrier Φ c ≠ 0 := fun c => sub_ne_zero.2 (transcendentalIffAlgebraMap.1 ht c)
  have hZImpl : ∀ c, ∃ Z : Finset (PlaceImpl AlgebraicClosureCarrier Φ), Z.card ≤ asIdealEqP AlgebraicClosureCarrier t ∧ ∀ v, v.WithTopCondition (t - algebraMap AlgebraicClosureCarrier Φ c) 1 → v ∈ Z :=
    fun c => by
    have hfin : {v : PlaceImpl AlgebraicClosureCarrier Φ | 1 ≤ v.valuationIdentity (t - algebraMap AlgebraicClosureCarrier Φ c)}.Finite :=
      (placeDistinct_2 (k := AlgebraicClosureCarrier) _).subset fun v (hvImpl : 1 ≤ _) => ne_of_gt (zero_lt_one.trans_le hvImpl)
    refine ⟨hfin.toFinset, ?_, fun v hvImpl => hfin.mem_toFinset.2 ((v.valuationIff_3 (hNeInProof c)).1 hvImpl)⟩
    have h1 := placeIdentity_2 (k := AlgebraicClosureCarrier) (t - algebraMap AlgebraicClosureCarrier Φ c)
    have h2 : IntermediateField.adjoin AlgebraicClosureCarrier {t - algebraMap AlgebraicClosureCarrier Φ c} = IntermediateField.adjoin AlgebraicClosureCarrier {t} :=
      le_antisymm (IntermediateField.adjoin_simple_le_iff.2
        (sub_mem (IntermediateField.mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ c)))
        (IntermediateField.adjoin_simple_le_iff.2 (by
          simpa using add_mem (IntermediateField.mem_adjoin_simple_self AlgebraicClosureCarrier (t - algebraMap AlgebraicClosureCarrier Φ c))
            (IntermediateField.algebraMap_mem _ c)))
    have h3 : asIdealEqP AlgebraicClosureCarrier (t - algebraMap AlgebraicClosureCarrier Φ c) = asIdealEqP AlgebraicClosureCarrier t :=
      congrArg (fun E : IntermediateField AlgebraicClosureCarrier Φ => Module.finrank E Φ) h2
    rw [h3, finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) fun v hvImpl => hfin.mem_toFinset.2 (by
      have : max (v.valuationIdentity (t - algebraMap AlgebraicClosureCarrier Φ c)) 0 ≠ 0 := hvImpl
      change 1 ≤ v.valuationIdentity (t - algebraMap AlgebraicClosureCarrier Φ c)
      omega)] at h1
    have h4 := Finset.card_nsmul_le_sum hfin.toFinset (fun v => max (v.valuationIdentity (t - algebraMap AlgebraicClosureCarrier Φ c)) 0) 1
      fun v hvImpl => le_max_of_le_left (hfin.mem_toFinset.1 hvImpl)
    rw [h1, nsmul_one] at h4
    exact_mod_cast h4
  choose Z hZ1 hZ2 using hZImpl
  have hsub : S ⊆ (S.image r).biUnion Z := fun v hvImpl =>
    Finset.mem_biUnion.2 ⟨r v, Finset.mem_image_of_mem _ hvImpl, hZ2 _ v (hr v hvImpl)⟩
  have hcard := (Finset.card_sdiff_add_card_eq_card hsub).trans_le
    (Finset.card_biUnion_le_card_mul _ _ _ fun c _ => hZ1 c)
  obtain ⟨G', h⟩ := σ.transfer hL ht (S.image r) S ((S.image r).biUnion Z \ S) (fun v c hc hvImpl =>
    (em (v ∈ S)).imp_right fun h => Finset.mem_sdiff.2 ⟨Finset.mem_biUnion.2 ⟨c, hc, hZ2 c v hvImpl⟩, h⟩) G hG one_pos
  refine ⟨G', fun K _ hK T₀ => (h K hK T₀).mono fun n => Exists.imp fun T hT => ⟨hT.1,
    le_trans (mul_le_mul_of_nonneg_right ?_ (zero_le_logHeight₁ _)) hT.2.1, hT.2.2⟩⟩
  have hδ : (0 : ℝ) < asIdealEqP AlgebraicClosureCarrier t := by exact_mod_cast finrankBound_5 ht
  have : ((((S.image r).biUnion Z \ S).card : ℝ) + S.card) / asIdealEqP AlgebraicClosureCarrier t ≤ (S.image r).card :=
    (div_le_iff₀ hδ).2 (by exact_mod_cast hcard)
  rw [add_div] at this
  linarith

theorem SequenceOfBlowups_2.aevalIdentityNonneg_6 (hL : NumberFieldFinitePlaceCondition_47) (σ : SequenceOfBlowups_2 U Φ) : 0 ≤ aevalIdentity_3 AlgebraicClosureCarrier Φ := by
  classical
  obtain ⟨t, C, S, ht, hS, hCLeHi⟩ := aevalIdentityEqCard_4 (k := AlgebraicClosureCarrier) (Φ := Φ)
  have hδ : (0 : ℝ) < asIdealEqP AlgebraicClosureCarrier t := by exact_mod_cast finrankBound_5 ht
  obtain ⟨G', h⟩ := σ.transfer hL ht C ∅ S (fun v c hc hvImpl => .inr (hS v c hc hvImpl)) ∅ (by simp)
    (ε := 1 / 2 / asIdealEqP AlgebraicClosureCarrier t) (by positivity)
  obtain ⟨K, _, hK⟩ := σ.field (insert t G')
  obtain ⟨n, ⟨T, -, h1, h2⟩, h3⟩ := ((h K (fun g hg => hK g (Finset.mem_insert_of_mem hg)) ∅).and
    ((σ.tendstoGtLogHeight ht K (hK t (Finset.mem_insert_self _ _))).eventually_gt_atTop 0)).exists
  have hT : T = ∅ := Finset.eq_empty_of_forall_notMem fun w hw => by simpa using h2 w hw
  rw [hT, eNNRealLeMetric, Finset.sum_empty] at h1
  have h4 : (C.card : ℝ) - 2 ≤ (S.card + 1 / 2) / asIdealEqP AlgebraicClosureCarrier t := by
    rw [add_div]
    linarith [nonpos_of_mul_nonpos_left h1 h3]
  rw [le_div_iff₀ hδ] at h4
  have h5 : ((-1 : ℤ) : ℝ) < ((S.card - ((C.card : ℤ) - 2) * asIdealEqP AlgebraicClosureCarrier t : ℤ) : ℝ) := by
    push_cast
    linarith
  rw [hCLeHi]
  exact Int.add_one_le_of_lt (Int.cast_lt.1 h5)

end FunctionFieldHeights
