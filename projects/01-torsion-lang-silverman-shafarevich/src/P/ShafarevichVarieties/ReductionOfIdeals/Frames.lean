import P.ShafarevichVarieties.ReductionOfIdeals.FramesData
import P.ShafarevichVarieties.ReductionOfIdeals.ScalarColumnImage

noncomputable section

open NumberField Height Real Module SmoothHypersurfaces SmoothHypersurfaces.EffectiveFormImpl.hMap_60 Arithmetic ProjectiveVarieties.B

namespace ProjectiveVarieties.D

open ExistsFinsetMulHeightSmulEqMulTheory in
theorem framesInProof_7 : CramerGeneratesSolutionsGlobalData → BombieriLang.FramesImpl → CharZeroAdjoinCondition_5 → DerivationMatrixCondition_3 → ProjectiveVarietiesCondition_18 := by
  intro o stepSub _ traceEqZero E ι _ _ _ s p m x ψ τ f top ind pairIdentity fr r₀
  classical
  obtain ⟨K, _, _, j, t, rfl, hj⟩ := intermediateFieldGt τ
  obtain ⟨evalEqSuccAbove, d, δ, du, hd⟩ := algebraMapIdentity o.smoothHypersurfaces j t ind fun y => (hj _).2 ⟨y, rfl⟩
  obtain ⟨c, M₀, u, J, T, T₁, M1Impl, natDegreeEqQ, hJImpl, locInProof_64, hb⟩ := traceEqZero E ι s p m x ψ _ f top ind pairIdentity fr δ du
  choose u₀ hu using fun a i => (hj _).1 ((hJImpl a).2.2 i)
  have u1 : ∀ a i, u a i ≠ 0 := fun a => scalarColumnImage (fun b => δ b) (u a) ((hJImpl a).1.symm.trans_ne (hJImpl a).2.1)
  have on : ∀ a, j (ackMembership t a) = ackMembership (j ∘ t) a := Fin.cases (map_one j) fun _ => rfl
  have oneMemPow : ∀ a, ackMembership (j ∘ t) a ≠ 0 := Fin.cases one_ne_zero ind.ne_zero
  let P : AbcStatement.Pair :=
    { K := K, M := p, x := ackMembership t, x_zero := rfl, x_ne := fun a e => oneMemPow a (by rw [← on, e, map_zero]), hIntermediateFieldEqTop := evalEqSuccAbove
      n := p, aevalEqPolynomial := d, r := 1, g := fun _ => 1, deg := fun _ => 0
      homogeneous := fun _ => MvPolynomial.isHomogeneous_one _ _, proper := ⟨0, by simp⟩ }
  have finiteIndexInProof_19 : ∀ a, j (P.matrixDet (u₀ a)) = J a := fun a =>
    (arithmeticEqMvPolynomial j (fun b => d b) (fun b => δ b) hd (u₀ a)).trans (by simp only [hu]; exact (hJImpl a).1.symm)
  obtain ⟨G, hG⟩ := stepSub P (Fin c) u₀ (fun a i e => u1 a i ((hu a i).symm.trans ((congrArg j e).trans (map_zero j))))
    (fun a e => (hJImpl a).2.1 ((finiteIndexInProof_19 a).symm.trans ((congrArg j e).trans (map_zero j)))) (1 / (2 * (m + 1))) (by positivity)
  choose C hC using fun n => hG n (Set.mem_univ n)
  have lo : ∀ y, SubmoduleCondition (j ∘ t) (j y) := fun y =>
    isAlgebraic_algebraMap (⟨j y, (hj _).2 ⟨y, rfl⟩⟩ : IntermediateField.adjoin ℚ (Set.range (j ∘ t)))
  obtain ⟨T₀, analyticAtInProof, lieLeNorm, s1, s2, s3Impl, s4Impl, cardGt, synthInstanceCheckSynthOrder⟩ := submoduleGtAct (SubmoduleCondition (j ∘ t)) (fun _ h => IsAlgebraic.inv h) (a := ackMembership (j ∘ t)) (b := J)
    (c := u) (G := Finset.image (fun y : K => j y) G) natDegreeEqQ (fun a => on a ▸ lo _) (fun a => finiteIndexInProof_19 a ▸ lo _) (fun a i => hu a i ▸ lo _) locInProof_64
    fun y h => by
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 h
      exact lo z
  refine ⟨T₀, T₁, 2 * (m * ∑ n ∈ Finset.range (r₀ + 1), |C n| + r₀ * (m + 2) * (1 + log M₀)), analyticAtInProof,
    fun F _ _ M B ev hr M0 IsAlgClosedRangeCondition ⟨φ, h⟩ good a₀ => ?_⟩
  have n0 : ∀ y ∈ T₀, y ≠ 0 → ev y ≠ 0 := fun y k => nz h (IsAlgClosedRangeCondition k) (IsAlgClosedRangeCondition (lieLeNorm y k))
  have hMain_3 : (T : Set E) ⊆ B := fun y k => IsAlgClosedRangeCondition (s1 k)
  obtain ⟨a, b, tt, S, ht, hS, k⟩ := finitePlaceLeInfinitePlace (m := m) (τ := fun a => ev (ackMembership (j ∘ t) a)) (u := fun a i => ev (u a i))
    (J := fun a => ev (J a)) M0 M1Impl (n0 f s3Impl pairIdentity) (fun a => n0 _ (s4Impl a) (oneMemPow a)) (fun a => n0 _ (cardGt a) (hJImpl a).2.1)
    (fun a i => n0 _ (synthInstanceCheckSynthOrder a i) (u1 a i)) (fun w => (hb B F ev w.1 hMain_3 ⟨φ, h⟩).1
      fun q => (w.map_ratCast q).trans (by rw [← Rat.norm_cast_real, Real.norm_eq_abs]))
    (fun w => ((hb B F ev w.1 hMain_3 ⟨φ, h⟩).2 w.add_le).1) fun w w1Impl w2Impl => by
      obtain ⟨B', evalEqZero_5, h', supportEqUpdate, elimMono, y1Impl, y2⟩ := good w w1Impl
      have q := ((hb B' F evalEqZero_5 w.1 (fun y k => (elimMono y (s1 k)).1) h').2 w.add_le).2 supportEqUpdate w2Impl y1Impl y2
      simp only [(elimMono _ s3Impl).2, fun a => (elimMono _ (s4Impl a)).2, fun a => (elimMono _ (cardGt a)).2, fun a i => (elimMono _ (synthInstanceCheckSynthOrder a i)).2] at q
      exact q
  obtain ⟨A, χ, hA, hq, hχ⟩ := existsFiniteDimensionalFinrank h j
  let z : V.PointImpl K F := ⟨A, χ⟩
  have toSubmoduleInProof : ∀ (y : K) {y' : E}, j y = y' → y' ∈ T₀ → z.val y = ev y' := fun y y' e k => by
    subst e
    exact (dif_pos (hA y (IsAlgClosedRangeCondition k))).trans (hχ ⟨y, hA y (IsAlgClosedRangeCondition k)⟩)
  have main : V.infinitePlaceMult (fun β => z.val (P.matrixDet (u₀ β))) (fun β i => z.val (u₀ β i)) a b ≤
      1 / (2 * (m + 1)) * logHeight (fun i => z.val (ackMembership t i)) + C (finrank ℚ F) * (1 + log |(discr F : ℝ)|) :=
    hC _ F rfl z (fun g k => hA g (IsAlgClosedRangeCondition (s2 (Finset.mem_image_of_mem _ k)))) hq a b
  rw [funext fun β => toSubmoduleInProof _ (finiteIndexInProof_19 β) (cardGt β), funext₂ fun β i => toSubmoduleInProof _ (hu β i) (synthInstanceCheckSynthOrder β i), funext fun i => toSubmoduleInProof _ (on i) (s4Impl i)] at main
  have fs : ∑ w : InfinitePlace F, w.mult * log (w (ev (J (a w)))) + ∑ w ∈ S, (log (w (ev (J (b w)))) - tt w) ≤
      V.infinitePlaceMult (fun β => ev (J β)) (fun β i => ev (u β i)) a b := by
    rw [V.infinitePlaceMult, finsum_eq_sum_of_support_subset (s := S) _ fun w q => by
      by_contra r
      refine q ?_
      have r2 : w (ev (J (b w))) = 1 := (hS w r (b w)).1
      have addBound : ∀ i, w (ev (u (b w) i)) = 1 := (hS w r (b w)).2
      simp only [r2, addBound, log_one, ne_eq, not_true, exists_false, if_false, sub_zero]]
    refine add_le_add le_rfl (Finset.sum_le_sum fun w _ => sub_le_sub_left ?_ _)
    split_ifs with q
    · obtain e | ⟨-, e⟩ := ht w
      · exact e.ge
      · exact q.elim fun i n => (n (e i)).elim
    · obtain e | ⟨e, -⟩ := ht w
      · exact e ▸ valueNonneg_110 w
      · exact e.ge
  exact (coordImpl (τ := fun a => ev (ackMembership (j ∘ t) a)) ((h 1).trans (map_one φ)) a₀.succ).trans
    (ExistsFinsetMulHeightSmulEqMulTheory.ackBound k (fs.trans main) (Finset.single_le_sum (f := fun n => |C n|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hr))) (logHeight_nonneg _) (Nat.cast_le.2 hr) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (valuationLtOne_5 F) (log_natCast_nonneg _) (log_natCast_nonneg _))

end ProjectiveVarieties.D
