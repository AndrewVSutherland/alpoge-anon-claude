import P.MilnorWoodMethod.RootMonodromy.Curves

noncomputable section

open Set Filter Topology Metric Polynomial

namespace Arithmetic.MilnorWood.MarkedCurves.InjectiveElimCondition
open TranspositionSystems RootMonodromy Complex
open TranspositionSystemsProof (EraseEraseData)

private theorem circleMapInProof {P : ℂ → Prop} (h : ∀ᶠ s in 𝓝 (0 : ℂ), P s) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ θ, P (circleMap 0 r θ) := by
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr θ
  apply hP
  rw [dist_zero_right, norm_circleMap_zero, abs_of_pos hr.1]
  exact hr.2

private theorem univPreimageMem {X : Type} [TopologicalSpace X] {Ω : Set X} (mvPowerSeriesPderiv : IsClopen Ω)
    {f : ℝ → X} (hf : Continuous f) {a : ℝ} (ha : f a ∈ Ω) (b : ℝ) : f b ∈ Ω := by
  have h : f ⁻¹' Ω = univ := (mvPowerSeriesPderiv.preimage hf).eq_univ ⟨a, ha⟩
  have hb : b ∈ f ⁻¹' Ω := h ▸ mem_univ b
  exact hb

private theorem sEqT_3 {a : ℕ → ℝ} (ha : StrictMono a) {z : ℝ} {s t : ℕ}
    (hs : z ∈ Ioo (a s) (a (s + 1))) (ht : z ∈ Ioo (a t) (a (t + 1))) : s = t := by
  by_contra hNeInProof
  rcases Nat.lt_or_gt_of_ne hNeInProof with h | h
  · have := ha.monotone (Nat.succ_le_of_lt h)
    linarith [hs.2, ht.1]
  · have := ha.monotone (Nat.succ_le_of_lt h)
    linarith [hs.1, ht.2]

private theorem existsEvalEvalProd {n : ℕ} {y z : Fin n → ℂ}
    (h : ∏ i, (X - C (y i)) = ∏ i, (X - C (z i))) (p : Fin n) : ∃ i, y p = z i := by
  have oneLeExpExp : (∏ i, (X - C (z i))).eval (y p) = 0 := by
    rw [← h, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp)
  rw [eval_prod, Finset.prod_eq_zero_iff] at oneLeExpExp
  obtain ⟨i, -, hi⟩ := oneLeExpExp
  exact ⟨i, by simpa [sub_eq_zero] using hi⟩

variable {k d n : ℕ}

private theorem continuousInProof_49 {u : ℂ → TopologicalSpaceCarrier k d n} {r : ℝ} {x : ℝ → AtTopMeasureCondition k d n}
    (hx : ∀ θ, (x θ).1 = u (circleMap 0 r θ)) (hu : ∀ θ, ContinuousAt u (circleMap 0 r θ)) : Continuous x := by
  refine continuous_induced_rng.2 ?_
  have h : (Subtype.val ∘ x) = fun θ => u (circleMap 0 r θ) := funext hx
  rw [h]
  exact continuous_iff_continuousAt.2 fun θ => (hu θ).comp (continuous_circleMap 0 r).continuousAt

private theorem periodicInProof_3 {u : ℂ → TopologicalSpaceCarrier k d n} {r : ℝ} {x : ℝ → AtTopMeasureCondition k d n}
    (hx : ∀ θ, (x θ).1 = u (circleMap 0 r θ)) : Function.Periodic x (2 * Real.pi) := fun θ =>
  Subtype.ext (by rw [hx, hx, periodic_circleMap 0 r θ])

private theorem circleMapIdentity_4 (fieldEqCorollaries : CurvesImpl) (filterTop_3 : EraseEraseData) (curvesCondition : AnalyticOnNhdUnivCondition_4)
    (curvesCondition_5 : ContinuousAllCondition) (curvesCondition_2 : ColAllCondition) (nestedInProof_17 : ColAllCondition_2) (Q : AllAllEqColData k d n)
    (A : TowerConstantsImpl (AtTopMeasureCondition k (d + 2) n)) (Ω : Set (AtTopMeasureCondition k (d + 2) n)) (v : Fin k) (hQ : Q.ProdCoeSortCondition_2 A Ω v)
    (u : ℂ → TopologicalSpaceCarrier k (d + 2) n) (hu : AnalyticAt ℂ u 0) (hgen : (u 0).CharZeroIntermediateFieldCondition) (hn : ¬(u 0).SubMatrixLowRelEqCases)
    (hg : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (u s).ValuationCondition) {L : ℕ} {a : ℕ → ℝ} {β : ℕ → ℂ} (hCutEqMin : ArithmeticGeneratorsCondition (u 0) L a β) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x : ℝ → AtTopMeasureCondition k (d + 2) n, x 0 ∈ Ω → (∀ θ, (x θ).1 = u (circleMap 0 r θ)) →
      ¬ContinuousCondition A x 1 := by
  classical
  have hJImpl := curvesCondition k (d + 2) n (d + n + 2) Q.pos (by omega)
  have hb : AnalyticAt ℂ (fun s => valuationLtOne_7 (d + n + 2) (u s)) 0 := (hJImpl.1 (u 0) (mem_univ _)).comp hu
  obtain ⟨N, y, hN, hy, hprodImpl⟩ := fieldEqCorollaries.filterInProof_8 (d + n + 2) (fun s => valuationLtOne_7 (d + n + 2) (u s)) hb
    (hg.mono fun s hs => (hJImpl.2 (u s)).2.1 hs)
  have hGenNeMulNeZero : orderEqLeadingCoeff (valuationLtOne_7 (d + n + 2) (u 0)) = ∏ i, (X - C (y 0 i)) := by
    simpa [zero_pow hN.ne'] using hprodImpl.self_of_nhds
  have hτ : ∀ i, ∃ t < L, y 0 i = β t := fun i => by
    have oneLeExpExp : (orderEqLeadingCoeff (valuationLtOne_7 (d + n + 2) (u 0))).eval (y 0 i) = 0 := by
      rw [hGenNeMulNeZero, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [(hJImpl.2 (u 0)).1, eval_mul, mul_eq_zero] at oneLeExpExp
    rcases oneLeExpExp with h | h
    · exact hCutEqMin.1.2.2 (y 0 i) (Or.inr h)
    · rw [eval_prod, Finset.prod_eq_zero_iff] at h
      obtain ⟨p, -, hp⟩ := h
      obtain ⟨t, ht, hptImpl⟩ := hCutEqMin.2 p
      refine ⟨t, ht, ?_⟩
      rw [← hptImpl]
      simpa [sub_eq_zero] using hp
  choose τ hIntermediateFieldIdentity_4 hτ using hτ
  have hβ : ∀ t < L, ∀ t' < L, (β t).re = (β t').re → t = t' := fun t ht t' ht' h =>
    sEqT_3 hCutEqMin.1.1 (hCutEqMin.1.2.1 t ht) (h ▸ hCutEqMin.1.2.1 t' ht')
  have hpowImpl : Tendsto (fun s : ℂ => s ^ N) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := ((continuous_pow N).tendsto (0 : ℂ)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      simpa [zero_pow hN.ne'] using h
    · filter_upwards [self_mem_nhdsWithin] with s hs using pow_ne_zero N hs
  have hinj : ∀ᶠ s in 𝓝[≠] (0 : ℂ), Function.Injective (y s) := by
    filter_upwards [hpowImpl.eventually hg, nhdsWithin_le_nhds hprodImpl] with s hs hps
    have h := (hJImpl.2 (u (s ^ N))).2.1 hs
    rw [hps] at h
    exact separable_prod_X_sub_C_iff.1 h
  have hreImpl : ∀ i j, (y 0 i).re = (y 0 j).re → y 0 i = y 0 j := fun i j h => by
    rw [hτ i, hτ j] at h ⊢
    rw [hβ _ (hIntermediateFieldIdentity_4 i) _ (hIntermediateFieldIdentity_4 j) h]
  obtain ⟨ω, hω⟩ := fieldEqCorollaries.nested (d + n + 2) Q.R' y hy hinj hreImpl
  have hcol : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ i, (y s i).re ∈ Ioo (a (τ i)) (a (τ i + 1)) := by
    rw [eventually_all]
    intro i
    have hc : ContinuousAt (fun s => (y s i).re) 0 :=
      Complex.continuous_re.continuousAt.comp ((continuous_apply i).continuousAt.comp hy.continuousAt)
    exact hc.eventually_mem (isOpen_Ioo.mem_nhds (by rw [hτ i]; exact hCutEqMin.1.2.1 _ (hIntermediateFieldIdentity_4 i)))
  obtain ⟨O, hO, hNCImpl⟩ := curvesCondition_2 k d n Q (u 0) L a β hCutEqMin
  obtain ⟨O', hO', hNN⟩ := nestedInProof_17 k d n Q (u 0) L a β hCutEqMin
  have valuationAlgebraMap_5 : ∀ᶠ s in 𝓝 (0 : ℂ), (u s ∈ O ∧ u s ∈ O') ∧ ContinuousAt u s :=
    ((hu.continuousAt.eventually_mem hO).and (hu.continuousAt.eventually_mem hO')).and
      (hu.eventually_analyticAt.mono fun s hs => hs.continuousAt)
  have oneLeExpExp : Tendsto (fun r : ℝ => r ^ (N : ℝ)⁻¹) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := ((Real.continuous_rpow_const (inv_nonneg.2 (Nat.cast_nonneg N))).tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.2 hN.ne'))] at h
    · filter_upwards [self_mem_nhdsWithin] with r hr using Real.rpow_pos_of_pos hr _
  filter_upwards [oneLeExpExp.eventually (hω.and (circleMapInProof (hprodImpl.and hcol))),
    circleMapInProof valuationAlgebraMap_5, self_mem_nhdsWithin] with r hρ hr hr0 x hx0 hx hmonomial
  obtain ⟨hCircleMap_8, encardEuclideanGeometry⟩ := hρ
  have hWideBound : (r ^ (N : ℝ)⁻¹) ^ N = r := Real.rpow_inv_natCast_pow (le_of_lt hr0) hN.ne'
  have hxc := continuousInProof_49 hx fun θ => (hr θ).2
  have hxp := periodicInProof_3 hx
  have hFactorialEqBy_5 : ContinuousCondition A (fun θ => x (N * ω + ((N * k.factorial : ℕ) : ℝ) * θ)) 1 := by
    simpa using ((fieldEqCorollaries.nestedInProof_3 _ A 1).1 x hxc).2 hxp hmonomial (N * ω) (N * k.factorial)
  have hContinuousEqFunProp_2 : Continuous fun θ => x (N * ω + ((N * k.factorial : ℕ) : ℝ) * θ) := hxc.comp (by fun_prop)
  have hFactorialIdentity_4 := univPreimageMem hQ.1 hxc hx0 (N * ω + ((N * k.factorial : ℕ) : ℝ) * 0)
  have hContinuousIdentity_9 : Continuous fun θ => Q.all (x (N * ω + ((N * k.factorial : ℕ) : ℝ) * θ)) :=
    (curvesCondition_5 k d n Q).1.comp hContinuousEqFunProp_2
  obtain ⟨φ, hφ, -⟩ := ((fieldEqCorollaries.nestedInProof_5 _ _ Q.R'.K Q.R'.cocycle).1 _ hContinuousIdentity_9).1
  have hfix := ((hQ.2 _ φ 1 hContinuousEqFunProp_2 hFactorialIdentity_4 hφ hFactorialEqBy_5).1).1 rfl
  have hAllIdentity : ∀ θ : ℝ, orderEqLeadingCoeff (Q.all (x (N * ω + ((N * k.factorial : ℕ) : ℝ) * θ))).1 =
      ∏ i, (X - C (y (circleMap 0 (r ^ (N : ℝ)⁻¹) (ω + (k.factorial : ℕ) * θ)) i)) := fun θ => by
    have h := (encardEuclideanGeometry (ω + (k.factorial : ℕ) * θ)).1
    rw [circleMap_zero_pow, hWideBound] at h
    rw [Q.all_eq, hx, ← h]
    congr 4
    push_cast
    ring
  obtain ⟨col, ψ, l, hφψ, hmono, htwImpl, hl, hmatchImpl⟩ := hCircleMap_8 k.factorial _ φ hAllIdentity hφ
  have hclosed := filterTop_3.eraseInProof_4 (d + n) (Fin k) _ k.factorial col ψ l (Nat.factorial_pos k) (by simp) hmono htwImpl
    hl (hφψ ▸ hfix)
  have hFactorialMembership : (x (N * ω + ((N * k.factorial : ℕ) : ℝ) * 0)).1 ∈ O ∧
      (x (N * ω + ((N * k.factorial : ℕ) : ℝ) * 0)).1 ∈ O' := by
    rw [hx]
    exact (hr _).1
  obtain ⟨matrixEvalIdentity_3, hCircleMap_6⟩ := (hNCImpl _ hFactorialMembership.1).1
  have hkeyImpl : ∀ p, ∃ i, Q.R'.y (Q.all (x (N * ω + ((N * k.factorial : ℕ) : ℝ) * 0))) p =
      y (circleMap 0 (r ^ (N : ℝ)⁻¹) ω) i ∧ matrixEvalIdentity_3 p = τ i := fun p => by
    obtain ⟨i, hi⟩ := existsEvalEvalProd ((Q.R'.prod _).symm.trans (hAllIdentity 0)) p
    rw [show ((k.factorial : ℕ) : ℝ) * 0 = 0 from mul_zero _, add_zero] at hi
    refine ⟨i, hi, sEqT_3 hCutEqMin.1.1 ((hCircleMap_6.2 p).2) ?_⟩
    rw [hi]
    exact (encardEuclideanGeometry ω).2 i
  have hValuationIff : ∀ p q, col p = col q ↔ matrixEvalIdentity_3 p = matrixEvalIdentity_3 q := fun p q => by
    obtain ⟨i, hi, hpi⟩ := hkeyImpl p
    obtain ⟨j, hj, hqjImpl⟩ := hkeyImpl q
    rw [hmatchImpl p q i j hi hj, hpi, hqjImpl, hτ i, hτ j]
    exact ⟨fun h => hβ _ (hIntermediateFieldIdentity_4 i) _ (hIntermediateFieldIdentity_4 j) (congrArg Complex.re h), fun h => by rw [h]⟩
  have hSumEqZero : ∀ p, elimEqMatrix matrixEvalIdentity_3 p = elimEqMatrix col p := fun p => by
    ext j
    simp [elimEqMatrix, hValuationIff]
  exact hn ((hNN _ hFactorialMembership.2 matrixEvalIdentity_3 hCircleMap_6).2 hgen fun p w => hSumEqZero p ▸ hclosed p w)

theorem posExp : CurvesCondition_4 := by
  intro fieldEqCorollaries filterTop_3 curvesCondition curvesCondition_4 curvesCondition_5 curvesCondition_3 curvesCondition_2 nestedInProof_17 k d n Q A Ω v hQ u hu hgen hn hg
  obtain ⟨η, L, a, β, hCutEqMin⟩ := curvesCondition_3 k (d + 2) n (u 0) Q.pos
  have hS := curvesCondition_4 k (d + 2) n
  have hκ : Complex.exp (η * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hgood : ∀ (κ : ℂ) (w : TopologicalSpaceCarrier k (d + 2) n), κ ≠ 0 → ((w.evalIff κ).ValuationCondition ↔ w.ValuationCondition) := fun κ w hκ =>
    ((hS.2 w κ).2.2.1 hκ).2.1
  have pairInProof_27 : AnalyticAt ℂ (fun s : ℂ => (Complex.exp (η * Complex.I), u s)) 0 :=
    AnalyticAt.prod analyticAt_const hu
  have hu' : AnalyticAt ℂ (fun s => (u s).evalIff (Complex.exp (η * Complex.I))) 0 :=
    AnalyticAt.comp (g := fun w : ℂ × TopologicalSpaceCarrier k (d + 2) n => w.2.evalIff w.1)
      (f := fun s : ℂ => (Complex.exp (η * Complex.I), u s)) (hS.1 _ trivial) pairInProof_27
  have hgen' : ((u 0).evalIff (Complex.exp (η * Complex.I))).CharZeroIntermediateFieldCondition := ((hS.2 (u 0) _).2.2.1 hκ).2.2.2 hgen
  have hn' : ¬((u 0).evalIff (Complex.exp (η * Complex.I))).SubMatrixLowRelEqCases := fun h =>
    hn (((hS.2 (u 0) _).2.2.1 hκ).1.1 h)
  have hg' : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ((u s).evalIff (Complex.exp (η * Complex.I))).ValuationCondition :=
    hg.mono fun s hs => (hgood _ _ hκ).2 hs
  have hA := circleMapIdentity_4 fieldEqCorollaries filterTop_3 curvesCondition curvesCondition_5 curvesCondition_2 nestedInProof_17 Q A Ω v hQ _ hu' hgen' hn'
    hg' hCutEqMin
  have hE : ∀ᶠ s in 𝓝 (0 : ℂ), ContinuousAt u s := hu.eventually_analyticAt.mono fun s hs => hs.continuousAt
  filter_upwards [hA, circleMapInProof hE] with r hr hc x g hx0 hx hmonomial hg1
  subst hg1
  have hxc := continuousInProof_49 hx hc
  let H : ℝ × ℝ → AtTopMeasureCondition k (d + 2) n := fun p =>
    ⟨(x p.1).1.evalIff (Complex.exp ((p.2 * η : ℝ) * Complex.I)), (hgood _ _ (Complex.exp_ne_zero _)).2 (x p.1).2⟩
  have hHc : Continuous H := by
    refine continuous_induced_rng.2 ?_
    change Continuous ((fun w : ℂ × TopologicalSpaceCarrier k (d + 2) n => w.2.evalIff w.1) ∘
      fun p : ℝ × ℝ => (Complex.exp ((p.2 * η : ℝ) * Complex.I), (x p.1).1))
    exact hS.1.continuous.comp (by fun_prop)
  have hAddIdentity_20 : ∀ t, H (2 * Real.pi, t) = H (0, t) := fun t => by
    have h := periodicInProof_3 hx 0
    rw [zero_add] at h
    simp only [H, h]
  have hH0 : (fun θ => H (θ, 0)) = x := funext fun θ => Subtype.ext (by simp [H, (hS.2 _ 1).1])
  have hHmonomialIdentity := (fieldEqCorollaries.nestedInProof_3 _ A 1).2 H hHc hAddIdentity_20 (hH0 ▸ hmonomial)
  have hMulNeZeroDistinct : H (0, 1) ∈ Ω := univPreimageMem hQ.1 (f := fun t => H (0, t))
    (hHc.comp (by fun_prop)) (a := 0) (by simpa only [hH0] using congrFun hH0 0 ▸ hx0) 1
  exact hr (fun θ => H (θ, 1)) hMulNeZeroDistinct (fun θ => by simp [H, hx]) hHmonomialIdentity

end Arithmetic.MilnorWood.MarkedCurves.InjectiveElimCondition
