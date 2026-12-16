import P.MilnorWoodMethod.RootMonodromy.BirationalData

noncomputable section

open Set Filter Topology Metric Polynomial

namespace Arithmetic.MilnorWood.RootMonodromy
open TranspositionSystems

variable {k d : ℕ}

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

private theorem continuousInProof_49 {u : ℂ → ComputableIrreducibleCondition k d} {r : ℝ} {x : ℝ → ValuationCondition k d}
    (hx : ∀ θ, (x θ).1 = u (circleMap 0 r θ)) (hu : ∀ θ, ContinuousAt u (circleMap 0 r θ)) : Continuous x := by
  refine continuous_induced_rng.2 ?_
  have h : (Subtype.val ∘ x) = fun θ => u (circleMap 0 r θ) := funext hx
  rw [h]
  exact continuous_iff_continuousAt.2 fun θ => (hu θ).comp (continuous_circleMap 0 r).continuousAt

private theorem periodicInProof_3 {u : ℂ → ComputableIrreducibleCondition k d} {r : ℝ} {x : ℝ → ValuationCondition k d}
    (hx : ∀ θ, (x θ).1 = u (circleMap 0 r θ)) : Function.Periodic x (2 * Real.pi) := fun θ =>
  Subtype.ext (by rw [hx, hx, periodic_circleMap 0 r θ])

private theorem circleMapIdentity_6 (orderFilter : CarryLiftFlatNormalFormData) (nestedInProof_5 : TopologicalSpaceContinuousCondition) (filterInProof_8 : AnalyticAtSeparableCondition)
    (nested : AnalyticAtInjectiveCondition_3) (nestedInProof_3 : TopologicalSpaceTowerConstants) (nestedInProof_6 : ValuationConditionColCondition) (Q : SchemeBranchSmoothCurveIntegralData k (d + 2))
    (A : TowerConstantsImpl (ValuationCondition k (d + 2))) (Ω : Set (ValuationCondition k (d + 2))) (v : Fin k) (hQ : Q.ProdCoeSortCondition_2 A Ω v)
    (u : ℂ → ComputableIrreducibleCondition k (d + 2)) (hu : AnalyticAt ℂ u 0) (hn : ¬(u 0).SubMatrixLowRelEqCases)
    (hg : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (u s).ValuationCondition) {L : ℕ} {a : ℕ → ℝ} {β : ℕ → ℂ} (hCutEqMin : SubalgebraEndTopIntIdemData (u 0) L a β) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x : ℝ → ValuationCondition k (d + 2), x 0 ∈ Ω → (∀ θ, (x θ).1 = u (circleMap 0 r θ)) →
      ¬ContinuousCondition A x 1 := by
  classical
  obtain ⟨N, y, hN, hy, hprodImpl⟩ := filterInProof_8 (d + 2) (fun s => (u s).2) (analyticAt_snd.comp hu)
    (hg.mono fun s hs => hs.2)
  have hGenNeMulNeZero : orderEqLeadingCoeff (u 0).2 = ∏ i, (X - C (y 0 i)) := by
    simpa [zero_pow hN.ne'] using hprodImpl.self_of_nhds
  have hτ : ∀ i, ∃ t < L, y 0 i = β t := fun i => hCutEqMin.2.2 (y 0 i) (Or.inr (by
    rw [hGenNeMulNeZero, IsRoot, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)))
  choose τ hIntermediateFieldIdentity_4 hτ using hτ
  have hβ : ∀ t < L, ∀ t' < L, (β t).re = (β t').re → t = t' := fun t ht t' ht' h =>
    sEqT_3 hCutEqMin.1 (hCutEqMin.2.1 t ht) (h ▸ hCutEqMin.2.1 t' ht')
  have hpowImpl : Tendsto (fun s : ℂ => s ^ N) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := ((continuous_pow N).tendsto (0 : ℂ)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      simpa [zero_pow hN.ne'] using h
    · filter_upwards [self_mem_nhdsWithin] with s hs using pow_ne_zero N hs
  have hinj : ∀ᶠ s in 𝓝[≠] (0 : ℂ), Function.Injective (y s) := by
    filter_upwards [hpowImpl.eventually hg, nhdsWithin_le_nhds hprodImpl] with s hs hps
    have h := hs.2
    rw [hps] at h
    exact separable_prod_X_sub_C_iff.1 h
  have hreImpl : ∀ i j, (y 0 i).re = (y 0 j).re → y 0 i = y 0 j := fun i j h => by
    rw [hτ i, hτ j] at h ⊢
    rw [hβ _ (hIntermediateFieldIdentity_4 i) _ (hIntermediateFieldIdentity_4 j) h]
  obtain ⟨ω, hω⟩ := nested (d + 2) Q.R y hy hinj hreImpl
  have hcol : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ i, (y s i).re ∈ Ioo (a (τ i)) (a (τ i + 1)) := by
    rw [eventually_all]
    intro i
    have hc : ContinuousAt (fun s => (y s i).re) 0 :=
      Complex.continuous_re.continuousAt.comp ((continuous_apply i).continuousAt.comp hy.continuousAt)
    exact hc.eventually_mem (isOpen_Ioo.mem_nhds (by rw [hτ i]; exact hCutEqMin.2.1 _ (hIntermediateFieldIdentity_4 i)))
  obtain ⟨locInProof_62, O, hO, hSystem⟩ := nestedInProof_6 k d Q (u 0) L a β hCutEqMin
  have valuationAlgebraMap_5 : ∀ᶠ s in 𝓝 (0 : ℂ), u s ∈ O ∧ ContinuousAt u s :=
    (hu.continuousAt.eventually_mem hO).and (hu.eventually_analyticAt.mono fun s hs => hs.continuousAt)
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
    simpa using ((nestedInProof_3 _ A 1).1 x hxc).2 hxp hmonomial (N * ω) (N * k.factorial)
  have hContinuousEqFunProp_2 : Continuous fun θ => x (N * ω + ((N * k.factorial : ℕ) : ℝ) * θ) := hxc.comp (by fun_prop)
  have hFactorialIdentity_4 := univPreimageMem hQ.1 hxc hx0 (N * ω + ((N * k.factorial : ℕ) : ℝ) * 0)
  have hContinuousIdentity_9 : Continuous fun θ => (x (N * ω + ((N * k.factorial : ℕ) : ℝ) * θ)).aevalIdentity_17 :=
    continuous_induced_rng.2 ((continuous_snd.comp continuous_subtype_val).comp hContinuousEqFunProp_2)
  obtain ⟨φ, hφ, -⟩ := ((nestedInProof_5 _ _ Q.R.K Q.R.cocycle).1 _ hContinuousIdentity_9).1
  have hfix := ((hQ.2 _ φ 1 hContinuousEqFunProp_2 hFactorialIdentity_4 hφ hFactorialEqBy_5).1).1 rfl
  have hAllIdentity : ∀ θ : ℝ, orderEqLeadingCoeff (x (N * ω + ((N * k.factorial : ℕ) : ℝ) * θ)).aevalIdentity_17.1 =
      ∏ i, (X - C (y (circleMap 0 (r ^ (N : ℝ)⁻¹) (ω + (k.factorial : ℕ) * θ)) i)) := fun θ => by
    have h := (encardEuclideanGeometry (ω + (k.factorial : ℕ) * θ)).1
    rw [circleMap_zero_pow, hWideBound] at h
    change orderEqLeadingCoeff (x _).1.2 = _
    rw [hx, ← h]
    congr 4
    push_cast
    ring
  obtain ⟨col, ψ, l, hφψ, hmono, htwImpl, hl, hmatchImpl⟩ := hCircleMap_8 k.factorial _ φ hAllIdentity hφ
  have hclosed := orderFilter.twist d (Fin k) _ k.factorial col ψ l (Q.edges _).1.1 (Nat.factorial_pos k)
    (by simp) hmono htwImpl hl (hφψ ▸ hfix)
  obtain ⟨matrixEvalIdentity_3, hCircleMap_6, hcountImpl⟩ := hSystem (x (N * ω + ((N * k.factorial : ℕ) : ℝ) * 0)) (by rw [hx]; exact (hr _).1)
  have hkeyImpl : ∀ p, ∃ i, Q.R.y (x (N * ω + ((N * k.factorial : ℕ) : ℝ) * 0)).aevalIdentity_17 p =
      y (circleMap 0 (r ^ (N : ℝ)⁻¹) ω) i ∧ matrixEvalIdentity_3 p = τ i := fun p => by
    obtain ⟨i, hi⟩ := existsEvalEvalProd ((Q.R.prod _).symm.trans (hAllIdentity 0)) p
    rw [show ((k.factorial : ℕ) : ℝ) * 0 = 0 from mul_zero _, add_zero] at hi
    refine ⟨i, hi, sEqT_3 hCutEqMin.1 ((hCircleMap_6.2 p).2) ?_⟩
    rw [hi]
    exact (encardEuclideanGeometry ω).2 i
  have hValuationIff : ∀ p q, col p = col q ↔ matrixEvalIdentity_3 p = matrixEvalIdentity_3 q := fun p q => by
    obtain ⟨i, hi, hpi⟩ := hkeyImpl p
    obtain ⟨j, hj, hqjImpl⟩ := hkeyImpl q
    rw [hmatchImpl p q i j hi hj, hpi, hqjImpl, hτ i, hτ j]
    exact ⟨fun h => hβ _ (hIntermediateFieldIdentity_4 i) _ (hIntermediateFieldIdentity_4 j) (congrArg Complex.re h), fun h => by rw [h]⟩
  have hnormal : ∀ t < L, (u 0).InlLeadCondition (β t) := fun t ht => by
    refine (hcountImpl t ht).2.2.2 fun w => ?_
    by_cases hp : ∃ p, matrixEvalIdentity_3 p = t
    · obtain ⟨p, rfl⟩ := hp
      have hSumEqZero : (Finset.univ.filter fun i => matrixEvalIdentity_3 i = matrixEvalIdentity_3 p) = elimEqMatrix col p := by
        ext j
        simp [elimEqMatrix, hValuationIff]
      rw [hSumEqZero]
      exact hclosed p w
    · push Not at hp
      have hempty : (Finset.univ.filter fun i => matrixEvalIdentity_3 i = t) = ∅ := by
        ext j
        simp [hp j]
      rw [hempty]
      refine ⟨1, one_pos, ?_⟩
      have h1 : Arithmetic.MilnorWood.Order.cardLeAdd (∅ : Finset (Fin (d + 2))) = 1 := by
        simp [Arithmetic.MilnorWood.Order.cardLeAdd, Arithmetic.MilnorWood.Order.matrixNeNatAbs]
      rw [h1, one_pow]
      exact (orderFilter.cardEqPos d (Fin k) _ w).2.2.1
  apply hn
  intro T
  by_cases hT : ∃ t < L, T = β t
  · obtain ⟨t, ht, rfl⟩ := hT
    exact hnormal t ht
  · push Not at hT
    exact locInProof_62 T hT

theorem orderFilterFilter : ArithmeticCondition_431 := by
  intro orderFilter nestedInProof_5 filterInProof_8 nested nestedInProof_4 nestedInProof_3 subgroupZMod_16 nestedInProof_6 k d Q A Ω v hQ u hu hn hg
  obtain ⟨η, L, a, β, hCutEqMin⟩ := subgroupZMod_16 k (d + 2) (u 0) Q.pos
  have hS := nestedInProof_4 k (d + 2)
  have hgood : ∀ (κ : ℂ) (w : ComputableIrreducibleCondition k (d + 2)), κ ≠ 0 → ((ComputableIrreducibleCondition.evalIff κ w).ValuationCondition ↔ w.ValuationCondition) := fun κ w hκ =>
    ((hS.2 w κ).2.2.2.1 hκ).2.2
  have hκ : Complex.exp (η * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have pairInProof_27 : AnalyticAt ℂ (fun s : ℂ => (Complex.exp (η * Complex.I), u s)) 0 :=
    AnalyticAt.prod analyticAt_const hu
  have hu' : AnalyticAt ℂ (fun s => ComputableIrreducibleCondition.evalIff (Complex.exp (η * Complex.I)) (u s)) 0 :=
    AnalyticAt.comp (g := fun w : ℂ × ComputableIrreducibleCondition k (d + 2) => ComputableIrreducibleCondition.evalIff w.1 w.2)
      (f := fun s : ℂ => (Complex.exp (η * Complex.I), u s)) (hS.1 _ trivial) pairInProof_27
  have hn' : ¬(ComputableIrreducibleCondition.evalIff (Complex.exp (η * Complex.I)) (u 0)).SubMatrixLowRelEqCases := fun h =>
    hn ((((hS.2 (u 0) _).2.2.2.1 hκ).2.1).1 h)
  have hg' : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (ComputableIrreducibleCondition.evalIff (Complex.exp (η * Complex.I)) (u s)).ValuationCondition :=
    hg.mono fun s hs => (hgood _ _ hκ).2 hs
  have hA := circleMapIdentity_6 orderFilter nestedInProof_5 filterInProof_8 nested nestedInProof_3 nestedInProof_6 Q A Ω v hQ _ hu' hn' hg'
    hCutEqMin
  have hE : ∀ᶠ s in 𝓝 (0 : ℂ), ContinuousAt u s := hu.eventually_analyticAt.mono fun s hs => hs.continuousAt
  filter_upwards [hA, circleMapInProof hE] with r hr hc x g hx0 hx hmonomial hg1
  subst hg1
  have hxc := continuousInProof_49 hx hc
  let H : ℝ × ℝ → ValuationCondition k (d + 2) := fun p =>
    ⟨ComputableIrreducibleCondition.evalIff (Complex.exp ((p.2 * η : ℝ) * Complex.I)) (x p.1).1,
      (hgood _ _ (Complex.exp_ne_zero _)).2 (x p.1).2⟩
  have hHc : Continuous H := by
    refine continuous_induced_rng.2 ?_
    change Continuous ((fun w : ℂ × ComputableIrreducibleCondition k (d + 2) => ComputableIrreducibleCondition.evalIff w.1 w.2) ∘
      fun p : ℝ × ℝ => (Complex.exp ((p.2 * η : ℝ) * Complex.I), (x p.1).1))
    exact hS.1.continuous.comp (by fun_prop)
  have hAddIdentity_20 : ∀ t, H (2 * Real.pi, t) = H (0, t) := fun t => by
    have h := periodicInProof_3 hx 0
    rw [zero_add] at h
    simp only [H, h]
  have hH0 : (fun θ => H (θ, 0)) = x := funext fun θ => Subtype.ext (by simp [H, (hS.2 _ 1).1])
  have hHmonomialIdentity := (nestedInProof_3 _ A 1).2 H hHc hAddIdentity_20 (hH0 ▸ hmonomial)
  have hMulNeZeroDistinct : H (0, 1) ∈ Ω := univPreimageMem hQ.1 (f := fun t => H (0, t))
    (hHc.comp (by fun_prop)) (a := 0) (by simpa only [hH0] using congrFun hH0 0 ▸ hx0) 1
  exact hr (fun θ => H (θ, 1)) hMulNeZeroDistinct (fun θ => by simp [H, hx]) hHmonomialIdentity

end Arithmetic.MilnorWood.RootMonodromy
