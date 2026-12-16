import P.MilnorWoodMethod.RootMonodromy.Curves

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace Arithmetic.MilnorWood.MarkedCurves.InjectiveElimCondition
open _root_.Arithmetic.MilnorWood.Order TranspositionSystems RootMonodromy Complex

private theorem circleMapInProof {P : ℂ → Prop} (h : ∀ᶠ s in 𝓝 (0 : ℂ), P s) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ θ, P (circleMap 0 r θ) := by
  obtain ⟨δ, hδ, hP⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr θ
  apply hP
  rw [dist_zero_right, norm_circleMap_zero, abs_of_pos hr.1]
  exact hr.2

private theorem circleMapEqExp {r : ℝ} (hr : 0 < r) (θ : ℝ) (e : ℤ) :
    circleMap 0 r θ ^ e = exp (((e * Real.log r : ℝ) : ℂ) + ((e * θ : ℝ) : ℂ) * I) := by
  have h : circleMap 0 r θ = exp ((Real.log r : ℂ) + (θ : ℂ) * I) := by
    rw [circleMap, zero_add, exp_add, ← ofReal_exp, Real.exp_log hr]
  rw [h, ← exp_int_mul]
  push_cast
  ring_nf

private theorem expIdentity_98 (z : ℂ) (n : ℤ) :
    exp (z + n * (2 * Real.pi * I)) = exp z := by
  rw [exp_add, exp_int_mul_two_pi_mul_I, mul_one]

private theorem mulAutIdentity {d m : ℕ} {φ : MulAut (Order.DualNumberInProof d)}
    (h : GenColCondition (fun _ => 0) m φ) : φ = MulAut.conj ((cardLeAdd Finset.univ ^ m)⁻¹) := by
  have hb : ∀ i, elimEqMatrix (fun _ : Fin d => 0) i = Finset.univ := fun i => by ext; simp [elimEqMatrix]
  have hφ : φ.toMonoidHom = (MulAut.conj ((cardLeAdd Finset.univ ^ m)⁻¹)).toMonoidHom := by
    apply PresentedGroup.ext
    intro i
    have hi := h i
    simp only [hb, gen] at hi
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
    exact hi
  exact MulEquiv.ext fun w => DFunLike.congr_fun hφ w

theorem curvesCondition_18 : CurvesCondition_16 := by
  intro fieldEqCorollaries curvesCondition curvesCondition_4 curvesCondition_5 curvesCondition_3 curvesCondition_10 curvesCondition_2 curvesCondition_12 k d n Q A Ω v
    hR u e hu hcusp
  have hscImpl := curvesCondition_4 k (d + 2) n
  have evalEqNatDegree : Continuous fun w : ℂ × TopologicalSpaceCarrier k (d + 2) n => w.2.evalIff w.1 :=
    continuousOn_univ.1 hscImpl.1.continuousOn
  have hallImpl : Continuous Q.all := (curvesCondition_5 k d n Q).1
  obtain ⟨η, L, a, β, hCutEqMin⟩ := curvesCondition_3 k (d + 2) n (u 0) Q.pos
  obtain ⟨u', hu'⟩ : ∃ u' : ℂ → TopologicalSpaceCarrier k (d + 2) n, u' = fun s => (u s).evalIff (exp (η * I)) :=
    ⟨_, rfl⟩
  have hCoeffEqHu : ContinuousAt u' 0 := by
    rw [hu']
    exact ContinuousAt.comp (g := fun w : ℂ × TopologicalSpaceCarrier k (d + 2) n => w.2.evalIff w.1)
      (f := fun s => (exp (η * I), u s)) evalEqNatDegree.continuousAt (continuousAt_const.prodMk hu.continuousAt)
  have hCircleMap_2 : ¬TopologicalSpaceCarrier.TopologicalSpaceCondition u' := fun h =>
    hcusp ((hscImpl.2 (u 0) (exp (η * I))).2.2.2 (norm_exp_ofReal_mul_I η) u (hu' ▸ h))
  have hEval_5 : ArithmeticGeneratorsCondition (u' 0) L a β := by rw [hu']; exact hCutEqMin
  obtain ⟨O, hO, hcols⟩ := curvesCondition_2 k d n Q (u' 0) L a β hEval_5
  have hoff := curvesCondition_12 k d n Q u' L a β v hCoeffEqHu hEval_5 hCircleMap_2
  filter_upwards [circleMapInProof hu.eventually_analyticAt,
    circleMapInProof (hCoeffEqHu.eventually_mem hO), circleMapInProof hoff,
    self_mem_nhdsWithin] with r han hinImpl selfMemNhdsWithin (hr : 0 < r)
  intro x g hx0 hx hmonomial
  have hgood : ∀ θ, (u (circleMap 0 r θ)).ValuationCondition := fun θ => by
    have h := (x θ).2
    rw [hx θ] at h
    exact ((hscImpl.2 _ _).2.2.1 (zpow_ne_zero e (circleMap_ne_center hr.ne'))).2.1.1 h
  have encardEuclideanGeometry : Continuous fun θ => u (circleMap 0 r θ) :=
    continuous_iff_continuousAt.2 fun θ =>
      ContinuousAt.comp (g := u) (f := circleMap 0 r) (han θ).continuousAt
        (continuous_circleMap 0 r).continuousAt
  obtain ⟨V, hV, hVc⟩ : ∃ V : ℂ → ℝ → AtTopMeasureCondition k (d + 2) n,
      (∀ z θ, (V z θ).1 = (u (circleMap 0 r θ)).evalIff (exp z)) ∧
        Continuous fun p : ℂ × ℝ => V p.1 p.2 :=
    ⟨fun z θ => ⟨_, ((hscImpl.2 _ _).2.2.1 (exp_ne_zero z)).2.1.2 (hgood θ)⟩, fun _ _ => rfl,
      (Continuous.comp (g := fun w : ℂ × TopologicalSpaceCarrier k (d + 2) n => w.2.evalIff w.1)
        (f := fun p : ℂ × ℝ => (exp p.1, u (circleMap 0 r p.2))) evalEqNatDegree
        ((continuous_exp.comp continuous_fst).prodMk (encardEuclideanGeometry.comp continuous_snd))).subtype_mk _⟩
  have hVeqImpl : ∀ z z' θ θ', exp z = exp z' → circleMap 0 r θ = circleMap 0 r θ' →
      V z θ = V z' θ' :=
    fun z z' θ θ' h h' => Subtype.ext (by rw [hV, hV, h, h'])
  have hexpImpl : ∀ (z z' : ℂ) (n : ℤ), z = z' + n * (2 * Real.pi * I) → exp z = exp z' := by
    rintro z z' n rfl
    exact expIdentity_98 z' n
  have hCircleMapIdentity_4 : ∀ θ, circleMap 0 r (θ + 2 * Real.pi) = circleMap 0 r θ := periodic_circleMap 0 r
  let H : ℝ × ℝ → AtTopMeasureCondition k (d + 2) n := fun p =>
    V ((((1 - p.2) * ((e : ℝ) * Real.log r) : ℝ) : ℂ) + (((e : ℝ) * p.1 + p.2 * η : ℝ) : ℂ) * I) p.1
  let valuationCondition_97 : ℝ × ℝ → AtTopMeasureCondition k (d + 2) n := fun p => V ((((e : ℝ) * p.1 + η : ℝ) : ℂ) * I) p.2
  have hHc : Continuous H := hVc.comp (f := fun p : ℝ × ℝ =>
    ((((1 - p.2) * ((e : ℝ) * Real.log r) : ℝ) : ℂ) + (((e : ℝ) * p.1 + p.2 * η : ℝ) : ℂ) * I, p.1))
    (by fun_prop)
  have hXc : Continuous valuationCondition_97 :=
    hVc.comp (f := fun p : ℝ × ℝ => ((((e : ℝ) * p.1 + η : ℝ) : ℂ) * I, p.2)) (by fun_prop)
  have hH0 : ∀ θ, H (θ, 0) = x θ := fun θ => Subtype.ext (by
    show (V _ θ).1 = (x θ).1
    rw [hV, hx θ, circleMapEqExp hr θ e]
    congr 2
    push_cast
    ring)
  have hAddIdentity_20 : ∀ t, H (2 * Real.pi, t) = H (0, t) := fun t =>
    hVeqImpl _ _ _ _ (hexpImpl _ _ e (by push_cast; ring)) (by rw [← zero_add (2 * Real.pi)]; exact hCircleMapIdentity_4 0)
  have expInProof_149 : ∀ θ, H (θ, 1) = valuationCondition_97 (θ, θ) := fun θ =>
    hVeqImpl _ _ _ _ (by congr 1; push_cast; ring) rfl
  have hHmonomialIdentity : ContinuousCondition A (fun θ => valuationCondition_97 (θ, θ)) g := by
    have h := (fieldEqCorollaries.nestedInProof_3 _ A g).2 H hHc hAddIdentity_20
      (by rw [show (fun θ => H (θ, 0)) = x from funext hH0]; exact hmonomial)
    rwa [show (fun θ => H (θ, 1)) = fun θ => valuationCondition_97 (θ, θ) from funext expInProof_149] at h
  have hMulNeZeroDistinct : valuationCondition_97 (0, 0) ∈ Ω := by
    have hTendstoEqProdMkNhds : Continuous fun t : ℝ => H (0, t) :=
      hHc.comp (f := fun t : ℝ => ((0 : ℝ), t)) (by fun_prop)
    have hsub := (isPreconnected_range hTendstoEqProdMkNhds).subset_isClopen hR.1 ⟨x 0, ⟨0, hH0 0⟩, hx0⟩
    rw [← expInProof_149 0]
    exact hsub ⟨1, rfl⟩
  have differentiableAtGtTop := fieldEqCorollaries.nestedInProof_5 (SubmoduleColIdentityCondition (d + n + 2)) (MulAut (Order.DualNumberInProof (d + n + 2))) Q.R'.K
    Q.R'.cocycle
  let y1Impl : ℝ → SubmoduleColIdentityCondition (d + n + 2) := fun θ => Q.all (V (((θ + η : ℝ) : ℂ) * I) 0)
  have hContinuousIdentity_11 : Continuous y1Impl :=
    hallImpl.comp (hVc.comp (f := fun θ : ℝ => (((θ + η : ℝ) : ℂ) * I, (0 : ℝ))) (by fun_prop))
  have hPeriodicIdentity_3 : Function.Periodic y1Impl (2 * Real.pi) := fun θ =>
    congrArg Q.all (hVeqImpl _ _ _ _ (hexpImpl _ _ 1 (by push_cast; ring)) rfl)
  obtain ⟨g1, hg1⟩ := (differentiableAtGtTop.1 y1Impl hContinuousIdentity_11).1.exists
  have hy1 : ∀ θ : ℝ,
      (V (((θ + η : ℝ) : ℂ) * I) 0).1 = (V (((0 + η : ℝ) : ℂ) * I) 0).1.evalIff (exp (θ * I)) :=
    fun θ => by
      rw [hV, hV, ← (hscImpl.2 _ _).2.1, ← exp_add]
      congr 2
      push_cast
      ring
  have hAlgebraMapIdentity_20 := curvesCondition k (d + 2) n (d + n + 2) Q.pos (by omega)
  have hByIdentity_186 : GenColCondition (fun _ => 0) k g1 := by
    refine fieldEqCorollaries.nestedInProof_15 (d + n + 2) Q.R' y1Impl (fun _ => 0) (fun _ => 0) k g1 hContinuousIdentity_11
      monotone_const (fun _ _ _ => rfl) (fun _ _ h => absurd h (lt_irrefl 0)) (fun θ => ?_) hg1
    have h0 : orderEqLeadingCoeff (valuationLtOne_7 (d + n + 2) (V (((0 + η : ℝ) : ℂ) * I) 0).1) =
        ∏ i, (X - C (Q.R'.y (y1Impl 0) i)) := by
      rw [← Q.all_eq]
      exact Q.R'.prod (y1Impl 0)
    show orderEqLeadingCoeff (Q.all (V (((θ + η : ℝ) : ℂ) * I) 0)).1 = _
    rw [Q.all_eq, hy1 θ, (hAlgebraMapIdentity_20.2 _).2.2 _ _ h0]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← exp_nat_mul]
    simp only [zero_add, sub_zero, mul_assoc]
  have hCircleMap := mulAutIdentity hByIdentity_186
  have matrixZMod_46 : OpensDifferentiableAtToMulData Q.R'.K (fun θ => Q.all (valuationCondition_97 (θ, 0))) (g1 ^ e) := (differentiableAtGtTop.1 y1Impl hContinuousIdentity_11).2 g1 hPeriodicIdentity_3 hg1 e
  have varsX_4 : Continuous fun θ : ℝ => valuationCondition_97 (0, θ) :=
    hXc.comp (f := fun θ : ℝ => ((0 : ℝ), θ)) (by fun_prop)
  obtain ⟨g', hg'⟩ := (differentiableAtGtTop.1 (fun θ => Q.all (valuationCondition_97 (0, θ))) (hallImpl.comp varsX_4)).1.exists
  have hCircleMapIdentity_3 : ∀ θ, (valuationCondition_97 (0, θ)).1 = u' (circleMap 0 r θ) := fun θ => by
    show (V _ θ).1 = _
    rw [hV, hu']
    dsimp only
    congr 2
    push_cast
    ring
  obtain ⟨col, hcol⟩ := (hcols (valuationCondition_97 (0, 0)) (by rw [hCircleMapIdentity_3]; exact hinImpl 0)).1
  have hfix := curvesCondition_10 (d + n + 2) Q.R' (fun θ => Q.all (valuationCondition_97 (0, θ))) L a col g' hCutEqMin.1.1
    (hallImpl.comp varsX_4) (fun θ => (hcols (valuationCondition_97 (0, θ)) (by rw [hCircleMapIdentity_3]; exact hinImpl θ)).1) hcol hg'
  have huniv : g' (cardLeAdd Finset.univ) = cardLeAdd Finset.univ := by
    have h := (hfix L).1
    rwa [show (Finset.univ.filter fun i => col i ≤ L) = Finset.univ from
      Finset.filter_true_of_mem fun i _ => (hcol.2 i).1.le] at h
  have hdescInProof := differentiableAtGtTop.2 (fun p => Q.all (valuationCondition_97 p)) (g1 ^ e) g' (hallImpl.comp hXc)
    (fun p => congrArg Q.all (hVeqImpl _ _ _ _
      (hexpImpl _ _ e (by simp only [Prod.fst_add]; push_cast; ring)) (by simp)))
    (fun p => congrArg Q.all (hVeqImpl _ _ _ _ (by simp)
      (by simp only [Prod.snd_add]; exact hCircleMapIdentity_4 p.2))) matrixZMod_46 hg'
  obtain ⟨l, t, hw⟩ := selfMemNhdsWithin 0 (valuationCondition_97 (0, 0)) col (hCircleMapIdentity_3 0) hcol
  refine (hR.2 (fun θ => valuationCondition_97 (θ, θ)) (g' * g1 ^ e) g
    (hXc.comp (f := fun θ : ℝ => (θ, θ)) (by fun_prop)) hMulNeZeroDistinct hdescInProof.2 hHmonomialIdentity).2 _ e hw ?_
  have hY : g' ((cardLeAdd Finset.univ ^ k)⁻¹ ^ e) = (cardLeAdd Finset.univ ^ k)⁻¹ ^ e := by
    rw [map_zpow, map_inv, map_pow, huniv]
  have hW : g' (cardLeAdd Finset.univ ^ l * cardLeAdd {p | col p ≤ t}) =
      cardLeAdd Finset.univ ^ l * cardLeAdd {p | col p ≤ t} := by
    rw [map_mul, map_pow, huniv, (hfix t).1]
  have hpowImpl : (cardLeAdd (Finset.univ : Finset (Fin (d + n + 2))) ^ k)⁻¹ ^ e =
      (cardLeAdd Finset.univ ^ ((k : ℤ) * e))⁻¹ := by
    rw [inv_zpow, zpow_mul, zpow_natCast]
  rw [MulAut.mul_apply, hCircleMap, ← map_zpow, MulAut.conj_apply, map_mul, map_mul, map_inv, hY, hW,
    hpowImpl, inv_inv]

end Arithmetic.MilnorWood.MarkedCurves.InjectiveElimCondition
