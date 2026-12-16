import P.ShafarevichVarieties.CompactComplexManifolds.Regular
import P.ShafarevichVarieties.CompactComplexManifolds.Add

noncomputable section
open Filter Topology Complex
open scoped ContDiff
open SmoothHypersurfaces SmoothHypersurfaces.Hodge

namespace ProjectiveVarieties.Hodge

theorem repCondition_2 : MatrixConditionSubmonoidSingleData → SubmonoidIsLocalizationCondition → SubmonoidConditionRepCondition → SubmonoidConditionSourceCondition → SubmonoidEtaleCoordinatesCondition_3 → PairPtsCondition → ContinuousEtaleCoordinatesCondition → RepCondition := by
  intro L D1 D2 MatrixIntermediateFieldCondition_2 _ hMap_37 hMap_22 n V _ _ _ G Z K
  obtain ⟨-, r2, addBound, -⟩ := D2 n V G Z
  obtain ⟨t1, t2, t3Impl, univPiFinset, -⟩ := MatrixIntermediateFieldCondition_2 n V G Z
  have hs : ∀ x : Z.M, SourceChartAtCondition_2 (chartAt (E n) x) := fun x => ((D1 n Z).1 _ (Z.differentiableAtGtTop x)).1
  have smImpl : ∀ s, SourceContDiffAtCondition_2 (G.rep (K.ι s)) := fun s => (K.range _).1 ⟨s, rfl⟩
  have oneMemPow : ∀ a, SourceContDiffAtCondition_2 (G.toPChartAt a) → K.SubmoduleCondition_5 (K.optionEquivLeftEqAeval_3 a) a := fun a h => by
    obtain ⟨ε, e0, b⟩ := repCondition.existsValuationSubringAlgebraMap (f := fun u : Z.M → V => idealEqLog G Z fun x => a x (u x)) (g := idealEqLog G Z) (fun _ _ => Real.sqrt_nonneg _) fun x₀ => by
      obtain ⟨A, m, s, k⟩ := local_compact_nhds (chart_target_mem_nhds (E n) x₀)
      obtain ⟨C, C0, hC⟩ := (hMap_37 n V G Z).2 _ A (hs x₀) k s
      obtain ⟨B, hB⟩ := k.exists_bound_of_continuousOn (f := G.toPChartAt a (chartAt (E n) x₀)) fun y w =>
        (((t2 _ (hs x₀) y (s w)).1 a).1 h).continuousAt.continuousWithinAt
      refine ⟨C * (B * C), ?_⟩
      filter_upwards [chart_source_mem_nhds (E n) x₀, ((chartAt (E n) x₀).continuousAt (mem_chart_source _ x₀)).preimage_mem_nhds m] with x w v u
      have h1 := ((hC _ v).1 fun x => a x (u x)).2
      have h2 := ((hC _ v).1 u).1
      rw [(chartAt (E n) x₀).left_inv w] at h1 h2
      rw [((t2 _ (hs x₀) _ (s v)).1 a).2.1 u] at h1
      rw [mul_assoc, mul_assoc]
      exact h1.trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_of_opNorm_le_of_le _ (hB _ v) h2) C0.le)
    exact repCondition.modelDifPos (repCondition.mk (fun s => r2 _ (repCondition.ev (fun c y => G.toPChartAt a c y (G.rep (K.ι s) c y)) hs fun c w y m =>
      ⟨repCondition.eNNRealIdentity (((t2 c w y m).1 a).1 h) ((addBound _ (smImpl s)).2 c w y m).1, ((t2 c w y m).1 a).2.1 _⟩)) fun s s' e => (hMap_22 n V G Z K).2.1 s s' ε e0 fun x => by rw [e]; exact b _ x)
  have spanToList := univPiFinset (fun _ => G.N) (by simp)
  have linearMapFstAdd := univPiFinset (fun x => G.L (Z.g x)) (by simp)
  have hContinuousLinearMap := univPiFinset (fun x => G.Λ (Z.g x)) (by simp)
  have matrixInProof_63 : K.SubmoduleCondition_5 K.P.N fun _ => G.N := oneMemPow _ spanToList
  have tMembership : K.SubmoduleCondition_5 K.P.T fun x => G.T (Z.g x) := repCondition.add matrixInProof_63 (repCondition.smul I (repCondition.intermediateFieldGt (oneMemPow _ linearMapFstAdd) (oneMemPow _ hContinuousLinearMap)))
  have hAevalTowerC : K.SubmoduleCondition_5 K.P.σ fun x => G.σ (Z.g x) := repCondition.argInl tMembership
  refine ⟨oneMemPow, fun X a h => repCondition.toPIdentity (repCondition.modelDifPos ⟨X, h⟩) h, fun u h => ?_, fun y m => ?_, hAevalTowerC, tMembership, fun X a f => repCondition.polynomialIdentity_3 f, fun s s' => ?_, fun c s w y m => ?_⟩
  · rw [ModelInProof.natDegreeIdentity, dif_pos ((K.range u).2 h)]
    exact ((K.range u).2 h).choose_spec
  · induction m using Algebra.adjoin_induction with
    | mem y m =>
      rcases m with rfl | rfl | rfl
      exacts [⟨_, spanToList, matrixInProof_63⟩, ⟨_, linearMapFstAdd, oneMemPow _ linearMapFstAdd⟩, ⟨_, hContinuousLinearMap, oneMemPow _ hContinuousLinearMap⟩]
    | algebraMap r => exact ⟨_, t1 _ (repCondition.ev (fun _ _ => r • 1) hs fun c w y m => ⟨contDiffAt_const, by rw [repCondition.smulApplyMulSmulCommEq, (t2 c w y m).2.1]⟩), repCondition.coeffEqSupport r⟩
    | add x y _ _ u v =>
      obtain ⟨a, a1, a2⟩ := u
      obtain ⟨b, b1Impl, b2Impl⟩ := v
      exact ⟨_, t1 _ (repCondition.ev (fun c y => G.toPChartAt a c y + G.toPChartAt b c y) hs fun c w y m => ⟨(((t2 c w y m).1 a).1 a1).add (((t2 c w y m).1 b).1 b1Impl), repCondition.addIdentity_113 c y⟩), repCondition.add a2 b2Impl⟩
    | mul x y _ _ u v =>
      obtain ⟨a, a1, a2⟩ := u
      obtain ⟨b, b1Impl, b2Impl⟩ := v
      exact ⟨_, t1 _ (repCondition.ev (fun c y => G.toPChartAt a c y * G.toPChartAt b c y) hs fun c w y m =>
        ⟨repCondition.coeffMemW (((t2 c w y m).1 a).1 a1) (((t2 c w y m).1 b).1 b1Impl), ((t2 c w y m).1 a).2.2 b⟩), repCondition.mul a2 b2Impl⟩
  · refine (K.inner s _).trans (congrArg _ (funext fun x => ?_))
    rw [hAevalTowerC s' x]
    exact congrArg (fun v => G.q (K.ι s x) v / _) (DFunLike.congr_fun ((L.A1 _ n (G.T (Z.g x))).2.2.1 (L.AddValuationCondition n V G _ (Z.pos x)).1).2.2.2.2.1 (K.ι s' x))
  · have w' := ((D1 n Z).1 c w).1
    have d : ∀ t, G.rep (K.ι (K.d t)) c y = G.contDiffAtInProof (G.rep (K.ι t) c) y := fun t => by rw [K.d_eq, ((addBound _ (smImpl t)).2 c w' y m).2]
    have e : ∀ t, ∀ z ∈ c.target, G.rep (K.ι (K.P.N t)) c z = G.N (G.rep (K.ι t) c z) := fun t z k => by
      rw [funext (matrixInProof_63 t), ((t2 c w' z k).1 fun _ => G.N).2.1, (t3Impl c w z k).2.2.1]
    refine repCondition.mulMemOfReal c s y (d s) ?_
    rw [e _ y m, d, d]
    exact repCondition.mulEqZero (fun j => ((L.MvPolynomialIdealCondition n V G).2.2.2.2.2.2.1 j).imp id And.left) (((addBound _ (smImpl s)).2 c w' y m).1.differentiableAt (by simp))
      (mem_of_superset (c.open_target.mem_nhds m) (e s))

end ProjectiveVarieties.Hodge
