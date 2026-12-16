import P.ShafarevichVarieties.CompactComplexManifolds.Regular
import P.ShafarevichVarieties.CompactComplexManifolds.AevalIdentity

noncomputable section
open Filter Topology Complex MeasureTheory
namespace ProjectiveVarieties.Hodge

theorem decayLogPosMap : MatrixConditionSubmonoidSingleData → SubmonoidIsLocalizationCondition → SubmonoidConditionRepCondition → SubmonoidConditionSourceCondition → PairPtsCondition := by
  intro l d1 d2 d3 n V _ _ _ G Z
  obtain ⟨c1, -, c3Impl, ofNatCond, -⟩ := d1 n Z
  obtain ⟨-, t2, t3Impl, univPiFinset, -⟩ := d3 n V G Z
  obtain ⟨g1, g2, -, -, decayLog, -⟩ := l.G2 n V G
  have sσ := univPiFinset (fun x => G.σ (Z.g x)) (by simp)
  have gp := fun x => (l.EvalEvalCondition n).2.1 _ (Z.pos x)
  have g0Impl : ∀ x, (Z.g x).det ≠ 0 := fun x z => (gp x).1.ne' (by rw [z, zero_re])
  have aevalIff_2 : ∀ (u v : Z.M → V) (c : EtaleCoordinates n Z.M) y, G.q (G.rep u c y) (G.rep v c y) = ((toP c y).det : ℝ) * G.q (u (c.symm y)) (v (c.symm y)) := fun u v c y => decayLog _ _ _
  have continuousGtFderiv : ∀ c : EtaleCoordinates n Z.M, SourceChartAtCondition_2 c → ∀ y ∈ c.target, ContinuousAt (fun z => (toP c z).det * (Z.g (c.symm z)).det.re) y := fun c s y m => by
    obtain ⟨c', h, m', -⟩ := sσ (c.symm y)
    have a := (ofNatCond c c' s (c1 c' h).1 _ ⟨c.map_target m, m'⟩).1
    rw [c.right_inv m] at a
    have b : ContinuousAt (pullToP Z.g c') (c' (c.symm y)) :=
      continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => ((t3Impl c' h _ (c'.map_source m')).2.1 j k).continuousAt
    have b1Impl : ContinuousAt (fun z => (algebraicIndependentEqZero c c' z).det) y := ContinuousLinearMap.continuous_det.continuousAt.comp (a.continuousAt_fderiv (by simp))
    have b2Impl : ContinuousAt (fun z => (pullToP Z.g c' (c' (c.symm z))).det.re) y :=
      (continuous_re.comp continuous_id.matrix_det).continuousAt.comp (ContinuousAt.comp (f := c' ∘ c.symm) b a.continuousAt)
    refine (b1Impl.mul b2Impl).congr ?_
    filter_upwards [c.open_target.mem_nhds m, (c.continuousAt_symm m).eventually (c'.open_source.mem_nhds m')] with z z1Impl z2Impl
    have e := (ofNatCond c c' s (c1 c' h).1 _ ⟨c.map_target z1Impl, z2Impl⟩).2.2.1
    rw [c.right_inv z1Impl] at e
    have e' : (toP c z).det = (toP c' (c' (c.symm z))).det * (algebraicIndependentEqZero c c' z).det := by
      rw [e]
      exact LinearMap.det_comp _ _
    show (algebraicIndependentEqZero c c' z).det * (pull _ _).det.re = _
    rw [(((l.EvalEvalCondition n).1 _ ((c1 c' h).2 _ (c'.map_source z2Impl)).1).2.2.2.2.2 _).2.2.1, c'.left_inv z2Impl, re_ofReal_mul, e']
    ring
  refine ⟨fun u v injectiveIdentity mvPolynomialInProof_9 => ?_, fun c K s k sub => ?_⟩
  · have cF : Continuous fun x => G.q (u x) (v x) / (Z.g x).det := continuous_iff_continuousAt.2 fun x => by
      obtain ⟨c, h, m, -⟩ := injectiveIdentity x
      have s := (c1 c h).1
      have m' := c.map_source m
      have a : ContinuousAt (fun y => G.q (G.rep u c y) (G.rep v c y) / (((toP c y).det * (Z.g (c.symm y)).det.re : ℝ) : ℂ)) (c x) :=
        ((G.q.continuous.continuousAt.comp (((d2 n V G Z).2.2.1 u injectiveIdentity).2 c s _ m').1.continuousAt).clm_apply (((d2 n V G Z).2.2.1 v mvPolynomialInProof_9).2 c s _ m').1.continuousAt).div
          (continuous_ofReal.continuousAt.comp (continuousGtFderiv c s _ m')) (ofReal_ne_zero.2 (mul_pos (c3Impl c s _ m').2.2 (gp _).1).ne')
      refine (a.comp (c.continuousAt m)).congr ?_
      filter_upwards [c.open_source.mem_nhds m] with z z1Impl
      rw [Function.comp_apply, aevalIff_2, c.left_inv z1Impl, ofReal_mul, ← (gp z).2.1, mul_div_mul_left _ _ (ofReal_ne_zero.2 (c3Impl c s _ (c.map_source z1Impl)).2.2.ne')]
    refine ⟨cF, fun μ hμ c s A a m => (hμ.2.2 c s _ cF A a m).trans (congrArg _ (funext fun y => ?_))⟩
    rw [aevalIff_2, mul_assoc, mul_div_cancel₀ _ (g0Impl _)]
  have e : ∀ y ∈ K, ∀ u : Z.M → V, (G.q (G.rep u c y) (G.toPChartAt (fun x => G.σ (Z.g x)) c y (G.rep u c y))).re =
      (toP c y).det * (G.q (u (c.symm y)) (G.σ (Z.g (c.symm y)) (u (c.symm y)))).re := fun y m u => by
    rw [← ((t2 c s y (sub m)).1 _).2.1 u, aevalIff_2, re_ofReal_mul]
  obtain ⟨C, C0, h⟩ := hMap_37.aevalIdentity_5 G.q k (S := G.toPChartAt (fun x => G.σ (Z.g x)) c) (fun y m => (((t2 c s y (sub m)).1 _).1 sσ).continuousAt.continuousWithinAt)
    (fun y m => (continuousGtFderiv c s y (sub m)).continuousWithinAt) (fun y m => mul_pos (c3Impl c s y (sub m)).2.2 (gp _).1) fun y m r tendstoGtAtTop => by
      have a : G.rep (fun _ : Z.M => G.Γ (chartAtInProof c y) r) c y = r := by
        show (G.Γ (toP c y) * G.Γ (chartAtInProof c y)) r = r
        rw [← g2, (c3Impl c s y (sub m)).2.1, g1]
        rfl
      have b := e y m fun _ => G.Γ (chartAtInProof c y) r
      rw [a] at b
      rw [b]
      exact mul_pos (c3Impl c s y (sub m)).2.2 ((l.AddValuationCondition n V G _ (Z.pos _)).2.2.1 _ fun z => tendstoGtAtTop (a.symm.trans ((congrArg (G.Γ (toP c y)) z).trans (map_zero _))))
  refine ⟨C, C0, fun y m => ⟨fun u => ?_, (h y m).2⟩⟩
  have := (h y m).1 (G.rep u c y)
  rw [e y m, mul_div_mul_left _ _ (c3Impl c s y (sub m)).2.2.ne', ← div_ofReal_re, ← (gp _).2.1] at this
  exact this

end ProjectiveVarieties.Hodge
