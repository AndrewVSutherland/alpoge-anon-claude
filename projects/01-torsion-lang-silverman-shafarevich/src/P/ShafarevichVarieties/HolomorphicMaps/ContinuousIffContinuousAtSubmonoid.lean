import P.ShafarevichVarieties.HolomorphicMaps.ValuationSubringMatrixConditionData
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace ProjectiveVarieties.Hodge
namespace hMap_68
variable {n : ℕ}

theorem pullIdentity_5 (A : E n →L[ℝ] E n) (g g' : FlipCondition n) (a : ℂ) : pull A (g + a • g') = pull A g + a • pull A g' := by
  simp only [pull, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem repIdentity_2 {Z : submonoidInProof_2 n} (g g' : Z.M → FlipCondition n) (a : ℂ) (c : EtaleCoordinates n Z.M) (y : E n) :
    pullToP (fun x => g x + a • g' x) c y = pullToP g c y + a • pullToP g' c y := pullIdentity_5 _ _ _ _

theorem matrixIdentity_3 (C : MvPolynomialEvalCondition_2) {Z : submonoidInProof_2 n} (g g' : Z.M → FlipCondition n) {c : EtaleCoordinates n Z.M} (hc : SourceChartAtCondition c) {x : Z.M} (hx : x ∈ c.source) :
    (pullToP g c (c x)).det.re / (pullToP g' c (c x)).det.re = (g x).det.re / (g' x).det.re := by
  obtain ⟨-, -, -, -, -, addLePow_2⟩ := (C.EvalEvalCondition n).1 _ (((C.D1 n Z).1 c hc).2 _ (c.map_source hx)).1
  have pos : 0 < (toP c (c x)).det := ((C.D1 n Z).2.2.1 c ((C.D1 n Z).1 c hc).1 _ (c.map_source hx)).2.2
  rw [pullToP, pullToP, c.left_inv hx, (addLePow_2 _).2.2.1, (addLePow_2 _).2.2.1, re_ofReal_mul, re_ofReal_mul, mul_div_mul_left _ _ pos.ne']

end hMap_68

theorem continuousIffContinuousAtSubmonoid : MvPolynomialEvalCondition_2 → SubmonoidEtaleCoordinatesCondition_2 := fun C n Z γ h => by
  refine continuous_iff_continuousAt.2 fun q => ?_
  obtain ⟨c, hc, hx, hγ⟩ := h q.2
  obtain ⟨m, ⟨G⟩⟩ := C.submonoidInProof n
  obtain ⟨p, s, -⟩ := (C.MatrixIntermediateFieldCondition_2 n _ G Z).2.2.1 c hc _ (c.map_source hx)
  have h1 : ContinuousAt (pullToP Z.g c) (c q.2) :=
    continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => (s j k).continuousAt
  have h2 : ContinuousAt (fun q : ℝ × Z.M => c q.2) q :=
    ContinuousAt.comp (g := c) (c.continuousAt hx) continuous_snd.continuousAt
  have h0 : Continuous fun g : FlipCondition n => g.det.re := Complex.continuous_re.comp continuous_id.matrix_det
  have h3 : ContinuousAt (fun q : ℝ × Z.M => pullToP Z.g c (c q.2)) q :=
    ContinuousAt.comp (g := pullToP Z.g c) (f := fun q : ℝ × Z.M => c q.2) h1 h2
  have h4 : ContinuousAt (fun q : ℝ × Z.M => pullToP γ c (c q.2)) q :=
    ContinuousAt.comp (g := pullToP γ c) (f := fun q : ℝ × Z.M => c q.2) hγ h2
  have h5 : ContinuousAt (fun q : ℝ × Z.M => ((q.1 : ℝ) : ℂ)) q := (continuous_ofReal.comp continuous_fst).continuousAt
  have h6Impl : ContinuousAt (fun q : ℝ × Z.M => (pullToP γ c (c q.2) + (q.1 : ℂ) • pullToP Z.g c (c q.2)).det.re /
      (pullToP Z.g c (c q.2)).det.re) q :=
    (h0.continuousAt.comp (h4.add (h5.smul h3))).div (h0.continuousAt.comp h3) ((C.EvalEvalCondition n).2.1 _ p).1.ne'
  refine h6Impl.congr ?_
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hx)] with u hu
  rw [← hMap_68.repIdentity_2]
  exact hMap_68.matrixIdentity_3 C _ _ hc hu

end ProjectiveVarieties.Hodge
