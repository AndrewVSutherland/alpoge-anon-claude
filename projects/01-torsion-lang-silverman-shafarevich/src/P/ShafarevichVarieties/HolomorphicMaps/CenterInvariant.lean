import P.ShafarevichVarieties.HolomorphicMaps.ToPChartAt
import P.ShafarevichVarieties.HolomorphicMaps.ClmCompContDiffId
import P.ShafarevichVarieties.CompactComplexManifolds.FderivContDiffAt
import P.ShafarevichVarieties.CompactComplexManifolds.SourceContDiffAt

set_option autoImplicit false

noncomputable section

open Filter Topology Set
open scoped ContDiff

namespace ProjectiveVarieties.Hodge
namespace TendstoFilterCondition
variable {n : ℕ} {Z X : submonoidInProof_2 n} {ψ : Z.M → X.M} {F : Z.M → ℂ} {c d : EtaleCoordinates n Z.M} {c' d' : EtaleCoordinates n X.M} {z : Z.M}

theorem hat {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {f : E n → W} {y : E n} (h : AnalyticAtCondition_2 f y) :
    DifferentiableAt ℂ f y := Eventually.self_of_nhds (p := fun t => DifferentiableAt ℂ f t) h

theorem eventuallyNhdsDifferentiableAt {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {f : E n → W} (hc : z ∈ c.source)
    (h : ∀ᶠ x in 𝓝 z, DifferentiableAt ℂ f (c x)) : AnalyticAtCondition_2 f (c z) :=
  (c.eventually_nhds (fun y => DifferentiableAt ℂ f y) hc).2 h

theorem fIdentity_9 {W : Type} {f g : E n → W} (hc : z ∈ c.source) (h : ∀ᶠ x in 𝓝 z, f (c x) = g (c x)) : f =ᶠ[𝓝 (c z)] g :=
  (c.eventually_nhds (fun y => f y = g y) hc).2 h

theorem submoduleRatFunc_2 (h : z ∈ c.source) : detLog ψ c c' (c z) = c' (ψ z) := congrArg (fun x => c' (ψ x)) (c.left_inv h)

theorem aevalIdentity_57 (hψ : Continuous ψ) (h : Pair ψ c c' z) : ∀ᶠ x in 𝓝 z, Pair ψ c c' x := by
  filter_upwards [c.open_source.mem_nhds h.2.2.1,
    hψ.continuousAt.preimage_mem_nhds (c'.open_source.mem_nhds h.2.2.2)] with x h1 h2
  exact ⟨h.1, h.2.1, h1, h2⟩

theorem submoduleRefl (ψ : Z.M → X.M) (z : Z.M) : Pair ψ (chartAt (E n) z) (chartAt (E n) (ψ z)) z :=
  ⟨Z.differentiableAtGtTop z, X.differentiableAtGtTop _, mem_chart_source _ _, mem_chart_source _ _⟩

theorem gAImpl (hc : z ∈ c.source) (hd : z ∈ d.source) : detLog ψ c c' =ᶠ[𝓝 (c z)] detLog ψ d c' ∘ (d ∘ c.symm) := by
  refine fIdentity_9 hc ?_
  filter_upwards [c.open_source.mem_nhds hc, d.open_source.mem_nhds hd] with x h1 h2
  show c' (ψ (c.symm (c x))) = c' (ψ (d.symm (d (c.symm (c x)))))
  rw [c.left_inv h1, d.left_inv h2]

theorem gBImpl (hψ : Continuous ψ) (hc : z ∈ c.source) (hd : ψ z ∈ c'.source) :
    detLog ψ c d' =ᶠ[𝓝 (c z)] (d' ∘ c'.symm) ∘ detLog ψ c c' := by
  refine fIdentity_9 hc ?_
  filter_upwards [c.open_source.mem_nhds hc, hψ.continuousAt.preimage_mem_nhds (c'.open_source.mem_nhds hd)] with x h1 h2
  have h3 : ψ x ∈ c'.source := h2
  show d' (ψ (c.symm (c x))) = d' (c'.symm (c' (ψ (c.symm (c x)))))
  rw [c.left_inv h1, c'.left_inv h3]

theorem toPInProof (C : MvPolynomialEvalCondition_2) (hc : SourceChartAtCondition c) (h : z ∈ c.source) : MatrixSingleCondition (toP c (c z)) :=
  (((C.D1 n Z).1 c hc).2 _ (c.map_source h)).1

theorem differentiableAtEqToP (C : MvPolynomialEvalCondition_2) (hc : SourceChartAtCondition c) (hd : SourceChartAtCondition d) (h1 : z ∈ c.source) (h2 : z ∈ d.source) :
    DifferentiableAt ℂ (d ∘ c.symm) (c z) ∧
      (arithmeticEqMvPolynomial (toP c (c z))).det = (arithmeticEqMvPolynomial (toP d (d z))).det * (arithmeticEqMvPolynomial (algebraicIndependentEqZero c d (c z))).det := by
  obtain ⟨a1, -, -, a4Impl, -⟩ := C.D1 n Z
  obtain ⟨-, -, b3Impl, -, -, phiInProof⟩ := a4Impl c d (a1 c hc).1 (a1 d hd).1 z ⟨h1, h2⟩
  refine ⟨(phiInProof hc hd).1, ?_⟩
  rw [b3Impl, ((C.EvalEvalCondition n).1 _ (toPInProof C hd h2)).2.2.1, Matrix.det_mul]

theorem differentiableAtGtFderiv (C : MvPolynomialEvalCondition_2) {f : E n → E n} {y : E n} (h : AnalyticAtCondition_2 f y) :
    DifferentiableAt ℂ (fun y => (arithmeticEqMvPolynomial (fderiv ℝ f y)).det) y := by
  obtain ⟨O, h1, h2, h3⟩ := eventually_nhds_iff.1 (show ∀ᶠ t in 𝓝 y, DifferentiableAt ℂ f t from h)
  exact hMap_46.jd ((C.A0Impl _ _ f O h2 fun t ht => (h1 t ht).differentiableWithinAt).contDiffAt (h2.mem_nhds h3))

theorem aevalDistinct (C : MvPolynomialEvalCondition_2) (hψ : ArithmeticHeightTransferCondition ψ F) (h : Pair ψ c c' z) : DifferentiableAt ℂ (detLog ψ c c') (c z) := by
  obtain ⟨d, d', p, hd, -⟩ := hψ.2 z
  have e1 : (d ∘ c.symm) (c z) = d z := congrArg d (c.left_inv h.2.2.1)
  have hd' : DifferentiableAt ℂ (detLog ψ d d') ((d ∘ c.symm) (c z)) := by rw [e1]; exact hat hd
  have h1 : DifferentiableAt ℂ (detLog ψ c d') (c z) :=
    (hd'.comp (c z) (differentiableAtEqToP C h.1 p.1 h.2.2.1 p.2.2.1).1).congr_of_eventuallyEq (gAImpl h.2.2.1 p.2.2.1)
  have h2 : DifferentiableAt ℂ (c' ∘ d'.symm) (detLog ψ c d' (c z)) := by
    rw [submoduleRatFunc_2 h.2.2.1]; exact (differentiableAtEqToP C p.2.1 h.2.1 p.2.2.2 h.2.2.2).1
  exact (h2.comp (c z) h1).congr_of_eventuallyEq (gBImpl hψ.1 h.2.2.1 p.2.2.2)

theorem differentiableAtGtTop (C : MvPolynomialEvalCondition_2) (hψ : ArithmeticHeightTransferCondition ψ F) (h : Pair ψ c c' z) : AnalyticAtCondition_2 (detLog ψ c c') (c z) :=
  eventuallyNhdsDifferentiableAt h.2.2.1 ((aevalIdentity_57 hψ.1 h).mono fun _ q => aevalDistinct C hψ q)

theorem aevalDistinctSubmoduleRefl (C : MvPolynomialEvalCondition_2) (hψ : ArithmeticHeightTransferCondition ψ F) (z : Z.M) : MatrixSingleCondition (matrixIdentity_110 ψ z) := fun v => ContDiffAtSymmCoeToContinuousTheory.natDegreeNeEval (aevalDistinct C hψ (submoduleRefl ψ z)) v

theorem key0Impl (C : MvPolynomialEvalCondition_2) (hψ : ArithmeticHeightTransferCondition ψ F) (h : Pair ψ c c' z) (p : Pair ψ d d' z) :
    fderiv ℝ (detLog ψ d d') (d z) ∘L algebraicIndependentEqZero c d (c z) = algebraicIndependentEqZero c' d' (c' (ψ z)) ∘L fderiv ℝ (detLog ψ c c') (c z) := by
  have e1 : (d ∘ c.symm) (c z) = d z := congrArg d (c.left_inv h.2.2.1)
  have h1 : HasFDerivAt (detLog ψ d d') (fderiv ℝ (detLog ψ d d') (d z)) ((d ∘ c.symm) (c z)) := by
    rw [e1]; exact ((aevalDistinct C hψ p).restrictScalars ℝ).hasFDerivAt
  have h0 : HasFDerivAt (d ∘ c.symm) (algebraicIndependentEqZero c d (c z)) (c z) :=
    ((differentiableAtEqToP C h.1 p.1 h.2.2.1 p.2.2.1).1.restrictScalars ℝ).hasFDerivAt
  have h2 := (h1.comp (c z) h0).congr_of_eventuallyEq (gAImpl h.2.2.1 p.2.2.1)
  have h3 : HasFDerivAt (d' ∘ c'.symm) (algebraicIndependentEqZero c' d' (c' (ψ z))) (detLog ψ c c' (c z)) := by
    rw [submoduleRatFunc_2 h.2.2.1]; exact ((differentiableAtEqToP C h.2.1 p.2.1 h.2.2.2 p.2.2.2).1.restrictScalars ℝ).hasFDerivAt
  have h5 : HasFDerivAt (detLog ψ c c') (fderiv ℝ (detLog ψ c c') (c z)) (c z) := ((aevalDistinct C hψ h).restrictScalars ℝ).hasFDerivAt
  have h4 := (h3.comp (c z) h5).congr_of_eventuallyEq (gBImpl hψ.1 h.2.2.1 h.2.2.2)
  exact h2.unique h4

theorem toPEqChartAt (h : z ∈ c.source) : toP c (c z) = algebraicIndependentEqZero c (chartAt (E n) z) (c z) := by
  unfold toP
  rw [c.left_inv h]

theorem centerInvariant (C : MvPolynomialEvalCondition_2) (hψ : ArithmeticHeightTransferCondition ψ F) (h : Pair ψ c c' z) :
    matrixIdentity_110 ψ z ∘L toP c (c z) = toP c' (c' (ψ z)) ∘L fderiv ℝ (detLog ψ c c') (c z) := by
  rw [toPEqChartAt h.2.2.1, toPEqChartAt h.2.2.2]
  exact key0Impl C hψ h (submoduleRefl ψ z)

def primrecGtUnpair_2 (ψ : Z.M → X.M) (F : Z.M → ℂ) (c : EtaleCoordinates n Z.M) (c' : EtaleCoordinates n X.M) (y : E n) : ℂ :=
  (arithmeticEqMvPolynomial (toP c' (detLog ψ c c' y))).det * F (c.symm y)

theorem toPIdentity_3 (h : z ∈ c.source) : primrecGtUnpair_2 ψ F c c' (c z) = (arithmeticEqMvPolynomial (toP c' (c' (ψ z)))).det * F z := by
  unfold primrecGtUnpair_2
  rw [submoduleRatFunc_2 h, c.left_inv h]

theorem differentiableAtInProof_21 (C : MvPolynomialEvalCondition_2) (hψ : ArithmeticHeightTransferCondition ψ F) (h : Pair ψ c c' z) : DifferentiableAt ℂ (primrecGtUnpair_2 ψ F c c') (c z) := by
  obtain ⟨d, d', p, -, hd⟩ := hψ.2 z
  have e1 : (d ∘ c.symm) (c z) = d z := congrArg d (c.left_inv h.2.2.1)
  have hd' : DifferentiableAt ℂ (primrecGtUnpair_2 ψ F d d') ((d ∘ c.symm) (c z)) := by rw [e1]; exact hat hd
  have h1 := hd'.comp (c z) (differentiableAtEqToP C h.1 p.1 h.2.2.1 p.2.2.1).1
  have h2 : AnalyticAtCondition_2 (d' ∘ c'.symm) (c' (ψ z)) := eventuallyNhdsDifferentiableAt h.2.2.2 (by
    filter_upwards [c'.open_source.mem_nhds h.2.2.2, d'.open_source.mem_nhds p.2.2.2] with x h3 h4
    exact (differentiableAtEqToP C h.2.1 p.2.1 h3 h4).1)
  have h3 : DifferentiableAt ℂ (fun y => (arithmeticEqMvPolynomial (fderiv ℝ (d' ∘ c'.symm) y)).det) (detLog ψ c c' (c z)) := by
    rw [submoduleRatFunc_2 h.2.2.1]; exact differentiableAtGtFderiv C h2
  refine (h1.mul (h3.comp (c z) (aevalDistinct C hψ h))).congr_of_eventuallyEq (fIdentity_9 h.2.2.1 ?_)
  filter_upwards [aevalIdentity_57 hψ.1 h, aevalIdentity_57 hψ.1 p] with x q r
  show primrecGtUnpair_2 ψ F c c' (c x) = primrecGtUnpair_2 ψ F d d' (d (c.symm (c x))) * (arithmeticEqMvPolynomial (algebraicIndependentEqZero c' d' (detLog ψ c c' (c x)))).det
  rw [c.left_inv q.2.2.1, toPIdentity_3 q.2.2.1, toPIdentity_3 r.2.2.1, submoduleRatFunc_2 q.2.2.1, (differentiableAtEqToP C q.2.1 r.2.1 q.2.2.2 r.2.2.2).2]
  ring

theorem toPEqFderiv (C : MvPolynomialEvalCondition_2) (hψ : ArithmeticHeightTransferCondition ψ F) (h : Pair ψ c c' z) : (arithmeticEqMvPolynomial (toP c (c z))).det * (F z * (arithmeticEqMvPolynomial (matrixIdentity_110 ψ z)).det) =
    primrecGtUnpair_2 ψ F c c' (c z) * (arithmeticEqMvPolynomial (fderiv ℝ (detLog ψ c c') (c z))).det := by
  have k : (arithmeticEqMvPolynomial (matrixIdentity_110 ψ z ∘L toP c (c z))).det = (arithmeticEqMvPolynomial (toP c' (c' (ψ z)) ∘L fderiv ℝ (detLog ψ c c') (c z))).det := by
    rw [centerInvariant C hψ h]
  rw [((C.EvalEvalCondition n).1 _ (aevalDistinctSubmoduleRefl C hψ z)).2.2.1, ((C.EvalEvalCondition n).1 _ (toPInProof C h.2.1 h.2.2.2)).2.2.1, Matrix.det_mul,
    Matrix.det_mul] at k
  rw [toPIdentity_3 h.2.2.1]
  linear_combination F z * k

theorem top (C : MvPolynomialEvalCondition_2) (hψ : ArithmeticHeightTransferCondition ψ F) (h : Pair ψ c c' z) :
    AnalyticAtCondition_2 (toPDet_2 (fun z => F z * (arithmeticEqMvPolynomial (matrixIdentity_110 ψ z)).det) c) (c z) := by
  refine eventuallyNhdsDifferentiableAt h.2.2.1 ((aevalIdentity_57 hψ.1 h).mono fun x q => ?_)
  refine ((differentiableAtInProof_21 C hψ q).mul (differentiableAtGtFderiv C (differentiableAtGtTop C hψ q))).congr_of_eventuallyEq (fIdentity_9 q.2.2.1 ((aevalIdentity_57 hψ.1 q).mono fun x' r => ?_))
  show (arithmeticEqMvPolynomial (toP c (c x'))).det * (F (c.symm (c x')) * (arithmeticEqMvPolynomial (matrixIdentity_110 ψ (c.symm (c x')))).det) =
    primrecGtUnpair_2 ψ F c c' (c x') * (arithmeticEqMvPolynomial (fderiv ℝ (detLog ψ c c') (c x'))).det
  rw [c.left_inv r.2.2.1]
  exact toPEqFderiv C hψ r

theorem continuousLinearMapEqOne : arithmeticEqMvPolynomial (ContinuousLinearMap.id ℝ (E n)) = 1 := by
  ext i j
  simp [arithmeticEqMvPolynomial, Matrix.one_apply, Pi.single_apply]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem eNNRealIdentity {T : E n → V →L[ℂ] V} {y : E n} (u : V) (h : ContDiffAt ℝ ∞ T y) : ContDiffAt ℝ ∞ (fun y => T y u) y :=
  ((ContinuousLinearMap.apply ℂ V u).contDiff.restrict_scalars ℝ).contDiffAt.comp y h

variable [FiniteDimensional ℂ V]

theorem mvPolynomialEqSubtype (C : MvPolynomialEvalCondition_2) (G : NormedAddCommGroupNormedSpaceCond n V) (hψ : ArithmeticHeightTransferCondition ψ F) (h : Pair ψ c c' z) :
    ContinuousAt (fun z => ‖F z‖ ^ 2 / (X.g (ψ z)).det.re) z := by
  obtain ⟨p, s, -⟩ := (C.MatrixIntermediateFieldCondition_2 n V G X).2.2.1 c' h.2.1 _ (c'.map_source h.2.2.2)
  have h1 : ContinuousAt (pullToP X.g c') (c' (ψ z)) :=
    continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => (s j k).continuousAt
  have h2 : ContinuousAt (fun x => c' (ψ x)) z :=
    ContinuousAt.comp (g := c') (c'.continuousAt h.2.2.2) hψ.1.continuousAt
  have h0 : Continuous fun g : FlipCondition n => g.det.re := Complex.continuous_re.comp continuous_id.matrix_det
  have h3 : ContinuousAt (fun x => (pullToP X.g c' (c' (ψ x))).det.re) z :=
    h0.continuousAt.comp (ContinuousAt.comp (g := pullToP X.g c') (f := fun x => c' (ψ x)) h1 h2)
  have h4 : ContinuousAt (fun x => primrecGtUnpair_2 ψ F c c' (c x)) z :=
    ContinuousAt.comp (g := primrecGtUnpair_2 ψ F c c') (differentiableAtInProof_21 C hψ h).continuousAt (c.continuousAt h.2.2.1)
  have h5 : ContinuousAt (fun x => ‖primrecGtUnpair_2 ψ F c c' (c x)‖ ^ 2 / (pullToP X.g c' (c' (ψ x))).det.re) z :=
    (h4.norm.pow 2).div h3 ((C.EvalEvalCondition n).2.1 _ p).1.ne'
  refine h5.congr ?_
  filter_upwards [aevalIdentity_57 hψ.1 h] with x q
  obtain ⟨l1, -, -, -, -, addLePow_2⟩ := (C.EvalEvalCondition n).1 _ (toPInProof C q.2.1 q.2.2.2)
  have pos : 0 < (toP c' (c' (ψ x))).det :=
    ((C.D1 n X).2.2.1 c' ((C.D1 n X).1 c' q.2.1).1 _ (c'.map_source q.2.2.2)).2.2
  rw [toPIdentity_3 q.2.2.1, pullToP, c'.left_inv q.2.2.2, (addLePow_2 _).2.2.1, Complex.re_ofReal_mul, norm_mul, mul_pow, ← l1,
    mul_div_mul_left _ _ pos.ne']

theorem rep (C : MvPolynomialEvalCondition_2) (G : NormedAddCommGroupNormedSpaceCond n V) (hψ : ArithmeticHeightTransferCondition ψ F) (h : Pair ψ c c' z) (a : Z.M → V →L[ℂ] V) :
    G.rep (G.over ψ F a) c (c z) = ((arithmeticEqMvPolynomial (toP c' (c' (ψ z)))).det * F z) •
      G.Γ (fderiv ℝ (detLog ψ c c') (c z)) ((G.Γ (toP c' (c' (ψ z))) * a z * G.Γ (chartAtInProof c' (c' (ψ z)))) G.top) := by
  obtain ⟨-, g2, -, -, -, liftExistsNatGe⟩ := C.G2 n V G
  have l := ((C.D1 n X).1 c' h.2.1).2 _ (c'.map_source h.2.2.2)
  have i := ((C.D1 n X).2.2.1 c' ((C.D1 n X).1 c' h.2.1).1 _ (c'.map_source h.2.2.2)).1
  have one : (arithmeticEqMvPolynomial (toP c' (c' (ψ z)))).det * (arithmeticEqMvPolynomial (chartAtInProof c' (c' (ψ z)))).det = 1 := by
    rw [← Matrix.det_mul, ← ((C.EvalEvalCondition n).1 _ l.1).2.2.1, i, continuousLinearMapEqOne, Matrix.det_one]
  have k : G.Γ (toP c (c z)) * G.Γ (matrixIdentity_110 ψ z) = G.Γ (fderiv ℝ (detLog ψ c c') (c z)) * G.Γ (toP c' (c' (ψ z))) := by
    rw [← g2, ← g2, centerInvariant C hψ h]
  have k' : G.Γ (toP c (c z)) (G.Γ (matrixIdentity_110 ψ z) (a z G.top)) =
      G.Γ (fderiv ℝ (detLog ψ c c') (c z)) (G.Γ (toP c' (c' (ψ z))) (a z G.top)) :=
    congrArg (fun T : V →L[ℂ] V => T (a z G.top)) k
  show G.Γ (toP c (c z)) (G.over ψ F a (c.symm (c z))) = ((arithmeticEqMvPolynomial (toP c' (c' (ψ z)))).det * F z) •
      G.Γ (fderiv ℝ (detLog ψ c c') (c z)) (G.Γ (toP c' (c' (ψ z))) (a z (G.Γ (chartAtInProof c' (c' (ψ z))) G.top)))
  have sc : (arithmeticEqMvPolynomial (toP c' (c' (ψ z)))).det * F z * (arithmeticEqMvPolynomial (chartAtInProof c' (c' (ψ z)))).det = F z := by
    linear_combination F z * one
  rw [c.left_inv h.2.2.1, NormedAddCommGroupNormedSpaceCond.over, map_smul, k', (liftExistsNatGe _ l.2).1, map_smul, map_smul, map_smul, smul_smul, sc]

theorem mvPolynomialEqRange (C : MvPolynomialEvalCondition_2) (G : NormedAddCommGroupNormedSpaceCond n V) (hc : SourceChartAtCondition c') (l : List (X.M → E n →L[ℝ] E n)) (hl : ∀ ν ∈ l, ModelCondition_2 ν) :
    ∀ x ∈ c'.source, ContDiffAt ℝ ∞ (G.toPChartAt (G.powBoundInProof_222 l) c') (c' x) ∧
      G.linearEquivOfLinearMap (fun y => G.toPChartAt (G.powBoundInProof_222 l) c' y G.top) (c' x) = 0 := by
  obtain ⟨-, t2, t3Impl, -⟩ := C.MatrixIntermediateFieldCondition_2 n V G X
  have smImpl := ((C.D1 n X).1 c' hc).1
  induction l with
  | nil =>
    intro x hx
    have e : G.toPChartAt (G.powBoundInProof_222 []) c' =ᶠ[𝓝 (c' x)] fun _ => 1 := by
      filter_upwards [c'.open_target.mem_nhds (c'.map_source hx)] with y hy
      exact (t2 c' smImpl y hy).2.1
    refine ⟨contDiffAt_const.congr_of_eventuallyEq e, (submoduleMatrix_9.unfoldFderivEqEq G (f' := fun _ => G.top)
      (e.mono fun y hy => congrArg (fun T : V →L[ℂ] V => T G.top) hy)).trans ?_⟩
    simp [NormedAddCommGroupNormedSpaceCond.linearEquivOfLinearMap, isPullbackSpec]
  | cons ν l ih =>
    intro x hx
    obtain ⟨i1Impl, i2Impl⟩ := ih (fun ν' h => hl ν' (List.mem_cons_of_mem _ h)) x hx
    obtain ⟨c0, submoduleInProof_24, h0⟩ := hl ν (by simp) x
    obtain ⟨W, hW⟩ : ∃ W, AbsoluteValueCastCondition ν c' W x := ⟨_, (C.hMap_46 n X c0 c' x h0.1 hc h0.2.1 hx).1 ν submoduleInProof_24 h0⟩
    have w : ContDiffAt ℝ ∞ W (c' x) := hW.2.2.self_of_nhds.1
    have e0 : G.powBoundInProof_222 (ν :: l) = (fun x => G.flipCondition (ν x)) * G.powBoundInProof_222 l := funext fun x => by simp [NormedAddCommGroupNormedSpaceCond.powBoundInProof_222]
    have e : G.toPChartAt (G.powBoundInProof_222 (ν :: l)) c' =ᶠ[𝓝 (c' x)] fun y => G.flipCondition (fderiv ℝ W y) * G.toPChartAt (G.powBoundInProof_222 l) c' y := by
      filter_upwards [c'.open_target.mem_nhds (c'.map_source hx), hW.2.2] with y hy hy'
      rw [e0, ((t2 c' smImpl y hy).1 _).2.2, ((t3Impl c' hc y hy).2.2.2.2.2.2.1 ν).1, (submoduleMatrix_9.unfoldFderivEqEq_2 G hy'.2).1]
    have s1 : ContDiffAt ℝ ∞ (fun y => G.flipCondition (fderiv ℝ W y)) (c' x) := (submoduleMatrix_9.contDiffInProof_3 G).contDiffAt.comp _ (submoduleMatrix_9.fderivIdentity_3 w)
    refine ⟨(s1.mul i1Impl).congr_of_eventuallyEq e,
      (submoduleMatrix_9.unfoldFderivEqEq G (f' := fun y => G.flipCondition (fderiv ℝ W y) (G.toPChartAt (G.powBoundInProof_222 l) c' y G.top))
        (e.mono fun y hy => congrArg (fun T : V →L[ℂ] V => T G.top) hy)).trans ?_⟩
    exact ((C.E1Impl n V G _ _ (eNNRealIdentity G.top i1Impl)).2.2.2.2.2.2.2.2.2.2.2 W w).2.trans (by rw [i2Impl, map_zero])

end TendstoFilterCondition

theorem memChartSourceTopMap : MvPolynomialEvalCondition_2 → SubmonoidConditionSubmonoidCondition := by
  intro C n V _ _ _ G Z X ψ F hψ
  refine ⟨fun z => ⟨_, Z.differentiableAtGtTop z, mem_chart_source _ z, TendstoFilterCondition.top C hψ (TendstoFilterCondition.submoduleRefl ψ z)⟩, TendstoFilterCondition.aevalDistinctSubmoduleRefl C hψ,
    continuous_iff_continuousAt.2 fun z => TendstoFilterCondition.mvPolynomialEqSubtype C G hψ (TendstoFilterCondition.submoduleRefl ψ z), fun c c' z h => ⟨TendstoFilterCondition.differentiableAtGtTop C hψ h,
      TendstoFilterCondition.eventuallyNhdsDifferentiableAt h.2.2.1 ((TendstoFilterCondition.aevalIdentity_57 hψ.1 h).mono fun x q => TendstoFilterCondition.differentiableAtInProof_21 C hψ q), TendstoFilterCondition.rep C G hψ h, fun l hl => ?_⟩⟩
  refine (c'.eventually_nhds _ h.2.2.2).2 ?_
  filter_upwards [c'.open_source.mem_nhds h.2.2.2] with x hx
  exact ⟨TendstoFilterCondition.eNNRealIdentity G.top (TendstoFilterCondition.mvPolynomialEqRange C G h.2.1 l hl x hx).1, (TendstoFilterCondition.mvPolynomialEqRange C G h.2.1 l hl x hx).2⟩

end ProjectiveVarieties.Hodge
