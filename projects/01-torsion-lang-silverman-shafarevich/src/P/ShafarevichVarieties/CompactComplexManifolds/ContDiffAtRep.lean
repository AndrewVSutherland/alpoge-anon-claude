import P.ShafarevichVarieties.CompactComplexManifolds.Regular
set_option autoImplicit false

noncomputable section
open Filter Topology Metric Complex MeasureTheory UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.Hodge

namespace ProjectiveVarieties.Hodge.valuationSubringInProof_15
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : NormedAddCommGroupNormedSpaceCond n V)

theorem topEqOne_2 : G.q G.top G.top = 1 := G.topEqOne_2
theorem unfoldFderivEqEq {f f' : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] f') : G.linearEquivOfLinearMap f y = G.linearEquivOfLinearMap f' y := by
  simp only [NormedAddCommGroupNormedSpaceCond.linearEquivOfLinearMap, isPullbackSpec, h.fderiv_eq]
theorem unfoldFderivEqEq_2 {X Y : E n →L[ℝ] E n} (h : normLeSingle X = normLeSingle Y) : G.flipCondition X = G.flipCondition Y := by
  simp only [NormedAddCommGroupNormedSpaceCond.flipCondition, h]
theorem subIdentity_109 (X Y : E n →L[ℝ] E n) : normLeSingle (X - Y) = normLeSingle X - normLeSingle Y := by
  unfold normLeSingle
  rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, ← smul_sub]
  congr 1
  abel
theorem subIdentity_173 (X Y : E n →L[ℝ] E n) : G.flipCondition (X - Y) = G.flipCondition X - G.flipCondition Y := by
  simp only [NormedAddCommGroupNormedSpaceCond.flipCondition, subIdentity_109, ContinuousLinearMap.comp_sub, map_sub, sub_mul, Finset.sum_sub_distrib]
theorem contDiffAtGt_7 (A : V →L[ℂ] V) {F : E n → V} {y : E n} (h : ContDiffAt ℝ ∞ F y) : ContDiffAt ℝ ∞ (fun z => A (F z)) y :=
  (A.restrictScalars ℝ).contDiff.contDiffAt.comp y h
theorem contDiffAtGt_15 (A : V →L[ℂ] ℂ) {F : E n → V} {y : E n} (h : ContDiffAt ℝ ∞ F y) : ContDiffAt ℝ ∞ (fun z => A (F z)) y :=
  (A.restrictScalars ℝ).contDiff.contDiffAt.comp y h
theorem contDiffAtGt_8 (aevalIff_3 : ∀ w, G.lieLeNorm w = ∑ j, w j • G.a' j) {W : E n → E n} {F : E n → V} {y : E n} (hW : ContDiffAt ℝ ∞ W y)
    (hF : ContDiffAt ℝ ∞ F y) : ContDiffAt ℝ ∞ (fun z => G.lieLeNorm (W z) (F z)) y := by
  have : (fun z => G.lieLeNorm (W z) (F z)) = fun z => ∑ j, W z j • G.a' j (F z) := funext fun z => by
    rw [aevalIff_3]
    simp
  rw [this]
  exact ContDiffAt.sum fun j _ => (contDiffAt_pi.1 hW j).smul (contDiffAtGt_7 _ hF)
theorem aevalIffSmulSumEq (aevalIff_3 : ∀ w, G.lieLeNorm w = ∑ j, w j • G.a' j) (c : ℂ) (w : E n) : G.lieLeNorm (c • w) = c • G.lieLeNorm w := by
  rw [aevalIff_3, aevalIff_3, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_smul c (w j) _

def natDegreeNeEval_2 (k : Fin n) : (E n →L[ℝ] ℂ) →ₗ[ℂ] ℂ where
  toFun D := (1 / 2 : ℂ) * (D (Pi.single k 1) + I * D (Pi.single k I))
  map_add' D D' := by
    change (1 / 2 : ℂ) * ((D _ + D' _) + I * (D _ + D' _)) = _
    ring
  map_smul' c D := by
    change (1 / 2 : ℂ) * (c * D _ + I * (c * D _)) = c * _
    ring
theorem aevalIffMonoEq {φ : E n → ℂ} {D : E n →L[ℝ] ℂ} {y : E n} (h : HasFDerivAt φ D y) (k : Fin n) : isPullbackSpec k φ y = natDegreeNeEval_2 k D := by
  rw [← h.fderiv]
  rfl
theorem restrictScalarsEqZero (D : E n →L[ℂ] ℂ) (k : Fin n) : natDegreeNeEval_2 k (D.restrictScalars ℝ) = 0 := by
  have : (Pi.single k I : E n) = I • (Pi.single k 1 : E n) := by rw [← Pi.single_smul, smul_eq_mul, mul_one]
  change (1 / 2 : ℂ) * (D (Pi.single k 1) + I * D (Pi.single k I)) = 0
  rw [this, map_smul, smul_eq_mul]
  linear_combination (1 / 2 * D (Pi.single k 1)) * I_mul_I
theorem sumIdentity_395 {φ : E n → ℂ} {θ u : E n → E n} {y : E n} (hφ : DifferentiableAt ℝ φ y) (hθ : DifferentiableAt ℝ θ y)
    (hu : DifferentiableAt ℂ u y) (k : Fin n) :
    isPullbackSpec k (fun z => φ z - ∑ j, θ z j * u z j) y = isPullbackSpec k φ y - ∑ j, u y j * isPullbackSpec k (fun z => θ z j) y := by
  have h1 := fun j => (differentiableAt_pi.1 hθ j).hasFDerivAt
  have h2 := fun j => (differentiableAt_pi.1 hu j).hasFDerivAt.restrictScalars ℝ
  have h3 := hφ.hasFDerivAt.sub (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => (h1 j).mul (h2 j))
  refine (aevalIffMonoEq h3 k).trans ?_
  rw [map_sub, map_sum, aevalIffMonoEq hφ.hasFDerivAt]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_add, map_smul, map_smul, restrictScalarsEqZero, smul_zero, zero_add, aevalIffMonoEq (h1 j), smul_eq_mul]

variable [FiniteDimensional ℂ V]

theorem adjoinEqTop (H : SingleCondition) {u v : Fin n → ℂ} {c : ℂ} (hc : c ≠ 0)
    (e : ∑ k, u k • G.b k (c • G.top) = ∑ k, v k • G.b k (c • G.top)) (l : Fin n) : u l = v l := by
  obtain ⟨aevalIff_3, -, -, -, -, -, -, -, -, -, quotientCarrier, -, -⟩ := H n V G
  have bbImpl : ∀ k, G.q G.top (G.b' l (G.b k G.top)) = if k = l then 1 else 0 := fun k => by
    have : G.b k (G.b' l G.top) + G.b' l (G.b k G.top) = ((1 / 2 : ℂ) * (starRingEnd ℂ ((Pi.single l 1 : E n) k) +
        I * starRingEnd ℂ (I * (Pi.single l 1 : E n) k))) • G.top :=
      congrArg (fun A : V →L[ℂ] V => A G.top) (aevalIff_3 (cjImpl (totalDegreeEqElim k)) (Pi.single l 1)).2.1
    rw [(quotientCarrier l).2, map_zero, zero_add] at this
    rw [this, map_smul, topEqOne_2, smul_eq_mul, mul_one, Pi.single_apply]
    split_ifs
    · rw [mul_one, map_one, conj_I]
      linear_combination (-1 / 2) * I_mul_I
    · simp
  have := congrArg (fun u => G.q G.top (G.b' l u)) e
  simp only [map_sum, map_smul, bbImpl, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at this
  exact mul_right_cancel₀ hc this
theorem topIdentity_9 (H : TopCondition_2) (g : FlipCondition n) (w : E n) (c : ℂ) :
    I • G.L g (G.lieLeNorm w (c • G.top)) = ∑ k, (∑ j, w j * g j k) • G.b k (c • G.top) := by
  obtain ⟨-, -, -, -, -, -, -, hContDiffAt_9⟩ := H n V G
  rw [map_smul, map_smul, hContDiffAt_9, smul_smul, smul_smul, show I * c * -I = c by linear_combination (-c) * I_mul_I,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_comm]
theorem topIdentity_48 (A1 : ProjectiveVarietiesCondition_7) (H : SingleCondition) (H' : TopCondition_2) (u : Fin n → ℂ) (c : ℂ) :
    degreeOfEqMinpoly n 1 (G.N - G.h) (∑ k, u k • G.b k (c • G.top)) = ∑ k, u k • G.b k (c • G.top) ∧
      degreeOfEqMinpoly n 0 (G.N + G.h) (∑ k, u k • G.b k (c • G.top)) = ∑ k, u k • G.b k (c • G.top) := by
  obtain ⟨-, -, -, -, -, -, wt, -, -, -, quotientCarrier, -, -⟩ := H n V G
  obtain ⟨grImpl, -, p0, hValueNeZero_39, -⟩ := H' n V G
  have wbImpl : ∀ k, degreeOfEqMinpoly n 1 (G.N - G.h) (G.b k G.top) = G.b k G.top := fun k => by
    have w2Impl : submoduleInProof_3 (G.N - G.h) (G.b k) (-2) := by
      have h1 := (wt k).2.1
      have h2 := (wt k).2.2.2.2.2.1
      unfold submoduleInProof_3 at h1 h2 ⊢
      rw [sub_mul, mul_sub, show (-2 : ℂ) = -1 - 1 by norm_num, sub_smul, ← h1, ← h2]
      abel
    have e : degreeOfEqMinpoly n 1 (G.N - G.h) (G.b k G.top) = G.b k (degreeOfEqMinpoly n 0 (G.N - G.h) G.top) :=
      congrArg (fun A : V →L[ℂ] V => A G.top) ((((A1 _ n (G.N - G.h)).2.2.1 grImpl).2.2.2.2.2.2.1 _ w2Impl).2.1 0)
    rw [e, (p0 _).2 fun j => (quotientCarrier j).2]
  have differentiableOnIdentity : ∀ j k, G.a j (G.b k G.top) = 0 := fun j k => by
    have : G.a j (G.b k G.top) + G.b k (G.a j G.top) = 0 :=
      congrArg (fun A : V →L[ℂ] V => A G.top) (G.eeImpl (totalDegreeEqElim j) (cjImpl (totalDegreeEqElim k)))
    rwa [(quotientCarrier j).1, map_zero, add_zero] at this
  exact ⟨by simp only [map_sum, map_smul, wbImpl],
    (hValueNeZero_39 _).2 fun j => by simp only [map_sum, map_smul, differentiableOnIdentity, smul_zero, Finset.sum_const_zero]⟩

variable {G} {Z : submonoidInProof_2 n} (K : ModelInProof G Z) (H : BinaryPolynomialSourceConditionSub) {c : EtaleCoordinates n Z.M} (hc : SourceChartAtCondition c) {y : E n} (hy : y ∈ c.target)
include H hc hy

theorem smImpl (s : K.S) : ContDiffAt ℝ ∞ (G.rep (K.ι s) c) y :=
  (((H.D2 n V G Z).2.2.1 _ ((K.range _).1 ⟨s, rfl⟩)).2 c ((H.D1 n Z).1 c hc).1 y hy).1
theorem repIdentity_17 (s : K.S) : G.linearEquivOfLinearMap (G.rep (K.ι s) c) y = G.rep (K.ι (K.P.grpOver s)) c y :=
  ((H.repCondition n V G Z K).2.2.2.2.2.2.2.2 c s hc y hy).1.symm
theorem repIdentity_14 {s s' : K.S} (a : Z.M → V →L[ℂ] V) (h : ∀ x, K.ι s' x = a x (K.ι s x)) :
    G.rep (K.ι s') c y = G.toPChartAt a c y (G.rep (K.ι s) c y) := by
  rw [show K.ι s' = fun x => a x (K.ι s x) from funext h]
  exact (((H.MatrixIntermediateFieldCondition_2 n V G Z).2.1 c ((H.D1 n Z).1 c hc).1 y hy).1 a).2.1 _
theorem toPDetNeZero {Ω : Z.M → ℂ} (h0 : ∀ x, Ω x ≠ 0) : toPDet_2 Ω c y ≠ 0 := by
  have d := ((H.D1 n Z).2.2.1 c ((H.D1 n Z).1 c hc).1 y hy).2.2
  rw [((H.EvalEvalCondition n).1 _ (((H.D1 n Z).1 c hc).2 y hy).1).1] at d
  exact mul_ne_zero (fun z => by simp [z] at d) (h0 _)
theorem repEqTop {Ω : Z.M → ℂ} {t : K.S} (hTopIdentity_17 : K.ι t = fun x => Ω x • G.top) : G.rep (K.ι t) c y = toPDet_2 Ω c y • G.top := by
  rw [hTopIdentity_17]
  exact ((H.MatrixIntermediateFieldCondition_2 n V G Z).2.2.1 c hc y hy).2.2.2.2.2.2.2.2 Ω
theorem aevalEqZero_4 {Ω : Z.M → ℂ} {t : K.S} (hTopIdentity_17 : K.ι t = fun x => Ω x • G.top) (h0 : ∀ x, Ω x ≠ 0) (A : V →L[ℂ] V) (s : K.S)
    {u : E n → ℂ} (h : ∀ z ∈ c.target, A (G.rep (K.ι s) c z) = u z • G.rep (K.ι t) c z) : ContDiffAt ℝ ∞ u y := by
  have q : ∀ z ∈ c.target, G.q G.top (G.rep (K.ι t) c z) ≠ 0 := fun z hz => by
    rw [repEqTop K H hc hz hTopIdentity_17, map_smul, topEqOne_2, smul_eq_mul, mul_one]
    exact toPDetNeZero H hc hz h0
  refine ((contDiffAtGt_15 (G.q G.top) (contDiffAtGt_7 A (smImpl K H hc hy s))).mul
    ((contDiffAtGt_15 (G.q G.top) (smImpl K H hc hy t)).inv (q y hy))).congr_of_eventuallyEq ?_
  filter_upwards [c.open_target.mem_nhds hy] with z hz
  change u z = G.q G.top (A (G.rep (K.ι s) c z)) * (G.q G.top (G.rep (K.ι t) c z))⁻¹
  rw [h z hz, map_smul, smul_eq_mul, mul_inv_cancel_right₀ (q z hz)]
theorem repEqZero {t : K.S} (prodEvalIdentity : K.P.grpOver t = 0) : G.linearEquivOfLinearMap (G.rep (K.ι t) c) y = 0 := by
  rw [repIdentity_17 K H hc hy, prodEvalIdentity, map_zero]
  exact map_zero (G.Γ _)
theorem repEqFderiv {t : K.S} (prodEvalIdentity : K.P.grpOver t = 0) {W : E n → E n} (hW : ContDiffAt ℝ ∞ W y) :
    G.linearEquivOfLinearMap (fun z => G.lieLeNorm (W z) (G.rep (K.ι t) c z)) y = G.flipCondition (fderiv ℝ W y) (G.rep (K.ι t) c y) := by
  have := ((H.E1Impl n V G _ y (smImpl K H hc hy t)).2.2.2.2.2.2.2.2.2.2.2 W hW).1
  rwa [repEqZero K H hc hy prodEvalIdentity, map_zero, add_zero] at this
theorem repIdentity_16 {t : K.S} (prodEvalIdentity : K.P.grpOver t = 0) {φ : E n → ℂ} (hφ : ContDiffAt ℝ ∞ φ y) :
    G.linearEquivOfLinearMap (fun z => φ z • G.rep (K.ι t) c z) y = ∑ k, isPullbackSpec k φ y • G.b k (G.rep (K.ι t) c y) := by
  have := (H.E1Impl n V G _ y (smImpl K H hc hy t)).2.2.2.2.2.2.2.2.2.2.1 φ hφ
  rwa [repEqZero K H hc hy prodEvalIdentity, smul_zero, zero_add] at this

end ProjectiveVarieties.Hodge.valuationSubringInProof_15
