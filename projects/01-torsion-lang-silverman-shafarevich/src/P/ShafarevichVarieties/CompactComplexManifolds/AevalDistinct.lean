import P.ShafarevichVarieties.CompactComplexManifolds.EtaleCoordinates

noncomputable section

open Filter Topology Complex Set
open scoped ContDiff

namespace ProjectiveVarieties.Hodge.ContDiffProdMkLeftHasFDerivAtSymmTheory

variable {n : ℕ}

theorem matrixMvPolynomial (y : E n) : Jm n y = I • y := by first | rfl | simp [Jm]

theorem addIdentity_866 (X : E n →L[ℝ] E n) (y : E n) : normLeSingle X y = (1 / 2 : ℝ) • (X y + I • X (I • y)) := by
  show (1 / 2 : ℝ) • (X y + Jm n (X (Jm n y))) = _
  rw [matrixMvPolynomial, matrixMvPolynomial]

theorem smulApplyAddApplyEq {P : E n →L[ℝ] E n} (h : MatrixSingleCondition P) (a : ℂ) (y : E n) : P (a • y) = a • P y := by
  have e : ∀ z : E n, a • z = a.re • z + a.im • (I • z) := fun z => by
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
    linear_combination (-(z i)) * Complex.re_add_im a
  rw [e y, map_add, map_smul, map_smul, h, e (P y)]

theorem valueEqZero_635 (a : ℂ) (X Y : E n →L[ℝ] E n) (y : E n) : normLeSingle (a • X + Y) y = a • normLeSingle X y + normLeSingle Y y := by
  rw [addIdentity_866, addIdentity_866, addIdentity_866]
  ext i
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
  ring

theorem addIdentity_21 {P Q M M₁ M₂ X₁ X₂ : E n →L[ℝ] E n} (hQ : MatrixSingleCondition Q) (id : Q ∘L P = .id ℝ _) {a : ℂ}
    (h : normLeSingle (a • X₁ + X₂) = normLeSingle (P ∘L M ∘L Q)) (h₁ : normLeSingle X₁ = normLeSingle (P ∘L M₁ ∘L Q)) (h₂ : normLeSingle X₂ = normLeSingle (P ∘L M₂ ∘L Q)) :
    normLeSingle M = a • normLeSingle M₁ + normLeSingle M₂ := by
  have i : ∀ y, Q (P y) = y := fun y => DFunLike.congr_fun id y
  have q : ∀ y, Q (I • y) = I • Q y := hQ
  have k : ∀ {X M : E n →L[ℝ] E n}, normLeSingle X = normLeSingle (P ∘L M ∘L Q) → ∀ y, normLeSingle M y = Q (normLeSingle X (P y)) := fun h y => by
    rw [h, addIdentity_866, addIdentity_866]
    simp only [ContinuousLinearMap.comp_apply, map_smul, map_add, q, i]
  ext1 y
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, k h, k h₁, k h₂, ← smulApplyAddApplyEq hQ, ← map_add, valueEqZero_635]

theorem xEqY_112 {A X Y : E n →L[ℝ] E n} (hA : A.det ≠ 0) (h : X ∘L A = Y ∘L A) : X = Y := by
  ext1 y
  obtain ⟨z, rfl⟩ := (A.toContinuousLinearEquivOfDetNeZero hA).surjective y
  exact DFunLike.congr_fun h z

theorem fderivIdentity (e : OpenPartialHomeomorph (E n) (E n)) {f u : E n → E n} {U : Set (E n)} (hU : IsOpen U) (eq : EqOn e f U) (hf : ContDiffOn ℝ ∞ f U)
    (hd : ∀ y ∈ U, (fderiv ℝ f y).det ≠ 0) (hu : ContDiffOn ℝ ∞ u U) {y₀ : E n} (h0 : y₀ ∈ U) (hs : y₀ ∈ e.source) :
    ∀ᶠ y in 𝓝 (e y₀), e.symm y ∈ U ∧ f (e.symm y) = y ∧ ContDiffAt ℝ ∞ (u ∘ e.symm) y ∧
      ∀ X, X ∘L fderiv ℝ f (e.symm y) = fderiv ℝ u (e.symm y) → fderiv ℝ (u ∘ e.symm) y = X := by
  filter_upwards [e.open_target.mem_nhds (e.map_source hs), (e.tendsto_symm hs).eventually (hU.mem_nhds h0)] with y ht m
  have closedBallMembership := hU.mem_nhds m
  have ev : e =ᶠ[𝓝 (e.symm y)] f := eventually_of_mem closedBallMembership eq
  have cf := hf.contDiffAt closedBallMembership
  have isUnitComap := hu.contDiffAt closedBallMembership
  obtain ⟨A, hA⟩ : ∃ A : E n ≃L[ℝ] E n, (A : E n →L[ℝ] E n) = fderiv ℝ f (e.symm y) :=
    ⟨_, ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ (hd _ m)⟩
  have d : HasFDerivAt e (A : E n →L[ℝ] E n) (e.symm y) := by
    rw [hA]
    exact (cf.differentiableAt (by simp)).hasFDerivAt.congr_of_eventuallyEq ev
  refine ⟨m, (eq m).symm.trans (e.right_inv ht), isUnitComap.comp y (e.contDiffAt_symm ht d (cf.congr_of_eventuallyEq ev)), fun X hX => ?_⟩
  rw [((isUnitComap.differentiableAt (by simp)).hasFDerivAt.comp y (e.hasFDerivAt_symm ht d)).fderiv, ← hX, ← hA]
  ext1 z
  simp

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] {D : Set (E n × B)} {φ : E n × B → E n}

theorem idealMembership_2 (hD : IsOpen D) (t : B) : IsOpen {y | (y, t) ∈ D} := hD.preimage (Continuous.prodMk_left t)

theorem contDiffOnGt_4 (smImpl : ContDiffOn ℝ ∞ φ D) (t : B) : ContDiffOn ℝ ∞ (fun y => φ (y, t)) {y | (y, t) ∈ D} :=
  smImpl.comp (contDiff_prodMk_left t).contDiffOn fun _ h => h

theorem contDiffOnGtFderiv (hD : IsOpen D) (smImpl : ContDiffOn ℝ ∞ φ D) (t v : B) : ContDiffOn ℝ ∞ (fun y => fderiv ℝ φ (y, t) (0, v)) {y | (y, t) ∈ D} :=
  ((smImpl.fderiv_of_isOpen hD (m := ∞) (by simp)).comp (contDiff_prodMk_left t).contDiffOn fun _ h => h).clm_apply contDiffOn_const

theorem fderivIdentity_84 (hD : IsOpen D) (smImpl : ContDiffOn ℝ ∞ φ D) (ho : ∀ q ∈ D, DifferentiableAt ℂ (fun t => φ (q.1, t)) q.2) {t : B} {y : E n} (hy : (y, t) ∈ D)
    (a : ℂ) (v w : B) : fderiv ℝ (fun y => fderiv ℝ φ (y, t) (0, a • v + w)) y =
      a • fderiv ℝ (fun y => fderiv ℝ φ (y, t) (0, v)) y + fderiv ℝ (fun y => fderiv ℝ φ (y, t) (0, w)) y := by
  have closedBallMembership := (idealMembership_2 hD t).mem_nhds hy
  have d := fun v => (((contDiffOnGtFderiv hD smImpl t v).contDiffAt closedBallMembership).differentiableAt (by simp)).hasFDerivAt
  refine ((((d v).const_smul a).add (d w)).congr_of_eventuallyEq (eventually_of_mem closedBallMembership fun z hz => ?_)).fderiv
  have h1 := ((smImpl.contDiffAt (hD.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.comp t (hasFDerivAt_prodMk_right z t)
  have e := h1.unique ((ho _ hz).hasFDerivAt.restrictScalars ℝ)
  have k : ∀ v, fderiv ℝ φ (z, t) (0, v) = fderiv ℂ (fun s => φ (z, s)) t v := fun v => DFunLike.congr_fun e v
  show fderiv ℝ φ (z, t) (0, a • v + w) = a • fderiv ℝ φ (z, t) (0, v) + fderiv ℝ φ (z, t) (0, w)
  rw [k, k, k, map_add, map_smul]

theorem numMemSpan {Z₀ Z : submonoidInProof_2 n} (Ψ : Z₀.M ≃ₜ Z.M) (c : EtaleCoordinates n Z.M) (x : Z₀.M) : x ∈ (pNeNatDegree_2 Ψ c).source ↔ Ψ x ∈ c.source := by
  simp [pNeNatDegree_2]

variable {O : Set B} {Z : B → submonoidInProof_2 n} {Z₀ : submonoidInProof_2 n} {Φ : ∀ t : O, Z₀.M ≃ₜ (Z t).M} {μ : ∀ t, B → (Z t).M → E n →L[ℝ] E n}
  {𝓢 : Set (∀ t, (Z t).M → ℂ)} {c₀ : EtaleCoordinates n Z₀.M} {c : ∀ t : O, EtaleCoordinates n (Z t).M} (L : SubmonoidEtaleCoordinatesIsOpenData O Z Z₀ Φ μ 𝓢 D c₀ c φ)
  (t : O) {x : Z₀.M} (hx : x ∈ c₀.source) (hD : (c₀ x, t.1) ∈ D)
include L hx hD

theorem existsFiniteDimensionalFinrank : Φ t x ∈ (c t).source ∧ c t (Φ t x) = φ (c₀ x, t) := by
  have := L.eq t _ hD
  rwa [c₀.left_inv hx] at this

theorem finrankEqGenus (v : B) : ∃ W, AbsoluteValueCastCondition (μ t v) (c t) W (Φ t x) := by
  obtain ⟨p1, p2⟩ := existsFiniteDimensionalFinrank L t hx hD
  have h := fderivIdentity (c₀.symm.trans (pNeNatDegree_2 (Φ t) (c t))) (idealMembership_2 L.isOpen t.1) (fun y hy => (L.eq t y hy).2) (contDiffOnGt_4 L.smooth t.1)
    (fun y hy => (L.det _ hy).ne') (contDiffOnGtFderiv L.isOpen L.smooth t.1 v) hD (by
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨c₀.map_source hx, (numMemSpan _ _ _).2 (L.eq t _ hD).1⟩)
  rw [show (c₀.symm.trans (pNeNatDegree_2 (Φ t) (c t))) (c₀ x) = c t (Φ t x) from (L.eq t _ hD).2.trans p2.symm] at h
  refine ⟨_, L.differentiableAtGtTop t, p1, h.mono fun y hy => ⟨hy.2.2.1, ?_⟩⟩
  obtain ⟨X, x1, x2Impl⟩ := L.elimGt t _ v hy.1
  rw [hy.2.2.2 X x2Impl, x1]
  exact congrArg (fun z => normLeSingle (chartAtToP (μ t v) (c t) z)) hy.2.1.symm

theorem natDegreeNeEval (hQ : MatrixSingleCondition (toP (c t) (c t (Φ t x)))) (id : toP (c t) (c t (Φ t x)) ∘L chartAtInProof (c t) (c t (Φ t x)) = .id ℝ _) (a : ℂ) (v w : B) :
    normLeSingle (μ t (a • v + w) (Φ t x)) = a • normLeSingle (μ t v (Φ t x)) + normLeSingle (μ t w (Φ t x)) := by
  obtain ⟨p1, p2⟩ := existsFiniteDimensionalFinrank L t hx hD
  choose X x1 x2Impl using fun v => L.elimGt t _ v hD
  have k : ∀ v, normLeSingle (X v) = normLeSingle (chartAtInProof (c t) (c t (Φ t x)) ∘L μ t v (Φ t x) ∘L toP (c t) (c t (Φ t x))) := fun v => by
    rw [x1, ← p2, chartAtToP, (c t).left_inv p1]
  have e : X (a • v + w) = a • X v + X w := xEqY_112 (L.det _ hD).ne' (by
    rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp, x2Impl, x2Impl, x2Impl]
    exact fderivIdentity_84 L.isOpen L.smooth L.holo hD a v w)
  exact addIdentity_21 hQ id (e ▸ k _) (k v) (k w)

theorem aevalDistinct {c' : EtaleCoordinates n (Z t).M} (h1 : ContDiffAt ℝ ∞ (c' ∘ (c t).symm) (c t (Φ t x))) (h2 : 0 < (algebraicIndependentEqZero (c t) c' (c t (Φ t x))).det) :
    ContDiffAt ℝ ∞ (pNeNatDegree_2 (Φ t) c' ∘ c₀.symm) (c₀ x) ∧ 0 < (algebraicIndependentEqZero c₀ (pNeNatDegree_2 (Φ t) c') (c₀ x)).det := by
  rw [(existsFiniteDimensionalFinrank L t hx hD).2] at h1 h2
  have closedBallMembership := (idealMembership_2 L.isOpen t.1).mem_nhds hD
  have cf := (contDiffOnGt_4 L.smooth t.1).contDiffAt closedBallMembership
  have ev : pNeNatDegree_2 (Φ t) c' ∘ c₀.symm =ᶠ[𝓝 (c₀ x)] (c' ∘ (c t).symm) ∘ fun y => φ (y, t) := eventually_of_mem closedBallMembership fun y hy => by
    show c' (Φ t (c₀.symm y)) = c' ((c t).symm (φ (y, t)))
    rw [← (L.eq t y hy).2, (c t).left_inv (L.eq t y hy).1]
  refine ⟨(ContDiffAt.comp (f := fun y => φ (y, t.1)) (c₀ x) h1 cf).congr_of_eventuallyEq ev, ?_⟩
  rw [algebraicIndependentEqZero, ev.fderiv_eq, fderiv_comp (f := fun y => φ (y, t.1)) (c₀ x) (h1.differentiableAt (by simp)) (cf.differentiableAt (by simp))]
  exact (mul_pos h2 (L.det _ hD)).trans_eq (LinearMap.det_comp _ _).symm

end ProjectiveVarieties.Hodge.ContDiffProdMkLeftHasFDerivAtSymmTheory
