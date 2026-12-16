import Mathlib
import P.SiegelModularVarieties.UniformizingMaps.Matrix4
import P.SiegelModularVarieties.UniformizingMaps.LowSubmodule
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.UniformizingMaps
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition
variable {G g r : ℕ}

theorem traceIdentity_33 (H : matrixSymplecticGroup g ℝ) (x y : subringInProof_9 g r ℝ) : traceMvPolynomial H x y = (xᵀ * (H * y)).trace := by rw [traceMvPolynomial, Matrix.mul_assoc]

theorem expCondition_10 {φ : ℂ → ℝ} {C : ℝ} (h : ∀ u ∈ HsInProof, φ u ^ 2 ≤ C * zilberPinkHeightsIdentity u) : ExpCondition_15 φ := fun ε hε => by
  refine ⟨max 1 (5 * |C| / ε ^ 2), fun u hx hy => ?_⟩
  have a1 := (le_max_left _ _).trans hy
  have a2 := (div_le_iff₀ (by positivity)).1 ((le_max_right _ _).trans hy)
  have hu : u ∈ HsInProof := zero_lt_one.trans_le a1
  have a3 : zilberPinkHeightsIdentity u ≤ 5 * u.im := by
    rw [zilberPinkHeightsIdentity, div_le_iff₀ hu, Complex.sq_norm, normSq_apply]
    simp only [add_re, add_im, I_re, I_im]
    nlinarith [abs_le.1 hx]
  have a4Impl := mul_le_mul (le_abs_self C) a3 (zero_le_one.trans (oneBound_55 hu)) (abs_nonneg C)
  exact aLeB_7 (by nlinarith [h u hu]) (by positivity)
where aLeB_7 {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b := (abs_le_of_sq_le_sq' h hb).2

theorem valueEqZero_1372 {f : ℂ → ℝ} {u : ℂ} {c : ℝ} (h : ∀ᶠ z in 𝓝 u, f z = c) : relativeInequalityAtDet f u = 0 := by
  have hz : ∀ s : ℂ, (fun z => fderiv ℝ f z s) =ᶠ[𝓝 u] fun _ => 0 := fun s =>
    (Filter.EventuallyEq.fderiv (𝕜 := ℝ) (f := fun _ => c) h).mono fun z hz => by simp [hz]
  rw [relativeInequalityAtDet, (hz 1).fderiv_eq, (hz I).fderiv_eq]
  simp

theorem xLeMul {H : matrixSymplecticGroup g ℝ} (hH : H.PosDef) (P : subringInProof_9 g r ℝ →ₗ[ℝ] subringInProof_9 g r ℝ) (h1 : ∀ x, P (P x) = P x)
    (h2 : ∀ x y, traceMvPolynomial H (P x) y = traceMvPolynomial H x (P y)) (x : subringInProof_9 g r ℝ) : traceMvPolynomial H (x - P x) (x - P x) ≤ traceMvPolynomial H x x := by
  have a1 := h2 x (P x)
  have a2 := h2 x x
  have a3 := (aIdentity_45 hH (P x)).1
  simp only [traceIdentity_33, h1, transpose_sub, Matrix.sub_mul, Matrix.mul_sub, trace_sub] at *
  linarith

theorem castMatrixIdentity_7 (R : Type) [CommRing R] (γ δ : submoduleAddSubmonoid g) : castMatrix R (γ * δ) = castMatrix R γ * castMatrix R δ :=
  Matrix.map_mul (f := Int.castRingHom R)
theorem castMatrixEqOne_5 (R : Type) [CommRing R] : castMatrix R (1 : submoduleAddSubmonoid g) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem matrixEqCastMatrix_2 (γ : submoduleAddSubmonoid g) (x : subringInProof_9 g r ℚ) : matrixInProof_4 (castMatrix ℚ γ * x) = castMatrix ℝ γ * matrixInProof_4 x := by
  ext i j
  simp [matrixInProof_4, castMatrix, Matrix.mul_apply]
theorem matrixIdentity_172 {m n : Type} (x y : Matrix m n ℚ) : matrixInProof_4 (x - y) = matrixInProof_4 x - matrixInProof_4 y := by
  ext i j
  simp [matrixInProof_4]
theorem matrixIdentity_101 {m n : Type} (x y : Matrix m n ℚ) : matrixInProof_4 (x + y) = matrixInProof_4 x + matrixInProof_4 y := by
  ext i j
  simp [matrixInProof_4]
theorem matrixIdentity_93 {m n : Type} (c : ℚ) (x : Matrix m n ℚ) : matrixInProof_4 (c • x) = (c : ℝ) • matrixInProof_4 x := by
  ext i j
  simp [matrixInProof_4]
theorem matrixMemSubmoduleMatrix {m n : Type} {K : Submodule ℚ (Matrix m n ℚ)} {x : Matrix m n ℚ} (h : x ∈ K) : matrixInProof_4 x ∈ submoduleMatrix_6 ℝ K :=
  Submodule.subset_span ⟨x, h, rfl⟩
theorem nMembership {m n V : Type} [AddCommGroup V] [Module ℝ V] {K : Submodule ℚ (Matrix m n ℚ)} (N : Submodule ℝ V)
    (T : Matrix m n ℝ →ₗ[ℝ] V) (h : ∀ x ∈ K, T (matrixInProof_4 x) ∈ N) : ∀ x ∈ submoduleMatrix_6 ℝ K, T x ∈ N := fun _ hx =>
  Submodule.span_le (p := N.comap T) |>.2 (Set.image_subset_iff.2 h) hx
theorem mulEqZero_25 {Γ V : Type} [Group Γ] [AddCommGroup V] [Module ℝ V] {π : Γ →* submoduleAddSubmonoid g} {a : matrixSymplecticGroup g ℝ} (h : CastMatrixSubmoduleCondition π ℝ a)
    (χ : subringInProof_9 g r ℝ →ₗ[ℝ] V) {x : subringInProof_9 g r ℝ} (hx : ∀ γ, χ (castMatrix ℝ (π γ) * x) = χ x) : χ (a * x) = 0 := by
  obtain ⟨s, t, rfl, -⟩ := h
  simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, map_sum, map_smul, map_sub, hx,
    sub_self, smul_zero, Finset.sum_const_zero]
theorem linearMapIdApplyEq {Γ : Type} [Group Γ] {π : Γ →* submoduleAddSubmonoid g} {v v' : submoduleInProof_9 g} (h : CastMatrixSubmoduleCondition π ℝ (castAddNatAdd v - castAddNatAdd v'))
    {x : subringInProof_9 g r ℝ} (hx : ∀ γ, castMatrix ℝ (π γ) * x = x) : traceMvPolynomial (matrixCardIdentity v) x x = traceMvPolynomial (matrixCardIdentity v') x x := by
  have := mulEqZero_25 h LinearMap.id hx
  rw [LinearMap.id_apply, Matrix.sub_mul, sub_eq_zero] at this
  simp only [traceIdentity_33, matrixCardIdentity, Matrix.neg_mul, Matrix.mul_assoc, this]

section
variable {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (inrIdentitySubmodule G d e)} {Γ : Subgroup (submoduleAddSubmonoid G)}
  (X : MvPolynomialSubgroupSubmoduleStab h S Γ g r)
theorem analyticAtAnalyticAtFstGt : AnalyticOnNhdMatrixCondition ℝ (fun p : inrIdentitySubmodule G d e => X.v p.2.1) S ∧ AnalyticOnNhdMatrixCondition ℝ (fun p : inrIdentitySubmodule G d e => X.s₁ p.2.1) S ∧
    AnalyticOnNhdMatrixCondition ℝ (fun p : inrIdentitySubmodule G d e => X.s₂ p.2.1) S :=
  have a : ∀ p : inrIdentitySubmodule G d e, AnalyticAt ℂ (fun p : inrIdentitySubmodule G d e => p.2.1) p := fun _ => analyticAt_fst.comp analyticAt_snd
  ⟨fun i j p hp => analyticAtRestrictScalarsGt (X.ran p hp).1 (a p) rfl i j p rfl,
    fun i j p hp => analyticAtRestrictScalarsGt (X.ran p hp).2.1 (a p) rfl i j p rfl,
    fun i j p hp => analyticAtRestrictScalarsGt (X.ran p hp).2.2.1 (a p) rfl i j p rfl⟩
theorem matrixIdentity_417 {β : ℂ → inrIdentitySubmodule G d e} {u : ℂ} (hβ : AnalyticAt ℂ β u) (hu : β u ∈ S) (w : ℂ) :
    matrixInProof_35 ℝ (fun t => X.v (β t).2.1) u (I * w) = -(castAddNatAdd (X.pr (β u).2.1) * matrixInProof_35 ℝ (fun t => X.v (β t).2.1) u w) ∧
    matrixInProof_35 ℝ (fun t => X.s₂ (β t).2.1) u (I * w) = matrixInProof_35 ℝ (fun t => X.s₁ (β t).2.1) u w -
      (2 : ℝ)⁻¹ • bkImpl (X.v (β u).2.1) (matrixInProof_35 ℝ (fun t => X.v (β t).2.1) u w) := by
  have a : AnalyticAt ℂ (fun t => (β t).2.1) u := analyticAt_fst.comp (analyticAt_snd.comp hβ)
  obtain ⟨h1, h2, h3, -⟩ := X.ran _ hu
  rw [(matrixIdentity_824 h1 a rfl w).1, (matrixIdentity_824 h1 a rfl w).2, (matrixIdentity_824 h2 a rfl w).1, (matrixIdentity_824 h3 a rfl w).2]
  exact X.cr _ hu _
end

theorem hconnSubring : IdealConditionSubringCondition := by
  intro u1 j1Impl hValuationSubringGtPowerSeries hPowerSeriesGt memValuationBound sq totalDegreeEqElim hconnInProof_3 G g r d e _ _ h S Γ hc hconn X K hK hb
  obtain ⟨P, p1, p2, p3Impl, primrecGtPair⟩ := hconnInProof_3 G g r d e h S Γ hc hconn X K hK
  let Q : subringInProof_9 g r ℝ →ₗ[ℝ] subringInProof_9 g r ℝ := LinearMap.id - P
  have hQ : ∀ x, Q x = x - P x := fun _ => rfl
  let T : subringInProof_9 g r ℝ →ₗ[ℝ] subringInProof_9 g r ℝ :=
    { toFun := fun z => of fun i j => traceMvPolynomial (Matrix.J (Fin g) ℝ) (Q (single i j 1)) z
      map_add' := fun x y => by ext i j; simp [traceMvPolynomial, Matrix.mul_add]
      map_smul' := fun c x => by ext i j; simp [traceMvPolynomial] }
  have hT : ∀ p ∈ S, ∀ x, matrixCardIdentity (X.pr p.2.1) * Q x = T (-(castAddNatAdd (X.pr p.2.1) * x)) := fun p hp x => by
    ext i j
    have h1 := primrecGtPair p hp (single i j 1) x
    have h2 : (matrixCardIdentity (X.pr p.2.1) * Q x) i j = traceMvPolynomial (matrixCardIdentity (X.pr p.2.1)) (single i j 1) (Q x) := by
      rw [traceIdentity_33, transpose_single, trace_single_mul, one_smul]
    rw [h2]
    show _ = traceMvPolynomial _ _ _
    simp only [hQ, traceIdentity_33, matrixCardIdentity, transpose_sub, Matrix.sub_mul, Matrix.mul_sub, trace_sub, Matrix.neg_mul,
      Matrix.mul_neg, trace_neg, Matrix.mul_assoc] at h1 ⊢
    linarith
  have hpos : ∀ p ∈ S, (matrixCardIdentity (X.pr p.2.1)).PosDef := fun p hp => (j1Impl g _ (X.analyticAtGtPolynomial p hp).2).2.1.2.2
  have avImpl := (analyticAtAnalyticAtFstGt X).1
  have powIdentity_7 : AnalyticOnNhdMatrixCondition ℝ (fun p : inrIdentitySubmodule G d e => castAddNatAdd (X.pr p.2.1)) S := fun i j p hp =>
    analyticAtRestrictScalarsGt (hValuationSubringGtPowerSeries g).2.1 (analyticAtGt_15 X.toPderivGtCondition hp) (X.analyticAtGtPolynomial p hp).2 i j p rfl
  have aH : AnalyticOnNhdMatrixCondition ℝ (fun p : inrIdentitySubmodule G d e => matrixCardIdentity (X.pr p.2.1)) S := (matrixIdentity_501 (-mulLeftLinearMap _ ℝ (Matrix.J (Fin g) ℝ)) powIdentity_7).1
  have ay := (matrixIdentity_501 Q avImpl).1
  have hy : ∀ γ : Γ, ∀ p ∈ S, Q (X.v (submoduleInProof_13 γ.1 p.2.1)) = castMatrix ℝ (X.π γ) * Q (X.v p.2.1) := fun γ p hp => by
    rw [(X.law γ p hp).1, map_add, hQ, hQ, hQ, p3Impl, p2 _ (matrixMemSubmoduleMatrix (hb γ)), sub_self, add_zero, Matrix.mul_sub]
  let φ : inrIdentitySubmodule G d e → ℝ := fun p => √(1 + traceMvPolynomial (matrixCardIdentity (X.pr p.2.1)) (Q (X.v p.2.1)) (Q (X.v p.2.1)))
  have h0 : ∀ p ∈ S, 0 ≤ traceMvPolynomial (matrixCardIdentity (X.pr p.2.1)) (Q (X.v p.2.1)) (Q (X.v p.2.1)) := fun p hp =>
    traceIdentity_33 _ _ _ ▸ (aIdentity_45 (hpos p hp) _).1
  have key : ∀ (β : ℂ → inrIdentitySubmodule G d e) (u : ℂ), AnalyticAt ℂ β u → (∀ᶠ t in 𝓝 u, β t ∈ S) →
      0 ≤ relativeInequalityAtDet (fun t => φ (β t)) u ∧ (relativeInequalityAtDet (fun t => φ (β t)) u = 0 → matrixInProof_35 ℝ (fun t => Q (X.v (β t).2.1)) u 1 = 0) :=
    fun β u hβ hS => by
    have hu := hS.self_of_nhds
    refine sq _ _ _ _ _ _ u (analyticAtRestrictScalarsGt aH hβ hu) (analyticAtRestrictScalarsGt powIdentity_7 hβ hu) (analyticAtRestrictScalarsGt ay hβ hu)
      (analyticAtRestrictScalarsGt (matrixIdentity_501 T avImpl).1 hβ hu) ?_
    filter_upwards [hS, hβ.eventually_analyticAt] with t ht hβ'
    refine ⟨hpos _ ht, fun w => ⟨?_, ?_⟩⟩
    · have hτ : AnalyticAt ℂ (fun t => X.pr (β t).2.1) t := AnalyticAt.comp (f := β) (analyticAtGt_15 X.toPderivGtCondition ht) hβ'
      obtain ⟨h1, h2⟩ := matrixIdentity_824 (hValuationSubringGtPowerSeries g).2.1 hτ (X.analyticAtGtPolynomial _ ht).2 w
      have h3 : castAddNatAdd (X.pr (β t).2.1) * castAddNatAdd (X.pr (β t).2.1) = -1 := (j1Impl g _ (X.analyticAtGtPolynomial _ ht).2).2.1.1
      refine ((matrixIdentity_501 (-mulLeftLinearMap _ ℝ (Matrix.J (Fin g) ℝ)) (analyticAtRestrictScalarsGt powIdentity_7 hβ' ht)).2 t rfl w).trans ?_
      rw [h2, (hPowerSeriesGt g _ (X.analyticAtGtPolynomial _ ht).2 _).1, ← h1, matrixCardIdentity, neg_mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc (castAddNatAdd _), h3,
        neg_one_mul, mul_neg]
      rfl
    · rw [(matrixIdentity_501 Q (analyticAtRestrictScalarsGt avImpl hβ' ht)).2 t rfl, (matrixIdentity_501 T (analyticAtRestrictScalarsGt avImpl hβ' ht)).2 t rfl,
        (matrixIdentity_417 X hβ' ht w).1, hT _ ht]
  have hφ := memValuationBound G d e h S Γ hc hconn.isPreconnected φ (fun p hp => by
      have h1 := ((u1 ℝ _ S).1 _ _ _ _ _ ((u1 ℝ _ S).1 _ _ _ (fun p : inrIdentitySubmodule G d e => (Q (X.v p.2.1))ᵀ) _
        (fun i j => ay j i) aH).1 ay).1
      have h2 := analyticAt_const (v := (1 : ℝ)).fun_add (analyticAtGt_3 (traceLinearMap _ ℝ ℝ) fun i j => h1 i j p hp)
      exact ((h2.contDiffAt (n := ⊤)).sqrt (add_pos_of_pos_of_nonneg one_pos (h0 p hp)).ne').analyticAt)
    (fun γ hγ p hp => by
      have h1 : castMatrix ℝ (X.π ⟨γ, hγ⟩)⁻¹ * castMatrix ℝ (X.π ⟨γ, hγ⟩) = 1 := by rw [← castMatrixIdentity_7, inv_mul_cancel, castMatrixEqOne_5]
      have h2 : (castMatrix ℝ (X.π ⟨γ, hγ⟩))ᵀ * matrixCardIdentity (X.pr (submoduleInProof_13 γ p.2.1)) * castMatrix ℝ (X.π ⟨γ, hγ⟩) = matrixCardIdentity (X.pr p.2.1) := by
        rw [X.zMod_5 ⟨γ, hγ⟩ p hp, matrixCardIdentity, matrixCardIdentity, ((hValuationSubringGtPowerSeries g).2.2 _).2 _ (X.analyticAtGtPolynomial p hp).2, castMatrixMatrix]
        conv_rhs => rw [← castMatrixEqMatrix ℝ (X.π ⟨γ, hγ⟩)]
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, h1, Matrix.mul_one]
      simp only [φ, inrIdentity]
      rw [hy ⟨γ, hγ⟩ p hp, ← h2]
      simp only [traceMvPolynomial, transpose_mul, Matrix.mul_assoc])
    (fun β u hβ hS => (key β u hβ hS).1) fun β hβ => by
      obtain ⟨C, hC⟩ := X.matrixEqFinitePlace β hβ
      refine expCondition_10 (C := 1 + C) fun u hu => ?_
      have h1 := xLeMul (hpos _ (hβ.mem u hu)) P (fun x => p2 _ (p1 x)) (primrecGtPair _ (hβ.mem u hu)) (X.v (β u).2.1)
      rw [Real.sq_sqrt (add_nonneg zero_le_one (h0 _ (hβ.mem u hu))), hQ]
      linarith [(hC u hu).1, oneBound_55 hu]
  obtain ⟨p0, hp0⟩ := hconn.nonempty
  have hcst : ∀ p ∈ S, Q (X.v p0.2.1) = Q (X.v p.2.1) := fun p hp => by
    ext i j
    exact totalDegreeEqElim G d e h S Γ hc hconn.isPreconnected (fun p => Q (X.v p.2.1) i j) (ay i j) (fun β hβ hS =>
      congrFun (congrFun ((key β 0 hβ hS).2 (valueEqZero_1372 (hS.mono fun t ht => hφ _ ht p0 hp0))) i) j) p0 hp0 p hp
  refine ⟨Q (X.v p0.2.1), fun γ => (hy γ p0 hp0).symm.trans (hcst _ (hc.intermediateFieldAlgebraicNumbers γ.1 γ.2 p0 hp0)).symm, fun p hp => ?_⟩
  rw [hcst p hp, hQ, sub_sub_cancel]
  exact p1 _

theorem spanBoundHconn : SubalgebraSubringCondition_4 := by
  intro j1Impl spanBound_4 hconnInProof_3 G g r d e _ _ h S Γ hc hconn X B _ χ hχ
  let K : Submodule ℚ (subringInProof_9 g r ℚ) := Submodule.span ℚ {z | ∃ γ, ∃ x ∈ B, z = castMatrix ℚ (X.π γ) * x - x}
  have hK : ∀ γ, ∀ x ∈ B, castMatrix ℚ (X.π γ) * x - x ∈ K := fun γ x hx => Submodule.subset_span ⟨γ, x, hx, rfl⟩
  obtain ⟨P, p1, p2, p3Impl, primrecGtPair⟩ := hconnInProof_3 G g r d e h S Γ hc hconn X K fun δ z hz => by
    refine Submodule.span_le (p := K.comap (mulLeftLinearMap _ ℚ (castMatrix ℚ (X.π δ)))) |>.2 ?_ hz
    rintro _ ⟨γ, x, hx, rfl⟩
    have := K.sub_mem (hK (δ * γ) x hx) (hK δ x hx)
    rw [sub_sub_sub_cancel_right, map_mul, castMatrixIdentity_7, Matrix.mul_assoc, ← Matrix.mul_sub] at this
    exact this
  have h1 : ∀ z ∈ submoduleMatrix_6 ℝ K, χ z = 0 := nMembership ⊥ χ fun z hz => by
    show χ (matrixInProof_4 z) = 0
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨γ, x, hx, rfl⟩ := hz
      rw [matrixIdentity_172, matrixEqCastMatrix_2, map_sub, hχ γ _ (matrixMemSubmoduleMatrix hx), sub_self]
    | zero => rw [← sub_self 0, matrixIdentity_172, sub_self, map_zero]
    | add x y _ _ hx hy => rw [matrixIdentity_101, map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [matrixIdentity_93, map_smul, hx, smul_zero]
  have h2 : ∀ γ, ∀ x ∈ submoduleMatrix_6 ℝ B, castMatrix ℝ (X.π γ) * x - x ∈ submoduleMatrix_6 ℝ K := fun γ =>
    nMembership _ (mulLeftLinearMap _ ℝ (castMatrix ℝ (X.π γ)) - LinearMap.id) fun x hx => by
      have := matrixMemSubmoduleMatrix (hK γ x hx)
      rwa [matrixIdentity_172, matrixEqCastMatrix_2] at this
  obtain ⟨p0, hp0⟩ := hconn.nonempty
  have hpos : ∀ p ∈ S, (matrixCardIdentity (X.pr p.2.1)).PosDef := fun p hp => (j1Impl g _ (X.analyticAtGtPolynomial p hp).2).2.1.2.2
  obtain ⟨μ, hμ⟩ : ∃ μ : subringInProof_9 g r ℝ, ∀ z, χ z = (zᵀ * (matrixCardIdentity (X.pr p0.2.1) * μ)).trace :=
    ⟨(matrixCardIdentity (X.pr p0.2.1))⁻¹ * of fun i j => χ (single i j 1), fun z => by
      rw [mul_nonsing_inv_cancel_left _ _ (hpos p0 hp0).det_pos.ne'.isUnit, singleIdentity_39 χ z, Finset.sum_comm]
      rfl⟩
  refine ⟨(μᵀ * (matrixCardIdentity (X.pr p0.2.1) * μ)).trace, fun p hp x hx => ?_⟩
  have h3 : ∀ γ, castMatrix ℝ (X.π γ) * (x - P x) = x - P x := fun γ => by
    have := p2 _ (h2 γ x hx)
    rw [map_sub, p3Impl, sub_eq_sub_iff_sub_eq_sub, ← neg_inj, neg_sub, neg_sub] at this
    rw [Matrix.mul_sub, this]
  have h4 := traceBound_6 (hpos p0 hp0) (x - P x) μ
  rw [← hμ, map_sub, h1 _ (p1 x), sub_zero, ← traceIdentity_33,
    linearMapIdApplyEq ((spanBound_4 G d e h S Γ hc hconn g X.toPderivGtCondition).1 p0 hp0 p hp) h3, mul_comm] at h4
  exact h4.trans (mul_le_mul_of_nonneg_left (xLeMul (hpos p hp) P (fun x => p2 _ (p1 x)) (primrecGtPair p hp) x)
    (aIdentity_45 (hpos p0 hp0) μ).1)

end OptimalSubvarieties.UniformizingMaps
