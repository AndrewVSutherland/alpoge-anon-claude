import Mathlib
import P.SiegelModularVarieties.UniformizingMaps.SpanBoundHconn
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.UniformizingMaps
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition
variable {G g r : ℕ}

def subringSubalgebra (R : Type) [Field R] : subringInProof_9 g r R →ₗ[R] subringInProof_9 g r R →ₗ[R] subalgebraInProof_3 r R := LinearMap.mk₂ R bkImpl
  (fun a b c => by simp only [bkImpl, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [bkImpl, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
  (fun a b c => by simp only [bkImpl, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [bkImpl, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
theorem reindexIdentity {R : Type} [Field R] (x y : subringInProof_9 g r R) : bkImpl x y = subringSubalgebra R x y := rfl
theorem negSubSubringEq {R : Type} [Field R] (x y : subringInProof_9 g r R) : bkImpl x y = -bkImpl y x := (neg_sub _ _).symm
theorem invEqLeftInvMapMulEq {R : Type} [Field R] (γ : submoduleAddSubmonoid g) (x y : subringInProof_9 g r R) : bkImpl (castMatrix R γ * x) (castMatrix R γ * y) = bkImpl x y := by
  unfold bkImpl
  conv_rhs => rw [← castMatrixEqMatrix R γ]
  simp only [transpose_mul, Matrix.mul_assoc]
theorem matrixIdentity_221 (x y : subringInProof_9 g r ℚ) : matrixInProof_4 (bkImpl x y) = bkImpl (matrixInProof_4 x) (matrixInProof_4 y) := by
  have hJImpl : (Matrix.J (Fin g) ℚ).map (Rat.castHom ℝ) = Matrix.J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [Matrix.J, one_apply, apply_ite (Rat.cast : ℚ → ℝ)]
  have h : ∀ x y : subringInProof_9 g r ℚ, matrixInProof_4 (xᵀ * Matrix.J (Fin g) ℚ * y) = (matrixInProof_4 x)ᵀ * Matrix.J (Fin g) ℝ * matrixInProof_4 y := fun x y => by
    rw [← hJImpl]
    exact (Matrix.map_mul (f := Rat.castHom ℝ)).trans (congrArg (· * matrixInProof_4 y) (Matrix.map_mul (f := Rat.castHom ℝ)))
  rw [bkImpl, matrixIdentity_172, h, h, bkImpl]
def matrixInProof_275 (m n : Type) : Matrix m n ℚ →ₗ[ℚ] Matrix m n ℝ where
  toFun := matrixInProof_4
  map_add' := matrixIdentity_101
  map_smul' := fun c x => by rw [matrixIdentity_93, Rat.cast_smul_eq_qsmul]; rfl

section
variable {Γ : Type} [Group Γ] {π : Γ →* submoduleAddSubmonoid g}
theorem mvPolynomialIdentity_140 (π : Γ →* submoduleAddSubmonoid g) (ν : matrixSymplecticGroup g ℚ →ₗ[ℚ] ℚ) : (fun γ => ν (castMatrix ℚ (π γ))) ∈ aevalEqZero_4 π := by
  have h : (fun γ => ν (castMatrix ℚ (π γ))) = ∑ i, ∑ j, ν (single i j 1) • fun γ => ((π γ).1 i j : ℚ) := by
    funext γ
    rw [matrix_eq_sum_single (castMatrix ℚ (π γ))]
    simp only [map_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
    rfl
  rw [h]
  exact sum_mem fun i _ => sum_mem fun j _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self ((i, j) : nonUnitalSubalgebra g × nonUnitalSubalgebra g))) _

theorem valueEqZero_781 {b : Γ → subringInProof_9 g r ℚ} {B : Submodule ℚ (subringInProof_9 g r ℚ)} (hd : SubringSubalgebraCondition_13 π b B) (θ : subringInProof_9 g r ℝ →ₗ[ℝ] ℝ)
    (θ' : matrixSymplecticGroup g ℝ →ₗ[ℝ] ℝ) (c : ℝ) (h : ∀ γ, θ (matrixInProof_4 (b γ)) = c - θ' (castMatrix ℝ (π γ))) : ∀ x ∈ submoduleMatrix_6 ℝ B, θ x = 0 :=
  nMembership ⊥ θ fun x hx => (Module.forall_dual_apply_eq_zero_iff ℚ (θ (matrixInProof_4 x))).1 fun l => by
    refine hd (l ∘ₗ θ.restrictScalars ℚ ∘ₗ matrixInProof_275 _ _) ?_ x hx
    convert (aevalEqZero_4 π).sub_mem ((aevalEqZero_4 π).algebraMap_mem (l c)) (mvPolynomialIdentity_140 π (l ∘ₗ θ'.restrictScalars ℚ ∘ₗ matrixInProof_275 _ _)) using 1
    funext γ
    have : matrixInProof_4 (castMatrix ℚ (π γ)) = castMatrix ℝ (π γ) := by
      ext i j
      simp [matrixInProof_4, castMatrix]
    show l (θ (matrixInProof_4 (b γ))) = l c - l (θ' (matrixInProof_4 _))
    rw [h, map_sub, this]

theorem castMatrixMemSubmoduleMatrix {B : Submodule ℚ (subringInProof_9 g r ℚ)} (h : Stab π B) (γ : Γ) : ∀ x ∈ submoduleMatrix_6 ℝ B, castMatrix ℝ (π γ) * x ∈ submoduleMatrix_6 ℝ B :=
  nMembership _ (mulLeftLinearMap _ ℝ (castMatrix ℝ (π γ))) fun x hx => by
    have := matrixMemSubmoduleMatrix (h γ x hx)
    rwa [matrixEqCastMatrix_2] at this
end

theorem valueEqZero_1149 (u1 : U1Impl) {a b : ℂ → ℝ} {u : ℂ} (hb : AnalyticAt ℝ b u)
    (h : ∀ᶠ z in 𝓝 u, ∀ w, fderiv ℝ b z (I * w) = fderiv ℝ a z w) : relativeInequalityAtDet a u = 0 := by
  have h1 : ∀ w, (fun z => fderiv ℝ a z w) =ᶠ[𝓝 u] fun z => fderiv ℝ b z (I * w) := fun w =>
    h.mono fun z hz => (hz w).symm
  rw [relativeInequalityAtDet, (h1 1).fderiv_eq, (h1 I).fderiv_eq]
  exact congrFun (congrFun (matrixEqZero_101 u1 (f := fun z => of fun _ _ : Unit => b z) fun _ _ _ hx => hx ▸ hb) ()) ()

theorem differentiableAtGtAdd_5 {a b : ℂ → ℝ} {u : ℂ} (ha : DifferentiableAt ℝ a u) (hb : DifferentiableAt ℝ b u)
    (h : ∀ w, fderiv ℝ b u (I * w) = fderiv ℝ a u w) : DifferentiableAt ℂ (fun z => (a z : ℂ) + b z * I) u := by
  have h1 := (ofRealCLM.hasFDerivAt.comp u ha.hasFDerivAt).add
    ((ofRealCLM.hasFDerivAt.comp u hb.hasFDerivAt).mul_const I)
  refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨h1.differentiableAt, ?_⟩
  have h2 := h 1
  have h3 := h I
  rw [I_mul_I, map_neg] at h3
  rw [mul_one] at h2
  rw [show fderiv ℝ (fun z => (a z : ℂ) + b z * I) u = _ from h1.fderiv]
  apply Complex.ext <;> simp [h2, ← h3]

theorem spanBoundHconn_2 : IdealConditionRangeCondition := by
  intro u1 j1Impl _ _ memValuationBound spanBoundHconn_4 totalDegreeEqElim spanBound_4 aevalEqNorm_2 G g r d e _ _ h S Γ hc hconn X B y W l χ hl hχ
  obtain ⟨p0, hp0⟩ := hconn.nonempty
  obtain ⟨avImpl, a1, a2⟩ := analyticAtAnalyticAtFstGt X
  have hspImpl := (spanBound_4 G d e h S Γ hc hconn g X.toPderivGtCondition).1
  have hb := fun γ => matrixMemSubmoduleMatrix (W.mem γ)
  have hby : ∀ γ x, bkImpl (castMatrix ℝ (X.π γ) * x) y = bkImpl x y := fun γ x => by
    conv_lhs => rw [← W.inv γ, invEqLeftInvMapMulEq]
  have hinv : ∀ γ, ∀ x ∈ submoduleMatrix_6 ℝ B, χ (castMatrix ℝ (X.π γ) * x) = χ x := fun γ x hx => by
    refine sub_eq_zero.1 (valueEqZero_781 W.subalgebraEvalGt (χ ∘ₗ mulLeftLinearMap _ ℝ (castMatrix ℝ (X.π γ)) - χ) 0 0 (fun δ => ?_) x hx)
    have h1 := hχ (γ * δ)
    have h2 := hχ γ
    have h3 := hχ δ
    have h4 := hl _ (hb γ) _ (castMatrixMemSubmoduleMatrix W.adjoinLeSubmodule γ _ (hb δ))
    have h5 := hby γ (matrixInProof_4 (X.b δ))
    rw [X.castGtDistinct.boundedDegree_11, X.castGtDistinct.coeffMemW] at h1
    simp only [matrixIdentity_101, matrixIdentity_93, matrixIdentity_221, matrixEqCastMatrix_2] at h1
    simp only [reindexIdentity] at h1 h2 h3 h4 h5
    simp only [map_add, map_smul, LinearMap.add_apply, h4, h5, smul_zero] at h1 h2 h3
    show χ (castMatrix ℝ (X.π γ) * matrixInProof_4 (X.b δ)) - χ (matrixInProof_4 (X.b δ)) = 0 - 0
    linarith
  let lv : subringInProof_9 g r ℝ →ₗ[ℝ] ℝ := (2 : ℝ)⁻¹ • l ∘ₗ (subringSubalgebra ℝ).flip y
  have hlv : ∀ x, lv x = 2⁻¹ * l (bkImpl x y) := fun _ => rfl
  have hNormStrictBound : ∀ z ∈ submoduleMatrix_6 ℝ B, ∀ v, v - y ∈ submoduleMatrix_6 ℝ B → l (bkImpl z v) = l (bkImpl z y) := fun z hz v hvImpl => by
    have := hl z hz _ hvImpl
    rwa [reindexIdentity, map_sub, map_sub, sub_eq_zero] at this
  let F : (inrIdentitySubmodule G d e → subalgebraInProof_3 r ℝ) → (subringInProof_9 g r ℝ →ₗ[ℝ] ℝ) → inrIdentitySubmodule G d e → ℝ := fun s θ p => l (s p) + θ (X.v p.2.1)
  have relIntermediateField : ∀ s θ, AnalyticOnNhdMatrixCondition ℝ s S → ∀ p ∈ S, AnalyticAt ℝ (F s θ) p := fun s θ hs p hp =>
    (analyticAtGt_3 l fun i j => hs i j p hp).fun_add (analyticAtGt_3 θ fun i j => avImpl i j p hp)
  have hAnalyticAt_7 : ∀ s θ, AnalyticOnNhdMatrixCondition ℝ s S → ∀ {β : ℂ → inrIdentitySubmodule G d e} {u}, AnalyticAt ℂ β u → β u ∈ S →
      AnalyticAt ℝ (fun t => F s θ (β t)) u := fun s θ hs β u hβ hu =>
    AnalyticAt.comp (f := β) (relIntermediateField s θ hs _ hu) hβ.restrictScalars
  have natStarIdentityGt : ∀ s θ, AnalyticOnNhdMatrixCondition ℝ s S → ∀ {β : ℂ → inrIdentitySubmodule G d e} {u}, AnalyticAt ℂ β u → β u ∈ S → ∀ w,
      fderiv ℝ (fun t => F s θ (β t)) u w = l (matrixInProof_35 ℝ (fun t => s (β t)) u w) + θ (matrixInProof_35 ℝ (fun t => X.v (β t).2.1) u w) :=
    fun s θ hs β u hβ hu w => by
    have h1 := fun i j => analyticAtRestrictScalarsGt hs hβ hu i j u rfl
    have h2 := fun i j => analyticAtRestrictScalarsGt avImpl hβ hu i j u rfl
    rw [← fderivEqMatrix l fun i j => (h1 i j).differentiableAt, ← fderivEqMatrix θ fun i j => (h2 i j).differentiableAt]
    exact congrArg (fun L => L w) (fderiv_fun_add (analyticAtGt_3 l h1).differentiableAt (analyticAtGt_3 θ h2).differentiableAt)
  have cr : ∀ θ θ' : subringInProof_9 g r ℝ →ₗ[ℝ] ℝ, (∀ p ∈ S, ∀ z ∈ submoduleMatrix_6 ℝ B, lv z - θ' (castAddNatAdd (X.pr p.2.1) * z) = θ z) →
      ∀ {β : ℂ → inrIdentitySubmodule G d e} {u}, AnalyticAt ℂ β u → (∀ᶠ t in 𝓝 u, β t ∈ S) → ∀ w,
        fderiv ℝ (fun t => F (fun p => X.s₂ p.2.1) θ' (β t)) u (I * w) =
          fderiv ℝ (fun t => F (fun p => X.s₁ p.2.1) θ (β t)) u w := fun θ θ' hθ β u hβ hS w => by
    have hu := hS.self_of_nhds
    have hz := matrixMemL _ (fun i j => (analyticAtRestrictScalarsGt avImpl hβ hu i j u rfl).differentiableAt) y
      (hS.mono fun t ht => (W.pt _ ht).1) w
    rw [natStarIdentityGt _ _ a1 hβ hu, natStarIdentityGt _ _ a2 hβ hu, (matrixIdentity_417 X hβ hu w).1, (matrixIdentity_417 X hβ hu w).2, ← hθ _ hu _ hz, hlv,
      map_neg, map_sub, map_smul, negSubSubringEq (X.v _), map_neg, hNormStrictBound _ hz _ (W.pt _ hu).1, smul_eq_mul]
    ring
  have hJImpl : ∀ p ∈ S, castAddNatAdd (X.pr p.2.1) * castAddNatAdd (X.pr p.2.1) = -1 := fun p hp => (j1Impl g _ (X.analyticAtGtPolynomial p hp).2).2.1.1
  have hpos : ∀ p ∈ S, (matrixCardIdentity (X.pr p.2.1)).PosDef := fun p hp => (j1Impl g _ (X.analyticAtGtPolynomial p hp).2).2.1.2.2
  let subringMulLeftLinearMap : subringInProof_9 g r ℝ →ₗ[ℝ] ℝ := χ ∘ₗ mulLeftLinearMap _ ℝ (castAddNatAdd (X.pr p0.2.1))
  have hSubmoduleMatrixIdentity_108 : ∀ p ∈ S, ∀ z ∈ submoduleMatrix_6 ℝ B, subringMulLeftLinearMap (castAddNatAdd (X.pr p.2.1) * z) = -χ z := fun p hp z hz => by
    have := mulEqZero_25 (hspImpl p0 hp0 p hp) χ fun γ => hinv γ _ ((W.pt p hp).2 z hz)
    rw [Matrix.sub_mul, map_sub, sub_eq_zero, ← Matrix.mul_assoc (castAddNatAdd (X.pr p.2.1)), hJImpl p hp, Matrix.neg_mul,
      Matrix.one_mul, map_neg] at this
    exact this
  have hUnivEqMul_2 := @cr (lv - χ) (-subringMulLeftLinearMap) fun p hp z hz => by
    rw [LinearMap.neg_apply, hSubmoduleMatrixIdentity_108 p hp z hz, neg_neg, LinearMap.sub_apply]
  have hφ := memValuationBound G d e h S Γ hc hconn.isPreconnected _ (relIntermediateField _ (lv - χ) a1) (fun γ hγ p hp => by
      obtain ⟨h1, -, h2⟩ := X.law ⟨γ, hγ⟩ p hp
      have h3 := hχ ⟨γ, hγ⟩
      have h4 := hinv ⟨γ, hγ⟩ _ (W.pt p hp).1
      have h5 := castMatrixMemSubmoduleMatrix W.adjoinLeSubmodule ⟨γ, hγ⟩ _ (W.pt p hp).1
      rw [Matrix.mul_sub, W.inv] at h4 h5
      show l (X.s₁ (submoduleInProof_13 γ p.2.1)) + (lv - χ) (X.v (submoduleInProof_13 γ p.2.1)) = l _ + _
      rw [h1, h2]
      simp only [map_add, map_sub, map_smul, LinearMap.sub_apply, hlv, hby, hNormStrictBound _ (hb _) _ h5, smul_eq_mul] at h3 h4 ⊢
      linarith)
    (fun β u hβ hS => (valueEqZero_1149 u1 (hAnalyticAt_7 _ _ a2 hβ hS.self_of_nhds)
      ((hβ.eventually_analyticAt.and hS.eventually_nhds).mono fun z hz => hUnivEqMul_2 hz.1 hz.2)).ge) fun β hβ => by
      obtain ⟨C, hC⟩ := X.matrixEqFinitePlace β hβ
      obtain ⟨C', hC'⟩ := aevalEqNorm_2 G g r d e h S Γ hc hconn X B W.adjoinLeSubmodule χ hinv
      have o : IsOpen HsInProof := isOpen_lt continuous_const continuous_im
      have l1 := spanBoundHconn_4 (fun u => (F (fun p => X.s₁ p.2.1) lv (β u) : ℂ) + F (fun p => X.s₂ p.2.1) 0 (β u) * I)
        (fun u hu => (differentiableAtGtAdd_5 (hAnalyticAt_7 _ _ a1 (hβ.analyticAtGtPolynomial u hu) (hβ.mem u hu)).differentiableAt
          (hAnalyticAt_7 _ _ a2 (hβ.analyticAtGtPolynomial u hu) (hβ.mem u hu)).differentiableAt (cr lv 0 (fun _ _ _ _ => sub_zero _) (hβ.analyticAtGtPolynomial u hu)
            (Filter.mem_of_superset (o.mem_nhds hu) hβ.mem))).differentiableWithinAt)
        ⟨C * ∑ i, ∑ j, |l (single i j 1)|, fun u hu => by
          have : ((F (fun p => X.s₁ p.2.1) lv (β u) : ℂ) + F (fun p => X.s₂ p.2.1) 0 (β u) * I).im =
              l (X.s₂ (β u).2.1) := by simp [F]
          rw [this, singleIdentity_39 l, mul_right_comm, Finset.mul_sum]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [Finset.mul_sum]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right ((hC u hu).2 i j) (abs_nonneg _)⟩
      have l2Impl : ExpCondition_15 fun u => -χ (X.v (β u).2.1) := expCondition_10
        (C := 2 * χ y ^ 2 + 2 * (|C'| * (2 * C + 2 * traceMvPolynomial (matrixCardIdentity (X.pr p0.2.1)) y y))) fun u hu => by
          have hm := hβ.mem u hu
          have h1 := hC' _ hm _ (W.pt _ hm).1
          have h2 := (aIdentity_45 (hpos _ hm) (X.v (β u).2.1 + y)).1
          have h3 := (aIdentity_45 (hpos _ hm) (X.v (β u).2.1 - y)).1
          have h4 := (aIdentity_45 (hpos _ hm) y).1
          have h5 := (hC u hu).1
          have hk := oneBound_55 hu
          rw [linearMapIdApplyEq (hspImpl p0 hp0 _ hm) W.inv]
          rw [← traceIdentity_33] at h3 h4
          have h6Impl : traceMvPolynomial (matrixCardIdentity (X.pr (β u).2.1)) (X.v (β u).2.1 - y) (X.v (β u).2.1 - y) ≤
              (2 * C + 2 * traceMvPolynomial (matrixCardIdentity (X.pr (β u).2.1)) y y) * zilberPinkHeightsIdentity u := by
            have := le_mul_of_one_le_right h4 hk
            simp only [traceIdentity_33, transpose_add, transpose_sub, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
              Matrix.mul_sub, trace_add, trace_sub] at h2 h5 this ⊢
            linarith
          have h7 := h1.trans (mul_le_mul (le_abs_self C') h6Impl h3 (abs_nonneg _))
          rw [map_sub] at h7
          nlinarith [sq_nonneg (χ (X.v (β u).2.1) - 2 * χ y), le_mul_of_one_le_right (sq_nonneg (χ y)) hk]
      intro ε hε
      obtain ⟨hMap_4, h1⟩ := l1 (ε / 2) (half_pos hε)
      obtain ⟨hMap_6, h2⟩ := l2Impl (ε / 2) (half_pos hε)
      refine ⟨max hMap_4 hMap_6, fun u hx hy => ?_⟩
      have h3 := (le_abs_self _).trans (h1 u hx ((le_max_left _ _).trans hy))
      have h4 := h2 u hx ((le_max_right _ _).trans hy)
      simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im] at h3
      simp only [F, LinearMap.sub_apply] at h3 ⊢
      linarith
  have hψ := totalDegreeEqElim G d e h S Γ hc hconn.isPreconnected _ (relIntermediateField _ (-subringMulLeftLinearMap) a2) fun β hβ hS => by
    have h1 := hUnivEqMul_2 hβ hS (-I)
    rw [mul_neg, I_mul_I, neg_neg, Filter.EventuallyEq.fderiv_eq (f := fun _ => _)
      (hS.mono fun t ht => hφ _ ht p0 hp0)] at h1
    simpa using h1
  have hz := valueEqZero_781 W.subalgebraEvalGt subringMulLeftLinearMap (subringMulLeftLinearMap ∘ₗ mulRightLinearMap _ ℝ (X.v p0.2.1)) (subringMulLeftLinearMap (X.v p0.2.1)) fun γ => by
    obtain ⟨h1, h2, -⟩ := X.law γ p0 hp0
    have h3 : l (X.s₂ (submoduleInProof_13 γ.1 p0.2.1)) + -subringMulLeftLinearMap (X.v (submoduleInProof_13 γ.1 p0.2.1)) = l _ + -subringMulLeftLinearMap _ :=
      hψ _ (hc.intermediateFieldAlgebraicNumbers γ.1 γ.2 p0 hp0) p0 hp0
    rw [h1, h2, map_add] at h3
    show _ = _ - subringMulLeftLinearMap (castMatrix ℝ (X.π γ) * X.v p0.2.1)
    linarith
  have hz' : ∀ x ∈ submoduleMatrix_6 ℝ B, χ x = 0 := fun x hx =>
    neg_eq_zero.1 ((hSubmoduleMatrixIdentity_108 p0 hp0 x hx).symm.trans (hz _ ((W.pt p0 hp0).2 x hx)))
  refine ⟨hz', fun p hp q hq => ?_⟩
  have h1 := (submoduleMatrix_6 ℝ B).sub_mem (W.pt p hp).1 (W.pt q hq).1
  rw [sub_sub_sub_cancel_right] at h1
  have h2 := hz _ h1
  have h3 := hz' _ h1
  have h4 := hφ p hp q hq
  have h5 := hψ p hp q hq
  rw [map_add, map_smul, smul_eq_mul, ← hlv]
  simp only [F, LinearMap.sub_apply, LinearMap.neg_apply, map_sub] at h2 h3 h4 h5 ⊢
  constructor <;> linarith

end OptimalSubvarieties.UniformizingMaps
