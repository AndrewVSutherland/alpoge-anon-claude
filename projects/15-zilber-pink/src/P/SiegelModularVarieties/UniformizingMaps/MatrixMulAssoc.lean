import Mathlib
import P.SiegelModularVarieties.UniformizingMaps.Lift
import P.SiegelModularVarieties.UniformizingMaps.MatrixIdentity
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.UniformizingMaps
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition

theorem analyticAtEventuallyAll_2 {m n : Type} [Fintype m] [Fintype n] {f : ℂ → Matrix m n ℝ} {u : ℂ} (h : AnalyticOnNhdMatrixCondition ℝ f {u}) :
    ∀ᶠ z in 𝓝 u, AnalyticOnNhdMatrixCondition ℝ f {z} := by
  have : ∀ᶠ z in 𝓝 u, ∀ i j, AnalyticAt ℝ (fun x => f x i j) z :=
    eventually_all.2 fun i => eventually_all.2 fun j => (h i j u rfl).eventually_analyticAt
  filter_upwards [this] with z hz i j x hx
  exact hx ▸ hz i j

theorem matrixIdentity_901 {m n : Type} {f f' : ℂ → Matrix m n ℝ} {u : ℂ} (h : AnalyticOnNhdMatrixCondition ℝ f {u}) (h' : AnalyticOnNhdMatrixCondition ℝ f' {u}) :
    AnalyticOnNhdMatrixCondition ℝ (fun z => f z + f' z) {u} ∧ ∀ w, matrixInProof_35 ℝ (fun z => f z + f' z) u w = matrixInProof_35 ℝ f u w + matrixInProof_35 ℝ f' u w := by
  refine ⟨fun i j => (h i j).add (h' i j), fun w => ?_⟩
  ext i j
  simp only [matrixInProof_35, of_apply, Matrix.add_apply]
  rw [fderiv_fun_add (h i j u rfl).differentiableAt (h' i j u rfl).differentiableAt]
  rfl

theorem analyticAtEqMatrix (u1 : U1Impl) {p r : Type} [Fintype p] [Fintype r] {a b : ℂ → Matrix p r ℝ} {u : ℂ} (ha : AnalyticOnNhdMatrixCondition ℝ a {u})
    (hb : AnalyticOnNhdMatrixCondition ℝ b {u}) : AnalyticAt ℝ (fun z => ((a z)ᵀ * b z).trace) u ∧ ∀ w,
      fderiv ℝ (fun z => ((a z)ᵀ * b z).trace) u w = ((matrixInProof_35 ℝ a u w)ᵀ * b u).trace + ((a u)ᵀ * matrixInProof_35 ℝ b u w).trace := by
  obtain ⟨h1, h2⟩ := (u1 ℝ ℂ {u}).1 _ _ _ (fun z => (a z)ᵀ) b (fun i j => ha j i) hb
  refine ⟨analyticAtGt_3 (traceLinearMap r ℝ ℝ) fun i j => h1 i j u rfl, fun w => ?_⟩
  refine (fderivEqMatrix (traceLinearMap r ℝ ℝ) (fun i j => (h1 i j u rfl).differentiableAt) w).trans ?_
  rw [h2 u rfl, map_add]
  rfl

theorem matrixEqZero_101 (u1 : U1Impl) {m n : Type} {f : ℂ → Matrix m n ℝ} {u : ℂ} (h : AnalyticOnNhdMatrixCondition ℝ f {u}) :
    matrixInProof_35 ℝ (fun z => matrixInProof_35 ℝ f z (I * 1)) u 1 + matrixInProof_35 ℝ (fun z => matrixInProof_35 ℝ f z (I * I)) u I = 0 := by
  have h1 := fun v v' => ((u1 ℝ ℂ {u}).2.1 _ _ f h v).2 u rfl v'
  rw [h1 (I * I), mul_one, I_mul_I]
  ext i j
  simp [matrixInProof_35]

theorem fderivIdentity_111 {ψ : ℂ → ℝ} {u : ℂ} (hψ : AnalyticAt ℝ ψ u) (h0 : 0 ≤ ψ u) (w : ℂ) :
    fderiv ℝ (fun z => fderiv ℝ (fun x => √(1 + ψ x)) z w) u w =
      (2 * (1 + ψ u) * fderiv ℝ (fun z => fderiv ℝ ψ z w) u w - fderiv ℝ ψ u w ^ 2) / (4 * √(1 + ψ u) ^ 3) := by
  have h1 : 0 < 1 + ψ u := by linarith
  have h2 : (fun z => fderiv ℝ (fun x => √(1 + ψ x)) z w) =ᶠ[𝓝 u] fun z => (2 * √(1 + ψ z))⁻¹ * fderiv ℝ ψ z w := by
    filter_upwards [hψ.eventually_analyticAt,
      (continuousAt_const.add hψ.continuousAt).eventually (lt_mem_nhds h1)] with z hz hz'
    rw [((hz.differentiableAt.hasFDerivAt.const_add 1).sqrt (ne_of_gt hz')).fderiv]
    simp
  have hs := Real.sqrt_pos.2 h1
  have h3 := (((Real.hasDerivAt_sqrt h1.ne').const_mul 2).fun_inv (by positivity)).comp_hasFDerivAt
    (f := fun z => 1 + ψ z) u (hψ.differentiableAt.hasFDerivAt.const_add 1)
  have h4 : DifferentiableAt ℝ (fun z => fderiv ℝ ψ z w) u :=
    hψ.fderiv.differentiableAt.clm_apply (differentiableAt_const w)
  rw [h2.fderiv_eq]
  refine (congrArg (fun L => L w) (h3.fun_mul h4.hasFDerivAt).fderiv).trans ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Function.comp]
  have h5 := Real.sq_sqrt h1.le
  generalize √(1 + ψ u) = s at *
  rw [← h5]
  field_simp
  ring

theorem traceIdentity_71 {p r : Type} [Fintype p] [Fintype r] {M : Matrix p p ℝ} (h : Mᵀ = M) (a b : Matrix p r ℝ) :
    (aᵀ * (M * b)).trace = (bᵀ * (M * a)).trace := by
  rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, h, Matrix.mul_assoc]

theorem aIdentity_45 {p r : Type} [Fintype p] [Fintype r] {M : Matrix p p ℝ} (h : M.PosDef) (a : Matrix p r ℝ) :
    0 ≤ (aᵀ * (M * a)).trace ∧ ((aᵀ * (M * a)).trace = 0 → a = 0) := by
  have h1 : ∀ j, 0 ≤ (aᵀ * (M * a)) j j := fun j => h.posSemidef.dotProduct_mulVec_nonneg (aᵀ j)
  refine ⟨Finset.sum_nonneg fun j _ => h1 j, fun h0 => ?_⟩
  ext i j
  by_contra hNeInProof
  exact (h.dotProduct_mulVec_pos (x := aᵀ j) fun e => hNeInProof (congrFun e i)).ne'
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => h1 j).1 h0 j (Finset.mem_univ j))

theorem traceBound_6 {p r : Type} [Fintype p] [Fintype r] {M : Matrix p p ℝ} (h : M.PosDef) (a b : Matrix p r ℝ) :
    (aᵀ * (M * b)).trace ^ 2 ≤ (aᵀ * (M * a)).trace * (bᵀ * (M * b)).trace := by
  have := discrim_le_zero (a := (bᵀ * (M * b)).trace) (b := 2 * (aᵀ * (M * b)).trace) (c := (aᵀ * (M * a)).trace)
    fun t => by
      have h1 := (aIdentity_45 h (a + t • b)).1
      simp only [transpose_add, transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        trace_add, trace_smul, smul_eq_mul, traceIdentity_71 (M := M) h.1.eq b a] at h1
      linarith
  rw [discrim] at this
  linarith

theorem matrixMulAssoc_4 : AnalyticOnNhdCondition := by
  intro u1 p r _ _ _ H K y q u0 hH hK hy hq logHeightLeFinrank
  simp only [Matrix.mul_assoc]
  set ψ : ℂ → ℝ := fun u => ((y u)ᵀ * (H u * y u)).trace with hψ
  have mul := fun u => (u1 ℝ ℂ {u}).1
  obtain ⟨hP, hD⟩ := logHeightLeFinrank.self_of_nhds
  have d1 : ∀ w, ∀ᶠ u in 𝓝 u0, fderiv ℝ ψ u w =
      ((y u)ᵀ * (matrixInProof_35 ℝ q u (I * w) + matrixInProof_35 ℝ q u (I * w) + H u * (matrixInProof_35 ℝ K u (I * w) * y u))).trace := fun w => by
    filter_upwards [logHeightLeFinrank, analyticAtEventuallyAll_2 hH, analyticAtEventuallyAll_2 hy] with u h1 h2 h3
    obtain ⟨h4, h5⟩ := mul u _ _ _ H y h2 h3
    rw [(analyticAtEqMatrix u1 h3 h4).2, h5 u rfl, traceIdentity_71 (M := H u) h1.1.1.eq, (h1.2 w).1, (h1.2 w).2]
    simp only [Matrix.mul_add, trace_add, Matrix.mul_assoc]
    ring
  have hsym : ∀ w, (H u0 * matrixInProof_35 ℝ K u0 (I * w))ᵀ = H u0 * matrixInProof_35 ℝ K u0 (I * w) := fun w => by
    rw [← (hD w).1]
    exact matrixIdentity_84 (f := fun z => (H z)ᵀ) (logHeightLeFinrank.mono fun z hz => hz.1.1.eq) w
  have d2 : ∀ w, ∃ n : ℝ, ((matrixInProof_35 ℝ y u0 w)ᵀ * (H u0 * matrixInProof_35 ℝ y u0 w)).trace ≤ n ∧ fderiv ℝ ψ u0 w ^ 2 ≤ 2 * ψ u0 * n ∧
      fderiv ℝ (fun z => fderiv ℝ ψ z w) u0 w = n + 2 * ((y u0)ᵀ * matrixInProof_35 ℝ (fun z => matrixInProof_35 ℝ q z (I * w)) u0 w).trace +
        ((y u0)ᵀ * (H u0 * (matrixInProof_35 ℝ (fun z => matrixInProof_35 ℝ K z (I * w)) u0 w * y u0))).trace := fun w => by
    have a1 := ((u1 ℝ ℂ {u0}).2.1 _ _ q hq (I * w)).1
    obtain ⟨a2, a3⟩ := mul u0 _ _ _ _ y ((u1 ℝ ℂ {u0}).2.1 _ _ K hK (I * w)).1 hy
    obtain ⟨a4Impl, ackBound_2⟩ := mul u0 _ _ _ H _ hH a2
    obtain ⟨ackBound_3, a7⟩ := matrixIdentity_901 a1 a1
    obtain ⟨ackBound_5, valuationBoundContainsSpecialLe⟩ := matrixIdentity_901 ackBound_3 a4Impl
    rw [Filter.EventuallyEq.fderiv_eq (d1 w), (analyticAtEqMatrix u1 hy ackBound_5).2, valuationBoundContainsSpecialLe, a7, ackBound_2 u0 rfl, a3 u0 rfl, (d1 w).self_of_nhds,
      (hD w).1, ← (hD w).2]
    have s1 := traceIdentity_71 (r := r) (hsym w) (y u0)
    simp only [Matrix.mul_assoc] at s1
    generalize matrixInProof_35 ℝ K u0 (I * w) = A, matrixInProof_35 ℝ y u0 w = x at *
    have c1 := traceBound_6 hP (y u0) x
    have c2 := traceBound_6 hP (y u0) (x + A * y u0)
    refine ⟨(xᵀ * (H u0 * x)).trace + ((x + A * y u0)ᵀ * (H u0 * (x + A * y u0))).trace,
      le_add_of_nonneg_right (aIdentity_45 hP _).1, ?_, ?_⟩
    · rw [add_assoc, ← Matrix.mul_add (H u0), Matrix.mul_add (y u0)ᵀ, trace_add]
      nlinarith [sq_nonneg (((y u0)ᵀ * (H u0 * x)).trace - ((y u0)ᵀ * (H u0 * (x + A * y u0))).trace)]
    · have s2 := traceIdentity_71 (M := H u0) hP.1.eq (A * y u0) x
      simp only [transpose_add, Matrix.add_mul, Matrix.mul_add, trace_add, Matrix.mul_assoc]
      linarith [s1 x, s1 (A * y u0)]
  obtain ⟨n1, b1Impl, b2Impl, b3Impl⟩ := d2 1
  obtain ⟨n2Impl, b4Impl, pointSubmoduleLePow, phiInProof⟩ := d2 I
  have e1 := congrArg (fun Z => ((y u0)ᵀ * Z).trace) (matrixEqZero_101 u1 hq)
  have e2 := congrArg (fun Z => ((y u0)ᵀ * (H u0 * (Z * y u0))).trace) (matrixEqZero_101 u1 hK)
  simp only [Matrix.add_mul, Matrix.mul_add, trace_add, Matrix.mul_zero, Matrix.zero_mul, trace_zero] at e1 e2
  have p0 : 0 ≤ ψ u0 := (aIdentity_45 hP _).1
  have analyticAtGtPolynomial : AnalyticAt ℝ ψ u0 := (analyticAtEqMatrix u1 hy (mul u0 _ _ _ H y hH hy).1).1
  have p1 := aIdentity_45 hP (matrixInProof_35 ℝ y u0 1)
  have p2 := (aIdentity_45 hP (matrixInProof_35 ℝ y u0 I)).1
  have hs : 0 < 4 * √(1 + ψ u0) ^ 3 := by positivity
  have key : 2 * (n1 + n2Impl) ≤ relativeInequalityAtDet (fun u => √(1 + ψ u)) u0 * (4 * √(1 + ψ u0) ^ 3) := by
    have e3Impl : fderiv ℝ (fun z => fderiv ℝ ψ z I) u0 I = n1 + n2Impl - fderiv ℝ (fun z => fderiv ℝ ψ z 1) u0 1 := by
      linarith
    rw [relativeInequalityAtDet, fderivIdentity_111 analyticAtGtPolynomial p0, fderivIdentity_111 analyticAtGtPolynomial p0, ← add_div, div_mul_cancel₀ _ hs.ne', e3Impl]
    linarith
  refine ⟨nonneg_of_mul_nonneg_left (le_trans (by linarith [p1.1]) key) hs, fun h0 => p1.2 ?_⟩
  rw [h0, zero_mul] at key
  linarith [p1.1]

end OptimalSubvarieties.UniformizingMaps
