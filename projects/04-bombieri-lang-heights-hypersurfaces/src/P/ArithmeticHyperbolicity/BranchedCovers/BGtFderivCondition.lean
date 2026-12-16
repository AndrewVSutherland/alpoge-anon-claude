import P.ArithmeticHyperbolicity.BranchedCovers.Algebraic

noncomputable section

open Metric Set Topology Filter

namespace Arithmetic.MilnorWood.CoversAndRothBounds
open Hyperbolic (Space detIdentity tendstoGtAtTop_3)

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n : ℕ}

private lemma mvPolynomialNeZero_18 {Q : MvPolynomial (Fin n) ℂ} (hQ : Q ≠ 0) {S : Set (Space n)}
    {w : Space n} (hS : S ∈ 𝓝 w) : ∃ ζ ∈ S, MvPolynomial.eval ζ Q ≠ 0 := by
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hS
  refine hQ (MvPolynomial.funext_set (fun i => ball (w i) ε)
    (fun i => infinite_of_mem_nhds (w i) (ball_mem_nhds (w i) hε)) fun x hx => ?_)
  rw [map_zero]
  apply hcon x
  apply hball
  rw [ball_pi w hε]
  exact hx

private lemma spaceLeDetIdentity (H : MvPolynomial (Fin n) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ : Space n, ‖MvPolynomial.eval ζ H‖ ≤ C * (1 + detIdentity ζ) ^ H.totalDegree := by
  refine ⟨∑ s ∈ H.support, ‖H.coeff s‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun ζ => ?_⟩
  have hContDiffEqContDiffId : 0 ≤ detIdentity ζ := Finset.sum_nonneg fun _ _ => by positivity
  have hT : 1 ≤ 1 + detIdentity ζ := by linarith
  have hcoord : ∀ i, ‖ζ i‖ ≤ 1 + detIdentity ζ := fun i => by
    have hi : ‖ζ i‖ ^ 2 ≤ detIdentity ζ :=
      Finset.single_le_sum (f := fun j => ‖ζ j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)
    nlinarith [sq_nonneg (‖ζ i‖ - 1)]
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ∏ i, ‖ζ i ^ s i‖ ≤ ∏ i, (1 + detIdentity ζ) ^ s i := by
        simp_rw [norm_pow]
        gcongr with i
        exact hcoord i
    _ = (1 + detIdentity ζ) ^ ∑ i, s i := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (1 + detIdentity ζ) ^ H.totalDegree := by
        refine pow_le_pow_right₀ hT ?_
        have := MvPolynomial.le_totalDegree hs
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this

private lemma valuationEqOne {R : Subalgebra k K} (φ : MvPolynomialAevalCondition R) : φ.val 1 = 1 := by
  simp only [MvPolynomialAevalCondition.val, R.one_mem, ↓reduceDIte]
  exact map_one (show R →ₐ[k] ℂ from φ)

private lemma algebraMapInProof_2 {R : Subalgebra k K} {a b : K} (ha : a ∈ R) (hb : b ∈ R) (φ : MvPolynomialAevalCondition R) :
    φ.val (a * b) = φ.val a * φ.val b := by
  simp only [MvPolynomialAevalCondition.val, ha, hb, R.mul_mem ha hb, ↓reduceDIte]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨a, ha⟩ ⟨b, hb⟩

private lemma matrixIdentity_1171 {R : Subalgebra k K} {z : Fin n → K} {D : Fin n → Derivation k K K}
    (h : ∀ i j, D j (z i) ∈ R) :
    arithmeticEqMvPolynomial D z ∈ R ∧ ∀ φ : MvPolynomialAevalCondition R, φ.val (arithmeticEqMvPolynomial D z) = (Matrix.of fun i j => φ.val (D j (z i))).det := by
  let M : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => ⟨D j (z i), h i j⟩
  have e : ((M.det : R) : K) = arithmeticEqMvPolynomial D z := by
    change (R.val : R →+* K) M.det = _
    rw [RingHom.map_det]
    rfl
  refine ⟨e ▸ M.det.2, fun φ => ?_⟩
  have hmem : arithmeticEqMvPolynomial D z ∈ R := e ▸ M.det.2
  simp only [MvPolynomialAevalCondition.val, hmem, ↓reduceDIte]
  have e' : (⟨arithmeticEqMvPolynomial D z, hmem⟩ : R) = M.det := Subtype.ext e.symm
  rw [e', show (show R →ₐ[k] ℂ from φ) M.det = ((show R →ₐ[k] ℂ from φ) : R →+* ℂ) M.det from rfl,
    RingHom.map_det]
  congr 1
  ext i j
  simp [M, h i j]
  rfl

private lemma t2SpaceInProof_3 (R : Subalgebra k K) : T2Space (MvPolynomialAevalCondition R) := by
  refine T2Space.of_injective_continuous (f := fun (φ : MvPolynomialAevalCondition R) (s : K) => φ.val s) (fun φ ψ hφψ => ?_)
    continuous_induced_dom
  refine AlgHom.ext (φ₁ := (show R →ₐ[k] ℂ from φ)) (φ₂ := (show R →ₐ[k] ℂ from ψ)) fun s => ?_
  have := congrFun hφψ s
  simpa [MvPolynomialAevalCondition.val, s.2] using this

private lemma continuousInlIdentity {R : Subalgebra k K} {ι : Type} (s : ι → K) :
    Continuous (MvPolynomialAevalCondition.inlIdentity s : MvPolynomialAevalCondition R → ι → ℂ) :=
  continuous_pi fun i => (continuous_apply (s i)).comp
    (continuous_induced_dom (f := fun (φ : MvPolynomialAevalCondition R) (t : K) => φ.val t))

private lemma fderivIdentity_124 {R : Subalgebra k K} {U : SpaceMvPolynomialIsCoveringMapOnData (MvPolynomialAevalCondition R) n} {z : Fin n → K}
    {D : Fin n → Derivation k K K} (hD : FderivCondition_3 U D) (hz : ∀ i, z i ∈ R) (t2SpaceInProof_4 : ∀ i, U.OpensDifferentiableAtToMulData (MvPolynomialAevalCondition.val (z i)))
    {O : Set (Space n)} {σ : Space n → MvPolynomialAevalCondition R} (hσ : U.IsOpenDifferentiableOnCondition O σ) {ζ : Space n} (hζ : ζ ∈ O) :
    (fderiv ℂ (MvPolynomialAevalCondition.inlIdentity z ∘ σ) ζ).det = (σ ζ).val (arithmeticEqMvPolynomial D z) := by
  have hdiff : ∀ i, DifferentiableAt ℂ (MvPolynomialAevalCondition.val (z i) ∘ σ) ζ := fun i =>
    ((t2SpaceInProof_4 i) O σ hσ ζ hζ).differentiableAt (hσ.1.mem_nhds hζ)
  have hF : (MvPolynomialAevalCondition.inlIdentity z ∘ σ) = fun w i => (MvPolynomialAevalCondition.val (z i) ∘ σ) w := rfl
  rw [hF, fderiv_pi hdiff, ContinuousLinearMap.det, ← LinearMap.det_toMatrix',
    (matrixIdentity_1171 fun i j => (hD (z i) (hz i) j).1).2]
  congr 1
  ext i j
  rw [LinearMap.toMatrix'_apply]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.pi_apply, Matrix.of_apply]
  exact (hD (z i) (hz i) j).2 O σ hσ ζ hζ

private lemma mvPolynomialGt_3 (detIdentityZeroLeOne : TopologicalSpaceMvPolynomial) {X : Type} [TopologicalSpace X] {U : SpaceMvPolynomialIsCoveringMapOnData X n}
    (hU : U.MvPolynomialEvalCondition) {f : Fin n → X → ℂ} (hf : ∀ i, U.MvPolynomialEvalCondition_3 (f i)) (H : MvPolynomial (Fin n) ℂ) :
    U.MvPolynomialEvalCondition_3 fun x => MvPolynomial.eval (fun i => f i x) H := by
  obtain ⟨aevalEqEvalEval, hring, -⟩ := detIdentityZeroLeOne n X U hU
  induction H using MvPolynomial.induction_on with
  | C a => simpa using aevalEqEvalEval (MvPolynomial.C a)
  | add p q hp hq =>
    convert (hring _ _ hp hq).1 using 1
    funext x
    simp
  | mul_X p i hp =>
    convert (hring _ _ hp (hf i)).2 using 1
    funext x
    simp

private lemma indepGt_23 (bGt : ModelCondition) {R : Subalgebra k K} {U : SpaceMvPolynomialIsCoveringMapOnData (MvPolynomialAevalCondition R) n}
    {ξ z : Fin n → K} {D : Fin n → Derivation k K K} (hU : DerivationDimKerIsClopenFormallyData U ξ D) (hz : ∀ i, z i ∈ R)
    (hNeInProof : ∀ φ : MvPolynomialAevalCondition R, φ.val (arithmeticEqMvPolynomial D z) ≠ 0) : U.Indep (fun i => MvPolynomialAevalCondition.val (z i)) 1 := by
  intro Q hQ
  obtain ⟨hPullIdentity, hconn⟩ := hU.dimKer
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  have weierstrassCurve_32 := hPullIdentity.2.1 x₀ hx₀
  have hopen : IsOpen {ζ : Space n | MvPolynomial.eval ζ U.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen _ weierstrassCurve_32
  obtain ⟨-, -, hFderivIdentity_24, -⟩ := bGt.fderivIdentity_2 n (MvPolynomialAevalCondition R) U hPullIdentity
  obtain ⟨σ, hσ, hbij⟩ := hFderivIdentity_24 (ball (U.p x₀) r) isOpen_ball (convex_ball _ _) fun ζ hζ => hball hζ
  obtain ⟨i, -, hi⟩ := (hbij _ (mem_ball_self hr)).surjOn (show x₀ ∈ U.detLogIff (U.p x₀) from ⟨hx₀, rfl⟩)
  have t2SpaceInProof_4 : ∀ j, U.OpensDifferentiableAtToMulData (MvPolynomialAevalCondition.val (z j)) := fun j => (hU.detIdentityZeroLeOne _ (hz j)).1
  have hModularFormClassIdentity : AnalyticAt ℂ (MvPolynomialAevalCondition.inlIdentity z ∘ σ i) (U.p x₀) := by
    have : ∀ j, AnalyticAt ℂ (MvPolynomialAevalCondition.val (z j) ∘ σ i) (U.p x₀) := fun j =>
      ((bGt.locInProof_2.subalgebraBall n _ isOpen_ball).1 _ (t2SpaceInProof_4 j _ _ (hσ i))).1 _ (mem_ball_self hr)
    exact AnalyticAt.pi this
  have hdet0 : (fderiv ℂ (MvPolynomialAevalCondition.inlIdentity z ∘ σ i) (U.p x₀)).det ≠ 0 := by
    rw [fderivIdentity_124 hU.fderivCondition hz t2SpaceInProof_4 (hσ i) (mem_ball_self hr)]
    exact hNeInProof _
  let e := (LinearMap.equivOfDetNeZero _ hdet0).toContinuousLinearEquiv
  have hstrict : HasStrictFDerivAt (MvPolynomialAevalCondition.inlIdentity z ∘ σ i) (e : Space n →L[ℂ] Space n) (U.p x₀) :=
    hModularFormClassIdentity.hasStrictFDerivAt
  have hmem : (MvPolynomialAevalCondition.inlIdentity z ∘ σ i) '' ball (U.p x₀) r ∈ 𝓝 ((MvPolynomialAevalCondition.inlIdentity z ∘ σ i) (U.p x₀)) := by
    rw [← hstrict.map_nhds_eq_of_equiv]
    exact image_mem_map (ball_mem_nhds _ hr)
  obtain ⟨w, ⟨ζ, hζ, rfl⟩, hw⟩ := mvPolynomialNeZero_18 hQ hmem
  refine ⟨σ i ζ, ((hσ i).2.2 ζ hζ).1, one_ne_zero, ?_⟩
  simp only [Pi.one_apply, div_one]
  exact hw

private lemma mulNeZeroSubset {X : Type} [TopologicalSpace X] {V : SpaceMvPolynomialIsCoveringMapOnData X n} (hV : V.MvPolynomialEvalCondition) {q : X → Space n}
    (hq : ∀ x ∈ V.Ω, V.p x = q x) {H : MvPolynomial (Fin n) ℂ} (hH : H ≠ 0)
    (mvPolynomialEval_43 : ∀ x ∈ V.Ω, MvPolynomial.eval (q x) H ≠ 0) : (⟨V.Ω, q, V.Δ * H⟩ : SpaceMvPolynomialIsCoveringMapOnData X n).MvPolynomialEvalCondition := by
  obtain ⟨hΔ, mvPowerSeriesPderiv, hcov, hfin⟩ := hV
  refine ⟨mul_ne_zero hΔ hH, fun x hx => ?_, fun ξ hξ => ?_, fun ξ => (hfin ξ).subset ?_⟩
  · show MvPolynomial.eval (q x) (V.Δ * H) ≠ 0
    rw [MvPolynomial.eval_mul, ← hq x hx]
    exact mul_ne_zero (mvPowerSeriesPderiv x hx) (by rw [hq x hx]; exact mvPolynomialEval_43 x hx)
  · have hres : (V.Ω.domRestrict q : V.Ω → Space n) = V.Ω.domRestrict V.p :=
      funext fun x => (hq x.1 x.2).symm
    have hAevalIffEval : MvPolynomial.eval ξ (V.Δ * H) ≠ 0 := hξ
    rw [MvPolynomial.eval_mul] at hAevalIffEval
    show IsEvenlyCovered (V.Ω.domRestrict q) ξ _
    rw [hres]
    exact hcov ξ (left_ne_zero_of_mul hAevalIffEval)
  · rintro x ⟨hx, hXEqAdd⟩
    exact ⟨hx, by rw [mem_preimage, hq x hx]; exact hXEqAdd⟩

private lemma mulGt_5 {X : Type} [TopologicalSpace X] {V : SpaceMvPolynomialIsCoveringMapOnData X n} (hΔ : V.Δ ≠ 0) {q : X → Space n}
    (hq : ∀ x ∈ V.Ω, V.p x = q x) {H : MvPolynomial (Fin n) ℂ} (hH : H ≠ 0) {f : X → ℂ} (hf : V.MvPolynomialEvalCondition_3 f) :
    (⟨V.Ω, q, V.Δ * H⟩ : SpaceMvPolynomialIsCoveringMapOnData X n).MvPolynomialEvalCondition_3 f := by
  obtain ⟨t2SpaceInProof_4, a, C, hC⟩ := hf
  obtain ⟨C', hMaxEqLeMaxRight_5, hC'⟩ := spaceLeDetIdentity H
  refine ⟨fun O σ hσ => t2SpaceInProof_4 O σ ⟨hσ.1, hσ.2.1, fun ξ hξ => ⟨(hσ.2.2 ξ hξ).1, ?_⟩⟩, a, C' ^ a * max C 0,
    fun x hx => ?_⟩
  · rw [hq _ (hσ.2.2 ξ hξ).1]
    exact (hσ.2.2 ξ hξ).2
  · show ‖MvPolynomial.eval (q x) (V.Δ * H)‖ ^ a * ‖f x‖ ≤
      C' ^ a * max C 0 * (1 + detIdentity (q x)) ^ (a * ((V.Δ * H).totalDegree + 1))
    have h1 := hC x hx
    rw [hq x hx] at h1
    have hT : 1 ≤ 1 + detIdentity (q x) := by
      have : 0 ≤ detIdentity (q x) := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    rw [MvPolynomial.eval_mul, norm_mul, mul_pow, MvPolynomial.totalDegree_mul_of_isDomain hΔ hH]
    have h2 : ‖MvPolynomial.eval (q x) H‖ ^ a ≤ (C' * (1 + detIdentity (q x)) ^ H.totalDegree) ^ a :=
      pow_le_pow_left₀ (norm_nonneg _) (hC' _) _
    have h3 : ‖MvPolynomial.eval (q x) V.Δ‖ ^ a * ‖f x‖ ≤
        max C 0 * (1 + detIdentity (q x)) ^ (a * (V.Δ.totalDegree + 1)) :=
      h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    calc ‖MvPolynomial.eval (q x) V.Δ‖ ^ a * ‖MvPolynomial.eval (q x) H‖ ^ a * ‖f x‖
        = ‖MvPolynomial.eval (q x) H‖ ^ a * (‖MvPolynomial.eval (q x) V.Δ‖ ^ a * ‖f x‖) := by ring
      _ ≤ (C' * (1 + detIdentity (q x)) ^ H.totalDegree) ^ a *
          (max C 0 * (1 + detIdentity (q x)) ^ (a * (V.Δ.totalDegree + 1))) :=
        mul_le_mul h2 h3 (by positivity) (by positivity)
      _ = C' ^ a * max C 0 * (1 + detIdentity (q x)) ^ (a * (V.Δ.totalDegree + H.totalDegree + 1)) := by
        rw [mul_pow, ← pow_mul]
        rw [show a * (V.Δ.totalDegree + H.totalDegree + 1) = H.totalDegree * a + a * (V.Δ.totalDegree + 1) by ring,
          pow_add]
        ring

private lemma xMemCone (openPartialHomeomorphEqTarget : FderivMvPolynomialCondition) {X : Type} [TopologicalSpace X] [T2Space X] {V : SpaceMvPolynomialIsCoveringMapOnData X n}
    (hV : V.MvPolynomialEvalCondition) {q : X → Space n} (hqc : Continuous q) (hq : ∀ x ∈ V.Ω, V.p x = q x) {x : X}
    (hx : x ∈ closure V.Ω) (hΔ : MvPolynomial.eval (q x) V.Δ ≠ 0) : x ∈ V.Ω := by
  obtain ⟨-, -, hsh, -⟩ := openPartialHomeomorphEqTarget n X V hV
  have hopen : IsOpen {ζ : Space n | MvPolynomial.eval ζ V.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval V.Δ) continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen (q x) hΔ
  obtain ⟨σ, hσ, hbij⟩ := hsh (ball (q x) ε) isOpen_ball (convex_ball _ _) fun ξ hξ => hball hξ
  have hr : ε / 2 < ε := half_lt_self hε
  have hsub : closedBall (q x) (ε / 2) ⊆ ball (q x) ε := closedBall_subset_ball hr
  set C : Set X := ⋃ i, σ i '' closedBall (q x) (ε / 2)
  have hC : IsCompact C := isCompact_iUnion fun i =>
    (isCompact_closedBall (q x) (ε / 2)).image_of_continuousOn ((hσ i).2.1.mono hsub)
  have hCV : C ⊆ V.Ω := by
    rintro _ ⟨_, ⟨i, rfl⟩, ζ, hζ, rfl⟩
    exact ((hσ i).2.2 ζ (hsub hζ)).1
  have hBallEqBy_5 : V.Ω ∩ q ⁻¹' ball (q x) (ε / 2) ⊆ C := by
    rintro y ⟨hy, hyqImpl⟩
    have hyO : q y ∈ ball (q x) ε := ball_subset_ball hr.le hyqImpl
    have hSLeUniv : y ∈ V.detLogIff (q y) := ⟨hy, by simp [hq y hy]⟩
    obtain ⟨i, -, hi⟩ := (hbij (q y) hyO).surjOn hSLeUniv
    exact mem_iUnion.2 ⟨i, q y, ball_subset_closedBall hyqImpl, hi⟩
  have hxq : x ∈ q ⁻¹' ball (q x) (ε / 2) := mem_ball_self (half_pos hε)
  have hclImpl : x ∈ closure (q ⁻¹' ball (q x) (ε / 2) ∩ V.Ω) :=
    (isOpen_ball.preimage hqc).inter_closure ⟨hxq, hx⟩
  rw [inter_comm] at hclImpl
  exact hCV (hC.isClosed.closure_subset_iff.2 hBallEqBy_5 hclImpl)

theorem bGtFderivCondition : LiftConditionCondition_2 := by
  intro bGt _ k K _ _ _ _ n R U ξ z D hU hz hjacImpl hinv
  have hFderivConditionIdentity : ∀ i j, D j (z i) ∈ R := fun i j => (hU.fderivCondition (z i) (hz i) j).1
  obtain ⟨hjR, -⟩ := matrixIdentity_1171 hFderivConditionIdentity
  have hNeInProof : ∀ φ : MvPolynomialAevalCondition R, φ.val (arithmeticEqMvPolynomial D z) ≠ 0 := by
    intro φ h
    have := algebraMapInProof_2 hjR hinv φ
    rw [mul_inv_cancel₀ hjacImpl, valuationEqOne, h, zero_mul] at this
    exact one_ne_zero this
  have hind : U.Indep (fun i => MvPolynomialAevalCondition.val (z i)) 1 := indepGt_23 bGt hU hz hNeInProof
  refine ⟨hind, fun H hH => ?_⟩
  have hT2Space : ∀ i, U.MvPolynomialEvalCondition_3 (MvPolynomialAevalCondition.val (z i)) := fun i => hU.detIdentityZeroLeOne _ (hz i)
  have hMvPolynomialIdentity_118 : U.MvPolynomialEvalCondition_3 fun φ : MvPolynomialAevalCondition R => MvPolynomial.eval (φ.inlIdentity z) H :=
    mvPolynomialGt_3 bGt.detIdentityZeroLeOne hU.dimKer.1 hT2Space H
  have hgne : ∃ x ∈ U.Ω, MvPolynomial.eval (x.inlIdentity z) H ≠ 0 := by
    obtain ⟨x, hx, -, hQ⟩ := hind H hH
    simp only [Pi.one_apply, div_one] at hQ
    exact ⟨x, hx, hQ⟩
  have honeImpl : U.MvPolynomialEvalCondition_3 (1 : MvPolynomialAevalCondition R → ℂ) := by
    have := hU.detIdentityZeroLeOne 1 R.one_mem
    convert this using 1
    funext φ
    exact (valuationEqOne φ).symm
  obtain ⟨-, hreImpl⟩ := bGt.sliceInProof_4 n (MvPolynomialAevalCondition R) U (fun φ => MvPolynomial.eval (φ.inlIdentity z) H) hU.dimKer hMvPolynomialIdentity_118 hgne
  obtain ⟨V, J, hVJ, hV⟩ := hreImpl (fun i => MvPolynomialAevalCondition.val (z i)) 1 hT2Space honeImpl hind
  have hVpImpl : ∀ x ∈ V.Ω, V.p x = x.inlIdentity z := fun x hx => funext fun i => by
    simpa [MvPolynomialAevalCondition.inlIdentity] using (hV x hx).2.2 i
  obtain ⟨hVs, hVneImpl, ⟨h, hInrIdentity_8, hBaseChangeDistinct, hcoord⟩, hBGtIdentity_5, -, -, -⟩ := hVJ
  have hHV : ∀ x ∈ V.Ω, MvPolynomial.eval (x.inlIdentity z) H ≠ 0 := fun x hx => (hV x hx).1
  have := t2SpaceInProof_3 R
  refine ⟨⟨V.Ω, MvPolynomialAevalCondition.inlIdentity z, V.Δ * H⟩, MvPolynomialAevalCondition.val (arithmeticEqMvPolynomial D z), ⟨mulNeZeroSubset hVs hVpImpl hH hHV, hVneImpl,
    ⟨h, hInrIdentity_8, hBaseChangeDistinct, fun i => ?_⟩, fun f hf => mulGt_5 hVs.1 hVpImpl hH (hBGtIdentity_5 f hf),
    mulGt_5 hVs.1 hVpImpl hH (hBGtIdentity_5 _ (hU.detIdentityZeroLeOne _ hjR)), fun x _ => hNeInProof x,
    fun O σ hσ ζ hζ _ => fderivIdentity_124 hU.fderivCondition hz (fun i => (hT2Space i).1) hσ hζ⟩, ?_, ?_,
    fun φ _ => ⟨rfl, rfl⟩⟩
  · obtain ⟨f, hf, hfe⟩ := hcoord i
    refine ⟨f, hf, fun x hx => ?_⟩
    show x.inlIdentity z i * h x = f x
    rw [← hVpImpl x hx]
    exact hfe x hx
  · ext x
    constructor
    · intro hx
      have hxU : x ∈ U.Ω := by rw [hBaseChangeDistinct] at hx; exact hx.1
      refine ⟨hxU, ?_⟩
      rw [MvPolynomial.eval_mul]
      exact mul_ne_zero (by rw [← hVpImpl x hx]; exact hVs.2.1 x hx) (hHV x hx)
    · rintro ⟨hxU, hx⟩
      rw [MvPolynomial.eval_mul] at hx
      have hdenseImpl : x ∈ closure V.Ω := by
        obtain ⟨y, hy⟩ := hVneImpl
        have hy' := hy
        rw [hBaseChangeDistinct] at hy'
        have := (bGt.fderivIdentity_2 n (MvPolynomialAevalCondition R) U hU.dimKer.1).2.2.2.2.2.2.1 hU.dimKer.2.isPreconnected h hInrIdentity_8.1
          ⟨y, hy'.1, hy'.2⟩ |>.1 hxU
        rwa [hBaseChangeDistinct]
      exact xMemCone bGt.fderivIdentity_2 hVs (continuousInlIdentity z) hVpImpl hdenseImpl (left_ne_zero_of_mul hx)
  · intro ζ hζ
    rw [MvPolynomial.eval_mul] at hζ
    exact right_ne_zero_of_mul hζ

end Arithmetic.MilnorWood.CoversAndRothBounds
