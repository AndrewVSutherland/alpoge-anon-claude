import P.SiegelModularVarieties.BoundedRealizations.Hscalar

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace PureShimura.MonodromyFramework
open SiegelModularVarieties.SequenceOfBlowupsCondition OptimalSubvarieties.UniformizingMaps

section Closure
variable {d : Type} {D : Set (d → ℂ)}

private def MvPolynomialXCondition {n p : Type} (D : Set (d → ℂ)) (M : (d → ℂ) → Matrix n p ℂ) : Prop :=
  ∀ i j, MvPolynomialEvalCondition_11 D fun w => M w i j

private theorem addGt_36 (h0 : inlInr_2) {φ ψ : (d → ℂ) → ℂ} (hφ : MvPolynomialEvalCondition_11 D φ) (hψ : MvPolynomialEvalCondition_11 D ψ) :
    MvPolynomialEvalCondition_11 D fun w => φ w + ψ w :=
  ((h0 _ d D id).2.2.1 φ ψ hφ hψ).1

private theorem mulGt_20 (h0 : inlInr_2) {φ ψ : (d → ℂ) → ℂ} (hφ : MvPolynomialEvalCondition_11 D φ) (hψ : MvPolynomialEvalCondition_11 D ψ) :
    MvPolynomialEvalCondition_11 D fun w => φ w * ψ w :=
  ((h0 _ d D id).2.2.1 φ ψ hφ hψ).2

private theorem cGt_4 (h0 : inlInr_2) (z : ℂ) : MvPolynomialEvalCondition_11 D fun _ => z := by
  have h := (h0 _ d D id).2.1 (MvPolynomial.C z)
  simp only [MvPolynomial.eval_C] at h
  exact h

private theorem sumGt_13 (h0 : inlInr_2) {κ : Type} (s : Finset κ) {f : κ → (d → ℂ) → ℂ}
    (hf : ∀ k, MvPolynomialEvalCondition_11 D (f k)) : MvPolynomialEvalCondition_11 D fun w => ∑ k ∈ s, f k w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cGt_4 h0 (D := D) 0
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact addGt_36 h0 (hf k) ih

private theorem detEqMvPolynomial_2 {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    A.det = MvPolynomial.eval (fun e : n × n => A e.1 e.2) (mvPolynomialX n n ℂ).det ∧
      ∀ i j, A.adjugate i j =
        MvPolynomial.eval (fun e : n × n => A e.1 e.2) ((mvPolynomialX n n ℂ).adjugate i j) := by
  have hX : (MvPolynomial.eval fun e : n × n => A e.1 e.2).mapMatrix (mvPolynomialX n n ℂ) = A := by
    ext i j
    simp [mvPolynomialX]
  refine ⟨?_, fun i j => ?_⟩
  · rw [RingHom.map_det, hX]
  · have h := congrFun (congrFun (RingHom.map_adjugate
      (MvPolynomial.eval fun e : n × n => A e.1 e.2) (mvPolynomialX n n ℂ)) i) j
    rw [hX] at h
    rw [← h]
    rfl

private theorem mulGt_62 (h0 : inlInr_2) {n p q : Type} [Fintype p] {A : (d → ℂ) → Matrix n p ℂ}
    {B : (d → ℂ) → Matrix p q ℂ} (hA : MvPolynomialXCondition D A) (hB : MvPolynomialXCondition D B) :
    MvPolynomialXCondition D fun w => A w * B w := by
  intro i j
  simp only [Matrix.mul_apply]
  exact sumGt_13 h0 _ fun k => mulGt_20 h0 (hA i k) (hB k j)

private theorem subGt_18 (h0 : inlInr_2) {n p : Type} {A B : (d → ℂ) → Matrix n p ℂ}
    (hA : MvPolynomialXCondition D A) (hB : MvPolynomialXCondition D B) : MvPolynomialXCondition D fun w => A w - B w := by
  intro i j
  have h := addGt_36 h0 (hA i j) (mulGt_20 h0 (cGt_4 h0 (-1)) (hB i j))
  simpa [sub_eq_add_neg] using h

private theorem sumGt_31 (h0 : inlInr_2) {κ n p : Type} [Fintype κ] {φ : κ → (d → ℂ) → ℂ}
    {B : κ → (d → ℂ) → Matrix n p ℂ} (hφ : ∀ k, MvPolynomialEvalCondition_11 D (φ k)) (hB : ∀ k, MvPolynomialXCondition D (B k)) :
    MvPolynomialXCondition D fun w => ∑ k, φ k w • B k w := by
  intro i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact sumGt_13 h0 _ fun k => mulGt_20 h0 (hφ k) (hB k i j)

private theorem detAdjugateGt (h0 : inlInr_2) {n : Type} [Fintype n] [DecidableEq n]
    {A : (d → ℂ) → Matrix n n ℂ} (hA : MvPolynomialXCondition D A) (hdetImpl : ∀ w ∈ D, (A w).det ≠ 0) :
    MvPolynomialXCondition D fun w => (A w)⁻¹ := by
  intro i j
  have hφ : ∀ e : n × n, MvPolynomialEvalCondition_11 D fun w => A w e.1 e.2 := fun e => hA e.1 e.2
  have hd : MvPolynomialEvalCondition_11 D fun w => (A w).det := by
    simp only [fun w => (detEqMvPolynomial_2 (A w)).1]
    exact (h0 _ d D id).1 _ _ _ hφ
  have hadj : MvPolynomialEvalCondition_11 D fun w => (A w).adjugate i j := by
    simp only [fun w => (detEqMvPolynomial_2 (A w)).2 i j]
    exact (h0 _ d D id).1 _ _ _ hφ
  have hinv := (h0 _ d D id).2.2.2.1 _ hd hdetImpl
  have h := mulGt_20 h0 hinv hadj
  simpa [Matrix.inv_def, Ring.inverse_eq_inv] using h

end Closure

section EtaleCoordinates
variable {g : MatrixMvPolynomialMatrixZeroLocus} {m d1 d2 : Type} [Fintype m] [Fintype d1] [Fintype d2] {U : IooCarrierCondition g m} {v1 : submoduleInProof_9 g}
  {C : submonoidMatrix U v1} {α : ℂ → submoduleInProof_9 g} {ρ : ℝ} {a : ℂ → d1 ⊕ d2 → ℂ}

private theorem detNeZero_25 :
    AnalyticOnNhdMatrixCondition ℂ C.G C.W ∧ ∀ v ∈ C.W, (C.G v).det ≠ 0 := by
  refine ⟨fun i j v hvImpl => ?_, fun v hvImpl => ?_⟩
  · have h := ((C.analyticOnNhdInProof_7 v hvImpl).inv (C.ne v hvImpl).1).mul (C.subgroupInProof_30 i j v (C.sub hvImpl))
    exact h
  · simp [submonoidMatrix.G, (C.ne v hvImpl).1, (C.ne v hvImpl).2]

private theorem detNeZero_29 (X : EtaleCoordinates C α ρ a) :
    AnalyticOnNhdMatrixCondition ℂ (fun w => C.G (X.s w)) X.D ∧ ∀ w ∈ X.D, (C.G (X.s w)).det ≠ 0 := by
  refine ⟨fun i j w hw => ?_, fun w hw => detNeZero_25.2 _ (X.eventuallyAllMemMem w hw).1⟩
  exact (detNeZero_25.1 i j _ (X.eventuallyAllMemMem w hw).1).comp (X.qDvdAeval w hw)

private theorem fderivIdentity_59 (X : EtaleCoordinates C α ρ a) (w : d1 ⊕ d2 → ℂ) (hw : w ∈ X.D)
    (v : d1 ⊕ d2 → ℂ) :
    matrixInProof_35 ℂ (fun y => C.G (X.s y)) w v = C.G (X.s w) *
      ∑ k, fderiv ℂ (fun y => U.x y (C.f k)) (X.s w) (fderiv ℂ X.s w v) • C.B k (X.s w) := by
  have hsWImpl := (X.eventuallyAllMemMem w hw).1
  have hchain : matrixInProof_35 ℂ (fun y => C.G (X.s y)) w v = matrixInProof_35 ℂ C.G (X.s w) (fderiv ℂ X.s w v) := by
    ext i j
    have hG := (detNeZero_25.1 i j _ hsWImpl).differentiableAt
    have hs := (X.qDvdAeval w hw).differentiableAt
    simp only [matrixInProof_35, of_apply]
    rw [show (fun y => C.G (X.s y) i j) = (fun v => C.G v i j) ∘ X.s from rfl,
      fderiv_comp w hG hs, ContinuousLinearMap.comp_apply]
  rw [hchain]
  exact C.conn _ hsWImpl _

private theorem fderivIdentity_47 (X : EtaleCoordinates C α ρ a) (w : d1 ⊕ d2 → ℂ) (hw : w ∈ X.D)
    (v : d1 ⊕ d2 → ℂ) (k : matrixInProof_34 g) :
    fderiv ℂ (fun y => U.x y (C.f k)) (X.s w) (fderiv ℂ X.s w v) =
      fderiv ℂ (fun y => X.ξ y (C.f k)) w v := by
  have hsWImpl := (X.eventuallyAllMemMem w hw).1
  have hx : DifferentiableAt ℂ (fun y => U.x y (C.f k)) (X.s w) :=
    (analyticAt_pi_iff.mp (U.analyticAtGtPolynomial _ (C.sub hsWImpl)) (C.f k)).differentiableAt
  have hs := (X.qDvdAeval w hw).differentiableAt
  have heq : (fun y => U.x (X.s y) (C.f k)) =ᶠ[𝓝 w] fun y => X.ξ y (C.f k) :=
    Filter.eventually_of_mem (X.constantCoeffEqAlgebraMap.isOpenInProof.mem_nhds hw) fun y hy => (X.eventuallyAllMemMem y hy).2.2 k
  rw [← heq.fderiv_eq, show (fun y => U.x (X.s y) (C.f k)) = (fun y => U.x y (C.f k)) ∘ X.s from rfl,
    fderiv_comp w hx hs, ContinuousLinearMap.comp_apply]

private theorem subringIdentityEqIdealIdentity (h1 : U1Impl) (h2 : U2Impl) [DecidableEq d1] [DecidableEq d2] (X : EtaleCoordinates C α ρ a)
    (w : d1 ⊕ d2 → ℂ) (hw : w ∈ X.D) (i : d1 ⊕ d2) :
    subringIdentity X.c i w = matrixInProof_35 ℂ X.idealIdentity w (Pi.single i 1) * (X.idealIdentity w)⁻¹ - X.idealIdentity w *
      (∑ k, fderiv ℂ (fun y => U.x y (C.f k)) (X.s w) (fderiv ℂ X.s w (Pi.single i 1)) •
        C.B k (X.s w)) * (X.idealIdentity w)⁻¹ := by
  obtain ⟨hK, hDetNeDetPos⟩ := detNeZero_29 X
  have hunit : IsUnit (C.G (X.s w)).det := isUnit_iff_ne_zero.mpr (hDetNeDetPos w hw)
  have hMvPolynomialX : AnalyticOnNhdMatrixCondition ℂ (fun y => (C.G (X.s y))⁻¹) X.D :=
    ((h1 ℂ _ X.D).2.2 _ (fun y => C.G (X.s y)) hK).2.2 hDetNeDetPos
  have hprodImpl := ((h1 ℂ _ X.D).1 _ _ _ X.idealIdentity _ X.measureInProof_7 hMvPolynomialX).2 w hw (Pi.single i 1)
  have hinv := (h2 ℂ _ _ (fun y => C.G (X.s y)) w (Pi.single i 1)
    (fun p q => (hK p q).mono (Set.singleton_subset_iff.mpr hw)) (hDetNeDetPos w hw)).1
  have hback : (C.G (X.s w))⁻¹ * C.G (X.s w) = 1 := Matrix.nonsing_inv_mul _ hunit
  unfold subringIdentity EtaleCoordinates.c
  rw [hprodImpl, hinv, fderivIdentity_59 X w hw, Matrix.mul_inv_rev,
    Matrix.nonsing_inv_nonsing_inv _ hunit]
  simp only [add_mul, mul_neg, neg_mul, Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc, hback, Matrix.one_mul, sub_eq_add_neg]

private theorem idealIdentityGt (X : EtaleCoordinates C α ρ a) :
    (∀ j, MvPolynomialEvalCondition_11 X.D fun w => X.ξ w j) ∧ MvPolynomialXCondition X.D X.idealIdentity := by
  have hNeInProof : ∀ j, X.Q.P j ≠ 0 := by
    intro j hj
    have hlc := X.Q.lc j
    rw [hj, Polynomial.leadingCoeff_zero, zero_dvd_iff] at hlc
    exact X.Q.ne hlc
  exact ⟨fun j => ⟨X.Q.P (.inl j), hNeInProof _, fun w hw => (X.aevalNeEval w hw).2 (.inl j)⟩,
    fun p q => ⟨X.Q.P (.inr (p, q)), hNeInProof _, fun w hw => (X.aevalNeEval w hw).2 (.inr (p, q))⟩⟩

private theorem analyticOnNhdAnalyticAtPiIffGt (h2aImpl : IsOpenAnalyticOnNhdCondition_3) (h2b : NormedAddCommGroupNormedSpace_9) (X : EtaleCoordinates C α ρ a) (k : matrixInProof_34 g) :
    MvPolynomialXCondition X.D fun w => C.B k (X.s w) := by
  intro i j
  have hAnalyticAtEqAnalyticAtPiIff : AnalyticOnNhd ℂ (fun y p => U.x y (C.f p)) C.W := fun v hvImpl =>
    analyticAt_pi_iff.mpr fun p => analyticAt_pi_iff.mp (U.analyticAtGtPolynomial v (C.sub hvImpl)) (C.f p)
  have hT : X.s '' X.D ⊆ C.W := by
    rintro _ ⟨w, hw, rfl⟩
    exact (X.eventuallyAllMemMem w hw).1
  have hTne : (X.s '' X.D).Nonempty := by
    obtain ⟨u, hu⟩ := X.constantCoeffEqAlgebraMap.ne
    exact ⟨_, _, X.constantCoeffEqAlgebraMap.maps hu, rfl⟩
  obtain ⟨R, ⟨_, ⟨finsuppStrictBound, hw0, rfl⟩, hR0Impl⟩, hRT⟩ := h2aImpl (matrixInProof_34 g) C.W (X.s '' X.D)
    (fun y p => U.x y (C.f p)) (fun v => C.B k v i j) C.isOpen hAnalyticAtEqAnalyticAtPiIff C.chartImpl
    (C.complexInProof_3 k i j).continuousOn (C.algB k i j) hT hTne
  have hx : ∀ w ∈ X.D, (fun p => U.x (X.s w) (C.f p)) = fun p => X.ξ w (C.f p) :=
    fun w hw => funext fun p => (X.eventuallyAllMemMem w hw).2.2 p
  have hMeanIdentity_4 := (idealIdentityGt X).1
  refine h2b (d1 ⊕ d2 → ℂ) (d1 ⊕ d2) (matrixInProof_34 g) X.D id (fun w p => X.ξ w (C.f p))
    (fun w => C.B k (X.s w) i j) R X.constantCoeffEqAlgebraMap.isOpenInProof X.constantCoeffEqAlgebraMap.conv.isPreconnected
    (fun l => analyticOnNhd_pi_iff.mp (analyticOnNhd_id (𝕜 := ℂ)) l)
    (fun p => ⟨analyticOnNhd_pi_iff.mp X.analyticOnNhdInProof_6 (C.f p), hMeanIdentity_4 (C.f p)⟩) ⟨finsuppStrictBound, hw0, ?_⟩ ?_
  · rw [← hx finsuppStrictBound hw0]
    exact hR0Impl
  · intro w hw
    have h := hRT (X.s w) ⟨w, hw, rfl⟩
    show subInProof_4 R (fun p => X.ξ w (C.f p)) (C.B k (X.s w) i j) = 0
    rw [← hx w hw]
    exact h

end EtaleCoordinates

theorem idealIdentityDet : InlInrIdealIdentityCondition := by
  intro h1 h2 h0 h2aImpl h2b h4 g m d1 d2 _ _ _ _ _ U v1 C α ρ a X
  obtain ⟨hK, hDetNeDetPos⟩ := detNeZero_29 X
  have hIdealIdentityDistinct : ∀ w ∈ X.D, (X.idealIdentity w).det ≠ 0 := fun w hw => (X.eventuallyAllMemMem w hw).2.1
  have hMvPolynomialX : AnalyticOnNhdMatrixCondition ℂ (fun w => (C.G (X.s w))⁻¹) X.D :=
    ((h1 ℂ _ X.D).2.2 _ (fun w => C.G (X.s w)) hK).2.2 hDetNeDetPos
  obtain ⟨hMeanIdentity_4, hMvPolynomialX_2⟩ := idealIdentityGt X
  have hopen : IsOpen X.D := X.constantCoeffEqAlgebraMap.isOpenInProof
  refine ⟨((h1 ℂ _ X.D).1 _ _ _ X.idealIdentity _ X.measureInProof_7 hMvPolynomialX).1, ?_, ?_, ?_, ?_⟩
  · intro w hw
    simp [EtaleCoordinates.c, hIdealIdentityDistinct w hw, hDetNeDetPos w hw]
  · intro u hu
    have hmem := X.constantCoeffEqAlgebraMap.maps hu
    have hdetImpl := hDetNeDetPos _ hmem
    rw [X.valuationBound_9 u hu] at hdetImpl
    simp only [EtaleCoordinates.c, (X.val u hu).2.2, X.valuationBound_9 u hu]
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetImpl)
  · intro i p q
    have hIdealIdentityIdentity_3 : MvPolynomialXCondition X.D fun w => matrixInProof_35 ℂ X.idealIdentity w (Pi.single i 1) := fun p q =>
      h4.1 _ X.D (fun w => X.idealIdentity w p q) _ hopen (X.measureInProof_7 p q) (hMvPolynomialX_2 p q)
    have hFderivIdentity_2 : ∀ k, MvPolynomialEvalCondition_11 X.D fun w => fderiv ℂ (fun y => X.ξ y (C.f k)) w (Pi.single i 1) :=
      fun k => h4.1 _ X.D (fun w => X.ξ w (C.f k)) _ hopen (analyticOnNhd_pi_iff.mp X.analyticOnNhdInProof_6 _)
        (hMeanIdentity_4 _)
    have key := subGt_18 h0 (mulGt_62 h0 hIdealIdentityIdentity_3 (detAdjugateGt h0 hMvPolynomialX_2 hIdealIdentityDistinct))
      (mulGt_62 h0 (mulGt_62 h0 hMvPolynomialX_2
        (sumGt_31 h0 hFderivIdentity_2 fun k => analyticOnNhdAnalyticAtPiIffGt h2aImpl h2b X k))
        (detAdjugateGt h0 hMvPolynomialX_2 hIdealIdentityDistinct))
    obtain ⟨P, hP, hdInProof⟩ := key p q
    refine ⟨P, hP, fun w hw => ?_⟩
    have h := subringIdentityEqIdealIdentity h1 h2 X w hw i
    simp only [fderivIdentity_47 X w hw] at h
    show subInProof_4 P (id w) (subringIdentity X.c i w p q) = 0
    rw [h]
    exact hdInProof w hw
  · intro w hw i hi
    rw [subringIdentityEqIdealIdentity h1 h2 X w hw i, hi]
    simp

end PureShimura.MonodromyFramework
