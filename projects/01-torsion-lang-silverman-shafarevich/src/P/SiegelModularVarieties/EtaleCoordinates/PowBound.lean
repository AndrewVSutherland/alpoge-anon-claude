import Mathlib
import P.SiegelModularVarieties.EtaleCoordinates.EtaleCoordinates
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace SiegelModularVarieties.SequenceOfBlowupsCondition

section MvPolynomialEvalCondition_11

variable {d : Type}

private lemma analyticOnNhdGtMvPolynomial_2 [Fintype d] {κ : Type} {D : Set (d → ℂ)} {φ : (d → ℂ) → κ → ℂ}
    (h : ∀ k, AnalyticOnNhd ℂ (fun w => φ w k) D) (R : MvPolynomial κ ℂ) :
    AnalyticOnNhd ℂ (fun w => MvPolynomial.eval (φ w) R) D := by
  simpa [MvPolynomial.coe_aeval_eq_eval] using AnalyticOnNhd.aeval_mvPolynomial (A := ℂ) h R

private lemma analyticOnNhdGt_7 [Fintype d] {κ : Type} {D : Set (d → ℂ)} {ξ : (d → ℂ) → κ → ℂ}
    {φ : (d → ℂ) → ℂ} (hξ : ∀ k, AnalyticOnNhd ℂ (fun w => ξ w k) D) (hφ : AnalyticOnNhd ℂ φ D)
    (R : Polynomial (MvPolynomial κ ℂ)) : AnalyticOnNhd ℂ (fun w => subInProof_4 R (ξ w) (φ w)) D := by
  have expand : ∀ w, subInProof_4 R (ξ w) (φ w) = ∑ i ∈ Finset.range (R.natDegree + 1),
      MvPolynomial.eval (ξ w) (R.coeff i) * φ w ^ i := by
    intro w
    unfold subInProof_4
    rw [Polynomial.eval_eq_sum_range'
      (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _))]
    simp [Polynomial.coeff_map]
  simp_rw [expand]
  intro w hw
  exact Finset.analyticAt_fun_sum _ fun i _ =>
    (analyticOnNhdGtMvPolynomial_2 hξ _ w hw).mul ((hφ w hw).pow i)

private lemma analyticOnNhdInProof_9 [Fintype d] {D : Set (d → ℂ)} (i : d) :
    AnalyticOnNhd ℂ (fun w : d → ℂ => w i) D :=
  fun _ _ => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : d => ℂ) i).analyticAt _

private lemma mvPolynomialGt_21 (n0 : inlInr_2) {κ : Type} {D : Set (d → ℂ)}
    {φ : (d → ℂ) → κ → ℂ} (h : ∀ k, MvPolynomialEvalCondition_11 D fun w => φ w k) (R : MvPolynomial κ ℂ) :
    MvPolynomialEvalCondition_11 D fun w => MvPolynomial.eval (φ w) R :=
  (n0 (d → ℂ) d D id).1 κ φ R h

private lemma mvPolynomialGt_25 (n0 : inlInr_2) (D : Set (d → ℂ)) (i : d) : MvPolynomialEvalCondition_11 D fun w => w i := by
  show PolynomialMvPolynomialCondition_2 D id fun w => w i
  simpa using (n0 (d → ℂ) d D id).2.1 (MvPolynomial.X i)

private lemma analyticAtPiIffGt (n0 : inlInr_2) {κ : Type} {D : Set (d → ℂ)} {ξ : (d → ℂ) → κ → ℂ}
    {φ : (d → ℂ) → ℂ} (hξ : ∀ k, MvPolynomialEvalCondition_11 D fun w => ξ w k) (hφ : MvPolynomialEvalCondition_11 D φ)
    (R : Polynomial (MvPolynomial κ ℂ)) : MvPolynomialEvalCondition_11 D fun w => subInProof_4 R (ξ w) (φ w) :=
  (n0 (d → ℂ) d D id).2.2.2.2.2 κ ξ φ R hξ hφ

private lemma addGt_36 (n0 : inlInr_2) {D : Set (d → ℂ)} {φ ψ : (d → ℂ) → ℂ} (hφ : MvPolynomialEvalCondition_11 D φ)
    (hψ : MvPolynomialEvalCondition_11 D ψ) : MvPolynomialEvalCondition_11 D fun w => φ w + ψ w :=
  ((n0 (d → ℂ) d D id).2.2.1 φ ψ hφ hψ).1

private lemma mulGt_20 (n0 : inlInr_2) {D : Set (d → ℂ)} {φ ψ : (d → ℂ) → ℂ} (hφ : MvPolynomialEvalCondition_11 D φ)
    (hψ : MvPolynomialEvalCondition_11 D ψ) : MvPolynomialEvalCondition_11 D fun w => φ w * ψ w :=
  ((n0 (d → ℂ) d D id).2.2.1 φ ψ hφ hψ).2

private lemma cGt_4 (n0 : inlInr_2) (D : Set (d → ℂ)) (c : ℂ) : MvPolynomialEvalCondition_11 D fun _ => c := by
  show PolynomialMvPolynomialCondition_2 D id fun _ => c
  simpa using (n0 (d → ℂ) d D id).2.1 (MvPolynomial.C c)

private lemma subGt_29 (n0 : inlInr_2) {D : Set (d → ℂ)} {φ ψ : (d → ℂ) → ℂ} (hφ : MvPolynomialEvalCondition_11 D φ)
    (hψ : MvPolynomialEvalCondition_11 D ψ) : MvPolynomialEvalCondition_11 D fun w => φ w - ψ w := by
  simpa [sub_eq_add_neg] using addGt_36 n0 hφ (mulGt_20 n0 (cGt_4 n0 D (-1)) hψ)

private lemma sumGt_13 (n0 : inlInr_2) {D : Set (d → ℂ)} {ι : Type} (s : Finset ι)
    {φ : ι → (d → ℂ) → ℂ} (h : ∀ i ∈ s, MvPolynomialEvalCondition_11 D (φ i)) : MvPolynomialEvalCondition_11 D fun w => ∑ i ∈ s, φ i w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cGt_4 n0 D 0
  | insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    exact addGt_36 n0 (h b (Finset.mem_insert_self b s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma valueEqZero_658 [Fintype d] (n1 : submoduleMatrix) {a : ℂ → d → ℂ} {Δ : Set ℂ} {D : Set (d → ℂ)}
    (hA : IsOpenConvConvexAnalyticOnNhdData a Δ D) {δ : (d → ℂ) → ℂ} (han : AnalyticOnNhd ℂ δ D) (hn : MvPolynomialEvalCondition_11 D δ)
    (h0 : ∀ u ∈ Δ, δ (a u) = 0) : ∀ w ∈ D, δ w = 0 := by
  obtain ⟨u0, hu0⟩ := hA.ne
  exact (n1 d).1 D δ a u0 hA.isOpenInProof hA.conv.isPreconnected han hn (hA.ind u0 hu0)
    (Filter.eventually_of_mem (hA.isOpen.mem_nhds hu0) fun u hu => ⟨hA.maps hu, h0 u hu⟩)

end MvPolynomialEvalCondition_11

private lemma fderivEqZero_18 {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype ι] {f : E → ι → ℂ} {w z : E} (hf : DifferentiableAt ℂ f w)
    (h : ∀ i, fderiv ℂ (fun y => f y i) w z = 0) : fderiv ℂ f w z = 0 := by
  funext i
  have := congrArg (fun L : E →L[ℂ] ℂ => L z) (fderiv_apply hf i)
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.proj_apply] at this
  rw [← this, h i, Pi.zero_apply]

private lemma MvPolynomialTotalDegreeCondition_2.algebraMapNeZero_10 {d ι : Type} (Q : MvPolynomialTotalDegreeCondition_2 d ι) (j : ι) : Q.P j ≠ 0 := by
  intro h
  have := Q.lc j
  rw [h, Polynomial.leadingCoeff_zero, zero_dvd_iff] at this
  exact Q.ne this

section EtaleCoordinates

variable {g : ℕ} {m d1 d2 : Type} [Fintype m] [Fintype d1] [Fintype d2] {U : IooCarrierCondition g m}
  {v1 : submoduleInProof_9 g} {C : submonoidMatrix U v1} {α : ℂ → submoduleInProof_9 g} {ρ : ℝ} {a : ℂ → d1 ⊕ d2 → ℂ}

private lemma SubmonoidMatrixSubmoduleIdealData.elimGt_30 (X : SubmonoidMatrixSubmoduleIdealData C α ρ a) (j : m ⊕ nonUnitalSubalgebra g × nonUnitalSubalgebra g) :
    MvPolynomialEvalCondition_11 X.D fun w => Sum.elim (X.ξ w) (fun e : nonUnitalSubalgebra g × nonUnitalSubalgebra g => X.idealIdentity w e.1 e.2) j := by
  refine ⟨X.Q.P j, X.Q.algebraMapNeZero_10 j, fun w hw => ?_⟩
  exact (X.aevalNeEval w hw).2 j

private lemma SubmonoidMatrixSubmoduleIdealData.analyticOnNhdGt_8 (X : SubmonoidMatrixSubmoduleIdealData C α ρ a) (j : m) :
    AnalyticOnNhd ℂ (fun w => X.ξ w j) X.D :=
  fun w hw => analyticAt_pi_iff.1 (X.analyticOnNhdInProof_6 w hw) j

private lemma SubmonoidMatrixSubmoduleIdealData.analyticOnNhdGt_5 (X : SubmonoidMatrixSubmoduleIdealData C α ρ a) (p : matrixInProof_34 g) :
    AnalyticOnNhd ℂ (fun w => X.σ w p) X.D :=
  fun w hw => analyticAt_pi_iff.1 (X.analyticOnNhdInProof_5 w hw) p

private lemma SubmonoidMatrixSubmoduleIdealData.inlGt_6 (n0 : inlInr_2) (n1 : submoduleMatrix) (X : SubmonoidMatrixSubmoduleIdealData C α ρ a)
    {φ : (d1 ⊕ d2 → ℂ) → ℂ} (han : AnalyticOnNhd ℂ φ X.D) (hn : MvPolynomialEvalCondition_11 X.D φ)
    {R : Polynomial (MvPolynomial d1 ℂ)} (hR : R ≠ 0)
    (h0 : ∀ u ∈ X.Δ, subInProof_4 R (fun i => a u (.inl i)) (φ (a u)) = 0) :
    PolynomialMvPolynomialCondition_2 X.D (fun w i => w (.inl i)) φ := by
  have han' := analyticOnNhdGt_7 (ξ := fun (w : d1 ⊕ d2 → ℂ) (i : d1) => w (.inl i)) (φ := φ)
    (fun i => analyticOnNhdInProof_9 (Sum.inl i : d1 ⊕ d2)) han R
  have hn' := analyticAtPiIffGt (ξ := fun (w : d1 ⊕ d2 → ℂ) (i : d1) => w (.inl i)) (φ := φ) n0
    (fun i => mvPolynomialGt_25 n0 X.D (Sum.inl i : d1 ⊕ d2)) hn R
  exact ⟨R, hR, valueEqZero_658 n1 X.constantCoeffEqAlgebraMap han' hn' h0⟩

private lemma SubmonoidMatrixSubmoduleIdealData.elimGtInlGt (X : SubmonoidMatrixSubmoduleIdealData C α ρ a) (j : m) : MvPolynomialEvalCondition_11 X.D fun w => X.ξ w j := by
  simpa using X.elimGt_30 (.inl j)

private lemma SubmonoidMatrixSubmoduleIdealData.idealIdentityGt_2 (X : SubmonoidMatrixSubmoduleIdealData C α ρ a) (k l : nonUnitalSubalgebra g) : MvPolynomialEvalCondition_11 X.D fun w => X.idealIdentity w k l := by
  simpa using X.elimGt_30 (.inr (k, l))

private lemma EtaleCoordinates.mapsAnalyticOnNhdGt (coreInProof_15 : IsOpenAnalyticOnNhdCondition_3) (coreInProof_18 : NormedAddCommGroupNormedSpace_9) (X : EtaleCoordinates C α ρ a) (j : m) :
    MvPolynomialEvalCondition_11 X.D fun w => U.x (X.s w) j := by
  obtain ⟨u0, hu0⟩ := X.constantCoeffEqAlgebraMap.ne
  have hT : (X.s '' X.D).Nonempty := ⟨X.s (a u0), a u0, X.constantCoeffEqAlgebraMap.maps hu0, rfl⟩
  have hAnalyticOnNhdIdentity_2 : AnalyticOnNhd ℂ (fun v (p : matrixInProof_34 g) => U.x v (C.f p)) C.W := fun v hvImpl =>
    analyticAt_pi_iff.2 fun p => analyticAt_pi_iff.1 (U.analyticAtGtPolynomial v (C.sub hvImpl)) (C.f p)
  have hcont : ContinuousOn (fun v => U.x v j) C.W := fun v hvImpl =>
    (analyticAt_pi_iff.1 (U.analyticAtGtPolynomial v (C.sub hvImpl)) j).continuousAt.continuousWithinAt
  obtain ⟨R, ⟨_, ⟨finsuppStrictBound, hw0, rfl⟩, hR0Impl⟩, hR⟩ := coreInProof_15 (matrixInProof_34 g) C.W (X.s '' X.D)
    (fun v p => U.x v (C.f p)) (fun v => U.x v j) C.isOpen hAnalyticOnNhdIdentity_2 C.chartImpl hcont (C.coeffNeEval j)
    (Set.image_subset_iff.2 fun w hw => (X.eventuallyAllMemMem w hw).1) hT
  have hFromSpecIdentity : ∀ w ∈ X.D, (fun p => U.x (X.s w) (C.f p)) = fun p => X.ξ w (C.f p) :=
    fun w hw => funext fun p => (X.eventuallyAllMemMem w hw).2.2 p
  refine coreInProof_18 (d1 ⊕ d2 → ℂ) (d1 ⊕ d2) (matrixInProof_34 g) X.D id (fun w p => X.ξ w (C.f p))
    (fun w => U.x (X.s w) j) R X.constantCoeffEqAlgebraMap.isOpenInProof X.constantCoeffEqAlgebraMap.conv.isPreconnected
    (fun i => analyticOnNhdInProof_9 i)
    (fun k => ⟨X.analyticOnNhdGt_8 (C.f k), X.elimGtInlGt (C.f k)⟩) ⟨finsuppStrictBound, hw0, ?_⟩ ?_
  · rw [← hFromSpecIdentity finsuppStrictBound hw0]
    exact hR0Impl
  · intro w hw
    show subInProof_4 R (fun p => X.ξ w (C.f p)) (U.x (X.s w) j) = 0
    rw [← hFromSpecIdentity w hw]
    exact hR (X.s w) ⟨w, hw, rfl⟩

private lemma EtaleCoordinates.analyticOnNhdAnalyticAtPiIffMem (n0 : inlInr_2) (n1 : submoduleMatrix) (coreInProof_15 : IsOpenAnalyticOnNhdCondition_3) (coreInProof_18 : NormedAddCommGroupNormedSpace_9) (X : EtaleCoordinates C α ρ a) :
    ∀ w ∈ X.D, U.x (X.s w) = X.ξ w := by
  intro w hw
  funext j
  have han : AnalyticOnNhd ℂ (fun w => U.x (X.s w) j - X.ξ w j) X.D := fun w hw =>
    ((analyticAt_pi_iff.1 (U.analyticAtGtPolynomial _ (C.sub (X.eventuallyAllMemMem w hw).1)) j).comp (X.qDvdAeval w hw)).sub
      (X.analyticOnNhdGt_8 j w hw)
  have hn := subGt_29 n0 (X.mapsAnalyticOnNhdGt coreInProof_15 coreInProof_18 j) (X.elimGtInlGt j)
  refine sub_eq_zero.1 (valueEqZero_658 n1 X.constantCoeffEqAlgebraMap han hn (fun u hu => ?_) w hw)
  simp [X.valuationBound_9 u hu, (X.val u hu).2.1]

private lemma EtaleCoordinates.maximalIdealMembership (n0 : inlInr_2) (n1 : submoduleMatrix) (hP : submoduleInProof_22 C α ρ a) (X : EtaleCoordinates C α ρ a) :
    ∀ w ∈ X.D, (X.idealIdentity w).toBlocks₁₂ = sym (X.σ w) * (X.idealIdentity w).toBlocks₂₂ := by
  intro w hw
  ext i j
  have hsym : ∀ k, AnalyticOnNhd ℂ (fun w => sym (X.σ w) i k) X.D ∧
      MvPolynomialEvalCondition_11 X.D fun w => sym (X.σ w) i k := by
    intro k
    by_cases h : i ≤ k
    · simp only [sym, Matrix.of_apply, h, ↓reduceDIte]
      exact ⟨X.analyticOnNhdGt_5 _, X.hGt_4 _⟩
    · simp only [sym, Matrix.of_apply, h, ↓reduceDIte]
      exact ⟨X.analyticOnNhdGt_5 _, X.hGt_4 _⟩
  have han : AnalyticOnNhd ℂ (fun w => X.idealIdentity w (.inl i) (.inr j) -
      ∑ k, sym (X.σ w) i k * X.idealIdentity w (.inr k) (.inr j)) X.D := fun w hw =>
    (X.measureInProof_7 _ _ w hw).sub (Finset.analyticAt_fun_sum _ fun k _ =>
      ((hsym k).1 w hw).mul (X.measureInProof_7 _ _ w hw))
  have hn : MvPolynomialEvalCondition_11 X.D fun w => X.idealIdentity w (.inl i) (.inr j) -
      ∑ k, sym (X.σ w) i k * X.idealIdentity w (.inr k) (.inr j) :=
    subGt_29 n0 (X.idealIdentityGt_2 _ _) (sumGt_13 n0 _ fun k _ => mulGt_20 n0 (hsym k).2 (X.idealIdentityGt_2 _ _))
  have hz := valueEqZero_658 n1 X.constantCoeffEqAlgebraMap han hn (fun u hu => ?_) w hw
  · simpa [Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, Matrix.mul_apply, sub_eq_zero] using hz
  have hvImpl : α u ∈ U.Ω := C.sub (hP.mem (X.sub hu))
  have hfl := congrArg (fun M => M i j) (C.flag (α u) hvImpl)
  simp only [Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, Matrix.mul_apply, Matrix.of_apply] at hfl
  simp only [(X.val u hu).1, (X.val u hu).2.2, submonoidMatrix.G, Matrix.smul_apply, smul_eq_mul]
  rw [hfl, Finset.mul_sum, sub_eq_zero]
  exact Finset.sum_congr rfl fun k _ => by ring

private lemma SubmonoidMatrixSubmoduleIdealData.fderivEqZero_10 (n0 : inlInr_2) (n1 : submoduleMatrix) (powBoundInProof_3 : AlgebraicNumbersIsCMCondition_2)
    (X : SubmonoidMatrixSubmoduleIdealData C α ρ a) {φ : (d1 ⊕ d2 → ℂ) → ℂ} {ψ : ℂ → ℂ} (han : AnalyticOnNhd ℂ φ X.D)
    (hn : MvPolynomialEvalCondition_11 X.D φ) (hψ : PolynomialMvPolynomialCondition_2 (ball 0 ρ) (fun u i => a u (.inl i)) ψ)
    (hvalImpl : ∀ u ∈ X.Δ, φ (a u) = ψ u) :
    ∀ w ∈ X.D, ∀ z : d1 ⊕ d2 → ℂ, (∀ i, z (.inl i) = 0) → fderiv ℂ φ w z = 0 := by
  obtain ⟨R, hR, toExtInProof_20⟩ := hψ
  have halg := X.inlGt_6 n0 n1 han hn hR fun u hu => by
    rw [hvalImpl u hu]
    exact toExtInProof_20 u (X.sub hu)
  exact powBoundInProof_3.2 d1 d2 X.D φ X.constantCoeffEqAlgebraMap.isOpenInProof han halg

private lemma EtaleCoordinates.fderivEqZero_11 (n0 : inlInr_2) (n1 : submoduleMatrix) (powBoundInProof_3 : AlgebraicNumbersIsCMCondition_2) (hP : submoduleInProof_22 C α ρ a)
    (X : EtaleCoordinates C α ρ a) (w : d1 ⊕ d2 → ℂ) (hw : w ∈ X.D) (z : d1 ⊕ d2 → ℂ)
    (hz : ∀ i, z (.inl i) = 0) : fderiv ℂ X.σ w z = 0 :=
  fderivEqZero_18 (X.analyticOnNhdInProof_5 w hw).differentiableAt fun p =>
    X.fderivEqZero_10 n0 n1 powBoundInProof_3 (X.analyticOnNhdGt_5 p) (X.hGt_4 p) (hP.hBallGtInl p)
      (fun u hu => by simp [(X.val u hu).1]) w hw z hz

private lemma EtaleCoordinates.fderivEqZero_14 (n0 : inlInr_2) (n1 : submoduleMatrix) (powBoundInProof_3 : AlgebraicNumbersIsCMCondition_2) (hP : submoduleInProof_22 C α ρ a)
    (X : EtaleCoordinates C α ρ a) (w : d1 ⊕ d2 → ℂ) (hw : w ∈ X.D) (z : d1 ⊕ d2 → ℂ)
    (hz : ∀ i, z (.inl i) = 0) : fderiv ℂ X.s w z = 0 := by
  have hsWImpl := (X.eventuallyAllMemMem w hw).1
  have finiteDimensionalInProof_43 : DifferentiableAt ℂ (fun v (p : matrixInProof_34 g) => U.x v (C.f p)) (X.s w) :=
    (analyticAt_pi_iff.2 fun p => analyticAt_pi_iff.1 (U.analyticAtGtPolynomial _ (C.sub hsWImpl)) (C.f p)).differentiableAt
  have hsdImpl : DifferentiableAt ℂ X.s w := (X.qDvdAeval w hw).differentiableAt
  have heq : (fun v (p : matrixInProof_34 g) => U.x v (C.f p)) ∘ X.s =ᶠ[𝓝 w] fun y p => X.ξ y (C.f p) :=
    Filter.eventually_of_mem (X.constantCoeffEqAlgebraMap.isOpenInProof.mem_nhds hw) fun y hy =>
      funext fun p => (X.eventuallyAllMemMem y hy).2.2 p
  have differentiableInProof_28 : DifferentiableAt ℂ (fun y (p : matrixInProof_34 g) => X.ξ y (C.f p)) w :=
    (analyticAt_pi_iff.2 fun p => X.analyticOnNhdGt_8 (C.f p) w hw).differentiableAt
  have hzeroImpl : fderiv ℂ (fun y (p : matrixInProof_34 g) => X.ξ y (C.f p)) w z = 0 :=
    fderivEqZero_18 differentiableInProof_28 fun p =>
      X.fderivEqZero_10 n0 n1 powBoundInProof_3 (X.analyticOnNhdGt_8 (C.f p)) (X.elimGtInlGt (C.f p))
        (hP.coeffNeEval (C.f p)) (fun u hu => by simp [(X.val u hu).2.1]) w hw z hz
  apply C.chartImpl _ hsWImpl
  rw [map_zero, ← ContinuousLinearMap.comp_apply, ← fderiv_comp w finiteDimensionalInProof_43 hsdImpl, heq.fderiv_eq, hzeroImpl]

end EtaleCoordinates

theorem powBoundInProof_151 : InlInrSubmoduleMatrixCondition := by
  intro n0 n1 coreInProof_15 coreInProof_18 powBoundInProof_3 g m d1 d2 _ _ _ U v1 C α ρ a hP X w hw
  exact ⟨X.analyticOnNhdAnalyticAtPiIffMem n0 n1 coreInProof_15 coreInProof_18 w hw, X.maximalIdealMembership n0 n1 hP w hw, fun z hz =>
    ⟨X.fderivEqZero_11 n0 n1 powBoundInProof_3 hP w hw z hz, X.fderivEqZero_14 n0 n1 powBoundInProof_3 hP w hw z hz⟩⟩

end SiegelModularVarieties.SequenceOfBlowupsCondition
