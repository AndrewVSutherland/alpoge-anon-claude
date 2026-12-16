import P.SpecialClosureComplexity.AlgebraicDependenceBounds.HImageDisjointAckConditionCondition
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.IsWeightedHomogeneousIsWeightedHomogeneousMonomial
import P.PureShimuraVarieties.DerivativeEstimates.BijDifferentiableOn
import P.PureShimuraVarieties.LieLattices.LieIMulI

set_option autoImplicit false
noncomputable section
namespace PureShimura.AlgebraicCoordinates.K
open Matrix MvPolynomial W Filter Topology

section
variable {e : ℕ} {R : Type} [CommRing R]
def derivMemW (x : Fin (e + 1) → R) (l : Fin (e + 1) → Fin e → R) : R := (of fun j => (Fin.cons (x j) (l j) : Fin (e + 1) → R)).det
theorem succIdentity_2 (x : Fin (e + 1) → R) (l : Fin (e + 1) → Fin e → R) (h : ∀ a, l 0 a = 0) :
    derivMemW x l = x 0 * (of fun j => l j.succ).det := by
  rw [derivMemW, det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun a _ => by simp [h], add_zero, Fin.val_zero, pow_zero, one_mul]
  rfl
theorem addEqPow_10 (g : R) (μ : Fin e → R) (x : Fin (e + 1) → R) (l : Fin (e + 1) → Fin e → R) :
    derivMemW (fun j => g * x j) (fun j a => g * l j a + x j * μ a) = g ^ (e + 1) * derivMemW x l := by
  have h : derivMemW (Fin.cons g μ) (Fin.cons 0 (g • (1 : Matrix (Fin e) (Fin e) R))) = g * (g • (1 : Matrix (Fin e) (Fin e) R)).det :=
    succIdentity_2 _ _ fun _ => rfl
  rw [det_smul, det_one, mul_one, Fintype.card_fin, ← pow_succ'] at h
  rw [← h, mul_comm]
  refine Eq.trans (congrArg det (Matrix.ext fun j a => ?_)) ((det_mul _ _).trans (congrArg _ (det_transpose _)))
  rw [mul_apply, Fin.sum_univ_succ]
  cases a using Fin.cases with
  | zero => exact ((add_eq_left.2 (Finset.sum_eq_zero fun i _ => mul_zero _)).trans (mul_comm _ _)).symm
  | succ a =>
    show g * l j a + x j * μ a = x j * μ a + ∑ i, l j i * (g * (1 : Matrix (Fin e) (Fin e) R) a i)
    simp only [one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
theorem detRowAlternatingToMultilinearMapGt {κ : Type} [Fintype κ] (A : Fin (e + 1) → κ → R) (x : κ → R) (l : κ → Fin e → R) :
    derivMemW (fun j => ∑ i, A j i * x i) (fun j a => ∑ i, A j i * l i a) = ∑ J : Fin (e + 1) → κ, (∏ j, A j (J j)) * derivMemW (x ∘ J) (l ∘ J) := by
  classical
  have h := (detRowAlternating (n := Fin (e + 1)) (R := R)).toMultilinearMap.map_sum
    fun j i => A j i • (Fin.cons (x i) (l i) : Fin (e + 1) → R)
  simp only [MultilinearMap.map_smul_univ, smul_eq_mul] at h
  refine Eq.trans (congrArg det (Matrix.ext fun j a => ?_)) h
  cases a using Fin.cases <;> simp
theorem differentiableAtEqEval_2 {σ : Type} [Fintype σ] {z : ℂ → σ → ℂ} {s : ℂ} {z' : σ → ℂ} (h : ∀ o, HasDerivAt (z · o) (z' o) s)
    (F : MvPolynomial σ ℂ) : HasDerivAt (fun s => eval (z s) F) (∑ o, eval (z s) (pderiv o F) * z' o) s := by
  classical
  induction F using MvPolynomial.induction_on with
  | C r => simpa using hasDerivAt_const s r
  | add p q hp hq => simpa only [map_add, add_mul, Finset.sum_add_distrib] using hp.fun_add hq
  | mul_X p o hp =>
    simp only [map_mul, eval_X]
    refine (hp.fun_mul (h o)).congr_deriv ?_
    simp only [pderiv_mul, map_add, map_mul, eval_X, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    refine congrArg₂ _ (Finset.sum_congr rfl fun _ _ => by ring) ?_
    rw [Finset.sum_eq_single o (fun i _ h => by rw [pderiv_X_of_ne h.symm]; simp) (by simp)]
    simp
end

variable {D : Dt} {M M' k k' : ℕ} {f g : MatrixMvPolynomialCondition D.n ℝ → ℂ} {y : MatrixMvPolynomialCondition D.n ℝ}
theorem subringInProof_61 (h : D.subringInProof_4 M k f) (e : ∀ y ∈ D.X, g y = f y) : D.subringInProof_4 M k g := by
  refine ⟨AutomorphicForms.P.powGtMem h.1 e, fun γ hγ y hy => ?_⟩
  rw [e y hy, e _ (AutomorphicForms.P.arithmeticActionMembership (MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg hγ) hy), h.2 γ hγ y hy]
theorem subringGtC (c : ℂ) : D.subringInProof_4 M 0 fun _ => c := by
  exact ⟨(AutomorphicForms.P.subalgebraInProof_6 D).algebraMap_mem c, fun _ _ _ _ => by simp⟩
theorem subringGtMul (h : D.subringInProof_4 M k f) (h' : D.subringInProof_4 M k' g) : D.subringInProof_4 M (k + k') fun y => f y * g y := by
  exact ⟨(AutomorphicForms.P.subalgebraInProof_6 D).mul_mem h.1 h'.1, fun γ hγ y hy => by simp only [h.2 γ hγ y hy, h'.2 γ hγ y hy]; ring⟩
theorem subringGtMul_2 (c : ℂ) (h : D.subringInProof_4 M k f) : D.subringInProof_4 M k fun y => c * f y := by
  simpa using subringGtMul (subringGtC c) h
theorem sumIdentity_26 {ι : Type} (s : Finset ι) {F : ι → MatrixMvPolynomialCondition D.n ℝ → ℂ} (h : ∀ i ∈ s, D.subringInProof_4 M k (F i)) : D.subringInProof_4 M k fun y => ∑ i ∈ s, F i y := by
  refine ⟨Finset.sum_fn s F ▸ (AutomorphicForms.P.subalgebraInProof_6 D).sum_mem fun i hi => (h i hi).1, fun γ hγ y hy => ?_⟩
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => (h i hi).2 γ hγ y hy
theorem subringGtInl {ι : Type} (s : Finset ι) {F : ι → MatrixMvPolynomialCondition D.n ℝ → ℂ} {a : ι → ℕ} (h : ∀ i ∈ s, D.subringInProof_4 M (a i) (F i)) :
    D.subringInProof_4 M (∑ i ∈ s, a i) fun y => ∏ i ∈ s, F i y := by
  refine ⟨Finset.prod_fn s F ▸ (AutomorphicForms.P.subalgebraInProof_6 D).prod_mem fun i hi => (h i hi).1, fun γ hγ y hy => ?_⟩
  simp only [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i hi => (h i hi).2 γ hγ y hy
theorem subringGtPow (h : D.subringInProof_4 M k f) (n : ℕ) : D.subringInProof_4 M (n * k) fun y => f y ^ n := by
  simpa using subringGtInl (Finset.range n) fun _ _ => h
theorem subringGtEval {σ : Type} {wt : σ → ℕ} {u : MatrixMvPolynomialCondition D.n ℝ → σ → ℂ} (h : ∀ o, D.subringInProof_4 M (k * wt o) (u · o)) {P : MvPolynomial σ ℂ} {j : ℕ}
    (hP : IsWeightedHomogeneous wt P j) : D.subringInProof_4 M (k * j) fun y => eval (u y) P := by
  simp only [eval_eq]
  refine sumIdentity_26 _ fun μ hμ => subringGtMul_2 _ ?_
  rw [← hP (mem_support_iff.1 hμ), Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  exact subringGtInl _ fun o _ => by rw [smul_eq_mul, mul_left_comm]; exact subringGtPow (h o) _
theorem subringInProof_38 (h : D.subringInProof_4 M k f) (d : M ∣ M') : D.subringInProof_4 M' k f := by
  refine ⟨h.1, fun γ hγ => h.2 γ (Subgroup.closure_mono ?_ hγ)⟩
  rintro _ ⟨a, b⟩
  exact ⟨a, fun i j => (Int.natCast_dvd_natCast.2 d).trans (b i j)⟩

variable (D) in
def submoduleInProof_44 : Subalgebra ℂ (MatrixMvPolynomialCondition D.n ℝ → ℂ) where
  carrier := {f | D.OpensDifferentiableAtToMulData f}
  mul_mem' := fun ⟨φ, a, b⟩ ⟨φ', a', b'⟩ => ⟨φ * φ', a.mul a', fun y hy => congrArg₂ (· * ·) (b y hy) (b' y hy)⟩
  add_mem' := fun ⟨φ, a, b⟩ ⟨φ', a', b'⟩ => ⟨φ + φ', a.add a', fun y hy => congrArg₂ (· + ·) (b y hy) (b' y hy)⟩
  algebraMap_mem' := fun r => ⟨fun _ => r, differentiableOn_const r, fun _ _ => rfl⟩
theorem analyticOnNhdGtEval {σ K : Type} [CommRing K] (φ : K →+* ℂ) {u : MatrixMvPolynomialCondition D.n ℝ → σ → ℂ} (h : ∀ o, D.OpensDifferentiableAtToMulData (u · o)) (P : MvPolynomial σ K) :
    D.OpensDifferentiableAtToMulData fun y => eval₂ φ (u y) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simpa using (show D.OpensDifferentiableAtToMulData fun _ => φ r from (submoduleInProof_44 D).algebraMap_mem _)
  | add p q hp hq => simp only [eval₂_add]; exact (submoduleInProof_44 D).add_mem hp hq
  | mul_X p o hp => simp only [eval₂_mul, eval₂_X]; exact (submoduleInProof_44 D).mul_mem hp (h o)

variable (D) in
structure subalgebraInProof_5 (β : Fin (existsFderivContDiff D) → MatrixMvPolynomialCondition D.n ℂ) (cd : MatrixMvPolynomialCondition D.n ℝ → Fin (existsFderivContDiff D) → ℂ) : Prop where
  bs : BsImpl D β
  op : IsOpen (submoduleInProof D β)
  comapIffValuation : Convex ℝ (submoduleInProof D β)
  cp : ContinuousOn (mvPolynomialEqAeval D β) (submoduleInProof D β)
  cc : ContinuousOn cd D.X
  co : ∀ y ∈ D.X, ∑ i, cd y i • β i = D.co D.y₀ y
  mem : ∀ v ∈ submoduleInProof D β, mvPolynomialEqAeval D β v ∈ D.X ∧ cd (mvPolynomialEqAeval D β v) = v
  inv : ∀ y ∈ D.X, cd y ∈ submoduleInProof D β ∧ mvPolynomialEqAeval D β (cd y) = y
variable {β : Fin (existsFderivContDiff D) → MatrixMvPolynomialCondition D.n ℂ} {cd : MatrixMvPolynomialCondition D.n ℝ → Fin (existsFderivContDiff D) → ℂ}
theorem ex (h : ElimMvPolynomialCondition) (hβ : BsImpl D β) : ∃ cd, subalgebraInProof_5 D β cd := by
  obtain ⟨-, inj, h1⟩ := h D
  obtain ⟨a, b, -, c, cd, d, e⟩ := h1 β hβ
  refine ⟨cd, hβ, a, b, c, d, e, fun v hvImpl => ?_, fun y hy => ⟨⟨y, hy, (e y hy).symm⟩, ?_⟩⟩
  · obtain ⟨h2, h3⟩ := Function.invFunOn_pos (f := D.co D.y₀) (s := D.X) hvImpl
    exact ⟨h2, hβ.1.fintypeLinearCombination_injective ((e _ h2).trans h3)⟩
  · rw [mvPolynomialEqAeval, e y hy]
    exact inj.leftInvOn_invFunOn hy
variable (c : subalgebraInProof_5 D β cd)
include c
theorem subalgebraInProof_5.differentiableAtGtTop : D.OpensDifferentiableAtToMulData f ↔ DifferentiableOn ℂ (fun v => f (mvPolynomialEqAeval D β v)) (submoduleInProof D β) := by
  refine ⟨fun ⟨φ, a, b⟩ => ?_, fun h => ?_⟩
  · refine (a.comp (f := fun v : Fin (existsFderivContDiff D) → ℂ => ∑ i, v i • β i) (by fun_prop) fun v hvImpl => hvImpl).congr fun v hvImpl => ?_
    rw [b _ (c.mem v hvImpl).1, ← c.co _ (c.mem v hvImpl).1, (c.mem v hvImpl).2]
    rfl
  · obtain ⟨l, e⟩ := (Fintype.linearCombination ℂ β).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 c.bs.1.fintypeLinearCombination_injective)
    have e' : ∀ y ∈ D.X, l (D.co D.y₀ y) = cd y := fun y hy => by
      rw [← c.co y hy]; exact LinearMap.congr_fun e _
    exact ⟨fun ξ => f (mvPolynomialEqAeval D β (l ξ)), h.comp l.toContinuousLinearMap.differentiableOn (by
      rintro _ ⟨y, hy, rfl⟩; exact (e' y hy).symm ▸ (c.inv y hy).1), fun y hy => by simp only [e' y hy, (c.inv y hy).2]⟩
theorem subalgebraInProof_5.analyticAtGtPolynomial (h : D.OpensDifferentiableAtToMulData f) : AnalyticOnNhd ℂ (fun v => f (mvPolynomialEqAeval D β v)) (submoduleInProof D β) := by
  exact fun v hvImpl => SymplecticEmbeddingZilberPink.MapContinuousIsBoundedSMulTheory.analyticAtGtPolynomial (c.differentiableAtGtTop.1 h) (c.op.mem_nhds hvImpl)
theorem subalgebraInProof_5.mvPolynomialEqSubtype (h : D.OpensDifferentiableAtToMulData f) : ContinuousOn f D.X := by
  exact ((c.differentiableAtGtTop.1 h).continuousOn.comp c.cc fun y hy => (c.inv y hy).1).congr fun y hy => congrArg f (c.inv y hy).2.symm
theorem subalgebraInProof_5.derivIdentity_16 (hy : y ∈ D.X) (i : Fin (existsFderivContDiff D)) (f : MatrixMvPolynomialCondition D.n ℝ → ℂ) :
    pderivEqTotalDegree D (β i) f y = deriv (fun s : ℂ => f (mvPolynomialEqAeval D β (cd y + s • Pi.single i 1))) 0 := by
  simp [pderivEqTotalDegree, mvPolynomialEqAeval, add_smul, Finset.sum_add_distrib, c.co y hy, Pi.single_apply, ite_smul]
theorem subalgebraInProof_5.hasDerivAtGtSingle (hy : y ∈ D.X) (i : Fin (existsFderivContDiff D)) (h : DifferentiableAt ℂ (fun v => f (mvPolynomialEqAeval D β v)) (cd y)) :
    HasDerivAt (fun s : ℂ => f (mvPolynomialEqAeval D β (cd y + s • Pi.single i 1)))
      (fderiv ℂ (fun v => f (mvPolynomialEqAeval D β v)) (cd y) (Pi.single i 1)) 0 := by
  exact h.hasFDerivAt.hasLineDerivAt (Pi.single i 1)
theorem subalgebraInProof_5.fderivIdentity_3 (h : D.OpensDifferentiableAtToMulData f) (hy : y ∈ D.X) (i : Fin (existsFderivContDiff D)) :
    pderivEqTotalDegree D (β i) f y = fderiv ℂ (fun v => f (mvPolynomialEqAeval D β v)) (cd y) (Pi.single i 1) := by
  rw [c.derivIdentity_16 hy, (c.hasDerivAtGtSingle hy i (c.analyticAtGtPolynomial h _ (c.inv y hy).1).differentiableAt).deriv]
theorem subalgebraInProof_5.hasImpl (h : D.OpensDifferentiableAtToMulData f) (hy : y ∈ D.X) (i : Fin (existsFderivContDiff D)) :
    HasDerivAt (fun s : ℂ => f (mvPolynomialEqAeval D β (cd y + s • Pi.single i 1))) (pderivEqTotalDegree D (β i) f y) 0 := by
  exact c.fderivIdentity_3 h hy i ▸ c.hasDerivAtGtSingle hy i (c.analyticAtGtPolynomial h _ (c.inv y hy).1).differentiableAt
theorem subalgebraInProof_5.derivIdentityEventuallyEqEq (e : ∀ y ∈ D.X, f y = g y) (hy : y ∈ D.X) (i : Fin (existsFderivContDiff D)) : pderivEqTotalDegree D (β i) f y = pderivEqTotalDegree D (β i) g y := by
  rw [c.derivIdentity_16 hy, c.derivIdentity_16 hy]
  refine EventuallyEq.deriv_eq ?_
  have : Tendsto (fun s : ℂ => cd y + s • (Pi.single i 1 : Fin (existsFderivContDiff D) → ℂ)) (𝓝 0) (𝓝 (cd y)) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [this.eventually (c.op.mem_nhds (c.inv y hy).1)] with s hs
  exact e _ (c.mem _ hs).1
theorem subalgebraInProof_5.evalIdentity_75 {σ : Type} [Fintype σ] {u : MatrixMvPolynomialCondition D.n ℝ → σ → ℂ} (h : ∀ o, D.OpensDifferentiableAtToMulData (u · o)) (P : MvPolynomial σ ℂ) (hy : y ∈ D.X)
    (i : Fin (existsFderivContDiff D)) : pderivEqTotalDegree D (β i) (fun x => eval (u x) P) y = ∑ o, eval (u y) (pderiv o P) * pderivEqTotalDegree D (β i) (u · o) y := by
  rw [c.derivIdentity_16 hy, (differentiableAtEqEval_2 (z := fun s => u (mvPolynomialEqAeval D β (cd y + s • Pi.single i 1))) (fun o => c.hasImpl (h o) hy i) P).deriv,
    zero_smul, add_zero, (c.inv y hy).2]
theorem subalgebraInProof_5.mulEqAdd_13 (h : D.OpensDifferentiableAtToMulData f) (h' : D.OpensDifferentiableAtToMulData g) (hy : y ∈ D.X) (i : Fin (existsFderivContDiff D)) :
    pderivEqTotalDegree D (β i) (fun x => f x * g x) y = f y * pderivEqTotalDegree D (β i) g y + g y * pderivEqTotalDegree D (β i) f y := by
  rw [c.derivIdentity_16 hy, ((c.hasImpl h hy i).fun_mul (c.hasImpl h' hy i)).deriv, zero_smul, add_zero, (c.inv y hy).2]
  ring
theorem subalgebraInProof_5.sumIdentity_218 {σ : Type} [Fintype σ] {u : MatrixMvPolynomialCondition D.n ℝ → σ → ℂ} (h : ∀ o, D.OpensDifferentiableAtToMulData (u · o)) (a : σ → ℂ) (hy : y ∈ D.X)
    (i : Fin (existsFderivContDiff D)) : pderivEqTotalDegree D (β i) (fun x => ∑ o, a o * u x o) y = ∑ o, a o * pderivEqTotalDegree D (β i) (u · o) y := by
  rw [c.derivIdentity_16 hy, (HasDerivAt.fun_sum fun o _ => (c.hasImpl (h o) hy i).const_mul (a o)).deriv]
theorem subalgebraInProof_5.fderivDifferentiableOn (h : D.OpensDifferentiableAtToMulData f) (i : Fin (existsFderivContDiff D)) : D.OpensDifferentiableAtToMulData (pderivEqTotalDegree D (β i) f) := by
  refine c.differentiableAtGtTop.2 ((((c.analyticAtGtPolynomial h).fderiv.differentiableOn).clm_apply (differentiableOn_const (Pi.single i 1))).congr fun v hvImpl => ?_)
  rw [c.fderivIdentity_3 h (c.mem v hvImpl).1, (c.mem v hvImpl).2]
theorem subalgebraInProof_5.pderivDivisibilityGt {κ : Type} [Fintype κ] {z : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} (h : ∀ i, D.OpensDifferentiableAtToMulData (z · i)) (A : Fin (existsFderivContDiff D + 1) → κ → ℂ)
    (hy : y ∈ D.X) : pderivDivisibility D β (fun x j => ∑ i, A j i * z x i) y =
      ∑ J : Fin (existsFderivContDiff D + 1) → κ, (∏ j, A j (J j)) * pderivDivisibility D β (fun x => z x ∘ J) y := by
  refine Eq.trans ?_ (detRowAlternatingToMultilinearMapGt A (z y) fun i a => pderivEqTotalDegree D (β a) (z · i) y)
  simp only [pderivDivisibility, derivMemW, c.sumIdentity_218 h _ hy]
theorem subalgebraInProof_5.matrixEqCard_2 {s : MatrixMvPolynomialCondition D.n ℝ → Fin (existsFderivContDiff D + 1) → ℂ} (h : ∀ j, D.OpensDifferentiableAtToMulData (s · j)) (hg : D.OpensDifferentiableAtToMulData g) (hy : y ∈ D.X) :
    pderivDivisibility D β (fun x j => g x * s x j) y = g y ^ (existsFderivContDiff D + 1) * pderivDivisibility D β s y := by
  refine Eq.trans ?_ (addEqPow_10 (g y) (fun a => pderivEqTotalDegree D (β a) g y) (s y) fun j a => pderivEqTotalDegree D (β a) (s · j) y)
  simp only [pderivDivisibility, derivMemW, c.mulEqAdd_13 hg (h _) hy]
theorem subalgebraInProof_5.matrixVandermondeEq {ι : Type} [Countable ι] (F : ι → MatrixMvPolynomialCondition D.n ℝ → ℂ) (h : ∀ i, D.OpensDifferentiableAtToMulData (F i)) :
    ∃ y ∈ D.X, ∀ i, F i y = 0 → ∀ x ∈ D.X, F i x = 0 := by
  have := c.op.locallyCompactSpace
  have : Nonempty (submoduleInProof D β) := ⟨⟨_, (c.inv _ AutomorphicForms.P.mvPolynomialEqSum).1⟩⟩
  obtain ⟨v, hvImpl⟩ := (dense_iInter_of_isOpen (f := fun i : {i // ¬∀ x ∈ D.X, F i x = 0} => {v : submoduleInProof D β | F i (mvPolynomialEqAeval D β v) ≠ 0})
    (fun i => isOpen_ne_fun (c.differentiableAtGtTop.1 (h i)).continuousOn.restrict continuous_const) fun i v => by_contra fun hn => i.2 fun x hx => by
      rw [mem_closure_iff_frequently, not_frequently] at hn
      have h1 : ∀ᶠ w in 𝓝 v.1, F i (mvPolynomialEqAeval D β w) = 0 := by
        rw [← c.op.isOpenEmbedding_subtypeVal.map_nhds_eq]
        exact hn.mono fun w hw => not_not.1 hw
      rw [← (c.inv x hx).2]
      exact (c.analyticAtGtPolynomial (h i)).eqOn_zero_of_preconnected_of_eventuallyEq_zero c.comapIffValuation.isPreconnected v.2 h1 (c.inv x hx).1).nonempty
  exact ⟨_, (c.mem _ v.2).1, fun i h0 => by_contra fun hn => Set.mem_iInter.1 hvImpl ⟨i, hn⟩ h0⟩
theorem subalgebraInProof_5.vanishingIdealEqIdeal_2 (h : D.OpensDifferentiableAtToMulData f) (h' : D.OpensDifferentiableAtToMulData g) (e : ∀ y ∈ D.X, f y * g y = 0) : (∀ y ∈ D.X, f y = 0) ∨ ∀ y ∈ D.X, g y = 0 := by
  obtain ⟨y, hy, h1⟩ := c.matrixVandermondeEq (fun b : Bool => cond b f g) fun b => by cases b <;> assumption
  exact (mul_eq_zero.1 (e y hy)).imp (h1 true) (h1 false)
theorem subalgebraInProof_5.smImpl {r w Δ : ℕ} {z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} (E : RankMatrixCondition D M w z Δ) (M0 : 0 < M') (mvPolynomialInProof : 0 < k) {σ : Type} {wt : σ → ℕ}
    {u : MatrixMvPolynomialCondition D.n ℝ → σ → ℂ} (h : ∀ o, D.subringInProof_4 M' (k * wt o) (u · o)) {Q Q' : ℕ} {S : Set _} (hS : SubringLamCondition_2 D M' Q' S) (hQ : k * Q ≤ Q')
    {B : ℝ} (hB : ∀ y ∈ S, ∃ l : ℂ, l ≠ 0 ∧ ∀ i, PowLePowRightOneLeTwoCondition B (l ^ wt i * u y i)) {Δ' : ℕ} (hΔ : Δ * M' ^ D.n ^ 2 * k ^ existsFderivContDiff D ≤ Δ') :
    subringInProof_5 D.X wt u (existsFderivContDiff D) Δ' Q B := by
  refine ⟨fun j j' P P' a b e => c.vanishingIdealEqIdeal_2 (subringGtEval h a).1.1 (subringGtEval h b).1.1 fun y hy => (map_mul _ _ _).symm.trans (e y hy),
    fun j n P a b => (E.dim M' _ n _ M0 (fun i => subringGtEval h (a i)) b).trans (le_trans ?_ (Nat.mul_le_mul_right _ hΔ)),
    S, hS.1, hB, fun j hj P a => hS.2 _ ((Nat.mul_le_mul_left k hj).trans hQ) _ (subringGtEval h a)⟩
  rw [mul_assoc _ (k ^ _), ← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by rw [mul_add]; omega) _)

end PureShimura.AlgebraicCoordinates.K
