import P.MixedShimuraVarieties.MixedShimuraData.CutOutInWeight
import P.MixedShimuraVarieties.MixedShimuraData.Forms
import P.MixedShimuraVarieties.MixedShimuraData.MulVecAddMulVecMulVec

set_option autoImplicit false
noncomputable section
namespace MixedShimura.Sc
open Matrix Complex PureShimura PureShimura.L MixedShimura.S MixedShimura.SeparatingForms Set Filter Topology
open OptimalSubvarieties (eeImpl matrixInProof_12)
variable {n : ℕ} {D : Datum n} {μ₀ μ : MatrixMvPolynomialCondition n ℂ} {k k' : ℕ} {χ χ' : MatrixMvPolynomialCondition n ℚ} {f f' : FrameMatrix D μ₀ → ℂ} {F : MatrixMvPolynomialCondition n ℂ → ℂ} {b : FlipCondition n ℝ}
variable (D μ₀) in
def subInProof_6 : Subalgebra ℂ (FlipCondition n ℝ → ℂ) where
  carrier := {φ | ∃ (C : ℝ) (N : ℕ), ∀ a, ArithmeticActionCondition_2 D μ₀ a → ‖φ a‖ ≤ C * logHeightLeFinrank_2 a ^ N}
  mul_mem' := fun ⟨C, N, h⟩ ⟨C', N', h'⟩ => ⟨C * C', N + N', fun a u => ((norm_mul_le _ _).trans
    (mul_le_mul (h a u) (h' a u) (norm_nonneg _) ((norm_nonneg _).trans (h a u)))).trans_eq (by ring)⟩
  add_mem' := fun ⟨C, N, h⟩ ⟨C', N', h'⟩ => ⟨|C| + |C'|, N + N', fun a u => by
    have k : ∀ (C : ℝ) (j : ℕ), j ≤ N + N' → C * logHeightLeFinrank_2 a ^ j ≤ |C| * logHeightLeFinrank_2 a ^ (N + N') := fun C j l =>
      mul_le_mul (le_abs_self C) (pow_le_pow_right₀ (oneBound_94 a) l) (pow_nonneg (zero_le_one.trans (oneBound_94 a)) _) (abs_nonneg C)
    exact (norm_add_le _ _).trans ((add_le_add ((h a u).trans (k C N (by omega))) ((h' a u).trans (k C' N' (by omega)))).trans_eq
      (add_mul _ _ _).symm)⟩
  algebraMap_mem' := fun c => ⟨‖c‖, 0, fun _ _ => by simp⟩
theorem mk (h : mvPowerSeries_2 D μ₀ k χ f) (g : ∀ μ B, IsFrame D μ₀ μ B → (fun a => f (SeparatingForms.valuationStrictBound (matrixInProof_12 a) B)) ∈ subInProof_6 D μ₀) : FrameAnalyticOnDetBijOnData D μ₀ k χ f :=
  ⟨h.holo, fun μ B u => h.wt B ⟨μ, u⟩, fun s v μ B u => h.index s v B ⟨μ, u⟩, g⟩
theorem mulMemAlgebraMapMem (h : FrameAnalyticOnDetBijOnData D μ₀ k χ f) (h' : FrameAnalyticOnDetBijOnData D μ₀ k' χ' f') : FrameAnalyticOnDetBijOnData D μ₀ (k + k') (χ + χ') (f * f') :=
  mk ((indexIsForm h).mul (indexIsForm h')) fun μ B u => (subInProof_6 D μ₀).mul_mem (h.matrixEqFinitePlace μ B u) (h'.matrixEqFinitePlace μ B u)
theorem zGt_2 (z : ℂ) : FrameAnalyticOnDetBijOnData D μ₀ 0 0 fun _ => z := mk (mvPowerSeries_2.c z) fun _ _ _ => (subInProof_6 D μ₀).algebraMap_mem z
theorem hXDist_2 (h : FrameAnalyticOnDetBijOnData D μ₀ k χ f) (h' : FrameAnalyticOnDetBijOnData D μ₀ k χ f') : FrameAnalyticOnDetBijOnData D μ₀ k χ (f + f') :=
  ⟨h.holo.add h'.holo, fun μ B u g v => (add_mul _ _ _).trans (congrArg₂ (· + ·) (h.wt μ B u g v) (h'.wt μ B u g v)),
    fun s v μ B u => (congrArg₂ (· + ·) (h.index s v μ B u) (h'.index s v μ B u)).trans (mul_add _ _ _).symm,
    fun μ B u => (subInProof_6 D μ₀).add_mem (h.matrixEqFinitePlace μ B u) (h'.matrixEqFinitePlace μ B u)⟩
variable (D μ₀) in
def submoduleFrame_5 (k : ℕ) : Submodule ℂ (FrameMatrix D μ₀ → ℂ) := Submodule.span ℂ {f | ∃ χ, FrameAnalyticOnDetBijOnData D μ₀ k χ f}
theorem fMemSubmoduleFrame (h : FrameAnalyticOnDetBijOnData D μ₀ k χ f) : f ∈ submoduleFrame_5 D μ₀ k := Submodule.subset_span ⟨χ, h⟩
theorem mulIdentityEq (T : (FrameMatrix D μ₀ → ℂ) →ₗ[ℂ] FrameMatrix D μ₀ → ℂ) (t : ∀ χ f, FrameAnalyticOnDetBijOnData D μ₀ k χ f → T f ∈ submoduleFrame_5 D μ₀ k') (h : f ∈ submoduleFrame_5 D μ₀ k) :
    T f ∈ submoduleFrame_5 D μ₀ k' := (Submodule.span_le (p := (submoduleFrame_5 D μ₀ k').comap T)).2 (fun f u => u.elim fun χ => t χ f) h
theorem mulIdentity_420 (h : f ∈ submoduleFrame_5 D μ₀ k) (h' : f' ∈ submoduleFrame_5 D μ₀ k') : f * f' ∈ submoduleFrame_5 D μ₀ (k + k') :=
  mulIdentityEq (LinearMap.mulRight ℂ f') (fun _ f u => mulIdentityEq (LinearMap.mulLeft ℂ f) (fun _ _ v => fMemSubmoduleFrame (mulMemAlgebraMapMem u v)) h') h
theorem powMemSubmoduleFrame (h : f ∈ submoduleFrame_5 D μ₀ k) (q : ℕ) : f ^ q ∈ submoduleFrame_5 D μ₀ (k * q) := by
  induction q with
  | zero => exact fMemSubmoduleFrame (zGt_2 1)
  | succ q ih => rw [pow_succ]; exact mulIdentity_420 ih h
theorem sumIdentity_531 (h : f ∈ submoduleFrame_5 D μ₀ k) : ∃ (s : Finset (MatrixMvPolynomialCondition n ℚ)) (g : MatrixMvPolynomialCondition n ℚ → FrameMatrix D μ₀ → ℂ),
    (∀ χ ∈ s, FrameAnalyticOnDetBijOnData D μ₀ k χ (g χ)) ∧ f = ∑ χ ∈ s, g χ := by
  classical
  induction h using Submodule.span_induction with
  | mem F h => exact h.elim fun χ' u => ⟨{χ'}, fun _ => F, by simpa using u, by simp⟩
  | zero => exact ⟨∅, 0, by simp, by simp⟩
  | smul z F _ h =>
    obtain ⟨s, f, p, rfl⟩ := h
    exact ⟨s, fun χ => z • f χ, fun χ u => by
      have := mulMemAlgebraMapMem (zGt_2 z) (p χ u)
      rw [zero_add, zero_add] at this
      exact this, Finset.smul_sum⟩
  | add F F' _ _ h h' =>
    obtain ⟨s, f, p, rfl⟩ := h
    obtain ⟨s', f', p', rfl⟩ := h'
    refine ⟨s ∪ s', fun χ => (if χ ∈ s then f χ else 0) + if χ ∈ s' then f' χ else 0, fun χ u => ?_, by
      simp [Finset.sum_add_distrib]⟩
    by_cases v : χ ∈ s <;> by_cases v' : χ ∈ s' <;> simp only [v, v', if_true, if_false, add_zero, zero_add]
    exacts [hXDist_2 (p χ v) (p' χ v'), p χ v, p' χ v', ((Finset.mem_union.1 u).elim v v').elim]
variable (D μ₀) in
def dEqAdd : Subalgebra ℂ (MatrixMvPolynomialCondition n ℂ → ℂ) where
  carrier := {F | ∃ f ∈ submoduleFrame_5 D μ₀ 0, ∀ μ B, IsFrame D μ₀ μ B → f B = F μ}
  mul_mem' := fun ⟨_, a, h⟩ ⟨_, a', h'⟩ => ⟨_, (mulIdentity_420 a a' :), fun μ B u => congrArg₂ (· * ·) (h μ B u) (h' μ B u)⟩
  add_mem' := fun ⟨_, a, h⟩ ⟨_, a', h'⟩ => ⟨_, add_mem a a', fun μ B u => congrArg₂ (· + ·) (h μ B u) (h' μ B u)⟩
  algebraMap_mem' := fun c => ⟨_, fMemSubmoduleFrame (zGt_2 c), fun _ _ _ => rfl⟩
theorem sumIdentitySubmodule (h : FrameAnalyticOnDetBijOnData D μ₀ k χ f) : FrameAnalyticOnDetBijOnData D.numberFieldEqOne μ₀ k χ f := ⟨h.1, h.2, h.3, h.4⟩
theorem fMembership_41 (h : F ∈ dEqAdd D μ₀) : F ∈ castGtDet D.numberFieldEqOne μ₀ := by
  obtain ⟨f, a, h⟩ := h
  obtain ⟨s, g, p, rfl⟩ := sumIdentity_531 a
  exact ⟨0, s, g, fun χ o => ⟨sumIdentitySubmodule (p χ o), fun _ _ x v => by
    rw [(Submodule.mem_bot _).1 v, dotProduct_zero, dotProduct_zero]⟩, fun μ B u => Eq.congr_left ((h μ B u).symm.trans (Finset.sum_apply _ _ _))⟩
theorem analyticAtGt_35 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ν : E → MatrixMvPolynomialCondition n ℂ} {L : E → FrameMatrix D μ₀} {v : E} (h : F ∈ dEqAdd D μ₀)
    (a : AnalyticAt ℂ L v) (e : ∀ᶠ w in 𝓝 v, IsFrame D μ₀ (ν w) (L w)) : AnalyticAt ℂ (fun w => F (ν w)) v := by
  obtain ⟨f, m, h⟩ := h
  obtain ⟨s, g, p, rfl⟩ := sumIdentity_531 m
  refine AnalyticAt.congr (f := fun w => ∑ χ ∈ s, g χ (L w)) (Finset.analyticAt_fun_sum s fun χ t => analyticWithinAt_univ.1 ?_)
    (e.mono fun w t => (Finset.sum_apply _ _ _).symm.trans (h _ _ t))
  exact (((p χ t).holo _ ⟨_, e.self_of_nhds⟩).comp (s := {w | IsFrame D μ₀ (ν w) (L w)}) a.analyticWithinAt
    fun w t => ⟨_, t⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds e)
variable (c : EncArrTopEncData D μ₀)
include c
theorem existsSumIdentityTwo (h : f ∈ submoduleFrame_5 D μ₀ 0) : ∃ F ∈ dEqAdd D μ₀, ∀ μ B, IsFrame D μ₀ μ B → f B = F μ := by
  choose! B₁ h₁ using c.ex
  have k : ∀ μ B, IsFrame D μ₀ μ B → f B = f (B₁ μ) := fun μ B u => by
    obtain ⟨s, g, p, rfl⟩ := sumIdentity_531 h
    obtain ⟨t, d, rfl⟩ := c.two μ _ _ (h₁ μ u.1) u
    rw [Finset.sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun χ v => (mul_one _).symm.trans ((p χ v).wt μ _ (h₁ μ u.1) t d)
  exact ⟨_, ⟨f, h, k⟩, k⟩
theorem matrixInProof_755 (u : ArithmeticActionCondition_2 D μ₀ b) (h : FrameAnalyticOnDetBijOnData D μ₀ k χ f) : FrameAnalyticOnDetBijOnData D μ₀ k χ (f ∘ SeparatingForms.valuationStrictBound (matrixInProof_12 b)) :=
  mk ⟨(indexIsForm h).holo.comp (fun B _ => (analyticAtGt_8 _ B).analyticWithinAt) fun _ => matrixMembership_17 u,
    fun B m g d => (congrArg (f · * _) (matrixMulAssocEq _)).trans ((indexIsForm h).wt _ (matrixMembership_17 u m) g d), fun s v B m =>
      (congrArg f (by rw [SeparatingForms.mulIdentity_18, SeparatingForms.mulIdentity_18, matrixIdentity_359 u v])).trans ((indexIsForm h).index s v _ (matrixMembership_17 u m))⟩ fun μ B m => by
    obtain ⟨C, N, g⟩ := h.matrixEqFinitePlace μ B m
    refine ⟨|C| * logHeightLeFinrank_2 b ^ N, N, fun a w => ?_⟩
    show ‖f (SeparatingForms.valuationStrictBound (matrixInProof_12 b) (SeparatingForms.valuationStrictBound (matrixInProof_12 a) B))‖ ≤ _
    rw [SeparatingForms.mulIdentity_18, ← matrixIdentity_185, mul_assoc, ← mul_pow, mul_comm (logHeightLeFinrank_2 b)]
    have p := zero_le_one.trans (oneBound_94 (a * b))
    exact (g _ (c.grp a b w u).1).trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ p (mulLeAdd_9 a b) N) (pow_nonneg p N) (abs_nonneg C))
theorem idealIdentityMembership_3 {Γ : Subgroup (memPts n)} (A : DimCondition D μ₀ Γ) {γ} (u : γ ∈ Γ) (h : F ∈ dEqAdd D μ₀) :
    (fun μ => F (idealIdentity ℂ γ *ᵥ μ)) ∈ dEqAdd D μ₀ := by
  obtain ⟨f, m, h⟩ := h
  have a : ArithmeticActionCondition_2 D μ₀ (idealIdentity ℝ γ⁻¹) := A.1 _ (inv_mem u)
  refine ⟨_, mulIdentityEq (LinearMap.funLeft ℂ ℂ (SeparatingForms.valuationStrictBound (matrixInProof_12 (idealIdentity ℝ γ⁻¹)))) (fun _ _ v => fMemSubmoduleFrame (matrixInProof_755 c a v)) m, fun μ B v => h (idealIdentity ℂ γ *ᵥ μ)
    (SeparatingForms.valuationStrictBound (matrixInProof_12 (idealIdentity ℝ γ⁻¹)) B) (matrixMulAssoc_2 (ofRealHomInProof a.2.1) (matrixNeZero_32 a) (idealIdentityIdentity_8 γ ▸ matrixMembership_23 (A.1 γ u) v.1) ?_)⟩
  rwa [idealIdentityIdentity_8, mulVec_mulVec, (idealIdentityIdentity (R := ℂ) γ).2, one_mulVec]
variable {σ : MvPolynomial (Fin n × Fin (complexDimension D μ₀)) ℂ} {q : ℕ}
omit c in
def idealSpan (σ : MvPolynomial (Fin n × Fin (complexDimension D μ₀)) ℂ) (B : FrameMatrix D μ₀) : ℂ := MvPolynomial.eval (fun p => B p.1 p.2) σ
theorem idealSpanIdentity_30 (d : ∀ μ B, IsFrame D μ₀ μ B → idealSpan σ B ≠ 0) {s} (u : s ∈ G D ℂ 2) {B} (m : IsFrame D μ₀ μ B) :
    idealSpan σ (SeparatingForms.valuationStrictBound (isUnitIffEval D s) B) = idealSpan σ B := by
  obtain ⟨p, e⟩ : ∃ p : Polynomial ℂ, ∀ t, p.eval t = idealSpan σ (SeparatingForms.valuationStrictBound (isUnitIffEval D (t • s)) B) :=
    ⟨σ.eval₂ Polynomial.C fun i => .C (B i.1 i.2) + .X * .C (SeparatingForms.valuationStrictBound (ad D.L ℂ s) B i.1 i.2), fun t => by
      rw [MvPolynomial.polynomial_eval_eval₂, show (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℂ from
        RingHom.ext fun _ => Polynomial.eval_C]
      refine congrArg (fun x => MvPolynomial.eval x σ) (funext fun i => ?_)
      simp [SeparatingForms.valuationStrictBound, isUnitIffEval, matrixMapSmulEq, transpose_add, Matrix.add_mul, mul_comm t]⟩
  have := Polynomial.eq_C_of_degree_le_zero (p := p) (not_lt.1 fun l => (exists_root l).elim fun t r =>
    d _ _ (c.negMemMulVecMulVec ((G D ℂ 2).smul_mem t u) m) ((e t).symm.trans r))
  have e1 := e 1
  have e0 := e 0
  rw [this, Polynomial.eval_C] at e1 e0
  rw [one_smul] at e1
  rw [← e1, e0, zero_smul, oneIdentity_76, SeparatingForms.nIdentity_2]
theorem idealSpanMemSubmoduleFrame (d1 : ∀ B g, idealSpan σ (lamBinEntropy B g) = g.det ^ q * idealSpan σ B) (d : ∀ μ B, IsFrame D μ₀ μ B → idealSpan σ B ≠ 0) (h : f ∈ submoduleFrame_5 D μ₀ k) :
    f ^ q * idealSpan σ ^ k ∈ submoduleFrame_5 D μ₀ 0 := by
  refine mulIdentityEq (LinearMap.mulRight ℂ (idealSpan σ ^ k)) (fun χ f h => fMemSubmoduleFrame (χ := χ) (mk ⟨h.holo.mul fun B _ => (AnalyticAt.pow ?_ k).analyticWithinAt,
    fun B m g z => ?_, fun s v B ⟨μ, m⟩ => ?_⟩ fun μ B m => (subInProof_6 D μ₀).mul_mem (h.matrixEqFinitePlace μ B m) (pow_mem (evalMemCard (R := subInProof_6 D μ₀)
      (a := fun a (p : Fin n × Fin (complexDimension D μ₀)) => SeparatingForms.valuationStrictBound (matrixInProof_12 a) B p.1 p.2) (fun i => ?_) σ) k))) (powMemSubmoduleFrame h q)
  · exact AnalyticAt.comp (g := fun x => MvPolynomial.eval x σ) (f := fun (B : FrameMatrix D μ₀) p => B p.1 p.2)
      (AnalyticOnNhd.eval_mvPolynomial σ _ (mem_univ _)) (AnalyticAt.pi fun i => analyticAtGtMatrix B i.1 i.2)
  · show f _ * idealSpan σ _ ^ k * _ = f B * idealSpan σ B ^ k
    rw [d1, ← (indexIsForm h).wt B m g z]; ring
  · show f _ * idealSpan σ _ ^ k = _ * (f B * idealSpan σ B ^ k)
    rw [idealSpanIdentity_30 c d v m, (indexIsForm h).index s v B ⟨μ, m⟩, mul_assoc]
  · have : (fun a : FlipCondition n ℝ => SeparatingForms.valuationStrictBound (matrixInProof_12 a) B i.1 i.2) = ∑ j, fun a : FlipCondition n ℝ => (a j i.1 : ℂ) * B j i.2 := funext fun a => by
      rw [Finset.sum_apply]; rfl
    refine this ▸ sum_mem fun j _ => (subInProof_6 D μ₀).mul_mem (x := fun a => (a j i.1 : ℂ)) (y := algebraMap ℂ _ (B j i.2))
      ⟨1, 1, fun a _ => ?_⟩ ((subInProof_6 D μ₀).algebraMap_mem _)
    simpa using powBoundInProof_65 a j i.1
open SubdomainZilberPink.DiffContDiffOnDifferentiableOnData (closedIffMvPolynomial)
variable {Γ Λ : Subgroup (memPts n)} {A W : Set (MatrixMvPolynomialCondition n ℂ)}
omit c in
theorem mulVecMulVecSMembership (a : DimCondition D μ₀ Γ) (h : SubmoduleMemPtsCondition D W) : SubmoduleMemPtsCondition D (rangeLeStar Γ W) := fun s u _ ⟨γ, v, p, w, e⟩ => ⟨γ, v, _, h s u p w, by
  rw [e, mulVec_mulVec, mulVec_mulVec, ← idealIdentityIdentity_8]
  exact congrArg (· *ᵥ p) (matrixIdentity_359 (a.1 γ v) (sMembership_4 u)).symm⟩
omit c in
theorem maxBound_6 (m : μ ∈ hermitianDomain D μ₀) {s} (u : s ∈ G D ℂ 2) : (1 + ad D.L ℂ s) *ᵥ μ = μ + s := by
  obtain ⟨J, v, t, a, b, c, (rfl : μ = matrixMvPolynomial_3 D J v t)⟩ := connectedComponentIn_subset _ _ m
  rw [addIdentity_529 c u, comapIdentityIdentity_26 a b c, comapIdentityIdentity_26 a b (add_mem u c)]
  abel
theorem maxLeRange (d1 : ∀ B g, idealSpan σ (lamBinEntropy B g) = g.det ^ q * idealSpan σ B)
    (d : ∀ μ B, IsFrame D μ₀ μ B → idealSpan σ B ≠ 0) {s : Finset (MatrixMvPolynomialCondition n ℚ)} {f : MatrixMvPolynomialCondition n ℚ → FrameMatrix D μ₀ → ℂ} (h : ∀ χ ∈ s, IsForm D μ₀ Γ k χ (f χ)) :
    ∃ ψ ∈ dEqAdd D μ₀, ∀ μ B, IsFrame D μ₀ μ B → ψ μ = (∑ χ ∈ s, f χ B) ^ q * idealSpan σ B ^ k :=
  (existsSumIdentityTwo c (idealSpanMemSubmoduleFrame c d1 d (sum_mem fun χ u => fMemSubmoduleFrame (indexBdd (h χ u))))).imp fun _ u =>
    ⟨u.1, fun μ B v => by rw [← u.2 μ B v, Pi.mul_apply, Pi.pow_apply, Pi.pow_apply, Finset.sum_apply]⟩
theorem gen (subInProof_11 : AddSubgroupMatrixCondition_2) (psImpl : ClosedFormsCondition) (h₀ : μ₀ ∈ pts D) {G : MonodromyFramework.MatrixMvPolynomialMatrixZeroLocus} {ν : MonodromyFramework.submoduleInProof_9 G → MatrixMvPolynomialCondition n ℂ} (k : ConeCondition D μ₀ Γ A (dEqAdd D μ₀) ν) (auImpl : SubfieldCountableCondition)
    (q0 : 0 < q) (d1 : ∀ B g, idealSpan σ (lamBinEntropy B g) = g.det ^ q * idealSpan σ B)
    (d : ∀ μ B, IsFrame D μ₀ μ B → idealSpan σ B ≠ 0) (ne : A.Nonempty) (us : SubmoduleMemPtsCondition D A) (a : DimCondition D μ₀ Λ) :
    SiegelModularVarieties.F.Subvariety (hermitianDomain D μ₀) (forms D μ₀ Λ) (OptimalSubvarieties.isGaloisLeFinrank (Eqv D Λ) A) := by
  obtain ⟨Λ', le, a', -⟩ := (auImpl n D μ₀ h₀).2.2 Λ Γ a k.ar
  have addBound_2 := up (fun _ u _ => idealIdentityMembership_3 c a u) a a' (le.trans inf_le_left) 
    (transitionMapImpl (fun _ u _ => idealIdentityMembership_3 c k.ar u) subInProof_11 psImpl h₀ k a' (le.trans inf_le_right))
  have z : ∀ Y, SiegelModularVarieties.F.ClosedImpl (hermitianDomain D μ₀) (forms D μ₀ Λ) Y → ¬ OptimalSubvarieties.isGaloisLeFinrank (Eqv D Λ) A ⊆ Y →
      ∃ ψ ∈ dEqAdd D μ₀, (∃ v ∈ G.X, ψ (ν v) ≠ 0) ∧ ∀ p ∈ Y, ψ p = 0 := fun Y y u => by
    obtain ⟨_, ⟨p, w, r⟩, u⟩ := not_subset.1 u
    obtain ⟨F, ⟨j, s, f, f1, pairIdentity⟩, f2, f3Impl⟩ := (closedIffMvPolynomial.1 y).2 p (k.im.2.2 w) fun i => u ((c.isGaloisLeFinrank a y).le ⟨p, i, r⟩)
    obtain ⟨ψ, p1, p2⟩ := maxLeRange c d1 d fun χ i => (f1 χ i).1
    replace p2 : ∀ μ ∈ hermitianDomain D μ₀, ψ μ = 0 ↔ F μ = 0 := fun μ m => by
      obtain ⟨B, b⟩ := c.ex μ m
      simp [p2 μ B b, pairIdentity μ B b, d μ B b, q0.ne']
    obtain ⟨v, i, rfl⟩ := k.im.2.1.ge w
    exact ⟨ψ, p1, ⟨v, i, mt (p2 _ (k.im.2.2 w)).1 f2⟩, fun p i => (p2 p ((closedIffMvPolynomial.1 y).1 i)).2 (f3Impl p i)⟩
  rw [eqvIdentity_2 us] at z ⊢
  refine ⟨(c.isIntegralInProof_9 a _).2 ⟨((psImpl n D.numberFieldEqOne μ₀ h₀ Λ a).1 _).2 ⟨closedIffMvPolynomial.2 ⟨fun _ ⟨γ, u, p, w, e⟩ => e ▸ idealIdentityMembership a u (k.im.2.2 w), fun q m y =>
    (addBound_2 q m y).imp fun F u => ⟨fMembership_41 u.1, u.2⟩⟩, (eqvIdentity_2 submoduleSpanLe_2).trans subsetAntisymmEq⟩, (eqvIdentity_2 (mulVecMulVecSMembership a us)).trans subsetAntisymmEq⟩, ne.mono wInclusion_2,
      fun Y Z y y' u => by_contra fun t => ?_⟩
  obtain ⟨ψ, p1, p2, p3Impl⟩ := z Y y fun i => t (.inl i)
  obtain ⟨ψ', p1', p2', hMvPolynomialIdentity_43⟩ := z Z y' fun i => t (.inr i)
  obtain ⟨v, i, j⟩ := starIdentity G.op k.im.1.isPreconnected (k.analyticAtGtPolynomial ψ p1) (k.analyticAtGtPolynomial ψ' p1') p2 p2'
  exact j (mul_eq_zero.2 ((u (wInclusion_2 (k.im.2.1.le ⟨v, i, rfl⟩))).imp (p3Impl _) (hMvPolynomialIdentity_43 _)))
end MixedShimura.Sc
