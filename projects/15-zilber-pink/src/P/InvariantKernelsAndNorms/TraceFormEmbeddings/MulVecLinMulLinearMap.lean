import P.InvariantKernelsAndNorms.TraceFormEmbeddings.SmulEqZeroOfRightLieSmul

set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.subInProof_13
open Matrix PureShimura.L PureShimura.InvariantKernel PureShimura.InvariantKernel.A PureShimura.InvariantKernel.U PureShimura.FixedLocusForms.Bc Submodule
open GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory (subalgebraMatrix memConnectedComponentInMemMem mvPolynomialIffMatrix derivationRatFunc_2)
open W (TrdegOverCondition_2 matrixInProof_6 aevalIff_2 IsStarProjectionCondition PrimeMatrixCondition DenMatrixCondition matrixInProof_7 SecNilIsNilpotentSecData submoduleAddSubmonoid subgroupRingAut subgroupInProof_4 submoduleResidueField)
open N.A (matrixInProof_56 AddSubgroupIsOpenDifferentiableOn matrixIdentity_39)
open N.endInProof (mvPolynomialIff matrixGtEval idealIdentity_4)
open NormedSpace (exp)
open scoped N.endInProof
section
variable {D₀ D H : Dt} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {N X : ℕ} {ω A B : FlipCondition D.n ℚ} {A₀ B₀ : FlipCondition D₀.n ℚ}
theorem mvPolynomialInProof_5 {R : Type} [CommRing R] {a b : ℕ} {A B : Matrix (Fin a) (Fin b) R} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.ext fun i j => by simpa using congrFun (h (Pi.single j 1)) i
theorem finrankLeMinpoly {a b : ℕ} {A : Matrix (Fin a) (Fin b) ℚ} : A.rank = b ↔ Function.Injective A.mulVec := by
  have := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at this
  exact ⟨fun h => (LinearMap.ker_eq_bot (f := A.mulVecLin)).1 (finrank_eq_zero.1 (by unfold rank at h; omega)), fun h => by
    rwa [(LinearMap.ker_eq_bot (f := A.mulVecLin)).2 h, finrank_bot] at this⟩
theorem overEqLift {R : Type} [CommRing R] {a b c : ℕ} {φ : Matrix (Fin a) (Fin b) R} (h : Function.Injective φ.mulVec)
    {A B : Matrix (Fin b) (Fin c) R} (e : φ * A = φ * B) : A = B := mvPolynomialInProof_5 fun v => h (by rw [mulVec_mulVec, e, mulVec_mulVec])
theorem aevalNeElim {n : ℕ} {V : Submodule ℝ (MatrixMvPolynomialCondition n ℝ)} {A : FlipCondition n ℝ} {x : MatrixMvPolynomialCondition n ℝ} (h : ∀ t : ℝ, exp (t • A) *ᵥ x - x ∈ V) : A *ᵥ x ∈ V :=
  (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff V _).1 fun l hl => (derivationRatFunc_2 A x l).unique
    ((hasDerivAt_const 0 (l x)).congr_of_eventuallyEq (.of_forall fun t => sub_eq_zero.1 ((map_sub l _ _).symm.trans
      ((mem_dualAnnihilator l).1 hl _ (h t)))))
theorem topIdentity_41 (s : IsStarProjectionCondition D) : D.aevalEqPolynomial ⊤ = ⊤ := (s.2 (D.aevalEqPolynomial ⊤) fun x y _ => subset_span ⟨x, trivial, y, trivial, rfl⟩).resolve_left fun e =>
  s.1 (xEqZero_2 D.mem (mvPolynomialInProof_5 fun z => (submoduleEqZero_5 e _ yMemSubmodule z yMemSubmodule).trans (zero_mulVec z).symm))
theorem totalDegreeEqAeval (s : IsStarProjectionCondition D) {K : CoeffConstantZeroCondition D.n} (h : ∀ y ∈ D.X, ∀ y' ∈ D.X, y - y' ∈ submoduleInProof_2 K) (v : MatrixMvPolynomialCondition D.n ℚ) : v ∈ K := by
  have a : ∀ Z, ∀ v ∈ GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.mvPolynomialIdentity_8 D, ad D.L ℝ Z *ᵥ v ∈ submoduleInProof_2 K := fun Z => (span_le (p := (submoduleInProof_2 K).comap (ad D.L ℝ Z).mulVecLin)).2
    fun y m => aevalNeElim fun t => h _ (by rw [← matrixMapSmulEq]; exact expMembership _ m) y m
  have J := (s.2 (span ℚ {u | ∃ φ : ℝ →ₗ[ℚ] ℚ, ∃ v ∈ GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.mvPolynomialIdentity_8 D, φ ∘ v = u}) fun x y m => (span_le (p := comap (ad D.L ℚ x).mulVecLin
      (span ℚ {u | ∃ φ : ℝ →ₗ[ℚ] ℚ, ∃ v ∈ GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.mvPolynomialIdentity_8 D, φ ∘ v = u}))).2 (by
    rintro _ ⟨φ, v, m, rfl⟩
    exact subset_span ⟨φ, _, GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.idealIdentity_3 (isAdicCompleteIdeal x) m, by rw [matrixIdentity_12, matrixIdentity_24]; rfl⟩) m).resolve_left fun e => s.1 (funext fun i =>
      (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => congrFun (e.le (subset_span ⟨φ, _, subset_span memConnectedComponentInMemMem, rfl⟩)) i)
  refine span_le.2 ?_ ((topIdentity_41 s).ge (mem_top (x := v)))
  rintro _ ⟨x, -, u, -, rfl⟩
  refine (span_le (p := K.comap (ad D.L ℚ x).mulVecLin)).2 ?_ (J.ge (mem_top (x := u)))
  rintro _ ⟨φ, v, m, rfl⟩
  exact (matrixIdentity_24 φ _ v ▸ toRMemSubmodule.1 (matrixIdentity_12 (L := D.L) x ▸ a _ v m) φ :)
theorem xEqZero_4 (s : IsStarProjectionCondition D₀) (h : ∀ z, ∃ B : FlipCondition D.n ℚ, ι * ad D₀.L ℚ z = B * ι) {v} (d : v ≠ 0) (e : ι *ᵥ v = 0) : ι = 0 :=
  mvPolynomialInProof_5 fun u => ((s.2 (LinearMap.ker ι.mulVecLin) fun x y m => show ι *ᵥ _ = 0 by
    obtain ⟨B, q⟩ := h x
    rw [mulVec_mulVec, q, ← mulVec_mulVec, show ι *ᵥ y = 0 from m, mulVec_zero]).resolve_left (fun z => d (z.le e))).ge trivial |>.trans
      (zero_mulVec u).symm
theorem injectiveMulVec_3 (s : IsStarProjectionCondition D) (w : ω ∈ TrdegOverCondition_2 D) (d : ω ≠ 0) : Function.Injective ω.mulVec :=
  (injective_iff_map_eq_zero ω.mulVecLin).2 fun _ e => by_contra fun z => d (xEqZero_4 s (fun z => ⟨_, w z⟩) z e)
def sublatticeSub (D : Dt) : Subalgebra ℚ (FlipCondition D.n ℚ) := Subalgebra.centralizer ℚ (Set.range (ad D.L ℚ))
theorem integralBound : ω ∈ sublatticeSub D ↔ ω ∈ TrdegOverCondition_2 D := Set.forall_mem_range.trans (forall_congr' fun _ => eq_comm)
theorem coeffMemW (a : A ∈ TrdegOverCondition_2 D) (b : B ∈ TrdegOverCondition_2 D) : A * B ∈ TrdegOverCondition_2 D := integralBound.1 (mul_mem (integralBound.2 a) (integralBound.2 b))
theorem computableGtSub (a : A ∈ TrdegOverCondition_2 D) (b : B ∈ TrdegOverCondition_2 D) : A - B ∈ TrdegOverCondition_2 D := integralBound.1 (sub_mem (integralBound.2 a) (integralBound.2 b))
theorem coneImpl : 1 ∈ TrdegOverCondition_2 D := integralBound.1 (one_mem _)
theorem continuousLinearMapProj {V : CoeffConstantZeroCondition D.n} (h : ∀ w ∈ V, (∀ x ∈ V, w ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ x = 0) → w = 0) : ∃ π : FlipCondition D.n ℚ, (∀ z, π *ᵥ z ∈ V) ∧
    (∀ z ∈ V, π *ᵥ z = z) ∧ ∀ A A' : FlipCondition D.n ℚ, Aᵀ * isKillingDistinct D.L ℚ = isKillingDistinct D.L ℚ * A' → (∀ z ∈ V, A *ᵥ z ∈ V ∧ A' *ᵥ z ∈ V) → A * π = π * A := by
  choose b b1Impl b2Impl using fun i => subEqZero_6 V h (Pi.single i 1)
  have p : ∀ z, (of b)ᵀ *ᵥ z ∈ V ∧ ∀ x ∈ V, (z - (of b)ᵀ *ᵥ z) ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ x = 0 := fun z => by
    rw [mulVec_transpose, vecMul_eq_sum]
    refine ⟨sum_mem fun i _ => smul_mem _ _ (b1Impl i), fun x m => ?_⟩
    nth_rw 1 [pi_eq_sum_univ' z]
    rw [← Finset.sum_sub_distrib, sum_dotProduct]
    exact Finset.sum_eq_zero fun i _ => by rw [← smul_sub, smul_dotProduct]; exact smul_eq_zero_of_right _ (b2Impl i x m)
  refine ⟨_, fun z => (p z).1, fun z m => (sub_eq_zero.1 (h _ (sub_mem m (p z).1) (p z).2)).symm, fun A A' a c => mvPolynomialInProof_5 fun z =>
    sub_eq_zero.1 (h _ (by simp only [← mulVec_mulVec]; exact sub_mem (c _ (p z).1).1 (p _).1) fun x m => ?_)⟩
  have := (p z).2 _ (c x m).2
  rw [mulVec_mulVec, ← a, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_sub] at this
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← sub_sub_sub_cancel_left _ _ (A *ᵥ z), sub_dotProduct, this, (p _).2 x m, sub_self]
theorem aevalNeIdeal (s : IsStarProjectionCondition D) : ∃ (x : MatrixMvPolynomialCondition D.n ℚ) (π : FlipCondition D.n ℚ), x ≠ 0 ∧ (∀ ω ∈ TrdegOverCondition_2 D, ω * π = π * ω) ∧ π *ᵥ x = x ∧
    ∀ z, ∃ ω ∈ TrdegOverCondition_2 D, ω *ᵥ x = π *ᵥ z := by
  obtain ⟨x, d⟩ : ∃ x, x ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ x ≠ 0 := by
    by_contra! c
    exact detNeZero (R := ℚ) D.mem ((congrArg det (mvPolynomialIdentity_4 (B := 0) fun u v => by
      have := c (u + v)
      simp only [mulVec_add, add_dotProduct, dotProduct_add, c, traceIdentityTraceMulCommEq v u, zero_mulVec, dotProduct_zero] at this ⊢
      linarith)).trans (have : Nonempty (Fin D.n) := ⟨⟨0, valuationIdentity_7 s⟩⟩; det_zero))
  obtain ⟨π, p1, p2, p3Impl⟩ := continuousLinearMapProj (V := (sublatticeSub D).toSubmodule.map (toLin'.toLinearMap.flip x)) (by
    rintro _ ⟨ω, w, rfl⟩ h
    by_contra z
    obtain ⟨u, rfl⟩ := mulVec_injective_iff_isUnit.1 (injectiveMulVec_3 s (integralBound.1 w) fun e => z (by rw [e, map_zero]))
    have := h _ ⟨u⁻¹.1, integralBound.2 fun z => Commute.units_inv_left (integralBound.1 w z), rfl⟩
    change (u.1 *ᵥ x) ⬝ᵥ _ *ᵥ _ *ᵥ x = 0 at this
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, (Bc.ofRealIdentity_6 (integralBound.1 w)).isKillingDistinct, mulVec_mulVec, mul_assoc, u.mul_inv, mul_one] at this
    exact d this)
  exact ⟨x, π, fun e => d (by simp [e]), fun ω w => p3Impl ω ω (Bc.ofRealIdentity_6 w).isKillingDistinct (by
    rintro _ ⟨ω', w', rfl⟩; exact and_self_iff.2 ⟨_, (sublatticeSub D).mul_mem (integralBound.2 w) w', (mulVec_mulVec x ω ω').symm⟩), p2 x ⟨1, (sublatticeSub D).one_mem, one_mulVec x⟩,
    fun z => (p1 z).imp fun _ a => ⟨integralBound.1 a.1, a.2⟩⟩
theorem vMemW {P : FlipCondition D.n ℝ → Prop} (o : P 1) (s : ∀ g x, P g → P (g * exp (ad D.L ℝ x))) : ∀ g ∈ subgroupInProof_4 D, P g := fun g m =>
  isPreconnected_connectedComponentIn.induction₂' (fun a b => P a → P b) (fun a p => by
    have i := nonsing_inv_mul a (connectedComponentInSubsetIsClosed p).1.1
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (((continuous_const.matrix_mul continuous_id).tendsto' a 1 i).eventually
      (isOpenMemTarget (D := D) Filter.univ_mem))] with b q r
    obtain ⟨x, -, e⟩ := r (connectedComponentInSubsetIsClosed (mulMemSubgroup (subgroupMembership p) q)).1
    obtain rfl : b = a * exp (ad D.L ℝ x) := by rw [e, id, ← mul_assoc, mul_eq_one_comm.1 i, one_mul]
    exact ⟨s a x, fun k => by simpa only [mul_assoc, matrixMapNegEq, expEqOne_4, mul_one] using s _ (-x) k⟩) (fun _ _ _ _ _ _ u v => v ∘ u) oneMemSubgroup m o
theorem injectiveMatrix_3 {a b : ℕ} : Function.Injective (matrixInProof_4 : Matrix (Fin a) (Fin b) ℚ → _) := map_injective Rat.cast_injective
theorem mulIdentity_531 {g P : FlipCondition D.n ℝ} (m : g ∈ subgroupInProof_4 D) (p : subalgebraMatrix D P) : P * g = g * P :=
  vMemW (P := (Commute P ·)) (.one_right _) (fun _ x k => k.mul_right (Commute.exp_right (p x).symm)) g m
theorem aIdentity_21 (m : matrixInProof_6 A ∈ subgroupInProof_4 D) : ∀ ω ∈ TrdegOverCondition_2 D, ω * A = A * ω := fun _ w => injectiveMatrix_3 (by rw [mulIdentity_4, mulIdentity_4]; exact mulIdentity_531 m (submoduleFgSpanIffFgSpanFinset w))
variable (ι A₀ A) in
def submoduleZModEqCol : Prop := A * ι = ι * A₀ ∧ ∀ ω ∈ TrdegOverCondition_2 D, ω * A = A * ω
theorem submoduleZModEqCol.ackMembership : submoduleZModEqCol ι 1 1 := ⟨by simp, by simp⟩
theorem submoduleZModEqCol.mul (a : submoduleZModEqCol ι A A₀) (b : submoduleZModEqCol ι B B₀) : submoduleZModEqCol ι (A * B) (A₀ * B₀) :=
  ⟨by rw [Matrix.mul_assoc, b.1, ← Matrix.mul_assoc, a.1, Matrix.mul_assoc], fun ω w => Commute.mul_right (a.2 ω w) (b.2 ω w)⟩
theorem submoduleZModEqCol.add (a : submoduleZModEqCol ι A A₀) (b : submoduleZModEqCol ι B B₀) : submoduleZModEqCol ι (A + B) (A₀ + B₀) :=
  ⟨by rw [Matrix.add_mul, a.1, b.1, Matrix.mul_add], fun ω w => Commute.add_right (a.2 ω w) (b.2 ω w)⟩
theorem submoduleZModEqCol.intermediateFieldGt (a : submoduleZModEqCol ι A A₀) (b : submoduleZModEqCol ι B B₀) : submoduleZModEqCol ι (A - B) (A₀ - B₀) :=
  ⟨by rw [Matrix.sub_mul, a.1, b.1, Matrix.mul_sub], fun ω w => Commute.sub_right (a.2 ω w) (b.2 ω w)⟩
theorem submoduleZModEqCol.smul (a : submoduleZModEqCol ι A A₀) (c : ℚ) : submoduleZModEqCol ι (c • A) (c • A₀) :=
  ⟨by rw [Matrix.smul_mul, a.1, Matrix.mul_smul], fun ω w => Commute.smul_right (a.2 ω w) c⟩
theorem submoduleZModEqCol.valuationStrictBound (a : submoduleZModEqCol ι A A₀) (w : ω ∈ TrdegOverCondition_2 D) (x) : A *ᵥ ω *ᵥ ι *ᵥ x = ω *ᵥ ι *ᵥ A₀ *ᵥ x := by
  simp only [mulVec_mulVec, ← a.1, ← Matrix.mul_assoc, a.2 ω w]
variable (b : PrimeMatrixCondition D₀ D ι N X)
include b
theorem submoduleZModEqCol.ad (x) : submoduleZModEqCol ι (ad D.L ℚ (ι *ᵥ x)) (ad D₀.L ℚ x) := ⟨(b.2.2.1 x).symm, fun _ w => w _⟩
theorem submoduleZModEqCol.eq (a : submoduleZModEqCol ι A A₀) (c : submoduleZModEqCol ι B B₀) (e : A₀ = B₀) : A = B := toPIdentity b a.2 c.2 (by rw [a.1, c.1, e])
theorem submoduleZModEqCol.mvPolynomialNeAeval (s₀ : IsStarProjectionCondition D₀) (a : submoduleZModEqCol ι A A₀) : ∀ ω ∈ TrdegOverCondition_2 D₀, ω * A₀ = A₀ * ω := fun _ w => let ⟨ω, w, e⟩ := mulIdentity_102 s₀ b w
  overEqLift (finrankLeMinpoly.1 b.2.1) (by rw [← Matrix.mul_assoc, e, Matrix.mul_assoc, ← a.1, ← Matrix.mul_assoc, a.2 ω w, Matrix.mul_assoc, ← e,
    ← Matrix.mul_assoc,          a.1, Matrix.mul_assoc])
theorem submoduleZModEqCol.starRingEndEqNorm {C A' B' C' : FlipCondition D.n ℚ} {C₀ A₀' h0H1_2 C₀' : FlipCondition D₀.n ℚ} (a : submoduleZModEqCol ι A A₀) (c : submoduleZModEqCol ι B B₀) (d : submoduleZModEqCol ι C C₀) (a' : submoduleZModEqCol ι A' A₀')
    (c' : submoduleZModEqCol ι B' h0H1_2) (d' : submoduleZModEqCol ι C' C₀') (h : ∀ x, A₀ * PureShimura.ad D₀.L ℚ (B₀ *ᵥ x) * C₀ = A₀' * PureShimura.ad D₀.L ℚ (h0H1_2 *ᵥ x) * C₀') (x) :
    A * PureShimura.ad D.L ℚ (B *ᵥ x) * C = A' * PureShimura.ad D.L ℚ (B' *ᵥ x) * C' := gen b (P := LinearMap.eqLocus
      (LinearMap.mulRight ℚ C ∘ₗ LinearMap.mulLeft ℚ A ∘ₗ matrixInProof_14 D.L ℚ ∘ₗ B.mulVecLin)
      (LinearMap.mulRight ℚ C' ∘ₗ LinearMap.mulLeft ℚ A' ∘ₗ matrixInProof_14 D.L ℚ ∘ₗ B'.mulVecLin)) (fun ω w x => by
    change A * PureShimura.ad D.L ℚ (B *ᵥ _) * C = A' * PureShimura.ad D.L ℚ (B' *ᵥ _) * C'
    rw [c.valuationStrictBound w, c'.valuationStrictBound w, (Bc.ofRealIdentity_6 w).ad, (Bc.ofRealIdentity_6 w).ad, ← mul_assoc, ← mul_assoc, ← a.2 ω w, ← a'.2 ω w, mul_assoc ω, mul_assoc ω, mul_assoc ω,
      mul_assoc ω, submoduleZModEqCol.eq b ((a.mul (.ad b _)).mul d) ((a'.mul (.ad b _)).mul d') (h x)]) x
theorem traceDivisibility (s₀ : IsStarProjectionCondition D₀) (s : IsStarProjectionCondition D) (a : submoduleZModEqCol ι A A₀) (h : ∀ ω ∈ TrdegOverCondition_2 D₀, (ω * A₀).trace = 0) (w : ω ∈ TrdegOverCondition_2 D) : (ω * A).trace = 0 := by
  obtain ⟨r, e, t, p, e1, -, S, -⟩ := cardIdentity s₀ s b
  have tr : ∀ {k} (A : FlipCondition k ℚ), (matrixInProof_4 A).trace = A.trace := fun A => by simp [matrixInProof_4, trace]
  rw [← Rat.cast_eq_zero (α := ℝ), ← tr, mulIdentity_4, ← mul_one (matrixInProof_4 ω), ← e1, Finset.mul_sum, Finset.sum_mul, trace_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨c, q⟩ := (p i).2.2.2 _ (submoduleFgSpanIffFgSpanFinset w)
  rw [q, smul_mul_assoc, trace_smul, ← (S i).psImpl, Matrix.mul_assoc, mulIdentity_375 (p i) (S i) (t₀ := matrixInProof_4 A₀) (by rw [← mulIdentity_4, a.1, mulIdentity_4])
    (fun _ => commuteSpanInsert a.2) (fun _ => commuteSpanInsert (a.mvPolynomialNeAeval b s₀)), ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
  exact smul_eq_zero_of_right _ ((span_le (p := LinearMap.ker (traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulRight ℝ (matrixInProof_4 A₀)))).2 (by
    rintro _ ⟨ω, w, rfl⟩
    exact (congrArg trace (mulIdentity_4 ω A₀).symm).trans ((tr _).trans (Rat.cast_eq_zero.2 (h ω w)))) (submoduleMembership_26 (S i).pm.1))
theorem traceEqZero_11 (s₀ : IsStarProjectionCondition D₀) (s : IsStarProjectionCondition D) {C : FlipCondition D.n ℚ} {C₀ : FlipCondition D₀.n ℚ} (a : submoduleZModEqCol ι A A₀) (c : submoduleZModEqCol ι B B₀) (d : submoduleZModEqCol ι C C₀)
    (h : ∀ x y, (A₀ * ad D₀.L ℚ (B₀ *ᵥ x) * ad D₀.L ℚ (C₀ *ᵥ y)).trace = 0) (x y) :
    (A * ad D.L ℚ (B *ᵥ x) * ad D.L ℚ (C *ᵥ y)).trace = 0 := spanMembership_3 (V := ⊥) (((LinearMap.mul ℚ _).compl₁₂
      (LinearMap.mulLeft ℚ A ∘ₗ matrixInProof_14 D.L ℚ ∘ₗ B.mulVecLin) (matrixInProof_14 D.L ℚ ∘ₗ C.mulVecLin)).compr₂ (traceLinearMap _ ℚ ℚ)) (by
    rintro _ ⟨ω, x, w, rfl⟩ _ ⟨ω', y, w', rfl⟩
    change (A * ad D.L ℚ (B *ᵥ _) * ad D.L ℚ (C *ᵥ _)).trace = 0
    have k := a.mul (submoduleZModEqCol.ad b (B₀ *ᵥ x))
    rw [c.valuationStrictBound w, d.valuationStrictBound w', (Bc.ofRealIdentity_6 w).ad, (Bc.ofRealIdentity_6 w').ad, ← mul_assoc A, ← a.2 ω w, mul_assoc ω, mul_assoc ω, ← mul_assoc _ ω', ← k.2 ω' w',
      mul_assoc ω', ← mul_assoc ω]
    exact traceDivisibility b s₀ s (k.mul (.ad b _)) (fun ω w => by
      rw [← mul_assoc, ← mul_assoc, a.mvPolynomialNeAeval b s₀ ω w, mul_assoc A₀, ← (Bc.ofRealIdentity_6 w).ad, mulVec_mulVec, c.mvPolynomialNeAeval b s₀ ω w, ← mulVec_mulVec, h])
      (coeffMemW w w')) x (b.2.2.2.2.2 trivial) y (b.2.2.2.2.2 trivial)
end
variable {D H : Dt} {l : FlipCondition D.n ℚ} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {ψ : Matrix (Fin H.n) (Fin D.n) ℚ} {c : MatrixMvPolynomialCondition D.n ℝ} {q : ℚ}
  {y : MatrixMvPolynomialCondition H.n ℝ} {n W : ℕ}
theorem matrixIdentity_93 {a b : ℕ} (q : ℚ) (A : Matrix (Fin a) (Fin b) ℚ) : matrixInProof_4 (q • A) = (q : ℝ) • matrixInProof_4 A := Matrix.ext fun _ _ => Rat.cast_mul _ _
theorem matrixIdentity_101 {a b : ℕ} (A B : Matrix (Fin a) (Fin b) ℚ) : matrixInProof_4 (A + B) = matrixInProof_4 A + matrixInProof_4 B := Matrix.ext fun _ _ => Rat.cast_add _ _
theorem matrixIdentity_296 (D : Dt) : matrixInProof_4 (isKillingDistinct D.L ℚ) = isKillingDistinct D.L ℝ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem aEqB_100 {R : Type} [Field R] [CharZero R] {m : ℕ} {q : R} (d : q ≠ 0) {A B : Matrix (Fin H.n) (Fin m) R}
    (e : q • isKillingDistinct H.L R * A = q • isKillingDistinct H.L R * B) : A = B := overEqLift (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2
      (by rw [det_smul]; exact (mul_ne_zero (pow_ne_zero _ d) (detNeZero H.mem)).isUnit))) e
theorem countableLeIntermediateField {R : Type} [Field R] [CharZero R] {q : R} (d : q ≠ 0) {φ : Matrix (Fin D.n) (Fin H.n) R} {ψ : Matrix (Fin H.n) (Fin D.n) R}
    (p : q • isKillingDistinct H.L R * ψ = φᵀ * isKillingDistinct D.L R) {A A' : FlipCondition D.n R} {B B' : FlipCondition H.n R} (a : A'ᵀ * isKillingDistinct D.L R = isKillingDistinct D.L R * A)
    (b : B'ᵀ * isKillingDistinct H.L R = isKillingDistinct H.L R * B) (e : A' * φ = φ * B') : ψ * A = B * ψ := aEqB_100 d (by
  rw [← Matrix.mul_assoc, p, Matrix.mul_assoc, ← a, ← Matrix.mul_assoc, ← transpose_mul, e, transpose_mul, Matrix.mul_assoc, ← p,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_smul_comm, b, smul_mul_assoc])
theorem expIdentity_59 {a b : ℕ} {α : Matrix (Fin a) (Fin b) ℝ} {A : FlipCondition b ℝ} {A' : FlipCondition a ℝ} (h : α * A = A' * α) (y) :
    α *ᵥ exp A *ᵥ y = exp A' *ᵥ α *ᵥ y := sub_left_injective (b := α *ᵥ y) ((mulVec_sub _ _ _).symm.trans (AdelicGaloisAction.hMulEqZero_9.expIdentity_6 (V := ⊤)
  (fun _ _ => trivial) trivial (fun v _ => by rw [mulVec_mulVec, h, mulVec_mulVec]) (by rw [mulVec_mulVec, h, mulVec_mulVec])))
theorem vMemSubmodule_3 {v : MatrixMvPolynomialCondition D.n ℝ} (h : matrixInProof_4 l *ᵥ v = v) : v ∈ submoduleInProof_2 (LinearMap.eqLocus l.mulVecLin .id) :=
  toRMemSubmodule.2 fun f => (matrixIdentity_24 f l v).symm.trans (congrArg _ h)
theorem submoduleIffMatrix_2 {v : MatrixMvPolynomialCondition D.n ℝ} : v ∈ submoduleInProof_2 (LinearMap.range φ.mulVecLin) ↔ ∃ u, matrixInProof_4 φ *ᵥ u = v := by
  rw [LinearMap.range_eq_map, submoduleIdentity_3]; exact ⟨fun ⟨u, _, e⟩ => ⟨u, e⟩, fun ⟨u, e⟩ => ⟨u, yMemSubmodule, e⟩⟩
theorem matrixIdentity_386 (h : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) (x) : matrixInProof_4 φ * ad H.L ℝ x = ad D.L ℝ (matrixInProof_4 φ *ᵥ x) * matrixInProof_4 φ :=
  (submoduleIff (W := LinearMap.eqLocus (mulLinearMap ℝ (matrixInProof_4 φ) ∘ₗ matrixInProof_14 H.L ℝ) ((mulLinearMap ℝ).flip (matrixInProof_4 φ) ∘ₗ matrixInProof_14 D.L ℝ ∘ₗ (matrixInProof_4 φ).mulVecLin))).2
    (fun x _ => show matrixInProof_4 φ * ad H.L ℝ _ = ad D.L ℝ (matrixInProof_4 φ *ᵥ _) * matrixInProof_4 φ by rw [matrixIdentity_8, matrixIdentity_12, matrixIdentity_12, ← mulIdentity_4, ← mulIdentity_4, h]) yMemSubmodule
variable (D H l φ ψ c q) in
structure MulNeZeroMapMulCondition : Prop where
  S : MatrixRankEvalDistinctSpanData D l H φ c
  i : D.subsemiringDep D l
  q0 : 0 < q
  k : φᵀ * isKillingDistinct D.L ℚ * φ = q • isKillingDistinct H.L ℚ
  p : q • isKillingDistinct H.L ℚ * ψ = φᵀ * isKillingDistinct D.L ℚ
namespace MulNeZeroMapMulCondition
variable (Y : MulNeZeroMapMulCondition D H l φ ψ c q)
include Y
theorem pairEqBase : ψ * φ = 1 := aEqB_100 Y.q0.ne' (by rw [← Matrix.mul_assoc, Y.p, Y.k, mul_one])
theorem residueIffSub (u) : matrixInProof_4 ψ *ᵥ matrixInProof_4 φ *ᵥ u = u := by rw [mulVec_mulVec, ← mulIdentity_4, Y.pairEqBase, matrixEqOne, one_mulVec]
theorem traceEqQ_2 : (q : ℝ) ≠ 0 := Rat.cast_ne_zero.2 Y.q0.ne'
theorem residueEqZero : (q : ℝ) • isKillingDistinct H.L ℝ * matrixInProof_4 ψ = (matrixInProof_4 φ)ᵀ * isKillingDistinct D.L ℝ := by rw [← matrixIdentity_296, ← matrixIdentity_296, ← matrixIdentity_93, ← mulIdentity_4, Y.p, mulIdentity_4]; rfl
theorem kkImpl (u v) : mvPolynomialIff D (matrixInProof_4 φ *ᵥ u) v = q * mvPolynomialIff H u (matrixInProof_4 ψ *ᵥ v) := by
  change (matrixInProof_4 φ *ᵥ u) ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ v = q * (u ⬝ᵥ isKillingDistinct H.L ℝ *ᵥ matrixInProof_4 ψ *ᵥ v)
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, ← Y.residueEqZero, ← mulVec_mulVec, smul_mulVec, dotProduct_smul, smul_eq_mul]
theorem evalIdentity_40 (u v) : matrixInProof_4 φ *ᵥ ⁅u, v⁆ = ⁅matrixInProof_4 φ *ᵥ u, matrixInProof_4 φ *ᵥ v⁆ :=
  (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ v) (matrixIdentity_386 (fun x => (Y.S.hom.2.2 x).1) u)).trans (mulVec_mulVec _ _ _).symm)
theorem fderivEqZero (u) : ⁅c, matrixInProof_4 φ *ᵥ u⁆ = 0 := (submoduleIff (W := LinearMap.ker (N.A.ad c ∘ₗ (matrixInProof_4 φ).mulVecLin))).2
  (fun x _ => (congrArg (⁅c, ·⁆) (matrixIdentity_8 φ x)).trans (Y.S.hom.2.2 x).2) yMemSubmodule
theorem zModIff (m : y ∈ H.X) : matrixInProof_4 φ *ᵥ y + c ∈ D.X ∧ matrixInProof_4 l *ᵥ (matrixInProof_4 φ *ᵥ y + c) = matrixInProof_4 φ *ᵥ y + c := Y.S.evalDistinct.le ⟨y, m, rfl⟩
theorem surjectiveMulVec {x} (m : x ∈ D.X) (e : matrixInProof_4 l *ᵥ x = x) : ∃ y ∈ H.X, matrixInProof_4 φ *ᵥ y + c = x := Y.S.evalDistinct.ge ⟨m, e⟩
theorem all {A : FlipCondition D.n ℚ} {K : CoeffConstantZeroCondition D.n} (h : ∀ x ∈ subgroupRingAut D (matrixInProof_6 l), ∀ x' ∈ subgroupRingAut D (matrixInProof_6 l), matrixInProof_4 A *ᵥ x - matrixInProof_4 A *ᵥ x' ∈ submoduleInProof_2 K) (u) : A *ᵥ φ *ᵥ u ∈ K :=
  totalDegreeEqAeval Y.S.hom.1 (K := (K.comap A.mulVecLin).comap φ.mulVecLin) (fun y m y' m' => submoduleIffMatrix.2 (submoduleIffMatrix.2 (by
    rw [mulVec_sub, ← add_sub_add_right_eq_sub _ _ c, mulVec_sub]; exact h _ (Y.zModIff m) _ (Y.zModIff m')))) u
theorem pairEqInt : l * φ = φ := mvPolynomialInProof_5 fun u => by
  simpa using Y.all (A := 1) (fun x m x' m' => vMemSubmodule_3 (by rw [matrixEqOne, one_mulVec, one_mulVec, mulVec_sub]; exact congrArg₂ _ m.2 m'.2)) u
theorem rangeInclusionGen (u) : matrixInProof_4 l *ᵥ matrixInProof_4 φ *ᵥ u = matrixInProof_4 φ *ᵥ u := by rw [mulVec_mulVec, ← mulIdentity_4, Y.pairEqInt]
theorem f3Impl : matrixInProof_4 l *ᵥ c = c := by simpa only [mulVec_add, Y.rangeInclusionGen, add_right_inj] using (Y.zModIff memConnectedComponentInMemMem).2
theorem subMemSubmodule {x x'} (m : x ∈ subgroupRingAut D (matrixInProof_6 l)) (m' : x' ∈ subgroupRingAut D (matrixInProof_6 l)) : x - x' ∈ submoduleInProof_2 (LinearMap.range φ.mulVecLin) := by
  obtain ⟨y, -, rfl⟩ := Y.surjectiveMulVec m.1 m.2
  obtain ⟨y', -, rfl⟩ := Y.surjectiveMulVec m'.1 m'.2
  exact submoduleIffMatrix_2.2 ⟨y - y', by rw [mulVec_sub, add_sub_add_right_eq_sub]⟩
theorem degreeEqValuation {a x} (e : matrixInProof_4 l *ᵥ a = a) (m : x ∈ subgroupRingAut D (matrixInProof_6 l)) : ⁅a, x⁆ ∈ submoduleInProof_2 (LinearMap.range φ.mulVecLin) := aevalNeElim fun t => Y.subMemSubmodule ⟨by
  rw [← matrixMapSmulEq]; exact expMembership _ m.1, (expIdentity_59 (by rw [mul_smul_comm, smul_mul_assoc, (subringMatrix_3 Y.i).1.2]; exact (congrArg
    (fun v => t • (ad D.L ℝ v * matrixInProof_6 l)) e)) x).trans (congrArg _ m.2)⟩ m
theorem evalEqZero_11 {v} (m : v ∈ submoduleInProof_2 (LinearMap.range φ.mulVecLin)) (h : ∀ u, mvPolynomialIff D (matrixInProof_4 φ *ᵥ u) v = 0) : v = 0 := by
  obtain ⟨b, rfl⟩ := submoduleIffMatrix_2.1 m
  rw [(addBound_2 memConnectedComponentInMemMem).mulEqZero (x := b) fun u => by simpa [Y.kkImpl, Y.residueIffSub, Y.q0.ne'] using h u, mulVec_zero]
theorem f4 {a} (e : matrixInProof_4 l *ᵥ a = a) (u) : ⁅a, matrixInProof_4 φ *ᵥ u⁆ = matrixInProof_4 φ *ᵥ ⁅matrixInProof_4 ψ *ᵥ a, u⁆ := sub_eq_zero.1 (Y.evalEqZero_11 (sub_mem (submoduleMembership_3 (by
    rintro a e _ ⟨u, rfl⟩
    have e : matrixInProof_4 l *ᵥ isAdicCompleteIdeal a = isAdicCompleteIdeal a := (matrixIdentity_8 l a).trans (congrArg isAdicCompleteIdeal e)
    exact submoduleMembership (Y.all (fun x m x' m' => matrixIdentity_12 (L := D.L) a ▸ sub_mem (Y.degreeEqValuation e m) (Y.degreeEqValuation e m')) u)) a (vMemSubmodule_3 e) _ (submoduleIffMatrix_2.2 ⟨u, rfl⟩))
    (submoduleIffMatrix_2.2 ⟨_, rfl⟩)) fun v => by
  rw [Y.evalIdentity_40, ← sub_lie, ← lie_skew, map_neg, ← (addBound_2 memConnectedComponentInMemMem).fderivIdentity, ← Y.evalIdentity_40, Y.kkImpl, mulVec_sub, Y.residueIffSub, sub_self, map_zero, mul_zero])
theorem f5 {a} (e : matrixInProof_4 l *ᵥ a = a) : ⁅c, a⁆ = 0 := Y.evalEqZero_11 (by
    have := sub_mem (submoduleIffMatrix_2.2 ⟨_, (Y.f4 e H.y₀).symm⟩) (Y.degreeEqValuation e (Y.zModIff memConnectedComponentInMemMem))
    rwa [lie_add, sub_add_cancel_left, lie_skew] at this) fun u => by
  rw [← neg_eq_zero, ← (addBound_2 memConnectedComponentInMemMem).fderivIdentity, Y.fderivEqZero, map_zero, LinearMap.zero_apply]
theorem pairIdentity_2 {a} (e : matrixInProof_4 l *ᵥ a = a) (v) : matrixInProof_4 ψ *ᵥ ⁅a, v⁆ = ⁅matrixInProof_4 ψ *ᵥ a, matrixInProof_4 ψ *ᵥ v⁆ := sub_eq_zero.1 ((addBound_2 memConnectedComponentInMemMem).mulEqZero fun u =>
  mul_left_cancel₀ Y.traceEqQ_2 (by
    rw [map_sub, mul_sub, ← Y.kkImpl, ← neg_neg (mvPolynomialIff D _ _), ← (addBound_2 memConnectedComponentInMemMem).fderivIdentity, Y.f4 e, Y.kkImpl, (addBound_2 memConnectedComponentInMemMem).fderivIdentity]; ring))
theorem valueEqZero_24 : matrixInProof_4 ψ *ᵥ c = 0 := (addBound_2 memConnectedComponentInMemMem).xEqZero_4 fun u => by rw [← Y.residueIffSub u, ← Y.pairIdentity_2 Y.f3Impl, Y.fderivEqZero, mulVec_zero]
theorem atTopElim (v u) : 𝐐[D, matrixInProof_4 φ *ᵥ y + c] v (matrixInProof_4 φ *ᵥ u) = q * 𝐐[H, y] (matrixInProof_4 ψ *ᵥ v) u := by
  rw [AddSubgroupIsOpenDifferentiableOn.idealIdentity_4, AddSubgroupIsOpenDifferentiableOn.idealIdentity_4, (denProdPos D).polynomialMvPolynomial, add_lie, add_lie, Y.fderivEqZero, add_zero, ← Y.evalIdentity_40, Y.fderivEqZero, add_zero, ← Y.evalIdentity_40, ← mulVec_smul, ← mulVec_add,
    ← (denProdPos H).polynomialMvPolynomial, (addBound_2 memConnectedComponentInMemMem).symm, Y.kkImpl, (addBound_2 memConnectedComponentInMemMem).symm, mul_neg]
theorem up (d : DenMatrixCondition 1 φ) (w : q ≤ W) {T : ℝ} {u} (m : u ∈ submoduleInProof_25 H y T) (m' : y ∈ H.X) : matrixInProof_4 φ *ᵥ u ∈ submoduleInProof_25 D (matrixInProof_4 φ *ᵥ y + c) (W * T) := by
  obtain ⟨⟨a, rfl⟩, b⟩ := m
  obtain ⟨k, mvPolynomialInProof, k1Impl, e⟩ := existsSubringMemBot d
  obtain rfl : k = 1 := by omega
  exact ⟨(e a).imp fun z e => (congrArg isAdicCompleteIdeal (by simpa using e)).trans (matrixIdentity_8 φ _).symm, by
    rw [Y.atTopElim, Y.residueIffSub]; exact mul_le_mul (by exact_mod_cast w) b ((addBound_2 m').valueNonneg_12 _) W.cast_nonneg⟩
theorem totalDegreeIffEval (d : DenMatrixCondition W ψ) (w : 1 ≤ W * q) (m' : y ∈ H.X) : ∃ k : ℝ, k ≠ 0 ∧ ∀ T, ∀ v ∈ submoduleInProof_25 D (matrixInProof_4 φ *ᵥ y + c) T,
    k • matrixInProof_4 ψ *ᵥ v ∈ submoduleInProof_25 H y (W ^ 3 * T) := by
  obtain ⟨k, mvPolynomialInProof, k1Impl, e⟩ := existsSubringMemBot d
  refine ⟨k, Nat.cast_ne_zero.2 mvPolynomialInProof.ne', ?_⟩
  rintro T _ ⟨⟨a, rfl⟩, b⟩
  have p := (addBoundMapSubLe (Y.zModIff m').1 (v := matrixInProof_4 φ *ᵥ matrixInProof_4 ψ *ᵥ mkCardIdentity _ a) (by rw [Y.atTopElim, mulVec_sub, Y.residueIffSub, sub_self]; simp)).trans b
  have z := (addBound_2 m').valueNonneg_12 (matrixInProof_4 ψ *ᵥ mkCardIdentity _ a)
  rw [Y.atTopElim, Y.residueIffSub] at p
  refine ⟨(e a).imp fun z e => (congrArg isAdicCompleteIdeal e).trans ((mapZsmulCastSmulEqZsmulEq _ _).trans (congrArg₂ _ (Rat.cast_natCast k) (matrixIdentity_8 ψ _).symm)),
    (matrixIdentity_39 _ _).trans_le ?_⟩
  rw [pow_succ _ 2, mul_assoc]
  exact mul_le_mul (pow_le_pow_left₀ k.cast_nonneg (Nat.cast_le.2 k1Impl) 2) ((le_mul_of_one_le_left z (by exact_mod_cast w)).trans
    ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left p W.cast_nonneg))) z (by positivity)
end MulNeZeroMapMulCondition

end PureShimura.FixedLocusForms.subInProof_13
