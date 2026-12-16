import P.InvariantKernelsAndNorms.TraceFormEmbeddings.ToLinAlgEquivMulVecInjective
import P.InvariantKernelsAndNorms.TraceFormEmbeddings.TraceSumGet
set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.Bc
open Matrix PureShimura.L PureShimura.GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory PureShimura.InvariantKernel PureShimura.InvariantKernel.A
open W (TrdegOverCondition_2 matrixInProof_6 aevalIff_2 IsStarProjectionCondition PrimeMatrixCondition DenMatrixCondition matrixInProof_7 SecNilIsNilpotentSecData submoduleAddSubmonoid)
variable {D₀ D : Dt} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {N X : ℕ} {e : FlipCondition D.n ℝ} {s : Matrix (Fin D₀.n) (Fin D.n) ℝ}

theorem submoduleFgSpanIffFgSpanFinset {ω : FlipCondition D.n ℚ} (h : ω ∈ TrdegOverCondition_2 D) : subalgebraMatrix D (matrixInProof_4 ω) := (ofRealIdentity_6 h).map (Rat.castHom ℝ)
theorem mulIdentity_1024 {t P : FlipCondition D.n ℝ} (h : ∀ ω ∈ TrdegOverCondition_2 D, matrixInProof_4 ω * t = t * matrixInProof_4 ω) (p : P ∈ Submodule.span ℝ (matrixInProof_6 '' TrdegOverCondition_2 D)) :
    P * t = t * P := (Submodule.span_le (p := LinearMap.eqLocus (LinearMap.mulRight ℝ t) (LinearMap.mulLeft ℝ t))).2
  (by rintro _ ⟨ω, w, rfl⟩; exact h ω w) p
theorem subalgebraMatrix_9 {P : FlipCondition D.n ℝ} (p : P ∈ Submodule.span ℝ (matrixInProof_6 '' TrdegOverCondition_2 D)) : subalgebraMatrix D P := fun x =>
  (mulIdentity_1024 (fun _ w => (submoduleFgSpanIffFgSpanFinset w x).symm) p).symm
theorem commuteSpanInsert {t : FlipCondition D.n ℚ} (h : ∀ ω ∈ TrdegOverCondition_2 D, ω * t = t * ω) {P : FlipCondition D.n ℝ} (p : subalgebraMatrix D P) : P * matrixInProof_4 t = matrixInProof_4 t * P :=
  mulIdentity_1024 (fun ω w => by rw [← mulIdentity_4, h ω w, mulIdentity_4]) (submoduleMembership_26 p)
section
variable (a : matrixInProof_40 D e) (S : Sc D₀ D (e * matrixInProof_4 ι) e s)
include S
theorem psImpl : s * (e * matrixInProof_4 ι) * s = s := by rw [Matrix.mul_assoc, S.psImpl, S.starIdentity_2]
theorem siImpl : s * matrixInProof_4 ι = s * (e * matrixInProof_4 ι) := by rw [← Matrix.mul_assoc, S.starIdentity_2]
include a
theorem mulIdentity_375 {t₀ : FlipCondition D₀.n ℝ} {t : FlipCondition D.n ℝ} (h : t * matrixInProof_4 ι = matrixInProof_4 ι * t₀) (c : ∀ P, subalgebraMatrix D P → P * t = t * P)
    (c₀ : ∀ P, subalgebraMatrix D₀ P → P * t₀ = t₀ * P) : s * t = t₀ * s := by
  have : t * (e * matrixInProof_4 ι) = e * matrixInProof_4 ι * t₀ := by rw [← Matrix.mul_assoc, ← c e a.1, Matrix.mul_assoc, h, Matrix.mul_assoc]
  calc s * t = s * (t * (e * matrixInProof_4 ι * s)) := by rw [S.psImpl, ← c e a.1, ← Matrix.mul_assoc, S.starIdentity_2]
    _ = t₀ * s := by
      rw [← Matrix.mul_assoc t, this, ← Matrix.mul_assoc, ← Matrix.mul_assoc, c₀ _ S.pm.1, Matrix.mul_assoc, psImpl S]
theorem subringInProof_156 (b : PrimeMatrixCondition D₀ D ι N X) (u : MatrixMvPolynomialCondition D₀.n ℝ) : s * ad D.L ℝ (matrixInProof_4 ι *ᵥ u) = ad D₀.L ℝ u * s :=
  mulIdentity_375 a S (matrixIdentity_14 (α := ι) ⟨b.2.2.1, b.2.2.2.1⟩ u).symm (fun _ p => (p _).symm) fun _ p => (p _).symm
end
theorem singleEqProdIdentity (s₀ : IsStarProjectionCondition D₀) (s₁ : IsStarProjectionCondition D) (b : PrimeMatrixCondition D₀ D ι N X) {A₀ : FlipCondition D₀.n ℝ} {A : FlipCondition D.n ℝ} (h : A * matrixInProof_4 ι = matrixInProof_4 ι * A₀)
    (c : ∀ P, subalgebraMatrix D P → P * A = A * P) : D₀.n * A.trace = D.n * A₀.trace := by
  obtain ⟨r, e, s, p, e1, -, S, k⟩ := cardIdentity s₀ s₁ b
  obtain ⟨r₀, f, q, f1, -⟩ := valueEqZero_81 D₀
  have : (D₀.n : ℝ) • ∑ i, s i * (e i * matrixInProof_4 ι) = (D.n : ℝ) • 1 := by
    rw [← mul_one (∑ i, _), ← f1, Finset.mul_sum, Finset.smul_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [matrixInProof_40.logLeFinrank (fun i => (S i).pm) (q j), smul_smul, mul_comm, ← Nat.cast_mul, k _ (q j)]
  rw [← smul_eq_mul (D.n : ℝ), ← trace_smul, ← one_mul A₀, ← smul_mul_assoc, ← this, smul_mul_assoc, trace_smul, smul_eq_mul,
    ← mul_one A, ← e1, Finset.mul_sum, Finset.sum_mul, trace_sum, trace_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [Matrix.mul_assoc, trace_mul_comm (s i), Matrix.mul_assoc (e i), ← h, ← Matrix.mul_assoc (e i), c _ (p i).1,
    Matrix.mul_assoc A, Matrix.mul_assoc A, (S i).psImpl]
theorem matrixEqMul_21 (s₀ : IsStarProjectionCondition D₀) (s₁ : IsStarProjectionCondition D) (b : PrimeMatrixCondition D₀ D ι N X) (y u : MatrixMvPolynomialCondition D₀.n ℝ) :
    D₀.n * instValuationSubringMax D (matrixInProof_4 ι *ᵥ y) (matrixInProof_4 ι *ᵥ u) = D.n * instValuationSubringMax D₀ y u := by
  have h := matrixIdentity_14 (α := ι) ⟨b.2.2.1, b.2.2.2.1⟩
  have polynomialMvPolynomial : matrixInProof_21 D.L (matrixInProof_4 ι *ᵥ y) * matrixInProof_4 ι = matrixInProof_4 ι * matrixInProof_21 D₀.L y := by
    simp only [matrixInProof_21, pow_two, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [← Matrix.mul_assoc, h, Matrix.mul_assoc _ (matrixInProof_4 ι), h, Matrix.mul_assoc]
  change _ * (_ ⬝ᵥ matrixInProof_17 D.L _ *ᵥ _) = _ * (_ ⬝ᵥ matrixInProof_17 D₀.L _ *ᵥ _)
  rw [matrixInProof_17, matrixInProof_17, neg_mulVec, neg_mulVec, dotProduct_neg, dotProduct_neg, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec u, polynomialMvPolynomial,
    ← mulVec_mulVec, traceIdentity, traceIdentity, mul_neg, mul_neg,
    singleEqProdIdentity s₀ s₁ b (by rw [Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, ← h, Matrix.mul_assoc])
      fun P p => by rw [← mul_assoc, ← p, mul_assoc, ← p, mul_assoc]]
theorem valuationIdentity_7 (h : IsStarProjectionCondition D) : 0 < D.n := Nat.pos_of_ne_zero fun z => h.1 (funext fun i => (Fin.cast z i).elim0)
theorem existsAevalIff_2 (num : PrimrecPrimrecRelCondition_2) (cenImpl : IsFieldAdjoinCondition) (s₀ : IsStarProjectionCondition D₀) {y : MatrixMvPolynomialCondition D₀.n ℝ} (hy : y ∈ D₀.X) (n : ℕ) : ∃ c : ℕ, ∀ D ι X, IsStarProjectionCondition D →
    D.n ≤ n → PrimeMatrixCondition D₀ D ι X X → SecNilIsNilpotentSecData D ((X + 2) ^ c) (aevalIff_2 ι y) := by
  obtain ⟨c, cenImpl⟩ := cenImpl n
  obtain ⟨_, -, num⟩ := num n
  obtain ⟨K', hK⟩ := (Set.finite_range fun i => instValuationSubringMax D₀ y (isAdicCompleteIdeal (zeroLocusGt (Pi.single i 1)))).bddAbove
  obtain ⟨K, k⟩ := exists_nat_ge K'
  refine ⟨2 + c + n * K, fun D ι X s₁ l b => ?_⟩
  have m := b.2.2.2.1 y hy
  obtain ⟨-, S, e, sz⟩ := cenImpl D X l s₁ b.2.2.2.2.1
  obtain ⟨q, q0, q1Impl, hq⟩ := existsSubringMemBot b.1
  refine ⟨m, fun a a0 => ?_⟩
  obtain ⟨ω, w, i, h⟩ : ∃ ω ∈ S, ∃ i, zeroLocusGt a ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ SubgroupZModCondition.isAlgebraicIff ω *ᵥ ι *ᵥ zeroLocusGt (Pi.single i 1) ≠ 0 := by
    by_contra! z
    have : ∀ v, (zeroLocusGt a ᵥ* isKillingDistinct D.L ℚ) ⬝ᵥ v = 0 := gen b (P := LinearMap.ker (dotProductBilin ℚ ℚ (zeroLocusGt a ᵥ* isKillingDistinct D.L ℚ))) fun ω w x => by
      change (zeroLocusGt a ᵥ* isKillingDistinct D.L ℚ) ⬝ᵥ _ = 0
      replace w := e.ge w
      induction w using Submodule.span_induction with
      | mem ω w =>
        obtain ⟨ω, w, rfl⟩ := w
        rw [← dotProduct_mulVec, pi_eq_sum_univ' x]
        simp only [mulVec_sum, dotProduct_sum, mulVec_smul, dotProduct_smul]
        exact Finset.sum_eq_zero fun i _ => by
          rw [show Pi.single i (1 : ℚ) = zeroLocusGt (Pi.single i 1) from funext fun j => by simp [zeroLocusGt, Pi.single_apply], z ω w i, smul_zero]
      | zero => simp
      | add _ _ u v p r => rw [add_mulVec, dotProduct_add, p, r, add_zero]
      | smul _ _ u p => rw [smul_mulVec, dotProduct_smul, p, smul_zero]
    have := eq_zero_of_vecMul_eq_zero (detNeZero D.mem) (dotProduct_eq_zero _ this)
    exact a0 (funext fun i => Int.cast_eq_zero.1 (congrFun this i))
  obtain ⟨v, hvImpl⟩ := hq (Pi.single i 1)
  have z : a ⬝ᵥ isKillingDistinct D.L ℤ *ᵥ ω *ᵥ v ≠ 0 := fun z => mul_ne_zero (Nat.cast_ne_zero.2 q0.ne' : (q : ℚ) ≠ 0) h (by
    rw [← smul_eq_mul, ← dotProduct_smul, ← mulVec_smul, ← mulVec_smul, ← hvImpl]
    simpa [zeroLocusGt, SubgroupZModCondition.isAlgebraicIff, matrixInProof_58, mulVec, dotProduct] using congrArg (Int.cast : ℤ → ℚ) z)
  have k1Impl := ((num D l _ m _ m).2.2.2.2.2.2.2 (isAdicCompleteIdeal (zeroLocusGt a)) (ω.map Int.cast *ᵥ isAdicCompleteIdeal (zeroLocusGt v))).2
  rw [show isAdicCompleteIdeal (zeroLocusGt a) ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ ω.map Int.cast *ᵥ isAdicCompleteIdeal (zeroLocusGt v) = (a ⬝ᵥ isKillingDistinct D.L ℤ *ᵥ ω *ᵥ v : ℤ) by
    simp [isAdicCompleteIdeal, zeroLocusGt, isKillingDistinct, mulVec, dotProduct]] at k1Impl
  have k2Impl : instValuationSubringMax D (aevalIff_2 ι y) (isAdicCompleteIdeal (zeroLocusGt v)) ≤ (X + 2) ^ 2 * (X + 2) ^ (n * K) := by
    have t := matrixEqMul_21 s₀ s₁ b y (isAdicCompleteIdeal (zeroLocusGt (Pi.single i 1)))
    have n0 : (1 : ℝ) ≤ D₀.n := Nat.one_le_cast.2 (valuationIdentity_7 s₀)
    have p0 := valueNonneg_24 m (matrixInProof_4 ι *ᵥ isAdicCompleteIdeal (zeroLocusGt (Pi.single i 1)))
    have t2 : instValuationSubringMax D (aevalIff_2 ι y) (matrixInProof_4 ι *ᵥ isAdicCompleteIdeal (zeroLocusGt (Pi.single i 1))) ≤ (n * K : ℕ) := (le_mul_of_one_le_left p0 n0).trans (t.trans_le (by
      push_cast; exact mul_le_mul (Nat.cast_le.2 l) ((hK ⟨i, rfl⟩).trans k) (valueNonneg_24 hy _) n.cast_nonneg))
    rw [hvImpl, mapZsmulCastSmulEqZsmulEq, ← matrixIdentity_8, instValuationSubringMax, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, ← pow_two]
    exact mul_le_mul (by exact_mod_cast Nat.pow_le_pow_left (by omega) 2) (t2.trans (by exact_mod_cast bLePow_2 _ _)) p0 (by positivity)
  refine (show (1 : ℝ) ≤ _ by exact_mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs z)).trans (k1Impl.trans ?_)
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ((sz ω w _ m _).trans ((mul_le_mul_of_nonneg_left k2Impl (by positivity)).trans_eq ?_)) (valueNonneg_24 m _)
  push_cast; ring

theorem mapMapEvalEq (num : PrimrecPrimrecRelCondition_2) (cenImpl : IsFieldAdjoinCondition) : ContainsSpecialLinearAevalIff := by
  intro D₀ y₀ t₀ C n
  have s₀ := C.existsMvPolynomialIdeal.1
  obtain ⟨c₁, h1⟩ := existsAevalIff_2 num cenImpl s₀ C.existsMvPolynomialIdeal.2.2.2 n
  choose c hc using fun i => ext s₀ (C.inv i).2.2.1
  refine ⟨c₁ + (c 0 + c 1) + 3, (), trivial, fun D ι X t s₁ l b E => ?_⟩
  obtain ⟨r, e, s, p, e1, -, S, k⟩ := cardIdentity s₀ s₁ b
  have h := matrixIdentity_14 (α := ι) ⟨b.2.2.1, b.2.2.2.1⟩
  have tiImpl : ∀ i, matrixInProof_4 (t i) * matrixInProof_4 ι = matrixInProof_4 ι * matrixInProof_4 (t₀ i) := fun i => by rw [← mulIdentity_4, (E i).1, mulIdentity_4]
  have st : ∀ i j, s j * matrixInProof_4 (t i) = matrixInProof_4 (t₀ i) * s j := fun i j =>
    mulIdentity_375 (p j) (S j) (tiImpl i) (fun _ => commuteSpanInsert (E i).2) fun _ => commuteSpanInsert (C.inv i).2.2.1
  have fx : ∀ i v, aevalIff_2 (t₀ i) v = v → aevalIff_2 (t i) (aevalIff_2 ι v) = aevalIff_2 ι v := fun i v f =>
    (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ v) (tiImpl i)).trans ((mulVec_mulVec _ _ _).symm.trans (congrArg _ f)))
  refine ⟨?_, mulLeMulOfNonnegRightCastLe (h1 D ι X s₁ l b) (Nat.pow_le_pow_right (by omega) (by omega)), ?_, fun i => ?_⟩
  · obtain ⟨dimInProof_29, w₀, q⟩ := C.existsMvPolynomialIdeal.2.1
    obtain ⟨ω, w, z⟩ := mulIdentity_102 s₀ b w₀
    refine ⟨ω, w, fun a o => q a (mulVec_injective (funext fun v => ?_))⟩
    have : Function.Injective ι.mulVecLin := LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 (by
      have := ι.mulVecLin.finrank_range_add_finrank_ker
      rw [Module.finrank_fin_fun, show Module.finrank ℚ _ = D₀.n from b.2.1] at this
      omega))
    refine this ?_
    simp only [mulVecLin_apply, mulVec_mulVec, z, o, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul]
  · rintro _ ⟨u, rfl⟩ f
    rw [← one_mulVec (mulVecLin _ u), ← e1, sum_mulVec]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← (S j).psImpl, ← mulVec_mulVec, C.tr (s j *ᵥ _) ⟨s j *ᵥ u, ?_⟩ fun i => ?_, mulVec_zero]
    · exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ u) (subringInProof_156 (p j) (S j) b y₀)).symm.trans (mulVec_mulVec _ _ _).symm)
    · rw [← mulVec_neg, ← f i]
      exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ _) (st i j)).symm.trans (mulVec_mulVec _ _ _).symm)
  have cm : ∀ {A B : FlipCondition D.n ℚ}, (∀ ω ∈ TrdegOverCondition_2 D, ω * A = A * ω) → (∀ ω ∈ TrdegOverCondition_2 D, ω * B = B * ω) → ∀ ω ∈ TrdegOverCondition_2 D, ω * (A * B) = A * B * ω :=
    fun u v ω w => by rw [← mul_assoc, u ω w, mul_assoc, v ω w, mul_assoc]
  have t2 : t i * t i = 1 := toPIdentity b (cm (E i).2 (E i).2) (fun _ _ => by simp) (by
    rw [Matrix.mul_assoc, (E i).1, ← Matrix.mul_assoc, (E i).1, Matrix.mul_assoc, (C.inv i).2.1, Matrix.mul_one, Matrix.one_mul])
  have hm : MvPolynomialIsHomogeneousCondition D.L (t i) := gen b (P := LinearMap.eqLocus (LinearMap.mulLeft ℚ (t i) ∘ₗ matrixInProof_14 D.L ℚ)
      (LinearMap.mulRight ℚ (t i) ∘ₗ matrixInProof_14 D.L ℚ ∘ₗ (t i).mulVecLin)) fun ω w x => by
    change t i * ad D.L ℚ _ = ad D.L ℚ (t i *ᵥ _) * t i
    rw [mulVec_mulVec _ (t i), ← (E i).2 ω w, ← mulVec_mulVec, (ofRealIdentity_6 w).ad, (ofRealIdentity_6 w).ad, ← mul_assoc, ← (E i).2 ω w, mul_assoc, mul_assoc]
    refine congrArg _ (toPIdentity b (cm (E i).2 fun _ w => w _) (cm (fun _ w => w _) (E i).2) ?_)
    rw [Matrix.mul_assoc, ← b.2.2.1, ← Matrix.mul_assoc, (E i).1, Matrix.mul_assoc, (C.inv i).1.2.2.1, Matrix.mul_assoc, (E i).1,
      mulVec_mulVec, (E i).1, ← mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, b.2.2.1]
  have m := b.2.2.2.1 y₀ C.existsMvPolynomialIdeal.2.2.2
  have pairIdentity := fx i y₀ (C.inv i).2.2.2
  have I : Is D.L D.L (matrixInProof_4 (t i)) (matrixInProof_4 (t i)) := ⟨by rw [← mulIdentity_4, t2, matrixEqOne], fun x => by
      induction (yMemSubmodule : x ∈ _) using Submodule.span_induction with
      | mem x a => obtain ⟨x, -, rfl⟩ := a; rw [matrixIdentity_8, matrixIdentity_12, matrixIdentity_12, ← mulIdentity_4, hm, mulIdentity_4]
      | zero => simp [valueEqZero]
      | add x z _ _ a b => rw [mulVec_add, addIdentity_2, addIdentity_2, Matrix.mul_add, Matrix.add_mul, a, b]
      | smul c x _ a => rw [mulVec_smul, matrixMapSmulEq, matrixMapSmulEq, Matrix.mul_smul, Matrix.smul_mul, a]⟩
  have io : D.subsemiringDep D (t i) := ⟨mvPolynomialIdentity.2 (IsUnit.of_mul_eq_one _ t2), rfl, hm, fun x o =>
    I.mvPolynomialEqAdjoin (a := aevalIff_2 ι y₀) ((congrArg (· ∈ D.X) pairIdentity).mpr m) (yMemPts m) ((connectedComponentInEqPtsEq m).ge o)⟩
  refine ⟨io, t2, pairIdentity, ?_, ?_⟩
  · obtain ⟨P, p1, p2, p3Impl, primrecGtPair⟩ := C.nd i
    obtain ⟨r₀, f, q, f1, -⟩ := valueEqZero_81 D₀
    obtain ⟨j, -, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := fun j => P * f j)
      (by rwa [← Finset.mul_sum, f1, mul_one])
    obtain ⟨a, u⟩ := (q j).2.2.2 P (subalgebraMatrix_9 p1)
    have u' : P * f j = f j := smul_right_injective _ (fun o : a = 0 => z (by rw [u, o, zero_smul]))
      (show a • (P * f j) = a • f j by rw [← mul_smul_comm, ← u, ← mul_assoc, p3Impl])
    obtain ⟨⟨j', g⟩⟩ := (Nat.card_ne_zero.1 (left_ne_zero_of_mul ((k _ (q j)).trans_ne (valuationIdentity_7 s₁).ne'))).1
    have atTopMemSubMembership_2 := psImpl (S j')
    refine ⟨e j', submoduleMembership_26 (p j').1, (p j').2.2.1, (p j').2.1, fun W w => (Submodule.eq_bot_iff _).2 fun x o => ?_⟩
    have := primrecGtPair (W.map (s j').mulVecLin) (by
      rintro _ ⟨x, o, rfl⟩
      obtain ⟨w1Impl, w2Impl, submoduleExpSym⟩ := w x o
      rw [mulVecLin_apply]
      refine ⟨by rw [mulVec_mulVec, ← atTopMemSubMembership_2, g, ← Matrix.mul_assoc, u'], ?_, ?_⟩
      · rw [traceIdentity, ← w1Impl, ← (S j').psImpl, ← mulVec_mulVec, (S j').ad, ← Matrix.mul_assoc, trace_mul_comm] at w2Impl
        have A := (S j').pm.1.ad (s j' *ᵥ x)
        rw [mulVec_mulVec, atTopMemSubMembership_2] at A
        exact (traceIdentity _ _).trans ((congrArg trace (congrArg₂ (· * ·) A A)).trans (by simpa only [Matrix.mul_assoc] using w2Impl))
      · rintro _ ⟨v, rfl⟩ stepSub
        refine ⟨_, submoduleExpSym (aevalIff_2 ι _) ⟨matrixInProof_4 ι *ᵥ v, ?_⟩ (fx i _ stepSub), ?_⟩
        · exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ v) (h y₀)).symm.trans (mulVec_mulVec _ _ _).symm)
        · exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ x) (subringInProof_156 (p j') (S j') b _)).trans (mulVec_mulVec _ _ _).symm))
    rw [← (w x o).1, ← (S j').psImpl, ← mulVec_mulVec, show s j' *ᵥ x = 0 from this.le ⟨x, o, rfl⟩, mulVec_zero]
  rintro B l' ⟨α, ⟨a1, -, a2⟩, a3⟩
  obtain rfl : l' = α * t i * α⁻¹ := by rw [← a3, mul_assoc, projectiveVarieties a1, mul_one]
  obtain ⟨t', q1Impl, q2Impl, q3Impl⟩ := hc i D ι X X b
  obtain rfl := toPIdentity b q2Impl (E i).2 (q1Impl.trans (E i).1.symm)
  refine ⟨subsemiringDep_2 (subsemiringDep_2 a1 io) (subsemiringDep_3 a1), by rw [← mul_assoc, ← mul_assoc, a3, mul_assoc α, t2, mul_one, projectiveVarieties a1],
    impDenIdentity (denIdentity (denIdentity a2 q3Impl) (memDet a1 b.2.2.2.2.1 a2)) ?_⟩
  have : c i ≤ c₁ + (c 0 + c 1) := by fin_cases i <;> simp <;> omega
  rw [show ∀ S k : ℕ, S ^ (k + 3) = S * S ^ k * (S * S) from fun S k => by ring]
  gcongr <;> omega
end PureShimura.FixedLocusForms.Bc
