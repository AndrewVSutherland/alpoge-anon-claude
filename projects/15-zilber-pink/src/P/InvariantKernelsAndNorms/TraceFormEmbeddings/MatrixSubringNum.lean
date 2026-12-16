import P.InvariantKernelsAndNorms.TraceFormEmbeddings.MulVecMulVecTraceSum
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.TraceFormEmbeddings.Den
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.ForallImpCoe4
import P.InvariantKernelsAndNorms.TraceFormEmbeddings.MemDetGcongr
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.Bc
open Matrix PureShimura.L PureShimura.GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory PureShimura.InvariantKernel PureShimura.InvariantKernel.A
open W (TrdegOverCondition_2 matrixInProof_6 aevalIff_2 IsStarProjectionCondition PrimeMatrixCondition DenMatrixCondition matrixInProof_7 SecNilIsNilpotentSecData submoduleAddSubmonoid)
variable {D₀ D : Dt} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {N X : ℕ} {e : FlipCondition D.n ℝ} {s : Matrix (Fin D₀.n) (Fin D.n) ℝ}
section
variable (a : matrixInProof_40 D e) (S : Sc D₀ D (e * matrixInProof_4 ι) e s)
include S
include a
end
theorem matrixSubring_24 (num : MvPolynomialTopCondition_10) (cenImpl : MvPolynomialTopCondition_54) (s₀ : IsStarProjectionCondition D₀) {y : MatrixMvPolynomialCondition D₀.n ℝ} (hy : y ∈ D₀.X) (n : ℕ) : PureShimuraBounds.SizeBounds.matrixInProof_7 ((PureShimuraBounds.SizeBounds.subringInProof_5 D₀).depGt ((PureShimuraBounds.SizeBounds.Za y).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 n))) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 9) PureShimuraBounds.SizeBounds.subringInProof_5 fun (c : ℕ) => ∀ D ι X, IsStarProjectionCondition D →
    D.n ≤ n → PrimeMatrixCondition D₀ D ι X X → SecNilIsNilpotentSecData D ((X + 2) ^ c) (aevalIff_2 ι y) := by
  obtain ⟨c, cenImpl⟩ := cenImpl n
  obtain ⟨_, -, num⟩ := num n
  obtain ⟨K, k⟩ := PureShimuraBounds.SizeBounds.OptMemAlgebraicClosureIffTheory.matrixGtSingle D₀ y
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
      push_cast; exact mul_le_mul (Nat.cast_le.2 l) (k i) (valueNonneg_24 hy _) n.cast_nonneg))
    rw [hvImpl, mapZsmulCastSmulEqZsmulEq, ← matrixIdentity_8, instValuationSubringMax, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, ← pow_two]
    exact mul_le_mul (by exact_mod_cast Nat.pow_le_pow_left (by omega) 2) (t2.trans (by exact_mod_cast bLePow_2 _ _)) p0 (by positivity)
  refine (show (1 : ℝ) ≤ _ by exact_mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs z)).trans (k1Impl.trans ?_)
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ((sz ω w _ m _).trans ((mul_le_mul_of_nonneg_left k2Impl (by positivity)).trans_eq ?_)) (valueNonneg_24 m _)
  push_cast; ring
theorem matrixSubringNum (num : MvPolynomialTopCondition_10) (cenImpl : MvPolynomialTopCondition_54) : MvPolynomialTopCondition_25 := by
  intro D₀ y₀ t₀ C n
  have s₀ := C.existsMvPolynomialIdeal.1
  obtain ⟨c₁, h1⟩ := matrixSubring_24 num cenImpl s₀ C.existsMvPolynomialIdeal.2.2.2 n
  choose c hRelativeInequalityAtIdentity hc using fun i => (matrixEqPow_8 s₀ (C.inv i).2.2.1).ex
  obtain ⟨c₂, l₂⟩ : PureShimuraBounds.SizeBounds.matrixInProof_7 (PureShimuraBounds.SizeBounds.ZcImpl D₀ y₀ t₀) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 3) PureShimuraBounds.SizeBounds.subringInProof_5 fun c₂ : ℕ => ∀ i, c i ≤ c₂ := .intro (Finset.univ.sup c)
    (b := ⟨fun R s => Finset.sup_le fun i _ => (hRelativeInequalityAtIdentity i).le R ⟨s.1.1, s.2.2 i⟩⟩) fun i => Finset.le_sup (Finset.mem_univ i)
  clear hRelativeInequalityAtIdentity
  refine ⟨c₁ + c₂ + 3, (), trivial, fun D ι X t s₁ l b E => ?_⟩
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
  have : c i ≤ c₁ + c₂ := (l₂ i).trans le_add_self
  rw [show ∀ S k : ℕ, S ^ (k + 3) = S * S ^ k * (S * S) from fun S k => by ring]
  gcongr <;> omega
end PureShimura.FixedLocusForms.Bc
