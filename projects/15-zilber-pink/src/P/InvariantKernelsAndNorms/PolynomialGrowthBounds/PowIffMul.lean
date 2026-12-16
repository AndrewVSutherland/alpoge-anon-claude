import P.InvariantKernelsAndNorms.TraceFormEmbeddings.SatApplyMemSpanImageOfMemSpan
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.AevalIffEqSubmodule
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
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
variable {n W : ℕ} {D H : Dt} {l : FlipCondition D.n ℚ} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {ψ : Matrix (Fin H.n) (Fin D.n) ℚ} {c : MatrixMvPolynomialCondition D.n ℝ} {q : ℚ}
  {y : MatrixMvPolynomialCondition H.n ℝ} {γ : memPts D.n} {γ' : memPts H.n}
namespace StarIdentityConstantCoeffCondition
variable (I : StarIdentityConstantCoeffCondition n W D H l φ ψ c q)
include I
end StarIdentityConstantCoeffCondition
theorem matrixSubring_5 (w : MvPolynomialTopCondition_8) (z : MatrixSubringCondition) (n : ℕ) : PureShimuraBounds.SizeBounds.matrixInProof_7 (PureShimuraBounds.SizeBounds.subringInProof_5 n) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 12) PureShimuraBounds.SizeBounds.subringInProof_5 fun k => ∀ W D H l φ ψ c q, StarIdentityConstantCoeffCondition n W D H l φ ψ c q → ∀ y ∈ H.X,
    (submoduleAddSubmonoid H W y → submoduleAddSubmonoid D (W ^ k) (matrixInProof_4 φ *ᵥ y + c)) ∧ (submoduleAddSubmonoid D W (matrixInProof_4 φ *ᵥ y + c) → submoduleAddSubmonoid H (W ^ k) y) := by
  obtain ⟨c1, a⟩ := aevalIffEqSubmodule_2 w z n
  obtain ⟨c2, b⟩ := matrixSubring_10 w z n
  refine ⟨(c1 + 3) * c2, fun W D H l φ ψ c q I y m => ⟨fun s => ?_, fun s => ?_⟩⟩ <;> rw [pow_mul]
  · obtain ⟨S, s1, s2, s3Impl⟩ := a H W y (isAlgebraicIff 1) I.o' s (subsemiringDep_4 (M := 3) (one_mem _)).1 (impDenIdentity (mvPolynomialMemCastRingHom _) (one_le_two.trans I.o.2.2.2))
      ((arithmeticActionIdentity_9 1 y).symm.trans ((congrArg (· *ᵥ y) idealIdentityEqOne).trans (one_mulVec y)))
    obtain ⟨S', t1, t2, t3Impl⟩ := I.existsSubmoduleMatrix (k := c1 + 2) m (s1.trans (submoduleInclusion_2 (idealBound I.o.starIdentity (by omega)))) s3Impl
    exact b D _ _ S' (I.o.mono (Nat.le_self_pow (by omega) W)) (I.L.zModIff m).1 t1 (t3Impl fun a p => (s2 a p).2) t2
  obtain ⟨S, s1, s2, s3Impl⟩ := a D W _ l I.o s I.L.i I.dl (I.L.zModIff m).2
  obtain ⟨k, mvPolynomialInProof, e⟩ := I.L.totalDegreeIffEval I.dp I.w2Impl m
  refine b H _ y ((k • (matrixInProof_4 ψ).mulVecLin) '' S) (I.o'.mono (Nat.le_self_pow (by omega) W)) m (Set.image_subset_iff.2 fun v p => by
    rw [Nat.cast_pow, pow_add, mul_comm]; exact e _ v (s1 p)) ?_ ((smul_mem_iff _ mvPolynomialInProof).1 ?_)
  · rintro _ ⟨u, p, rfl⟩ _ ⟨v, r, rfl⟩
    change ⁅k • matrixInProof_4 ψ *ᵥ u, k • matrixInProof_4 ψ *ᵥ v⁆ = 0
    rw [smul_lie, lie_smul, ← I.L.pairIdentity_2 (s2 u p).1, (s2 u p).2 v r, mulVec_zero, smul_zero, smul_zero]
  simpa only [LinearMap.smul_apply, mulVecLin_apply, mulVec_add, I.L.residueIffSub, I.L.valueEqZero_24, add_zero] using
    apply_mem_span_image_of_mem_span (k • (matrixInProof_4 ψ).mulVecLin) s3Impl
end
variable {D H : Dt} {n W : ℕ} {T r : ℝ}
theorem yMemMatrix_2 (h : MvPolynomialTopCondition_13) (n : ℕ) : PureShimuraBounds.SizeBounds.matrixInProof_7 (PureShimuraBounds.SizeBounds.subringInProof_5 n) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 33) PureShimuraBounds.SizeBounds.subringInProof_5 fun k => ∀ W D l y, SubringLamCondition n W D → D.subsemiringDep D l → DenMatrixCondition W l → y ∈ subgroupRingAut D (matrixInProof_6 l) →
    ∃ x ∈ subgroupRingAut D (matrixInProof_6 l), SecNilIsNilpotentSecData D (W ^ (k + 1)) x := let (.intro (b := _) c h) := h n
  ⟨3 * c, fun W D l y o i d m => (h D W o.1 o.2.1 o.2.2.1 W l y i d m).imp fun _ a => ⟨a.1, mulLeMulOfNonnegRightCastLe a.2.1
    ((powBoundInProof_29 o.2.2.2 le_rfl le_rfl c).trans (Nat.pow_le_pow_right (by have := o.2.2.2; omega) (Nat.le_succ _)))⟩⟩
theorem matrixSubring_31 (h : MvPolynomialTopCondition_13) (n : ℕ) : PureShimuraBounds.SizeBounds.matrixInProof_7 (PureShimuraBounds.SizeBounds.subringInProof_5 n) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 34) PureShimuraBounds.SizeBounds.subringInProof_5 fun k => ∀ W D, SubringLamCondition n W D → ∃ x, SecNilIsNilpotentSecData D (W ^ (k + 1)) x := (yMemMatrix_2 h n).instMaxInProof fun _ h W D o =>
  (h W D (isAlgebraicIff 1) _ o (subsemiringDep_4 (M := 3) (one_mem _)).1 (impDenIdentity (mvPolynomialMemCastRingHom _) (one_le_two.trans o.2.2.2))
    ⟨memConnectedComponentInMemMem, by rw [matrixEqIdealIdentity, idealIdentityEqOne, one_mulVec]⟩).imp fun _ a => a.2
theorem powIffMul_2 (w : MvPolynomialTopCondition_8) (h : MvPolynomialTopCondition_13) (z : MvPolynomialTopCondition_30) (n : ℕ) : PureShimuraBounds.SizeBounds.matrixInProof_7 (PureShimuraBounds.SizeBounds.subringInProof_5 n) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 35) PureShimuraBounds.SizeBounds.subringInProof_5 fun k => ∀ W D H l φ ψ c q Γ, StarIdentityConstantCoeffCondition n W D H l φ ψ c q → MatrixZModCondition D Γ W →
    ∃ Γ', MatrixZModCondition H Γ' (W ^ k) ∧ ∀ γ', γ' ∈ Γ' ↔ ∃ γ ∈ Γ, isAlgebraicIff γ * φ = φ * isAlgebraicIff γ' ∧ isAlgebraicIff γ * l = l * isAlgebraicIff γ := by
  obtain ⟨c0, s⟩ := matrixSubring_11 w n
  obtain ⟨c1, h⟩ := matrixSubring_31 h n
  obtain ⟨c2, z⟩ := z n
  obtain ⟨c3Impl, w⟩ := w n
  obtain ⟨b, hRelativeInequalityAtIdentity, b1Impl, b2Impl⟩ : ∃ b, PureShimuraBounds.SizeBounds.RelativeInequalityAt (PureShimuraBounds.SizeBounds.subringInProof_5 (max ((c0 + 1 + 1) * n) (3 * c3Impl + (1 + (n * 3 + 7))))) (PureShimuraBounds.SizeBounds.subringInProof_5 b) 0 ∧
    (c0 + 1 + 1) * n ≤ b + 1 ∧ 3 * c3Impl + (1 + (n * 3 + 7)) ≤ b := ⟨_, .differentiableOnGtEval le_rfl, (le_max_left _ _).trans (Nat.le_succ _), le_max_right _ _⟩
  refine ⟨(c1 + 1) * ((b + 3) * c2), fun W D H l φ ψ c q Γ I v => ?_⟩
  obtain ⟨y, polynomialMvPolynomial⟩ := h W H I.o'
  have w1Impl := Nat.le_self_pow c1.succ_ne_zero W
  replace I := I.mono w1Impl
  replace v : MatrixZModCondition D Γ _ := ⟨v.1, v.2.1, v.2.2.trans w1Impl⟩
  rw [pow_mul]
  generalize W ^ (c1 + 1) = W at I v polynomialMvPolynomial
  have t := I.o.starIdentity
  replace w1Impl := Nat.le_self_pow b.succ_ne_zero W
  let Γ' : Subgroup (memPts H.n) :=
    { carrier := {γ' | ∃ γ ∈ Γ, isAlgebraicIff γ * φ = φ * isAlgebraicIff γ' ∧ isAlgebraicIff γ * l = l * isAlgebraicIff γ}
      mul_mem' := fun ⟨_, a, e, f⟩ ⟨_, a', e', f'⟩ => ⟨_, mul_mem a a', mulIdentity_398 e e', mulIdentity_398 f f'⟩
      one_mem' := ⟨1, one_mem _, by simp [isAlgebraicIff], by simp [isAlgebraicIff]⟩
      inv_mem' := fun ⟨_, a, e, f⟩ => ⟨_, inv_mem a, mulIdentity_377 e, mulIdentity_377 f⟩ }
  have t1 : ∀ δ : H.subMembership 3, SecNilIsNilpotentSecData H W (matrixInProof_4 (isAlgebraicIff δ.1⁻¹) *ᵥ y) := fun δ => by
    simpa using! aevalIff_32 (N := 1) (subsemiringDep_4 (inv_mem δ.2)).1 (inv_eq_right_inv (invEqRightInvSubMembershipEq δ.1).2 ▸ mvPolynomialMemCastRingHom _) polynomialMvPolynomial
  obtain ⟨S, s1, s2⟩ := z D W I.o.1 I.o.2.1 I.o.2.2.1 Γ W (W ^ (b + 1)) v
  choose γ g1 p g2 continuousLinearMapInProof _ subgroupInProof_2 using fun δ : H.subMembership 3 => s2 l _ I.L.i (impDenIdentity I.dl w1Impl) (I.L.zModIff (t1 δ).1).2 (by
    obtain ⟨P, B⟩ := s H W _ I.o' (t1 δ)
    obtain ⟨S', u1, primrecGtUnpair, -⟩ := I.existsSubmoduleMatrix (t1 δ).1 subset_rfl (topLeSpan B trivial)
    exact maximalIdealIdentity I.o.1 (I.o.mono (Nat.le_self_pow (Nat.succ_ne_zero _) W)).starIdentity (I.L.zModIff (t1 δ).1).1 (span_mono u1 primrecGtUnpair) (by
      exact_mod_cast (pow_mul _ _ _).ge.trans (idealBound t b1Impl)))
  have j : Function.Injective fun a : H.subMembership 3 ⧸ Γ'.subgroupOf (H.subMembership 3) => (⟨_, g2 a.out⟩ : S) := fun a a' e => by
    rw [← a.out_eq, ← a'.out_eq]
    replace e : p a.out = p a'.out := congrArg Subtype.val e
    generalize a.out = δ, a'.out = δ' at e
    have m := mul_mem (inv_mem (g1 δ')) (g1 δ)
    have e0 : isAlgebraicIff ((γ δ')⁻¹ * γ δ) = isAlgebraicIff (γ δ')⁻¹ * isAlgebraicIff (γ δ) := idealIdentityIdentity_2 _ _
    have e1 : isAlgebraicIff ((γ δ')⁻¹ * γ δ) * l = l * isAlgebraicIff ((γ δ')⁻¹ * γ δ) := by
      rw [e0, mul_assoc, ← continuousLinearMapInProof, e, ← mul_one (p δ').1, ← (invEqRightInvSubMembershipEq (γ δ')).1, ← mul_assoc (p δ').1, continuousLinearMapInProof, ← mul_assoc, ← mul_assoc, ← mul_assoc,
        (invEqRightInvSubMembershipEq _).2, one_mul, mul_assoc]
    obtain ⟨γ', m', e2⟩ := I.finrankBound (v.1 m) e1
    refine QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (Set.mem_of_eq_of_mem (eq_inv_of_mul_eq_one_right (a := γ') (by_contra fun d => ?_))
      (Γ'.inv_mem ⟨_, m, e2, e1⟩)))
    have k := ((w H W I.o'.1 I.o'.2.1 I.o'.2.2.1 3 W _ (t1 δ')).2 _ (mul_mem m' (δ⁻¹ * δ').2) d dvd_rfl).1
    have constantZeroImpl : (1 : ℝ) < W ^ (b + 1) := one_lt_pow₀ (by linarith) b.succ_ne_zero
    have k2Impl := algebraicNumbersEqAlgebraic I.o.1 t ((subringIdealIdentity (v.1 (g1 δ))).2 _ (I.L.zModIff (t1 δ).1).1) ((subringIdealIdentity (v.1 (g1 δ'))).2 _ (I.L.zModIff (t1 δ').1).1)
      (e ▸ subgroupInProof_2 δ) (subgroupInProof_2 δ') (by rw [Nat.cast_pow]; exact pow_le_one₀ (by positivity) ((div_le_one (by linarith)).2 constantZeroImpl.le))
    rw [← mul_inv_cancel_left (γ δ') (γ δ), idealIdentityIdentity_2, ← mulVec_mulVec, ← mulVec_sub, idealIdentityMulVecMulVecEq (subringIdealIdentity (v.1 (g1 δ'))).1, ← matrixEqIdealIdentity,
      show matrixInProof_6 _ *ᵥ (_ + c) = _ from (mulVec_add _ _ _).trans (congrArg₂ _ (matrixIdentity_242 e2 _) (I.subEqMul (v.1 m) e1)), add_sub_add_right_eq_sub,
      ← mulVec_sub, I.L.atTopElim, I.L.residueIffSub, Nat.cast_pow, one_div, inv_pow, le_mul_inv_iff₀ (by positivity)] at k2Impl
    rw [derivLogDeriv, matrixIdentity_37, arithmeticActionIdentity_9, mulVec_mulVec, ← mulIdentity_4, show isAlgebraicIff _ * isAlgebraicIff δ'.1⁻¹ = isAlgebraicIff γ' * isAlgebraicIff δ.1⁻¹ from (idealIdentityIdentity_2 _ _).symm.trans
      ((congrArg _ (by simp [mul_assoc])).trans (idealIdentityIdentity_2 _ _)), mulIdentity_4, ← mulVec_mulVec] at k
    have z0 := (addBound_2 (t1 δ').1).valueNonneg_12 (matrixInProof_4 (isAlgebraicIff γ') *ᵥ matrixInProof_4 (isAlgebraicIff δ.1⁻¹) *ᵥ y - matrixInProof_4 (isAlgebraicIff δ'.1⁻¹) *ᵥ y)
    generalize 𝐐[H, _] _ _ = A at k k2Impl z0
    have k3 : A * (W ^ (b + 1)) ^ 2 ≤ W ^ (1 + (n * 3 + 7)) := (le_mul_of_one_le_left (by positivity) (by exact_mod_cast I.w2Impl : (1 : ℝ) ≤ W * q)).trans
      ((by ring : _ = W ^ 1 * (q * A * _)).trans_le (pow_add (W : ℝ) 1 _ ▸ mul_le_mul_of_nonneg_left k2Impl (by positivity)))
    have := (forallFinTwoSignIdentityMap t (by exact_mod_cast powBoundInProof_29 I.o.2.2.2 le_rfl le_rfl c3Impl : (W + W + 2 : ℝ) ^ c3Impl ≤ _) k3 (by positivity)).trans
      (idealBound (j := b + 1) t (b2Impl.trans b.le_succ))
    have k4 := mul_le_mul_of_nonneg_right k (sq_nonneg ((W : ℝ) ^ (b + 1)))
    rw [mul_assoc] at k4
    exact (k4.trans this).not_gt (by nlinarith)
  have := Finite.of_injective _ j
  exact ⟨Γ', ⟨fun _ ⟨_, a, e, f⟩ => let ⟨_, m, e'⟩ := I.finrankBound (v.1 a) f
    Units.ext (injectiveMatrix_6 (overEqLift (finrankLeMinpoly.1 I.L.S.hom.2.1) (e'.symm.trans e))) ▸ m, Nat.card_pos, (Nat.card_le_card_of_injective _ j).trans
    ((Nat.card_eq_finsetCard S).trans_le (s1.trans (isIntegralEqAdd I.o.2.2.2 w1Impl w1Impl le_rfl c2)))⟩, fun _ => .rfl⟩
end PureShimura.FixedLocusForms.subInProof_13
