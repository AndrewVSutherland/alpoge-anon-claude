import P.InvariantKernelsAndNorms.TraceFormEmbeddings.SatApplyMemSpanImageOfMemSpan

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
variable {D₀ H₀ D H : Dt} {t₀ : FlipCondition D₀.n ℚ} {φ₀ : Matrix (Fin D₀.n) (Fin H₀.n) ℚ} {matrixInProof_953 : Matrix (Fin H₀.n) (Fin D₀.n) ℚ} {c₀ : MatrixMvPolynomialCondition D₀.n ℝ}
  {q : ℚ} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {l π : FlipCondition D.n ℚ} {N X : ℕ} {φ : Matrix (Fin D.n) (Fin H.n) ℚ}
  {ψ : Matrix (Fin H.n) (Fin D.n) ℚ}
theorem injectiveInProof_34 {n : ℕ} : Function.Injective (isAdicCompleteIdeal (n := n)) := fun _ _ e => funext fun i => Rat.cast_injective (congrFun e i)
theorem cardIdentityEqSingle {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℚ) : ∃ N, DenMatrixCondition N A := ⟨_, _, Finset.prod_pos fun p _ => (A p.1 p.2).pos, le_rfl,
  fun i j => Finset.dvd_prod_of_mem (fun p : Fin a × Fin b => (A p.1 p.2).den) (Finset.mem_univ (i, j))⟩
theorem denDvdQ {a b : ℕ} {A : Matrix (Fin a) (Fin b) ℚ} {k : ℕ} (p : 0 < k) (l : k ≤ N) (h : ∀ x, ∃ y, zeroLocusGt y = (k : ℚ) • A *ᵥ zeroLocusGt x) :
    DenMatrixCondition N A := denIffCastRingHom.2 ⟨k, p, l, fun i j => let ⟨y, e⟩ := h (Pi.single j 1)
  Subring.mem_bot.2 ⟨y i, (congrFun e i).trans (by rw [singleIdentity_25]; simp)⟩⟩
theorem traceEqMul (h : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) (e : ψ * φ = 1) (q : ℚ) (u v) :
    ((1 - q • (φ * ψ)) * ad D.L ℚ (φ *ᵥ u) * ad D.L ℚ (φ *ᵥ v)).trace = u ⬝ᵥ (φᵀ * isKillingDistinct D.L ℚ * φ - q • isKillingDistinct H.L ℚ) *ᵥ v := by
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
    traceIdentity, traceIdentity, sub_mul, sub_mul, trace_sub, one_mul, smul_mul_assoc, smul_mul_assoc, trace_smul, Matrix.mul_assoc φ,
    Matrix.mul_assoc φ, trace_mul_comm φ, Matrix.mul_assoc _ _ φ, ← h, ← Matrix.mul_assoc, Matrix.mul_assoc ψ, ← h, ← Matrix.mul_assoc, e, one_mul]
theorem traceEqMul_2 (A B : FlipCondition D.n ℚ) (u v) : (1 * ad D.L ℚ (A *ᵥ u) * ad D.L ℚ (B *ᵥ v)).trace = u ⬝ᵥ (Aᵀ * isKillingDistinct D.L ℚ * B) *ᵥ v := by
  rw [one_mul, ← traceIdentity, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose]
variable (Y : MulNeZeroMapMulCondition D₀ H₀ t₀ φ₀ matrixInProof_953 c₀ q)
section
include Y
theorem MulNeZeroMapMulCondition.evalIdentity_12 : ∀ ω ∈ TrdegOverCondition_2 D₀, ω * (φ₀ * matrixInProof_953) = φ₀ * matrixInProof_953 * ω := fun ω w => by
  obtain ⟨ω', w', e⟩ := Y.S.cenImpl.1 ω w
  rw [← Matrix.mul_assoc, e, Matrix.mul_assoc, Matrix.mul_assoc, countableLeIntermediateField Y.q0.ne' Y.p (Bc.ofRealIdentity_6 w).isKillingDistinct (Bc.ofRealIdentity_6 w').isKillingDistinct e]
theorem MulNeZeroMapMulCondition.logDetEqMax : ∃ R : ℕ, c₀ ∈ span ℝ (ZsImpl D₀ t₀ R) := by
  have : c₀ ∈ submoduleInProof_2 (PureShimura.N.endInProof.constantCoeffEqAdd (ZcImpl D₀ t₀)) := toRMemSubmodule.2 fun f => ⟨(matrixIdentity_8 _ _).trans (congrArg isAdicCompleteIdeal ((matrixIdentity_24 f _ _).symm.trans (congrArg _ Y.f3Impl))),
    fun a e => starIdentity_4 (wMembership (W := ⊥) (fun a e => (matrixIdentityMapNegEq_2 _ a).trans ((congrArg isAdicCompleteIdeal ((matrixIdentityMapNegEq f c₀ a).symm.trans (congrArg _ (Y.f5
      ((matrixIdentity_8 _ a).trans (congrArg isAdicCompleteIdeal e)))))).trans (funext fun i => by simp [isAdicCompleteIdeal]))) a (vMemSubmodule_3 e))⟩
  clear Y
  induction this using span_induction with
  | zero => exact ⟨0, zero_mem _⟩
  | smul _ _ _ a => exact a.imp fun _ => smul_mem _ _
  | add _ _ _ _ a b => exact let ⟨i, a⟩ := a; let ⟨j, b⟩ := b; ⟨_, add_mem (spanBound_9 (le_max_left i j) a) (spanBound_9 (le_max_right i j) b)⟩
  | mem _ a =>
    obtain ⟨z, a, rfl⟩ := a
    obtain ⟨k, mvPolynomialInProof, -, e⟩ := existsSubringMemBot (cardIdentityEqSingle (diagonal z)).choose_spec
    exact ⟨_, (smul_mem_iff _ (Nat.cast_ne_zero.2 mvPolynomialInProof.ne' : (k : ℝ) ≠ 0)).1 (subset_span ⟨(e 1).imp fun y e => (congrArg isAdicCompleteIdeal e).trans
      (funext fun i => by simp [isAdicCompleteIdeal, zeroLocusGt, mulVec_diagonal]), smul_mem _ _ a, Nat.le_ceil _⟩)⟩
end
variable (tt : t₀ * t₀ = 1) (s₀ : IsStarProjectionCondition D₀) (s : IsStarProjectionCondition D) (b : PrimeMatrixCondition D₀ D ι N X) (xl : submoduleZModEqCol ι l t₀) (normEqCastGt : submoduleZModEqCol ι π (φ₀ * matrixInProof_953))
include tt
theorem xEqY_8 (v) : matrixInProof_4 t₀ *ᵥ matrixInProof_4 (1 + t₀) *ᵥ v = matrixInProof_4 (1 + t₀) *ᵥ v := by rw [mulVec_mulVec, ← mulIdentity_4, mul_add, mul_one, tt, add_comm]
include b xl
theorem matrixMembership_22 {a} (h : isAdicCompleteIdeal a ∈ ZcImpl D₀ t₀) : matrixInProof_4 ι *ᵥ isAdicCompleteIdeal a ∈ ZcImpl D l := ⟨(matrixIdentity_242 xl.1 _).trans (congrArg _ h.1), fun v e => by
  have := congrArg (matrixInProof_4 · *ᵥ v) (submoduleZModEqCol.eq b ((submoduleZModEqCol.ad b a).mul (submoduleZModEqCol.ackMembership.add xl)) (submoduleZModEqCol.ackMembership.smul 0) (injectiveMatrix_3 (mvPolynomialInProof_5 fun u => by
    rw [mulIdentity_4, ← mulVec_mulVec, ← matrixIdentity_12, matrixIdentity_93, Rat.cast_zero, zero_smul, zero_mulVec]; exact starIdentity_4 (h.2 _ (xEqY_8 tt u)))))
  simp only [mulIdentity_4, ← mulVec_mulVec, ← matrixIdentity_12, ← matrixIdentity_8, matrixIdentity_93] at this
  rw [matrixIdentity_101, add_mulVec, matrixEqOne, one_mulVec, e, Rat.cast_zero, zero_smul, zero_mulVec, ← two_smul ℝ v, mulVec_smul] at this
  exact starIdentity_4 ((smul_eq_zero_iff_right two_ne_zero).1 this)⟩
include Y
theorem mulEqSubsemiringDep : l * l = 1 ∧ D.subsemiringDep D l := by
  have instNoIndexOfNat := submoduleZModEqCol.eq b (xl.mul xl) .ackMembership tt
  have varLocalHeight : MvPolynomialIsHomogeneousCondition D.L l := fun x => by simpa using submoduleZModEqCol.starRingEndEqNorm b xl .ackMembership .ackMembership .ackMembership xl xl (fun x => by simpa using Y.i.2.2.1 x) x
  have m := b.2.2.2.1 _ (Y.zModIff memConnectedComponentInMemMem).1
  exact ⟨instNoIndexOfNat, mvPolynomialIdentity.2 (.of_mul_eq_one _ instNoIndexOfNat), rfl, varLocalHeight, fun y => mvPolynomialIffMatrix (g := matrixInProof_4 l) (matrixIdentity_386 varLocalHeight) (g' := matrixInProof_4 l) (by rw [← mulIdentity_4, instNoIndexOfNat, matrixEqOne]) m
    (Set.mem_of_eq_of_mem ((matrixIdentity_242 xl.1 _).trans (congrArg _ (Y.zModIff memConnectedComponentInMemMem).2)) m)⟩
include normEqCastGt in
theorem matrixIdentity_91 (addBound_3 : F.LieSubmoduleCondition) (sp : AdelicGaloisAction.MvPolynomialSubgroupCondition) : ∃ (H : Dt) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) (ψ : Matrix (Fin H.n) (Fin D.n) ℚ),
    φ * ψ = π ∧ ψ * φ = 1 ∧ DenMatrixCondition 1 φ ∧ (∀ k N (B : Matrix (Fin H.n) (Fin k) ℚ), DenMatrixCondition N (φ * B) → DenMatrixCondition N B) ∧
    (∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ ∧ ad D.L ℝ (matrixInProof_4 ι *ᵥ c₀) *ᵥ isAdicCompleteIdeal (φ *ᵥ x) = 0) ∧
    matrixInProof_4 φ *ᵥ H.y₀ = matrixInProof_4 ι *ᵥ matrixInProof_4 φ₀ *ᵥ H₀.y₀ ∧ (fun x => aevalIff_2 φ x + matrixInProof_4 ι *ᵥ c₀) '' H.X = subgroupRingAut D (matrixInProof_6 l) := by
  have pf : φ₀ * matrixInProof_953 * φ₀ = φ₀ := by rw [Matrix.mul_assoc, Y.pairEqBase, Matrix.mul_one]
  have pp := submoduleZModEqCol.eq b (normEqCastGt.mul normEqCastGt) normEqCastGt (by rw [← Matrix.mul_assoc, pf])
  have lp := submoduleZModEqCol.eq b (xl.mul normEqCastGt) normEqCastGt (by rw [← Matrix.mul_assoc, Y.pairEqInt])
  have hPowerSeriesGt := submoduleZModEqCol.starRingEndEqNorm b normEqCastGt normEqCastGt (submoduleZModEqCol.ackMembership.add xl) .ackMembership normEqCastGt (submoduleZModEqCol.ackMembership.add xl) fun x => injectiveMatrix_3 (mvPolynomialInProof_5 fun v => by
    simp only [one_mul, mulIdentity_4, ← mulVec_mulVec, ← matrixIdentity_12, ← matrixIdentity_8]
    rw [mulVecDotProductEq, show ad D₀.L ℝ _ *ᵥ _ = _ from Y.f4 (xEqY_8 tt v) _, ← mulVec_neg, Y.residueIffSub])
  have matrixSubmodule_3 : ∀ v ∈ LinearMap.range π.mulVecLin, ∀ a, l *ᵥ a = a → ad D.L ℚ v *ᵥ a ∈ LinearMap.range π.mulVecLin := by
    rintro _ ⟨u, rfl⟩ a e
    have := congrArg (· *ᵥ a) (hPowerSeriesGt u)
    simp only [← mulVec_mulVec, add_mulVec, one_mulVec, e, ← two_smul ℚ a, mulVec_smul] at this
    exact ⟨_, smul_right_injective _ two_ne_zero this⟩
  have mvPolynomialInProof_22 : ∀ v ∈ submoduleInProof_2 (LinearMap.range π.mulVecLin), ∀ a, matrixInProof_4 l *ᵥ a = a → ⁅a, v⁆ ∈ submoduleInProof_2 (LinearMap.range π.mulVecLin) := fun v m a e =>
    lie_skew a v ▸ neg_mem (submoduleMembership_3 (fun v m a e => submoduleMembership (matrixSubmodule_3 v m a e)) v m a (vMemSubmodule_3 e))
  have fr : ∀ v ∈ submoduleInProof_2 (LinearMap.range π.mulVecLin), matrixInProof_4 l *ᵥ v = v := fun v m => by
    obtain ⟨u, rfl⟩ := submoduleIffMatrix_2.1 m
    rw [mulVec_mulVec, ← mulIdentity_4, lp]
  obtain ⟨x₀, x1, x2Impl, powBoundInProof_2⟩ : ∃ x ∈ D.X, matrixInProof_4 l *ᵥ x = x ∧ x = matrixInProof_4 ι *ᵥ matrixInProof_4 φ₀ *ᵥ H₀.y₀ + matrixInProof_4 ι *ᵥ c₀ :=
    ⟨_, b.2.2.2.1 _ (Y.zModIff memConnectedComponentInMemMem).1, (matrixIdentity_242 xl.1 _).trans (congrArg _ (Y.zModIff memConnectedComponentInMemMem).2), mulVec_add _ _ _⟩
  have zeroLocusGt : matrixInProof_4 ι *ᵥ c₀ ∈ ZcImpl D l := (span_le (p := (ZcImpl D l).comap (matrixInProof_4 ι).mulVecLin)).2 (by
    rintro _ ⟨⟨_, rfl⟩, a, -⟩; exact matrixMembership_22 tt b xl a) Y.logDetEqMax.choose_spec
  generalize matrixInProof_4 ι *ᵥ c₀ = c at powBoundInProof_2 zeroLocusGt
  have inlEqMvPolynomial : D.SubSubmoduleCondition (LinearMap.range π.mulVecLin) x₀ := ⟨x1, fun v m a k => matrixSubmodule_3 v m a (injectiveInProof_34 ((matrixIdentity_8 _ _).symm.trans (fr _ (submoduleMembership k)))),
    fun v m => mvPolynomialInProof_22 _ (submoduleMembership m) _ x2Impl⟩
  have mU : ∀ ω ∈ TrdegOverCondition_2 D, ∀ a, ω *ᵥ ι *ᵥ φ₀ *ᵥ a ∈ LinearMap.range π.mulVecLin := fun ω w a =>
    ⟨_, (normEqCastGt.valuationStrictBound w _).trans (by rw [mulVec_mulVec a, pf])⟩
  have aevalEqPolynomial : D.aevalEqPolynomial (LinearMap.range π.mulVecLin) = _ := le_antisymm (span_le.2 fun _ ⟨u, p, v, r, e⟩ => e ▸ inlEqMvPolynomial.2.1 u p v r) (by
    rintro _ ⟨v, rfl⟩
    refine gen b (P := (D.aevalEqPolynomial _).comap π.mulVecLin) (fun ω w x => show π *ᵥ _ ∈ D.aevalEqPolynomial _ from ?_) v
    rw [normEqCastGt.valuationStrictBound w, ← mulVec_mulVec]
    refine (span_le (p := (D.aevalEqPolynomial _).comap (ω.mulVecLin ∘ₗ ι.mulVecLin ∘ₗ φ₀.mulVecLin))).2 ?_ ((topIdentity_41 Y.S.hom.1).ge (mem_top (x := matrixInProof_953 *ᵥ x)))
    rintro _ ⟨u, -, v, -, rfl⟩
    refine subset_span ⟨_, mU ω w u, _, mU 1 coneImpl v, show ω *ᵥ ι *ᵥ φ₀ *ᵥ _ = _ from ?_⟩
    rw [mulVec_mulVec v, (Y.S.hom.2.2 u).1, ← mulVec_mulVec, mulVec_mulVec _ ι, b.2.2.1, ← mulVec_mulVec, (Bc.ofRealIdentity_6 w).ad, one_mulVec,
      ← mulVec_mulVec])
  obtain ⟨H, Φ, i1Impl, i2Impl, i3Impl, i4Impl⟩ := Top.MulVecNegTopTheory.valueEqZero_126 addBound_3 sp inlEqMvPolynomial aevalEqPolynomial
  have toFunFinsupp := (Top.MulVecNegTopTheory.uEqSubmodule i3Impl).trans (LinearMap.range_eq_map _).symm
  have inj : Function.Injective (idealEqTop Φ).mulVec := LinearMap.ker_eq_bot.1 (Top.MulVecNegTopTheory.linearMapEqBot i1Impl)
  choose f e using fun j => toFunFinsupp.le ⟨Pi.single j 1, rfl⟩
  have e1 : idealEqTop Φ * (of f)ᵀ = π := Matrix.ext fun i j => (congrFun (e j) i).trans (by simp)
  have h := Top.MulVecNegTopTheory.castInProof_8 i2Impl ℚ
  have m : ∀ u, matrixInProof_4 (idealEqTop Φ) *ᵥ u ∈ submoduleInProof_2 (LinearMap.range π.mulVecLin) := fun u => toFunFinsupp ▸ submoduleIffMatrix_2.2 ⟨u, rfl⟩
  have iffIdealMemSpanSingleton : matrixInProof_4 ι *ᵥ matrixInProof_4 φ₀ *ᵥ H₀.y₀ ∈ submoduleInProof_2 (LinearMap.range π.mulVecLin) := submoduleIffMatrix_2.2 ⟨_, (matrixIdentity_242 normEqCastGt.1 (matrixInProof_4 φ₀ *ᵥ H₀.y₀)).trans
    (by rw [mulVec_mulVec H₀.y₀ (matrixInProof_4 (φ₀ * matrixInProof_953)), ← mulIdentity_4, pf])⟩
  have y0Impl : matrixInProof_4 (idealEqTop Φ) *ᵥ H.y₀ = matrixInProof_4 ι *ᵥ matrixInProof_4 φ₀ *ᵥ H₀.y₀ := (sub_eq_zero.1 (Top.MulVecNegTopTheory.xEqZero_13 sp inlEqMvPolynomial aevalEqPolynomial (sub_mem iffIdealMemSpanSingleton (m H.y₀))
    (submoduleIff_4.2 fun v k => by
      obtain ⟨u, rfl⟩ := submoduleIffMatrix_2.1 (toFunFinsupp ▸ k :)
      refine (add_zero _).symm.trans ((congrArg _ (zeroLocusGt.2 _ (fr _ k)).symm).trans ((mulVec_add _ _ _).symm.trans
        (starIdentity_4 ((mulVec_mulVec _ _ _).trans ?_))))
      rw [sub_add_eq_add_sub, ← powBoundInProof_2, Top.MulVecNegTopTheory.matrixEqCast_2, i4Impl, zero_mulVec]))).symm
  have ex : ∀ v, exp (ad D.L ℝ (matrixInProof_4 (idealEqTop Φ) *ᵥ v)) *ᵥ x₀ = matrixInProof_4 (idealEqTop Φ) *ᵥ exp (ad H.L ℝ v) *ᵥ H.y₀ + c := fun v => by
    rw [powBoundInProof_2, mulVec_add, ← y0Impl, expIdentity_59 (matrixIdentity_386 h v), sub_eq_zero.1 (AdelicGaloisAction.hMulEqZero_9.mulMemBall (V := ⊥) (fun _ z => by
      rw [(mem_bot ℝ).1 z, mulVec_zero]; rfl) (zeroLocusGt.2 _ (fr _ (m v))))]
  refine ⟨H, idealEqTop Φ, _, e1, overEqLift inj (mvPolynomialInProof_5 fun u => ?_), mvPolynomialMemCastRingHom _, fun k N B d => ?_, fun x => ⟨h x, matrixIdentity_8 _ x ▸ starIdentity_4 (zeroLocusGt.2 _ (fr _ (m _)))⟩,
    y0Impl, Set.Subset.antisymm ?_ fun x a => ?_⟩
  · obtain ⟨w, k⟩ := toFunFinsupp.ge ⟨u, rfl⟩
    rw [← Matrix.mul_assoc, e1, Matrix.mul_one, ← mulVec_mulVec, ← show π *ᵥ w = idealEqTop Φ *ᵥ u from k, mulVec_mulVec, pp]
  · obtain ⟨k, mvPolynomialInProof, k1Impl, d⟩ := existsSubringMemBot d
    refine denDvdQ mvPolynomialInProof k1Impl fun x => ?_
    obtain ⟨y, d⟩ := d x
    rw [← mulVec_mulVec, ← mulVec_smul] at d
    obtain ⟨z, rfl⟩ := (i3Impl y).1 (toFunFinsupp.ge ⟨_, d.symm⟩)
    exact ⟨z, inj (Eq.trans (funext fun i => by simp [PureShimura.zeroLocusGt, mulVec, dotProduct]) d)⟩
  · rintro _ ⟨y, k, rfl⟩
    obtain ⟨v, -, rfl, -⟩ := vIdentity_3 memConnectedComponentInMemMem k
    exact ⟨(ex v ▸ expMembership _ x1 :), (mulVec_add _ _ _).trans (congrArg₂ _ (fr _ (m _)) zeroLocusGt.1)⟩
  obtain ⟨v, p, rfl, k⟩ := vIdentity_3 x1 a.1
  have k1Impl : ⁅x₀, v⁆ ∈ submoduleInProof_2 (LinearMap.range π.mulVecLin) := by
    have := k _ (subringMatrix_3 (mulEqSubsemiringDep Y tt b xl).2) a.2 x2Impl
    rw [← lie_skew, powBoundInProof_2, lie_add, zeroLocusGt.2 v this, add_zero, ← y0Impl]
    exact neg_mem (mvPolynomialInProof_22 _ (m _) _ this)
  obtain ⟨u, rfl⟩ := submoduleIffMatrix_2.1 (toFunFinsupp ▸ (show -⁅x₀, ⁅x₀, v⁆⁆ = v by
    linear_combination (norm := module) (-2⁻¹ : ℝ) • ((denProdPos D).polynomialMvPolynomial x₀ v).symm.trans p) ▸ neg_mem (mvPolynomialInProof_22 _ k1Impl _ x2Impl) :)
  exact ⟨_, expMembership u memConnectedComponentInMemMem, (ex u).symm⟩
end
variable {D₀ H₀ D H : Dt} {t₀ : FlipCondition D₀.n ℚ} {φ₀ : Matrix (Fin D₀.n) (Fin H₀.n) ℚ} {matrixInProof_953 : Matrix (Fin H₀.n) (Fin D₀.n) ℚ} {c₀ : MatrixMvPolynomialCondition D₀.n ℝ}
  {q : ℚ} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {l π : FlipCondition D.n ℚ} {N X : ℕ} {φ : Matrix (Fin D.n) (Fin H.n) ℚ}
  {ψ : Matrix (Fin H.n) (Fin D.n) ℚ}
theorem injectiveMatrix_8 {a b : ℕ} {A : Matrix (Fin a) (Fin b) ℚ} (h : A.rank = b) : Function.Injective (matrixInProof_4 A).mulVec :=
  Top.MulVecNegTopTheory.injectiveMatrix_8 (LinearMap.ker_eq_bot.2 (finrankLeMinpoly.1 h))
theorem subalgebraIdentity_2 (Y : MulNeZeroMapMulCondition D₀ H₀ t₀ φ₀ matrixInProof_953 c₀ q) (tt : t₀ * t₀ = 1) (s₀ : IsStarProjectionCondition D₀) (s : IsStarProjectionCondition D) (b : PrimeMatrixCondition D₀ D ι N X) (xl : submoduleZModEqCol ι l t₀)
    (normEqCastGt : submoduleZModEqCol ι (φ * ψ) (φ₀ * matrixInProof_953)) (e2 : ψ * φ = 1)
    (hm : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ ∧ ad D.L ℝ (matrixInProof_4 ι *ᵥ c₀) *ᵥ isAdicCompleteIdeal (φ *ᵥ x) = 0)
    (y0Impl : matrixInProof_4 φ *ᵥ H.y₀ = matrixInProof_4 ι *ᵥ matrixInProof_4 φ₀ *ᵥ H₀.y₀) (evalDistinct : (fun x => aevalIff_2 φ x + matrixInProof_4 ι *ᵥ c₀) '' H.X = subgroupRingAut D (matrixInProof_6 l)) :
    MulNeZeroMapMulCondition D H l φ ψ (matrixInProof_4 ι *ᵥ c₀) q ∧ φ * (ψ * ι * φ₀) = ι * φ₀ ∧
      ∀ N' X' : ℕ, DenMatrixCondition N' (ψ * ι * φ₀) → |(isKillingDistinct H.L ℤ).det| ≤ X' → PrimeMatrixCondition H₀ H (ψ * ι * φ₀) N' X' := by
  have f1 : ∀ u, ψ *ᵥ φ *ᵥ u = u := fun u => by rw [mulVec_mulVec, e2, one_mulVec]
  have inj : Function.Injective φ.mulVec := Function.LeftInverse.injective f1
  have pf : φ * ψ * φ = φ := by rw [Matrix.mul_assoc, e2, Matrix.mul_one]
  have e3Impl : φ * (ψ * ι * φ₀) = ι * φ₀ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, normEqCastGt.1, Matrix.mul_assoc, Matrix.mul_assoc, Y.pairEqBase, Matrix.mul_one]
  have k : φᵀ * isKillingDistinct D.L ℚ * φ = q • isKillingDistinct H.L ℚ := sub_eq_zero.1 (mvPolynomialIdentity_4 fun u v => by
    have := traceEqZero_11 b s₀ s (submoduleZModEqCol.ackMembership.intermediateFieldGt (normEqCastGt.smul q)) normEqCastGt normEqCastGt (fun x y => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, traceEqMul (fun x => (Y.S.hom.2.2 x).1) Y.pairEqBase, Y.k]; simp) (φ *ᵥ u) (φ *ᵥ v)
    rw [mulVec_mulVec, mulVec_mulVec, pf, traceEqMul (fun x => (hm x).1) e2] at this
    simpa using this)
  have p : q • isKillingDistinct H.L ℚ * ψ = φᵀ * isKillingDistinct D.L ℚ := by
    have := congrArg (φᵀ * ·) (mvPolynomialIdentity_4 (B := 0) fun u v => (traceEqMul_2 _ _ u v).symm.trans ((traceEqZero_11 b s₀ s .ackMembership normEqCastGt (submoduleZModEqCol.ackMembership.intermediateFieldGt normEqCastGt) (fun x y => by
      rw [traceEqMul_2, transpose_mul, Matrix.mul_assoc matrixInProof_953ᵀ, ← Y.p, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_sub, ← Matrix.mul_assoc matrixInProof_953, Y.pairEqBase]
      simp) u v).trans (by simp)))
    simp only [← Matrix.mul_assoc, ← transpose_mul, pf, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_zero, k] at this
    exact (sub_eq_zero.1 this).symm
  have c1 : ∀ ω ∈ TrdegOverCondition_2 D, ω * φ = φ * (ψ * ω * φ) := fun ω w => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← normEqCastGt.2 ω w, Matrix.mul_assoc, pf]
  have c2 : ∀ ω ∈ TrdegOverCondition_2 D, ψ * ω * φ ∈ TrdegOverCondition_2 H := fun ω w z => overEqLift inj (by
    rw [← Matrix.mul_assoc, ← c1 ω w, Matrix.mul_assoc, (hm z).1, ← Matrix.mul_assoc, w, ← Matrix.mul_assoc φ, (hm z).1,
      Matrix.mul_assoc _ φ, ← c1 ω w, Matrix.mul_assoc])
  generalize ψ * ι * φ₀ = ι' at e3Impl
  have e4 : ∀ u, φ *ᵥ ι' *ᵥ u = ι *ᵥ φ₀ *ᵥ u := fun u => by rw [mulVec_mulVec, e3Impl, mulVec_mulVec]
  have hg : ∀ P : CoeffConstantZeroCondition H.n, (∀ ω ∈ TrdegOverCondition_2 D, ∀ x, (ψ * ω * φ) *ᵥ ι' *ᵥ x ∈ P) → ∀ v, v ∈ P := fun P h v =>
    f1 v ▸ gen b (P := P.comap ψ.mulVecLin) (fun ω w x => show ψ *ᵥ _ ∈ P by
      rw [← f1 (ψ *ᵥ _), mulVec_mulVec _ φ, normEqCastGt.valuationStrictBound w, ← mulVec_mulVec, ← e4]
      simpa only [← mulVec_mulVec] using h ω w _) (φ *ᵥ v)
  have toAffinePoint : ∀ N' X' : ℕ, DenMatrixCondition N' ι' → |(isKillingDistinct H.L ℤ).det| ≤ X' → PrimeMatrixCondition H₀ H ι' N' X' := fun N' X' d o => ⟨d,
    finrankLeMinpoly.2 fun u v e => finrankLeMinpoly.1 Y.S.hom.2.1 (finrankLeMinpoly.1 b.2.1 (by rw [← e4, ← e4]; exact congrArg _ e)), fun x => overEqLift inj (by
      rw [← Matrix.mul_assoc, e3Impl, Matrix.mul_assoc, (Y.S.hom.2.2 x).1, ← Matrix.mul_assoc, b.2.2.1, ← Matrix.mul_assoc φ, (hm _).1,
        Matrix.mul_assoc _ φ, e3Impl, e4, Matrix.mul_assoc]), fun y m => by
      obtain ⟨y', m', e⟩ := evalDistinct.ge ⟨b.2.2.2.1 _ (Y.zModIff m).1, (matrixIdentity_242 xl.1 _).trans (congrArg _ (Y.zModIff m).2)⟩
      exact (injectiveMatrix_8 (finrankLeMinpoly.2 inj) ((add_right_cancel (e.trans (mulVec_add _ _ _))).trans (by
        change matrixInProof_4 ι *ᵥ _ = matrixInProof_4 φ *ᵥ matrixInProof_4 ι' *ᵥ y
        rw [mulVec_mulVec, mulVec_mulVec, ← mulIdentity_4, ← mulIdentity_4, e3Impl])) ▸ m' :), o,
    fun v _ => hg _ (fun ω w x => subset_span (by exact ⟨_, x, c2 ω w, rfl⟩)) v⟩
  have c3Impl : ∀ ω' ∈ TrdegOverCondition_2 H, ∃ ω ∈ TrdegOverCondition_2 D, ω * φ = φ * ω' := fun ω' w' => by
    have b' := toAffinePoint _ _ (cardIdentityEqSingle ι').choose_spec (Int.natCast_natAbs _).ge
    obtain ⟨x, σ, x0, s1, s2, s3Impl⟩ := aevalNeIdeal Y.S.hom.1
    obtain ⟨t, t1, t2, -⟩ := (Bc.ext Y.S.hom.1 s1).choose_spec H ι' _ _ b'
    obtain ⟨ω, w, e⟩ := hg (((sublatticeSub D).toSubmodule.map (ψ.mulVecLin ∘ₗ toLin'.toLinearMap.flip (φ *ᵥ ι' *ᵥ x))).comap t.mulVecLin)
      (fun ω w z => by
      obtain ⟨α, a, a1⟩ := s3Impl z
      obtain ⟨α', a', a2⟩ := Y.S.cenImpl.2 α a
      obtain ⟨β, a, a3⟩ := mulIdentity_102 s₀ b a'
      refine ⟨_, integralBound.2 (coeffMemW w a), show ψ *ᵥ (ω * β) *ᵥ _ = t *ᵥ _ from ?_⟩
      rw [submoduleZModEqCol.valuationStrictBound ⟨t1, t2⟩ (c2 ω w), ← a1, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e4, e4, mulVec_mulVec _ β, ← a3,
        mulVec_mulVec x φ₀, ← a2, ← mulVec_mulVec, ← mulVec_mulVec]) (ω' *ᵥ ι' *ᵥ x)
    have k := computableGtSub w' (c2 ω (integralBound.1 w))
    refine ⟨ω, integralBound.1 w, (c1 ω (integralBound.1 w)).trans (congrArg _ (sub_eq_zero.1 (toPIdentity b' (fun _ u => (Bc.ofRealIdentity_6 u).specIdentity_2 (Bc.ofRealIdentity_6 k)) (by simp)
      ((xEqZero_4 Y.S.hom.1 (fun z => ⟨_, by rw [Matrix.mul_assoc, b'.2.2.1, ← Matrix.mul_assoc, k, Matrix.mul_assoc]⟩) x0 ?_).trans
        (Matrix.zero_mul _).symm))).symm)⟩
    rw [← mulVec_mulVec, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_eq_zero]
    exact (e.trans ((submoduleZModEqCol.valuationStrictBound ⟨t1, t2⟩ w' x).trans (by rw [s2]))).symm
  refine ⟨⟨⟨⟨⟨fun e => Y.S.hom.1.1 (injectiveMatrix_8 Y.S.hom.2.1 (injectiveMatrix_8 b.2.1 (by simp only [← y0Impl, e, mulVec_zero]))), fun U h => ?_⟩, finrankLeMinpoly.2 inj, hm⟩,
    evalDistinct, ⟨fun ω w => ⟨_, c2 ω w, c1 ω w⟩, c3Impl⟩, q, Y.q0, k⟩, (mulEqSubsemiringDep Y tt b xl).2, Y.q0, k, p⟩, e3Impl, toAffinePoint⟩
  obtain ⟨ρ, r1, r2, addBound⟩ := continuousLinearMapProj (V := U) fun w m k => injectiveInProof_34 ((wEqZero_2 ⟨memConnectedComponentInMemMem, fun x _ => h x, fun x m => submoduleMembership_3 (U := ⊤)
    (fun a _ x m => submoduleMembership (h a x m)) _ yMemSubmodule _ (submoduleMembership m)⟩ _ (submoduleMembership m) (valueEqZero_60 k)).trans (funext fun _ => Rat.cast_zero.symm))
  obtain ⟨ω, w, e⟩ := c3Impl ρ fun z => (addBound _ (-ad H.L ℚ z) (by rw [mulIdentity_13, mul_neg]) fun u m =>
    ⟨h z u m, by rw [neg_mulVec]; exact neg_mem (h z u m)⟩).symm
  replace e : ∀ u, ω *ᵥ φ *ᵥ u = φ *ᵥ ρ *ᵥ u := fun u => by rw [mulVec_mulVec, e, mulVec_mulVec]
  refine (eq_or_ne ω 0).imp (fun z => eq_bot_iff.2 fun u m => inj ?_) fun z => eq_top_iff.2 fun u _ =>
    inj (injectiveMulVec_3 s w z (by rw [e, e, r2 _ (r1 u)]) : φ *ᵥ ρ *ᵥ u = φ *ᵥ u) ▸ r1 u
  rw [← r2 u m, ← e, z, zero_mulVec, mulVec_zero]

end PureShimura.FixedLocusForms.subInProof_13
