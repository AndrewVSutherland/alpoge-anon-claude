import P.InvariantKernelsAndNorms.TraceFormEmbeddings.MulVecLinMulLinearMap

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
abbrev idealEqTop {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℤ) : Matrix (Fin a) (Fin b) ℚ := A.map (Int.cast : ℤ → ℚ)
theorem mulMemZmultiples {a b c : ℕ} (A : Matrix (Fin a) (Fin b) ℤ) (B : Matrix (Fin b) (Fin c) ℤ) : idealEqTop (A * B) = idealEqTop A * idealEqTop B :=
  Matrix.map_mul (f := Int.castRingHom ℚ)
theorem injectiveMatrix_6 {a b : ℕ} : Function.Injective (idealEqTop : Matrix (Fin a) (Fin b) ℤ → _) := map_injective Int.cast_injective
theorem zeroLocusSubsetClosure {a b : ℕ} {A : Matrix (Fin a) (Fin b) ℚ} (h : DenMatrixCondition 1 A) : ∃ B, idealEqTop B = A := let ⟨q, _, l, k⟩ := h
  ⟨of fun i j => (A i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (Nat.dvd_one.1 ((by omega : q = 1) ▸ k i j))⟩
theorem subalgebraIffIdeal {n M : ℕ} {A : FlipCondition n ℤ} : expSym M A 1 ↔ ∃ B, idealEqTop A = 1 + (M : ℚ) • idealEqTop B := ⟨fun h => by
    choose B e using h
    exact ⟨of B, Matrix.ext fun i j => by simp [sub_eq_iff_eq_add'.1 (e i j), one_apply]⟩,
  fun ⟨B, e⟩ i j => ⟨B i j, Int.cast_injective (α := ℚ) (by simpa [one_apply, sub_eq_iff_eq_add'] using congrFun₂ e i j)⟩⟩
theorem gIdentity_30 {g g' s : FlipCondition D.n ℚ} {M : ℕ} (i : D.Hom D g) (e : g * g' = 1) (d' : DenMatrixCondition 1 g') (d : DenMatrixCondition 1 s) (k : g = 1 + (M : ℚ) • s) :
    ∃ γ ∈ D.subMembership M, isAlgebraicIff γ = g := by
  obtain ⟨⟨B, rfl⟩, S, rfl⟩ := zeroLocusSubsetClosure d', zeroLocusSubsetClosure d
  obtain ⟨A, rfl⟩ : ∃ A, idealEqTop A = g := ⟨1 + of fun i j => M * S i j, k ▸ Matrix.ext fun i j => by simp [one_apply]⟩
  have j : D.subsemiringDep D (idealEqTop A) := ⟨mvPolynomialIdentity.2 (.of_mul_eq_one _ e), rfl, i⟩
  replace e : A * B = 1 := injectiveMatrix_6 ((mulMemZmultiples _ _).trans (e.trans (Matrix.map_one _ Int.cast_zero Int.cast_one).symm))
  have z : ∀ x, idealEqTop (ad D.L ℤ x) = ad D.L ℚ (zeroLocusGt x) := fun x => Matrix.ext fun i j => by simp [ad, zeroLocusGt, Matrix.sum_apply, -zsmul_eq_mul]
  refine ⟨⟨A, B, e, mul_eq_one_comm.1 e⟩, ((canonicalHeights D M).1 _).2 ⟨⟨fun x => injectiveMatrix_6 ?_, ?_⟩, subalgebraIffIdeal.2 ⟨S, k⟩⟩, rfl⟩
  · rw [mulMemZmultiples, mulMemZmultiples, z, z, i.1]; exact congrArg (ad D.L ℚ · * _) (funext fun i => by simp [zeroLocusGt, mulVec, dotProduct])
  exact (congrArg (·.mulVec '' D.X) (Top.MulVecNegTopTheory.matrixEqCast_2 A)).symm.trans ((Set.image_subset_iff.2 i.2).antisymm (bijectiveSubsetMatrix j).2)
theorem subsemiringDep_4 {M : ℕ} (m : γ ∈ D.subMembership M) : D.subsemiringDep D (isAlgebraicIff γ) ∧ ∃ B, isAlgebraicIff γ = 1 + (M : ℚ) • idealEqTop B :=
  let a := ((canonicalHeights D M).1 γ).1 m; ⟨(canonicalHeights D M).2 γ a.1, subalgebraIffIdeal.1 a.2⟩
theorem invEqRightInvSubMembershipEq (γ : memPts n) : isAlgebraicIff γ * isAlgebraicIff γ⁻¹ = 1 ∧ isAlgebraicIff γ⁻¹ * isAlgebraicIff γ = 1 := idealIdentityIdentity γ
theorem mulIdentity_377 {A : Matrix (Fin D.n) (Fin H.n) ℚ} (e : isAlgebraicIff γ * A = A * isAlgebraicIff γ') : isAlgebraicIff γ⁻¹ * A = A * isAlgebraicIff γ'⁻¹ := by
  rw [← Matrix.mul_one (_ * A), ← (invEqRightInvSubMembershipEq γ').1, ← Matrix.mul_assoc, Matrix.mul_assoc _ A, ← e, ← Matrix.mul_assoc, (invEqRightInvSubMembershipEq γ).2,
    Matrix.one_mul]
theorem mulIdentity_398 {A : Matrix (Fin D.n) (Fin H.n) ℚ} {δ δ'} (e : isAlgebraicIff γ * A = A * isAlgebraicIff γ') (f : isAlgebraicIff δ * A = A * isAlgebraicIff δ') :
    isAlgebraicIff (γ * δ) * A = A * isAlgebraicIff (γ' * δ') := by
  rw [show isAlgebraicIff (γ * δ) = isAlgebraicIff γ * isAlgebraicIff δ from idealIdentityIdentity_2 _ _, show isAlgebraicIff (γ' * δ') = isAlgebraicIff γ' * isAlgebraicIff δ' from idealIdentityIdentity_2 _ _, Matrix.mul_assoc, f,
    ← Matrix.mul_assoc, e, Matrix.mul_assoc]
theorem matrixIdentity_242 {a b : ℕ} {A : FlipCondition a ℚ} {B : FlipCondition b ℚ} {C : Matrix (Fin a) (Fin b) ℚ} (e : A * C = C * B) (u) :
    matrixInProof_4 A *ᵥ matrixInProof_4 C *ᵥ u = matrixInProof_4 C *ᵥ matrixInProof_4 B *ᵥ u := by rw [mulVec_mulVec, mulVec_mulVec, ← mulIdentity_4, ← mulIdentity_4, e]
theorem arithmeticActionIdentity_9 (γ : memPts n) (u) : arithmeticAction γ u = matrixInProof_4 (isAlgebraicIff γ) *ᵥ u := congrArg (· *ᵥ u) (matrixEqIdealIdentity γ).symm
variable (D l) in
def ZcImpl : Submodule ℝ (MatrixMvPolynomialCondition D.n ℝ) where
  carrier := {z | matrixInProof_4 l *ᵥ z = z ∧ ∀ a, matrixInProof_4 l *ᵥ a = a → ⁅a, z⁆ = 0}
  add_mem' u v := ⟨by rw [mulVec_add, u.1, v.1], fun a e => by rw [lie_add, u.2 a e, v.2 a e, add_zero]⟩
  zero_mem' := ⟨mulVec_zero _, fun a _ => lie_zero a⟩
  smul_mem' _ _ u := ⟨by rw [mulVec_smul, u.1], fun a e => by rw [lie_smul, u.2 a e, smul_zero]⟩
theorem castRingHomIdentity (m : γ ∈ D.subMembership 3) (e : isAlgebraicIff γ * l = l * isAlgebraicIff γ) {x} (h : x ∈ subgroupRingAut D (matrixInProof_6 l)) {z} (a : z ∈ laurentSeries D.n) (b : z ∈ ZcImpl D l) :
    matrixInProof_4 (isAlgebraicIff γ) *ᵥ z = z := by
  obtain ⟨i, B, k⟩ := subsemiringDep_4 m
  have r := (subringMatrix_3 i).1
  have C := addBound_2 h.1
  have g : ∀ z ∈ ZcImpl D l, matrixInProof_4 (isAlgebraicIff γ) *ᵥ z ∈ ZcImpl D l := fun z b => ⟨by rw [← matrixIdentity_242 e, b.1], fun a f => by
    rw [← one_mulVec a, ← matrixEqOne, ← (invEqRightInvSubMembershipEq γ).1, mulIdentity_4, ← mulVec_mulVec]
    exact (colIdentityVecMulTransposeEq r _ _).symm.trans (by rw [b.2 _ (by rw [← matrixIdentity_242 (mulIdentity_377 e), f]), mulVec_zero])⟩
  have q : ∀ u, ∀ z ∈ ZcImpl D l, 𝐐[D, x] (matrixInProof_4 (isAlgebraicIff γ) *ᵥ u) (matrixInProof_4 (isAlgebraicIff γ) *ᵥ z) = 𝐐[D, x] u z := fun u z b => by
    rw [idealIdentityLieZeroEq ((g z b).2 x h.2), idealIdentityLieZeroEq (b.2 x h.2)]; exact congrArg _ (vecMulTransposeDotProductMulVecEq_3 r u z)
  induction o : ⌊𝐐[D, x] z z⌋₊ using Nat.strong_induction_on generalizing z with | _ o ih =>
  obtain ⟨w, w1Impl, w2Impl⟩ : ∃ w ∈ laurentSeries D.n, matrixInProof_4 (isAlgebraicIff γ) *ᵥ z - z = (3 : ℝ) • w := ⟨_, laurentSeriesMembership_3 B a, by
    rw [k, matrixIdentity_101, matrixEqOne, matrixIdentity_93, Top.MulVecNegTopTheory.matrixEqCast_2, add_mulVec, one_mulVec, add_sub_cancel_left, smul_mulVec]; simp⟩
  have submoduleExpSym : w ∈ ZcImpl D l := (smul_mem_iff _ three_ne_zero).1 (w2Impl ▸ sub_mem (g z b) b)
  by_contra d
  have p := C.invPosOutLt (x := z) fun o => d (by rw [o, mulVec_zero])
  have s := C.matrixGt_4 (matrixInProof_4 (isAlgebraicIff γ) *ᵥ z) z
  obtain ⟨j, t⟩ := mIdentity a a
  rw [w2Impl, matrixIdentity_39, q z z b] at s
  have := q z w submoduleExpSym
  rw [ih _ (o ▸ (Nat.floor_lt (C.valueNonneg_12 w)).2 (by
    rw [natCast_floor_eq_intCast_floor p.le, idealIdentityLieZeroEq (b.2 x h.2), t, ← Int.cast_neg, Int.floor_intCast, Int.cast_neg, ← t,
      ← idealIdentityLieZeroEq (b.2 x h.2)]; linarith)) w1Impl submoduleExpSym rfl, ← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub, w2Impl] at this
  exact d (sub_eq_zero.1 (by rw [w2Impl, C.valueEqZero_59 (x := w) (by simpa using this), smul_zero]))
def ZsImpl (D : Dt) (l : FlipCondition D.n ℚ) (W : ℕ) : Set (MatrixMvPolynomialCondition D.n ℝ) := {z | z ∈ laurentSeries D.n ∧ z ∈ ZcImpl D l ∧ -mvPolynomialIff D z z ≤ W}
theorem spanBound_9 {W' : ℕ} (w : W ≤ W') : span ℝ (ZsImpl D l W) ≤ span ℝ (ZsImpl D l W') :=
  span_mono fun _ a => ⟨a.1, a.2.1, a.2.2.trans (Nat.cast_le.2 w)⟩
variable (n W D H l φ ψ c q) in
structure StarIdentityConstantCoeffCondition : Prop where
  L : MulNeZeroMapMulCondition D H l φ ψ c q
  o : SubringLamCondition n W D
  o' : SubringLamCondition n W H
  d1 : DenMatrixCondition 1 φ
  sat : ∀ B : FlipCondition H.n ℚ, DenMatrixCondition 1 (φ * B) → DenMatrixCondition 1 B
  dp : DenMatrixCondition W ψ
  dl : DenMatrixCondition W l
  w1Impl : q ≤ W
  w2Impl : 1 ≤ W * q
  z : c ∈ span ℝ (ZsImpl D l W)
namespace StarIdentityConstantCoeffCondition
variable (I : StarIdentityConstantCoeffCondition n W D H l φ ψ c q)
include I
theorem mono {W' : ℕ} (w : W ≤ W') : StarIdentityConstantCoeffCondition n W' D H l φ ψ c q := ⟨I.L, I.o.mono w, I.o'.mono w, I.d1, I.sat, impDenIdentity I.dp w, impDenIdentity I.dl w,
  I.w1Impl.trans (Nat.cast_le.2 w), I.w2Impl.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 w) I.L.q0.le), spanBound_9 w I.z⟩
theorem subEqMul (m : γ ∈ D.subMembership 3) (e : isAlgebraicIff γ * l = l * isAlgebraicIff γ) : matrixInProof_4 (isAlgebraicIff γ) *ᵥ c = c :=
  (span_le (p := LinearMap.eqLocus (matrixInProof_4 (isAlgebraicIff γ)).mulVecLin .id)).2 (fun _ a => castRingHomIdentity m e (I.L.zModIff memConnectedComponentInMemMem) a.1 a.2.1) I.z
theorem finrankBound (m : γ ∈ D.subMembership 3) (e : isAlgebraicIff γ * l = l * isAlgebraicIff γ) : ∃ γ' ∈ H.subMembership 3, isAlgebraicIff γ * φ = φ * isAlgebraicIff γ' := by
  have Y := I.L
  have j := finrankLeMinpoly.1 Y.S.hom.2.1
  have fx : ∀ γ ∈ D.subMembership 3, isAlgebraicIff γ * l = l * isAlgebraicIff γ → ∀ x ∈ subgroupRingAut D (matrixInProof_6 l), matrixInProof_4 (isAlgebraicIff γ) *ᵥ x ∈ subgroupRingAut D (matrixInProof_6 l) := fun γ m e x a =>
    ⟨(subsemiringDep_4 m).1.2.2.2 x a.1, (matrixIdentity_242 e x).symm.trans (congrArg _ a.2)⟩
  have k : ∀ γ ∈ D.subMembership 3, isAlgebraicIff γ * l = l * isAlgebraicIff γ → isAlgebraicIff γ * φ = φ * (ψ * isAlgebraicIff γ * φ) := fun γ m e => mvPolynomialInProof_5 fun u => by
    obtain ⟨b, f⟩ := Y.all (A := isAlgebraicIff γ) (fun x a x' a' => Y.subMemSubmodule (fx γ m e x a) (fx γ m e x' a')) u
    simp only [← mulVec_mulVec, ← f, mulVecLin_apply]
    rw [mulVec_mulVec b ψ, Y.pairEqBase, one_mulVec]
  have k1Impl := k γ m e
  have k2Impl := k _ (inv_mem m) (mulIdentity_377 e)
  obtain ⟨i, B, b⟩ := subsemiringDep_4 m
  have s : ψ * isAlgebraicIff γ * φ = 1 + ((3 : ℕ) : ℚ) • (ψ * idealEqTop B * φ) := by
    rw [b, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Y.pairEqBase, Matrix.mul_smul, Matrix.smul_mul]
  refine (gIdentity_30 (g := ψ * isAlgebraicIff γ * φ) ⟨fun x => overEqLift j ?_, fun y a => ?_⟩ (overEqLift j (by
    rw [← Matrix.mul_assoc, ← k1Impl, Matrix.mul_assoc, ← k2Impl, ← Matrix.mul_assoc, (invEqRightInvSubMembershipEq γ).1, Matrix.one_mul, Matrix.mul_one]))
    (I.sat _ (k2Impl ▸ denIdentity (mvPolynomialMemCastRingHom _) I.d1)) (I.sat _ ?_) s).imp fun _ => And.imp_right fun a => k1Impl.trans (congrArg _ a.symm)
  · rw [← Matrix.mul_assoc, ← k1Impl, Matrix.mul_assoc, (Y.S.hom.2.2 x).1, ← Matrix.mul_assoc, i.2.2.1, Matrix.mul_assoc, k1Impl,
      ← Matrix.mul_assoc φ (ad _ _ _), (Y.S.hom.2.2 _).1, mulVec_mulVec, mulVec_mulVec, ← k1Impl, Matrix.mul_assoc _ φ, ← k1Impl]
  · obtain ⟨y', p, f⟩ := Y.surjectiveMulVec (fx γ m e _ (Y.zModIff a)).1 (fx γ m e _ (Y.zModIff a)).2
    rw [mulVec_add, I.subEqMul m e, add_left_inj, matrixIdentity_242 k1Impl] at f
    exact ((Y.residueIffSub _).symm.trans ((congrArg _ f).trans (Y.residueIffSub _)) ▸ p :)
  rw [s, b, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, add_right_inj, Matrix.smul_mul, Matrix.mul_smul] at k1Impl
  exact smul_right_injective _ (by norm_num) k1Impl ▸ denIdentity (mvPolynomialMemCastRingHom B) I.d1
theorem existsSubmoduleMatrix (m : y ∈ H.X) {k : ℕ} {S} (s : S ⊆ submoduleInProof_25 H y (W ^ k)) (h : y ∈ span ℝ S) : ∃ S' ⊆ submoduleInProof_25 D (matrixInProof_4 φ *ᵥ y + c) (W ^ (k + 1) : ℕ),
    matrixInProof_4 φ *ᵥ y + c ∈ span ℝ S' ∧ ((∀ a ∈ S, ∀ b ∈ S, ⁅a, b⁆ = 0) → ∀ a ∈ S', ∀ b ∈ S', ⁅a, b⁆ = 0) := by
  rw [Nat.cast_pow]
  refine ⟨(matrixInProof_4 φ).mulVecLin '' S ∪ ZsImpl D l W, Set.union_subset (Set.image_subset_iff.2 fun u a => pow_succ' (W : ℝ) k ▸ I.L.up I.d1 I.w1Impl (s a) m)
    fun z a => ⟨a.1, (idealIdentityLieZeroEq (a.2.1.2 _ (I.L.zModIff m).2)).trans_le (a.2.2.trans ((le1Impl I.o.starIdentity k).trans_eq (pow_one _)))⟩,
    add_mem (span_mono Set.subset_union_left (apply_mem_span_image_of_mem_span _ h)) (span_mono Set.subset_union_right I.z), fun k => ?_⟩
  rintro _ (⟨a, p, rfl⟩ | p) _ (⟨b, r, rfl⟩ | r)
  exacts [(I.L.evalIdentity_40 a b).symm.trans (by rw [k a p b r, mulVec_zero]), r.2.1.2 _ (I.L.rangeInclusionGen a), starIdentity_4 (p.2.1.2 _ (I.L.rangeInclusionGen b)), r.2.1.2 _ p.2.1.1]
end StarIdentityConstantCoeffCondition
theorem mvPolynomialEqAeval_2 (w : MemPtsSubMembershipCondition) (z : ContainsSpecialLinearCardCondition_4) (n : ℕ) : ∃ k, ∀ W D H l φ ψ c q, StarIdentityConstantCoeffCondition n W D H l φ ψ c q → ∀ y ∈ H.X,
    (submoduleAddSubmonoid H W y → submoduleAddSubmonoid D (W ^ k) (matrixInProof_4 φ *ᵥ y + c)) ∧ (submoduleAddSubmonoid D W (matrixInProof_4 φ *ᵥ y + c) → submoduleAddSubmonoid H (W ^ k) y) := by
  obtain ⟨c1, a⟩ := aevalIffEqSubmodule w z n
  obtain ⟨c2, b⟩ := existsSubmoduleSpan_2 w z n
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
theorem algebraicNumbersEqAlgebraic (l : D.n ≤ n) (t : 2 ≤ T) {p a b} (m : a ∈ D.X) (m' : b ∈ D.X) (u : submoduleResidueField D r p a) (v : submoduleResidueField D r p b) (z : r ^ 2 ≤ 1) :
    𝐐[D, b] (a - b) (a - b) ≤ T ^ (n * 3 + 7) * r ^ 2 := by
  have k := normLeHouse l t
  have n0 : (0 : ℝ) ≤ D.n := Nat.cast_nonneg _
  have f : ∀ a ∈ D.X, submoduleResidueField D r p a → ∀ v, 𝐐[D, p] v v ≤ 5 * T ^ n * 𝐐[D, a] v v := fun a m u v => (aevalIdentity_5 (addBound_2 m) p v).trans
    (mul_le_mul_of_nonneg_right (by
      have := (addBound_2 m).addIdentity_46 (p - a) a
      rw [sub_add_cancel, idealIdentity_4 a (p - a)] at this
      linarith [u.2, negMulNegMulAssocLe (yMemPts m)]) ((addBound_2 m).valueNonneg_12 v))
  have g1 := (f b m' v b).trans (mul_le_mul_of_nonneg_left ((negMulNegMulAssocLe (yMemPts m')).trans (powBoundInProof_40 l t)) (by positivity))
  have g2 := (f a m u (p - a)).trans (mul_le_mul_of_nonneg_left ((idealIdentity_4 _ _ _).trans_le u.2) (by positivity))
  have continuousLinearMapInProof := (aevalIdentity_5 (addBound_2 u.1) b (p - a)).trans (mul_le_mul (by nlinarith : _ ≤ 11 * (T ^ n * T ^ n)) g2 ((addBound_2 u.1).valueNonneg_12 _) (by positivity))
  have subgroupInProof_2 := (addBound_2 m').matrixGt_4 (p - b) (p - a)
  have decayLog := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 3) (by linarith : 1 ≤ T ^ n)) (sq_nonneg r)
  have liftExistsNatGe := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_two t 7) (by positivity : 0 ≤ (T ^ n) ^ 3 * r ^ 2)
  rw [sub_sub_sub_cancel_left, idealIdentity_4 b (p - b)] at subgroupInProof_2
  rw [pow_add, pow_mul]
  linarith [v.2, sq_nonneg r]
theorem isIntegralEqAdd (t : 2 ≤ W) {a b c i : ℕ} (p : a ≤ W ^ (i + 1)) (q : b ≤ W ^ (i + 1)) (u : c ≤ W ^ (i + 1)) (k : ℕ) :
    (a + b + c + 2) ^ k ≤ W ^ ((i + 3) * k) := by
  have : 2 ≤ W ^ (i + 1) := t.trans (Nat.le_self_pow i.succ_ne_zero W)
  have := Nat.mul_le_mul_left (W ^ (i + 1)) (Nat.mul_le_mul t t)
  exact pow_mul W _ k ▸ Nat.pow_le_pow_left (by rw [pow_succ, pow_succ, mul_assoc]; omega) k
theorem powBoundInProof_29 (t : 2 ≤ W) {a b : ℕ} (p : a ≤ W) (q : b ≤ W) (k : ℕ) : (a + b + 2) ^ k ≤ W ^ (3 * k) :=
  isIntegralEqAdd (i := 0) (c := 0) t (p.trans_eq (pow_one W).symm) (q.trans_eq (pow_one W).symm) (Nat.zero_le _) k
theorem yMemMatrix (h : SubsemiringDepMatrixCondition) (n : ℕ) : ∃ k, ∀ W D l y, SubringLamCondition n W D → D.subsemiringDep D l → DenMatrixCondition W l → y ∈ subgroupRingAut D (matrixInProof_6 l) →
    ∃ x ∈ subgroupRingAut D (matrixInProof_6 l), SecNilIsNilpotentSecData D (W ^ (k + 1)) x := let ⟨c, h⟩ := h n
  ⟨3 * c, fun W D l y o i d m => (h D W o.1 o.2.1 o.2.2.1 W l y i d m).imp fun _ a => ⟨a.1, mulLeMulOfNonnegRightCastLe a.2.1
    ((powBoundInProof_29 o.2.2.2 le_rfl le_rfl c).trans (Nat.pow_le_pow_right (by have := o.2.2.2; omega) (Nat.le_succ _)))⟩⟩
theorem existsImpSubsemiringDep (h : SubsemiringDepMatrixCondition) (n : ℕ) : ∃ k, ∀ W D, SubringLamCondition n W D → ∃ x, SecNilIsNilpotentSecData D (W ^ (k + 1)) x := (yMemMatrix h n).imp fun _ h W D o =>
  (h W D (isAlgebraicIff 1) _ o (subsemiringDep_4 (M := 3) (one_mem _)).1 (impDenIdentity (mvPolynomialMemCastRingHom _) (one_le_two.trans o.2.2.2))
    ⟨memConnectedComponentInMemMem, by rw [matrixEqIdealIdentity, idealIdentityEqOne, one_mulVec]⟩).imp fun _ a => a.2
theorem comapDistinct (w : MemPtsSubMembershipCondition) (h : SubsemiringDepMatrixCondition) (z : BinaryPolynomialTopCondition) (n : ℕ) : ∃ k, ∀ W D H l φ ψ c q Γ, StarIdentityConstantCoeffCondition n W D H l φ ψ c q → MatrixZModCondition D Γ W →
    ∃ Γ', MatrixZModCondition H Γ' (W ^ k) ∧ ∀ γ', γ' ∈ Γ' ↔ ∃ γ ∈ Γ, isAlgebraicIff γ * φ = φ * isAlgebraicIff γ' ∧ isAlgebraicIff γ * l = l * isAlgebraicIff γ := by
  obtain ⟨c0, s⟩ := constantCoeffEqAdd w n
  obtain ⟨c1, h⟩ := existsImpSubsemiringDep h n
  obtain ⟨c2, z⟩ := z n
  obtain ⟨c3Impl, w⟩ := w n
  obtain ⟨b, b1Impl, b2Impl⟩ : ∃ b, (c0 + 1 + 1) * n ≤ b + 1 ∧ 3 * c3Impl + (1 + (n * 3 + 7)) ≤ b := ⟨_, (le_max_left _ _).trans (Nat.le_succ _), le_max_right _ _⟩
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
