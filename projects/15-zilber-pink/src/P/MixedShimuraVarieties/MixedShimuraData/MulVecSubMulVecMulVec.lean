import P.MixedShimuraVarieties.MixedShimuraData.VEqZero

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura.S
open Matrix PureShimura PureShimura.L Set
open NormedSpace (exp)
variable {n m : ℕ} {D : Datum n} {L' : LieLattice m} {α : Matrix (Fin m) (Fin n) ℚ} {β : Matrix (Fin n) (Fin m) ℚ}
  {R : Type} [Field R] [CharZero R]

structure InrInlCondition_2 (D : Datum n) (L' : LieLattice m) (α : Matrix (Fin m) (Fin n) ℚ) (β : Matrix (Fin n) (Fin m) ℚ) : Prop where
  inv : α * β = 1
  b0Impl : subgroupEquiv_4 D ℚ * β = β
  ker : ∀ x, α *ᵥ x = 0 ↔ subgroupEquiv_4 D ℚ * ad D.L ℚ x = 0
  hom : ∀ x, α * ad D.L ℚ x = ad L' ℚ (α *ᵥ x) * α
theorem aevalEqCoeff {M : Matrix (Fin m) (Fin n) R} (h : ∀ x, subgroupEquiv_4 D R * ad D.L R x = 0 → M *ᵥ x = 0) : M * subgroupEquiv_4 D R = M := aEqB_2 fun v => by
  rw [← mulVec_mulVec, ← sub_eq_zero, ← mulVec_sub]
  exact h _ (by rw [subgroupEquivIdentity_7, mulVec_sub, (subgroupEquivEqBinaryPolynomial_2 (matrixEqZero_4 v)).1, sub_self, valueEqZero, zero_mul])
theorem countableLeIntermediateField (D : Datum n) : ∃ (m : ℕ) (L' : LieLattice m), ∃ α β, InrInlCondition_2 D L' α β := by
  obtain ⟨m, L', α, β, a, b, c⟩ := isHomogeneousEqEval (L := D.L) (LinearMap.ker (LinearMap.mulLeft ℚ (subgroupEquiv_4 D ℚ) ∘ₗ matrixInProof_14 D.L ℚ)) fun x y h => by
    change subgroupEquiv_4 D ℚ * ad D.L ℚ _ = 0 at *
    rw [mulIdentity_3, mul_sub, ← mul_assoc, ← mul_assoc, h, ← subgroupEquivIdentity_6, mul_assoc _ _ (ad _ _ y), h]; simp
  exact ⟨m, L', α, subgroupEquiv_4 D ℚ * β, by rw [← Matrix.mul_assoc, aevalEqCoeff fun x => (b x).2, a], by rw [← Matrix.mul_assoc, subgroupEquivIdentity_3], b, c⟩
namespace InrInlCondition_2
variable (A : InrInlCondition_2 D L' α β) {x y : MatrixMvPolynomialCondition n R}
include A
theorem mvPolynomialEqU (u : MatrixMvPolynomialCondition m R) : mvPolynomialInProof_5 R α *ᵥ mvPolynomialInProof_5 R β *ᵥ u = u := by rw [mulVec_mulVec, ← mvPolynomialIdentity_15, A.inv, mvPolynomialEqOne, one_mulVec]
theorem mvPolynomialMembership_19 (u : MatrixMvPolynomialCondition m R) : mvPolynomialInProof_5 R β *ᵥ u ∈ G D R 0 := by rw [← A.b0Impl, mvPolynomialIdentity_15, mvPolynomialEqSubgroupEquiv, ← mulVec_mulVec]; exact matrixEqZero_4 _
theorem yEqToCols : mvPolynomialInProof_5 R α *ᵥ x = 0 ↔ subgroupEquiv_4 D R * ad D.L R x = 0 :=
  ⟨fun h => mEqN fun φ => by
    rw [← mvPolynomialEqSubgroupEquiv, algebraMapEqMul_2, matrixIdentityMapNegEq, (A.ker _).1 (by rw [← castHomIdentity_2, h]; exact funext fun _ => φ.map_zero), Matrix.map_zero _ φ.map_zero],
  fun h => xEqZero_5 fun φ => by rw [castHomIdentity_2, A.ker, ← matrixIdentityMapNegEq, ← algebraMapEqMul_2, mvPolynomialEqSubgroupEquiv, h, Matrix.map_zero _ φ.map_zero]⟩
theorem mvPolynomialInProof_76 (x : MatrixMvPolynomialCondition n R) : mvPolynomialInProof_5 R α * ad D.L R x = ad L' R (mvPolynomialInProof_5 R α *ᵥ x) * mvPolynomialInProof_5 R α :=
  mEqN fun φ => by rw [algebraMapEqMul_2, algebraMapEqMul_3, matrixIdentityMapNegEq, matrixIdentityMapNegEq, castHomIdentity_2, A.hom]
theorem mvPolynomialIdentity_40 (x y : MatrixMvPolynomialCondition n R) : mvPolynomialInProof_5 R α *ᵥ ad D.L R x *ᵥ y = ad L' R (mvPolynomialInProof_5 R α *ᵥ x) *ᵥ mvPolynomialInProof_5 R α *ᵥ y := by
  rw [mulVec_mulVec, A.mvPolynomialInProof_76, ← mulVec_mulVec]
theorem mvPolynomialIdentity_75 : mvPolynomialInProof_5 R α * subgroupEquiv_4 D R = mvPolynomialInProof_5 R α := aevalEqCoeff fun _ => A.yEqToCols.2
theorem subringInProof_25 : mvPolynomialInProof_5 R α *ᵥ ofRealIdentity_3 R D.w = 0 := A.yEqToCols.2 (aEqB_2 fun v => by
  rw [subgroupEquivIdentity_7, (subgroupEquivEqBinaryPolynomial_2 finsuppStrictBound).1, ← mulVec_mulVec, ← W, iffSubmoduleMemIInf.1 (matrixEqZero_4 v)]; simp)
theorem existsMemPtsSubMembership (hx : x ∈ G D R 0) : mvPolynomialInProof_5 R α *ᵥ x = 0 ↔ ∀ y ∈ G D R 0, ad D.L R x *ᵥ y = 0 := by
  rw [A.yEqToCols, subgroupEquivIdentity_7, (subgroupEquivEqBinaryPolynomial_2 hx).1]
  exact ⟨fun h y m => by rw [← (subgroupEquivEqBinaryPolynomial_2 m).1, mulVec_mulVec, h, zero_mulVec], fun h => aEqB_2 fun v => by
    rw [← mulVec_mulVec, h _ (matrixEqZero_4 v), zero_mulVec]⟩
theorem mvPolynomialEqSubgroupEquiv_2 (x y : MatrixMvPolynomialCondition n R) :
    (mvPolynomialInProof_5 R α *ᵥ x) ⬝ᵥ isKillingDistinct L' R *ᵥ mvPolynomialInProof_5 R α *ᵥ y = (subgroupEquiv_4 D R * ad D.L R x * (subgroupEquiv_4 D R * ad D.L R y)).trace := by
  have q : subgroupEquiv_4 D R * ad D.L R y * mvPolynomialInProof_5 R β * mvPolynomialInProof_5 R α = subgroupEquiv_4 D R * ad D.L R y := aEqB_2 fun v => by
    have := congrArg (· *ᵥ y) (A.yEqToCols.1 (show mvPolynomialInProof_5 R α *ᵥ (v - mvPolynomialInProof_5 R β *ᵥ mvPolynomialInProof_5 R α *ᵥ v) = 0 by rw [mulVec_sub, A.mvPolynomialEqU, sub_self]))
    simp only [← mulVec_mulVec, zero_mulVec] at this ⊢
    rw [mulVecDotProductEq, mulVec_neg, neg_eq_zero, mulVec_sub, mulVec_sub, sub_eq_zero] at this
    exact this.symm
  rw [traceIdentity, ← q, ← Matrix.mul_assoc, trace_mul_comm _ (mvPolynomialInProof_5 R α)]
  refine congrArg _ (aEqB_2 fun u => ?_)
  simp only [← Matrix.mul_assoc, A.mvPolynomialIdentity_75]
  simp only [← mulVec_mulVec, A.mvPolynomialIdentity_40]
  rw [mulVec_mulVec _ (mvPolynomialInProof_5 R α), A.mvPolynomialIdentity_75, A.mvPolynomialIdentity_40, A.mvPolynomialEqU]
end InrInlCondition_2

theorem monicIdentity_3 {L : LieLattice n} {δ : FlipCondition n R} (d : ∀ y z, δ *ᵥ ad L R y *ᵥ z = ad L R (δ *ᵥ y) *ᵥ z + ad L R y *ᵥ δ *ᵥ z) {x u : MatrixMvPolynomialCondition n R}
    (hx : (δ ^ 3) *ᵥ x = -(δ *ᵥ x)) (hu : (δ ^ 3) *ᵥ u = -(δ *ᵥ u))
    (h : (δ ^ 3) *ᵥ ad L R x *ᵥ δ *ᵥ u = -(δ *ᵥ ad L R x *ᵥ δ *ᵥ u)) :
    (1 + (2 : R) • δ ^ 2) *ᵥ ad L R ((1 + (2 : R) • δ ^ 2) *ᵥ x) *ᵥ u = ad L R x *ᵥ (1 + (2 : R) • δ ^ 2) *ᵥ u := by
  simp only [pow_three, ← mulVec_mulVec] at hx hu
  simp only [pow_three, pow_two, ← mulVec_mulVec, d, mulVec_add, add_mulVec, one_mulVec, smul_mulVec, mulVec_smul, addIdentity_2, matrixMapSmulEq,
    hx, hu, mulVec_neg, matrixMapNegEq, neg_mulVec] at h ⊢
  linear_combination (norm := module) (4 / 3 : R) • h
theorem traceEqMul_2 {L : LieLattice n} (y : MatrixMvPolynomialCondition n R) : (isKillingDistinct L R * matrixInProof_21 L y)ᵀ = isKillingDistinct L R * matrixInProof_21 L y := by
  have := mulIdentity_13 (L := L) y
  simp only [matrixInProof_21, transpose_mul, transpose_add, transpose_one, two_smul, pow_two, matrixCastEq]
  linear_combination (norm := noncomm_ring) 2 * ((ad L R y)ᵀ * this - this * ad L R y)
variable {J J' J₀ d : MatrixMvPolynomialCondition n ℝ}
theorem subgroupEquivNeg (h : SubRelCondition D J) {x : MatrixMvPolynomialCondition n ℝ} (hx : x ∈ G D ℝ 0) (z : subgroupEquiv_4 D ℝ * ad D.L ℝ x ≠ 0) :
    (subgroupEquiv_4 D ℝ * ad D.L ℝ x * (subgroupEquiv_4 D ℝ * ad D.L ℝ (matrixInProof_21 D.L J *ᵥ x))).trace < 0 := by
  obtain ⟨H, e⟩ : ∃ H : FlipCondition n ℝ, ∀ v, H *ᵥ v = subgroupEquiv_4 D ℝ *ᵥ v - mapDomainEqDegree D ℝ (subgroupEquiv_4 D ℝ *ᵥ v) • ofRealIdentity_3 ℝ D.w :=
    ⟨(1 - vecMulVec (ofRealIdentity_3 ℝ D.w) _) * subgroupEquiv_4 D ℝ, fun v => by
      rw [← mulVec_mulVec, sub_mulVec, one_mulVec, vecMulVec_mulVec, op_smul_eq_smul, mapDomainEqDegree, dotProduct_comm]⟩
  have h0 : ∀ v, H *ᵥ v ∈ G D ℝ 0 := fun v => e v ▸ sub_mem (matrixEqZero_4 v) ((G D ℝ 0).smul_mem _ finsuppStrictBound)
  have h1 : ∀ y ∈ G D ℝ 0, subgroupEquiv_4 D ℝ * ad D.L ℝ y = ad D.L ℝ y * H ∧ H * (ad D.L ℝ y * H) = ad D.L ℝ y * H := fun y m =>
    ⟨aEqB_2 fun v => by rw [subgroupEquivIdentity_7, (subgroupEquivEqBinaryPolynomial_2 m).1, ← mulVec_mulVec, ← mulVec_mulVec, e, mulVec_sub, mulVec_smul, toPIdentitySubgroupEquivEq m]; simp,
      aEqB_2 fun v => by rw [← mulVec_mulVec, ← mulVec_mulVec, e, (subgroupEquivEqBinaryPolynomial_2 (addMembership_2 m (h0 v))).1, valueEqZero_154, zero_smul, sub_zero]⟩
  have mt : matrixInProof_21 D.L J *ᵥ x ∈ G D ℝ 0 := by
    rw [matrixInProof_21, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
    exact add_mem hx ((G D ℝ 0).smul_mem _ (addMembership_2 (j := 0) h.1 (addMembership_2 (j := 0) h.1 hx)))
  have h2 : matrixInProof_21 D.L J * (ad D.L ℝ (matrixInProof_21 D.L J *ᵥ x) * H) = ad D.L ℝ x * matrixInProof_21 D.L J * H := aEqB_2 fun v => by
    simp only [← mulVec_mulVec]
    exact monicIdentity_3 (arithmeticEqMvPolynomial J) (h.2.1 _ hx).1 (h.2.1 _ (h0 v)).1 (h.2.1 _ (addMembership_2 hx (addMembership_2 (j := 0) h.1 (h0 v)))).1
  refine LT.A.traceMemSpan (Q := -(Hᵀ * (isKillingDistinct D.L ℝ * matrixInProof_21 D.L J) * H) + (1 - H)ᵀ * (1 - H)) (PosDef.of_dotProduct_mulVec_pos ?_ fun v v0 => ?_) ?_ z
  · refine (conjTranspose_eq_transpose_of_trivial _).trans ?_
    rw [transpose_add, transpose_neg, transpose_mul, transpose_mul Hᵀ, traceEqMul_2, transpose_mul]; simp [mul_assoc]
  · rw [star_trivial, add_mulVec, neg_mulVec, dotProduct_add, dotProduct_neg, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec _ (1 - H)ᵀ,
      dotProduct_mulVec v, dotProduct_mulVec v, vecMul_transpose, vecMul_transpose]
    by_cases c : H *ᵥ v = 0
    · rw [sub_mulVec, c]
      simpa using (dotProduct_self_star_pos_iff (v := v)).2 v0
    · have := (h.2.1 _ (h0 v)).2 c (e v ▸ matrixInProof_78 (minAnalyticAt h) _)
      exact add_pos_of_pos_of_nonneg (neg_pos.2 this) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  · have a := congrArg transpose (h1 x hx).2
    have b := (h1 _ mt).2
    have c := mulIdentity_13 (L := D.L) x
    rw [(h1 x hx).1, (h1 _ mt).1]
    simp only [transpose_mul, transpose_sub, transpose_one] at a ⊢
    linear_combination (norm := noncomm_ring) -(a * (isKillingDistinct D.L ℝ * matrixInProof_21 D.L J * H + 1 - H)) - Hᵀ * c * matrixInProof_21 D.L J * H -
      Hᵀ * isKillingDistinct D.L ℝ * h2 - (Hᵀ * isKillingDistinct D.L ℝ * matrixInProof_21 D.L J + 1 - Hᵀ) * b
theorem InrInlCondition_2.pts (A : InrInlCondition_2 D L' α β) (h : SubRelCondition D J) : mvPolynomialInProof_5 ℝ α *ᵥ J ∈ PureShimura.pts L' := by
  refine ⟨aEqB_2 fun u => ?_, PosDef.of_dotProduct_mulVec_pos (congrArg (-·) (traceEqMul_2 _)) fun u u0 => ?_⟩
  · simpa only [pow_three, ← mulVec_mulVec, neg_mulVec, mulVec_neg, A.mvPolynomialIdentity_40, A.mvPolynomialEqU] using congrArg (mvPolynomialInProof_5 ℝ α *ᵥ ·) (h.2.1 _ (A.mvPolynomialMembership_19 u)).1
  · have := subgroupEquivNeg h (A.mvPolynomialMembership_19 u) fun z => u0 ((A.mvPolynomialEqU u).symm.trans (A.yEqToCols.2 z))
    rw [← A.mvPolynomialEqSubgroupEquiv_2] at this
    simpa only [star_trivial, neg_mulVec, dotProduct_neg, neg_pos, matrixInProof_21, pow_two, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec,
      mulVec_add (mvPolynomialInProof_5 ℝ α), mulVec_smul (mvPolynomialInProof_5 ℝ α), A.mvPolynomialIdentity_40, A.mvPolynomialEqU] using this

def addSubmonoidInProof (D : Datum n) (J χ : MatrixMvPolynomialCondition n ℝ) : Prop := ∀ v ∈ G D ℝ 1, v ≠ 0 → 0 < χ ⬝ᵥ ad D.L ℝ v *ᵥ ad D.L ℝ J *ᵥ v
theorem matrixEqExp {a a' : FlipCondition n ℝ} (ha : MvPolynomialIsHomogeneousCondition D.L a) (e : a * a' = 1) (w : a *ᵥ ofRealIdentity_3 ℝ D.w = ofRealIdentity_3 ℝ D.w) (f : ∀ s ∈ G D ℝ 2, a *ᵥ s = s)
    (h : SubRelCondition D J) : SubRelCondition D (a *ᵥ J) ∧ ∀ χ, addSubmonoidInProof D J χ → addSubmonoidInProof D (a *ᵥ J) χ := by
  have g : ∀ {b : FlipCondition n ℝ}, MvPolynomialIsHomogeneousCondition D.L b → b *ᵥ ofRealIdentity_3 ℝ D.w = ofRealIdentity_3 ℝ D.w → ∀ k, ∀ x ∈ G D ℝ k, b *ᵥ x ∈ G D ℝ k := fun hb w k x m => by
    rw [iffSubmoduleMemIInf, ← mulVec_smul, ← iffSubmoduleMemIInf.1 m, W, hb.colIdentity, w]
  have s : ∀ k, ∀ x ∈ G D ℝ k, ∃ y ∈ G D ℝ k, (x ≠ 0 → y ≠ 0) ∧ x = a *ᵥ y := fun k x m => by
    have : x = a *ᵥ a' *ᵥ x := by rw [mulVec_mulVec, e, one_mulVec]
    refine ⟨_, g (ha.fderivIdentity e) ?_ k x m, fun x0 z => x0 (by rw [this, z, mulVec_zero]), this⟩
    conv_lhs => rw [← w, mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec]
  have k : ∀ u v, (a *ᵥ u) ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ a *ᵥ v = u ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ v := fun u v => by
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, ha.isKillingDistinct e]
  have p : ∀ χ, addSubmonoidInProof D J χ → addSubmonoidInProof D (a *ᵥ J) χ := fun χ p v m v0 => by
    obtain ⟨y, my, y0Impl, rfl⟩ := s _ v m
    rw [← ha.colIdentity, ← ha.colIdentity, f _ (addMembership_2 my (addMembership_2 (j := 0) h.1 my))]
    exact p y my (y0Impl v0)
  obtain ⟨h0, h1, ⟨χ, h2⟩, h3⟩ := h
  refine ⟨⟨g ha w 0 J h0, fun x m => ?_, ⟨χ, fun v m => ⟨?_, p χ (fun v m => (h2 v m).2) v m⟩⟩, fun s m => ?_⟩, p⟩
  · obtain ⟨y, my, y0Impl, rfl⟩ := s _ x m
    refine ⟨?_, fun x0 q => ?_⟩
    · simpa only [pow_three, ← mulVec_mulVec, mulVec_neg, ha.colIdentity] using congrArg (a *ᵥ ·) (h1 y my).1
    · have := (h1 y my).2 (y0Impl x0) (by rw [← k, w, q])
      rw [← mulVec_mulVec, ← k] at this
      simpa only [pow_two, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, mulVec_add a, mulVec_smul a, ha.colIdentity] using this
  · obtain ⟨y, my, -, rfl⟩ := s _ v m
    simpa only [pow_two, ← mulVec_mulVec, smul_mulVec, mulVec_smul a, mulVec_neg, ha.colIdentity] using congrArg (a *ᵥ ·) (h2 y my).1
  · rw [← f s m, ← ha.colIdentity, h3 s m, mulVec_zero]
theorem expEqV {N : FlipCondition n ℝ} {v : MatrixMvPolynomialCondition n ℝ} (h : N *ᵥ v = 0) : exp N *ᵥ v = v := funext fun i => by
  have := LT.A.expIdentity_16 (φ := of fun i (_ : Fin 1) => v i) (M := 0) (N := N)
    ((Matrix.mul_zero _).trans (Matrix.ext fun i _ => (congrFun h i).symm))
  rw [NormedSpace.exp_zero, Matrix.mul_one] at this
  exact (congrFun (congrFun this i) 0).symm
abbrev affineHeightIdeal (D : Datum n) (J₀ : MatrixMvPolynomialCondition n ℝ) := connectedComponentIn {J | SubRelCondition D J} J₀
def SubmoduleParSubalgebraMatrixBindData (D : Datum n) (α : Matrix (Fin m) (Fin n) ℚ) (J₀ J : MatrixMvPolynomialCondition n ℝ) : Prop := (∀ χ, addSubmonoidInProof D J₀ χ → addSubmonoidInProof D J χ) ∧
  ∀ z ∈ G D ℝ 0, mvPolynomialInProof_5 ℝ α *ᵥ z = 0 → z ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ (J - J₀) = 0
theorem affineHeightIdeal.appIdentity_4 (h : J ∈ affineHeightIdeal D J₀) : SubRelCondition D J := connectedComponentIn_subset {J | SubRelCondition D J} J₀ h
namespace InrInlCondition_2
variable (A : InrInlCondition_2 D L' α β)
include A
theorem algebraMapIdentity_18 (h : SubRelCondition D J₀) : MapsTo (mvPolynomialInProof_5 ℝ α).mulVec (affineHeightIdeal D J₀) (PureShimura.hermitianDomain L' (mvPolynomialInProof_5 ℝ α *ᵥ J₀)) := fun _ m =>
  (isPreconnected_connectedComponentIn.image (mvPolynomialInProof_5 ℝ α).mulVec
    (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn (F := PureShimura.pts L')
    (mem_image_of_mem _ (mem_connectedComponentIn h)) (image_subset_iff.2 fun _ q => A.pts (affineHeightIdeal.appIdentity_4 q)) (mem_image_of_mem _ m)
theorem gEqInl (h : SubRelCondition D J₀) {y : MatrixMvPolynomialCondition m ℝ} (hy : y ∈ PureShimura.hermitianDomain L' (mvPolynomialInProof_5 ℝ α *ᵥ J₀)) : ∃ J ∈ affineHeightIdeal D J₀, mvPolynomialInProof_5 ℝ α *ᵥ J = y ∧ SubmoduleParSubalgebraMatrixBindData D α J₀ J := by
  obtain ⟨Z, -, -, rfl⟩ := (lieInProof_3 m L' _ (A.pts h)).2.2.2.2.2.1 y hy
  obtain ⟨Y, ContainsSpecialLinearPtsCondition, hMap_4, rfl⟩ : ∃ Y ∈ G D ℝ 0, mapDomainEqDegree D ℝ Y = 0 ∧ mvPolynomialInProof_5 ℝ α *ᵥ Y = Z := ⟨_, sub_mem (A.mvPolynomialMembership_19 Z) ((G D ℝ 0).smul_mem _ finsuppStrictBound),
    by rw [tailIdentity, matrixInProof_78 (minAnalyticAt h), mul_zero], by rw [mulVec_sub, mulVec_smul, A.subringInProof_25, A.mvPolynomialEqU, smul_zero, sub_zero]⟩
  have p := fun t : ℝ => matrixEqExp (a := exp (t • ad D.L ℝ Y)) (matrixMapSmulEq (L := D.L) t Y ▸ rangeEqExp _) (expEqOne_2 _)
    (expEqV (by rw [smul_mulVec, toPIdentitySubgroupEquivEq ContainsSpecialLinearPtsCondition]; simp)) (fun s m => expEqV (by rw [smul_mulVec, mulIdentity_77 (minAnalyticAt h) _ m, hMap_4]; simp)) h
  refine ⟨exp (ad D.L ℝ Y) *ᵥ J₀, (isPreconnected_range ((continuousGtExp (ad D.L ℝ Y)).matrix_mulVec
    (continuous_const (y := J₀)))).subset_connectedComponentIn ⟨0, by simp⟩ (range_subset_iff.2 fun t => (p t).1) ⟨1, by simp⟩,
    by rw [mulVec_mulVec, LT.A.expIdentity_16 (A.mvPolynomialInProof_76 Y), mulVec_mulVec], by simpa using (p 1).2, fun z z0 q => ?_⟩
  rw [mulVec_sub, dotProduct_sub, sub_eq_zero]
  conv_lhs => rw [← expEqV (N := ad D.L ℝ Y) (v := z) (by rw [mulVecDotProductEq, (A.existsMemPtsSubMembership z0).1 q Y ContainsSpecialLinearPtsCondition, neg_zero])]
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, (rangeEqExp Y).isKillingDistinct (expEqOne_2 _)]
theorem zeroLocusGt (h : SubRelCondition D J) (d0 : d ∈ G D ℝ 0) (q : mvPolynomialInProof_5 ℝ α *ᵥ d = 0) (a : ofRealIdentity_3 ℝ D.w ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ d = 0)
    (b : d ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ d = 0) : d = 0 := by_contra fun z => by
  have := (h.2.1 d d0).2 z ((traceIdentityTraceMulCommEq _ _).trans a)
  rw [← mulVec_mulVec, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVecDotProductEq J d, (A.existsMemPtsSubMembership d0).1 q J h.1] at this
  simp [b] at this
theorem expIdentity (h : SubRelCondition D J) (h' : SubRelCondition D J') (q : mvPolynomialInProof_5 ℝ α *ᵥ (J - J') = 0) : ad D.L ℝ (J - J') ^ 3 = -ad D.L ℝ (J - J') := by
  have z := (A.existsMemPtsSubMembership (sub_mem (S := Submodule ℝ _) h.1 h'.1)).1 q
  have c := congrArg (ad D.L ℝ) (z J h.1)
  have z2Impl : ∀ s ∈ G D ℝ 2, ad D.L ℝ (J - J') *ᵥ s = 0 := fun s m => by rw [subIdentity, sub_mulVec, h.2.2.2 s m, h'.2.2.2 s m, sub_zero]
  refine aEqB_2 fun v => ?_
  rw [← mulEqSubring (D := D) v]
  simp only [mulVec_add, neg_mulVec, z _ (matrixEqZero_4 v), z2Impl _ (prodEqMul v)]
  rw [pow_succ, ← mulVec_mulVec, ← mulVec_mulVec (BinaryPolynomialImpl D ℝ *ᵥ v), z _ (matrixEqZero_4 v), z2Impl _ (prodEqMul v), ← pow_succ]
  rw [mulIdentity_3, valueEqZero, subIdentity] at c
  have a1 := congrArg (ad D.L ℝ J *ᵥ ·) (h.2.2.1.choose_spec _ (matrixEqOne_4 v)).1
  have a2 := (h.2.2.1.choose_spec _ (addMembership_2 (j := 0) h'.1 (matrixEqOne_4 v))).1
  have a3 := congrArg (ad D.L ℝ J *ᵥ ·) (h'.2.2.1.choose_spec _ (matrixEqOne_4 v)).1
  have a4Impl := congrArg (ad D.L ℝ J' *ᵥ ·) (h'.2.2.1.choose_spec _ (matrixEqOne_4 v)).1
  rw [subIdentity]
  generalize ad D.L ℝ J = X, ad D.L ℝ J' = Y at *
  rw [show (X - Y) ^ (2 + 1) = X * X ^ 2 - (X ^ 2 * Y + X ^ 2 * Y + X ^ 2 * Y) + (X * Y ^ 2 + X * Y ^ 2 + X * Y ^ 2) - Y * Y ^ 2 by
    linear_combination (norm := noncomm_ring) 2 * (X * c) + c * X - 2 * (c * Y) - Y * c]
  simp only [sub_mulVec, add_mulVec, ← mulVec_mulVec, smul_mulVec, mulVec_smul, mulVec_neg, mulVec_zero] at *
  linear_combination (norm := module) (4 : ℝ)⁻¹ • (a1 - (3 : ℝ) • a2 + (3 : ℝ) • a3 - a4Impl)
theorem prodEqZero (h : SubRelCondition D J₀) (hJImpl : J ∈ affineHeightIdeal D J₀) : SubmoduleParSubalgebraMatrixBindData D α J₀ J := by
  obtain ⟨Q, e⟩ : ∃ Q : FlipCondition n ℝ, ∀ v x, v ⬝ᵥ Q *ᵥ x = (subgroupEquiv_4 D ℝ *ᵥ v - mvPolynomialInProof_5 ℝ β *ᵥ mvPolynomialInProof_5 ℝ α *ᵥ v) ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ x :=
    ⟨(subgroupEquiv_4 D ℝ - mvPolynomialInProof_5 ℝ β * mvPolynomialInProof_5 ℝ α)ᵀ * isKillingDistinct D.L ℝ, fun v x => by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, sub_mulVec, mulVec_mulVec]⟩
  obtain ⟨Λ, l⟩ := ((mvPolynomialInProof_5 ℝ α).mulVecLin.prod (Q.mulVecLin.prod (1 - subgroupEquiv_4 D ℝ).mulVecLin)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun x q => by
      obtain ⟨q1Impl, q2Impl, q3Impl⟩ : mvPolynomialInProof_5 ℝ α *ᵥ x = 0 ∧ Q *ᵥ x = 0 ∧ (1 - subgroupEquiv_4 D ℝ) *ᵥ x = 0 := 
        ⟨congrArg Prod.fst q, congrArg (·.2.1) q, congrArg (·.2.2) q⟩
      rw [sub_mulVec, one_mulVec, sub_eq_zero] at q3Impl
      exact A.zeroLocusGt h (q3Impl ▸ matrixEqZero_4 x) q1Impl (by simpa [q2Impl, A.subringInProof_25, subgroupEquivEqBinaryPolynomial_2 finsuppStrictBound, -mulVec_mulVec] using (e (ofRealIdentity_3 ℝ D.w) x).symm)
        (by simpa [q2Impl, q1Impl, ← q3Impl, -mulVec_mulVec] using (e x x).symm))
  let f := fun J => (1 + ad D.L ℝ (Λ (0, Q *ᵥ (J - J₀), 0)) ^ 2).det
  have k : ∀ J ∈ affineHeightIdeal D J₀, f J ≠ 0 → f J = 1 ∧ SubmoduleParSubalgebraMatrixBindData D α J₀ J := fun J m z => by
    obtain ⟨J', m', q, p⟩ := A.gEqInl h (A.algebraMapIdentity_18 h m)
    have d0 : J - J' ∈ G D ℝ 0 := sub_mem (S := Submodule ℝ _) (affineHeightIdeal.appIdentity_4 m).1 (affineHeightIdeal.appIdentity_4 m').1
    have q' : mvPolynomialInProof_5 ℝ α *ᵥ (J - J') = 0 := by rw [mulVec_sub, q, sub_self]
    have e1 : Q *ᵥ (J' - J₀) = 0 := dotProduct_self_eq_zero.1 ((e _ _).trans (p.2 _ (sub_mem (matrixEqZero_4 _) (A.mvPolynomialMembership_19 _))
      (by rw [mulVec_sub, A.mvPolynomialEqU, mulVec_mulVec, A.mvPolynomialIdentity_75, sub_self])))
    have e2 : Λ (0, Q *ᵥ (J - J₀), 0) = J - J' := (congrArg Λ (Prod.ext q'.symm (Prod.ext
      (show _ = Q *ᵥ (J - J') by rw [← sub_add_sub_cancel J J' J₀, mulVec_add, e1, add_zero])
      (show 0 = (1 - subgroupEquiv_4 D ℝ) *ᵥ (J - J') by rw [sub_mulVec, (subgroupEquivEqBinaryPolynomial_2 d0).1, one_mulVec, sub_self])))).trans (LinearMap.congr_fun l _)
    simp only [f, e2] at z ⊢
    have e3Impl : ad D.L ℝ (J - J') = 0 := ((isUnit_iff_isUnit_det _).2 z.isUnit).mul_left_eq_zero.1 (by
      linear_combination (norm := noncomm_ring) A.expIdentity (affineHeightIdeal.appIdentity_4 m) (affineHeightIdeal.appIdentity_4 m') q')
    exact ⟨by simp [e3Impl], sub_eq_zero.1 (A.zeroLocusGt h d0 q' (by simp [traceIdentity, e3Impl]) (by simp [traceIdentity, e3Impl])) ▸ p⟩
  have c : Continuous f := (continuous_const.add (((matrixInProof_14 D.L ℝ ∘ₗ Λ).continuous_of_finiteDimensional.comp (continuous_const.prodMk
    ((continuous_const.matrix_mulVec (continuous_id.sub continuous_const)).prodMk continuous_const))).pow 2)).matrix_det
  refine (k J hJImpl fun z => ?_).2
  obtain ⟨J', m, q⟩ := isPreconnected_connectedComponentIn.intermediate_value hJImpl (mem_connectedComponentIn h) c.continuousOn
    (show (2⁻¹ : ℝ) ∈ _ from ⟨by rw [z]; norm_num, by simp [f, Prod.mk_zero_zero, valueEqZero]; norm_num⟩)
  have := (k J' m (by rw [q]; norm_num)).1
  norm_num [q] at this
theorem bijectiveGtSmoothCurve (h : SubRelCondition D J₀) : BijOn (mvPolynomialInProof_5 ℝ α).mulVec (affineHeightIdeal D J₀) (PureShimura.hermitianDomain L' (mvPolynomialInProof_5 ℝ α *ᵥ J₀)) := by
  refine ⟨A.algebraMapIdentity_18 h, fun J m J' m' q => ?_, fun y hy => (A.gEqInl h hy).imp fun _ a => ⟨a.1, a.2.1⟩⟩
  have d0 : J - J' ∈ G D ℝ 0 := sub_mem (S := Submodule ℝ _) (affineHeightIdeal.appIdentity_4 m).1 (affineHeightIdeal.appIdentity_4 m').1
  have q' : mvPolynomialInProof_5 ℝ α *ᵥ (J - J') = 0 := by rw [mulVec_sub, q, sub_self]
  have k : ∀ z ∈ G D ℝ 0, mvPolynomialInProof_5 ℝ α *ᵥ z = 0 → z ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ (J - J') = 0 := fun z a b => by
    rw [← sub_sub_sub_cancel_right J J' J₀, mulVec_sub, dotProduct_sub, (A.prodEqZero h m).2 z a b, (A.prodEqZero h m').2 z a b, sub_zero]
  exact sub_eq_zero.1 (A.zeroLocusGt h d0 q' (k _ finsuppStrictBound A.subringInProof_25) (k _ d0 q'))
theorem uNeFinrank : α.rank = m :=
  le_antisymm (rank_le_height α) (by simpa [A.inv] using rank_mul_le_left α β)
end InrInlCondition_2
theorem aevalEqPolynomial : SubmoduleAnalyticOnNhdCondition := fun _ D J₀ h =>
  let ⟨m, L', α, _, A⟩ := countableLeIntermediateField D
  ⟨⟨m, L', _, A.pts h⟩, α, A.uNeFinrank, A.hom, fun _ hx => A.existsMemPtsSubMembership (R := ℚ) hx, rfl, A.bijectiveGtSmoothCurve h, fun _ hJImpl z z0 q =>
    (A.prodEqZero h hJImpl).2 _ (generalLinearGroupMembership (Rat.castHom ℝ) z0) ((mvPolynomialIdentity_34 α z).trans (funext fun i => by simp [q]))⟩
end MixedShimura.S
