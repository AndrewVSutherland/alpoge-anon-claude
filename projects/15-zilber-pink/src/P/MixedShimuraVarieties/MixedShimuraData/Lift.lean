import P.MixedShimuraVarieties.MixedShimuraData.ReLmMulVecNeg

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura.S
open Matrix Complex PureShimura PureShimura.L Set Filter Topology
open OptimalSubvarieties (matrixInProof_12)
variable {n m : ℕ} {D : Datum n} {y y₀ : MatrixMvPolynomialCondition n ℝ} {ξ δ : MatrixMvPolynomialCondition n ℂ}

def SubringPullCondition : Prop := ∀ n (D : Datum n) y₀, SubRelCondition D y₀ → ∃ (O : Set (MatrixMvPolynomialCondition n ℂ)) (Ψ : MatrixMvPolynomialCondition n ℂ → MatrixMvPolynomialCondition n ℂ), Convex ℝ O ∧ 0 ∈ O ∧ Ψ 0 = m₀ D y₀ ∧
  (∀ ξ ∈ O, ad D.L ℂ (m₀ D y₀) *ᵥ ξ = -ξ ∧ (∀ᶠ ζ in 𝓝 ξ, ad D.L ℂ (m₀ D y₀) *ᵥ ζ = -ζ → ζ ∈ O) ∧ AnalyticAt ℝ Ψ ξ ∧ subringInProof_7 D (m₀ D y₀) ξ (Ψ ξ)) ∧
  Ψ '' O = {μ | ∃ y ∈ affineHeightIdeal D y₀, ∃ v ∈ G D ℝ 1, ∃ s ∈ G D ℂ 2, μ = matrixMvPolynomial_3 D y v s}
section
variable {E F F' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] {w : E}
theorem analyticAtInProof_13 (T : F →ₗ[ℝ] F') {f : E → F} (h : AnalyticAt ℝ f w) : AnalyticAt ℝ (fun x => T (f x)) w :=
  ((LinearMap.toContinuousLinearMap T).analyticAt _).comp h
theorem analyticAtGt_56 (c : ℂ) {f : E → MatrixMvPolynomialCondition n ℂ} (h : AnalyticAt ℝ f w) : AnalyticAt ℝ (fun x => c • f x) w :=
  analyticAtInProof_13 ((LinearMap.lsmul ℂ _ c).restrictScalars ℝ) h
theorem analyticAtGt_8 (A : Matrix (Fin m) (Fin n) ℂ) {f : E → MatrixMvPolynomialCondition n ℂ} (h : AnalyticAt ℝ f w) : AnalyticAt ℝ (fun x => A *ᵥ f x) w :=
  analyticAtInProof_13 (A.mulVecLin.restrictScalars ℝ) h
theorem analyticAtGt_45 {f g : E → MatrixMvPolynomialCondition n ℂ} (h : AnalyticAt ℝ f w) (h' : AnalyticAt ℝ g w) : AnalyticAt ℝ (fun x => ad D.L ℂ (f x) *ᵥ g x) w :=
  analyticAt_pi_iff.2 fun i => Finset.univ.analyticAt_fun_sum fun j _ =>
    (analyticAtInProof_13 ((entryLinearMap ℂ ℂ i j ∘ₗ matrixInProof_14 D.L ℂ).restrictScalars ℝ) h).fun_mul (analyticAt_pi_iff.1 h' j)
theorem analyticAtGt_9 {k : E → FlipCondition n ℝ} (h : ∀ p q, AnalyticAt ℝ (fun y => k y p q) w) (h0 : (k w).det ≠ 0) (p q) :
    AnalyticAt ℝ (fun y => (k y)⁻¹ p q) w := by
  let R : Subring (E → ℝ) :=
    { carrier := {f | AnalyticAt ℝ f w}
      mul_mem' := AnalyticAt.mul
      add_mem' := AnalyticAt.add
      neg_mem' := AnalyticAt.neg
      one_mem' := analyticAt_const
      zero_mem' := analyticAt_const }
  let H : FlipCondition n R := Matrix.of fun p q => ⟨_, h p q⟩
  let e : E → R →+* ℝ := fun y => (Pi.evalRingHom (fun _ => ℝ) y).comp R.subtype
  have h1 : AnalyticAt ℝ (fun y => (k y).det) w := AnalyticAt.congr H.det.2 (Eventually.of_forall fun y => (e y).map_det H)
  refine ((h1.fun_inv h0).fun_mul (H.adjugate p q).2).congr (Eventually.of_forall fun y => ?_)
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact congrArg _ (congrFun (congrFun ((e y).map_adjugate H) p) q)
end
theorem analyticAtInProof_72 {L : LieLattice n} {b : MatrixMvPolynomialCondition n ℝ} (h : b ∈ fromBlocksIdentity L y) : AnalyticAt ℝ (primrecGtUnpair_2 L y) b := by
  have a : ∀ p q, AnalyticAt ℝ (fun x => ad L ℝ x p q) b := fun p q => analyticAtInProof_13 (entryLinearMap ℝ ℝ p q ∘ₗ matrixInProof_14 L ℝ) analyticAt_id
  exact analyticAt_pi_iff.2 fun i => Finset.univ.analyticAt_fun_sum fun j _ => (Finset.univ.analyticAt_fun_sum fun k _ =>
    (analyticAtGt_9 (k := fun x => 1 - ad L ℝ x) (fun p q => analyticAt_const.fun_sub (a p q)) (isUnitDet_10 h).ne_zero i k).fun_mul
      ((analyticAt_const (v := (1 : FlipCondition n ℝ) k j)).fun_add (a k j))).fun_mul (analyticAt_const (v := y j))
theorem reLmIdentity {L : LieLattice n} (e : ad L ℂ (comapIdentity y) *ᵥ ξ = -I • ξ) : PpImpl L y (reLm ∘ ξ) ∧ Lie.xiImpl L y (reLm ∘ ξ) = ξ := by
  rw [comapIdentityEqOfRealHom] at e
  have a : ad L ℝ y *ᵥ (reLm ∘ ξ) = imLm ∘ ξ := (matrixIdentity_441 reLm _ ξ).symm.trans ((congrArg (reLm ∘ ·) e).trans (funext fun i => by simp))
  have b : ad L ℝ y *ᵥ (imLm ∘ ξ) = -(reLm ∘ ξ) := (matrixIdentity_441 imLm _ ξ).symm.trans ((congrArg (imLm ∘ ·) e).trans (funext fun i => by simp))
  exact ⟨iffMatrixAddMulVec.2 (by rw [a, b]), by rw [Lie.xiImpl, Lie.colIdentity, a, ← xEqComapIdentity]⟩
theorem mvPolynomialEqComapIdentity_2 (α : Matrix (Fin m) (Fin n) ℚ) (y : MatrixMvPolynomialCondition n ℝ) : mvPolynomialInProof_5 ℂ α *ᵥ comapIdentity y = comapIdentity (mvPolynomialInProof_5 ℝ α *ᵥ y) := by
  rw [← matrixEqComapIdentity, ← mapMatrixEqMvPolynomial ofRealHom]; rfl
namespace InrInlCondition_2
variable {L' : LieLattice m} {α : Matrix (Fin m) (Fin n) ℚ} {β : Matrix (Fin n) (Fin m) ℚ} (A : InrInlCondition_2 D L' α β) (h : SubRelCondition D y₀)
include A
theorem polynomialEqMatrix (y : MatrixMvPolynomialCondition n ℝ) : mvPolynomialInProof_5 ℂ α *ᵥ m₀ D y = -I • comapIdentity (mvPolynomialInProof_5 ℝ α *ᵥ y) := by
  rw [m₀, mulVec_sub, mulVec_smul, mulVec_smul, A.subringInProof_25, mvPolynomialEqComapIdentity_2, smul_zero, sub_zero]
theorem mulEqDiagonal_2 (e : ad D.L ℂ (m₀ D y) *ᵥ ξ = -ξ) : ad L' ℂ (comapIdentity (mvPolynomialInProof_5 ℝ α *ᵥ y)) *ᵥ mvPolynomialInProof_5 ℂ α *ᵥ ξ = -I • mvPolynomialInProof_5 ℂ α *ᵥ ξ := by
  have := congrArg (fun x => I • mvPolynomialInProof_5 ℂ α *ᵥ x) e
  simpa [A.mvPolynomialIdentity_40, A.polynomialEqMatrix, matrixMapSmulEq, matrixMapNegEq, neg_mulVec, smul_mulVec, smul_smul, mulVec_neg, -mulVec_mulVec] using this
include h
theorem valueEqZero_873 (d0 : δ ∈ G D ℂ 0) (q : mvPolynomialInProof_5 ℂ α *ᵥ δ = 0) (p : ∀ z ∈ G D ℝ 0, mvPolynomialInProof_5 ℝ α *ᵥ z = 0 → comapIdentity z ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ δ = 0) : δ = 0 :=
  lEqZero fun f => by
    have a : mvPolynomialInProof_5 ℝ α *ᵥ (f ∘ δ) = 0 := by
      rw [← matrixIdentity_441, show matrixInProof_12 (mvPolynomialInProof_5 ℝ α) = mvPolynomialInProof_5 ℂ α from mapMatrixEqMvPolynomial ofRealHom α, q]; exact funext fun _ => f.map_zero
    have b : ∀ z ∈ G D ℝ 0, mvPolynomialInProof_5 ℝ α *ᵥ z = 0 → z ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ (f ∘ δ) = 0 := fun z u v => by
      rw [← matrixIdentity_441, ← f.map_zero, ← p z u v, ofRealIdentity_10]
      simp [dotProduct, comapIdentity, matrixInProof_12, ← real_smul]
    exact A.zeroLocusGt h (matrixIdentityMatrixMem f d0) a (b _ finsuppStrictBound A.subringInProof_25) (b _ (matrixIdentityMatrixMem f d0) a)
theorem powerSeries (hy : y ∈ affineHeightIdeal D y₀) (x0 : ξ ∈ G D ℂ 0) (e : ad D.L ℂ (m₀ D y₀) *ᵥ ξ = -ξ) (b : reLm ∘ (mvPolynomialInProof_5 ℂ α *ᵥ ξ) ∈ fromBlocksIdentity L' (mvPolynomialInProof_5 ℝ α *ᵥ y₀))
    (q : mvPolynomialInProof_5 ℝ α *ᵥ y = primrecGtUnpair_2 L' (mvPolynomialInProof_5 ℝ α *ᵥ y₀) (reLm ∘ (mvPolynomialInProof_5 ℂ α *ᵥ ξ))) : subringInProof_7 D (m₀ D y₀) ξ (m₀ D y) := by
  have a := subMemSubmoduleMem (affineHeightIdeal.appIdentity_4 hy)
  have k := sub_mem a (add_mem (subMemSubmoduleMem h) x0)
  refine sub_eq_zero.1 (A.valueEqZero_873 h (sub_mem (mulVecMulVecMulVecSmulMem a k) k) ?_ fun z z0 z1Impl => ?_)
  · have := comapIdentityIdentity_16 (D := ⟨m, L', _, A.pts h⟩) (A.pts h) b
    rw [← q, (reLmIdentity (A.mulEqDiagonal_2 e)).2, Dt.ofRealIdentity_2] at this
    rw [mulVec_sub, A.mvPolynomialIdentity_40, show mvPolynomialInProof_5 ℂ α *ᵥ (m₀ D y - (m₀ D y₀ + ξ)) = -I • (comapIdentity (mvPolynomialInProof_5 ℝ α *ᵥ y) - (comapIdentity (mvPolynomialInProof_5 ℝ α *ᵥ y₀) + I • mvPolynomialInProof_5 ℂ α *ᵥ ξ)) by
      rw [mulVec_sub, mulVec_add, A.polynomialEqMatrix, A.polynomialEqMatrix, smul_sub, smul_add, smul_smul]; simp, A.polynomialEqMatrix, matrixMapSmulEq, smul_mulVec, mulVec_smul, this,
      smul_smul (-I) I]
    simp
  · have c : ∀ a ∈ G D ℂ 0, ∀ b, comapIdentity z ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ ad D.L ℂ a *ᵥ b = 0 := fun a u b => by
      rw [← neg_eq_zero, ← vecMulTransposeDotProductMulVecEq, mulVecDotProductEq, (A.existsMemPtsSubMembership (mvPolynomialDistBound z0)).1 (by rw [mvPolynomialEqComapIdentity_2, z1Impl, comapIdentityEqZero_3]) a u]; simp
    rw [mulVec_sub, dotProduct_sub, c _ a, show m₀ D y - (m₀ D y₀ + ξ) = -I • comapIdentity (y - y₀) + ad D.L ℂ (m₀ D y₀) *ᵥ ξ by
      rw [e, m₀, m₀, show comapIdentity (y - y₀) = comapIdentity y - comapIdentity y₀ from map_sub (ofRealAmToLinearMap n) _ _]; module, mulVec_add, dotProduct_add, c _ (subMemSubmoduleMem h),
      mulVec_smul, dotProduct_smul, ← LT.A.comapIdentityIdentity_13, (A.prodEqZero h hy).2 z z0 z1Impl]
    simp
theorem bijectiveKer : ∃ γ : MatrixMvPolynomialCondition m ℝ →ₗ[ℝ] MatrixMvPolynomialCondition n ℝ, ∀ y ∈ affineHeightIdeal D y₀, y₀ + γ (mvPolynomialInProof_5 ℝ α *ᵥ y - mvPolynomialInProof_5 ℝ α *ᵥ y₀) = y := by
  let S : Submodule ℝ (MatrixMvPolynomialCondition n ℝ) := G D ℝ 0 ⊓
    { carrier := {d | ∀ z ∈ G D ℝ 0, mvPolynomialInProof_5 ℝ α *ᵥ z = 0 → z ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ d = 0}
      add_mem' := fun a b z u v => by rw [mulVec_add, dotProduct_add, a z u v, b z u v, add_zero]
      zero_mem' := fun _ _ _ => by simp
      smul_mem' := fun _ _ a z u v => by rw [mulVec_smul, dotProduct_smul, a z u v, smul_zero] }
  obtain ⟨γ, l⟩ := ((mvPolynomialInProof_5 ℝ α).mulVecLin ∘ₗ S.subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun d q =>
    Subtype.ext (A.zeroLocusGt h d.2.1 q (d.2.2 _ finsuppStrictBound A.subringInProof_25) (d.2.2 _ d.2.1 q)))
  exact ⟨S.subtype ∘ₗ γ, fun y q => by
    rw [← mulVec_sub, ← eq_sub_iff_add_eq']
    exact congrArg Subtype.val (LinearMap.congr_fun l ⟨y - y₀, sub_mem (S := Submodule ℝ _) (affineHeightIdeal.appIdentity_4 q).1 h.1, (A.prodEqZero h q).2⟩)⟩
end InrInlCondition_2
def lift (D : Datum n) (y : MatrixMvPolynomialCondition n ℝ) (ξ : MatrixMvPolynomialCondition n ℂ) : MatrixMvPolynomialCondition n ℂ :=
  let v := ((-2 : ℝ) • reLm : ℂ →ₗ[ℝ] ℝ) ∘ (ad D.L ℂ (m₀ D y) *ᵥ colIdentityMemValuationSubring D ℂ *ᵥ ξ)
  matrixMvPolynomial_3 D y v (BinaryPolynomialImpl D ℂ *ᵥ ξ - (2 : ℂ)⁻¹ • ad D.L ℂ (comapIdentity v) *ᵥ colIdentityMemValuationSubring D ℂ *ᵥ ξ)
theorem analyticAtGtLift {f : MatrixMvPolynomialCondition n ℂ → MatrixMvPolynomialCondition n ℝ} (h : AnalyticAt ℝ f ξ) : AnalyticAt ℝ (fun x => lift D (f x) x) ξ := by
  have a : AnalyticAt ℝ (fun x => m₀ D (f x)) ξ := (analyticAtGt_56 _ (analyticAtInProof_13 (ofRealAmToLinearMap n) h)).fun_sub analyticAt_const
  have b := analyticAtGt_8 (colIdentityMemValuationSubring D ℂ) (analyticAt_id (z := ξ))
  have c := analyticAtInProof_13 (ofRealAmToLinearMap n ∘ₗ ((-2 : ℝ) • reLm).compLeft _) (analyticAtGt_45 (D := D) a b)
  have d := (a.fun_add (analyticAtGt_45 (D := D) c a)).fun_add (analyticAtGt_56 2⁻¹ (analyticAtGt_45 (D := D) c (analyticAtGt_45 (D := D) c a)))
  simp only [lift, comapIdentityIdentity_20, e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
  exact d.fun_add (analyticAtGt_45 ((analyticAtGt_8 _ analyticAt_id).fun_sub (analyticAtGt_56 _ (analyticAtGt_45 c b))) d)
theorem sMemEval : SubringPullCondition := fun n D y₀ h => by
  obtain ⟨m, L', α, β, A⟩ := countableLeIntermediateField D
  obtain ⟨γ, g⟩ := A.bijectiveKer h
  obtain ⟨χ, p⟩ := h.2.2.1
  replace p : addSubmonoidInProof D y₀ χ := fun v q => (p v q).2
  have P := A.pts h
  let b : MatrixMvPolynomialCondition n ℂ →ₗ[ℝ] MatrixMvPolynomialCondition m ℝ := reLm.compLeft _ ∘ₗ (mvPolynomialInProof_5 ℂ α).mulVecLin.restrictScalars ℝ
  have b0Impl : ∀ ξ, reLm ∘ (mvPolynomialInProof_5 ℂ α *ᵥ subgroupEquiv_4 D ℂ *ᵥ ξ) = b ξ := fun ξ => by rw [mulVec_mulVec, A.mvPolynomialIdentity_75]; rfl
  have k : ∀ ξ, b ξ ∈ fromBlocksIdentity L' (mvPolynomialInProof_5 ℝ α *ᵥ y₀) → ∃ y ∈ affineHeightIdeal D y₀, mvPolynomialInProof_5 ℝ α *ᵥ y = primrecGtUnpair_2 L' (mvPolynomialInProof_5 ℝ α *ᵥ y₀) (b ξ) := fun ξ q =>
    (A.bijectiveGtSmoothCurve h).surjOn ((isClosedIdentity P).1.ge ⟨_, q, rfl⟩)
  have hvImpl : ∀ y ∈ affineHeightIdeal D y₀, ∀ ξ, _ ∈ G D ℝ 1 := fun y q ξ => matrixIdentityMatrixMem ((-2 : ℝ) • reLm) (mulVecMulVecMulVecSmulMem (subMemSubmoduleMem (affineHeightIdeal.appIdentity_4 q)) (matrixEqOne_4 ξ))
  have hs := fun y q ξ => sub_mem (prodEqMul ξ) (Submodule.smul_mem _ (2 : ℂ)⁻¹ (mulVecMulVecMulVecSmulMem_2 (mvPolynomialDistBound (hvImpl y q ξ)) (matrixEqOne_4 ξ)))
  refine ⟨{ξ | ad D.L ℂ (m₀ D y₀) *ᵥ ξ = -ξ} ∩ b ⁻¹' fromBlocksIdentity L' (mvPolynomialInProof_5 ℝ α *ᵥ y₀),
    fun ξ => lift D (y₀ + γ (primrecGtUnpair_2 L' (mvPolynomialInProof_5 ℝ α *ᵥ y₀) (b ξ) - mvPolynomialInProof_5 ℝ α *ᵥ y₀)) ξ, Convex.inter (fun u a v c s t _ _ _ => ?_)
    (convexInProof.linear_preimage b), ⟨by simp, by simpa using (matrixEqZero_24 P).1⟩, ?_, fun ξ q => ⟨q.1, ?_, analyticAtGtLift (analyticAt_const.fun_add
      (analyticAtInProof_13 γ (((analyticAtInProof_72 q.2).comp (analyticAtInProof_13 b analyticAt_id)).fun_sub analyticAt_const))), ?_⟩, subset_antisymm ?_ ?_⟩
  · rw [mem_ofPred, mulVec_add, mulVec_smul, mulVec_smul, a, c, smul_neg, smul_neg, neg_add]
  · simp only [map_zero, ← (matrixEqZero_24 P).2, sub_self, add_zero, lift, mulVec_zero, smul_zero]
    rw [show _ ∘ (0 : MatrixMvPolynomialCondition n ℂ) = 0 from funext fun _ => map_zero _, addIdentity_282 h (zero_mem _), add_zero]
  · filter_upwards [b.continuous_of_finiteDimensional.continuousAt.preimage_mem_nhds (xMembership_20 (D := ⟨m, L', _, P⟩) P q.2)]
      with ζ a e using ⟨e, a (reLmIdentity (A.mulEqDiagonal_2 e)).1⟩
  · obtain ⟨y, a, e⟩ := k ξ q.2
    obtain ⟨e0, e1⟩ := idealInProof_3 (subMemSubmoduleMem h) q.1
    have t := A.powerSeries h a (matrixEqZero_4 ξ) e0 (b0Impl ξ ▸ q.2) (b0Impl ξ ▸ e)
    have := T2Impl h (affineHeightIdeal.appIdentity_4 a) (matrixEqZero_4 ξ) e0 t (hvImpl y a ξ) (hs y a ξ) (comapIdentityEqU h (affineHeightIdeal.appIdentity_4 a) (matrixEqZero_4 ξ) e0 t p ((A.prodEqZero h a).1 χ p) (matrixEqOne_4 ξ) e1)
    rw [sub_add_cancel, mulEqSubring] at this
    simp only [← e, g y a]
    exact this
  · rintro _ ⟨ξ, q, rfl⟩
    obtain ⟨y, a, e⟩ := k ξ q.2
    exact ⟨y, a, _, hvImpl y a ξ, _, hs y a ξ, by simp only [← e, g y a]; rfl⟩
  rintro _ ⟨y, a, v, c, s, d, rfl⟩
  obtain ⟨u, u1, primrecGtUnpair⟩ := (isClosedIdentity P).1.le (A.algebraMapIdentity_18 h a)
  obtain ⟨ξ, x0, e, f⟩ : ∃ ξ ∈ G D ℂ 0, ad D.L ℂ (m₀ D y₀) *ᵥ ξ = -ξ ∧ reLm ∘ (mvPolynomialInProof_5 ℂ α *ᵥ ξ) = u := by
    have z := lieIdentity_2 (D := ⟨m, L', _, P⟩) u1.1
    have i := A.mvPolynomialMembership_19 (Lie.xiImpl L' (mvPolynomialInProof_5 ℝ α *ᵥ y₀) u)
    refine ⟨noncommRing (ad D.L ℂ (m₀ D y₀)) *ᵥ mvPolynomialInProof_5 ℂ β *ᵥ Lie.xiImpl L' (mvPolynomialInProof_5 ℝ α *ᵥ y₀) u, ?_, by rw [mulVec_mulVec, mulIdentity_385 (mulIdentity_759 h), neg_mulVec],
      .trans (congrArg (reLm ∘ ·) (?_ : _ = Lie.xiImpl L' (mvPolynomialInProof_5 ℝ α *ᵥ y₀) u)) (lieEqB (D := ⟨m, L', _, P⟩) (mvPolynomialInProof_5 ℝ α *ᵥ y₀) u)⟩
    · rw [noncommRing, smul_mulVec, sub_mulVec, ← mulVec_mulVec]
      exact Submodule.smul_mem _ _ (sub_mem (mulVecMulVecMulVecSmulMem (subMemSubmoduleMem h) (mulVecMulVecMulVecSmulMem (subMemSubmoduleMem h) i)) (mulVecMulVecMulVecSmulMem (subMemSubmoduleMem h) i))
    · simp only [Dt.ofRealIdentity_2] at z
      simp only [noncommRing, smul_mulVec, sub_mulVec, ← mulVec_mulVec, mulVec_smul, mulVec_sub, A.mvPolynomialIdentity_40, A.polynomialEqMatrix, A.mvPolynomialEqU, matrixMapSmulEq, z]
      match_scalars; ring_nf; simp; norm_num
  obtain ⟨t1, t2, t3Impl⟩ := LieCastCondition h (affineHeightIdeal.appIdentity_4 a) x0 e (A.powerSeries h a x0 e (f ▸ u1) (f ▸ primrecGtUnpair.symm)) (mvPolynomialDistBound c)
  have univPiFinset := add_mem d (Submodule.smul_mem _ (2 : ℂ)⁻¹ (mulVecMulVecMulVecSmulMem_2 (mvPolynomialDistBound c) t1))
  obtain ⟨p0, p1, p2⟩ := toPIdentity x0 t1 univPiFinset
  have ltOfLeOfNeSubAddCancel := (b0Impl _).symm.trans ((congrArg (fun x => reLm ∘ (mvPolynomialInProof_5 ℂ α *ᵥ x)) p0).trans f)
  refine ⟨_, ⟨?_, (congrArg (· ∈ _) ltOfLeOfNeSubAddCancel).mpr u1⟩, ?_⟩
  · rw [mem_ofPred, mulVec_add, mulVec_add _ ξ, e, t2, coeffIdentity_3 h univPiFinset]; abel
  · simp only [ltOfLeOfNeSubAddCancel, primrecGtUnpair, g y a, lift, p1, p2, t3Impl, reLmEqV (affineHeightIdeal.appIdentity_4 a) c, add_sub_cancel_right]
end MixedShimura.S
