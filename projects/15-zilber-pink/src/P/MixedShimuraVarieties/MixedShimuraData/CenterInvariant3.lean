import P.MixedShimuraVarieties.MixedShimuraData.AddSubmonoidGrp
import P.MixedShimuraVarieties.MixedShimuraData.StarDetOneAddMulComm
import P.MixedShimuraVarieties.LieAlgebraLifts.SubMembershipValuationPrimes

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura.SeparatingForms
open Matrix Complex PureShimura PureShimura.L MixedShimura.S Set Filter Topology
open OptimalSubvarieties (eeImpl matrixInProof_12)
section
variable {ι κ κ' realInProof_77 : Type} {𝓡 : Subalgebra ℂ (ι → ℂ)} {M M' : ι → Matrix κ κ' ℂ} {v v' : ι → κ → ℂ}
def IdealInrInlCondition (𝓡 : Subalgebra ℂ (ι → ℂ)) (M : ι → Matrix κ κ' ℂ) : Prop := ∀ i j, (fun x => M x i j) ∈ 𝓡
def mvPolynomialAeval_5 (𝓡 : Subalgebra ℂ (ι → ℂ)) (v : ι → κ → ℂ) : Prop := ∀ i, (fun x => v x i) ∈ 𝓡
theorem coeffEqSupport (z : ℂ) : (fun _ => z) ∈ 𝓡 := 𝓡.algebraMap_mem z
theorem sumIdentity_5 {s : Finset κ} {f : κ → ι → ℂ} (h : ∀ i, f i ∈ 𝓡) : (fun x => ∑ i ∈ s, f i x) ∈ 𝓡 := Finset.sum_fn s f ▸ sum_mem fun i _ => h i
theorem IdealInrInlCondition.c (A : Matrix κ κ' ℂ) : IdealInrInlCondition 𝓡 fun _ => A := fun _ _ => coeffEqSupport _
theorem mvPolynomialAeval_5.c (A : κ → ℂ) : mvPolynomialAeval_5 𝓡 fun _ => A := fun _ => coeffEqSupport _
theorem IdealInrInlCondition.algebraicIndependentEqZero (h : IdealInrInlCondition 𝓡 M) : IdealInrInlCondition 𝓡 fun x => (M x)ᵀ := fun i j => h j i
theorem IdealInrInlCondition.add (h : IdealInrInlCondition 𝓡 M) (h' : IdealInrInlCondition 𝓡 M') : IdealInrInlCondition 𝓡 fun x => M x + M' x := fun i j => add_mem (h i j) (h' i j)
theorem IdealInrInlCondition.smImpl (h : IdealInrInlCondition 𝓡 M) (c : ℂ) : IdealInrInlCondition 𝓡 fun x => c • M x := fun i j => mul_mem (coeffEqSupport c) (h i j)
theorem mvPolynomialAeval_5.add (h : mvPolynomialAeval_5 𝓡 v) (h' : mvPolynomialAeval_5 𝓡 v') : mvPolynomialAeval_5 𝓡 fun x => v x + v' x := fun i => add_mem (h i) (h' i)
theorem mvPolynomialAeval_5.intermediateFieldGt (h : mvPolynomialAeval_5 𝓡 v) (h' : mvPolynomialAeval_5 𝓡 v') : mvPolynomialAeval_5 𝓡 fun x => v x - v' x := fun i => sub_mem (h i) (h' i)
theorem mvPolynomialAeval_5.smImpl (h : mvPolynomialAeval_5 𝓡 v) (c : ℂ) : mvPolynomialAeval_5 𝓡 fun x => c • v x := fun i => mul_mem (coeffEqSupport c) (h i)
theorem mvPolynomialAeval_5.ad {n : ℕ} (L : LieLattice n) {v : ι → MatrixMvPolynomialCondition n ℂ} (h : mvPolynomialAeval_5 𝓡 v) : IdealInrInlCondition 𝓡 fun x => ad L ℂ (v x) := fun i j => by
  simp only [PureShimura.ad, Matrix.sum_apply]; exact sumIdentity_5 fun l => mul_mem (h l) (coeffEqSupport _)
variable [Fintype κ']
theorem IdealInrInlCondition.mul {N : ι → Matrix κ' realInProof_77 ℂ} (h : IdealInrInlCondition 𝓡 M) (h' : IdealInrInlCondition 𝓡 N) : IdealInrInlCondition 𝓡 fun x => M x * N x := fun i j => sumIdentity_5 fun l => mul_mem (h i l) (h' l j)
theorem IdealInrInlCondition.valuationStrictBound {u : ι → κ' → ℂ} (h : IdealInrInlCondition 𝓡 M) (h' : mvPolynomialAeval_5 𝓡 u) : mvPolynomialAeval_5 𝓡 fun x => M x *ᵥ u x := fun i => sumIdentity_5 fun l => mul_mem (h i l) (h' l)
variable [DecidableEq κ'] {N : ι → Matrix κ' κ' ℂ}
theorem IdealInrInlCondition.det (h : IdealInrInlCondition 𝓡 N) : (fun x => (N x).det) ∈ 𝓡 := by
  simp only [det_apply']
  exact sumIdentity_5 fun σ => mul_mem (coeffEqSupport _) (Finset.prod_fn Finset.univ (fun i x => N x (σ i) i) ▸ prod_mem fun i _ => h _ i)
theorem IdealInrInlCondition.fderivIdentity (h : IdealInrInlCondition 𝓡 N) (d : (fun x => (N x).det⁻¹) ∈ 𝓡) : IdealInrInlCondition 𝓡 fun x => (N x)⁻¹ := fun i j => by
  have : IdealInrInlCondition 𝓡 fun x => (N x).updateRow j (Pi.single i 1) := fun p q => by
    simp only [updateRow_apply]
    split_ifs
    exacts [coeffEqSupport _, h p q]
  rw [show (fun x => (N x)⁻¹ i j) = fun x => (N x).det⁻¹ * ((N x).updateRow j (Pi.single i 1)).det from funext fun x => by
    rw [Matrix.inv_def, Matrix.smul_apply, adjugate_apply, Ring.inverse_eq_inv', smul_eq_mul]]
  exact mul_mem d this.det
def analyticAtGtPolynomial {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (x : X) : Subalgebra ℂ (X → ℂ) where
  carrier := {f | AnalyticAt ℂ f x}
  mul_mem' := AnalyticAt.mul
  add_mem' := AnalyticAt.add
  algebraMap_mem' _ := analyticAt_const
def subringInProof_22 (S : Set ι) (t : ι → ℝ) : Subalgebra ℂ (ι → ℂ) where
  carrier := {f | ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ x ∈ S, ‖f x‖ ≤ C * max 1 (t x) ^ k}
  algebraMap_mem' z := ⟨‖z‖, 0, norm_nonneg _, fun _ _ => by simp⟩
  mul_mem' := fun ⟨C, k, p, h⟩ ⟨C', k', p', h'⟩ => ⟨C * C', k + k', mul_nonneg p p', fun y u => by
    rw [Pi.mul_apply, norm_mul, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (h y u) (h' y u) (norm_nonneg _) ((norm_nonneg _).trans (h y u))⟩
  add_mem' := fun ⟨C, k, p, h⟩ ⟨C', k', p', h'⟩ => ⟨C + C', k + k', add_nonneg p p', fun y u => by
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((h y u).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_left _ _) (k.le_add_right k')) p))
      ((h' y u).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_left _ _) (k'.le_add_left k)) p')))⟩
theorem rootMapDvd {S : Set ι} {t : ι → ℝ} {f : ι → ℂ} (C : ℝ) (k : ℕ) (p : 0 ≤ C) (h : ∀ x ∈ S, ‖f x‖ ≤ C * max 1 (t x) ^ k) : f ∈ subringInProof_22 S t :=
  ⟨C, k, p, h⟩
theorem fMemSubring_2 {S : Set ι} {t : ι → ℝ} {f f' : ι → ℂ} (h : f' ∈ subringInProof_22 S t) (u : ∀ x ∈ S, ‖f x‖ ≤ ‖f' x‖) : f ∈ subringInProof_22 S t :=
  let ⟨C, k, p, q⟩ := h; ⟨C, k, p, fun x v => (u x v).trans (q x v)⟩
theorem normMemSubring {S : Set ι} {t : ι → ℝ} {u : ι → κ' → ℂ} (h : mvPolynomialAeval_5 (subringInProof_22 S t) u) (C : ℝ) (N : ℕ) :
    (fun x => ((C * (1 + ‖u x‖) ^ N : ℝ) : ℂ)) ∈ subringInProof_22 S t := by
  push_cast
  refine mul_mem (coeffEqSupport _) (pow_mem (add_mem (coeffEqSupport _) (fMemSubring_2 (sumIdentity_5 (s := Finset.univ) fun i => fMemSubring_2 (f := fun x => (‖u x i‖ : ℂ)) (h i)
    fun _ _ => by simp) fun x _ => ?_)) N)
  rw [← ofReal_sum, norm_real, norm_real, norm_norm]
  exact ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => Finset.single_le_sum (f := fun i => ‖u x i‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ i)).trans (le_abs_self _)
end
variable {n : ℕ} {D : Datum n} {μ₀ μ μ' x y s : MatrixMvPolynomialCondition n ℂ} {J : MatrixMvPolynomialCondition n ℝ} {a b : FlipCondition n ℝ} {B B' B₁ : FrameMatrix D μ₀} {χ : MatrixMvPolynomialCondition n ℚ}
  {A : Matrix (Fin n) (Fin (complexDimension D μ₀)) ℂ}
theorem cardEqAlgebraMap {m : ℕ} {N : FlipCondition n ℂ} {F : Matrix (Fin n) (Fin m) ℂ} (h : N * F = 0) (r : F.rank = n - N.rank) (u : N *ᵥ x = 0) : ∃ c, F *ᵥ c = x := by
  have := N.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at this
  exact (Submodule.eq_of_le_of_finrank_eq (S₁ := F.mulVecLin.range) (S₂ := N.mulVecLin.ker) (by
    rintro _ ⟨c, rfl⟩; exact (mulVec_mulVec c N F).trans (by rw [h, zero_mulVec])) (r.trans (by rw [rank]; omega))).ge u
theorem powIdentity_91 (h : IsFrame D μ₀ μ B) : (ad D.L ℂ μ + 1)ᵀ * of B = 0 := by
  rw [transpose_add, transpose_one, Matrix.add_mul, h.2.1, Matrix.one_mul, neg_add_cancel]
theorem addEqSub (uniformBounds_19 : RangeAdjoinCondition) (h : μ ∈ hermitianDomain D μ₀) : hermitianDomain D μ = hermitianDomain D μ₀ ∧ complexDimension D μ = complexDimension D μ₀ := by
  have k : ∀ μ₀ μ, μ ∈ hermitianDomain D μ₀ → complexDimension D μ₀ ≤ complexDimension D μ := fun μ₀ μ u => by
    obtain ⟨B₀, A, Ω, Φ, -, -, c, -, -, -, -, f, -⟩ := uniformBounds_19 n D μ₀ (connectedComponentIn_nonempty_iff.1 ⟨μ, u⟩)
    obtain ⟨w, v, rfl⟩ := c.surjOn u
    have := rank_add_rank_le_card_of_mul_eq_zero (powIdentity_91 (f w v))
    rw [(f w v).2.2, rank_transpose, Fintype.card_fin] at this
    exact Nat.le_sub_of_add_le' this
  have e : hermitianDomain D μ = hermitianDomain D μ₀ := (connectedComponentIn_eq h).symm
  exact ⟨e, le_antisymm (k _ _ (e ▸ mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨μ, h⟩))) (k _ _ h)⟩
theorem ofRealIdentity (uniformBounds_19 : RangeAdjoinCondition) (aut : SubfieldCountableCondition) (h : μ₀ ∈ pts D) : EncArrTopEncData D μ₀ := by
  obtain ⟨B₀, A, Ω, Φ, -, -, c, -, -, -, -, f, -⟩ := uniformBounds_19 n D μ₀ h
  refine ⟨(aut n D μ₀ h).1, fun μ u => ((aut n D μ₀ h).2.1 μ u).1, fun μ u => (c.surjOn u).elim fun w v => ⟨_, v.2 ▸ f w v.1⟩,
    fun μ B B' u u' => ?_⟩
  choose g e using fun j => cardEqAlgebraMap (x := fun i => B' i j) (powIdentity_91 u) (by rw [u.2.2, rank_transpose, ← (addEqSub uniformBounds_19 u.1).2, complexDimension])
    (funext fun i => congrFun₂ (powIdentity_91 u') i j)
  have e' : of B' = of B * of fun i j => g j i := Matrix.ext fun i j => (congrFun (e j) i).symm
  refine ⟨_, ((isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1 (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq
    (S := (of fun i j => g j i).mulVecLin.range) (le_antisymm (Submodule.finrank_le _) ?_))))).ne_zero, e'⟩
  rw [Module.finrank_fin_fun]
  exact u'.2.2.ge.trans (e' ▸ rank_mul_le_right _ _)
theorem isIntegralInProof_9 (uniformBounds_19 : RangeAdjoinCondition) (aut : SubfieldCountableCondition) : ClosedFormsCondition_3 := fun _ _ _ h _ W A => (ofRealIdentity uniformBounds_19 aut h).isIntegralInProof_9 A W
theorem maxLeMaxRightMap (h : SubRelCondition D J) (x) : ad D.L ℂ (comapIdentityMvPolynomial D J) *ᵥ ad D.L ℂ (comapIdentityMvPolynomial D J) *ᵥ ad D.L ℂ (comapIdentityMvPolynomial D J) *ᵥ x = ad D.L ℂ (comapIdentityMvPolynomial D J) *ᵥ x := by
  rw [← mulEqSubring (D := D) x]
  simp only [mulVec_add, comapIdentityPowThreeEq h (matrixEqZero_4 x), (mvPolynomialInProof_469 h (matrixEqOne_4 x)).1.2, mulIdentityMvPolynomialEq h (prodEqMul x), mulVec_neg, neg_neg]
theorem MatrixInProof (h : SubRelCondition D J) (u : ad D.L ℂ (comapIdentityMvPolynomial D J) *ᵥ x = -x) (v : ad D.L ℂ (comapIdentityMvPolynomial D J) *ᵥ y = -y) : ad D.L ℂ x *ᵥ y = 0 := by
  have e : ad D.L ℂ (comapIdentityMvPolynomial D J) *ᵥ ad D.L ℂ x *ᵥ y = (-2 : ℂ) • ad D.L ℂ x *ᵥ y := by rw [arithmeticEqMvPolynomial, u, v, matrixMapNegEq, neg_mulVec, mulVec_neg]; module
  have := maxLeMaxRightMap h (ad D.L ℂ x *ᵥ y)
  simp only [e, mulVec_smul] at this
  linear_combination (norm := module) -(6 : ℂ)⁻¹ • this
theorem addIdentity_699 (h : SubRelCondition D J) (u : s ∈ G D ℂ 2) : isUnitIffEval D s *ᵥ comapIdentityMvPolynomial D J = comapIdentityMvPolynomial D J + s := by rw [isUnitIffEval, add_mulVec, one_mulVec, mulVecDotProductEq, mulIdentityMvPolynomialEq h u, neg_neg]
theorem distBound_4 {χ : MatrixMvPolynomialCondition n ℝ} (P : addSubmonoidInProof D J χ) : ∃ c : ℝ, 0 < c ∧ ∀ x, transLeExpLeExpLe D J x → c * ‖x‖ ^ 2 ≤ -rangeInProof_4 D χ x := by
  refine (((isCompact_sphere (0 : MatrixMvPolynomialCondition n ℂ) 1).inter_right (t := {x | transLeExpLeExpLe D J x}) ((G D ℂ 1).closed_of_finiteDimensional.inter
    (isClosed_eq (by fun_prop) (by fun_prop)))).exists_forall_le' (f := fun x => -rangeInProof_4 D χ x) (Continuous.continuousOn (by
      unfold rangeInProof_4 ad; fun_prop)) fun x u => neg_pos.2 (lt_of_not_ge fun v => by simpa [u.2.existsCharZeroIsAlgClosed P v] using u.1)).imp fun c q => ⟨q.1, fun x u => ?_⟩
  by_cases z : x = 0
  · simp [z, rangeInProof_4]
  have p := norm_pos_iff.2 z
  have := q.2 (((‖x‖ : ℂ))⁻¹ • x) ⟨by simp [norm_smul, p.ne'], Submodule.smul_mem _ _ u.1, by rw [mulVec_smul, u.2, smul_neg]⟩
  rwa [rangeIdentity_118, norm_inv, norm_real, norm_norm, inv_pow, ← mul_neg, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at this
structure MatrixFrameConeData (J : MatrixMvPolynomialCondition n ℝ) (A : Matrix (Fin n) (Fin (complexDimension D μ₀)) ℂ) (B₁ : FrameMatrix D μ₀) : Prop extends EncArrTopEncData D μ₀ where
  pu : SubRelCondition D J
  fr : IsFrame D μ₀ (comapIdentityMvPolynomial D J) B₁
  hA : ∀ c, ad D.L ℂ (comapIdentityMvPolynomial D J) *ᵥ A *ᵥ c = -(A *ᵥ c)
  one : ∀ c, (of B₁)ᵀ *ᵥ A *ᵥ c = c
  surjectiveMulVec : ∀ x, ad D.L ℂ (comapIdentityMvPolynomial D J) *ᵥ x = -x → ∃ c, A *ᵥ c = x
  tr : ∀ B ∈ submonoidAbsoluteValue D μ₀, ((of B)ᵀ * A).det ≠ 0
  pt : ∀ μ ∈ hermitianDomain D μ₀, ∃ J' ∈ affineHeightIdeal D J, subgroupEquiv_4 D ℂ *ᵥ μ = comapIdentityMvPolynomial D J'
  size : ∃ (C : ℝ) (N : ℕ), ∀ a, ArithmeticActionCondition_2 D μ₀ a → ∀ i j, |a i j| + |a⁻¹ i j| ≤ C * (1 + ‖matrixInProof_12 a *ᵥ comapIdentityMvPolynomial D J‖) ^ N
def padicIntDistinct (J : MatrixMvPolynomialCondition n ℝ) (A : Matrix (Fin n) (Fin (complexDimension D μ₀)) ℂ) (B : FrameMatrix D μ₀) : MatrixMvPolynomialCondition (complexDimension D μ₀) ℂ := ((of B)ᵀ * A)⁻¹ *ᵥ (of B)ᵀ *ᵥ comapIdentityMvPolynomial D J
def detMatrix (A : Matrix (Fin n) (Fin (complexDimension D μ₀)) ℂ) (B : FrameMatrix D μ₀) : ℂ := ((of B)ᵀ * A).det⁻¹
def ex (J : MatrixMvPolynomialCondition n ℝ) (A : Matrix (Fin n) (Fin (complexDimension D μ₀)) ℂ) (χ : MatrixMvPolynomialCondition n ℚ) (B : FrameMatrix D μ₀) : ℂ := eeImpl (ofRealIdentity_3 ℂ χ ⬝ᵥ BinaryPolynomialImpl D ℂ *ᵥ A *ᵥ padicIntDistinct J A B)
theorem mulIdentity_1539 (h : FlipCondition n ℂ) : (of (valuationStrictBound h B))ᵀ = (of B)ᵀ * h := (transpose_mul hᵀ (of B)).trans (by rw [transpose_transpose])
theorem mulIdentity_1269 (g) : (of (lamBinEntropy B g))ᵀ = gᵀ * (of B)ᵀ := transpose_mul (of B) g
theorem fderivIdentityMulVecMulVecGt {ι : Type} {𝓡 : Subalgebra ℂ (ι → ℂ)} {β : ι → FrameMatrix D μ₀} (h : IdealInrInlCondition 𝓡 fun x => of (β x)) (d : (fun x => detMatrix A (β x)) ∈ 𝓡) :
    mvPolynomialAeval_5 𝓡 fun x => padicIntDistinct J A (β x) := ((h.algebraicIndependentEqZero.mul (.c A)).fderivIdentity d).valuationStrictBound (h.algebraicIndependentEqZero.valuationStrictBound (.c _))
variable (K : MatrixFrameConeData J A B₁)
include K
theorem MatrixFrameConeData.iffMulVecMulVecMulNonsingInv (m : B ∈ submonoidAbsoluteValue D μ₀) {c} : padicIntDistinct J A B = c ↔ (of B)ᵀ *ᵥ A *ᵥ c = (of B)ᵀ *ᵥ comapIdentityMvPolynomial D J :=
  ⟨fun e => by rw [← e, padicIntDistinct, mulVec_mulVec, mulVec_mulVec, mul_nonsing_inv _ (K.tr B m).isUnit, one_mulVec], fun e => by
    rw [padicIntDistinct, ← e, mulVec_mulVec c, mulVec_mulVec, nonsing_inv_mul _ (K.tr B m).isUnit, one_mulVec]⟩
theorem MatrixFrameConeData.equivPerm_6 (u : s ∈ G D ℂ 2) : isUnitIffEval D s * A = A := aEqB_2 fun c => by
  rw [← mulVec_mulVec, isUnitIffEval, add_mulVec, one_mulVec, mulVecDotProductEq, valueEqZero_573 K.pu (K.hA c) u, neg_zero, add_zero]
theorem MatrixFrameConeData.mulIdentityMulVecMulVecEq_2 (m : B ∈ submonoidAbsoluteValue D μ₀) {g} (d : g.det ≠ 0) : padicIntDistinct J A (lamBinEntropy B g) = padicIntDistinct J A B := by
  obtain ⟨μ, u⟩ := m
  rw [K.iffMulVecMulVecMulNonsingInv ⟨μ, matrixMulAssoc_5 d u⟩, mulIdentity_1269, ← mulVec_mulVec, ← mulVec_mulVec, (K.iffMulVecMulVecMulNonsingInv ⟨μ, u⟩).1 rfl]
theorem MatrixFrameConeData.addIdentity_642 (m : B ∈ submonoidAbsoluteValue D μ₀) (u : s ∈ G D ℂ 2) : A *ᵥ padicIntDistinct J A (valuationStrictBound (isUnitIffEval D s) B) = A *ᵥ padicIntDistinct J A B + s := by
  obtain ⟨σ, rfl⟩ := K.surjectiveMulVec s (mulIdentityMvPolynomialEq K.pu u)
  rw [← mulVec_add, (K.iffMulVecMulVecMulNonsingInv (m.elim fun _ v => ⟨_, K.negMemMulVecMulVec u v⟩) (c := padicIntDistinct J A B + σ)).2]
  rw [mulIdentity_1539, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec _ _ A, K.equivPerm_6 u, addIdentity_699 K.pu u, mulVec_add, mulVec_add, mulVec_add, (K.iffMulVecMulVecMulNonsingInv m).1 rfl]
theorem MatrixFrameConeData.analyticAtGtPolynomial (m : B ∈ submonoidAbsoluteValue D μ₀) : detMatrix A ∈ analyticAtGtPolynomial B ∧ mvPolynomialAeval_5 (analyticAtGtPolynomial B) (padicIntDistinct J A) :=
  have h : IdealInrInlCondition (SeparatingForms.analyticAtGtPolynomial B) fun x => of x := analyticAtGtMatrix B
  have d : detMatrix A ∈ SeparatingForms.analyticAtGtPolynomial B := AnalyticAt.inv (h.algebraicIndependentEqZero.mul (.c A)).det (K.tr B m)
  ⟨d, fderivIdentityMulVecMulVecGt h d⟩
theorem MatrixFrameConeData.detMatrix_2 : mvPowerSeries_2 D μ₀ 1 0 (detMatrix A) := ⟨fun _ m => AnalyticAt.analyticWithinAt (K.analyticAtGtPolynomial m).1, fun B _ g d => by
  rw [detMatrix, mulIdentity_1269, Matrix.mul_assoc, det_mul, det_transpose, pow_one, mul_inv, mul_right_comm, inv_mul_cancel₀ d, one_mul, detMatrix], fun s u B _ => by
  rw [detMatrix, mulIdentity_1539, Matrix.mul_assoc, K.equivPerm_6 u, detMatrix]; simp [eeImpl, ofRealIdentity_3, dotProduct]⟩
theorem MatrixFrameConeData.analyticAtCexp (χ) : mvPowerSeries_2 D μ₀ 0 χ (ex J A χ) := ⟨fun _ m => (AnalyticAt.cexp' (analyticAt_const.mul (show _ ∈ SeparatingForms.analyticAtGtPolynomial _ from
  sumIdentity_5 fun i => mul_mem (coeffEqSupport _) ((IdealInrInlCondition.c _).valuationStrictBound ((IdealInrInlCondition.c A).valuationStrictBound (K.analyticAtGtPolynomial m).2) i)))).analyticWithinAt, fun B m g d => by
  rw [ex, K.mulIdentityMulVecMulVecEq_2 m d, pow_zero, mul_one, ex], fun s u B m => by
  rw [ex, K.addIdentity_642 m u, mulVec_add, (mulEqE u).2.2, dotProduct_add, singleIdentity_9, mul_comm, ex]⟩
theorem MatrixFrameConeData.auImpl (u : ArithmeticActionCondition_2 D μ₀ a) : valuationSubringArithmeticAction D a := ⟨u.2.1, fun _ => matrixEqS_4 u, by
  obtain ⟨J', -, e⟩ := K.pt _ (matrixMembership_23 u K.fr.1)
  have := congrArg star e
  rw [← matrixEqSubgroupEquiv.1, starEqMatrix_2, starEqMatrix_2, starEqSub_2, starEqSub_2, matrixEqSubgroupEquiv.1, mulVec_sub, mulVec_sub, e, mulVec_neg, mulVec_neg] at this
  exact neg_injective (sub_left_injective this)⟩
theorem MatrixFrameConeData.natDegreeEqEval (x) : A *ᵥ (of B₁)ᵀ *ᵥ x = (2 : ℂ)⁻¹ • (ad D.L ℂ (comapIdentityMvPolynomial D J) *ᵥ ad D.L ℂ (comapIdentityMvPolynomial D J) *ᵥ x - ad D.L ℂ (comapIdentityMvPolynomial D J) *ᵥ x) := by
  obtain ⟨c, e⟩ := K.surjectiveMulVec ((2 : ℂ)⁻¹ • (ad D.L ℂ (comapIdentityMvPolynomial D J) *ᵥ ad D.L ℂ (comapIdentityMvPolynomial D J) *ᵥ x - ad D.L ℂ (comapIdentityMvPolynomial D J) *ᵥ x))
    (by rw [mulVec_smul, mulVec_sub, maxLeMaxRightMap K.pu]; module)
  have z : ∀ y, (of B₁)ᵀ *ᵥ ad D.L ℂ (comapIdentityMvPolynomial D J) *ᵥ y = -((of B₁)ᵀ *ᵥ y) := fun y => by
    rw [mulVec_mulVec, ← transpose_transpose (ad _ _ _), ← transpose_mul, K.fr.2.1, transpose_neg, neg_mulVec]
  rw [← e, ← K.one c, e, mulVec_smul, mulVec_sub, z, z]
  congr 1; module
theorem MatrixFrameConeData.evalMemMul (cone : AutomorphicForms.BasisAevalIdentityCondition) : ∃ C : ℝ, ∀ a b, ArithmeticActionCondition_2 D μ₀ a → ArithmeticActionCondition_2 D μ₀ b → a * b = 1 → ∃ J' η, SubRelCondition D J' ∧
    subgroupEquiv_4 D ℂ *ᵥ matrixInProof_12 a *ᵥ comapIdentityMvPolynomial D J = comapIdentityMvPolynomial D J' ∧ ‖detMatrix A (valuationStrictBound (matrixInProof_12 b) B₁)‖ ≤ 1 ∧ ‖J'‖ ≤ C * ‖detMatrix A (valuationStrictBound (matrixInProof_12 b) B₁)‖⁻¹ ^ 2 ∧ transLeExpLeExpLe D J η ∧
    (∀ χ, addSubmonoidInProof D J (ofRealIdentity_3 ℝ (-χ)) → ‖ex J A χ (valuationStrictBound (matrixInProof_12 b) B₁)‖ ≤ Real.exp (rangeInProof_4 D (ofRealIdentity_3 ℝ (-χ)) η)) ∧
    ad D.L ℂ (comapIdentityMvPolynomial D J') *ᵥ (colIdentityMemValuationSubring D ℂ *ᵥ matrixInProof_12 a *ᵥ ofRealIdentity_3 ℂ D.w + η) = 0 := by
  obtain ⟨C, c⟩ := matrixNeZero_6 K.pu cone
  refine ⟨|C|, fun a b u v e => ?_⟩
  obtain ⟨J', p, q⟩ := K.pt _ (matrixMembership_23 u K.fr.1)
  obtain ⟨c1, c2⟩ := c a b J' (K.auImpl u) (K.auImpl v) e p q
  have c3Impl := matrixEqOne_11 K.pu (K.auImpl v)
  obtain ⟨g1, g2, continuousLinearMapInProof⟩ := algebraicIndependentIdentity K.pu (K.auImpl u) (K.auImpl v) e (η := -(A *ᵥ padicIntDistinct J A (valuationStrictBound (matrixInProof_12 b) B₁))) (by rw [mulVec_neg, K.hA]) (by
    have := K.natDegreeEqEval (matrixInProof_12 b *ᵥ (comapIdentityMvPolynomial D J + -(A *ᵥ padicIntDistinct J A (valuationStrictBound (matrixInProof_12 b) B₁))))
    rw [mulVec_mulVec _ _ (matrixInProof_12 b), ← mulIdentity_1539, mulVec_add (of _)ᵀ, mulVec_neg, (K.iffMulVecMulVecMulNonsingInv (matrixMembership_17 v ⟨_, K.fr⟩)).1 rfl, add_neg_cancel, mulVec_zero] at this
    linear_combination (norm := module) -(2 : ℂ) • this)
  have d : ‖detMatrix A (valuationStrictBound (matrixInProof_12 b) B₁)‖⁻¹ = ‖(1 + matrixEqZero_15 D J * (matrixInProof_12 b - 1)).det‖ * ‖(1 + q1Impl D J * (matrixInProof_12 b - 1)).det‖ := by
    rw [detMatrix, norm_inv, inv_inv, ← norm_mul, ← binaryPolynomialEqMatrix K.pu (K.auImpl v), show matrixEqZero_15 D J + q1Impl D J + BinaryPolynomialImpl D ℂ = A * (of B₁)ᵀ from aEqB_2 fun x => by
      rw [← mulVec_mulVec, K.natDegreeEqEval]
      conv_rhs => rw [← mulEqSubring (D := D) x]
      simp only [matrixEqZero_15, q1Impl, add_mulVec, ← mulVec_mulVec, smul_mulVec, sub_mulVec, neg_mulVec, one_mulVec, mulVec_add, (mvPolynomialInProof_469 K.pu (matrixEqOne_4 x)).1.2,
        mulIdentityMvPolynomialEq K.pu (prodEqMul x), mulVec_neg]
      module, Matrix.mul_assoc, det_one_add_mul_comm, mulIdentity_1539, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      show (of B₁)ᵀ * A = 1 from aEqB_2 fun c => by rw [← mulVec_mulVec, K.one, one_mulVec], add_sub_cancel]
  refine ⟨J', _, affineHeightIdeal.appIdentity_4 p, q, by rw [← inv_inv ‖_‖, d]; exact inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le c1 c3Impl), c2.trans ?_, g1,
    fun χ P => ?_, q ▸ continuousLinearMapInProof⟩
  · rw [d]
    exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_right (norm_nonneg _) c3Impl) 2) (by positivity)
      (abs_nonneg C)
  · have := g2 _ P
    rw [show comapIdentity (ofRealIdentity_3 ℝ (-χ)) = -ofRealIdentity_3 ℂ χ from funext fun i => by simp [comapIdentity, ofRealIdentity_3], mulVec_neg _ (BinaryPolynomialImpl D ℂ), neg_dotProduct_neg] at this
    rw [ex, normEqExp_7, Real.exp_le_exp]
    nlinarith [g1.le P, Real.pi_gt_three]
theorem MatrixFrameConeData.coneGrp (cone : AutomorphicForms.BasisAevalIdentityCondition) (P : addSubmonoidInProof D J (ofRealIdentity_3 ℝ (-χ))) : AlgebraicNumbersMatrixIntermediate B₁ 0 χ (ex J A χ) := ⟨K.analyticAtCexp χ, 1, 0, fun b v => by
  obtain ⟨_, c⟩ := K.evalMemMul cone
  obtain ⟨_, η, -, -, -, -, e1, e2, -⟩ := c _ b (K.grp b b v v).2 v (nonsing_inv_mul _ v.1.isUnit)
  simpa using (e2 χ P).trans (Real.exp_le_one_iff.2 (e1.le P))⟩
theorem MatrixFrameConeData.binaryPolynomialGt_3 (cone : AutomorphicForms.BasisAevalIdentityCondition) (i) : AlgebraicNumbersMatrixIntermediate B₁ 0 0 fun B => ((1 - BinaryPolynomialImpl D ℂ) *ᵥ A *ᵥ padicIntDistinct J A B) i := by
  refine ⟨⟨fun _ m => AnalyticAt.analyticWithinAt ((IdealInrInlCondition.c _).valuationStrictBound ((IdealInrInlCondition.c A).valuationStrictBound (K.analyticAtGtPolynomial m).2) i), fun B m g d => by
    rw [K.mulIdentityMulVecMulVecEq_2 m d, pow_zero, mul_one], fun s u B m => by
    rw [K.addIdentity_642 m u, mulVec_add, sub_mulVec _ _ s, (mulEqE u).2.2]; simp [eeImpl, ofRealIdentity_3, dotProduct]⟩, ?_⟩
  obtain ⟨_, c⟩ := K.evalMemMul cone
  obtain ⟨C, N, -, q⟩ := (IdealInrInlCondition.c (1 - BinaryPolynomialImpl D ℂ)).valuationStrictBound ((IdealInrInlCondition.c A).valuationStrictBound (fderivIdentityMulVecMulVecGt (J := J) (A := A) (𝓡 := subringInProof_22 {a | ArithmeticActionCondition_2 D μ₀ a} logHeightLeFinrank_2) (β := fun a => valuationStrictBound (matrixInProof_12 a) B₁)
    (IdealInrInlCondition.mul (IdealInrInlCondition.algebraicIndependentEqZero (M := matrixInProof_12) fun i j => rootMapDvd 1 1 zero_le_one fun a _ => by simpa [matrixInProof_12] using .inr (powBoundInProof_65 a i j)) (.c (of B₁)))
    ⟨1, 0, zero_le_one, fun b v => by
      obtain ⟨_, _, -, -, e, -⟩ := c _ b (K.grp b b v v).2 v (nonsing_inv_mul _ v.1.isUnit)
      simpa using e⟩)) i
  exact ⟨C, N, fun a v => max_eq_right (oneBound_94 a) ▸ q a v⟩
theorem MatrixFrameConeData.mulEqSubring (cone : AutomorphicForms.BasisAevalIdentityCondition) (P : addSubmonoidInProof D J (ofRealIdentity_3 ℝ (-χ))) : ∃ (C : ℝ) (N : ℕ), ∀ a, ArithmeticActionCondition_2 D μ₀ a → ∃ s ∈ G D ℝ 2,
    logHeightLeFinrank_2 (a * isUnitIffEval D s) * ‖(detMatrix A * ex J A χ) (valuationStrictBound (matrixInProof_12 a) B₁)‖ ^ (N + 1) ≤ C ∧ logHeightLeFinrank_2 (a * isUnitIffEval D s)⁻¹ * ‖(detMatrix A * ex J A χ) (valuationStrictBound (matrixInProof_12 a) B₁)‖ ^ (N + 1) ≤ C := by
  obtain ⟨C, c⟩ := K.evalMemMul cone
  obtain ⟨κ, padicAlgCl_21, q⟩ := distBound_4 P
  obtain ⟨Z, N, z⟩ := K.size
  choose! Y η c1 c2 c3Impl ofNatCond ofNatCond_2 dvdRflAlg dvdRflMk using fun b (v : ArithmeticActionCondition_2 D μ₀ b) => c _ b (K.grp b b v v).2 v (nonsing_inv_mul _ v.1.isUnit)
  obtain ⟨ε, e⟩ : ∃ ε : FlipCondition n ℝ → ℝ, ∀ a, ‖(detMatrix A * ex J A χ) (valuationStrictBound (matrixInProof_12 a) B₁)‖ = ε a := ⟨_, fun _ => rfl⟩
  have t : ∀ b, ArithmeticActionCondition_2 D μ₀ b → 0 < ε b ∧ ε b ≤ 1 ∧ ‖Y b‖ ≤ |C| * max 1 (ε b)⁻¹ ^ 2 ∧ ‖η b‖ ≤ (1 + κ⁻¹) * max 1 (ε b)⁻¹ ^ 1 := fun b v => by
    have d0 : 0 < ‖detMatrix A (valuationStrictBound (matrixInProof_12 b) B₁)‖ := norm_pos_iff.2 (inv_ne_zero (K.tr _ (matrixMembership_17 v ⟨_, K.fr⟩)))
    have x0 : 0 < ‖ex J A χ (valuationStrictBound (matrixInProof_12 b) B₁)‖ := norm_pos_iff.2 (inrNeZero _)
    have x1 := dvdRflAlg b v χ P
    have x2Impl := x1.trans (Real.exp_le_one_iff.2 ((ofNatCond_2 b v).le P))
    have powBoundInProof_2 := c3Impl b v
    have powBoundInProof_8 := (le_inv_mul_iff₀ padicAlgCl_21).2 ((q _ (ofNatCond_2 b v)).trans (((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)).trans
      ((Real.exp_neg _).trans_le ((inv_anti₀ (mul_pos d0 x0) ((mul_le_of_le_one_left x0.le powBoundInProof_2).trans x1)).trans (le_max_right 1 _)))))
    rw [← e, Pi.mul_apply, norm_mul]
    exact ⟨mul_pos d0 x0, mul_le_one₀ powBoundInProof_2 x0.le x2Impl, (ofNatCond b v).trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (inv_pos.2 d0).le
      (le_max_of_le_right (inv_anti₀ (mul_pos d0 x0) (mul_le_of_le_one_right d0.le x2Impl))) 2) (sq_nonneg _) (abs_nonneg C)), by
      nlinarith [le_max_left 1 (‖detMatrix A (valuationStrictBound (matrixInProof_12 b) B₁)‖ * ‖ex J A χ (valuationStrictBound (matrixInProof_12 b) B₁)‖)⁻¹, sq_nonneg (‖η b‖ - 1), norm_nonneg (η b)]⟩
  simp only [e]
  have v1 : mvPolynomialAeval_5 (subringInProof_22 {a | ArithmeticActionCondition_2 D μ₀ a} fun a => (ε a)⁻¹) fun b => comapIdentityMvPolynomial D (Y b) := (mvPolynomialAeval_5.smImpl (v := fun b => comapIdentity (Y b)) (fun i => rootMapDvd _ 2 (abs_nonneg C)
    fun b v => (norm_real _).trans_le ((norm_le_pi_norm _ i).trans (t b v).2.2.1)) _).intermediateFieldGt (.c _)
  have v2 := (v1.ad D.L).valuationStrictBound (u := η) fun i => ⟨_, 1, by positivity, fun b v => (norm_le_pi_norm _ i).trans (t b v).2.2.2⟩
  have v3 : mvPolynomialAeval_5 (subringInProof_22 {a | ArithmeticActionCondition_2 D μ₀ a} fun a => (ε a)⁻¹) fun b => colIdentityMemValuationSubring D ℂ *ᵥ matrixInProof_12 b⁻¹ *ᵥ ofRealIdentity_3 ℂ D.w := fun i => fMemSubring_2 (add_mem (v2 i)
    (fMemSubring_2 (f := fun b => star (ad D.L ℂ (comapIdentityMvPolynomial D (Y b)) *ᵥ η b) i) (v2 i) fun _ _ => (norm_star _).le)) fun b v => le_of_eq (by
      have k := dvdRflMk b v
      rw [mulVec_add] at k
      have k' := congrArg star k
      rw [star_add, starIdentity_27, ← matrixEqSubgroupEquiv.2.1, starEqMatrix_2, starEqMatrix_2, ← comapIdentityIdentity_30, starEqComapIdentity_3, comapIdentityIdentity_30, matrixEqSubgroupEquiv.2.1, starEqSub_2, subIdentity, matrixMapNegEq, sub_mulVec, neg_mulVec, ← W,
        iffSubmoduleMemIInf.1 (matrixEqOne_4 _), star_zero] at k'
      exact congrArg (‖· i‖) (show colIdentityMemValuationSubring D ℂ *ᵥ matrixInProof_12 b⁻¹ *ᵥ ofRealIdentity_3 ℂ D.w = ad D.L ℂ (comapIdentityMvPolynomial D (Y b)) *ᵥ η b + star (ad D.L ℂ (comapIdentityMvPolynomial D (Y b)) *ᵥ η b) by
        linear_combination (norm := module) -k - k'))
  obtain ⟨X, r, xNeZeroIsHomogeneousXNotMem, x⟩ := normMemSubring ((v1.add ((v1.ad D.L).valuationStrictBound v3)).intermediateFieldGt (((v3.ad D.L).valuationStrictBound ((v1.ad D.L).valuationStrictBound v3)).smImpl 2⁻¹)) Z N
  refine ⟨1 + n * (n * X), r, fun b v => ?_⟩
  have u := (K.grp b b v v).2
  have m := (G D ℝ 2).smul_mem 2⁻¹ (prodEqMul (b⁻¹ *ᵥ ofRealIdentity_3 ℝ D.w))
  have u' := (K.grp _ _ u (K.subgroupEquiv_2 m)).1
  have k := (K.auImpl u).colIdentity (ofRealIdentity_3 ℂ D.w) (comapIdentityMvPolynomial D J)
  rw [← W, iffSubmoduleMemIInf.1 (subMemSubmoduleMem_2 K.pu), Nat.cast_zero, zero_smul, mulVec_zero] at k
  have k1Impl := congrArg (colIdentityMemValuationSubring D ℂ *ᵥ ·) k
  have k2Impl := congrArg (BinaryPolynomialImpl D ℂ *ᵥ ·) k
  simp only [(singleIdentity_5 (matrixInProof_12 b⁻¹ *ᵥ _) _).2, (K.auImpl u).w, ← W.eq_1, c2 b v, iffSubmoduleMemIInf.1 (matrixEqOne_4 _), iffSubmoduleMemIInf.1 (prodEqMul _), mulVec_zero, mulVecDotProductEq _ (comapIdentityMvPolynomial D (Y b)),
    mulIdentityMvPolynomialEq (c1 b v) (prodEqMul _), Nat.cast_one, one_smul] at k1Impl k2Impl
  have z1Impl := z _ u'
  rw [matrixIdentity_185, matrixEqComapIdentity_2, ← mulVec_mulVec, addIdentity_699 K.pu (comapIdentityMembership m), mulVec_add, matrixEqS_4 u (comapIdentityMembership m), ← S.mulEqSubring (D := D) (matrixInProof_12 b⁻¹ *ᵥ _), c2 b v, add_assoc,
    show BinaryPolynomialImpl D ℂ *ᵥ _ + comapIdentity _ = -((2 : ℂ)⁻¹ • ad D.L ℂ (colIdentityMemValuationSubring D ℂ *ᵥ matrixInProof_12 b⁻¹ *ᵥ ofRealIdentity_3 ℂ D.w) *ᵥ colIdentityMemValuationSubring D ℂ *ᵥ matrixInProof_12 b⁻¹ *ᵥ comapIdentityMvPolynomial D J) by
      rw [show comapIdentity _ = (2 : ℂ)⁻¹ • BinaryPolynomialImpl D ℂ *ᵥ matrixInProof_12 b⁻¹ *ᵥ ofRealIdentity_3 ℂ D.w by
        rw [← comapIdentityIdentity_30, ← matrixEqSubgroupEquiv.2.2, matrixInProof_12, matrixInProof_12, ← comapIdentityEqOfReal, ← comapIdentityEqOfReal]; exact funext fun i => by simp [comapIdentity, -mulVec_mulVec]]
      linear_combination (norm := module) -(2 : ℂ)⁻¹ • k2Impl, add_neg_eq_zero.1 k1Impl.symm, ← sub_eq_add_neg] at z1Impl
  obtain ⟨t1, t2, -⟩ := t b v
  have x1 := ((le_abs_self _).trans (norm_real _).ge).trans (x b v)
  rw [max_eq_right ((one_le_inv₀ t1).2 t2), inv_pow, ← div_eq_mul_inv] at x1
  have f : ∀ a : FlipCondition n ℝ, (∀ i j, |a i j| ≤ X / ε b ^ r) → logHeightLeFinrank_2 a * ε b ^ (r + 1) ≤ 1 + n * (n * X) := fun a w => by
    have := Finset.sum_le_sum (s := Finset.univ) fun i _ => Finset.sum_le_sum (s := Finset.univ) fun j _ => w i j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc, le_div_iff₀ (pow_pos t1 r)] at this
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one t1.le t2 r.le_succ) (zero_le_one.trans (oneBound_94 a))).trans ?_
    rw [logHeightLeFinrank_2, add_mul, one_mul]
    exact add_le_add (pow_le_one₀ t1.le t2) this
  refine ⟨_, neg_mem m, ?_⟩
  generalize (2 : ℝ)⁻¹ • BinaryPolynomialImpl D ℝ *ᵥ b⁻¹ *ᵥ ofRealIdentity_3 ℝ D.w = σ at m u' z1Impl
  rw [show b * isUnitIffEval D (-σ) = (b⁻¹ * isUnitIffEval D σ)⁻¹ from (inv_eq_right_inv (by
    rw [show b * isUnitIffEval D (-σ) = isUnitIffEval D (-σ) * b by rw [isUnitIffEval, mul_add, add_mul, v.2.1, v.2.2.1 _ (neg_mem m), mul_one, one_mul], mul_assoc,
      ← mul_assoc (isUnitIffEval D σ), normIdentityLeAntisymmEq m, one_mul, nonsing_inv_mul _ v.1.isUnit])).symm, nonsing_inv_nonsing_inv _ u'.1.isUnit]
  exact ⟨f _ fun i j => ((le_add_of_nonneg_left (abs_nonneg _)).trans (z1Impl i j)).trans x1,
    f _ fun i j => ((le_add_of_nonneg_right (abs_nonneg _)).trans (z1Impl i j)).trans x1⟩
omit K
theorem aevalEqAlgebraMap_10 {ψ : MatrixMvPolynomialCondition n ℚ} (P : addSubmonoidInProof D J (ofRealIdentity_3 ℝ (-ψ))) (χ : MatrixMvPolynomialCondition n ℚ) : ∀ᶠ m : ℕ in atTop, addSubmonoidInProof D J (ofRealIdentity_3 ℝ (-(χ + m • ψ))) := by
  have := ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (ofRealIdentity_3 ℝ χ)).const_sub (ofRealIdentity_3 ℝ (-ψ))
  rw [zero_smul, sub_zero] at this
  filter_upwards [this.eventually (addSubmonoidInProof_5 P), eventually_gt_atTop 0] with m u m0 v w z
  have p : (0 : ℝ) < m := Nat.cast_pos.2 m0
  rw [show ofRealIdentity_3 ℝ (-(χ + m • ψ)) = (m : ℝ) • (ofRealIdentity_3 ℝ (-ψ) - (m : ℝ)⁻¹ • ofRealIdentity_3 ℝ χ) from funext fun i => by
    simp [ofRealIdentity_3, p.ne', sub_eq_add_neg, mul_add], smul_dotProduct]
  exact mul_pos p (u v w z)
def HasDerivAtCondition (D : Datum n) (μ : MatrixMvPolynomialCondition n ℂ) (X : Set (MatrixMvPolynomialCondition n ℂ)) (m : ℕ) : Prop := ∃ (B₀ A : Matrix (Fin n) (Fin m) ℂ) (Ω : Set (MatrixMvPolynomialCondition m ℂ)) (Φ : _ → MatrixMvPolynomialCondition n ℂ),
  IsOpen Ω ∧ BijOn Φ Ω X ∧ ad D.L ℂ μ * A = -A ∧ Aᵀ * B₀ = 1 ∧ ∀ w ∈ Ω, ContinuousAt Φ w ∧
    (ad D.L ℂ (Φ w))ᵀ * ((e2 D (-(A *ᵥ w)))ᵀ * B₀) = -((e2 D (-(A *ᵥ w)))ᵀ * B₀) ∧ ((e2 D (-(A *ᵥ w)))ᵀ * B₀).rank = m
theorem centerInvariant (cone : AutomorphicForms.BasisAevalIdentityCondition) (uniformBounds_19 : RangeAdjoinCondition) (aut : SubfieldCountableCondition) (h : μ₀ ∈ pts D) : ∃ B₀ : FrameMatrix D μ₀, ∃ k χ E, CenterInvariant B₀ k χ E := by
  have c := ofRealIdentity uniformBounds_19 aut h
  obtain ⟨J, v₀, s₀, pu, hvImpl, hs, e0⟩ := id h
  have dq := fun μ => normLeExp (μ := μ) pu hvImpl hs
  rw [← show μ₀ = matrixMvPolynomial_3 D J v₀ s₀ from e0] at dq
  have m : comapIdentityMvPolynomial D J ∈ hermitianDomain D μ₀ := (dq _).2 ⟨J, mem_connectedComponentIn pu, 0, zero_mem _, 0, zero_mem _, by
    obtain ⟨a, b, c⟩ := subgroupEquivEqComapIdentity pu (zero_mem (G D ℝ 1)) (zero_mem (G D ℂ 2))
    rw [← S.mulEqSubring (D := D) (matrixMvPolynomial_3 D J 0 0), a, b, c, show comapIdentity (0 : MatrixMvPolynomialCondition n ℝ) = 0 from funext fun _ => ofReal_zero, comapIdentityMvPolynomial]; simp⟩
  obtain ⟨de, ddImpl⟩ := addEqSub uniformBounds_19 m
  obtain ⟨B₀, A, Ω, Φ, op, bjImpl, hA, differentiableOnIdentity, f⟩ : HasDerivAtCondition D (comapIdentityMvPolynomial D J) (hermitianDomain D μ₀) (complexDimension D μ₀) := by
    rw [← de, ← ddImpl]
    obtain ⟨B₀, A, Ω, Φ, a1, -, a2, a3, -, a4Impl, ackBound_2, ackBound_3, -⟩ := uniformBounds_19 n D _ (connectedComponentIn_subset _ _ m)
    exact ⟨B₀, A, Ω, Φ, a1, a2, a4Impl, ackBound_2, fun w v => ⟨(a3 w v).continuousAt, (ackBound_3 w v).2⟩⟩
  have tr := fun μ u => ((aut n D _ (connectedComponentIn_subset _ _ m)).2.1 μ u).2.1
  simp only [show ∀ a, ArithmeticActionCondition_2 D (comapIdentityMvPolynomial D J) a ↔ ArithmeticActionCondition_2 D μ₀ a from fun a => by simp only [ArithmeticActionCondition_2, de], de] at tr
  have hA' : ∀ c, ad D.L ℂ (comapIdentityMvPolynomial D J) *ᵥ A *ᵥ c = -(A *ᵥ c) := fun c => by rw [mulVec_mulVec, hA, neg_mulVec]
  have boundedDegreePolynomial : ∀ c, B₀ᵀ *ᵥ A *ᵥ c = c := fun c => by rw [mulVec_mulVec, ← transpose_transpose A, ← transpose_mul, differentiableOnIdentity, transpose_one, one_mulVec]
  obtain ⟨fb, afImpl, rangeIdentity_3, f1, f2⟩ : ∃ fb : _ → FrameMatrix D μ₀, (∀ x, AnalyticAt ℂ fb x) ∧ (∀ w ∈ Ω, IsFrame D μ₀ (Φ w) (fb w)) ∧
      (∀ w c, (of (fb w))ᵀ *ᵥ A *ᵥ c = c) ∧ ∀ w, (of (fb w))ᵀ *ᵥ comapIdentityMvPolynomial D J = B₀ᵀ *ᵥ comapIdentityMvPolynomial D J - w := by
    refine ⟨fun w => valuationStrictBound (e2 D (-(A *ᵥ w))) (of.symm B₀), fun x => AnalyticAt.pi fun i => AnalyticAt.pi fun j => ?_,
      fun w v => ⟨bjImpl.mapsTo v, (f w v).2⟩, fun w c => ?_, fun w => ?_⟩
    · have a : IdealInrInlCondition (analyticAtGtPolynomial x) fun w => ad D.L ℂ (-(A *ᵥ w)) := mvPolynomialAeval_5.ad _ fun i => neg_mem
        ((IdealInrInlCondition.c A).valuationStrictBound (u := id) (fun i => analyticAt_pi_iff.1 analyticAt_id i) i)
      simp only [e2, pow_two]
      exact ((((IdealInrInlCondition.c 1).add a).add ((a.mul a).smImpl _)).algebraicIndependentEqZero.mul (.c B₀)) i j
    all_goals simp only [mulIdentity_1539, Equiv.apply_symm_apply, boundedDegreePolynomial, sub_eq_add_neg, e2, pow_two, ← mulVec_mulVec, add_mulVec, smul_mulVec, one_mulVec, matrixMapNegEq, neg_mulVec, mulVec_neg,
      MatrixInProof pu (hA' _) (hA' _), mulVecDotProductEq _ (comapIdentityMvPolynomial D J), hA', neg_neg, neg_zero, mulVec_zero, smul_zero, add_zero, mulVec_add]
  have f3Impl : ∀ w, (of (fb w))ᵀ * A = 1 := fun w => aEqB_2 fun c => by rw [← mulVec_mulVec, f1, one_mulVec]
  have st : ∀ μ B, IsFrame D μ₀ μ B → ∃ w ∈ Ω, Φ w = μ ∧ ((of B)ᵀ * A)ᵀ.det ≠ 0 ∧ B = lamBinEntropy (fb w) ((of B)ᵀ * A)ᵀ := fun μ B u => by
    obtain ⟨w, v, rfl⟩ := bjImpl.surjOn u.1
    obtain ⟨g, d, rfl⟩ := c.two _ _ _ (rangeIdentity_3 w v) u
    rw [mulIdentity_1269, Matrix.mul_assoc, f3Impl, Matrix.mul_one, transpose_transpose]
    exact ⟨w, v, rfl, d, rfl⟩
  obtain ⟨w₀, o, e1⟩ := bjImpl.surjOn m
  have K : MatrixFrameConeData J A (fb w₀) := ⟨c, pu, e1 ▸ rangeIdentity_3 w₀ o, hA', f1 w₀, fun x u => cardEqAlgebraMap (N := ad D.L ℂ (comapIdentityMvPolynomial D J) + 1)
    (by rw [Matrix.add_mul, hA, Matrix.one_mul, neg_add_cancel]) ((le_antisymm (rank_le_width A) (by
      simpa [f3Impl] using rank_mul_le_right (of (fb w₀))ᵀ A)).trans ddImpl.symm) (by rw [add_mulVec, u, one_mulVec, neg_add_cancel]),
    fun B ⟨μ, u⟩ => (st μ B u).elim fun _ v => det_transpose ((of B)ᵀ * A) ▸ v.2.2.1,
    fun μ u => let ⟨y, a, _, b, _, d, e⟩ := (dq μ).1 u; ⟨y, a, e ▸ (subgroupEquivEqComapIdentity (affineHeightIdeal.appIdentity_4 a) b d).1⟩, ((aut n D μ₀ h).2.1 _ m).2.2⟩
  replace st : ∀ μ B, IsFrame D μ₀ μ B → B₀ᵀ *ᵥ comapIdentityMvPolynomial D J - padicIntDistinct J A B ∈ Ω ∧ Φ (B₀ᵀ *ᵥ comapIdentityMvPolynomial D J - padicIntDistinct J A B) = μ ∧ ((of B)ᵀ * A)ᵀ.det ≠ 0 ∧
      B = lamBinEntropy (fb (B₀ᵀ *ᵥ comapIdentityMvPolynomial D J - padicIntDistinct J A B)) ((of B)ᵀ * A)ᵀ := fun μ B u => by
    obtain ⟨w, v⟩ := st μ B u
    rwa [show padicIntDistinct J A B = B₀ᵀ *ᵥ comapIdentityMvPolynomial D J - w by
      rw [v.2.2.2, K.mulIdentityMulVecMulVecEq_2 ⟨_, rangeIdentity_3 w v.1⟩ v.2.2.1, K.iffMulVecMulVecMulNonsingInv ⟨_, rangeIdentity_3 w v.1⟩, f1, f2], sub_sub_cancel]
  obtain ⟨ψ, P⟩ := (DenseRange.piMap fun _ : Fin n => Rat.denseRange_cast (𝕜 := ℝ)).mem_nhds
    (addSubmonoidInProof_5 (show addSubmonoidInProof D J _ from fun v m => (pu.2.2.1.choose_spec v m).2))
  replace P : addSubmonoidInProof D J (ofRealIdentity_3 ℝ (- -ψ)) := (neg_neg ψ).symm ▸ P
  refine ⟨fb w₀, 1, -ψ, detMatrix A * ex J A (-ψ), c, ⟨_, K.fr⟩, ⟨Ω, fb, fun B => B₀ᵀ *ᵥ comapIdentityMvPolynomial D J - padicIntDistinct J A B, fun B => ((of B)ᵀ * A)ᵀ, op, afImpl,
    fun w v => ⟨_, rangeIdentity_3 w v⟩, fun B ⟨μ, u⟩ => ⟨AnalyticAt.pi ((mvPolynomialAeval_5.c _).intermediateFieldGt (K.analyticAtGtPolynomial ⟨μ, u⟩).2), ((IdealInrInlCondition.algebraicIndependentEqZero (𝓡 := analyticAtGtPolynomial B) (M := fun x => of x)
      (analyticAtGtMatrix B)).mul (.c A)).algebraicIndependentEqZero.det, (st μ B u).1, (st μ B u).2.2⟩, fun x u => ?_⟩, by simpa using K.detMatrix_2.mul (K.analyticAtCexp (-ψ)),
    fun B u => mul_ne_zero (inv_ne_zero (K.tr B u)) (inrNeZero _), K.mulEqSubring cone P, fun μ μ' B B' u u' ne => by_contra fun z => ?_, fun χ => ?_⟩
  · obtain ⟨Z, N, z⟩ := K.size
    obtain ⟨X, r, xNeZeroIsHomogeneousXNotMem, q⟩ := (((IdealInrInlCondition.c (of (fb w₀))ᵀ).mul (N := fun a => matrixInProof_12 a⁻¹) (𝓡 := subringInProof_22 {a | ArithmeticActionCondition_2 D μ₀ a} fun a => 1 + ‖matrixInProof_12 a *ᵥ comapIdentityMvPolynomial D J‖)
      fun i j => ⟨|Z|, N, abs_nonneg Z, fun a v => (norm_real _).trans_le (((le_add_of_nonneg_left (abs_nonneg _)).trans (z a v i j)).trans
        (mul_le_mul (le_abs_self Z) (pow_le_pow_left₀ (by positivity) (le_max_right _ _) N) (by positivity) (abs_nonneg Z)))⟩).mul (.c A)).det
    obtain ⟨R, -, w⟩ := cBound_23 (φ := fun μ : MatrixMvPolynomialCondition n ℂ => max ‖-((2 : ℂ)⁻¹ • ad D.L ℂ μ *ᵥ star μ)‖
      (X * max 1 (1 + ‖μ - (2 : ℂ)⁻¹ • ad D.L ℂ μ *ᵥ star μ‖) ^ r)) (by unfold ad; fun_prop) (‖Φ x‖ + 1)
    refine ⟨R, ((f x u).1.norm.eventually_lt_const (lt_add_one _)).mp (mem_of_superset (op.mem_nhds u) fun y v t => ?_)⟩
    obtain ⟨a, s, a1, s1, e⟩ := tr _ (bjImpl.mapsTo v)
    obtain ⟨p, p1, t', t1, rfl⟩ := comapIdentityIdentity_15 s1
    have a2 := (c.grp _ _ a1 (c.subgroupEquiv_2 p1)).1
    have s2 := (G D ℂ 2).smul_mem I (comapIdentityMembership t1)
    have ssImpl : star (I • comapIdentity t') = -(I • comapIdentity t') := by rw [star_smul, starEqComapIdentity_3, star_def, conj_I, neg_smul]
    rw [← isUnitIffEval, ← mulMemNonunits_2 (comapIdentityMembership p1) s2, ← matrixEqComapIdentity_2, ← mul_assoc, ← matrixInProof_12, ← matrixIdentity_185] at e
    generalize a * isUnitIffEval D p = a' at a2 e
    generalize I • comapIdentity t' = σ at s2 ssImpl e
    have e' : (2 : ℂ)⁻¹ • ad D.L ℂ (Φ y) *ᵥ star (Φ y) = σ := by
      rw [e, ← mulVec_mulVec, starEqMatrix_2, ← (K.auImpl a2).colIdentity, addIdentity_699 pu s2, star_add, ssImpl, starEqSub_2, ← mulVec_smul]
      refine Eq.trans (congrArg _ ?_) (matrixEqS_4 a2 s2)
      simp only [addIdentity_2, add_mulVec, mulVec_add, mulVec_sub, mulVec_neg, valueEqZero_5, toPIdentitySubgroupEquivEq (subMemSubmoduleMem_2 pu), toPIdentitySubgroupEquivEq s2, mulIdentityMvPolynomialEq pu s2, mulVecDotProductEq σ (comapIdentityMvPolynomial D J)]
      module
    have y1Impl := c.negMemMulVecMulVec (neg_mem s2) (matrixMulAssoc_2 (ofRealHomInProof (c.grp _ _ a2 a2).2.2.1) (matrixNeZero_32 (c.grp _ _ a2 a2).2) (matrixMembership_23 a2 m)
      (by rw [mulVec_mulVec, ← matrixIdentity_185, nonsing_inv_mul _ a2.1.isUnit, matrixEqOne_18, one_mulVec]; exact K.fr))
    rw [neg_neg, mulVec_mulVec, ← matrixIdentity_359 a2 s2, ← e] at y1Impl
    obtain ⟨g, d, y2⟩ := c.two _ _ _ y1Impl (rangeIdentity_3 y v)
    have hRLeY := congrArg det (f3Impl y)
    rw [y2, mulIdentity_1269, mulIdentity_1539, mulIdentity_1539, Matrix.mul_assoc, Matrix.mul_assoc, K.equivPerm_6 (neg_mem s2), det_mul, det_transpose, det_one] at hRLeY
    have maxInProof := w _ t.le
    rw [e', max_le_iff, e, ← mulVec_mulVec, addIdentity_699 pu s2, mulVec_add, matrixEqS_4 a2 s2, add_sub_cancel_right] at maxInProof
    exact ⟨_, _, g, ⟨(c.grp _ _ a2 a2).2, neg_mem s2, d, y2⟩, maxInProof.1, (inv_eq_of_mul_eq_one_right hRLeY).symm ▸ (q _ a2).trans maxInProof.2⟩
  · have s : A *ᵥ padicIntDistinct J A B' - A *ᵥ padicIntDistinct J A B ∈ G D ℂ 2 := by
      have : (1 - BinaryPolynomialImpl D ℂ) *ᵥ A *ᵥ padicIntDistinct J A B = (1 - BinaryPolynomialImpl D ℂ) *ᵥ A *ᵥ padicIntDistinct J A B' := funext fun i => not_not.1 fun v => z ⟨_, K.binaryPolynomialGt_3 cone i, v⟩
      rw [sub_mulVec, sub_mulVec, one_mulVec, one_mulVec] at this
      rw [show _ - _ = BinaryPolynomialImpl D ℂ *ᵥ (A *ᵥ padicIntDistinct J A B' - A *ᵥ padicIntDistinct J A B) by rw [mulVec_sub]; linear_combination (norm := module) -this]
      exact prodEqMul _
    have := (st _ _ (c.negMemMulVecMulVec s u)).2.1
    rw [← boundedDegreePolynomial (padicIntDistinct _ _ _), K.addIdentity_642 ⟨_, u⟩ s, add_sub_cancel, boundedDegreePolynomial, (st _ _ u').2.1] at this
    exact ne _ s (by rw [this, mulVec_mulVec, normIdentityLeAntisymmEq s, one_mulVec])
  · obtain ⟨j, u, v⟩ := ((aevalEqAlgebraMap_10 P χ).and (aevalEqAlgebraMap_10 P 0)).exists
    rw [zero_add] at v
    exact ⟨j, _, _, K.coneGrp cone u, K.coneGrp cone v, fun _ _ => inrNeZero _, fun _ _ => inrNeZero _⟩
theorem centerInvariantCone (cone : AutomorphicForms.BasisAevalIdentityCondition) (uniformBounds_19 : RangeAdjoinCondition) (aut : SubfieldCountableCondition) : ClosedFormsCondition := fun _ _ _ h _ A => let ⟨_, _, _, _, K⟩ := centerInvariant cone uniformBounds_19 aut h; K.iffClosedForms A
end MixedShimura.SeparatingForms
