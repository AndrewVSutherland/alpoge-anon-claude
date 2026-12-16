import P.InvariantKernelsAndNorms.TraceFormEmbeddings.MulVecMulVecTraceSum
import P.InvariantKernelsAndNorms.TraceFormEmbeddings.MvPolynomialIdentity

set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.MatrixPosDefCondition
open Matrix Complex PureShimura.L PureShimura.InvariantKernel PureShimura.InvariantKernel.A Filter Topology
open NormedSpace (exp)
open W (subgroupInProof_4)
open AutomorphicForms (StarCastGtCondition cardEqT kroneckerMapEqTrace BasisAevalIdentityCondition)
open AutomorphicForms.P (renameEqCoeff E mvPolynomialEqSum)
open N (IsUnitCondition ComapIdentitySubmoduleCondition)

section
variable {R : Type} [Field R] {a b : ℕ} {φ : Matrix (Fin a) (Fin b) R} {A : FlipCondition a R} {B : FlipCondition b R}
def subalgebraInProof_22 (φ : Matrix (Fin a) (Fin b) R) : Subalgebra R (FlipCondition a R × FlipCondition b R) where
  carrier := {p | p.1 * φ = φ * p.2}
  mul_mem' {p q} h k := show p.1 * q.1 * φ = φ * (p.2 * q.2) by
    rw [Matrix.mul_assoc, show q.1 * φ = _ from k, ← Matrix.mul_assoc, show p.1 * φ = _ from h, Matrix.mul_assoc]
  add_mem' {p q} h k := show (p.1 + q.1) * φ = φ * (p.2 + q.2) by
    rw [Matrix.add_mul, Matrix.mul_add, show q.1 * φ = _ from k, show p.1 * φ = _ from h]
  algebraMap_mem' c := by simp [Algebra.algebraMap_eq_smul_one]
theorem subalgebraInProof_49 (h : A * φ = φ * B) (p : IsUnit A.det) (q : IsUnit B.det) : A⁻¹ * φ = φ * B⁻¹ := by
  rw [← nonsing_inv_mul_cancel_left A (φ * B⁻¹) p, ← Matrix.mul_assoc A, h, mul_nonsing_inv_cancel_right _ _ q]
theorem mulIdentity_156 : (1 : FlipCondition a R) * φ = φ * (1 : FlipCondition b R) := (subalgebraInProof_22 φ).one_mem
theorem mulIdentity_90 (c : R) (h : A * φ = φ * B) : (c • A) * φ = φ * (c • B) := by rw [Matrix.smul_mul, h, Matrix.mul_smul]
theorem subalgebraInProof_34 {A' B'} (h : A * φ = φ * B) (k : A' * φ = φ * B') : (A * A') * φ = φ * (B * B') :=
  (subalgebraInProof_22 φ).mul_mem (x := (A, B)) (y := (A', B')) h k
theorem addIdentity_74 {A' B'} (h : A * φ = φ * B) (k : A' * φ = φ * B') : (A + A') * φ = φ * (B + B') := by
  rw [Matrix.add_mul, h, k, Matrix.mul_add]
theorem mulIdentity_153 {A' B'} (h : A * φ = φ * B) (k : A' * φ = φ * B') : (A - A') * φ = φ * (B - B') := by
  rw [Matrix.sub_mul, h, k, Matrix.mul_sub]
theorem powIdentity_80 (h : A * φ = φ * B) : A ^ 2 * φ = φ * B ^ 2 := by rw [sq, sq]; exact subalgebraInProof_34 h h
theorem mulVecMulVecCharZeroEq (h : A * φ = φ * B) (v : MatrixMvPolynomialCondition b R) : A *ᵥ φ *ᵥ v = φ *ᵥ B *ᵥ v := by rw [mulVec_mulVec, h, mulVec_mulVec]
theorem perfectFieldResidueField [CharZero R] {D : Dt} (l : MatrixMvPolynomialCondition D.n R →ₗ[R] R) (h : ∀ u v, l (ad D.L R u *ᵥ v) = 0) (x : MatrixMvPolynomialCondition D.n R) : l x = 0 := by
  obtain ⟨w, hw⟩ := (vecMul_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (detNeZero (R := R) D.mem).isUnit))
    fun i => l (Pi.single i 1)
  have e : ∀ v, l v = w ⬝ᵥ isKillingDistinct D.L R *ᵥ v := fun v => by
    rw [dotProduct_mulVec, show w ᵥ* _ = _ from hw, pi_eq_sum_univ' v, map_sum, ← pi_eq_sum_univ' v]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  rw [e, xEqZero_2 D.mem (x := w) (mulVec_injective (funext fun u => ?_)), zero_dotProduct]
  rw [mulVecDotProductEq, zero_mulVec, neg_eq_zero]
  refine eq_zero_of_vecMul_eq_zero (detNeZero D.mem) (dotProduct_eq_zero _ fun v => ?_)
  rw [← dotProduct_mulVec, vecMulTransposeDotProductMulVecEq, ← e, h, neg_zero]
end
open scoped Matrix.Norms.Operator in
theorem expMemS {a b : ℕ} {A : FlipCondition a ℝ} {B : FlipCondition b ℝ} (S : Subalgebra ℝ (FlipCondition a ℝ × FlipCondition b ℝ)) (h : (A, B) ∈ S) : (exp A, exp B) ∈ S :=
  S.toSubmodule.closed_of_finiteDimensional.mem_of_tendsto ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).prodMk
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) B)).tendsto_sum_nat (.of_forall fun _ => sum_mem fun k _ =>
      S.smul_mem (pow_mem h k) _)
theorem oneLtLog {n : ℕ} (Z : MatrixMvPolynomialCondition n ℂ) : ∃ u v, Z = comapIdentity u + I • comapIdentity v :=
  ⟨fun j => (Z j).re, fun j => (Z j).im, funext fun j => (re_add_im (Z j)).symm.trans (congrArg _ (mul_comm _ _))⟩
def Dv {n : ℕ} (G : ℝ → FlipCondition n ℂ) (A : FlipCondition n ℂ) : Prop := G 0 = 1 ∧ (∀ s t, G (s + t) = G s * G t) ∧
  ∀ l : FlipCondition n ℂ →ₗ[ℝ] ℂ, HasDerivAt (fun t => l (G t)) (l A) 0
theorem hasDerivAtGtDet_2 {n : ℕ} {M : ℝ → FlipCondition n ℂ} {A : FlipCondition n ℂ} (z : M 0 = 1) (h : ∀ i j, HasDerivAt (M · i j) (A i j) 0) :
    HasDerivAt (fun t => (M t).det) A.trace 0 := by
  simp only [det_apply']
  convert HasDerivAt.fun_sum fun (σ : Equiv.Perm (Fin n)) _ => (HasDerivAt.fun_finsetProd (u := Finset.univ)
    fun i _ => h (σ i) i).const_mul ((Equiv.Perm.sign σ : ℤ) : ℂ) using 1
  rw [Finset.sum_eq_single 1 (fun σ _ s => ?_) (by simp)]
  · simp [z, trace]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => smul_eq_zero_of_left ?_ _)
  obtain ⟨j, m, k⟩ := Finset.exists_mem_ne (Equiv.Perm.one_lt_card_support_of_ne_one s) i
  exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨k, Finset.mem_univ j⟩) (by rw [z, one_apply_ne (Equiv.Perm.mem_support.1 m)])
theorem hasDerivAtGtDet {n : ℕ} {G : ℝ → FlipCondition n ℂ} {A P M : FlipCondition n ℂ} (d : Dv G A) (e : P * M * P = P) :
    HasDerivAt (fun t => (renameEqCoeff P (G t * M)).det) (P * (A * M) * P).trace 0 :=
  hasDerivAtGtDet_2 (by rw [d.1, one_mul, AutomorphicForms.P.oneIdentity_57 e]) fun i j => (d.2.2 ((entryLinearMap ℝ ℂ i j).comp
    ((LinearMap.mulRight ℝ P).comp ((LinearMap.mulLeft ℝ P).comp (LinearMap.mulRight ℝ M))))).add_const _
theorem coeffEqSupport {ψ : ℝ → ℂ} (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ χ : ℝ → ℂ, HasDerivAt χ 0 0 ∧ ∀ s, ψ (s + t) = χ s * ψ t) : ψ 1 = ψ 0 := by
  have d : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ 0 t := fun t m => by
    obtain ⟨χ, p, q⟩ := h t m
    rw [← sub_self t] at p
    convert (p.comp_sub_const t t).mul_const (ψ t) using 1
    exacts [funext fun s => by rw [← q, sub_add_cancel], (zero_mul _).symm]
  exact constant_of_has_deriv_right_zero (fun t m => (d t m).continuousAt.continuousWithinAt)
    (fun t m => (d t (Set.Ico_subset_Icc_self m)).hasDerivWithinAt) 1 ⟨zero_le_one, le_rfl⟩
open scoped Matrix.Norms.Operator in
theorem expGt_26 {n : ℕ} (A : FlipCondition n ℝ) : Dv (fun t => (exp (t • A)).map ofReal) (A.map ofReal) :=
  ⟨by simp, fun s t => by
    dsimp only
    rw [add_smul, Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left s).smul_right t)]
    exact Matrix.map_mul (f := ofRealHom), fun l => GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.totalDegreeEqElim A (l.comp ofRealAm.toLinearMap.mapMatrix)⟩

variable {H D : Dt} {φ : Matrix (Fin D.n) (Fin H.n) ℝ} {z : MatrixMvPolynomialCondition D.n ℝ} {q : ℝ} {x y : MatrixMvPolynomialCondition H.n ℝ}
theorem hasDerivAtGtCastGt {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) {G : ℝ → FlipCondition D.n ℂ} {Z : MatrixMvPolynomialCondition D.n ℂ} (d : Dv G (ad D.L ℂ Z)) :
    HasDerivAt (fun t => D.castGt (G t) y) (-(I / 2) * (comapIdentity D.y₀ ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ (E D y)⁻¹ *ᵥ Z)) 0 := by
  obtain ⟨a, -, e⟩ := AutomorphicForms.P.chartImpl continuousContinuous comapIdentityConnectedComponentIn hy
  simp only [AutomorphicForms.P.castGtEqDet]
  convert hasDerivAtGtDet d (by rw [e, AutomorphicForms.P.interIdentity mvPolynomialEqSum]) using 1
  have k := a.2 ((E D y)⁻¹ *ᵥ Z)
  rw [mulVec_mulVec, mul_nonsing_inv _ a.1, one_mulVec] at k
  rw [← k, trace_mul_comm, ← mul_assoc, ← mul_assoc, AutomorphicForms.P.interIdentity mvPolynomialEqSum, e, traceIdentity]
  generalize (E D y)⁻¹ *ᵥ Z = W
  have t : (D.ofRealIdentity_2 D.y₀ ^ 2 * ad D.L ℂ W).trace = 0 := by
    have := congrArg (fun M => ((isKillingDistinct D.L ℂ)⁻¹ * M).trace) (show (D.ofRealIdentity_2 D.y₀ ^ 2 * ad D.L ℂ W)ᵀ * isKillingDistinct D.L ℂ =
      -(isKillingDistinct D.L ℂ * (ad D.L ℂ W * D.ofRealIdentity_2 D.y₀ ^ 2)) by
        simp only [Dt.ofRealIdentity_2, sq, transpose_mul, mul_assoc, mulIdentity_13, AutomorphicForms.P.mulIdentity_62 (mulIdentity_13 _), mul_neg, neg_mul, neg_neg])
    simp only [mul_neg, trace_neg, nonsing_inv_mul_cancel_left _ _ AutomorphicForms.P.isUnitDet_3] at this
    rw [trace_mul_comm, mul_nonsing_inv_cancel_right _ _ AutomorphicForms.P.isUnitDet_3, trace_transpose, trace_mul_comm (ad _ _ _)] at this
    linear_combination this / 2
  simp only [Dt.natDegreeNeEval_2, neg_mul, smul_mul_assoc, add_mul, trace_neg, trace_smul, trace_add, t, smul_eq_mul]
  rw [Dt.ofRealIdentity_2]; ring

structure matrixInProof_97 (H D : Dt) (φ : Matrix (Fin D.n) (Fin H.n) ℝ) (z : MatrixMvPolynomialCondition D.n ℝ) (q : ℝ) : Prop where
  hom : ∀ x, ad D.L ℝ (φ *ᵥ x) * φ = φ * ad H.L ℝ x
  zeroLocusGt : ad D.L ℝ z * φ = 0
  mem : ∀ y ∈ H.X, φ *ᵥ y + z ∈ D.X
  inj : Function.Injective φ.mulVec
  isKillingDistinct : φᵀ * isKillingDistinct D.L ℝ * φ = q • isKillingDistinct H.L ℝ
theorem ofRealIdentity_7 {a b c : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) (B : Matrix (Fin b) (Fin c) ℝ) :
    (A * B).map ofReal = A.map ofReal * B.map ofReal := Matrix.map_mul (f := ofRealHom)
namespace matrixInProof_97
variable (h : matrixInProof_97 H D φ z q)
include h
theorem adjoinEqA (x : MatrixMvPolynomialCondition H.n ℝ) : ad D.L ℝ (φ *ᵥ x) *ᵥ z = 0 := by rw [mulVecDotProductEq, mulVec_mulVec, h.zeroLocusGt, zero_mulVec, neg_zero]
theorem addEqMul_13 (y : MatrixMvPolynomialCondition H.n ℝ) : ad D.L ℝ (φ *ᵥ y + z) * φ = φ * ad H.L ℝ y := by rw [addIdentity_2, Matrix.add_mul, h.hom, h.zeroLocusGt, add_zero]
theorem ofRealIdentity_20 (Z : MatrixMvPolynomialCondition H.n ℂ) : ad D.L ℂ (φ.map ofReal *ᵥ Z) * φ.map ofReal = φ.map ofReal * ad H.L ℂ Z ∧
    ad D.L ℂ (φ.map ofReal *ᵥ Z) *ᵥ comapIdentity z = 0 := by
  obtain ⟨u, v, rfl⟩ := oneLtLog Z
  have r : ∀ x, ad D.L ℂ (comapIdentity (φ *ᵥ x)) * φ.map ofReal = φ.map ofReal * ad H.L ℂ (comapIdentity x) ∧ ad D.L ℂ (comapIdentity (φ *ᵥ x)) *ᵥ comapIdentity z = 0 :=
    fun x => ⟨by rw [comapIdentityEqOfRealHom, comapIdentityEqOfRealHom, ← ofRealIdentity_7, ← ofRealIdentity_7, h.hom], by rw [comapIdentityEqOfRealHom, ← comapIdentityEqOfReal, h.adjoinEqA, continuousComapIdentity, map_zero]⟩
  rw [mulVec_add, mulVec_smul, addIdentity_2, addIdentity_2, matrixMapSmulEq, matrixMapSmulEq, ← comapIdentityEqOfReal, ← comapIdentityEqOfReal, add_mulVec, smul_mulVec, (r _).2, (r _).2]
  exact ⟨addIdentity_74 (r u).1 (mulIdentity_90 I (r v).1), by simp⟩
theorem ofRealIdentity_2 (y : MatrixMvPolynomialCondition H.n ℝ) : D.ofRealIdentity_2 (φ *ᵥ y + z) * φ.map ofReal = φ.map ofReal * H.ofRealIdentity_2 y := by
  rw [Dt.ofRealIdentity_2, Dt.ofRealIdentity_2, comapIdentityEqOfRealHom, comapIdentityEqOfRealHom, ← ofRealIdentity_7, ← ofRealIdentity_7, h.addEqMul_13]
theorem comapIdentityIdentity_39 (y : MatrixMvPolynomialCondition H.n ℝ) : D.ofRealIdentity_2 (φ *ᵥ y + z) *ᵥ comapIdentity z = (0 : ℂ) • comapIdentity z := by
  rw [comapIdentityIdentity_4, addIdentity_2, add_mulVec, h.adjoinEqA, valueEqZero_5, add_zero, continuousComapIdentity, map_zero, zero_smul]
theorem pm (y : MatrixMvPolynomialCondition H.n ℝ) : D.pm (φ *ᵥ y + z) * φ.map ofReal = φ.map ofReal * H.pm y :=
  mulIdentity_90 _ (mulIdentity_153 (mulIdentity_90 I (h.ofRealIdentity_2 y)) (powIdentity_80 (h.ofRealIdentity_2 y)))
theorem natDegreeNeEval_2 (y : MatrixMvPolynomialCondition H.n ℝ) : D.natDegreeNeEval_2 (φ *ᵥ y + z) * φ.map ofReal = φ.map ofReal * H.natDegreeNeEval_2 y := by
  rw [Dt.natDegreeNeEval_2, Dt.natDegreeNeEval_2, ← neg_smul, ← neg_smul]
  exact mulIdentity_90 _ (addIdentity_74 (mulIdentity_90 I (h.ofRealIdentity_2 y)) (powIdentity_80 (h.ofRealIdentity_2 y)))
theorem e2 (Z : MatrixMvPolynomialCondition H.n ℂ) : D.e2 (φ.map ofReal *ᵥ Z) * φ.map ofReal = φ.map ofReal * H.e2 Z :=
  addIdentity_74 (addIdentity_74 mulIdentity_156 (h.ofRealIdentity_20 Z).1) (mulIdentity_90 _ (powIdentity_80 (h.ofRealIdentity_20 Z).1))
omit h in
theorem comapIdentityEqOfReal_2 (y : MatrixMvPolynomialCondition H.n ℝ) : comapIdentity (φ *ᵥ y + z) = φ.map ofReal *ᵥ comapIdentity y + comapIdentity z := by rw [← comapIdentityEqOfReal, continuousComapIdentity, map_add]; rfl
theorem co (hy : y ∈ H.X) (hx : x ∈ H.X) : D.co (φ *ᵥ y + z) (φ *ᵥ x + z) = φ.map ofReal *ᵥ H.co y x := by
  have k := subalgebraInProof_49 (addIdentity_74 (subalgebraInProof_34 (h.pm x) (h.pm y)) (subalgebraInProof_34 (mulIdentity_153 mulIdentity_156 (h.pm x)) (mulIdentity_153 mulIdentity_156 (h.pm y))))
    (((continuousContinuous D).1 _ (h.mem y hy)).2 _ (h.mem x hx)).2.2.1.isUnit (((continuousContinuous H).1 _ hy).2 _ hx).2.2.1.isUnit
  rw [Dt.co, Dt.co, comapIdentityEqOfReal_2, mulVec_add, (addIdentity_175 (h.comapIdentityIdentity_39 x)).1, mulVecMulVecCharZeroEq (h.pm x), mulVec_smul, ← mulVecMulVecCharZeroEq k]
  simp
theorem injectiveOfReal : Function.Injective (φ.map ofReal).mulVec := (injective_iff_map_eq_zero (φ.map ofReal).mulVecLin).2 fun Z e => by
  have p : ∀ f : ℂ →ₗ[ℝ] ℝ, (fun i => f (Z i)) = 0 := fun f => h.inj (funext fun i => by
    simpa [mulVec, dotProduct, ← real_smul] using congrArg f (congrFun e i))
  exact funext fun i => Complex.ext (congrFun (p reLm) i) (congrFun (p imLm) i)
theorem algebraicIndependentEqZero {g : FlipCondition D.n ℂ} {g' : FlipCondition H.n ℂ} (e : g * φ.map ofReal = φ.map ofReal * g') (f : g *ᵥ comapIdentity z = comapIdentity z) (hy : y ∈ H.X) :
    ComapIdentitySubmoduleCondition D g (φ *ᵥ x + z) (φ *ᵥ y + z) ↔ ComapIdentitySubmoduleCondition H g' x y := by
  rw [ComapIdentitySubmoduleCondition, ComapIdentitySubmoduleCondition, comapIdentityEqOfReal_2, comapIdentityEqOfReal_2, mulVec_add, f, add_sub_add_right_eq_sub, mulVecMulVecCharZeroEq e, ← mulVec_sub, mulVecMulVecCharZeroEq (h.natDegreeNeEval_2 y), h.injectiveOfReal.eq_iff,
    and_iff_right hy, and_iff_right (h.mem y hy)]
theorem comapIdentityIdentity_57 (y : MatrixMvPolynomialCondition H.n ℝ) (Z : MatrixMvPolynomialCondition H.n ℂ) : comapIdentity (φ *ᵥ y + z) ⬝ᵥ PureShimura.isKillingDistinct D.L ℂ *ᵥ φ.map ofReal *ᵥ Z = q * (comapIdentity y ⬝ᵥ PureShimura.isKillingDistinct H.L ℂ *ᵥ Z) := by
  have k : comapIdentity z ⬝ᵥ PureShimura.isKillingDistinct D.L ℂ *ᵥ φ.map ofReal *ᵥ Z = 0 :=
    perfectFieldResidueField ((dotProductBilin ℂ ℂ (comapIdentity z)).comp ((PureShimura.isKillingDistinct D.L ℂ).mulVecLin.comp (φ.map ofReal).mulVecLin)) (fun u v => by
      change comapIdentity z ⬝ᵥ _ *ᵥ _ *ᵥ _ = 0
      rw [← mulVecMulVecCharZeroEq (h.ofRealIdentity_20 u).1, ← neg_eq_zero, ← vecMulTransposeDotProductMulVecEq, (h.ofRealIdentity_20 u).2, zero_dotProduct]) Z
  rw [comapIdentityEqOfReal_2, add_dotProduct, k, add_zero, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, ofRealIdentity_10, ofRealIdentity_10,
    ← transpose_map, ← ofRealIdentity_7, ← ofRealIdentity_7, h.isKillingDistinct, ← smul_eq_mul, ← dotProduct_smul, ← smul_mulVec]
  congr 2
  exact Matrix.ext fun _ _ => ofReal_mul _ _
theorem differentiableAtGtTop (k : ModelClosedConditionCondition) {f : MatrixMvPolynomialCondition D.n ℝ → ℂ} (a : D.OpensDifferentiableAtToMulData f) : H.OpensDifferentiableAtToMulData fun y => f (φ *ᵥ y + z) := by
  obtain ⟨F, p, r⟩ := ((k D _ (h.mem _ mvPolynomialEqSum)).1 f).1 a
  exact ⟨fun ξ => F (φ.map ofReal *ᵥ ξ), p.comp (LinearMap.toContinuousLinearMap (φ.map ofReal).mulVecLin).differentiableOn
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨_, h.mem x hx, h.co mvPolynomialEqSum hx⟩), fun x hx => (r _ (h.mem x hx)).trans (congrArg F (h.co mvPolynomialEqSum hx))⟩
theorem castGtDet (k : ModelClosedConditionCondition) {f : MatrixMvPolynomialCondition D.n ℝ → ℂ} (a : f ∈ D.castGtDet) : (fun y => f (φ *ᵥ y + z)) ∈ H.castGtDet := by
  obtain ⟨a, C, c, b⟩ := a
  refine ⟨h.differentiableAtGtTop k a, |C| * (1 + ‖z‖ + ‖LinearMap.toContinuousLinearMap φ.mulVecLin‖) ^ c, c, fun y hy => (b _ (h.mem y hy)).trans ?_⟩
  have t : ‖φ *ᵥ y‖ ≤ _ := (LinearMap.toContinuousLinearMap φ.mulVecLin).le_opNorm y
  rw [mul_assoc, ← mul_pow]
  gcongr
  · exact le_abs_self C
  · nlinarith [norm_add_le (φ *ᵥ y) z, norm_nonneg y, norm_nonneg z, norm_nonneg (LinearMap.toContinuousLinearMap φ.mulVecLin)]
theorem normLeC : matrixInProof_97 H (AutomorphicForms.P.normLeC (h.mem _ mvPolynomialEqSum)) φ z q := ⟨h.hom, h.zeroLocusGt, fun y hy => (AutomorphicForms.P.connectedComponentInEqCastGtEq _).ge (h.mem y hy), h.inj, h.isKillingDistinct⟩

variable (cn : BasisAevalIdentityCondition) (bs : D.y₀ = φ *ᵥ H.y₀ + z) {a b : ℕ} (differentiableOnIdentity : b * q = a)
include cn bs differentiableOnIdentity
theorem aevalIff_8 {G : ℝ → FlipCondition D.n ℂ} {G' : ℝ → FlipCondition H.n ℂ} {Z : MatrixMvPolynomialCondition H.n ℂ} (d : Dv G (ad D.L ℂ (φ.map ofReal *ᵥ Z))) (d' : Dv G' (ad H.L ℂ Z))
    (hx : x ∈ H.X) (t : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnitCondition D (G t) ∧ IsUnitCondition H (G' t) ∧ ∃ y, ComapIdentitySubmoduleCondition H (G' t) x y ∧
      ComapIdentitySubmoduleCondition D (G t) (φ *ᵥ x + z) (φ *ᵥ y + z)) : D.castGt (G 1) (φ *ᵥ x + z) ^ b = H.castGt (G' 1) x ^ a := by
  have := coeffEqSupport (ψ := fun t => D.castGt (G t) (φ *ᵥ x + z) ^ b / H.castGt (G' t) x ^ a) fun s m => by
    obtain ⟨p, p', y, r', r⟩ := t s m
    refine ⟨fun t => D.castGt (G t) (φ *ᵥ y + z) ^ b / H.castGt (G' t) y ^ a, ?_, fun u => by
      rw [d.2.1, d'.2.1, ((cn D).1 _ p _ (h.mem x hx) _ r).2.1, ((cn H).1 _ p' _ hx _ r').2.1, mul_pow, mul_pow, mul_div_mul_comm]⟩
    have e := AutomorphicForms.P.castGtEqOne cn r'.1
    convert ((hasDerivAtGtCastGt r.1 d).fun_pow b).fun_div ((hasDerivAtGtCastGt r'.1 d').fun_pow a) (by simp [d'.1, e]) using 1
    have k : E D (φ *ᵥ y + z) * φ.map ofReal = φ.map ofReal * E H y := by rw [E, bs, h.co mvPolynomialEqSum r'.1]; exact h.e2 _
    rw [mulVecMulVecCharZeroEq (subalgebraInProof_49 k (AutomorphicForms.P.chartImpl continuousContinuous comapIdentityConnectedComponentIn r.1).1.1 (AutomorphicForms.P.chartImpl continuousContinuous comapIdentityConnectedComponentIn r'.1).1.1), bs, h.comapIdentityIdentity_57, d.1, d'.1, e,
      AutomorphicForms.P.castGtEqOne cn r.1, show (a : ℂ) = b * q by exact_mod_cast differentiableOnIdentity.symm]
    ring
  obtain ⟨-, p', y, r', -⟩ := t 1 ⟨zero_le_one, le_rfl⟩
  simp only [d.1, d'.1, AutomorphicForms.P.castGtEqOne cn hx, AutomorphicForms.P.castGtEqOne cn (h.mem x hx), one_pow, div_one] at this
  exact (div_eq_one_iff_eq (pow_ne_zero _ ((cn H).1 _ p' _ hx _ r').1)).1 this
end matrixInProof_97
end PureShimura.FixedLocusForms.MatrixPosDefCondition
