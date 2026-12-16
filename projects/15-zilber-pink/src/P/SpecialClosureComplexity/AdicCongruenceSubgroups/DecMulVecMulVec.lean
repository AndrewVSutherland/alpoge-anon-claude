import P.SpecialClosureComplexity.AdicCongruenceSubgroups.IndexDivisors
import P.PureShimuraVarieties.ShimuraDatumOperations.Coord

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds.genSubgroupEquiv
open Matrix NumberField
open L (MvPolynomialIsHomogeneousCondition mulVecDotProductEq traceIdentity mulIdentity_13 matrixCastEq matrixMapNegEq)
open E (snocLast)
open InvariantKernel (matrixInProof_8)

section
variable {n m : ℕ} {L : LieLattice n} {L₁ : LieLattice m} {K K' : Type} [Field K] [Field K'] {v : Val K} {r s : ℝ} {ι κ μ : Type}
theorem aEqB_2 [Fintype κ] [DecidableEq κ] {A B : Matrix ι κ K} (h : ∀ y, A *ᵥ y = B *ᵥ y) : A = B :=
  Matrix.ext fun i j => by simpa using congrFun (h (Pi.single j 1)) i
section
variable {F : Type} [FunLike F K K'] [RingHomClass F K K'] (f : F)
theorem valuationSubringGtMul [Fintype κ] (A : Matrix ι κ K) (B : Matrix κ μ K) : (A * B).map f = A.map f * B.map f :=
  Matrix.ext fun i j => by simp [mul_apply, map_sum]
theorem mulVecDotProductEq_7 [Fintype κ] (A : Matrix ι κ K) (x : κ → K) : f ∘ (A *ᵥ x) = A.map f *ᵥ (f ∘ x) :=
  funext fun i => by simp [mulVec, dotProduct, map_sum]
theorem aevalInProof (A B : Matrix ι κ K) : (A - B).map f = A.map f - B.map f := Matrix.ext fun i j => by simp
theorem matrixEqOne_19 [DecidableEq κ] : (1 : Matrix κ κ K).map f = 1 := Matrix.map_one _ (map_zero f) (map_one f)
theorem rootMultiplicityEqD (t : Finset μ) (A : μ → Matrix ι κ K) : (∑ i ∈ t, A i).map f = ∑ i ∈ t, (A i).map f :=
  Matrix.ext fun i j => by simp [Matrix.sum_apply, map_sum]
theorem traceIdentity_11 [Fintype κ] (A : Matrix κ κ K) : f A.trace = (A.map f).trace := by simp [trace, map_sum]
theorem algebraMapIdentity_2 (x : MatrixMvPolynomialCondition n K) : (ad L K x).map f = ad L K' (f ∘ x) := Matrix.ext fun i j => by simp [ad, Matrix.sum_apply, map_sum]
end
theorem sumEqZero_2 [Fintype κ] (f : K →+* K') {A : Matrix ι κ K} {C : Matrix μ κ K} (h : ∀ y, A *ᵥ y = 0 → C *ᵥ y = 0) {y : κ → K'}
    (a : A.map f *ᵥ y = 0) : C.map f *ᵥ y = 0 := by
  let _ := f.toAlgebra
  have e : ∀ (φ : K' →ₗ[K] K) (x : κ → K), φ ((f ∘ x) ⬝ᵥ y) = x ⬝ᵥ (φ ∘ y) := fun φ x => by
    rw [dotProduct, map_sum]; exact Finset.sum_congr rfl fun j _ => φ.map_smul (x j) (y j)
  exact funext fun i => (Module.forall_dual_apply_eq_zero_iff K _).1 fun φ => (e φ (C i)).trans
    (congrFun (h (φ ∘ y) (funext fun k => (e φ (A k)).symm.trans ((congrArg φ (congrFun a k)).trans φ.map_zero))) i)
variable {h y : MatrixMvPolynomialCondition n K} {i j : ℤ}
theorem addLeN : y ∈ wt L h i ↔ ad L K h *ᵥ y = (i : K) • y := by simp [wt, Module.End.mem_eigenspace_iff]
theorem yMembership_2 (l : j ≤ i) (a : y ∈ wt L h j) : y ∈ lo L h i := le_iSup₂ (f := fun j (_ : j ≤ i) => wt L h j) j l a
theorem castDiv (V : Submodule K (MatrixMvPolynomialCondition n K)) (a : ∀ j ≤ i, ∀ y ∈ wt L h j, y ∈ V) : lo L h i ≤ V := iSup₂_le a
theorem yMemV_2 {c : ℕ} (z : Zd L c h) (V : Submodule K (MatrixMvPolynomialCondition n K)) (a : ∀ j, ∀ y ∈ wt L h j, y ∈ V) (y : MatrixMvPolynomialCondition n K) : y ∈ V :=
  (z.ge.trans (iSup₂_le fun j _ => a j)) trivial
theorem comapBound_2 {h₁ : MatrixMvPolynomialCondition m K} {M : Matrix (Fin m) (Fin n) K} (e : M * ad L K h = ad L₁ K h₁ * M) (a : y ∈ lo L h i) :
    M *ᵥ y ∈ lo L₁ h₁ i := castDiv ((lo L₁ h₁ i).comap M.mulVecLin) (fun j l y b => yMembership_2 l (addLeN.2 (by
  rw [mulVecLin_apply, mulVec_mulVec, ← e, ← mulVec_mulVec, addLeN.1 b, mulVec_smul]))) a
theorem submoduleMapAddMem (f : K →+* K') (a : y ∈ lo L h i) : f ∘ y ∈ lo L (f ∘ h) i := by
  let V : Submodule K (MatrixMvPolynomialCondition n K) := ⟨⟨⟨{y | f ∘ y ∈ lo L (f ∘ h) i}, fun {x y} a b =>
    (congrArg (· ∈ lo L (f ∘ h) i) (funext fun k => f.map_add (x k) (y k))).mpr (add_mem a b)⟩,
    (congrArg (· ∈ lo L (f ∘ h) i) (funext fun k => f.map_zero)).mpr (zero_mem _)⟩, fun c x a =>
    (congrArg (· ∈ lo L (f ∘ h) i) (funext fun k => f.map_mul c (x k))).mpr (Submodule.smul_mem _ (f c) a)⟩
  refine castDiv V (fun j l y b => yMembership_2 l (addLeN.2 ?_)) a
  rw [← algebraMapIdentity_2, ← mulVecDotProductEq_7, addLeN.1 b]; exact funext fun k => by simp
theorem depIdentity_8 {z : FlipCondition n K} (hz : z ∈ cenImpl L K) (a : MatrixMvPolynomialCondition n K) : ad L K (z *ᵥ a) = z * ad L K a := aEqB_2 fun y => by
  rw [mulVecDotProductEq, mulVec_mulVec, ← hz, ← mulVec_mulVec, ← mulVec_mulVec, mulVecDotProductEq a, mulVec_neg]
theorem aevalGtEval (σ : K ≃+* K) {z : FlipCondition n K} (hz : z ∈ cenImpl L K) : z.map σ ∈ cenImpl L K := fun x => by
  rw [show x = σ ∘ σ.symm ∘ x from funext fun k => by simp, ← algebraMapIdentity_2, ← valuationSubringGtMul, ← valuationSubringGtMul, hz]
theorem spec {c : ℕ} (z : Zd L c h) {a : K} (m : a ∈ spectrum K (ad L K h)) : ∃ i : ℤ, a = i := by
  by_contra! e
  refine m (mulVec_surjective_iff_isUnit.1 (yMemV_2 z (LinearMap.range (mulVecLin _)) fun j y b => ⟨(a - j)⁻¹ • y, ?_⟩))
  rw [mulVecLin_apply, mulVec_smul, sub_mulVec, addLeN.1 b, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, ← sub_smul,
    inv_smul_smul₀ (sub_ne_zero.2 (e j))]

structure MatrixCenDecData (L : LieLattice n) (L₁ : LieLattice m) (J : Matrix (Fin m) (Fin n) K) (J' : Matrix (Fin n) (Fin m) K) (ε : FlipCondition n K) : Prop where
  a : J' * J = ε
  b : J * ε = J
  c : ε * J' = J'
  d : J * J' ∈ cenImpl L₁ K
  e : ε ∈ cenImpl L K
  f : ∀ a, ad L₁ K (J *ᵥ a) = J * ad L K a * J'
variable {J : Matrix (Fin m) (Fin n) K} {J' : Matrix (Fin n) (Fin m) K} {ε : FlipCondition n K} (p : MatrixCenDecData L L₁ J J' ε)
include p
theorem MatrixCenDecData.mulIdentity_162 (y : MatrixMvPolynomialCondition m K) : J * ad L K (J' *ᵥ y) = ad L₁ K y * J := by
  have := congrArg (· * J) (p.f (J' *ᵥ y))
  simp only [mulVec_mulVec, depIdentity_8 p.d, p.d y] at this
  rwa [Matrix.mul_assoc, Matrix.mul_assoc, p.a, p.b, Matrix.mul_assoc, p.a, Matrix.mul_assoc, ← p.e, ← Matrix.mul_assoc, p.b,
    eq_comm] at this
theorem MatrixCenDecData.mulIdentity_250 (y : MatrixMvPolynomialCondition m K) : J' * ad L₁ K y = ad L K (J' *ᵥ y) * J' := by
  have := congrArg (J' * ·) (p.f (J' *ᵥ y))
  simp only [mulVec_mulVec, depIdentity_8 p.d, ← Matrix.mul_assoc, p.a, p.c] at this
  rwa [p.e, Matrix.mul_assoc, p.c] at this
theorem MatrixCenDecData.isKillingDistinct : Jᵀ * isKillingDistinct L₁ K = isKillingDistinct L K * J' := aEqB_2 fun y => funext fun k => by
  have : ∀ a, a ⬝ᵥ (Jᵀ * PureShimura.isKillingDistinct L₁ K) *ᵥ y = a ⬝ᵥ (PureShimura.isKillingDistinct L K * J') *ᵥ y := fun a => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, traceIdentity, traceIdentity, p.f, Matrix.mul_assoc, p.mulIdentity_250,
      Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, p.a, ← p.e, ← depIdentity_8 p.e, mulVec_mulVec, p.c]
  simpa using this (Pi.single k 1)
theorem MatrixCenDecData.map (σ : K ≃+* K) : MatrixCenDecData L L₁ (J.map σ) (J'.map σ) (ε.map σ) :=
  ⟨by rw [← valuationSubringGtMul, p.a], by rw [← valuationSubringGtMul, p.b], by rw [← valuationSubringGtMul, p.c], valuationSubringGtMul σ J J' ▸ aevalGtEval σ p.d, aevalGtEval σ p.e, fun x => by
    rw [show x = σ ∘ σ.symm ∘ x from funext fun k => by simp, ← mulVecDotProductEq_7, ← algebraMapIdentity_2, ← algebraMapIdentity_2, ← valuationSubringGtMul, ← valuationSubringGtMul, p.f]⟩
omit p

variable {T : Submodule K (MatrixMvPolynomialCondition n K)} (R : MemLineSpanInclData L T) {a : MatrixMvPolynomialCondition n K} (k : Fin R.m)
theorem existsSubmoduleMemSpanSingleton (y : MatrixMvPolynomialCondition n K) : ∃ c : K, c • R.z k = R.π k *ᵥ y := Submodule.mem_span_singleton.1 ((R.dec y).2 k)
theorem aEqB_20 {A B : Matrix ι (Fin n) K} (p : ∀ a ∈ T, A *ᵥ a = B *ᵥ a) (q : ∀ k, A *ᵥ R.z k = B *ᵥ R.z k) : A = B :=
  aEqB_2 fun y => by
    rw [← sub_add_cancel y (∑ k, R.π k *ᵥ y), mulVec_add, mulVec_add, p _ (R.dec y).1, mulVec_sum, mulVec_sum]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => let ⟨c, e⟩ := existsSubmoduleMemSpanSingleton R k y; by rw [← e, mulVec_smul, mulVec_smul, q])
theorem sumIdentity_85 (m : a ∈ T) : ad L K a * R.π k = R.α k a • R.π k := aEqB_2 fun y => by
  obtain ⟨c, e⟩ := existsSubmoduleMemSpanSingleton R k y
  rw [← mulVec_mulVec, smul_mulVec, ← e, mulVec_smul, ((R.mulEqDiagonal_2 a m).2 k).1, smul_comm]
theorem sumIdentityMulVecSumEq (m : a ∈ T) : R.π k * ad L K a = R.α k a • R.π k := aEqB_20 R
  (fun b q => by rw [← mulVec_mulVec, smul_mulVec, (R.mulEqDiagonal_2 a m).1 b q, (R.continuousLinearMapProj k).2.2.2 b q, mulVec_zero, smul_zero]) fun j => by
    rw [← mulVec_mulVec, smul_mulVec, ((R.mulEqDiagonal_2 a m).2 j).1, mulVec_smul]
    obtain rfl | e := eq_or_ne k j
    exacts [rfl, by rw [(R.continuousLinearMapProj j).2.2.1 k e, smul_zero, smul_zero]]
theorem mulIdentity_867 : R.π k * R.π k = R.π k := aEqB_2 fun y => by
  obtain ⟨c, e⟩ := existsSubmoduleMemSpanSingleton R k y
  rw [← mulVec_mulVec, ← e, mulVec_smul, (R.continuousLinearMapProj k).2.1]
theorem sumMemT (y : MatrixMvPolynomialCondition n K) : (1 - ∑ k, R.π k) *ᵥ y ∈ T := by
  rw [sub_mulVec, one_mulVec, sum_mulVec]; exact (R.dec y).1
theorem sumEqA_2 (m : a ∈ T) : (1 - ∑ k, R.π k) *ᵥ a = a := by
  rw [sub_mulVec, one_mulVec, sum_mulVec, Finset.sum_eq_zero fun k _ => (R.continuousLinearMapProj k).2.2.2 a m, sub_zero]
theorem sumEqZero_45 : (1 - ∑ k, R.π k) * R.π k = 0 := aEqB_2 fun y => by
  obtain ⟨c, e⟩ := existsSubmoduleMemSpanSingleton R k y
  rw [← mulVec_mulVec, ← e, mulVec_smul, sub_mulVec, one_mulVec, sum_mulVec, Finset.sum_eq_single k
    (fun j _ q => (R.continuousLinearMapProj k).2.2.1 j q) (by simp), (R.continuousLinearMapProj k).2.1, sub_self, smul_zero, zero_mulVec]
theorem valueEqZero_261 (m : a ∈ T) (b : y ∈ wt L a i) (e : R.α k a ≠ i) : R.π k *ᵥ y = 0 := by
  have := congrArg (· *ᵥ y) (sumIdentityMulVecSumEq R k m)
  simp only [← mulVec_mulVec, addLeN.1 b, mulVec_smul, smul_mulVec] at this
  exact (smul_eq_zero.1 ((sub_smul _ _ _).trans (sub_eq_zero.2 this.symm))).resolve_left (sub_ne_zero.2 e)
theorem subringInProof_14 {c : ℕ} (m : a ∈ T) (z : Zd L c a) : ∃ i : ℤ, R.α k a = i := by
  by_contra! e
  exact (R.continuousLinearMapProj k).1 ((R.continuousLinearMapProj k).2.1.symm.trans (yMemV_2 z (LinearMap.ker (R.π k).mulVecLin) (fun j y b => valueEqZero_261 R k m b (e j)) _))
theorem valuationSubringEqK : R.valuationSubringInProof_2 (R.valuationSubringInProof_2 k) = k := R.inj _ _ fun a m => by rw [((R.mulEqDiagonal_2 a m).2 (R.valuationSubringInProof_2 k)).2, ((R.mulEqDiagonal_2 a m).2 k).2, neg_neg]
variable [CharZero K]
theorem valueEqZero_386 (m : a ∈ T) (z : R.z k ∈ lo L (-a) (-1)) (b : y ∈ lo L a 0) : R.π k *ᵥ y = 0 :=
  castDiv (LinearMap.ker (R.π k).mulVecLin) (fun i l y b => valueEqZero_261 R k m b fun e => (R.continuousLinearMapProj k).1 ((R.continuousLinearMapProj k).2.1.symm.trans
    (castDiv (LinearMap.ker (R.π k).mulVecLin) (fun j l' y b => valueEqZero_261 R k (neg_mem m) b fun e' => by
      rw [map_neg, e] at e'; norm_cast at e'; omega) z))) b
theorem aevalElim {A : Matrix ι (Fin n) K} (p : ∀ a ∈ T, A * ad L K a = R.α k a • A) : A = A * R.π k := by
  have q : ∀ a ∈ T, ∀ y, A *ᵥ ad L K a *ᵥ y = R.α k a • A *ᵥ y := fun a m y => by rw [mulVec_mulVec, p a m, smul_mulVec]
  refine aEqB_20 R (fun b m => ?_) fun j => ?_
  · have := q _ (R.co k).1 b
    rw [(R.mulEqDiagonal_2 _ (R.co k).1).1 b m, ((R.co k).2.2 k).1, (R.co k).2.1, mulVec_zero, eq_comm, smul_eq_zero] at this
    rw [← mulVec_mulVec, (R.continuousLinearMapProj k).2.2.2 b m, mulVec_zero, this.resolve_left (by norm_num)]
  · obtain rfl | e := eq_or_ne k j
    · rw [← mulVec_mulVec, (R.continuousLinearMapProj k).2.1]
    · obtain ⟨a, m, w⟩ : ∃ a ∈ T, R.α j a - R.α k a ≠ 0 := by
        by_contra! w
        exact e (R.inj _ _ fun a m => (sub_eq_zero.1 (w a m)).symm)
      have := q a m (R.z j)
      rw [((R.mulEqDiagonal_2 a m).2 j).1, mulVec_smul, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at this
      rw [← mulVec_mulVec, (R.continuousLinearMapProj j).2.2.1 k e, mulVec_zero, this.resolve_left w]
theorem valuationSubringEqMul : (R.π (R.valuationSubringInProof_2 k))ᵀ * isKillingDistinct L K = isKillingDistinct L K * R.π k := by
  have p : ∀ k, (R.π (R.valuationSubringInProof_2 k))ᵀ * isKillingDistinct L K = (R.π (R.valuationSubringInProof_2 k))ᵀ * isKillingDistinct L K * R.π k := fun k => aevalElim R k fun a m => by
    rw [Matrix.mul_assoc, ← neg_neg (isKillingDistinct L K * _), ← mulIdentity_13, mul_neg, ← Matrix.mul_assoc, ← transpose_mul, sumIdentity_85 R _ m,
      ((R.mulEqDiagonal_2 a m).2 k).2, transpose_smul, smul_mul_assoc, neg_smul, neg_neg]
  have := congrArg transpose (p (R.valuationSubringInProof_2 k))
  simp only [valuationSubringEqK, transpose_mul, transpose_transpose, matrixCastEq] at this
  rw [this, p k, Matrix.mul_assoc]
theorem mulIdentity_293 (z : ε ∈ cenImpl L K) : R.π k * ε * R.π k = R.π k * ε := (aevalElim R k fun a m => by
  rw [Matrix.mul_assoc, z, ← Matrix.mul_assoc, sumIdentityMulVecSumEq R k m, smul_mul_assoc]).symm
include R in
theorem xMembership_12 (z : ε ∈ cenImpl L K) (m : a ∈ T) : ε *ᵥ a ∈ T := by
  have := (R.dec (ε *ᵥ a)).1
  rwa [Finset.sum_eq_zero fun k _ => by
    rw [mulVec_mulVec, ← mulIdentity_293 R k z, ← mulVec_mulVec, (R.continuousLinearMapProj k).2.2.2 a m, mulVec_zero], sub_zero] at this

omit [CharZero K]
theorem subringInProof_39 {x : ι → K} (a : subringInProof v r x) (l : r ≤ s) : subringInProof v s x := fun i => (a i).trans l
theorem valGtBound {A : Matrix ι κ K} (a : matrixInProof_25 v r A) (l : r ≤ s) : matrixInProof_25 v s A := fun i j => (a i j).trans l
theorem subringInProof_103 {x y : ι → K} (a : subringInProof v r x) (b : subringInProof v r y) : subringInProof v r (x - y) := by
  rw [sub_eq_add_neg]; exact subringInProof.add a fun i => by simpa using b i
theorem matrixInProof_316 [Fintype ι] {π : ι → FlipCondition n K} (l : 1 ≤ r) (a : ∀ i, matrixInProof_25 v r (π i)) : matrixInProof_25 v r (1 - ∑ i, π i) := fun i =>
  subringInProof_103 (valGtBound matrixMatrix_2 l i) fun j => by
    rw [Matrix.sum_apply]; exact logBound_12 _ (one_pos.le.trans l) fun k _ => a k i j
theorem traceLeR {A : FlipCondition n K} (a : matrixInProof_25 v r A) (l : 0 ≤ r) : v.ν A.trace ≤ r := logBound_12 _ l fun i _ => a i i
end
theorem idealEqLog (l : PrImpl) {N : ℕ} (h : 0 < N) : ‖(N : ℚ_[l])‖ = ((l.1 : ℝ) ^ N.factorization l)⁻¹ := by
  rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 h.ne'), Padic.valuation_natCast, Nat.factorization_def _ l.2,
    _root_.zpow_neg, zpow_natCast]
theorem expLeY (l : PrImpl) : (1 : ℝ) ≤ l.1 := Nat.one_le_cast.2 l.2.one_le
variable {ι κ : Type} {l : ℕ} [Fact l.Prime] (v : valuationSubringInProof l) (σ : ℂ ≃+* ℂ)
theorem normIdentity_8 (N : ℕ) : v.ν N = ‖(N : ℚ_[l])‖ := by rw [← v.nm, map_natCast v.κ]
theorem matrixToVal_2 {r : ℝ} {A : Matrix ι κ ℚ_[l]} (a : matrixInProof_25 (subIffIdeal l) r A) : matrixInProof_25 v.toVal r (A.map v.κ) := fun i j => (v.nm _).trans_le (a i j)
theorem matrixIdentity_126 {n : ℕ} (g : subalgebraInProof_2 n) : (existsCastSubmatrix l g).1.map v.κ = matrixInProof_8 g.1 := Matrix.ext fun i j => map_ratCast v.κ _
theorem matrixIdentity_80 (A : Matrix ι κ ℚ) : (matrixInProof_8 A).map σ = matrixInProof_8 A := Matrix.ext fun i j => map_ratCast σ _
theorem aIdentity_26 {F : snocLast} {A : Matrix ι κ ℂ} (a : IntegralBoundLieCondition F A) (e : ValuationAlgebraMapCondition F σ (.refl ℂ)) : A.map σ = A := Matrix.ext fun i j => e _ (a i j)
theorem matrixInProof_180 (polynomialIdentityLog : MatrixSubalgebraCondition) (w : Val ℂ) {q q₁ : ℕ} {A : Matrix ι κ ℂ} (a : MatrixCastCondition q A) (d : q ∣ q₁) (p : 0 < q₁) :
    matrixInProof_25 w (w.ν q₁)⁻¹ (A.map σ) := fun i j => by
  obtain ⟨k, rfl⟩ := d
  have := (polynomialIdentityLog 2).2.1 w _ (((a i j).nsmul k).map σ.toRingHom.toIntAlgHom)
  rw [inv_eq_one_div, le_div_iff₀ (w.ν.pos (Nat.cast_ne_zero.2 p.ne')), ← map_mul]
  convert this using 2
  simp; ring
theorem integralBoundBound {n : ℕ} {U : CoeffConstantZeroCondition n} {a : MatrixMvPolynomialCondition n ℂ} (h : a ∈ integralBound U) : σ ∘ a ∈ integralBound U :=
  L.toCMemIntegralBound.2 fun φ => L.toCMemIntegralBound.1 h (φ ∘ₗ σ.toAddMonoidHom.toRatLinearMap)
theorem integralBound_2 {D D₁ : Dt} {F : snocLast} {ε : FlipCondition D.n ℂ} {q : ℕ} (b : Bc D D₁ F ε q) (z : ε ∈ cenImpl D.L ℂ) : MatrixCenDecData D.L D₁.L b.J b.J' ε :=
  ⟨b.jjImpl.1, b.jjImpl.2.1, b.jjImpl.2.2.1, b.jjImpl.2.2.2.2.1, z, b.jjImpl.2.2.2.2.2.2⟩
theorem sumIdentity_173 {D : Dt} {x : MatrixMvPolynomialCondition D.n ℝ} {𝔱 : CoeffConstantZeroCondition D.n} {δ : FlipCondition D.n ℚ} {R : MemLineSpanInclData D.L (integralBound 𝔱)} {F : snocLast} {q : ℕ} (r : SubmoduleMatrixCondition x δ R F q) :
    (1 - ∑ k, R.π k).map σ = 1 - ∑ k, R.π k := by
  have : (1 - ∑ k, R.π k) * (1 - ∑ k, R.π k).map σ = (1 - ∑ k, R.π k).map σ := aEqB_2 fun y => by
    rw [show y = σ ∘ σ.symm ∘ y from funext fun k => by simp, ← mulVec_mulVec, ← mulVecDotProductEq_7, sumEqA_2 R (integralBoundBound σ (sumMemT R _))]
  rw [← this, aevalInProof, matrixEqOne_19, rootMultiplicityEqD, mul_sub, mul_one, Finset.mul_sum, sub_eq_self]
  exact Finset.sum_eq_zero fun k _ => let ⟨j, e⟩ := (r.pr k).2.2.2.2.2 σ; by rw [e, sumEqZero_45]
end PureShimura.AdicIndexBounds.genSubgroupEquiv
