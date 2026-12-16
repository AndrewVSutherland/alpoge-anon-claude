import Mathlib
import P.SpecialClosureComplexity.AuxiliaryModularForms.ValuationConditionLieCondition
import P.PureShimuraVarieties.AdicGaloisImages.NoncommRingTwoSmul

set_option autoImplicit false
noncomputable section
namespace PureShimura.E7
open Matrix PureShimura.SpecialClosureComplexity
open PureShimura.Lie (IsUnitCondition colIdentity)

section
variable {n : ℕ} (L : LieLattice n) {K : Type} [Field K]

theorem endMembership (h : MatrixMvPolynomialCondition n K) (hfx : ⨆ i : ℤ, Module.End.eigenspace (ad L K h).mulVecLin (i : K) = ⊤) :
    ∃ (v : Module.Basis (Fin n) K (MatrixMvPolynomialCondition n K)) (w : Fin n → ℤ),
      ∀ b, v b ∈ Module.End.eigenspace (ad L K h).mulVecLin (w b : K) := by
  classical
  set S0 : Set (MatrixMvPolynomialCondition n K) := ⋃ i : ℤ, (Module.End.eigenspace (ad L K h).mulVecLin (i : K) : Set (MatrixMvPolynomialCondition n K)) with hS0
  obtain ⟨b, hbSImpl, hspanImpl, hli⟩ := exists_linearIndependent K S0
  have htop : Submodule.span K S0 = ⊤ := by
    rw [hS0, ← Submodule.iSup_eq_span]; exact hfx
  have hle : ⊤ ≤ Submodule.span K (Set.range ((↑) : b → MatrixMvPolynomialCondition n K)) := by
    rw [Subtype.range_coe, hspanImpl, htop]
  let v0 := Module.Basis.mk hli hle
  let v := v0.reindex (v0.indexEquiv (Pi.basisFun K (Fin n)))
  have hvImpl : ∀ c, v c ∈ S0 := fun c => by
    simp only [v, Module.Basis.reindex_apply, v0, Module.Basis.mk_apply]
    exact hbSImpl (Subtype.mem _)
  choose w hw using fun c => Set.mem_iUnion.1 (hvImpl c)
  exact ⟨v, w, hw⟩

theorem matrixIdentityMapSmulEq (c : K) (x : MatrixMvPolynomialCondition n K) : ad L K (c • x) = c • ad L K x := by
  rw [PureShimura.L.matrixIdentity_13, PureShimura.L.matrixIdentity_13, map_smul]

theorem addIdentity_1218 (x y : MatrixMvPolynomialCondition n K) : ad L K (x + y) = ad L K x + ad L K y := by
  rw [PureShimura.L.matrixIdentity_13, PureShimura.L.matrixIdentity_13, PureShimura.L.matrixIdentity_13, map_add]

theorem xIdentity_164 {α : Type} {p : Prop} [Decidable p] {x y : α} (h : p) : (if p then x else y) = x := by simp [h]
theorem yIdentity_60 {α : Type} {p : Prop} [Decidable p] {x y : α} (h : ¬ p) : (if p then x else y) = y := by simp [h]

def HQCondition (w : Fin n → ℤ) (M : FlipCondition n K) : Prop := ∀ a b, w a < w b → M a b = 0

def matrixInProof_756 (w : Fin n → ℤ) (M : FlipCondition n K) : FlipCondition n K := Matrix.of fun a b => if w a = w b then M a b else 0

theorem mulApplySumEqZero {w : Fin n → ℤ} {M N : FlipCondition n K} (hM : HQCondition w M) (hN : HQCondition w N) :
    HQCondition w (M * N) := by
  intro a b hab
  rw [mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  rcases lt_or_ge (w a) (w c) with h | h
  · rw [hM a c h, zero_mul]
  · rw [hN c b (lt_of_le_of_lt h hab), mul_zero]

theorem matrixIdentity_1007 {w : Fin n → ℤ} {M N : FlipCondition n K} (hM : HQCondition w M) (hN : HQCondition w N) :
    matrixInProof_756 w (M * N) = matrixInProof_756 w M * matrixInProof_756 w N := by
  ext a b
  simp only [matrixInProof_756, of_apply, mul_apply]
  by_cases hab : w a = w b
  · rw [xIdentity_164 hab]
    refine Finset.sum_congr rfl fun c _ => ?_
    rcases lt_trichotomy (w a) (w c) with h | h | h
    · rw [hM a c h, zero_mul, yIdentity_60 h.ne, zero_mul]
    · rw [xIdentity_164 h, xIdentity_164 (h.symm.trans hab)]
    · rw [hN c b (h.trans_eq hab), mul_zero, yIdentity_60 (h.trans_eq hab).ne, mul_zero]
  · rw [yIdentity_60 hab]
    symm
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases h1 : w a = w c
    · by_cases h2 : w c = w b
      · exact absurd (h1.trans h2) hab
      · rw [yIdentity_60 h2, mul_zero]
    · rw [yIdentity_60 h1, zero_mul]

theorem matrixIdentity_989 (w : Fin n → ℤ) (M N : FlipCondition n K) : matrixInProof_756 w (M + N) = matrixInProof_756 w M + matrixInProof_756 w N := by
  ext a b; simp only [matrixInProof_756, of_apply, Matrix.add_apply]; split_ifs <;> simp

theorem matrixIdentity_1255 (w : Fin n → ℤ) (c : K) : matrixInProof_756 w (c • (1 : FlipCondition n K)) = c • 1 := by
  ext a b; simp only [matrixInProof_756, of_apply, Matrix.smul_apply]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab]

theorem ltIrreflMatrix (w : Fin n → ℤ) (c : K) : HQCondition w (c • (1 : FlipCondition n K)) := by
  intro a b hab
  have : a ≠ b := fun e => by subst e; exact lt_irrefl _ hab
  simp [Matrix.smul_apply, one_apply, this]

theorem mulIdentity_1501 {Q idealAddSubmonoid_3 : FlipCondition n K} (hQ : Q * idealAddSubmonoid_3 = 1) (X Y : FlipCondition n K) :
    idealAddSubmonoid_3 * (X * Y) * Q = (idealAddSubmonoid_3 * X * Q) * (idealAddSubmonoid_3 * Y * Q) := by
  calc idealAddSubmonoid_3 * (X * Y) * Q = idealAddSubmonoid_3 * X * (Q * idealAddSubmonoid_3) * Y * Q := by rw [hQ, mul_one]; simp only [mul_assoc]
    _ = _ := by simp only [mul_assoc]

theorem mulEqX_5 {Q idealAddSubmonoid_3 : FlipCondition n K} (hQ : Q * idealAddSubmonoid_3 = 1) (X : FlipCondition n K) : Q * (idealAddSubmonoid_3 * X * Q) * idealAddSubmonoid_3 = X := by
  calc Q * (idealAddSubmonoid_3 * X * Q) * idealAddSubmonoid_3 = (Q * idealAddSubmonoid_3) * X * (Q * idealAddSubmonoid_3) := by simp only [mul_assoc]
    _ = X := by rw [hQ, one_mul, mul_one]

def subalgebraInProof_203 {Q idealAddSubmonoid_3 : FlipCondition n K} (hQ : Q * idealAddSubmonoid_3 = 1) (hQ' : idealAddSubmonoid_3 * Q = 1) (w : Fin n → ℤ)
    (s : Submodule K (MatrixMvPolynomialCondition n K)) : Subalgebra K (FlipCondition n K) where
  carrier := {X | HQCondition w (idealAddSubmonoid_3 * X * Q) ∧ ∀ v ∈ s, (Q * matrixInProof_756 w (idealAddSubmonoid_3 * X * Q) * idealAddSubmonoid_3) *ᵥ v ∈ s}
  mul_mem' := by
    intro X Y hX hY
    refine ⟨?_, fun v hvImpl => ?_⟩
    · rw [mulIdentity_1501 hQ]; exact mulApplySumEqZero hX.1 hY.1
    · rw [mulIdentity_1501 hQ, matrixIdentity_1007 hX.1 hY.1]
      have e : Q * (matrixInProof_756 w (idealAddSubmonoid_3 * X * Q) * matrixInProof_756 w (idealAddSubmonoid_3 * Y * Q)) * idealAddSubmonoid_3 =
          (Q * matrixInProof_756 w (idealAddSubmonoid_3 * X * Q) * idealAddSubmonoid_3) * (Q * matrixInProof_756 w (idealAddSubmonoid_3 * Y * Q) * idealAddSubmonoid_3) := by
        calc _ = Q * matrixInProof_756 w (idealAddSubmonoid_3 * X * Q) * (idealAddSubmonoid_3 * Q) * matrixInProof_756 w (idealAddSubmonoid_3 * Y * Q) * idealAddSubmonoid_3 := by
                rw [hQ', mul_one]; simp only [mul_assoc]
          _ = _ := by simp only [mul_assoc]
      rw [e, ← mulVec_mulVec]
      exact hX.2 _ (hY.2 v hvImpl)
  add_mem' := by
    intro X Y hX hY
    have e : idealAddSubmonoid_3 * (X + Y) * Q = idealAddSubmonoid_3 * X * Q + idealAddSubmonoid_3 * Y * Q := by rw [mul_add, add_mul]
    refine ⟨?_, fun v hvImpl => ?_⟩
    · intro a b hab; rw [e, Matrix.add_apply, hX.1 a b hab, hY.1 a b hab, add_zero]
    · rw [e, matrixIdentity_989, mul_add, add_mul, add_mulVec]
      exact s.add_mem (hX.2 v hvImpl) (hY.2 v hvImpl)
  algebraMap_mem' := by
    intro c
    rw [Algebra.algebraMap_eq_smul_one]
    have e : idealAddSubmonoid_3 * (c • (1 : FlipCondition n K)) * Q = c • 1 := by
      rw [mul_smul_comm, mul_one, smul_mul_assoc, hQ']
    refine ⟨?_, fun v hvImpl => ?_⟩
    · rw [e]; exact ltIrreflMatrix w c
    · rw [e, matrixIdentity_1255, mul_smul_comm, mul_one, smul_mul_assoc, hQ, smul_mulVec, one_mulVec]
      exact s.smul_mem c hvImpl

theorem mulEqDiagonal_17 {Q idealAddSubmonoid_3 : FlipCondition n K} (hQ' : idealAddSubmonoid_3 * Q = 1) (A : FlipCondition n K) (c : Fin n → K)
    (h : ∀ b, A *ᵥ (fun i => Q i b) = c b • fun i => Q i b) : idealAddSubmonoid_3 * A * Q = diagonal c := by
  have e : A * Q = Q * diagonal c := by
    ext i b
    have := congrFun (h b) i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    rw [mul_apply, this, mul_diagonal, mul_comm]
  rw [mul_assoc, e, ← mul_assoc, hQ', one_mul]

theorem addIdentity_686 [CharZero K] {Q idealAddSubmonoid_3 : FlipCondition n K} (hQ : Q * idealAddSubmonoid_3 = 1) (w : Fin n → ℤ) (h : MatrixMvPolynomialCondition n K)
    (hD : idealAddSubmonoid_3 * ad L K h * Q = diagonal fun b => (w b : K)) (i : ℤ) (x : MatrixMvPolynomialCondition n K)
    (hx : ad L K h *ᵥ x = (i : K) • x) :
    ∀ a b, (idealAddSubmonoid_3 * ad L K x * Q) a b ≠ 0 → w a = w b + i := by
  have e := PureShimura.L.mulIdentity_3 (L := L) h x
  rw [hx, matrixIdentityMapSmulEq] at e
  have e' := congrArg (fun X => idealAddSubmonoid_3 * X * Q) e
  simp only [mul_sub, sub_mul, mulIdentity_1501 hQ, hD, smul_mul_assoc, mul_smul_comm] at e'
  intro a b hNeInProof
  by_contra hc
  apply hNeInProof
  have := congrFun (congrFun e' a) b
  simp only [Matrix.smul_apply, Matrix.sub_apply, diagonal_mul, mul_diagonal, smul_eq_mul] at this
  have h0 : ((w a - w b - i : ℤ) : K) ≠ 0 := Int.cast_ne_zero.2 (by omega)
  have h1 : ((w a - w b - i : ℤ) : K) * (idealAddSubmonoid_3 * ad L K x * Q) a b = 0 := by
    push_cast; linear_combination -this
  exact (mul_eq_zero.1 h1).resolve_left h0

end

section
variable {n : ℕ} (L : LieLattice n) {K : Type} [Field K]

def HQCondition_2 (X : FlipCondition n K) : Prop := ∀ x, X * ad L K x = ad L K (X *ᵥ x) * X

theorem mulAssocMulVecMulVec_2 {X Y : FlipCondition n K} (hX : HQCondition_2 L X) (hY : HQCondition_2 L Y) : HQCondition_2 L (X * Y) := by
  intro x
  rw [mul_assoc, hY x, ← mul_assoc, hX, mul_assoc, mulVec_mulVec]

theorem oneMulOneMulVec : HQCondition_2 L (1 : FlipCondition n K) := fun x => by rw [one_mul, one_mulVec, mul_one]

theorem powZeroSucc {X : FlipCondition n K} (hX : HQCondition_2 L X) (m : ℕ) : HQCondition_2 L (X ^ m) := by
  induction m with
  | zero => rw [pow_zero]; exact oneMulOneMulVec L
  | succ m ih => rw [pow_succ]; exact mulAssocMulVecMulVec_2 L ih hX

theorem mulVecMulVecOneMulVec_3 {X Y : FlipCondition n K} (hX : HQCondition_2 L X) (h1 : X * Y = 1) (h2 : Y * X = 1) : HQCondition_2 L Y := by
  intro x
  have e : X *ᵥ (Y *ᵥ x) = x := by rw [mulVec_mulVec, h1, one_mulVec]
  calc Y * ad L K x = Y * (ad L K (X *ᵥ (Y *ᵥ x)) * X) * Y := by
          rw [e]; simp only [mul_assoc, h1, mul_one]
    _ = Y * (X * ad L K (Y *ᵥ x)) * Y := by rw [hX]
    _ = ad L K (Y *ᵥ x) * Y := by rw [← mul_assoc Y X, h2, one_mul]

theorem mulIdentity_1441 (v : Module.Basis (Fin n) K (MatrixMvPolynomialCondition n K)) :
    ∃ Q idealAddSubmonoid_3 : FlipCondition n K, Q * idealAddSubmonoid_3 = 1 ∧ idealAddSubmonoid_3 * Q = 1 ∧ ∀ b, (fun i => Q i b) = v b :=
  ⟨(Pi.basisFun K (Fin n)).toMatrix v, v.toMatrix (Pi.basisFun K (Fin n)),
    Module.Basis.toMatrix_mul_toMatrix_flip _ _, Module.Basis.toMatrix_mul_toMatrix_flip _ _,
    fun b => by ext i; simp [Module.Basis.toMatrix_apply]⟩

theorem mulEqD {Q idealAddSubmonoid_3 : FlipCondition n K} (hQ' : idealAddSubmonoid_3 * Q = 1) (D : FlipCondition n K) : idealAddSubmonoid_3 * (Q * D * idealAddSubmonoid_3) * Q = D := by
  rw [show idealAddSubmonoid_3 * (Q * D * idealAddSubmonoid_3) * Q = (idealAddSubmonoid_3 * Q) * D * (idealAddSubmonoid_3 * Q) by simp only [mul_assoc], hQ', one_mul, mul_one]

theorem hQMulIdentity [CharZero K] (v : Module.Basis (Fin n) K (MatrixMvPolynomialCondition n K)) (w : Fin n → ℤ) (h : MatrixMvPolynomialCondition n K)
    (hvImpl : ∀ b, ad L K h *ᵥ v b = (w b : K) • v b) (t : K) (ht : t ≠ 0) (lm : FlipCondition n K)
    (hlm : ∀ b, lm *ᵥ v b = (t ^ (w b)) • v b) : HQCondition_2 L lm := by
  obtain ⟨Q, idealAddSubmonoid_3, hQ, hQ', hcol⟩ := mulIdentity_1441 v
  have hD : idealAddSubmonoid_3 * ad L K h * Q = diagonal fun b => (w b : K) :=
    mulEqDiagonal_17 hQ' _ _ fun b => by rw [hcol]; exact hvImpl b
  have hL : idealAddSubmonoid_3 * lm * Q = diagonal fun b => t ^ (w b) :=
    mulEqDiagonal_17 hQ' _ _ fun b => by rw [hcol]; exact hlm b
  have key : ∀ c, lm * ad L K (v c) = ad L K (lm *ᵥ v c) * lm := by
    intro c
    rw [hlm c, matrixIdentityMapSmulEq, ← mulEqX_5 hQ (lm * ad L K (v c)), ← mulEqX_5 hQ ((t ^ w c • ad L K (v c)) * lm)]
    congr 2
    rw [mulIdentity_1501 hQ, mulIdentity_1501 hQ, hL]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
    have hdegImpl := addIdentity_686 L hQ w h hD (w c) (v c) (hvImpl c)
    ext a b
    simp only [diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul]
    by_cases hM : (idealAddSubmonoid_3 * ad L K (v c) * Q) a b = 0
    · simp [hM]
    · rw [hdegImpl a b hM, zpow_add₀ ht]; ring
  let f : MatrixMvPolynomialCondition n K →ₗ[K] FlipCondition n K := LinearMap.mulLeft K lm ∘ₗ PureShimura.L.matrixInProof_14 L K -
    (LinearMap.mulRight K lm ∘ₗ PureShimura.L.matrixInProof_14 L K) ∘ₗ lm.mulVecLin
  have hf : f = 0 := v.ext fun c => by
    simp only [f, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      Matrix.mulVecLin_apply, ← PureShimura.L.matrixIdentity_13, key c, sub_self, LinearMap.zero_apply]
  intro x
  have := LinearMap.congr_fun hf x
  simp only [f, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      Matrix.mulVecLin_apply, ← PureShimura.L.matrixIdentity_13, LinearMap.zero_apply] at this
  exact sub_eq_zero.1 this

end

section
open Filter Topology
variable {n : ℕ} (L : LieLattice n) {K : Type} [NormedField K]

theorem continuousGt_38 (x : MatrixMvPolynomialCondition n K) : Continuous fun M : FlipCondition n K => ad L K (M *ᵥ x) := by
  have e : ∀ v : MatrixMvPolynomialCondition n K, ad L K v = ∑ i, v i • (L.c i).map (Int.cast : ℤ → K) := fun v => rfl
  simp only [e]
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp (continuous_id.matrix_mulVec continuous_const)).smul continuous_const

theorem matrixInProof_876 {Q idealAddSubmonoid_3 : FlipCondition n K} (hQ : Q * idealAddSubmonoid_3 = 1) (hQ' : idealAddSubmonoid_3 * Q = 1) (w : Fin n → ℤ) (t : K) (ht : t ≠ 0)
    (ht1Impl : ‖t‖ < 1) (lm : FlipCondition n K) (hL : idealAddSubmonoid_3 * lm * Q = diagonal fun b => t ^ (w b)) (hlm : HQCondition_2 L lm)
    (Y : FlipCondition n K) (hY : HQCondition_2 L Y) (hupImpl : HQCondition w (idealAddSubmonoid_3 * Y * Q)) :
    HQCondition_2 L (Q * matrixInProof_756 w (idealAddSubmonoid_3 * Y * Q) * idealAddSubmonoid_3) := by
  set d : Fin n → K := fun b => t ^ (w b) with hd
  have hd0Impl : ∀ b, d b ≠ 0 := fun b => zpow_ne_zero _ ht
  let Λ : ℕ → FlipCondition n K := fun m => Q * diagonal (fun b => (d b ^ m)⁻¹) * idealAddSubmonoid_3
  have hLamEqDiagonal : lm = Q * diagonal d * idealAddSubmonoid_3 := by rw [← hL, mulEqX_5 hQ]
  have hCombIdentity : ∀ D1 D2 : Fin n → K, Q * diagonal D1 * idealAddSubmonoid_3 * (Q * diagonal D2 * idealAddSubmonoid_3) = Q * diagonal (D1 * D2) * idealAddSubmonoid_3 := by
    intro D1 D2
    rw [show Q * diagonal D1 * idealAddSubmonoid_3 * (Q * diagonal D2 * idealAddSubmonoid_3) = Q * (diagonal D1 * (idealAddSubmonoid_3 * Q) * diagonal D2) * idealAddSubmonoid_3 by
      simp only [mul_assoc], hQ', mul_one, diagonal_mul_diagonal]
    rfl
  have hpowImpl : ∀ m : ℕ, lm ^ m = Q * diagonal (fun b => d b ^ m) * idealAddSubmonoid_3 := by
    intro m
    induction m with
    | zero => simp [hQ]
    | succ m ih =>
      rw [pow_succ, ih, hLamEqDiagonal, hCombIdentity]
      have e : ((fun b => d b ^ m) * d) = fun b => d b ^ (m + 1) := by
        funext b; simp only [Pi.mul_apply, pow_succ]
      rw [e]
  have h1 : ∀ m, lm ^ m * Λ m = 1 := by
    intro m
    rw [hpowImpl, hCombIdentity]
    have : ((fun b => d b ^ m) * fun b => (d b ^ m)⁻¹) = fun _ => (1 : K) := by
      funext b; exact mul_inv_cancel₀ (pow_ne_zero _ (hd0Impl b))
    rw [this, diagonal_one, mul_one, hQ]
  have h2 : ∀ m, Λ m * lm ^ m = 1 := by
    intro m
    rw [hpowImpl, hCombIdentity]
    have : ((fun b => (d b ^ m)⁻¹) * fun b => d b ^ m) = fun _ => (1 : K) := by
      funext b; exact inv_mul_cancel₀ (pow_ne_zero _ (hd0Impl b))
    rw [this, diagonal_one, mul_one, hQ]
  have hX : ∀ m, HQCondition_2 L (lm ^ m * Y * Λ m) := fun m =>
    mulAssocMulVecMulVec_2 L (mulAssocMulVecMulVec_2 L (powZeroSucc L hlm m) hY) (mulVecMulVecOneMulVec_3 L (powZeroSucc L hlm m) (h1 m) (h2 m))
  have hpr : ∀ m, idealAddSubmonoid_3 * (lm ^ m * Y * Λ m) * Q =
      diagonal (fun b => d b ^ m) * (idealAddSubmonoid_3 * Y * Q) * diagonal (fun b => (d b ^ m)⁻¹) := by
    intro m
    rw [mulIdentity_1501 hQ, mulIdentity_1501 hQ, hpowImpl, mulEqD hQ']
    simp only [Λ]
    rw [mulEqD hQ']
  have hT : Tendsto (fun m => idealAddSubmonoid_3 * (lm ^ m * Y * Λ m) * Q) atTop (𝓝 (matrixInProof_756 w (idealAddSubmonoid_3 * Y * Q))) := by
    simp only [hpr]
    refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
    simp only [diagonal_mul, mul_diagonal, matrixInProof_756, of_apply]
    rcases lt_trichotomy (w a) (w b) with hab | hab | hab
    · rw [yIdentity_60 hab.ne, hupImpl a b hab]
      simp only [mul_zero, zero_mul]
      exact tendsto_const_nhds
    · rw [xIdentity_164 hab]
      have e : ∀ m : ℕ, d a ^ m * (idealAddSubmonoid_3 * Y * Q) a b * (d b ^ m)⁻¹ = (idealAddSubmonoid_3 * Y * Q) a b := by
        intro m
        have : d a = d b := by simp only [hd, hab]
        rw [this, mul_comm, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (hd0Impl b)), one_mul]
      simp only [e]
      exact tendsto_const_nhds
    · rw [yIdentity_60 hab.ne']
      obtain ⟨k, hk⟩ : ∃ k : ℕ, w a = w b + ((k + 1 : ℕ) : ℤ) := ⟨(w a - w b - 1).toNat, by omega⟩
      have e : ∀ m : ℕ, d a ^ m * (idealAddSubmonoid_3 * Y * Q) a b * (d b ^ m)⁻¹ = (t ^ (k + 1)) ^ m * (idealAddSubmonoid_3 * Y * Q) a b := by
        intro m
        have : d a = d b * t ^ (k + 1) := by simp only [hd, hk, zpow_add₀ ht, zpow_natCast]
        rw [this, mul_pow]
        field_simp [pow_ne_zero m (hd0Impl b)]
      simp only [e]
      have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := t ^ (k + 1))
        (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) ht1Impl (Nat.succ_ne_zero k))).mul_const ((idealAddSubmonoid_3 * Y * Q) a b)
      simpa using this
  have hc : Continuous fun M : FlipCondition n K => Q * M * idealAddSubmonoid_3 :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have hX' : Tendsto (fun m => lm ^ m * Y * Λ m) atTop (𝓝 (Q * matrixInProof_756 w (idealAddSubmonoid_3 * Y * Q) * idealAddSubmonoid_3)) := by
    have := (hc.tendsto _).comp hT
    simpa only [Function.comp_def, mulEqX_5 hQ] using this
  intro x
  have hFc : Continuous fun M : FlipCondition n K => M * ad L K x - ad L K (M *ᵥ x) * M :=
    (continuous_id.matrix_mul continuous_const).sub ((continuousGt_38 L x).matrix_mul continuous_id)
  have hTendstoIdentity_5 := (hFc.tendsto _).comp hX'
  have hFilterTendsto : Tendsto (fun m => (lm ^ m * Y * Λ m) * ad L K x - ad L K ((lm ^ m * Y * Λ m) *ᵥ x) * (lm ^ m * Y * Λ m))
      atTop (𝓝 0) := by
    simp only [fun m => sub_eq_zero.2 (hX m x)]
    exact tendsto_const_nhds
  exact sub_eq_zero.1 (tendsto_nhds_unique hTendstoIdentity_5 hFilterTendsto)

end

section
variable {n : ℕ} {K : Type} [NormedField K]

theorem mulNonneg_15 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ (n : ℝ) * (a * b) :=
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg ha hb)

theorem mulApplyNormSumLe {a b : ℝ} {X Y : FlipCondition n K} (ha : 0 ≤ a) (hX : MvPolynomialCardCondition_2 a X) (hY : MvPolynomialCardCondition_2 b Y) :
    MvPolynomialCardCondition_2 ((n : ℝ) * (a * b)) (X * Y) := by
  intro i j
  rw [mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k, ‖X i k * Y k j‖ ≤ ∑ _k : Fin n, a * b := Finset.sum_le_sum fun k _ => by
          rw [norm_mul]; exact mul_le_mul (hX i k) (hY k j) (norm_nonneg _) ha
    _ = (n : ℝ) * (a * b) := by simp

theorem matrixAddApply_2 {a b : ℝ} {X Y : FlipCondition n K} (hX : MvPolynomialCardCondition_2 a X) (hY : MvPolynomialCardCondition_2 b Y) : MvPolynomialCardCondition_2 (a + b) (X + Y) := fun i j => by
  rw [Matrix.add_apply]; exact (norm_add_le _ _).trans (add_le_add (hX i j) (hY i j))

theorem hQInProof_2 {a b : ℝ} {X : FlipCondition n K} (hX : MvPolynomialCardCondition_2 a X) (hab : a ≤ b) : MvPolynomialCardCondition_2 b X := fun i j => (hX i j).trans hab

theorem singleLeSumNormNonneg (X : FlipCondition n K) : MvPolynomialCardCondition_2 (∑ i, ∑ j, ‖X i j‖) X := fun i j =>
  (Finset.single_le_sum (f := fun j => ‖X i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, ‖X i j‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.mem_univ i))

theorem sumNonneg_6 (X : FlipCondition n K) : 0 ≤ ∑ i, ∑ j, ‖X i j‖ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem matrixInProof_940 (w : Fin n → ℤ) {c : ℝ} {M : FlipCondition n K} (hc : 0 ≤ c) (hM : MvPolynomialCardCondition_2 c M) : MvPolynomialCardCondition_2 c (matrixInProof_756 w M) := fun a b => by
  simp only [matrixInProof_756, of_apply]
  split_ifs with h
  · exact hM a b
  · simpa using hc

theorem sumMembership_60 {ι : Type} (s : Finset ι) (c : ι → ℝ) (X : ι → FlipCondition n K) (h : ∀ i ∈ s, MvPolynomialCardCondition_2 (c i) (X i)) :
    MvPolynomialCardCondition_2 (∑ i ∈ s, c i) (∑ i ∈ s, X i) := fun a b => by
  rw [Matrix.sum_apply]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => h i hi a b)

theorem powEqZero_52 {F : Type} [Field F] (A : FlipCondition n F) (hA : IsNilpotent A) : A ^ n = 0 := by
  have h1 := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hA
  have h2 : A.charpoly = Polynomial.X ^ Fintype.card (Fin n) := sub_eq_zero.1 h1.eq_zero
  have h3 := Matrix.aeval_self_charpoly A
  rw [h2, map_pow, Polynomial.aeval_X, Fintype.card_fin] at h3
  exact h3

theorem existsEtaleCoordinatesIsNilpotent [CharZero K] (A : FlipCondition n K) (hA : A ^ n = 0) : ∃ etaleCoordinates : ℝ, 0 ≤ etaleCoordinates ∧ ∀ (R : ℝ) (s : K), 1 ≤ R →
    ‖s‖ ≤ R → MvPolynomialCardCondition_2 (etaleCoordinates * R ^ n) (IsNilpotent.exp (s • A)) := by
  let c : ℕ → ℝ := fun i => ‖(((i.factorial : ℚ)⁻¹ : ℚ) : K)‖ * ∑ p, ∑ q, ‖(A ^ i) p q‖
  have hc : ∀ i, 0 ≤ c i := fun i => mul_nonneg (norm_nonneg _) (sumNonneg_6 _)
  refine ⟨∑ i ∈ Finset.range n, c i, Finset.sum_nonneg fun i _ => hc i, fun R s hR hs => ?_⟩
  have hsn : (s • A) ^ n = 0 := by rw [smul_pow, hA, smul_zero]
  rw [IsNilpotent.exp_eq_sum hsn, Finset.sum_mul]
  refine sumMembership_60 _ _ _ fun i hi => ?_
  intro p q
  rw [smul_pow, Matrix.smul_apply, Matrix.smul_apply, Rat.smul_def, smul_eq_mul, norm_mul, norm_mul, norm_pow]
  have hi' : i ≤ n := (Finset.mem_range.1 hi).le
  have h1 : ‖s‖ ^ i ≤ R ^ n :=
    (pow_le_pow_left₀ (norm_nonneg _) hs i).trans (pow_le_pow_right₀ hR hi')
  have h2 : ‖(A ^ i) p q‖ ≤ ∑ p, ∑ q, ‖(A ^ i) p q‖ := singleLeSumNormNonneg _ p q
  calc ‖(((i.factorial : ℚ)⁻¹ : ℚ) : K)‖ * (‖s‖ ^ i * ‖(A ^ i) p q‖)
      ≤ ‖(((i.factorial : ℚ)⁻¹ : ℚ) : K)‖ * (R ^ n * ∑ p, ∑ q, ‖(A ^ i) p q‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (norm_nonneg _) (pow_nonneg (zero_le_one.trans hR) _))
          (norm_nonneg _)
    _ = c i * R ^ n := by simp only [c]; ring

theorem diagonalGt_2 (w : Fin n → ℤ) (t : K) (ht : t ≠ 0) (ht1Impl : ‖t‖ ≤ 1) (M : FlipCondition n K) (hupImpl : HQCondition w M) (c : ℝ)
    (hc : MvPolynomialCardCondition_2 c M) (m : ℕ) :
    MvPolynomialCardCondition_2 (‖t‖ ^ m * c) (diagonal (fun b => (t ^ (w b)) ^ m) * M * diagonal (fun b => ((t ^ (w b)) ^ m)⁻¹) -
      matrixInProof_756 w M) := by
  intro a b
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc a b)
  have hm0 : 0 ≤ ‖t‖ ^ m * c := mul_nonneg (pow_nonneg (norm_nonneg _) _) hc0
  simp only [Matrix.sub_apply, mul_diagonal, diagonal_mul, matrixInProof_756, of_apply]
  rcases lt_trichotomy (w a) (w b) with hab | hab | hab
  · rw [yIdentity_60 hab.ne, hupImpl a b hab]; simpa using hm0
  · rw [xIdentity_164 hab, hab, mul_comm, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (zpow_ne_zero _ ht)), one_mul,
      sub_self, norm_zero]
    exact hm0
  · rw [yIdentity_60 hab.ne']
    obtain ⟨k, hk⟩ : ∃ k : ℕ, w a = w b + ((k + 1 : ℕ) : ℤ) := ⟨(w a - w b - 1).toNat, by omega⟩
    have e : (t ^ w a) ^ m * M a b * ((t ^ w b) ^ m)⁻¹ = (t ^ (k + 1)) ^ m * M a b := by
      rw [hk, zpow_add₀ ht, zpow_natCast, mul_pow]
      field_simp [pow_ne_zero m (zpow_ne_zero (w b) ht)]
    rw [e, sub_zero, norm_mul, norm_pow, norm_pow, ← pow_mul]
    exact mul_le_mul (pow_le_pow_of_le_one (norm_nonneg _) ht1Impl (Nat.le_mul_of_pos_left m (Nat.succ_pos k)))
      (hc a b) (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)

end

section
variable {n : ℕ} (L : LieLattice n)

theorem normLeIsNilpotent {l : ℕ} [Fact l.Prime] (h Z : MatrixMvPolynomialCondition n ℚ_[l]) (𝔰 : Submodule ℚ_[l] (MatrixMvPolynomialCondition n ℚ_[l])) (T lam : FlipCondition n ℚ_[l])
    (e : ℕ) (he : 0 < e) {Q idealAddSubmonoid_3 : FlipCondition n ℚ_[l]} (hQ : Q * idealAddSubmonoid_3 = 1) (hQ' : idealAddSubmonoid_3 * Q = 1) (w : Fin n → ℤ)
    (hD : idealAddSubmonoid_3 * ad L ℚ_[l] h * Q = diagonal fun b => (w b : ℚ_[l]))
    (hL : idealAddSubmonoid_3 * lam * Q = diagonal fun b => ((l : ℚ_[l]) ^ e) ^ (w b)) (hlam : HQCondition_2 L lam)
    (hT : IsUnitCondition L T) (intermediateFieldInProof_131 : T *ᵥ h = h) (hTs : ∀ a ∈ 𝔰, T *ᵥ a = a) (hZImpl : Z ∈ 𝔰)
    (isNilpotentInProof_22 : IsNilpotent (ad L ℚ_[l] Z)) :
    ∃ C : ℝ, ∀ ϑ : FlipCondition n ℚ_[l], IsUnitCondition L ϑ → MvPolynomialCardCondition_2 1 ϑ → MvPolynomialCardCondition_2 1 ϑ⁻¹ → ϑ ∈ subalgebraInProof_203 hQ hQ' w 𝔰 →
      ϑ⁻¹ ∈ subalgebraInProof_203 hQ hQ' w 𝔰 → ∀ (B : ℕ) (s : ℚ_[l]), ‖s‖ ≤ (l : ℝ) ^ B →
      MvPolynomialCardCondition_2 C ((IsNilpotent.exp (s • ad L ℚ_[l] Z) * lam ^ (2 * n * B) * ϑ) * T *
        (IsNilpotent.exp (s • ad L ℚ_[l] Z) * lam ^ (2 * n * B) * ϑ)⁻¹) := by
  set t : ℚ_[l] := (l : ℚ_[l]) ^ e with htdef
  have hl1Impl : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have hAlgebraMapNeZero : (0 : ℝ) < l := zero_lt_one.trans hl1Impl
  have hnl : ‖(l : ℚ_[l])‖ = (l : ℝ)⁻¹ := Padic.norm_p
  have hnt : ‖t‖ = ((l : ℝ)⁻¹) ^ e := by rw [htdef, norm_pow, hnl]
  have ht0Impl : t ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  have hinv1 : (l : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hl1Impl
  have ht1Impl : ‖t‖ < 1 := by rw [hnt]; exact pow_lt_one₀ (inv_nonneg.2 hAlgebraMapNeZero.le) hinv1 he.ne'
  have htlImpl : ‖t‖ ≤ (l : ℝ)⁻¹ := by
    rw [hnt]; exact pow_le_of_le_one (inv_nonneg.2 hAlgebraMapNeZero.le) hinv1.le he.ne'
  have conjInProof_3 : T * ad L ℚ_[l] h = ad L ℚ_[l] h * T := by have := hT.2 h; rwa [intermediateFieldInProof_131] at this
  have hNatDegreeIdentity_2 : ∀ a b, w a ≠ w b → (idealAddSubmonoid_3 * T * Q) a b = 0 := by
    intro a b hab
    have e1 := congrArg (fun X => idealAddSubmonoid_3 * X * Q) conjInProof_3
    simp only [mulIdentity_1501 hQ, hD] at e1
    have e2 := congrFun (congrFun e1 a) b
    simp only [mul_diagonal, diagonal_mul] at e2
    have h0 : ((w a : ℚ_[l]) - w b) ≠ 0 := by rw [sub_ne_zero]; exact_mod_cast hab
    have e3Impl : ((w a : ℚ_[l]) - w b) * (idealAddSubmonoid_3 * T * Q) a b = 0 := by linear_combination -e2
    exact (mul_eq_zero.1 e3Impl).resolve_left h0
  have hByIdentity_240 : HQCondition w (idealAddSubmonoid_3 * T * Q) := fun a b hab => hNatDegreeIdentity_2 a b hab.ne
  have hMatrixEqMul_4 : matrixInProof_756 w (idealAddSubmonoid_3 * T * Q) = idealAddSubmonoid_3 * T * Q := by
    ext a b; simp only [matrixInProof_756, of_apply]
    split_ifs with hab
    · rfl
    · exact (hNatDegreeIdentity_2 a b hab).symm
  obtain ⟨etaleCoordinates, hCE, hE⟩ := existsEtaleCoordinatesIsNilpotent (ad L ℚ_[l] Z) (powEqZero_52 _ isNilpotentInProof_22)
  have hBoundedDegreeIdentity_3 := sumNonneg_6 Q
  have hSumNonnegIdentity_29 := sumNonneg_6 idealAddSubmonoid_3
  have hcTImpl := sumNonneg_6 T
  set countableAlgebraicNumbers := ∑ i, ∑ j, ‖Q i j‖
  set hQInProof_11 := ∑ i, ∑ j, ‖idealAddSubmonoid_3 i j‖
  set gam_2 := ∑ i, ∑ j, ‖T i j‖
  have hc1 : 0 ≤ (n : ℝ) * (n * (n * (hQInProof_11 * 1) * gam_2) * 1) :=
    mulNonneg_15 (mulNonneg_15 (mulNonneg_15 hSumNonnegIdentity_29 zero_le_one) hcTImpl) zero_le_one
  set ratFunc_6 : ℝ := (n : ℝ) * ((n : ℝ) * ((n : ℝ) * ((n : ℝ) * (hQInProof_11 * 1) * gam_2) * 1) * countableAlgebraicNumbers)
  have hcY : 0 ≤ ratFunc_6 := mulNonneg_15 hc1 hBoundedDegreeIdentity_3
  set K1 : ℝ := (n : ℝ) * ((n : ℝ) * (countableAlgebraicNumbers * ratFunc_6) * hQInProof_11)
  have hK1 : 0 ≤ K1 := mulNonneg_15 (mulNonneg_15 hBoundedDegreeIdentity_3 hcY) hSumNonnegIdentity_29
  refine ⟨K1 + (n : ℝ) * ((n : ℝ) * (etaleCoordinates * K1) * etaleCoordinates), ?_⟩
  intro ϑ hValuePos_4 hb1 hb2 hInrIdentity_37 hQInProof_10 B s hs
  set R : ℝ := (l : ℝ) ^ B with hSubmoduleConditionEqMaxSubmodule
  have hR : 1 ≤ R := one_le_pow₀ hl1Impl.le
  set m := 2 * n * B with hm
  set A := ad L ℚ_[l] Z
  have hAn : A ^ n = 0 := powEqZero_52 _ isNilpotentInProof_22
  have hnil : IsNilpotent (s • A) := ⟨n, by rw [smul_pow, hAn, smul_zero]⟩
  set E := IsNilpotent.exp (s • A)
  set E' := IsNilpotent.exp (-(s • A))
  have hEE : E * E' = 1 := IsNilpotent.exp_mul_exp_neg_self hnil
  have hEb : MvPolynomialCardCondition_2 (etaleCoordinates * R ^ n) E := hE R s hR hs
  have hEtaleCoordinatesEqBy_2 : MvPolynomialCardCondition_2 (etaleCoordinates * R ^ n) E' := by
    show MvPolynomialCardCondition_2 _ (IsNilpotent.exp (-(s • A)))
    rw [← neg_smul]; exact hE R (-s) hR (by rwa [norm_neg])
  have hIsUnitEqMatrix_5 : IsUnit ϑ.det := (Matrix.isUnit_iff_isUnit_det ϑ).1 hValuePos_4.1
  have hMulEqMatrix_11 : ϑ * ϑ⁻¹ = 1 := Matrix.mul_nonsing_inv ϑ hIsUnitEqMatrix_5
  have hMulEqMatrix_10 : ϑ⁻¹ * ϑ = 1 := Matrix.nonsing_inv_mul ϑ hIsUnitEqMatrix_5
  set d : Fin n → ℚ_[l] := fun b => t ^ (w b) with hd
  have hd0Impl : ∀ b, d b ≠ 0 := fun b => zpow_ne_zero _ ht0Impl
  have hLamEqDiagonal : lam = Q * diagonal d * idealAddSubmonoid_3 := by rw [← hL, mulEqX_5 hQ]
  have hCombIdentity : ∀ D1 D2 : Fin n → ℚ_[l], Q * diagonal D1 * idealAddSubmonoid_3 * (Q * diagonal D2 * idealAddSubmonoid_3) = Q * diagonal (D1 * D2) * idealAddSubmonoid_3 := by
    intro D1 D2
    rw [show Q * diagonal D1 * idealAddSubmonoid_3 * (Q * diagonal D2 * idealAddSubmonoid_3) = Q * (diagonal D1 * (idealAddSubmonoid_3 * Q) * diagonal D2) * idealAddSubmonoid_3 by
      simp only [mul_assoc], hQ', mul_one, diagonal_mul_diagonal]
    rfl
  have hpowImpl : lam ^ m = Q * diagonal (fun b => d b ^ m) * idealAddSubmonoid_3 := by
    induction m with
    | zero => simp [hQ]
    | succ k ih =>
      rw [pow_succ, ih, hLamEqDiagonal, hCombIdentity]
      have e4 : ((fun b => d b ^ k) * d) = fun b => d b ^ (k + 1) := by
        funext b; simp only [Pi.mul_apply, pow_succ]
      rw [e4]
  set Λ := Q * diagonal (fun b => (d b ^ m)⁻¹) * idealAddSubmonoid_3
  have h1 : lam ^ m * Λ = 1 := by
    rw [hpowImpl, hCombIdentity]
    have e5 : ((fun b => d b ^ m) * fun b => (d b ^ m)⁻¹) = fun _ => (1 : ℚ_[l]) := by
      funext b; exact mul_inv_cancel₀ (pow_ne_zero _ (hd0Impl b))
    rw [e5, diagonal_one, mul_one, hQ]
  have hPlaceIdentity_4 : (E * lam ^ m * ϑ)⁻¹ = ϑ⁻¹ * (Λ * E') := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv h1, Matrix.inv_eq_right_inv hEE]
  rw [hPlaceIdentity_4]
  set Y := ϑ * T * ϑ⁻¹ with hAlgebraMapEqAeval
  have e1 : E * lam ^ m * ϑ * T * (ϑ⁻¹ * (Λ * E')) = E * (lam ^ m * Y * Λ) * E' := by
    simp only [hAlgebraMapEqAeval, mul_assoc]
  rw [e1]
  have hHQConditionIdentity : HQCondition_2 L ϑ := hValuePos_4.2
  have hHQConditionIdentity_2 : HQCondition_2 L ϑ⁻¹ := mulVecMulVecOneMulVec_3 L hHQConditionIdentity hMulEqMatrix_11 hMulEqMatrix_10
  have hHQConditionIdentity_3 : HQCondition_2 L Y := mulAssocMulVecMulVec_2 L (mulAssocMulVecMulVec_2 L hHQConditionIdentity hT.2) hHQConditionIdentity_2
  have hMulIdentity_503 : idealAddSubmonoid_3 * Y * Q = (idealAddSubmonoid_3 * ϑ * Q) * (idealAddSubmonoid_3 * T * Q) * (idealAddSubmonoid_3 * ϑ⁻¹ * Q) := by
    simp only [hAlgebraMapEqAeval, mulIdentity_1501 hQ]
  have hHQConditionEqBy : HQCondition w (idealAddSubmonoid_3 * Y * Q) := by
    rw [hMulIdentity_503]; exact mulApplySumEqZero (mulApplySumEqZero hInrIdentity_37.1 hByIdentity_240) hQInProof_10.1
  set ContainsSpecialLinearPtsCondition := Q * matrixInProof_756 w (idealAddSubmonoid_3 * Y * Q) * idealAddSubmonoid_3 with matrixInProof_1001
  have hMatrixIdentity_195 : HQCondition_2 L ContainsSpecialLinearPtsCondition := matrixInProof_876 L hQ hQ' w t ht0Impl ht1Impl lam hL hlam Y hHQConditionIdentity_3 hHQConditionEqBy
  set z := Q * matrixInProof_756 w (idealAddSubmonoid_3 * ϑ * Q) * idealAddSubmonoid_3
  set z' := Q * matrixInProof_756 w (idealAddSubmonoid_3 * ϑ⁻¹ * Q) * idealAddSubmonoid_3
  have hEqOfNhdsIdentity : ContainsSpecialLinearPtsCondition = z * T * z' := by
    have e6 : z * T * z' = Q * (matrixInProof_756 w (idealAddSubmonoid_3 * ϑ * Q) * (idealAddSubmonoid_3 * T * Q) * matrixInProof_756 w (idealAddSubmonoid_3 * ϑ⁻¹ * Q)) * idealAddSubmonoid_3 := by
      simp only [z, z', mul_assoc]
    rw [e6, matrixInProof_1001, hMulIdentity_503, matrixIdentity_1007 (mulApplySumEqZero hInrIdentity_37.1 hByIdentity_240) hQInProof_10.1, matrixIdentity_1007 hInrIdentity_37.1 hByIdentity_240, hMatrixEqMul_4]
  have hzzImpl : z * z' = 1 := by
    have e7Impl : z * z' = Q * (matrixInProof_756 w (idealAddSubmonoid_3 * ϑ * Q) * matrixInProof_756 w (idealAddSubmonoid_3 * ϑ⁻¹ * Q)) * idealAddSubmonoid_3 := by
      calc z * z' = Q * matrixInProof_756 w (idealAddSubmonoid_3 * ϑ * Q) * (idealAddSubmonoid_3 * Q) * matrixInProof_756 w (idealAddSubmonoid_3 * ϑ⁻¹ * Q) * idealAddSubmonoid_3 := by
            simp only [z, z', mul_assoc]
        _ = _ := by rw [hQ', mul_one]; simp only [mul_assoc]
    have e8 := matrixIdentity_1255 w (1 : ℚ_[l])
    rw [one_smul] at e8
    rw [e7Impl, ← matrixIdentity_1007 hInrIdentity_37.1 hQInProof_10.1, ← mulIdentity_1501 hQ, hMulEqMatrix_11, mul_one, hQ', e8, mul_one, hQ]
  have hHQ : ContainsSpecialLinearPtsCondition *ᵥ Z = Z := by
    have hPtEqBy : z' *ᵥ Z ∈ 𝔰 := hQInProof_10.2 Z hZImpl
    rw [hEqOfNhdsIdentity, ← mulVec_mulVec, ← mulVec_mulVec, hTs _ hPtEqBy, mulVec_mulVec, hzzImpl, one_mulVec]
  have hcomm : Commute ContainsSpecialLinearPtsCondition A := by
    show ContainsSpecialLinearPtsCondition * A = A * ContainsSpecialLinearPtsCondition
    rw [hMatrixIdentity_195 Z, hHQ]
  have hHcommIdentity : Commute ContainsSpecialLinearPtsCondition E := by
    show Commute ContainsSpecialLinearPtsCondition (IsNilpotent.exp (s • A))
    rw [IsNilpotent.exp_eq_sum (k := n) (by rw [smul_pow, hAn, smul_zero])]
    exact Commute.sum_right _ _ _ fun i _ => ((hcomm.smul_right s).pow_right i).smul_right _
  set topIdentity_95 := lam ^ m * Y * Λ with lamInProof_129
  have hXm : topIdentity_95 = ContainsSpecialLinearPtsCondition + Q * (idealAddSubmonoid_3 * topIdentity_95 * Q - matrixInProof_756 w (idealAddSubmonoid_3 * Y * Q)) * idealAddSubmonoid_3 := by
    rw [mul_sub, sub_mul, mulEqX_5 hQ]; exact (add_sub_cancel _ _).symm
  have hsplit : E * topIdentity_95 * E' = ContainsSpecialLinearPtsCondition + E * (Q * (idealAddSubmonoid_3 * topIdentity_95 * Q - matrixInProof_756 w (idealAddSubmonoid_3 * Y * Q)) * idealAddSubmonoid_3) * E' := by
    conv_lhs => rw [hXm]
    rw [mul_add, add_mul, ← hHcommIdentity.eq, mul_assoc ContainsSpecialLinearPtsCondition, hEE, mul_one]
  rw [hsplit]
  have hRatFuncEqBy : MvPolynomialCardCondition_2 ratFunc_6 (idealAddSubmonoid_3 * Y * Q) := by
    rw [show idealAddSubmonoid_3 * Y * Q = idealAddSubmonoid_3 * ϑ * T * ϑ⁻¹ * Q by simp only [hAlgebraMapEqAeval, mul_assoc]]
    exact mulApplyNormSumLe hc1 (mulApplyNormSumLe (mulNonneg_15 (mulNonneg_15 hSumNonnegIdentity_29 zero_le_one) hcTImpl)
      (mulApplyNormSumLe (mulNonneg_15 hSumNonnegIdentity_29 zero_le_one) (mulApplyNormSumLe hSumNonnegIdentity_29 (singleLeSumNormNonneg idealAddSubmonoid_3) hb1) (singleLeSumNormNonneg T)) hb2) (singleLeSumNormNonneg Q)
  have hHQ_3 : MvPolynomialCardCondition_2 K1 ContainsSpecialLinearPtsCondition :=
    mulApplyNormSumLe (mulNonneg_15 hBoundedDegreeIdentity_3 hcY) (mulApplyNormSumLe hBoundedDegreeIdentity_3 (singleLeSumNormNonneg Q) (matrixInProof_940 w hcY hRatFuncEqBy)) (singleLeSumNormNonneg idealAddSubmonoid_3)
  have kInProof : 0 ≤ ‖t‖ ^ m := pow_nonneg (norm_nonneg _) _
  have hpr : idealAddSubmonoid_3 * topIdentity_95 * Q = diagonal (fun b => d b ^ m) * (idealAddSubmonoid_3 * Y * Q) * diagonal (fun b => (d b ^ m)⁻¹) := by
    rw [lamInProof_129, mulIdentity_1501 hQ, mulIdentity_1501 hQ, hpowImpl, mulEqD hQ', mulEqD hQ']
  have hDb : MvPolynomialCardCondition_2 (‖t‖ ^ m * ratFunc_6) (idealAddSubmonoid_3 * topIdentity_95 * Q - matrixInProof_756 w (idealAddSubmonoid_3 * Y * Q)) := by
    rw [hpr]; exact diagonalGt_2 w t ht0Impl ht1Impl.le _ hHQConditionEqBy ratFunc_6 hRatFuncEqBy m
  have hsizeInProof_2 := mulApplyNormSumLe (mulNonneg_15 hBoundedDegreeIdentity_3 (mul_nonneg kInProof hcY)) (mulApplyNormSumLe hBoundedDegreeIdentity_3 (singleLeSumNormNonneg Q) hDb) (singleLeSumNormNonneg idealAddSubmonoid_3)
  have hPolynomialGtAlgebraMap : 0 ≤ (n : ℝ) * ((n : ℝ) * (countableAlgebraicNumbers * (‖t‖ ^ m * ratFunc_6)) * hQInProof_11) :=
    mulNonneg_15 (mulNonneg_15 hBoundedDegreeIdentity_3 (mul_nonneg kInProof hcY)) hSumNonnegIdentity_29
  have hEtaleCoordinatesEqMulNonneg : 0 ≤ etaleCoordinates * R ^ n := mul_nonneg hCE (pow_nonneg (zero_le_one.trans hR) _)
  have hMulNonnegIdentity_31 := mulApplyNormSumLe (mulNonneg_15 hEtaleCoordinatesEqMulNonneg hPolynomialGtAlgebraMap) (mulApplyNormSumLe hEtaleCoordinatesEqMulNonneg hEb hsizeInProof_2) hEtaleCoordinatesEqBy_2
  refine hQInProof_2 (matrixAddApply_2 hHQ_3 hMulNonnegIdentity_31) (add_le_add le_rfl ?_)
  have hCardLeR : R ^ n * R ^ n = (l : ℝ) ^ m := by
    rw [hSubmoduleConditionEqMaxSubmodule, ← pow_mul, ← pow_add, hm]; congr 1; ring
  have hρ : ‖t‖ ^ m * (R ^ n * R ^ n) ≤ 1 := by
    rw [hCardLeR]
    calc ‖t‖ ^ m * (l : ℝ) ^ m ≤ ((l : ℝ)⁻¹) ^ m * (l : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) htlImpl m) (pow_nonneg hAlgebraMapNeZero.le _)
      _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hAlgebraMapNeZero.ne', one_pow]
  have hfac : 0 ≤ (n : ℝ) * ((n : ℝ) * (etaleCoordinates * K1) * etaleCoordinates) := mulNonneg_15 (mulNonneg_15 hCE hK1) hCE
  calc (n : ℝ) * ((n : ℝ) * (etaleCoordinates * R ^ n * ((n : ℝ) * ((n : ℝ) * (countableAlgebraicNumbers * (‖t‖ ^ m * ratFunc_6)) * hQInProof_11))) * (etaleCoordinates * R ^ n))
      = (n : ℝ) * ((n : ℝ) * (etaleCoordinates * K1) * etaleCoordinates) * (‖t‖ ^ m * (R ^ n * R ^ n)) := by simp only [K1]; ring
    _ ≤ (n : ℝ) * ((n : ℝ) * (etaleCoordinates * K1) * etaleCoordinates) * 1 := mul_le_mul_of_nonneg_left hρ hfac
    _ = _ := mul_one _

end

section
variable {n : ℕ} (L : LieLattice n) {K : Type} [Field K] [CharZero K]

theorem subalgebraIffMatrix {Q idealAddSubmonoid_3 : FlipCondition n K} (hQ : Q * idealAddSubmonoid_3 = 1) (hQ' : idealAddSubmonoid_3 * Q = 1) (w : Fin n → ℤ)
    (s : Submodule K (MatrixMvPolynomialCondition n K)) (X : FlipCondition n K) :
    X ∈ subalgebraInProof_203 hQ hQ' w s ↔ (HQCondition w (idealAddSubmonoid_3 * X * Q) ∧ ∀ v ∈ s, (Q * matrixInProof_756 w (idealAddSubmonoid_3 * X * Q) * idealAddSubmonoid_3) *ᵥ v ∈ s) :=
  Iff.rfl

theorem subalgebraMembership_25 {Q idealAddSubmonoid_3 : FlipCondition n K} (hQ : Q * idealAddSubmonoid_3 = 1) (hQ' : idealAddSubmonoid_3 * Q = 1) (w : Fin n → ℤ) (h : MatrixMvPolynomialCondition n K)
    (hD : idealAddSubmonoid_3 * ad L K h * Q = diagonal fun b => (w b : K)) (s : Submodule K (MatrixMvPolynomialCondition n K)) (x : MatrixMvPolynomialCondition n K)
    (hx : ad L K h *ᵥ x = ((0 : ℤ) : K) • x) (hxn : ∀ b ∈ s, ad L K b *ᵥ x ∈ s) :
    ad L K x ∈ subalgebraInProof_203 hQ hQ' w s := by
  have hdegImpl := addIdentity_686 L hQ w h hD 0 x hx
  have hm : matrixInProof_756 w (idealAddSubmonoid_3 * ad L K x * Q) = idealAddSubmonoid_3 * ad L K x * Q := by
    ext a b; simp only [matrixInProof_756, of_apply]
    split_ifs with hab
    · rfl
    · by_contra hNeInProof
      exact hab (by have := hdegImpl a b (Ne.symm hNeInProof); omega)
  rw [subalgebraIffMatrix]
  refine ⟨fun a b hab => ?_, fun v hvImpl => ?_⟩
  · by_contra hNeInProof
    have := hdegImpl a b hNeInProof
    omega
  · rw [hm, mulEqX_5 hQ, PureShimura.L.mulVecDotProductEq]
    exact s.neg_mem (hxn v hvImpl)

theorem subalgebraMembership_39 {Q idealAddSubmonoid_3 : FlipCondition n K} (hQ : Q * idealAddSubmonoid_3 = 1) (hQ' : idealAddSubmonoid_3 * Q = 1) (w : Fin n → ℤ) (h : MatrixMvPolynomialCondition n K)
    (hD : idealAddSubmonoid_3 * ad L K h * Q = diagonal fun b => (w b : K)) (s : Submodule K (MatrixMvPolynomialCondition n K)) (i : ℤ) (hi : 0 < i)
    (x : MatrixMvPolynomialCondition n K) (hx : ad L K h *ᵥ x = (i : K) • x) : ad L K x ∈ subalgebraInProof_203 hQ hQ' w s := by
  have hdegImpl := addIdentity_686 L hQ w h hD i x hx
  have hm : matrixInProof_756 w (idealAddSubmonoid_3 * ad L K x * Q) = 0 := by
    ext a b; simp only [matrixInProof_756, of_apply, Matrix.zero_apply]
    split_ifs with hab
    · by_contra hNeInProof
      have := hdegImpl a b hNeInProof
      omega
    · rfl
  rw [subalgebraIffMatrix]
  refine ⟨fun a b hab => ?_, fun v _ => ?_⟩
  · by_contra hNeInProof
    have := hdegImpl a b hNeInProof
    omega
  · rw [hm, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mulVec]
    exact s.zero_mem

end

theorem lamEndMembership : MapsToBallCondition := by
  intro n L l _ h Z 𝔰 T lam e he hfx hlam hT hTs hZImpl isNilpotentInProof_22
  obtain ⟨v, w, hw⟩ := endMembership L h hfx
  have hvImpl : ∀ b, ad L ℚ_[l] h *ᵥ v b = (w b : ℚ_[l]) • v b := fun b => Module.End.mem_eigenspace_iff.1 (hw b)
  obtain ⟨Q, idealAddSubmonoid_3, hQ, hQ', hcol⟩ := mulIdentity_1441 v
  have hD : idealAddSubmonoid_3 * ad L ℚ_[l] h * Q = diagonal fun b => (w b : ℚ_[l]) :=
    mulEqDiagonal_17 hQ' _ _ fun b => by rw [hcol]; exact hvImpl b
  have hlv : ∀ b, lam *ᵥ v b = ((l : ℚ_[l]) ^ e) ^ (w b) • v b := fun b => hlam (w b) (v b) (hw b)
  have hL : idealAddSubmonoid_3 * lam * Q = diagonal fun b => ((l : ℚ_[l]) ^ e) ^ (w b) :=
    mulEqDiagonal_17 hQ' _ _ fun b => by rw [hcol]; exact hlv b
  have hLamIdentity_63 : HQCondition_2 L lam :=
    hQMulIdentity L v w h hvImpl _ (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)) lam hlv
  have intermediateFieldInProof_131 : T *ᵥ h = h := hTs h (Set.mem_insert _ _)
  have hNormEqNormPosIff_2 : ∀ a ∈ 𝔰, T *ᵥ a = a := fun a ha => hTs a (Set.mem_insert_of_mem _ ha)
  obtain ⟨C, hC⟩ := normLeIsNilpotent L h Z 𝔰 T lam e he hQ hQ' w hD hL hLamIdentity_63 hT intermediateFieldInProof_131 hNormEqNormPosIff_2 hZImpl isNilpotentInProof_22
  have hS : (wt L h 0 ⊓ inlEqMvPolynomial L 𝔰 ⊔ ⨆ i > 0, wt L h i) ≤
      (Subalgebra.toSubmodule (subalgebraInProof_203 hQ hQ' w 𝔰)).comap (PureShimura.L.matrixInProof_14 L ℚ_[l]) := by
    refine sup_le ?_ (iSup₂_le fun i hi => ?_)
    · intro x hx
      rw [Submodule.mem_inf] at hx
      have hx0 : ad L ℚ_[l] h *ᵥ x = ((0 : ℤ) : ℚ_[l]) • x := Module.End.mem_eigenspace_iff.1 hx.1
      have hxn : ∀ b ∈ 𝔰, ad L ℚ_[l] b *ᵥ x ∈ 𝔰 := by
        intro b hb
        have h2 := hx.2
        simp only [inlEqMvPolynomial, Submodule.mem_iInf] at h2
        exact h2 b hb
      show PureShimura.L.matrixInProof_14 L ℚ_[l] x ∈ subalgebraInProof_203 hQ hQ' w 𝔰
      rw [← PureShimura.L.matrixIdentity_13]
      exact subalgebraMembership_25 L hQ hQ' w h hD 𝔰 x hx0 hxn
    · intro x hx
      have hxi : ad L ℚ_[l] h *ᵥ x = (i : ℚ_[l]) • x := Module.End.mem_eigenspace_iff.1 hx
      show PureShimura.L.matrixInProof_14 L ℚ_[l] x ∈ subalgebraInProof_203 hQ hQ' w 𝔰
      rw [← PureShimura.L.matrixIdentity_13]
      exact subalgebraMembership_39 L hQ hQ' w h hD 𝔰 i hi x hxi
  have hsub : Algebra.adjoin ℚ_[l] (ad L ℚ_[l] '' ↑(wt L h 0 ⊓ inlEqMvPolynomial L 𝔰 ⊔ ⨆ i > 0, wt L h i)) ≤
      subalgebraInProof_203 hQ hQ' w 𝔰 := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨x, hx, rfl⟩
    have h3 := hS hx
    rw [Submodule.mem_comap, ← PureShimura.L.matrixIdentity_13] at h3
    exact h3
  refine ⟨C, fun ϑ hK hadj B s hs => ?_⟩
  exact hC ϑ hK.1 hK.2.1 hK.2.2 (hsub (hadj ϑ (Set.mem_insert _ _)))
    (hsub (hadj ϑ⁻¹ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))) B s (by exact_mod_cast hs)

end PureShimura.E7
