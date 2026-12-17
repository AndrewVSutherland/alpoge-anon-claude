import P.MixedShimuraVarieties.MixedShimuraData.RelativeInequalityAt

set_option autoImplicit false
noncomputable section
namespace MixedShimura.SiegelModel
open Matrix Complex PureShimura
open SiegelModularVarieties (matrixSymplecticGroup Pt idealMvPowerSeries_2 matrixInProof_36 matrixInProof_37 SubringIsHomogeneousOneData)
section
variable {n G N : ℕ} {L : LieLattice n} {φ : MatrixMvPolynomialCondition n ℂ →ₗ[ℂ] matrixSymplecticGroup G ℂ} {T T' : Pt G} {μ : MatrixMvPolynomialCondition n ℂ}

theorem lamEqResidue {a b : Type} [Fintype a] [DecidableEq a] {A B : Matrix a b ℂ} (h : ∀ x, x ᵥ* A = x ᵥ* B) : A = B := by
  ext i j; simpa using congrFun (h (Pi.single i 1)) j
theorem detMemR (ψ : MatrixMvPolynomialCondition n ℂ →ₗ[ℂ] MatrixMvPolynomialCondition N ℂ) (x : MatrixMvPolynomialCondition n ℂ) : x ᵥ* (of fun i => ψ (Pi.single i 1)) = ψ x := by
  conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
  ext j; simp [vecMul, dotProduct]
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E} {a b c : Type} [Fintype a] [DecidableEq a] [Fintype b]
omit [Fintype a] [DecidableEq a] in
theorem analyticAtGtMul_2 {A : E → Matrix a b ℂ} {B : E → Matrix b c ℂ} (h : ∀ i j, AnalyticAt ℂ (fun z => A z i j) x)
    (h' : ∀ i j, AnalyticAt ℂ (fun z => B z i j) x) (i j) : AnalyticAt ℂ (fun z => (A z * B z) i j) x := by
  simp only [mul_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ => (h i k).mul (h' k j)
theorem analyticOnNhdGtDet {A : E → Matrix a a ℂ} (h : ∀ i j, AnalyticAt ℂ (fun z => A z i j) x) : AnalyticAt ℂ (fun z => (A z).det) x := by
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h _ _)
theorem analyticAtGt_9 {A : E → Matrix a a ℂ} (h : ∀ i j, AnalyticAt ℂ (fun z => A z i j) x) (o : (A x).det ≠ 0) (i j) :
    AnalyticAt ℂ (fun z => (A z)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, adjugate_apply, smul_eq_mul]
  refine ((analyticOnNhdGtDet h).inv o).mul (analyticOnNhdGtDet fun k l => ?_)
  by_cases e : k = j
  · simp only [updateRow_apply, ite_eq_left e]; exact analyticAt_const
  · simp only [updateRow_apply, ite_eq_right e]; exact h k l
omit [DecidableEq a] in
theorem analyticAtGtFrame {F : a → b → ℂ} (i j) : AnalyticAt ℂ (fun z : a → b → ℂ => z i j) F :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : b => ℂ) j).comp
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : a => b → ℂ) i)).analyticAt F
end
theorem analyticAtGtEval (X : matrixSymplecticGroup G ℂ) (T : Fin G → Fin G → ℂ) (a b) :
    AnalyticAt ℂ (fun T : Fin G → Fin G → ℂ => (matrixInProof_36 (of T) * X * matrixInProof_37 (of T)) a b) T := by
  refine analyticAtGtMul_2 (A := fun T => matrixInProof_36 (of T) * X) (B := fun T => matrixInProof_37 (of T))
    (analyticAtGtMul_2 (A := fun T => matrixInProof_36 (of T)) (B := fun _ => X) ?_ fun _ _ => analyticAt_const) ?_ a b
  · rintro a (b | b)
    · simp only [matrixInProof_36, fromCols_apply_inl]; exact analyticAt_const
    · simp only [matrixInProof_36, fromCols_apply_inr]; exact (analyticAtGtFrame a b).neg
  · rintro (a | a) b
    · simp only [matrixInProof_37, fromRows_apply_inl, of_apply]; exact analyticAtGtFrame a b
    · simp only [matrixInProof_37, fromRows_apply_inr]; exact analyticAt_const

theorem subringIdentityEqInl (h : T.IsSymm) : (matrixInProof_37 T)ᵀ * J (Fin G) ℂ = matrixInProof_36 T := by
  rw [matrixInProof_37, matrixInProof_36, transpose_fromRows, J, fromCols_mul_fromBlocks, h.eq]; simp
theorem matrixEqZero_165 (T : Pt G) : matrixInProof_36 T * matrixInProof_37 T = 0 := by rw [matrixInProof_36, matrixInProof_37, fromCols_mul_fromRows]; simp
theorem zEqMatrix {b : Type} {Z : Matrix (idealMvPowerSeries_2 G) b ℂ} (h : matrixInProof_36 T * Z = 0) : Z = matrixInProof_37 T * Z.toRows₂ := by
  rw [← fromRows_toRows Z, matrixInProof_36, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul, add_neg_eq_zero] at h
  rw [matrixInProof_37, fromRows_mul, Matrix.one_mul, ← h, fromRows_toRows]
theorem zEqToCols {b : Type} {Z : Matrix b (idealMvPowerSeries_2 G) ℂ} (h : Z * matrixInProof_37 T = 0) : Z = Z.toCols₁ * matrixInProof_36 T := by
  rw [← fromCols_toCols Z, matrixInProof_37, fromCols_mul_fromRows, Matrix.mul_one] at h
  rw [matrixInProof_36, mul_fromCols, Matrix.mul_one, Matrix.mul_neg, ← eq_neg_of_add_eq_zero_right h, fromCols_toCols]
theorem fromColsEqOne (T : Pt G) : fromCols (0 : Pt G) (1 : Pt G) * matrixInProof_37 T = 1 := by rw [matrixInProof_37, fromCols_mul_fromRows]; simp
theorem rangeEqAeval {X : matrixSymplecticGroup G ℂ} (h : SubringIsHomogeneousOneData X) : Xᵀ * J (Fin G) ℂ = -(J (Fin G) ℂ * X) := eq_neg_of_add_eq_zero_left h

def ev (φ : MatrixMvPolynomialCondition n ℂ →ₗ[ℂ] matrixSymplecticGroup G ℂ) (T : Pt G) : MatrixMvPolynomialCondition n ℂ →ₗ[ℂ] Pt G where
  toFun x := matrixInProof_36 T * φ x * matrixInProof_37 T
  map_add' x y := by rw [map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c x := by rw [map_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl
theorem optionEquivLeftEqAeval (x : MatrixMvPolynomialCondition n ℂ) : ev φ T x = matrixInProof_36 T * φ x * matrixInProof_37 T := rfl
theorem fromBlocksIdentity_16 {x : MatrixMvPolynomialCondition n ℂ} {a b d : Pt G} (h : φ x = fromBlocks a b 0 d) : ev φ T x = a * T + (b - T * d) := by
  rw [optionEquivLeftEqAeval, h, matrixInProof_36, matrixInProof_37, fromCols_mul_fromBlocks, fromCols_mul_fromRows]; simp [sub_eq_add_neg]
structure subsemiringMvPolynomial (L : LieLattice n) (φ : MatrixMvPolynomialCondition n ℂ →ₗ[ℂ] matrixSymplecticGroup G ℂ) : Prop where
  inj : Function.Injective φ
  sp : ∀ x, SubringIsHomogeneousOneData (φ x)
  colIdentity : ∀ x y, φ (ad L ℂ x *ᵥ y) = φ x * φ y - φ y * φ x
  tr : ∀ S : Pt G, S.IsSymm → ∃ x, φ x = fromBlocks 0 S 0 0
  h : ∃ x, φ x = fromBlocks 1 0 0 (-1)
def TwoFamGenSymData (φ : MatrixMvPolynomialCondition n ℂ →ₗ[ℂ] matrixSymplecticGroup G ℂ) (T : Pt G) (μ : MatrixMvPolynomialCondition n ℂ) : Prop := T.IsSymm ∧ φ μ * matrixInProof_37 T = (2 : ℂ)⁻¹ • matrixInProof_37 T
namespace subsemiringMvPolynomial
variable (R : subsemiringMvPolynomial L φ)
include R
theorem sym (h : T.IsSymm) (x : MatrixMvPolynomialCondition n ℂ) : (ev φ T x).IsSymm := by
  rw [IsSymm, optionEquivLeftEqAeval, ← subringIdentityEqInl h, transpose_mul, transpose_mul, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul,
    Matrix.mul_neg, ← Matrix.mul_assoc (φ x)ᵀ, rangeEqAeval (R.sp x), Matrix.neg_mul, neg_neg]
  simp only [Matrix.mul_assoc]
variable (h : TwoFamGenSymData φ T μ)
include h
theorem mvPolynomialEqT : matrixInProof_36 T * φ μ = -((2 : ℂ)⁻¹ • matrixInProof_36 T) := by
  rw [← subringIdentityEqInl h.1, Matrix.mul_assoc, ← neg_neg (J _ _ * φ μ), ← rangeEqAeval (R.sp μ), Matrix.mul_neg, ← Matrix.mul_assoc, ← transpose_mul,
    h.2, transpose_smul, Matrix.smul_mul]
theorem colIdentityMatrixEq (x : MatrixMvPolynomialCondition n ℂ) : ev φ T (ad L ℂ μ *ᵥ x) = -ev φ T x := by
  rw [optionEquivLeftEqAeval, optionEquivLeftEqAeval, R.colIdentity, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, R.mvPolynomialEqT h, ← Matrix.mul_assoc, Matrix.mul_assoc _ (φ μ),
    h.2, Matrix.neg_mul, Matrix.neg_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul]
  module
theorem cardEqLinearMap {x : MatrixMvPolynomialCondition n ℂ} (e : ev φ T x = 0) : ad L ℂ μ *ᵥ ad L ℂ μ *ᵥ x = ad L ℂ μ *ᵥ x := by
  have a := zEqMatrix (T := T) (Z := 1 + (φ μ + φ μ)) (by
    rw [Matrix.mul_add, Matrix.mul_add, R.mvPolynomialEqT h, Matrix.mul_one]; module)
  have b := zEqToCols (T := T) (Z := 1 - (φ μ + φ μ)) (by
    rw [Matrix.sub_mul, Matrix.add_mul, h.2, Matrix.one_mul]; module)
  have c : ∀ X : matrixSymplecticGroup G ℂ, matrixInProof_36 T * X * matrixInProof_37 T = 0 → (1 - (φ μ + φ μ)) * X * (1 + (φ μ + φ μ)) = 0 := fun X e => by
    rw [a, b, ← Matrix.mul_assoc, Matrix.mul_assoc _ (matrixInProof_36 T), Matrix.mul_assoc _ _ (matrixInProof_37 T), e, Matrix.mul_zero, Matrix.zero_mul]
  have c1 := c 1 (by rw [Matrix.mul_one, matrixEqZero_165])
  have c2 := c _ e
  refine R.inj (smul_right_injective _ (by norm_num : (2 + 2 : ℂ) ≠ 0) ?_)
  simp only [R.colIdentity, add_smul, two_smul]
  linear_combination (norm := noncomm_ring) 2 * c2 - c1 * φ x - φ x * c1
theorem idealEqRingHom : LinearMap.ker (ev φ T) = LinearMap.range (ad L ℂ μ + 1).mulVecLin := by
  refine le_antisymm (fun x e => ?_) ?_
  · refine ⟨x - (2 : ℂ)⁻¹ • ad L ℂ μ *ᵥ x, ?_⟩
    rw [mulVecLin_apply, add_mulVec, one_mulVec, mulVec_sub, mulVec_smul, R.cardEqLinearMap h e]; module
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, mulVecLin_apply, add_mulVec, one_mulVec, map_add, R.colIdentityMatrixEq h, neg_add_cancel]
theorem mulMemLinearMap (S : Pt G) : S ∈ LinearMap.range (ev φ T) ↔ S.IsSymm :=
  ⟨by rintro ⟨x, rfl⟩; exact R.sym h.1 x, fun s => (R.tr S s).imp fun x e => by simp [fromBlocksIdentity_16 e]⟩
theorem sIdentity_11 (e : N = n - (ad L ℂ μ + 1).rank) : ∃ (l : Pt G →ₗ[ℂ] MatrixMvPolynomialCondition N ℂ) (l' : MatrixMvPolynomialCondition N ℂ →ₗ[ℂ] Pt G),
    (∀ w, l (l' w) = w ∧ (l' w).IsSymm) ∧ ∀ S : Pt G, S.IsSymm → l' (l S) = S := by
  have k := (ev φ T).finrank_range_add_finrank_ker
  rw [R.idealEqRingHom h, Module.finrank_fin_fun] at k
  let b := Module.finBasisOfFinrankEq ℂ (LinearMap.range (ev φ T)) (n := N) ((Nat.eq_sub_of_add_eq k).trans e.symm)
  obtain ⟨l, q⟩ := ((LinearMap.range (ev φ T)).subtype ∘ₗ b.equivFun.symm.toLinearMap).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp b.equivFun.symm.injective))
  refine ⟨l, _, fun w => ⟨LinearMap.congr_fun q w, (R.mulMemLinearMap h _).1 (b.equivFun.symm w).2⟩, fun S s => ?_⟩
  obtain ⟨w, e⟩ := b.equivFun.symm.surjective ⟨S, (R.mulMemLinearMap h S).2 s⟩
  obtain rfl : (b.equivFun.symm w).1 = S := congrArg Subtype.val e
  exact congrArg (fun z => (b.equivFun.symm z).1) (LinearMap.congr_fun q w)
omit h
theorem vEqZero {l : Pt G →ₗ[ℂ] MatrixMvPolynomialCondition N ℂ} {l' : MatrixMvPolynomialCondition N ℂ →ₗ[ℂ] Pt G} (q : ∀ w, l (l' w) = w ∧ (l' w).IsSymm)
    (q' : ∀ S : Pt G, S.IsSymm → l' (l S) = S) :
    ∃ (B : Pt G → Fin n → Fin N → ℂ) (t : (Fin n → Fin N → ℂ) → Fin G → Fin G → ℂ),
      Differentiable ℂ (fun T : Fin G → Fin G → ℂ => B (of T)) ∧ (∀ F, (of (t F)).IsSymm) ∧ ∀ T μ, TwoFamGenSymData φ T μ →
        ((ad L ℂ μ)ᵀ * of (B T) = -of (B T) ∧ (of (B T)).rank = N) ∧
        (∀ F, (ad L ℂ μ)ᵀ * of F = -of F → (of F).rank = N → of (t F) = T ∧ AnalyticAt ℂ t F) ∧
        ∀ (p : matrixSymplecticGroup G ℂ) (a : FlipCondition n ℂ) T', pᵀ * J (Fin G) ℂ * p = J (Fin G) ℂ → (∀ x, φ (a *ᵥ x) * p = p * φ x) → TwoFamGenSymData φ T' (a *ᵥ μ) →
          ∃ d : Pt G, p * matrixInProof_37 T = matrixInProof_37 T' * d ∧ d.det ≠ 0 ∧
            aᵀ * of (B T') * (of fun i => l (dᵀ * l' (Pi.single i 1) * d)) = of (B T) := by
  choose A eA using fun j : Fin N => R.tr _ (q (Pi.single j 1)).2
  obtain ⟨η, eη⟩ := R.h
  have vA : ∀ T w, ev φ T (w ᵥ* of A) = l' w := fun T w => LinearMap.congr_fun
    ((Pi.basisFun ℂ (Fin N)).ext (f₁ := ev φ T ∘ₗ (of A).vecMulLinear) (f₂ := l') fun j => by
      have : (of A).row j = A j := rfl
      simp [this, fromBlocksIdentity_16 (eA j)]) w
  have powBoundInProof_77 : ∀ T x, x ᵥ* (of fun i => l (ev φ T (Pi.single i 1))) = l (ev φ T x) := fun T x => detMemR (l ∘ₗ ev φ T) x
  refine ⟨fun T i => l (ev φ T (Pi.single i 1)), fun F => l' (((2 : ℂ)⁻¹ • η) ᵥ* (of F * (of A * of F)⁻¹)),
    differentiable_pi.2 fun i T => ?_, fun F => (q _).2, fun T μ h => ⟨⟨lamEqResidue fun x => ?_, ?_⟩, fun F e k => ?_, fun p a T' s c h' => ?_⟩⟩
  · exact (((LinearMap.toContinuousLinearMap (l ∘ₗ (ofLinearEquiv ℂ).toLinearMap)).analyticAt _).comp
      (f := fun T : Fin G → Fin G → ℂ => fun a b => (matrixInProof_36 (of T) * φ (Pi.single i 1) * matrixInProof_37 (of T)) a b)
      (analyticAt_pi_iff.2 fun a => analyticAt_pi_iff.2 fun b => analyticAtGtEval _ T a b)).differentiableAt
  · rw [← vecMul_vecMul, vecMul_transpose, vecMul_neg, powBoundInProof_77, powBoundInProof_77, R.colIdentityMatrixEq h, map_neg]
  · refine le_antisymm (rank_le_width _) ?_
    have : of A * (of fun i => l (ev φ T (Pi.single i 1))) = 1 := lamEqResidue fun w => by
      rw [← vecMul_vecMul, powBoundInProof_77, vA, vecMul_one, (q w).1]
    have k := rank_mul_le_right (of A) (of fun i => l (ev φ T (Pi.single i 1)))
    rwa [this, rank_one, Fintype.card_fin] at k
  · have f : of F = (of fun i => l (ev φ T (Pi.single i 1))) * (of A * of F) := lamEqResidue fun x => by
      obtain ⟨z, u⟩ := (R.idealEqRingHom h).le (show ev φ T (x - l (ev φ T x) ᵥ* of A) = 0 by
        rw [map_sub, vA, q' _ (R.sym h.1 x), sub_self])
      rw [← vecMul_vecMul, ← vecMul_vecMul, powBoundInProof_77, ← sub_eq_zero, ← sub_vecMul, ← u, mulVecLin_apply, ← vecMul_transpose,
        vecMul_vecMul, transpose_add, Matrix.add_mul, e, transpose_one, Matrix.one_mul, neg_add_cancel, vecMul_zero]
    have o : (of A * of F).det ≠ 0 := fun o => by
      obtain ⟨v, v0, v1⟩ := exists_mulVec_eq_zero_iff.2 o
      have u := (of F).mulVecLin.finrank_range_add_finrank_ker
      rw [Module.finrank_fin_fun, ← Matrix.rank, k, add_eq_left, Submodule.finrank_eq_zero] at u
      exact v0 ((LinearMap.ker_eq_bot'.1 u) v (by rw [mulVecLin_apply, f, ← mulVec_mulVec, v1, mulVec_zero]))
    refine ⟨?_, ((LinearMap.toContinuousLinearMap ((ofLinearEquiv ℂ).symm.toLinearMap ∘ₗ l')).analyticAt _).comp
      (f := fun F : Fin n → Fin N → ℂ => ((2 : ℂ)⁻¹ • η) ᵥ* (of F * (of A * of F)⁻¹)) (analyticAt_pi_iff.2 fun j =>
        Finset.analyticAt_fun_sum (f := fun i (F : Fin n → Fin N → ℂ) => ((2 : ℂ)⁻¹ • η) i * (of F * (of A * of F)⁻¹) i j) Finset.univ fun i _ =>
          analyticAt_const.mul (analyticAtGtMul_2 (A := fun F => of F) analyticAtGtFrame
          (analyticAtGt_9 (A := fun F => of A * of F) (analyticAtGtMul_2 (B := fun F => of F) (fun _ _ => analyticAt_const) analyticAtGtFrame) o) i j))⟩
    show l' (_ ᵥ* (of F * _)) = T
    nth_rw 1 [f]
    rw [Matrix.mul_assoc, mul_nonsing_inv _ (Ne.isUnit o), Matrix.mul_one, powBoundInProof_77, q' _ (R.sym h.1 _), map_smul, fromBlocksIdentity_16 eη,
      one_mul, mul_neg, mul_one]
    module
  · have z : matrixInProof_36 T' * (p * matrixInProof_37 T) = 0 := by
      have u : matrixInProof_36 T' * (φ (a *ᵥ μ) * p) * matrixInProof_37 T = matrixInProof_36 T' * (p * φ μ) * matrixInProof_37 T := by rw [c]
      rw [← Matrix.mul_assoc, R.mvPolynomialEqT h', Matrix.mul_assoc (matrixInProof_36 T'), Matrix.mul_assoc p, h.2, Matrix.neg_mul, Matrix.neg_mul,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_assoc, neg_eq_iff_add_eq_zero, ← add_smul] at u
      exact (smul_eq_zero_iff_right (by norm_num)).1 u
    obtain ⟨d, e⟩ : ∃ d, p * matrixInProof_37 T = matrixInProof_37 T' * d := ⟨_, zEqMatrix z⟩
    refine ⟨d, e, (isUnit_det_of_left_inverse
      (B := fromCols (0 : Pt G) (1 : Pt G) * (-J (Fin G) ℂ * (pᵀ * J (Fin G) ℂ)) * matrixInProof_37 T') ?_).ne_zero, lamEqResidue fun x => ?_⟩
    · rw [Matrix.mul_assoc, ← e, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ p, Matrix.mul_assoc _ _ p, s, neg_mul, J_squared, neg_neg,
        Matrix.mul_one, fromColsEqOne]
    · rw [← vecMul_vecMul, ← vecMul_vecMul, vecMul_transpose, powBoundInProof_77, powBoundInProof_77]
      refine (detMemR (l ∘ₗ LinearMap.mulLeftRight ℂ (dᵀ, d) ∘ₗ l') _).trans (congrArg l ?_)
      show dᵀ * l' _ * d = _
      rw [q' _ (R.sym h'.1 _), optionEquivLeftEqAeval, optionEquivLeftEqAeval, ← subringIdentityEqInl h.1, ← subringIdentityEqInl h'.1]
      calc _ = (matrixInProof_37 T' * d)ᵀ * J (Fin G) ℂ * φ (a *ᵥ x) * (matrixInProof_37 T' * d) := by simp only [transpose_mul, Matrix.mul_assoc]
        _ = (matrixInProof_37 T)ᵀ * (pᵀ * J (Fin G) ℂ * (φ (a *ᵥ x) * p)) * matrixInProof_37 T := by simp only [← e, transpose_mul, Matrix.mul_assoc]
        _ = _ := by rw [c, ← Matrix.mul_assoc _ p, s, ← Matrix.mul_assoc]
end subsemiringMvPolynomial

section
open OptimalSubvarieties (rankLeMinpoly low distBound_6 analyticAtIdentity)
variable {g r : ℕ}
theorem singleEqS {S : Pt r} (h : S.IsSymm) : ∑ i, ∑ j, (S i j / 2) • (single i j 1 + single j i 1 : Pt r) = S := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, single_apply, ite_and, smul_eq_mul, mul_add, mul_ite, mul_one, mul_zero,
    Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero]
  rw [h.apply a b]; ring
theorem subringEqFromBlocks (S : Pt r) : analyticAtIdentity 0 0 (0 : OptimalSubvarieties.subringInProof_9 g r ℂ) S = fromBlocks 0 (distBound_6 g S) 0 0 := by
  ext a b
  obtain ⟨a, rfl⟩ := (OptimalSubvarieties.e3Impl g r).surjective a
  obtain ⟨b, rfl⟩ := (OptimalSubvarieties.e3Impl g r).surjective b
  rcases a with (a | a) | a | a <;> rcases b with (b | b) | b | b <;> simp [analyticAtIdentity, OptimalSubvarieties.detEqFromCols, OptimalSubvarieties.e3Impl, distBound_6]
theorem dEqToBlocks {p : matrixSymplecticGroup G ℂ} {d : Pt G} (e : p * matrixInProof_37 T = matrixInProof_37 T' * d) : d = p.toBlocks₂₁ * T + p.toBlocks₂₂ := by
  have := congrArg toRows₂ e
  rw [← fromBlocks_toBlocks p, matrixInProof_37, matrixInProof_37, fromBlocks_mul_fromRows, fromRows_mul] at this
  simpa using this.symm
theorem fromRowsEqOne {γ : matrixSymplecticGroup G ℤ} (h : (SiegelModularVarieties.den γ T).det ≠ 0) : γ.map (Int.cast : ℤ → ℂ) * matrixInProof_37 T = matrixInProof_37 (SiegelModularVarieties.arithmeticActionImpl γ T) * SiegelModularVarieties.den γ T := by
  rw [matrixInProof_37, matrixInProof_37, fromRows_mul, SiegelModularVarieties.arithmeticActionImpl, nonsing_inv_mul_cancel_right _ _ (Ne.isUnit h), SiegelModularVarieties.den]
  conv_lhs => rw [← fromBlocks_toBlocks (γ.map _), fromBlocks_mul_fromRows]
  simp
def atTopElim (T : Pt (g + r)) : ℝ := ((rankLeMinpoly T).map im).det
theorem matrixEqOfReal_5 (h : T.IsSymm) : (matrixInProof_37 T)ᴴ * J (Fin G) ℂ * matrixInProof_37 T = (2 * I) • (T.map im).map ofReal := by
  rw [matrixInProof_37, conjTranspose_fromRows_eq_fromCols_conjTranspose, J, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  ext a b
  simp [conjTranspose_apply, h.apply a b, Complex.ext_iff]
  ring
theorem detIdentity_46 {T T' d : Pt (g + r)} {p : matrixSymplecticGroup (g + r) ℂ} (h : T.IsSymm) (h' : T'.IsSymm) (c : pᴴ = pᵀ)
    (s : pᵀ * J _ ℂ * p = J _ ℂ) (l : ∀ j, p *ᵥ low ℂ g j = low ℂ g j) (e : p * matrixInProof_37 T = matrixInProof_37 T' * d) : atTopElim T = ‖d.det‖ ^ 2 * atTopElim T' := by
  have a : (T.map im).map ofReal = dᴴ * (T'.map im).map ofReal * d :=
    smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) (by
      show (2 * I) • _ = (2 * I) • _
      rw [← smul_mul_assoc, ← mul_smul_comm, ← matrixEqOfReal_5 h, ← matrixEqOfReal_5 h']
      calc _ = (p * matrixInProof_37 T)ᴴ * J (Fin (g + r)) ℂ * (p * matrixInProof_37 T) := by
            conv_lhs => rw [← s]
            simp only [conjTranspose_mul, c, Matrix.mul_assoc]
        _ = _ := by simp only [e, conjTranspose_mul, Matrix.mul_assoc])
  have u : ∀ (T : Pt (g + r)) j, low ℂ g j ᵥ* J (Fin (g + r)) ℂ ᵥ* matrixInProof_37 T = -Pi.single (Fin.natAdd g j) 1 := fun T j => by
    rw [vecMul_vecMul, J, matrixInProof_37, fromBlocks_mul_fromRows]
    ext b; simp [low, one_apply, Pi.single_apply, eq_comm]
  have v : ∀ j b, d (Fin.natAdd g j) b = (Pi.single (Fin.natAdd g j) 1 : Fin (g + r) → ℂ) b := fun j b => by
    have := u T j
    rw [← s, ← vecMul_vecMul, ← vecMul_vecMul, vecMul_transpose, l, vecMul_vecMul _ p, e, ← vecMul_vecMul, u,
      neg_vecMul, neg_inj] at this
    simpa using congrFun this b
  have w : d.submatrix finSumFinEquiv finSumFinEquiv = fromBlocks (rankLeMinpoly d) (OptimalSubvarieties.zzImpl d) 0 1 := by
    ext (a | a) (b | b)
    exacts [rfl, rfl, (v a _).trans (by simp [Pi.single_apply, Fin.ext_iff]; omega),
      (v a _).trans (by simp [Pi.single_apply, one_apply, eq_comm])]
  have x : d.det = (rankLeMinpoly d).det := by rw [← det_submatrix_equiv_self finSumFinEquiv, w, det_fromBlocks_zero₂₁, det_one, mul_one]
  have y := congrArg (fun A : Pt (g + r) => (A.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₁₁.det) a
  simp only [← submatrix_mul_equiv _ _ _ finSumFinEquiv, ← conjTranspose_submatrix, w] at y
  rw [← fromBlocks_toBlocks (((T'.map im).map ofReal).submatrix _ _), fromBlocks_conjTranspose, fromBlocks_multiply,
    fromBlocks_multiply] at y
  simp only [toBlocks_fromBlocks₁₁, conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, det_mul, det_conjTranspose] at y
  have k : ∀ T : Pt (g + r), (((T.map im).map ofReal).submatrix finSumFinEquiv finSumFinEquiv).toBlocks₁₁.det = (atTopElim T : ℂ) :=
    fun T => (ofRealHom.map_det ((rankLeMinpoly T).map im)).symm
  rw [k, k, ← x, mul_right_comm, star_def, conj_mul'] at y
  exact_mod_cast y
theorem detBound_5 {c : ℝ} (c0 : 0 < c) {τ : Pt g} (h : SiegelModularVarieties.MatrixIsSymmHermiteHermiteData c τ) : (c ^ 2) ^ g ≤ (τ.map im).det := by
  have H := h.1.2.isHermitian
  rw [H.det_eq_prod_eigenvalues, ← Fin.prod_const]
  gcongr with i
  have a := h.2.2.2.1 (H.eigenvectorBasis i)
  have b : ⇑(H.eigenvectorBasis i) ⬝ᵥ ⇑(H.eigenvectorBasis i) = 1 := by
    have := EuclideanSpace.real_norm_sq_eq (H.eigenvectorBasis i)
    rw [H.eigenvectorBasis.orthonormal.1 i] at this
    simpa [dotProduct, pow_two] using this.symm
  rw [H.mulVec_eigenvectorBasis, dotProduct_smul, b, smul_eq_mul, mul_one] at a
  refine le_trans ?_ a
  rw [pow_two, ← mul_one (c * c), ← b, mul_assoc, dotProduct, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) c0.le
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (h.2.1 j) (mul_self_nonneg _)
end

end

open SiegelModularVarieties (submoduleAddSubmonoid derivationInProof)
open OptimalSubvarieties (detEqUniv ssImpl rankLeMinpoly low analyticAtIdentity distBound_6 SubringSubalgebraCondition MorGtIsSymmCondition DetMatrixCondition LieIntegralBoundCondition)
variable {n g r : ℕ} {𝔲 : OptimalSubvarieties.Sub r} {D : Datum n} {ρ : MatrixMvPolynomialCondition n ℚ →ₗ[ℚ] matrixSymplecticGroup (g + r) ℚ} {T : Pt (g + r)} {μ : MatrixMvPolynomialCondition n ℂ}
  {K K' : Type} [Field K] [CharZero K] [Field K'] [CharZero K']

theorem mapMatrixIdentity_27 (f : K →+* K') (x : MatrixMvPolynomialCondition n K) : finrankLeMinpoly ρ K' (f ∘ x) = f.mapMatrix (finrankLeMinpoly ρ K x) := by
  ext a b; simp [finrankLeMinpoly, Fintype.linearCombination_apply, Matrix.sum_apply]
theorem castIdentity_46 (x : MatrixMvPolynomialCondition n ℚ) : finrankLeMinpoly ρ K (ofRealIdentity_3 K x) = (ρ x).map Rat.cast := by
  conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
  ext a b
  simp [finrankLeMinpoly, ofRealIdentity_3, Fintype.linearCombination_apply, Matrix.sum_apply]
theorem AdImpl.map (f : K →+* K') {p : matrixSymplecticGroup (g + r) K} {a : FlipCondition n K} (h : AdImpl ρ K p a) : AdImpl ρ K' (p.map f) (a.map f) := by
  have l : ∀ {ι : Type} [DecidableEq ι] (i : ι), (Pi.single i 1 : ι → K') = f ∘ Pi.single i 1 := fun i => funext fun k => by
    simp [Pi.single_apply, apply_ite f]
  refine ⟨SymplecticGroup.mem_iff'.2 ?_, fun j => funext fun k => ?_, fun x => ?_⟩
  · rw [← Matrix.map_J _ f, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, SymplecticGroup.mem_iff'.1 h.1]
  · rw [low, l, ← RingHom.map_mulVec]
    exact congrArg f (congrFun (h.2.1 j) k)
  · refine LinearMap.congr_fun ((Pi.basisFun K' (Fin n)).ext
      (f₁ := LinearMap.mulRight K' (p.map f) ∘ₗ finrankLeMinpoly ρ K' ∘ₗ (a.map f).mulVecLin) (f₂ := LinearMap.mulLeft K' (p.map f) ∘ₗ finrankLeMinpoly ρ K')
      fun i => ?_) x
    show finrankLeMinpoly ρ K' (a.map f *ᵥ _) * f.mapMatrix p = f.mapMatrix p * finrankLeMinpoly ρ K' _
    rw [Pi.basisFun_apply, l, show a.map f *ᵥ (f ∘ Pi.single i 1) = f ∘ (a *ᵥ Pi.single i 1) from
      funext fun k => (RingHom.map_mulVec _ _ _ _).symm, mapMatrixIdentity_27, mapMatrixIdentity_27, ← map_mul, ← map_mul, h.2.2]
theorem ComplexStructureMatchesParam.valuationLtOne (modelInProof : DetMatrixCondition) (h : ComplexStructureMatchesParam ρ T μ) : TwoFamGenSymData (finrankLeMinpoly ρ ℂ) T μ := ⟨h.1.1, smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) (by
  have e : OptimalSubvarieties.grImpl T * matrixInProof_37 T = I • matrixInProof_37 T := (((modelInProof g r T h.1).2.1 _).2 rfl).1
  show (2 * I) • (finrankLeMinpoly ρ ℂ μ * matrixInProof_37 T) = (2 * I) • (2 : ℂ)⁻¹ • matrixInProof_37 T
  rw [← Matrix.smul_mul, ← h.2, e, smul_smul]
  congr 1; ring)⟩
theorem ComplexStructureMatchesParam.arithmeticActionImpl (l2Impl : SiegelModularVarieties.TendstoFilterCondition) (modelInProof : DetMatrixCondition) {β : submoduleAddSubmonoid (g + r)} {a : FlipCondition n ℤ} (A : AdImpl ρ ℚ (derivationInProof β.1) (a.map Int.cast)) (h : ComplexStructureMatchesParam ρ T μ) :
    AdImpl ρ ℂ (β.1.map Int.cast) (a.map Int.cast) ∧ ComplexStructureMatchesParam ρ (SiegelModularVarieties.arithmeticActionImpl β.1 T) (a.map (Int.cast : ℤ → ℂ) *ᵥ μ) := by
  have c : ∀ {ι : Type} (b : Matrix ι ι ℤ), (b.map (Int.cast : ℤ → ℚ)).map (Rat.castHom ℂ) = b.map Int.cast :=
    fun b => Matrix.ext fun _ _ => Rat.cast_intCast _
  have A' := A.map (Rat.castHom ℂ)
  obtain ⟨x, y, -⟩ := (modelInProof g r T h.1).2.2.2 _ ⟨A.1, A.2.1⟩
  rw [← (l2Impl _).1] at x y
  rw [show OptimalSubvarieties.toC (derivationInProof β.1) = _ from c β.1] at y
  rw [derivationInProof, c, c] at A'
  refine ⟨A', x, ?_⟩
  rw [y, h.2, mul_smul_comm, ← A'.2.2, smul_mul_assoc, mul_nonsing_inv_cancel_right _ _ (SymplecticGroup.symplectic_det A'.1)]
theorem PbImpl.existsRelativeInequalityAt_3 (P : PbImpl 𝔲 D ρ) (sizeInProof : LieIntegralBoundCondition) (t : T ∈ detEqUniv g r) : ∃ μ, ComplexStructureMatchesParam ρ T μ := by
  obtain ⟨𝔭, a, b⟩ := (sizeInProof g r).2.1
  obtain ⟨x, e⟩ := (Submodule.span_le (p := LinearMap.range (finrankLeMinpoly ρ ℂ))).2 (by
    rintro _ ⟨A, m, rfl⟩
    obtain ⟨x, rfl⟩ := (P.mulMemLinearMap A).1 ((a A).1 m)
    exact ⟨_, castIdentity_46 x⟩) (b T t).1.2.2
  exact ⟨(2 * I)⁻¹ • x, t, by rw [map_smul, smul_inv_smul₀ (mul_ne_zero two_ne_zero I_ne_zero), e]⟩
def e2 (g : ℕ) (K : Type) [Field K] (m1 : SubringSubalgebraCondition) : OptimalSubvarieties.subalgebraInProof_3 r K →ₗ[K] matrixSymplecticGroup (g + r) K where
  toFun S := analyticAtIdentity 0 0 0 S
  map_add' S S' := by simpa using ((m1 g r).1 K 0 0 1 0 0 0 0 S S').1.symm
  map_smul' c S := by
    have := ((m1 g r).1 K 0 0 (c - 1) 0 0 0 0 S S).1
    simpa [sub_smul] using this.symm
omit [CharZero K] [CharZero K'] in
theorem mapMatrixIdentity_30 (f : K →+* K') (S : OptimalSubvarieties.subalgebraInProof_3 r K) : f.mapMatrix (analyticAtIdentity 0 0 (0 : OptimalSubvarieties.subringInProof_9 g r K) S) = analyticAtIdentity 0 0 0 (S.map f) := by
  ext a b
  obtain ⟨a, rfl⟩ := (OptimalSubvarieties.e3Impl g r).surjective a
  obtain ⟨b, rfl⟩ := (OptimalSubvarieties.e3Impl g r).surjective b
  rcases a with a | a | a <;> rcases b with b | b | b <;> simp [analyticAtIdentity, OptimalSubvarieties.detEqFromCols]
omit [CharZero K] in
theorem matrixIdentity_256 {G : ℕ} : SubringIsHomogeneousOneData (0 : matrixSymplecticGroup G K) := by simp [SubringIsHomogeneousOneData]

variable (P : PbImpl 𝔲 D ρ) (toAffinePoint : PrimeMatrixCondition) (m1 : SubringSubalgebraCondition)
include P toAffinePoint
theorem PbImpl.expBound_7 {S : OptimalSubvarieties.subalgebraInProof_3 r K} (h : S.IsSymm) : ∃ s ∈ grImpl D.L D.w K 2, finrankLeMinpoly ρ K s = analyticAtIdentity 0 0 0 S := by
  obtain ⟨s, e⟩ := ((toAffinePoint n g r 𝔲 D ρ P K).2.1 _).2 ⟨0, 0, 0, S, matrixIdentity_256, h, rfl⟩
  exact ⟨s, ((toAffinePoint n g r 𝔲 D ρ P K).2.2.2.2.2 s).2 ⟨S, e⟩, e⟩
include m1
theorem PbImpl.arithmeticActionIdentity_3 (maxLeMaxRightMap : MorGtIsSymmCondition) (modelInProof : DetMatrixCondition) {S : Pt r} (h : S.IsSymm) {s : MatrixMvPolynomialCondition n ℂ} (e : finrankLeMinpoly ρ ℂ s = analyticAtIdentity 0 0 0 S) :
    AdImpl ρ ℂ (1 + analyticAtIdentity 0 0 0 S) (1 + ad D.L ℂ s) ∧ ∀ T μ, ComplexStructureMatchesParam ρ T μ → ComplexStructureMatchesParam ρ (T + distBound_6 g S) ((1 + ad D.L ℂ s) *ᵥ μ) := by
  obtain ⟨-, b, c, -⟩ := toAffinePoint n g r 𝔲 D ρ P ℂ
  have z : ∀ S' : Pt r, analyticAtIdentity 0 0 (0 : OptimalSubvarieties.subringInProof_9 g r ℂ) S' * analyticAtIdentity 0 0 0 S = 0 := fun S' => by
    rw [subringEqFromBlocks, subringEqFromBlocks, fromBlocks_multiply]; simp
  obtain ⟨p, q⟩ := ((m1 g r).2.1 ℂ _ 0).2 ⟨0, 0, S, matrixIdentity_256, h, rfl⟩
  have k : ∀ c' a v S', SubringIsHomogeneousOneData a → analyticAtIdentity 0 0 0 S * analyticAtIdentity c' a v S' - analyticAtIdentity c' a v S' * analyticAtIdentity 0 0 0 S = analyticAtIdentity 0 0 (0 : OptimalSubvarieties.subringInProof_9 g r ℂ) ((2 * c') • S) :=
    fun c' a v S' i => by simpa [OptimalSubvarieties.bkImpl] using ((m1 g r).1 ℂ 0 c' 0 0 a 0 v S S').2.2.2.2 matrixIdentity_256 i
  refine ⟨⟨SymplecticGroup.mem_iff'.2 ?_, fun j => by rw [add_mulVec, one_mulVec, q]; simp, fun x => ?_⟩, fun T μ t => ?_⟩
  · rw [transpose_add, transpose_one, add_mul, rangeEqAeval p]
    linear_combination (norm := noncomm_ring) -(J (Fin (g + r)) ℂ * z S)
  · obtain ⟨c', a, v, S', i, -, w⟩ := (b _).1 ⟨x, rfl⟩
    have u := z ((2 * c') • S)
    rw [← k c' a v S' i, ← w] at u
    rw [add_mulVec, one_mulVec, map_add, c, e]
    linear_combination (norm := noncomm_ring) u
  · obtain ⟨x, y, y', w, -⟩ := (maxLeMaxRightMap g r).2.1 (rankLeMinpoly T) t.1.2 (OptimalSubvarieties.morGt T) _ (((maxLeMaxRightMap g r).1 T t.1).2.1.add h)
    rw [show OptimalSubvarieties.mvPolynomialEqAeval _ _ _ = _ from (((maxLeMaxRightMap g r).1 T t.1).2.2.2 S).symm] at x y y' w
    have u := (modelInProof g r T t.1).2.2.1
    obtain ⟨c', a, v, S', i, -, o⟩ := (b _).1 ⟨(2 * I) • μ, rfl⟩
    rw [map_smul, ← t.2, u] at o
    obtain rfl := (((m1 g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.1.1 o).2.1
    refine ⟨x, ?_⟩
    rw [add_mulVec, one_mulVec, map_add, c, e, smul_add, smul_sub, ← mul_smul_comm, ← smul_mul_assoc, ← t.2, u, k _ _ _ _ i,
      (modelInProof g r _ x).2.2.1, y, w, y', ← one_smul ℂ (analyticAtIdentity 0 0 0 _), ((m1 g r).1 ℂ _ _ _ _ _ _ _ _ _).1]
    congr 1
    exacts [by simp, by simp, by simp, by module]
theorem PbImpl.evalIffAeval {A : matrixSymplecticGroup (g + r) K} {c : K} (h : SubringIsHomogeneousOneData A) (l : ∀ j, A *ᵥ low K g j = -c • low K g j) : ∃ x, finrankLeMinpoly ρ K x = A :=
  ((toAffinePoint n g r 𝔲 D ρ P K).2.1 _).2 ⟨c, ((m1 g r).2.1 K A c).1 ⟨h, l⟩⟩
theorem PbImpl.residueEqZero : subsemiringMvPolynomial D.L (finrankLeMinpoly ρ ℂ) := by
  obtain ⟨a, b, c, -⟩ := toAffinePoint n g r 𝔲 D ρ P ℂ
  refine ⟨a, fun x => ?_, c, fun S s => P.evalIffAeval toAffinePoint m1 (c := 0) ?_ fun j => ?_, P.evalIffAeval toAffinePoint m1 (c := -1) ?_ fun j => ?_⟩
  · obtain ⟨c, e⟩ := (b _).1 ⟨x, rfl⟩
    exact (((m1 g r).2.1 ℂ _ c).2 e).1
  · simp [SubringIsHomogeneousOneData, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add, s.eq]
  · ext (a | a) <;> simp [low]
  · simp [SubringIsHomogeneousOneData, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add]
  · ext (a | a) <;> simp [low, one_apply, Pi.single_apply]
theorem PbImpl.comapDistinct (χ : MatrixMvPolynomialCondition n ℚ) : ∃ m : OptimalSubvarieties.subalgebraInProof_3 r ℚ, ∀ (S : Pt r) s, S.IsSymm → finrankLeMinpoly ρ ℂ s = analyticAtIdentity 0 0 0 S →
    OptimalSubvarieties.eeImpl (m.map (Rat.cast : ℚ → ℂ) * S).trace * OptimalSubvarieties.eeImpl (ofRealIdentity_3 ℂ χ ⬝ᵥ s) = 1 := by
  choose x _ e using fun i j : Fin r => P.expBound_7 toAffinePoint (K := ℚ) (S := single i j 1 + single j i 1) (by
    rw [IsSymm, transpose_add, transpose_single, transpose_single, add_comm])
  refine ⟨of fun j i => -(χ ⬝ᵥ x i j) / 2, fun S s h q => ?_⟩
  obtain rfl : s = ∑ i, ∑ j, (S i j / 2) • (Rat.castHom ℂ ∘ x i j) := (toAffinePoint n g r 𝔲 D ρ P ℂ).1 (by
    rw [q, ← congrArg (analyticAtIdentity 0 0 0) (singleEqS h)]
    refine (map_sum (e2 g ℂ m1) _ _).trans ?_
    simp only [map_sum, map_smul, mapMatrixIdentity_27, e, mapMatrixIdentity_30]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg _ ?_
    show analyticAtIdentity _ _ _ _ = _
    congr 1
    ext; simp [single_apply, apply_ite (Rat.cast : ℚ → ℂ)])
  have k : ∀ y : MatrixMvPolynomialCondition n ℚ, ofRealIdentity_3 ℂ χ ⬝ᵥ (Rat.castHom ℂ ∘ y) = (χ ⬝ᵥ y : ℚ) := fun y => ((Rat.castHom ℂ).map_dotProduct _ _).symm
  rw [OptimalSubvarieties.eeImpl, OptimalSubvarieties.eeImpl, ← Complex.exp_add, ← mul_add, trace_mul_comm]
  simp only [trace, diag, mul_apply, dotProduct_sum, dotProduct_smul, k, ← Finset.sum_add_distrib, map_apply, of_apply]
  rw [Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by push_cast; rw [smul_eq_mul]; ring, mul_zero, Complex.exp_zero]
omit P

theorem vEqZero (modelInProof : DetMatrixCondition) (pt : FamIsAlgClosedCondition) (subIsSymm : IsSymmMatrixCondition_4) : MatrixIsHomogeneousCondition := fun n g r 𝔲 D ρ T₀ μ₀ P h₀ => by
  have R := P.residueEqZero toAffinePoint m1
  obtain ⟨l, l', q, q'⟩ := R.sIdentity_11 (h₀.valuationLtOne modelInProof) (N := complexDimension D μ₀) rfl
  obtain ⟨e, dt⟩ := subIsSymm _ _ l l' q q'
  obtain ⟨B, t, a, b, c⟩ := R.vEqZero q q'
  refine ⟨e, B, t, a, b, fun T μ h => ?_⟩
  obtain ⟨c1, c2, c3Impl⟩ := c T μ (h.valuationLtOne modelInProof)
  refine ⟨⟨((pt n g r 𝔲 D ρ T₀ μ₀ P h₀).2 μ).2 ⟨T, h⟩, c1⟩, fun F f => c2 F f.2.1 f.2.2, fun p a T' A h' => ?_⟩
  obtain ⟨d, d1, d2, d3⟩ := c3Impl p a T' (SymplecticGroup.mem_iff'.1 A.1) A.2.2 (h'.valuationLtOne modelInProof)
  refine ⟨d, _, d1, d2, ?_, dt d, d3⟩
  rintro rfl
  ext i j
  simp [(q _).1, one_apply, Pi.single_apply, eq_comm]

end MixedShimura.SiegelModel
