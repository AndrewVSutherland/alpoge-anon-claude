import P.MixedShimuraVarieties.LieAlgebraLifts.VecMulVecToR
import P.PureShimuraVarieties.LieLattices.ScalarColumnImage
import P.PureShimuraVarieties.GaloisActionOnPoints.GrindMatchScalars
import P.SiegelModularVarieties.AnalyticGerms.MatrixMatrixCondition

set_option autoImplicit false
noncomputable section
namespace MixedShimura.N
open Matrix Complex PureShimura PureShimura.AdelicGaloisAction.arithmeticActionSubring
open SiegelModularVarieties (Pt matrixSymplecticGroup pNeEval ofRealIdentity matrixInProof_36 matrixInProof_37 toC)
open SiegelModularVarieties.CountImpl.IsAlgebraicSubringCondition (EEImpl mulEqZero_32 fromBlocksIdentity_18 detLeCard_6)
variable {g : ℕ}

structure ArithmeticSubmoduleMatrixCarrier (D : Dt) (π : Pt g → MatrixMvPolynomialCondition D.n ℝ) (n : Pt g →ₗ[ℂ] MatrixMvPolynomialCondition D.n ℂ) : Prop where
  mem : ∀ τ ∈ pNeEval g, π τ ∈ D.X
  nil : ∀ S, ad D.L ℂ (n S) ^ 3 = 0
  add : ∀ S S', D.e2 (n (S + S')) = D.e2 (n S) * D.e2 (n S')
  tr : ∀ τ ∈ pNeEval g, ∀ τ' ∈ pNeEval g, D.subringInProof_7 (n (τ' - τ)) (π τ) (π τ')
  int : ∀ S : Pt g, S.IsSymm → (∀ i j, S i j ∈ (⊥ : Subring ℂ)) → ∀ i, n S i ∈ (⊥ : Subring ℂ)
  valuationLePow : ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ τ, SiegelModularVarieties.MatrixIsSymmHermiteHermiteData c τ → ‖n τ + (2 * I) • comapIdentity (π τ)‖ ≤ C
  inj : ∀ τ ∈ pNeEval g, ∀ S : Pt g, S.IsSymm → D.pm (π τ) *ᵥ n S = 0 → S = 0

theorem subIffLeExp {c : ℝ} (hc : 0 < c) {τ : Pt g} (h : SiegelModularVarieties.MatrixIsSymmHermiteHermiteData c τ) : SiegelModularVarieties.CountImpl.SubmoduleCondition (c * c) τ := fun m => by
  refine le_trans ?_ (h.2.2.2.1 m)
  rw [mul_assoc, Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (h.2.1 a) (sq_nonneg _)) hc.le

def matrixInProof_12 : Matrix (Fin g) (Fin g) ℝ →+* Pt g := ofRealHom.mapMatrix
theorem matrixIdentity_689 (τ : Pt g) : τ = matrixInProof_12 (τ.map re) + I • matrixInProof_12 (τ.map im) ∧ toC (ofRealIdentity τ) = fromBlocks (matrixInProof_12 (τ.map re) * matrixInProof_12 (τ.map im)⁻¹)
    (-(matrixInProof_12 (τ.map im) + matrixInProof_12 (τ.map re) * matrixInProof_12 (τ.map im)⁻¹ * matrixInProof_12 (τ.map re))) (matrixInProof_12 (τ.map im)⁻¹) (-(matrixInProof_12 (τ.map im)⁻¹ * matrixInProof_12 (τ.map re))) := by
  refine ⟨Matrix.ext fun i j => by simp [matrixInProof_12, mul_comm I], ?_⟩
  simp only [← map_mul, ← map_add, ← map_neg]
  exact fromBlocks_map _ _ _ _ _
theorem toCEqMatrix {τ : Pt g} (h : τ ∈ pNeEval g) : toC (ofRealIdentity τ) * matrixInProof_37 τ = I • matrixInProof_37 τ ∧ matrixInProof_36 τ * toC (ofRealIdentity τ) = -I • matrixInProof_36 τ := by
  have u := (isUnit_iff_isUnit_det _).1 h.2.isUnit
  have a := congrArg matrixInProof_12 (mul_nonsing_inv _ u)
  have b := congrArg matrixInProof_12 (nonsing_inv_mul _ u)
  obtain ⟨e, e'⟩ := matrixIdentity_689 τ
  rw [map_mul, map_one] at a b
  rw [e']
  generalize matrixInProof_12 (τ.map re) = X, matrixInProof_12 (τ.map im) = Y, matrixInProof_12 (τ.map im)⁻¹ = Z at *
  subst e
  have s : ∀ (c : ℂ) (A B : Pt g), c • fromRows A B = fromRows (c • A) (c • B) ∧ c • fromCols A B = fromCols (c • A) (c • B) :=
    fun c A B => ⟨by ext (i | i) j <;> rfl, by ext i (j | j) <;> rfl⟩
  have a' : Y * (Z * X) = X := by rw [← mul_assoc, a, one_mul]
  rw [matrixInProof_36, matrixInProof_37, fromBlocks_mul_fromRows, fromCols_mul_fromBlocks, (s _ _ _).1, (s _ _ _).2]
  refine ⟨congrArg₂ _ ?_ ?_, congrArg₂ _ ?_ ?_⟩ <;>
    simp only [mul_add, add_mul, neg_mul, mul_neg, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, a, b, a', smul_add,
      smul_neg, smul_smul, I_mul_I, neg_smul, one_smul] <;> abel
theorem matrixEqOne_111 (τ : Pt g) : matrixInProof_37 τ * fromCols (0 : Pt g) (1 : Pt g) + fromRows (1 : Pt g) (0 : Pt g) * matrixInProof_36 τ = 1 := by
  rw [matrixInProof_36, matrixInProof_37, fromRows_mul_fromCols, fromRows_mul_fromCols, fromBlocks_add]
  simp
theorem subringIdentityEqExp (τ S : Pt g) : EEImpl S * matrixInProof_37 τ = matrixInProof_37 (τ + S) - matrixInProof_37 τ ∧ matrixInProof_36 τ * EEImpl S = matrixInProof_36 (τ - S) - matrixInProof_36 τ ∧ matrixInProof_36 τ * EEImpl S * matrixInProof_37 τ = S := by
  refine ⟨?_, ?_, ?_⟩
  · rw [fromBlocksIdentity_18, matrixInProof_37, fromBlocks_mul_fromRows]
    ext (i | i) j <;> simp [matrixInProof_37]
  · rw [fromBlocksIdentity_18, matrixInProof_36, fromCols_mul_fromBlocks]
    ext i (j | j) <;> simp [matrixInProof_36]
  · simp [fromBlocksIdentity_18, matrixInProof_36, matrixInProof_37, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
theorem fromBlocksInProof_7 {R : Type} [CommRing R] {S : Matrix (Fin g) (Fin g) R} (h : S.IsSymm) : SiegelModularVarieties.SubringIsHomogeneousOneData (fromBlocks 0 S 0 0) := by
  simp [SiegelModularVarieties.SubringIsHomogeneousOneData, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add, h.eq]

def starIdentity_3 (p : Matrix (Fin g) (Fin g) ℝ × Matrix (Fin g) (Fin g) ℝ) : matrixSymplecticGroup g ℂ :=
  fromBlocks (I • (matrixInProof_12 p.1 * matrixInProof_12 p.2)) (matrixInProof_12 p.1 - I • (matrixInProof_12 p.1 * matrixInProof_12 p.2 * matrixInProof_12 p.1)) (I • matrixInProof_12 p.2) (-I • (matrixInProof_12 p.2 * matrixInProof_12 p.1))
theorem continuousStarIdentity : Continuous (starIdentity_3 (g := g)) := by
  have r : Continuous (matrixInProof_12 (g := g)) := continuous_id.matrix_map continuous_ofReal
  unfold starIdentity_3
  fun_prop

theorem isUnitIffEval {D : Dt} {ρ : MatrixMvPolynomialCondition D.n ℚ →ₗ[ℚ] matrixSymplecticGroup g ℚ} {π : Pt g → MatrixMvPolynomialCondition D.n ℝ} (s : AdelicGaloisAction.InjectiveLinearMapCondition D ρ π) : ∃ n, ArithmeticSubmoduleMatrixCarrier D π n := by
  obtain ⟨b, -, h⟩ := rangeInclusionIdentity s
  have j := h.injectiveRangeInclusion (R := ℂ)
  obtain ⟨l, hl⟩ := (rangeInclusion ℂ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 j)
  replace hl : ∀ x, l (rangeInclusion ℂ b x) = x := LinearMap.congr_fun hl
  obtain ⟨n, E, e0, e1, e2⟩ : ∃ (n : Pt g →ₗ[ℂ] MatrixMvPolynomialCondition D.n ℂ) (E : Pt g →ₗ[ℂ] matrixSymplecticGroup g ℂ), (∀ S, rangeInclusion ℂ b (n S) = E S) ∧
      (∀ S S', E S * E S' = 0) ∧ ∀ S : Pt g, S.IsSymm → E S = EEImpl S := by
    let σ : Pt g →ₗ[ℂ] Pt g := (2 : ℂ)⁻¹ • (LinearMap.id + (transposeLinearEquiv _ _ ℂ ℂ).toLinearMap)
    refine ⟨l ∘ₗ EEImpl ∘ₗ σ, EEImpl ∘ₗ σ, fun S => ?_, fun _ _ => mulEqZero_32 _ _, fun S u => congrArg EEImpl ?_⟩
    · obtain ⟨x, e⟩ := h.rangeInclusionEqA (A := EEImpl (σ S)) (fromBlocksInProof_7 (S := (2 : ℂ)⁻¹ • (S + Sᵀ)) ((isSymm_add_transpose_self S).smul _))
      change rangeInclusion ℂ b (l (EEImpl (σ S))) = EEImpl (σ S)
      rw [← e, hl]
    · change (2 : ℂ)⁻¹ • (S + Sᵀ) = S
      rw [u.eq]
      module
  have e3Impl : ∀ S S' (A : matrixSymplecticGroup g ℂ), E S * (E S' * A) = 0 := fun S S' A => by rw [← mul_assoc, e1, zero_mul]
  have e4 : ∀ S x, rangeInclusion ℂ b (D.e2 (n S) *ᵥ x) = (1 + E S) * rangeInclusion ℂ b x * (1 - E S) := fun S x => by
    simp only [SubmoduleCondition_4.addIdentity_155, map_add, map_smul, h.colIdentity, e0, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, e1, e3Impl, mul_one, one_mul,
      mul_zero]
    module
  have e5 : ∀ τ ∈ pNeEval g, rangeInclusion ℂ b (comapIdentity (π τ)) = (2 : ℂ)⁻¹ • toC (ofRealIdentity τ) := fun τ t => by
    rw [h.ofRealIdentity τ t, show comapIdentity (π τ) = ofRealHom ∘ π τ from rfl, ← rangeInclusionIdentity_2]
    ext p q
    simp [toC]
  refine ⟨n, fun τ t => h.bij.1 t, fun S => normIdentity_5 fun x => j ?_, fun S S' => normIdentity_5 fun x => j ?_, fun τ t τ' t' => ⟨h.bij.1 t',
    N.AddEqOfEqSubTransposePowTheory.vIdentity_15 (j ?_)⟩, fun S u z i => ?_, fun c hc => ?_, fun τ t S u k => ?_⟩
  · simp only [pow_three, ← mulVec_mulVec, h.colIdentity, e0, mul_sub, sub_mul, mul_assoc, e1, e3Impl, mul_zero, zero_mul, zero_mulVec, map_zero,
      sub_self]
  · simp only [← mulVec_mulVec, e4, map_add E, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, e1, e3Impl, mul_one, one_mul, mul_zero]
    abel
  · obtain ⟨a1, a2⟩ := toCEqMatrix t
    obtain ⟨b1Impl, b2Impl⟩ := toCEqMatrix t'
    have c1 : (1 - EEImpl (τ' - τ)) * matrixInProof_37 τ' = matrixInProof_37 τ := by
      rw [sub_eq_add_neg 1, ← map_neg, Matrix.add_mul, (subringIdentityEqExp _ _).1]; simp
    have c2 : (1 + EEImpl (τ' - τ)) * matrixInProof_37 τ = matrixInProof_37 τ' := by rw [Matrix.add_mul, (subringIdentityEqExp _ _).1]; simp
    have c3Impl : matrixInProof_36 τ' * (1 + EEImpl (τ' - τ)) = matrixInProof_36 τ := by rw [Matrix.mul_add, (subringIdentityEqExp _ _).2.1]; simp
    have ofNatCond : matrixInProof_36 τ * (1 - EEImpl (τ' - τ)) = matrixInProof_36 τ' := by
      rw [sub_eq_add_neg 1, ← map_neg, Matrix.mul_add, (subringIdentityEqExp _ _).2.1]; simp
    rw [Dt.ofRealIdentity_2, h.colIdentity, map_smul, map_sub, e4, e5 τ t, e5 τ' t', e2 _ (t'.1.sub t.1), mul_smul_comm, smul_mul_assoc _ (_ * _), ← smul_sub]
    obtain ⟨V, hV⟩ : ∃ V, V = toC (ofRealIdentity τ') - (1 + EEImpl (τ' - τ)) * toC (ofRealIdentity τ) * (1 - EEImpl (τ' - τ)) := ⟨_, rfl⟩
    have d1 : V * matrixInProof_37 τ' = 0 := by
      rw [hV, Matrix.sub_mul, Matrix.mul_assoc, c1, Matrix.mul_assoc, a1, Matrix.mul_smul, c2, b1Impl, sub_self]
    have d2 : matrixInProof_36 τ' * V = 0 := by
      rw [hV, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, c3Impl, a2, Matrix.smul_mul, ofNatCond, b2Impl, sub_self]
    have d3 : toC (ofRealIdentity τ') * V = I • V := by
      rw [← one_mul V, ← matrixEqOne_111 τ', add_mul, Matrix.mul_assoc _ (matrixInProof_36 τ'), d2, Matrix.mul_zero, add_zero, Matrix.mul_assoc,
        ← Matrix.mul_assoc (toC _), b1Impl, Matrix.smul_mul]
    have mulLePow : V * toC (ofRealIdentity τ') = -I • V := by
      rw [← mul_one V, ← matrixEqOne_111 τ', mul_add, ← Matrix.mul_assoc V (matrixInProof_37 τ'), d1, Matrix.zero_mul, zero_add, ← Matrix.mul_assoc V,
        Matrix.mul_assoc _ (matrixInProof_36 τ'), b2Impl, Matrix.mul_smul]
    simp only [← hV, mul_smul_comm, smul_mul_assoc, d3, mulLePow]
    module
  · choose S' hS using fun p q => Subring.mem_bot.1 (z p q)
    obtain ⟨a, e⟩ := h.surjectiveMulVec _ (fromBlocksInProof_7 (S := of S') (IsSymm.ext fun p q => Int.cast_injective (α := ℂ)
      ((hS _ _).trans ((u.apply _ _).trans (hS _ _).symm))))
    refine Subring.mem_bot.2 ⟨a i, congrFun (j (a₁ := Int.castRingHom ℂ ∘ a) ?_) i⟩
    rw [e0, e2 _ u, ← rangeInclusionIdentity_2, e]
    ext (p | p) (q | q) <;> simp [fromBlocksIdentity_18, hS]
  · obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : Fin g → Fin g → ℝ) 1).prod
      (isCompact_closedBall (0 : Fin g → Fin g → ℝ) (1 / (c * c)))).exists_bound_of_continuousOn
      (f := l ∘ starIdentity_3) (l.continuous_of_finiteDimensional.comp continuousStarIdentity).continuousOn
    refine ⟨C, fun τ t => ?_⟩
    obtain ⟨Z, z1Impl, -, powMemAddSubmonoid⟩ := detLeCard_6 (τ.map im) _ (mul_pos hc hc) (subIffLeExp hc t)
    refine le_of_eq_of_le (congrArg _ ?_) (hC (τ.map re, Z) ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2
      fun p => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun q => (t.2.2.2.2 p q).trans (by norm_num)), mem_closedBall_zero_iff.2
        ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun q => powMemAddSubmonoid p q)⟩)
    rw [← hl (_ + _), map_add, map_smul, e0, e2 _ t.1.1, e5 _ t.1, (matrixIdentity_689 τ).2, inv_eq_right_inv z1Impl, fromBlocksIdentity_18, smul_smul,
      fromBlocks_smul, fromBlocks_add, show 2 * I * 2⁻¹ = I by ring, zero_add, zero_add, zero_add]
    change _ = l (starIdentity_3 (τ.map re, Z))
    rw [starIdentity_3]
    congr 2
    · conv_lhs => lhs; rw [(matrixIdentity_689 τ).1]
      module
    · module
  · obtain ⟨a1, a2⟩ := toCEqMatrix t
    have f : ∀ x, matrixInProof_36 τ * rangeInclusion ℂ b (D.ofRealIdentity_2 (π τ) *ᵥ x) * matrixInProof_37 τ = -I • (matrixInProof_36 τ * rangeInclusion ℂ b x * matrixInProof_37 τ) := fun x => by
      rw [Dt.ofRealIdentity_2, h.colIdentity, e5 τ t, Matrix.mul_sub, Matrix.sub_mul, smul_mul_assoc, mul_smul_comm, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.smul_mul, ← Matrix.mul_assoc, a2, ← Matrix.mul_assoc, Matrix.mul_assoc _ (toC _), a1,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul]
      module
    have := congrArg (fun x => matrixInProof_36 τ * rangeInclusion ℂ b x * matrixInProof_37 τ) k
    simp only [Dt.pm, pow_two, smul_mulVec, sub_mulVec, ← mulVec_mulVec, map_smul, map_sub, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sub, Matrix.sub_mul, f, e0, e2 S u, (subringIdentityEqExp τ S).2.2, map_zero, Matrix.mul_zero, Matrix.zero_mul, smul_smul,
      mul_neg, neg_mul, I_mul_I, neg_neg] at this
    rw [← this]
    module
end MixedShimura.N
