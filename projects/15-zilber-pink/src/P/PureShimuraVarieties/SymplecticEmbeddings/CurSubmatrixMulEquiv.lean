import P.PureShimuraVarieties.SymplecticEmbeddings.ToRSubmatrix
import P.PureShimuraVarieties.SymplecticEmbeddings.MulKroneckerMulFromBlocksMultiply

set_option autoImplicit false
noncomputable section
namespace PureShimura.SymplecticEmbeddings
open Matrix Complex SiegelModularVarieties SiegelModularVarieties.ThetaGaloisAction
open scoped Kronecker
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def comapIffValuation_3 {R : Type} (Y : Matrix ι ι R) : Matrix (ι × ι) Unit R := Matrix.of fun p _ => Y p.1 p.2
theorem matrixEqMul_71 {R : Type} [CommRing R] (X Y : Matrix ι ι R) : (X ⊗ₖ (1 : Matrix ι ι R)) * comapIffValuation_3 Y = comapIffValuation_3 (X * Y) := by
  ext ⟨i, j⟩ u; simp [comapIffValuation_3, mul_apply, Fintype.sum_prod_type, one_apply]
omit [DecidableEq ι] in
theorem traceIdentity_66 (X Y : Matrix ι ι ℚ) : ((comapIffValuation_3 Xᵀ)ᵀ * comapIffValuation_3 Y).trace = (X * Y).trace := by
  simp only [trace, diag, comapIffValuation_3, mul_apply, Fintype.sum_prod_type_right, transpose_apply, of_apply, Fintype.sum_unique]
theorem mulIdentity_5 (O : Subring (Matrix ι ι ℤ)) {N : ℕ} (hN : 0 < N) (h : ∀ x, N • x ∈ O) :
    ∃ (n : ℕ) (B : Matrix (ι × ι) (Fin n) ℚ) (B' : Matrix (Fin n) (ι × ι) ℚ), EvalElimCondition B ∧ B * B' = 1 ∧ B' * B = 1 ∧
      (∀ w ∈ O, EvalElimCondition (B' * (idealEqTop w ⊗ₖ (1 : Matrix ι ι ℚ)) * B)) ∧
      (∀ z : Matrix (Fin n) Unit ℚ, EvalElimCondition z → ∃ w ∈ O, B * z = comapIffValuation_3 (idealEqTop w)) ∧ EvalElimCondition (B' * comapIffValuation_3 1) := by
  let cur : (ι × ι → ℤ) →ₗ[ℤ] Matrix ι ι ℤ :=
    { toFun x := Matrix.of fun i j => x (i, j), map_add' _ _ := rfl, map_smul' _ _ := rfl }
  obtain ⟨n, B, C, a, b, m⟩ := weierstrassPIdentity ((AddSubgroup.toIntSubmodule O.toAddSubgroup).comap cur) N fun x => h (cur x)
  replace m : ∀ x, cur x ∈ O ↔ ∃ y, B *ᵥ y = x := m
  have inlInr_2 : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have b' : ((N : ℚ)⁻¹ • idealEqTop C) * idealEqTop B = 1 := by
    rw [Matrix.smul_mul, ← mulMemZmultiples, b, mapApplyMatrixEq_2, matrixEqOne_17, inv_smul_smul₀ inlInr_2]
  have key : ∀ (μ : Type) (X : Matrix (ι × ι) μ ℤ), (∀ j, cur (fun p => X p j) ∈ O) → EvalElimCondition (((N : ℚ)⁻¹ • idealEqTop C) * idealEqTop X) :=
    fun μ X hX => by
      choose y hy using fun j => (m _).1 (hX j)
      have : X = B * (Matrix.of y)ᵀ := by ext p j; exact (congrFun (hy j) p).symm
      rw [this, mulMemZmultiples, ← Matrix.mul_assoc, b', Matrix.one_mul]; exact matrixAddMem _
  refine ⟨n, idealEqTop B, (N : ℚ)⁻¹ • idealEqTop C, matrixAddMem _, ?_, b', fun w hw => ?_, fun z hz => ?_, ?_⟩
  · rw [Matrix.mul_smul, ← mulMemZmultiples, a, mapApplyMatrixEq_2, matrixEqOne_17, inv_smul_smul₀ inlInr_2]
  · have : idealEqTop w ⊗ₖ (1 : Matrix ι ι ℚ) = idealEqTop (w ⊗ₖ (1 : Matrix ι ι ℤ)) := by ext p q; simp [idealEqTop, one_apply]
    rw [this, Matrix.mul_assoc, ← mulMemZmultiples]
    refine key _ _ fun j => ?_
    have e : cur (fun p => ((w ⊗ₖ (1 : Matrix ι ι ℤ)) * B) p j) = w * cur fun         p => B p j := by
      ext r s; exact congrFun (congrFun (matrixEqMul_71 w (cur fun p => B p j)) (r, s))      ()
    rw [e]
    exact O.mul_mem hw ((m _).2 ⟨Pi.single j 1, by ext p; simp⟩)
  · obtain ⟨z, rfl⟩ := hz.ex
    exact ⟨_, (m _).2 ⟨fun i => z i (), rfl⟩, by rw [← mulMemZmultiples]; rfl⟩
  · rw [← matrixEqOne_17]; exact key Unit (comapIffValuation_3 1) fun _ => O.one_mem

theorem matrixEqMul_63 {G : ℕ} (f : idealMvPowerSeries_2 G ≃ ι) {Q : Matrix ι (idealMvPowerSeries_2 G) ℚ} {Q' : Matrix (idealMvPowerSeries_2 G) ι ℚ} (h2 : Q' * Q = 1) {Ω : Matrix ι ι ℚ}
    (mvPowerSeriesPderiv : Ω.submatrix f f = J (Fin G) ℚ) (h : Qᵀ * Ω * Q = J (Fin G) ℚ) :
    ∃ α ∈ symplecticGroup (Fin G) ℚ, ∀ X : Matrix ι ι ℚ, α * X.submatrix f f * α⁻¹ = Q' * X * Q := by
  have a : Q'.submatrix id f * Q.submatrix f id = 1 := by rw [submatrix_mul_equiv, h2]; rfl
  have b : (Q.submatrix f id)ᵀ * J (Fin G) ℚ * Q.submatrix f id = J (Fin G) ℚ := by
    nth_rw 1 [← mvPowerSeriesPderiv]
    rw [transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, h]; rfl
  refine ⟨Q'.submatrix id f, SymplecticGroup.mem_iff'.2 ?_, fun X => ?_⟩
  · nth_rw 1 [← b]
    rw [← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc, mul_eq_one_comm.1 a, transpose_one, one_mul, mul_one]
  · rw [inv_eq_right_inv a, submatrix_mul_equiv, submatrix_mul_equiv]; rfl
end
variable {g : ℕ}
abbrev intermediateFieldAlgebraicClosure (g : ℕ) := idealMvPowerSeries_2 g × NormedAddCommGroupNormedSpace_8
abbrev subgroupInProof_4 (g : ℕ) := Fintype.card (Fin g × intermediateFieldAlgebraicClosure g)
def epImpl (g : ℕ) : Fin (subgroupInProof_4 g) ≃ Fin g × intermediateFieldAlgebraicClosure g := (Fintype.equivFin _).symm

theorem derivationEqSubgroup (O : Subring (matrixSymplecticGroup g ℤ)) {N : ℕ} (hN : 0 < N) (h : ∀ x, N • x ∈ O) :
    ∃ α ∈ symplecticGroup (Fin (subgroupInProof_4 g)) ℚ,
      (∀ w ∈ O, J (Fin g) ℤ * wᵀ * -J (Fin g) ℤ ∈ O → EvalElimCondition (α * matrixIdentity_10 (eeImpl (epImpl g)) ℚ (derivationInProof w) * α⁻¹)) ∧
      (∀ Y, EvalElimCondition (α * matrixIdentity_10 (eeImpl (epImpl g)) ℚ Y * α⁻¹) → ∃ w ∈ O, derivationInProof w = Y) ∧
      ∀ A : matrixSymplecticGroup g ℤ, ∃ A' : matrixSymplecticGroup (subgroupInProof_4 g) ℤ, ∀ Y, (derivationInProof A' * (α * matrixIdentity_10 (eeImpl (epImpl g)) ℚ Y * α⁻¹)).trace = (derivationInProof A * Y).trace := by
  obtain ⟨n, B, B', z, b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow⟩ := mulIdentity_5 O hN h
  have phiInProof : ∀ {μ : Type} (X : Matrix (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) μ ℚ), B * (B' * X) = X := fun X => by
    rw [← Matrix.mul_assoc, b1Impl, Matrix.one_mul]
  obtain ⟨y₀, pointSubmoduleLePow, aclInProof⟩ : ∃ y₀ : Matrix (Fin n) Unit ℚ, EvalElimCondition y₀ ∧ B * y₀ = comapIffValuation_3 (1 : matrixSymplecticGroup g ℚ) := ⟨_, pointSubmoduleLePow, phiInProof _⟩
  have phiInProof_2 : ∀ {μ : Type} (X : Matrix (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) μ ℚ), B'ᵀ * (Bᵀ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, ← transpose_mul, b1Impl, transpose_one, Matrix.one_mul]
  have km : ∀ {μ : Type} (X Y : matrixSymplecticGroup g ℚ) (Z : Matrix (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) μ ℚ), (X ⊗ₖ (1 : matrixSymplecticGroup g ℚ)) * ((Y ⊗ₖ (1 : matrixSymplecticGroup g ℚ)) * Z) =
      ((X * Y) ⊗ₖ (1 : matrixSymplecticGroup g ℚ)) * Z := fun X Y Z => by rw [← Matrix.mul_assoc, ← mul_kronecker_mul, mul_one]
  obtain ⟨G, Q, Q', q1Impl, q2Impl, q3Impl, q4Impl, p, i, zp, existsEqNegOfNatSmul, q5, -⟩ := matrixIdentity_63 (Bᵀ * (J (Fin g) ℚ ⊗ₖ (1 : matrixSymplecticGroup g ℚ)) * B)
    (B' * ((-J (Fin g) ℚ) ⊗ₖ (1 : matrixSymplecticGroup g ℚ)) * B'ᵀ) ((z.algebraicIndependentEqZero.mul ((show EvalElimCondition (J (Fin g) ℚ) by rw [← oneApplyMulEq]; exact matrixAddMem _).kroneckerMapEqTrace matrixInProof_469)).mul z)
    (by
      have : (-J (Fin g) ℚ) ⊗ₖ (1 : matrixSymplecticGroup g ℚ) = -(J (Fin g) ℚ ⊗ₖ (1 : matrixSymplecticGroup g ℚ)) := by ext i j; simp
      rw [transpose_mul, transpose_mul, transpose_transpose, traceEqMul_2, J_transpose, transpose_one, this, Matrix.neg_mul,
        Matrix.mul_neg, Matrix.mul_assoc])
    (by simp only [Matrix.mul_assoc, phiInProof_2, km, neg_mul, J_squared, neg_neg, one_kronecker_one, Matrix.one_mul, b2Impl])
  have r : ∀ (C : Matrix (Fin n) (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) ℚ) (R : Matrix (idealMvPowerSeries_2 G) (Fin n × NormedAddCommGroupNormedSpace_8) ℚ)
      (X : Matrix (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) ℚ),
      R * (C ⊗ₖ (1 : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 ℚ)) * (X ⊗ₖ (1 : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 ℚ)) * ((B ⊗ₖ (1 : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 ℚ)) * Q) =
        R * ((C * X * B) ⊗ₖ (1 : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 ℚ)) * Q := fun C R X => by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc R, Matrix.mul_assoc R, ← mul_kronecker_mul, ← mul_kronecker_mul, mul_one, mul_one]
  obtain rfl : G = subgroupInProof_4 g := by
    have t1 := trace_mul_comm Q Q'
    have t2 := trace_mul_comm B B'
    rw [q1Impl, q2Impl, trace_one, trace_one, Nat.cast_inj] at t1
    rw [b1Impl, b2Impl, trace_one, trace_one, Nat.cast_inj] at t2
    simp only [subgroupInProof_4, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] at t1 t2 ⊢
    rw [← t2] at t1; nlinarith
  have d : ∀ Y : matrixSymplecticGroup g ℚ, ((Y ⊗ₖ (1 : matrixSymplecticGroup g ℚ)) ⊗ₖ (1 : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 ℚ)).submatrix
      ((eeImpl (epImpl g)).trans (Equiv.prodAssoc _ _ _).symm) ((eeImpl (epImpl g)).trans (Equiv.prodAssoc _ _ _).symm) =
        matrixIdentity_10 (eeImpl (epImpl g)) ℚ Y := fun Y => by
    rw [detIdentity_8, ← one_kronecker_one (m := idealMvPowerSeries_2 g) (n := NormedAddCommGroupNormedSpace_8)]; ext a b; exact mul_assoc _ _ _
  obtain ⟨α, a1, a2⟩ := matrixEqMul_63 ((eeImpl (epImpl g)).trans (Equiv.prodAssoc _ _ _).symm) (Q := (B ⊗ₖ (1 : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 ℚ)) * Q)
    (Q' := Q' * (B' ⊗ₖ (1 : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 ℚ))) (by
      have := r B' Q' 1
      rwa [one_kronecker_one, Matrix.mul_one, Matrix.mul_one, b2Impl, one_kronecker_one, Matrix.mul_one, q2Impl] at this)
    ((d _).trans (matrixIdentityIdentity_10 _ _)) (by rw [transpose_mul, traceEqMul_2, transpose_one, r, q3Impl])
  have a3 : ∀ Y, α * matrixIdentity_10 (eeImpl (epImpl g)) ℚ Y * α⁻¹ = Q' * ((B' * (Y ⊗ₖ (1 : matrixSymplecticGroup g ℚ)) * B) ⊗ₖ (1 : Matrix NormedAddCommGroupNormedSpace_8 NormedAddCommGroupNormedSpace_8 ℚ)) * Q :=
    fun Y => by rw [← d, a2, r]
  have a4Impl : ∀ Y : matrixSymplecticGroup g ℚ, B * (p * (α * matrixIdentity_10 (eeImpl (epImpl g)) ℚ Y * α⁻¹) * i * y₀) = comapIffValuation_3 Y := fun Y => by
    rw [a3, q5]; simp only [Matrix.mul_assoc, phiInProof, aclInProof, matrixEqMul_71, mul_one]
  refine ⟨α, a1, fun w w1Impl w2Impl => ?_, fun Y y => ?_, fun A => ?_⟩
  · rw [a3]
    refine q4Impl _ (b3Impl w w1Impl) ?_
    have := (b3Impl _ w2Impl).algebraicIndependentEqZero
    rw [mulMemZmultiples, mulMemZmultiples, matrixMapApplyEq, oneApplyMulEq, show idealEqTop wᵀ = (derivationInProof w)ᵀ from rfl] at this
    simpa only [transpose_mul, traceEqMul_2, transpose_one, transpose_neg, J_transpose, neg_neg, transpose_transpose,
      Matrix.mul_assoc, phiInProof, km] using this
  · obtain ⟨w, w1Impl, w2Impl⟩ := b4Impl _ (((zp.mul y).mul existsEqNegOfNatSmul).mul pointSubmoduleLePow)
    rw [a4Impl] at w2Impl
    exact ⟨w, w1Impl, by ext a b; exact (congrFun (congrFun w2Impl (a, b)) ()).symm⟩
  · have onePointSubfield : EvalElimCondition (comapIffValuation_3 (derivationInProof A)ᵀ)ᵀ := fun _ _ => matrixAddMem A _ _
    obtain ⟨A', e⟩ := ((existsEqNegOfNatSmul.mul pointSubmoduleLePow).mul (onePointSubfield.mul (z.mul zp))).ex
    refine ⟨A', fun Y => ?_⟩
    rw [← traceIdentity_66 (derivationInProof A), ← a4Impl Y, show derivationInProof A' = _ from e, Matrix.mul_assoc (i * _), trace_mul_comm]
    simp only [Matrix.mul_assoc]

end PureShimura.SymplecticEmbeddings
