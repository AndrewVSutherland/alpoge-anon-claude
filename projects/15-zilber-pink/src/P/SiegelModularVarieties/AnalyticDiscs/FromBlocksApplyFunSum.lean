import P.SiegelModularVarieties.ProductLieSubalgebras.ToSubmoduleLam
import P.SiegelModularVarieties.AnalyticDiscs.Matrix
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits.ExpLieCondition
open Matrix Complex SiegelModularVarieties Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 sym submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix)
open SiegelModularVarieties.GaloisOrbitLemmas (Bd AnalyticOnNhdBallMapsToKroneckerData BoundCondition InrInlCondition_2 FamImpl SubGenBotBotMemCases Eqv mulAutConj)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open SiegelModularVarieties.GaloisOrbitLemmas.G
section
variable {m n k : Type}
def idealEqFinrank (x : Matrix m n ℚ) : Matrix m n ℂ := x.map (Rat.cast : ℚ → ℂ)
theorem matrixCast_2 (x : Matrix m n ℚ) : matrixInProof_12 (matrixInProof_4 x) = idealEqFinrank x := by ext; simp [matrixInProof_12, matrixInProof_4, idealEqFinrank]
theorem addGt_13 (x y : Matrix m n ℝ) : matrixInProof_12 (x + y) = matrixInProof_12 x + matrixInProof_12 y := by ext; simp [matrixInProof_12]
theorem matrixIdentity_98 (x y : Matrix m n ℝ) : matrixInProof_12 (x - y) = matrixInProof_12 x - matrixInProof_12 y := by ext; simp [matrixInProof_12]
theorem matrixIdentity_155 (a : ℝ) (x : Matrix m n ℝ) : matrixInProof_12 (a • x) = (a : ℂ) • matrixInProof_12 x := by ext; simp [matrixInProof_12]
theorem matrixIdentity_25 [Fintype n] (x : Matrix m n ℝ) (y : Matrix n k ℝ) : matrixInProof_12 (x * y) = matrixInProof_12 x * matrixInProof_12 y :=
  Matrix.map_mul (f := ofRealHom)
theorem addIdentity_227 (x y : Matrix m n ℚ) : idealEqFinrank (x + y) = idealEqFinrank x + idealEqFinrank y := by ext; simp [idealEqFinrank]
theorem subIdentity_18 (x y : Matrix m n ℚ) : idealEqFinrank (x - y) = idealEqFinrank x - idealEqFinrank y := by ext; simp [idealEqFinrank]
theorem matrixSubIdentityEq (a : ℚ) (x : Matrix m n ℚ) : idealEqFinrank (a • x) = (a : ℂ) • idealEqFinrank x := by ext; simp [idealEqFinrank]
theorem castEqMatrix [Fintype n] (x : Matrix m n ℚ) (y : Matrix n k ℚ) : idealEqFinrank (x * y) = idealEqFinrank x * idealEqFinrank y :=
  Matrix.map_mul (f := Rat.castHom ℂ)
theorem matrixIdentity_101 (x y : Matrix m n ℚ) : matrixInProof_4 (x + y) = matrixInProof_4 x + matrixInProof_4 y := by ext; simp [matrixInProof_4]
theorem matrixIdentity_172 (x y : Matrix m n ℚ) : matrixInProof_4 (x - y) = matrixInProof_4 x - matrixInProof_4 y := by ext; simp [matrixInProof_4]
theorem mulIdentity_4 [Fintype n] (x : Matrix m n ℚ) (y : Matrix n k ℚ) : matrixInProof_4 (x * y) = matrixInProof_4 x * matrixInProof_4 y :=
  Matrix.map_mul (f := Rat.castHom ℝ)
theorem submoduleMatrixMembership (K : Type) [Field K] {U : Submodule ℚ (Matrix m n ℚ)} {x} (h : x ∈ U) :
    x.map (Rat.cast : ℚ → K) ∈ submoduleMatrix_6 K U := Submodule.subset_span ⟨x, h, rfl⟩
theorem vMembership_3 {K W : Type} [Field K] [AddCommGroup W] [Module K W] {U : Submodule ℚ (Matrix m n ℚ)}
    (φ : Matrix m n K →ₗ[K] W) (V : Submodule K W) (h : ∀ x ∈ U, φ (x.map (Rat.cast : ℚ → K)) ∈ V) :
    ∀ y ∈ submoduleMatrix_6 K U, φ y ∈ V := fun _ hy =>
  (Submodule.span_le (p := V.comap φ)).2 (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) hy
theorem matrixMemSubmoduleMatrix_4 {U : Submodule ℚ (Matrix m n ℚ)} {y} (h : y ∈ submoduleMatrix_6 ℝ U) : matrixInProof_12 y ∈ submoduleMatrix_6 ℂ U := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, hx, rfl⟩ := hx
    exact (matrixCast_2 x).symm ▸ submoduleMatrixMembership ℂ hx
  | zero => exact (show matrixInProof_12 (0 : Matrix m n ℝ) = 0 by ext; simp [matrixInProof_12]).symm ▸ zero_mem _
  | add _ _ _ _ a b => rw [addGt_13]; exact add_mem a b
  | smul a _ _ b => rw [matrixIdentity_155]; exact Submodule.smul_mem _ _ b
theorem yMemSubmoduleMatrix_2 [Fintype m] [Fintype n] (y : Matrix m n ℂ) : y ∈ submoduleMatrix_6 ℂ (⊤ : Submodule ℚ (Matrix m n ℚ)) := by
  classical
  rw [Matrix.matrix_eq_sum_single y]
  refine sum_mem fun i _ => sum_mem fun j _ => ?_
  have : single i j (y i j) = y i j • (single i j (1 : ℚ)).map (Rat.cast : ℚ → ℂ) := by
    ext a b
    simp only [single, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply]
    split_ifs <;> simp
  rw [this]
  exact Submodule.smul_mem _ _ (submoduleMatrixMembership ℂ trivial)
def matrixInProof_711 [Fintype m] [Fintype n] (l : Matrix m n ℤ) : Matrix m n ℂ →ₗ[ℂ] ℂ where
  toFun := degreeOfEqMinpoly l
  map_add' x y := by simp [degreeOfEqMinpoly, mul_add, Finset.sum_add_distrib]
  map_smul' a x := by simp [degreeOfEqMinpoly, Finset.mul_sum, mul_left_comm]
theorem matrixIdentity_414 [Fintype m] [Fintype n] (l : Matrix m n ℤ) (x : Matrix m n ℚ) : matrixInProof_711 l (idealEqFinrank x) = (degreeOfEqMinpoly l x : ℚ) := by
  change degreeOfEqMinpoly l (idealEqFinrank x) = _
  simp [degreeOfEqMinpoly, idealEqFinrank]
theorem matrixEqZero_65 [Fintype m] [Fintype n] {l : Matrix m n ℤ} {U : Submodule ℚ (Matrix m n ℚ)} (h : ∀ y ∈ U, degreeOfEqMinpoly l y = 0) :
    ∀ y ∈ submoduleMatrix_6 ℂ U, matrixInProof_711 l y = 0 :=
  vMembership_3 (matrixInProof_711 l) ⊥ fun x hx => (matrixIdentity_414 l x).trans (by rw [h x hx, Rat.cast_zero])
def subalgebraInProof (x : Matrix m n ℚ) : Prop := ∀ i j, x i j ∈ (Int.castRingHom ℚ).range
theorem subalgebraInProof.map (z : Matrix m n ℤ) : subalgebraInProof (z.map Int.cast) := fun i j => ⟨z i j, rfl⟩
theorem subalgebraInProof.add {x y : Matrix m n ℚ} (h : subalgebraInProof x) (h' : subalgebraInProof y) : subalgebraInProof (x + y) := fun i j => add_mem (h i j) (h' i j)
theorem subalgebraInProof.intermediateFieldGt {x y : Matrix m n ℚ} (h : subalgebraInProof x) (h' : subalgebraInProof y) : subalgebraInProof (x - y) := fun i j => sub_mem (h i j) (h' i j)
theorem subalgebraInProof.smul {x : Matrix m n ℚ} (h : subalgebraInProof x) (q : ℕ) : subalgebraInProof ((q : ℚ) • x) := fun i j => mul_mem (natCast_mem _ q) (h i j)
theorem subalgebraInProof.mul [Fintype n] {x : Matrix m n ℚ} {y : Matrix n k ℚ} (h : subalgebraInProof x) (h' : subalgebraInProof y) : subalgebraInProof (x * y) :=
  fun i j => sum_mem fun a _ => mul_mem (h i a) (h' a j)
theorem oneLeMatrix [Fintype m] [Fintype n] (l : Matrix m n ℤ) (x : Matrix m n ℚ) (d : ℕ) (hd : 0 < d) (h : subalgebraInProof ((d : ℚ) • x))
    (h0 : degreeOfEqMinpoly l x ≠ 0) : 1 ≤ d * ‖matrixInProof_711 l (idealEqFinrank x)‖ := by
  obtain ⟨z, hz⟩ : (d : ℚ) * degreeOfEqMinpoly l x ∈ (Int.castRingHom ℚ).range := by
    simp only [degreeOfEqMinpoly, Finset.mul_sum]
    exact sum_mem fun i _ => sum_mem fun j _ => by
      rw [mul_left_comm]; exact mul_mem (intCast_mem _ _) (h i j)
  have hz' : (z : ℚ) = d * degreeOfEqMinpoly l x := hz
  have h1 : z ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (Nat.cast_ne_zero.2 hd.ne') h0 (by simpa using hz'.symm)
  have h2 : (z : ℂ) = d * (degreeOfEqMinpoly l x : ℚ) := by exact_mod_cast hz'
  rw [matrixIdentity_414, ← Complex.norm_natCast, ← norm_mul, ← h2, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs h1
variable {X : ℝ} {a b : ℕ}
theorem powLePowRightTwoMul {x : Matrix m n ℂ} (hX : 2 ≤ X) (h : Bd (X ^ a) x) (hab : a ≤ b) : Bd (X ^ b) x :=
  xLePow h (pow_le_pow_right₀ (by linarith) hab)
theorem powBoundInProof_238 (hX : 2 ≤ X) (a : ℕ) : X ^ a + X ^ a ≤ X ^ (a + 1) := by
  rw [← two_mul, pow_succ']; exact mul_le_mul_of_nonneg_right hX (by positivity)
theorem mulGt_23 [Fintype n] {x : Matrix m n ℂ} {y : Matrix n k ℂ} (hX : 2 ≤ X) (hn : (Fintype.card n : ℝ) ≤ X)
    (h : Bd (X ^ a) x) (h' : Bd (X ^ b) y) : Bd (X ^ (a + b + 1)) (x * y) :=
  xLePow (cardInProof_3 h h') (by rw [pow_succ', pow_add]; exact mul_le_mul_of_nonneg_right hn (by positivity))
theorem matrixSumApply_4 {ι : Type} [Fintype ι] {x : ι → Matrix m n ℂ} (hX : 2 ≤ X) (hn : (Fintype.card ι : ℝ) ≤ X)
    (h : ∀ i, Bd (X ^ a) (x i)) : Bd (X ^ (a + 1)) (∑ i, x i) := fun i j => by
  rw [Matrix.sum_apply]
  refine (norm_sum_le_of_le _ fun s _ => h s i j).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, pow_succ']
  exact mul_le_mul_of_nonneg_right hn (by positivity)
theorem matrixLePow_18 [Fintype m] [Fintype n] {l : Matrix m n ℤ} {x : Matrix m n ℂ} {μ : ℝ} (hX : 2 ≤ X) (hμ : 0 ≤ μ)
    (hm : (Fintype.card m : ℝ) ≤ X) (hn : (Fintype.card n : ℝ) ≤ X) (h : Bd X l) (h' : Bd μ x) :
    ‖matrixInProof_711 l x‖ ≤ X ^ 3 * μ := by
  refine (norm_sum_le_of_le (n := fun _ => X * (X * μ)) _ fun i _ =>
    (norm_sum_le_of_le (n := fun _ => X * μ) _ fun j _ => ?_).trans ?_).trans ?_
  · rw [norm_mul, Complex.norm_intCast]
    exact mul_le_mul (h i j) (h' i j) (norm_nonneg _) (by linarith)
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hn (by positivity)
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hm (by positivity)).trans (le_of_eq (by ring))
def SubfieldAlgebraicIndependent (F : Pt (g + r) → Matrix m n ℂ) : Prop := ∀ i j, ContinuousDifferentiableCondition fun T => F T i j
theorem SubfieldAlgebraicIndependent.const (x : Matrix m n ℂ) : SubfieldAlgebraicIndependent fun _ : Pt (g + r) => x := fun _ _ _ _ => differentiable_const _
theorem SubfieldAlgebraicIndependent.sub' (e : m → Fin (g + r)) (e' : n → Fin (g + r)) : SubfieldAlgebraicIndependent fun T : Pt (g + r) => T.submatrix e e' :=
  fun _ _ _ h => h _ _
variable {F F' : Pt (g + r) → Matrix m n ℂ}
theorem SubfieldAlgebraicIndependent.add (h : SubfieldAlgebraicIndependent F) (h' : SubfieldAlgebraicIndependent F') : SubfieldAlgebraicIndependent fun T => F T + F' T := fun i j T hT => (h i j T hT).add (h' i j T hT)
theorem SubfieldAlgebraicIndependent.intermediateFieldGt (h : SubfieldAlgebraicIndependent F) (h' : SubfieldAlgebraicIndependent F') : SubfieldAlgebraicIndependent fun T => F T - F' T := fun i j T hT => (h i j T hT).sub (h' i j T hT)
theorem SubfieldAlgebraicIndependent.smul (h : SubfieldAlgebraicIndependent F) (c : ℂ) : SubfieldAlgebraicIndependent fun T => c • F T := fun i j T hT => (h i j T hT).const_mul c
theorem SubfieldAlgebraicIndependent.algebraicIndependentEqZero (h : SubfieldAlgebraicIndependent F) : SubfieldAlgebraicIndependent fun T => (F T)ᵀ := fun i j => h j i
theorem SubfieldAlgebraicIndependent.mul [Fintype n] {F' : Pt (g + r) → Matrix n k ℂ} (h : SubfieldAlgebraicIndependent F) (h' : SubfieldAlgebraicIndependent F') : SubfieldAlgebraicIndependent fun T => F T * F' T :=
  fun i j T hT => Differentiable.fun_sum fun a _ => (h i a T hT).mul (h' a j T hT)
theorem SubfieldAlgebraicIndependent.mprInProof {ι : Type} [Fintype ι] {F : ι → Pt (g + r) → Matrix m n ℂ} (h : ∀ i, SubfieldAlgebraicIndependent (F i)) :
    SubfieldAlgebraicIndependent fun T => ∑ i, F i T := fun i j T hT => by
  simp only [Matrix.sum_apply]
  exact Differentiable.fun_sum fun a _ => h a i j T hT
theorem SubfieldAlgebraicIndependent.degreeOfEqMinpoly [Fintype m] [Fintype n] (h : SubfieldAlgebraicIndependent F) (l : Matrix m n ℤ) : ContinuousDifferentiableCondition fun T => matrixInProof_711 l (F T) := fun T hT =>
  Differentiable.fun_sum fun i _ => Differentiable.fun_sum fun j _ => (h i j T hT).const_mul _
end

section
variable {R S : Type} [Field R] [Field S]
theorem castInProof_5 (f : R →+* S) : (J (Fin g) R).map f = J (Fin g) S := by
  ext (i | i) (j | j) <;> simp [Matrix.J, Matrix.one_apply, apply_ite f]
theorem matrixMapSubEq (f : R →+* S) (p q : OptimalSubvarieties.subringInProof_9 g r R) : (bkImpl p q).map f = bkImpl (p.map f) (q.map f) := by
  rw [bkImpl, bkImpl, Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, castInProof_5,
    transpose_map, transpose_map]
theorem matrixIdentity_157 (f : R →+* S) (P : Fin r → Fin r → matrixSymplecticGroup g R) (x : OptimalSubvarieties.subringInProof_9 g r R) :
    (matrixInProof_44 P x).map f = matrixInProof_44 (fun j k => (P j k).map f) (x.map f) := by
  ext a b
  simp [matrixInProof_44, Matrix.sum_apply, Matrix.mul_apply, single, apply_ite f]
def subringSubalgebra (R : Type) [Field R] : OptimalSubvarieties.subringInProof_9 g r R →ₗ[R] OptimalSubvarieties.subringInProof_9 g r R →ₗ[R] subalgebraInProof_3 r R := LinearMap.mk₂ R bkImpl
  (fun a b c => by simp only [bkImpl, Matrix.mul_add, transpose_add, Matrix.add_mul]; abel)
  (fun a b c => by simp only [bkImpl, Matrix.mul_smul, transpose_smul, Matrix.smul_mul, smul_sub])
  (fun a b c => by simp only [bkImpl, Matrix.mul_add, transpose_add, Matrix.add_mul]; abel)
  (fun a b c => by simp only [bkImpl, Matrix.mul_smul, transpose_smul, Matrix.smul_mul, smul_sub])
theorem reindexIdentity (p q : OptimalSubvarieties.subringInProof_9 g r R) : bkImpl p q = subringSubalgebra R p q := rfl
theorem valueEqZero_72 (p : OptimalSubvarieties.subringInProof_9 g r R) : subringSubalgebra R p p = 0 := sub_self _
theorem valueEqZero_73 {p q : OptimalSubvarieties.subringInProof_9 g r R} (h : pᵀ * J (Fin g) R * q = 0) : subringSubalgebra R p q = 0 := by
  have := congrArg transpose h
  rw [transpose_mul, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul, Matrix.mul_neg, transpose_zero,
    neg_eq_zero, ← Matrix.mul_assoc] at this
  rw [← reindexIdentity, bkImpl, h, this, sub_zero]
theorem mulIdentity_177 {γ : matrixSymplecticGroup g R} (h : γᵀ * J (Fin g) R * γ = J (Fin g) R) (p q : OptimalSubvarieties.subringInProof_9 g r R) :
    subringSubalgebra R (γ * p) (γ * q) = subringSubalgebra R p q := by
  have e : ∀ p q : OptimalSubvarieties.subringInProof_9 g r R, (γ * p)ᵀ * J (Fin g) R * (γ * q) = pᵀ * J (Fin g) R * q := fun p q => by
    conv_rhs => rw [← h]
    simp only [transpose_mul, Matrix.mul_assoc]
  rw [← reindexIdentity, ← reindexIdentity, bkImpl, bkImpl, e, e]
def subringInProof_161 (P : Fin r → Fin r → matrixSymplecticGroup g R) : OptimalSubvarieties.subringInProof_9 g r R →ₗ[R] OptimalSubvarieties.subringInProof_9 g r R where
  toFun := matrixInProof_44 P
  map_add' x y := by simp only [matrixInProof_44, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' a x := by simp only [matrixInProof_44, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply]
theorem fromRowsEqMul_2 {m n : Type} (a b : Matrix (Fin g) m R) (c d : Matrix (Fin g) n R) :
    (fromRows a b)ᵀ * J (Fin g) R * fromRows c d = bᵀ * c - aᵀ * d := by
  rw [Matrix.mul_assoc, Matrix.J, fromBlocks_mul_fromRows, transpose_fromRows, fromCols_mul_fromRows]
  simp only [Matrix.zero_mul, Matrix.neg_mul, Matrix.one_mul, zero_add, add_zero, Matrix.mul_neg]
  abel
end
theorem matrixMemSubmoduleMatrix_2 {U : Submodule ℚ (OptimalSubvarieties.subringInProof_9 g r ℚ)} {L : Sub r} (h : ∀ v ∈ U, ∀ v' ∈ U, bkImpl v v' ∈ L) {p q}
    (hp : p ∈ submoduleMatrix_6 ℂ U) (hq : q ∈ submoduleMatrix_6 ℂ U) : subringSubalgebra ℂ p q ∈ submoduleMatrix_6 ℂ L := by
  refine vMembership_3 (subringSubalgebra ℂ p) _ (fun y hy => ?_) q hq
  rw [← LinearMap.flip_apply]
  refine vMembership_3 _ _ (fun x hx => ?_) p hp
  have e : idealEqFinrank (bkImpl x y) = bkImpl (idealEqFinrank x) (idealEqFinrank y) := matrixMapSubEq (Rat.castHom ℂ) x y
  have := submoduleMatrixMembership ℂ (h x hx y hy)
  change idealEqFinrank _ ∈ _ at this
  rw [e] at this
  exact this
theorem subalgebraSubringSubalgebra {p q : OptimalSubvarieties.subringInProof_9 g r ℚ} (hp : subalgebraInProof p) (hq : subalgebraInProof q) : subalgebraInProof (subringSubalgebra ℚ p q) := by
  have hJImpl : subalgebraInProof (J (Fin g) ℚ) := by
    rintro (i | i) (j | j) <;> simp only [Matrix.J, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply, neg_mem_iff, zero_mem]
    all_goals split_ifs <;> simp only [zero_mem, one_mem]
  exact ((subalgebraInProof.mul (fun i j => hq j i) hJImpl).mul hp).intermediateFieldGt ((subalgebraInProof.mul (fun i j => hp j i) hJImpl).mul hq)

end OptimalSubvarieties.ThetaGaloisOrbits.ExpLieCondition
