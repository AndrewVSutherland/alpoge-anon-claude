import P.MixedShimuraVarieties.LieAlgebraLifts.Nonnegative2

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.subringConditionYPairCondition
open Matrix Complex SiegelModularVarieties Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem addIdentity_33 {R : Type} [Field R] (c c' : R) (a a' : matrixSymplecticGroup g R) (v v' : subringInProof_9 g r R) (S S' : OptimalSubvarieties.subalgebraInProof_3 r R) :
    analyticAtIdentity c a v S + analyticAtIdentity c' a' v' S' = analyticAtIdentity (c + c') (a + a') (v + v') (S + S') :=
  (map_add (subringSubalgebra_2 g r R) (c, a, v, S) (c', a', v', S')).symm

theorem fromRowsEq_2 {R : Type} [Field R] {c : R} {a a' : matrixSymplecticGroup g R} {v v' : subringInProof_9 g r R} {S S' : OptimalSubvarieties.subalgebraInProof_3 r R} (h1 : a = a')
    (h2 : v = v') (h3 : S = S') : analyticAtIdentity c a v S = analyticAtIdentity c a' v' S' := by rw [h1, h2, h3]

theorem submatrixIdentity_32 (A : Matrix (Fin (g + r)) (Fin (g + r)) ℝ) (h : A.IsSymm) : aevalEqZero_2 A =
    analyticAtIdentity 0 (aevalEqZero_2 (A.submatrix (Fin.castAdd r) (Fin.castAdd r))) (fromRows (A.submatrix (Fin.castAdd r) (Fin.natAdd g)) 0)
      (A.submatrix (Fin.natAdd g) (Fin.natAdd g)) := by
  refine aEqB_43 fun x y => ?_
  rw [fromBlocksIdentity_17, transpose_fromRows, J, fromCols_mul_fromBlocks]
  rcases x with (x | x) | x | x <;> rcases y with (y | y) | y | y <;> simp [aevalEqZero_2, e3Impl, h.apply]

theorem fromRowsEqToRows (v : subringInProof_9 g r ℝ) (p : Matrix (Fin g) (Fin r) ℝ) :
    bkImpl v (fromRows p 0) = -(pᵀ * v.toRows₂ + v.toRows₂ᵀ * p) := by
  conv_lhs => rw [← fromRows_toRows v]
  simp only [bkImpl, transpose_fromRows, J, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp
  abel

def finValuation (X Z : Matrix (Fin g) (Fin g) ℝ) : matrixSymplecticGroup g ℝ := fromBlocks (X * Z) (-(X * Z * X)) Z (-(Z * X))
def polynomialMvPolynomial_6 (j : matrixSymplecticGroup g ℝ) (v : subringInProof_9 g r ℝ) : matrixSymplecticGroup (g + r) ℝ := analyticAtIdentity 0 j (-(j * v)) (-((2 : ℝ)⁻¹ • bkImpl v (j * v)))

theorem finValuationLeC (g r : ℕ) (B : ℝ) : ∃ C : ℝ, ∀ (X Z : Matrix (Fin g) (Fin g) ℝ) (v : subringInProof_9 g r ℝ), (∀ a b, |X a b| ≤ B) →
    (∀ a b, |Z a b| ≤ B) → (∀ a b, |v a b| ≤ B) → ∀ a b, |polynomialMvPolynomial_6 (finValuation X Z) v a b| ≤ C := by
  have c0 : Continuous fun p : Matrix (Fin g) (Fin g) ℝ × Matrix (Fin g) (Fin g) ℝ × subringInProof_9 g r ℝ => finValuation p.1 p.2.1 :=
    Continuous.matrix_fromBlocks (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have c1 : Continuous fun p : Matrix (Fin g) (Fin g) ℝ × Matrix (Fin g) (Fin g) ℝ × subringInProof_9 g r ℝ =>
      polynomialMvPolynomial_6 (finValuation p.1 p.2.1) p.2.2 := by
    refine (subringSubalgebra_2 g r ℝ).continuous_of_finiteDimensional.comp (f := fun p : Matrix (Fin g) (Fin g) ℝ ×
      Matrix (Fin g) (Fin g) ℝ × subringInProof_9 g r ℝ => ((0 : ℝ), finValuation p.1 p.2.1, -(finValuation p.1 p.2.1 * p.2.2),
        -((2 : ℝ)⁻¹ • bkImpl p.2.2 (finValuation p.1 p.2.1 * p.2.2)))) ?_
    unfold bkImpl
    fun_prop
  have k : ∀ {m n : Type}, IsCompact {A : Matrix m n ℝ | ∀ a b, |A a b| ≤ B} := fun {m n} => by
    have := isCompact_univ_pi fun _ : m => isCompact_univ_pi fun _ : n => isCompact_Icc (a := -B) (b := B)
    have e : {A : Matrix m n ℝ | ∀ a b, |A a b| ≤ B} =
        (Set.univ.pi fun _ : m => Set.univ.pi fun _ : n => Set.Icc (-B) B : Set (m → n → ℝ)) :=
      Set.ext fun A => ⟨fun h a _ b _ => abs_le.1 (h a b), fun h a b => abs_le.2 (h a trivial b trivial)⟩
    rw [e]
    exact this
  obtain ⟨C, hC⟩ := (k.prod (k.prod k)).bddAbove_image
    (f := fun p => ∑ q : idealMvPowerSeries_2 (g + r) × idealMvPowerSeries_2 (g + r), |polynomialMvPolynomial_6 (finValuation p.1 p.2.1) p.2.2 q.1 q.2|)
    (continuous_finsetSum _ fun q _ => (c1.matrix_elem q.1 q.2).abs).continuousOn
  exact ⟨C, fun X Z v h1 h2 h3 a b => (Finset.single_le_sum (f := fun q : idealMvPowerSeries_2 (g + r) × idealMvPowerSeries_2 (g + r) =>
    |polynomialMvPolynomial_6 (finValuation X Z) v q.1 q.2|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (a, b))).trans
      (hC ⟨(X, Z, v), ⟨h1, h2, h3⟩, rfl⟩)⟩

theorem morGtEqFinValuation {T : Pt (g + r)} (h : T ∈ detEqUniv g r) :
    analyticAtIdentity 0 (ofRealIdentity (rankLeMinpoly T)) (-(ofRealIdentity (rankLeMinpoly T) * morGt T)) (-(ssImpl T).map im - (2 : ℝ)⁻¹ • bkImpl (morGt T) (ofRealIdentity (rankLeMinpoly T) * morGt T)) +
      aevalEqZero_2 (T.map im) = polynomialMvPolynomial_6 (finValuation ((rankLeMinpoly T).map re) ((rankLeMinpoly T).map im)⁻¹) (morGt T) := by
  have e1 : finValuation ((rankLeMinpoly T).map re) ((rankLeMinpoly T).map im)⁻¹ = ofRealIdentity (rankLeMinpoly T) + aevalEqZero_2 ((rankLeMinpoly T).map im) := by
    simp [finValuation, ofRealIdentity, aevalEqZero_2, fromBlocks_add]
  have e2 : aevalEqZero_2 ((rankLeMinpoly T).map im) * morGt T = -fromRows ((zzImpl T).map im) 0 := by
    rw [aevalEqZero_2, morGt, fromBlocks_mul_fromRows, fromRows_neg]
    simp [mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 (show ((rankLeMinpoly T).map im).PosDef from h.2.2).isUnit)]
  rw [submatrixIdentity_32 _ (h.1.map _), e1, polynomialMvPolynomial_6, Matrix.add_mul, e2, addIdentity_33, add_zero]
  refine fromRowsEq_2 rfl ?_ ?_
  · show _ + fromRows ((zzImpl T).map im) 0 = -(_ + -_)
    abel
  · have e3Impl : bkImpl (morGt T) (ofRealIdentity (rankLeMinpoly T) * morGt T + -fromRows ((zzImpl T).map im) 0) =
        bkImpl (morGt T) (ofRealIdentity (rankLeMinpoly T) * morGt T) - bkImpl (morGt T) (fromRows ((zzImpl T).map im) 0) := by
      rw [← sub_eq_add_neg]
      exact map_sub (subringSubalgebra g r ℝ (morGt T)) _ _
    show _ - _ + _ = -((2 : ℝ)⁻¹ • bkImpl _ _)
    rw [e3Impl, fromRowsEqToRows]
    ext i j
    simp [ssImpl, matrixInProof_12, Matrix.mul_apply]
    ring

theorem matrixIdentity_452 (p q : subringInProof_9 g r ℝ) : matrixInProof_12 (bkImpl p q) = bkImpl (matrixInProof_12 p) (matrixInProof_12 q) := by
  have hJImpl : matrixInProof_12 (J (Fin g) ℝ) = J (Fin g) ℂ := castInProof_5 ofRealHom
  have hs : ∀ A B : OptimalSubvarieties.subalgebraInProof_3 r ℝ, matrixInProof_12 (A - B) = matrixInProof_12 A - matrixInProof_12 B := fun A B => by ext; simp [matrixInProof_12]
  simp only [bkImpl, hs, matrixIdentity_25, hJImpl]
  rfl

theorem isOpenMemTarget (l1 : coefficientNormImpl) (m1 : SubringSubalgebraCondition) (modelInProof : DetMatrixCondition) (𝔥 : Lie (g + r)) {T : Pt (g + r)} (h : OptimalSubvarieties.IntegralIdentityLogCondition 𝔥 T) :
    matrixInProof_12 (analyticAtIdentity 0 (ofRealIdentity (rankLeMinpoly T)) (-(ofRealIdentity (rankLeMinpoly T) * morGt T))
      (-(ssImpl T).map im - (2 : ℝ)⁻¹ • bkImpl (morGt T) (ofRealIdentity (rankLeMinpoly T) * morGt T))) ∈ OptimalSubvarieties.integralBound 𝔥 := by
  obtain ⟨a1, hp, a3⟩ := h
  have sp : matrixInProof_12 (ofRealIdentity (rankLeMinpoly T)) ∈ submoduleInProof_339 g := mapMatrixIdentity_5 ofRealHom ((l1 g).1 (rankLeMinpoly T) a1.2).2.1
  rw [(modelInProof g r T a1).2.2.1] at a3
  have evalIdentity : subringSubalgebra g r ℂ (matrixInProof_12 (morGt T)) (matrixInProof_12 (ofRealIdentity (rankLeMinpoly T) * morGt T)) = matrixInProof_12 (bkImpl (morGt T) (ofRealIdentity (rankLeMinpoly T) * morGt T)) :=
    (matrixIdentity_452 _ _).symm
  have argInProof := matrixIdentity_25 (ofRealIdentity (rankLeMinpoly T)) (morGt T)
  generalize ofRealIdentity (rankLeMinpoly T) * morGt T = w at *
  generalize bkImpl (morGt T) w = β at *
  have ackBound_2 : subringSubalgebra_2 g r ℂ (I, matrixInProof_12 (ofRealIdentity (rankLeMinpoly T)), I • matrixInProof_12 (morGt T) - matrixInProof_12 w, (2 * I) • ssImpl T - (2 : ℂ)⁻¹ • matrixInProof_12 β) ∈ OptimalSubvarieties.integralBound 𝔥 := a3
  have hcj : ∀ c a b S, cjImpl (subringSubalgebra_2 g r ℂ (c, a, b, S)) = subringSubalgebra_2 g r ℂ (starRingEnd ℂ c, cjImpl a, cjImpl b, cjImpl S) :=
    (basicInProof m1 𝔥 hp).conj
  have hbrImpl : ∀ c a b S c' a' b' S', a ∈ submoduleInProof_339 g → a' ∈ submoduleInProof_339 g → ad (subringSubalgebra_2 g r ℂ (c, a, b, S)) (subringSubalgebra_2 g r ℂ (c', a', b', S')) =
      subringSubalgebra_2 g r ℂ (0, ad a a', a * b' - a' * b + c' • b - c • b', subringSubalgebra g r ℂ b b' + (2 * c') • S - (2 * c) • S') :=
    (basicInProof m1 𝔥 hp).colIdentity
  have a4Impl : cjImpl _ ∈ OptimalSubvarieties.integralBound 𝔥 := integralBoundLeGrpOver 𝔥 ackBound_2
  rw [hcj] at a4Impl
  have R : subringSubalgebra_2 g r ℂ (0, matrixInProof_12 (ofRealIdentity (rankLeMinpoly T)), -matrixInProof_12 w, -(2 : ℂ) • matrixInProof_12 ((ssImpl T).map im) - (2 : ℂ)⁻¹ • matrixInProof_12 β) ∈ OptimalSubvarieties.integralBound 𝔥 := by
    convert (OptimalSubvarieties.integralBound 𝔥).smul_mem (2 : ℂ)⁻¹ (add_mem ackBound_2 a4Impl) using 1
    rw [← map_add, ← map_smul]
    refine congrArg _ (Prod.ext (by simp) (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> ext <;>
      apply Complex.ext <;> simp [matrixInProof_12, cjImpl] <;> ring
  have W : subringSubalgebra_2 g r ℂ (1, 0, matrixInProof_12 (morGt T), ssImpl T + cjImpl (ssImpl T)) ∈ OptimalSubvarieties.integralBound 𝔥 := by
    convert (OptimalSubvarieties.integralBound 𝔥).smul_mem (-(2⁻¹ * I)) (sub_mem ackBound_2 a4Impl) using 1
    rw [← map_sub, ← map_smul]
    refine congrArg _ (Prod.ext (by apply Complex.ext <;> simp; norm_num) (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> ext <;>
      apply Complex.ext <;> simp [matrixInProof_12, cjImpl] <;> ring
  have U := valueEqZero_49 𝔥 _ W _ R
  rw [hbrImpl _ _ _ _ _ _ _ _ (zero_mem _) sp, map_neg, evalIdentity, ← argInProof] at U
  convert add_mem R ((OptimalSubvarieties.integralBound 𝔥).smul_mem (4 : ℂ)⁻¹ U) using 1
  rw [← map_smul, ← map_add]
  refine (mulIdentitySurjectiveEq ofRealHom _ _ _ _).trans ?_
  show subringSubalgebra_2 g r ℂ (ofRealHom 0, matrixInProof_12 (ofRealIdentity (rankLeMinpoly T)), matrixInProof_12 (-w), matrixInProof_12 (-(ssImpl T).map im - (2 : ℝ)⁻¹ • β)) = _
  refine congrArg _ (Prod.ext (by simp) (Prod.ext (by simp [cardIdentityIdentity_4]) (Prod.ext ?_ ?_)))
  · ext
    simp [matrixInProof_12]
  · ext
    simp [matrixInProof_12]
    ring

theorem submoduleInProof_140 (l1 : coefficientNormImpl) (expLeNorm : SubmoduleFinrankCondition) (dimInProof_5 : LieSubmoduleSubmoduleCondition_3) (m1 : SubringSubalgebraCondition) (modelInProof : DetMatrixCondition) (modelInProof_5 : LieSubmoduleSubmoduleCondition_4) : DifferentiableDimCondition := by
  refine fun g r => ⟨fun 𝔥 T₀ h₀ => ⟨integralBoundIff_9 l1 expLeNorm dimInProof_5 m1 modelInProof modelInProof_5 𝔥 T₀ h₀, fun T Δ h => ?_, ?_, fun Δ => ?_⟩,
    fun c hc => ?_⟩
  · have a := shift _ (valueEqZero_49 𝔥) T Δ h
    have b := shift _ (valueEqZero_49 𝔥) (T + Δ) (-Δ) (by rw [nonnegativeIdentity]; exact neg_mem h)
    rw [add_neg_cancel_right] at b
    exact ⟨a.1.antisymm b.1, a.2.antisymm b.2⟩
  · rw [(matrixIdentity_332 modelInProof h₀.1).2.1, Matrix.smul_mul, matrixEqZero_69, smul_zero]
  · rw [(matrixIdentity_332 modelInProof h₀.1).2.1, Matrix.mul_assoc, (matrixIdentity_332 modelInProof h₀.1).1]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_mul, Matrix.mul_sub, matrixInProof_36, matrixInProof_37, fromCols_mul_fromRows,
      Matrix.one_mul, Matrix.mul_one]
    module
  obtain ⟨C, hC⟩ := finValuationLeC g r (max 1 (1 / (c * c)))
  refine ⟨1 + g * (1 + g) + g + C, fun 𝔥 T hT h => ⟨_, (OptimalSubvarieties.integralBound 𝔥).smul_mem (-I) (isOpenMemTarget l1 m1 modelInProof 𝔥 h), fun i j => ?_⟩⟩
  obtain ⟨-, b2Impl, -, b4Impl, pointSubmoduleLePow⟩ := hT.2.1
  obtain ⟨Z, z1Impl, -, powMemAddSubmonoid⟩ := SiegelModularVarieties.CountImpl.IsAlgebraicSubringCondition.detLeCard_6 ((rankLeMinpoly T).map im) (c * c) (mul_pos hc hc) fun m => le_trans (by
    rw [mul_assoc, Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_right (b2Impl a) (sq_nonneg _)) hc.le) (b4Impl m)
  have k := hC ((rankLeMinpoly T).map re) Z (morGt T) (fun a b => le_max_of_le_left ((pointSubmoduleLePow a b).trans (by norm_num)))
    (fun a b => le_max_of_le_right (powMemAddSubmonoid a b)) (fun a b => le_max_of_le_left (hT.2.2.1 a b)) i j
  rw [← inv_eq_right_inv z1Impl, ← morGtEqFinValuation h.1] at k
  generalize analyticAtIdentity 0 (ofRealIdentity (rankLeMinpoly T)) _ _ = E at k ⊢
  refine (norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ (le_trans (le_of_eq ?_) k))
  · have := (castNonnegMorGt hT).re
    have p : (0 : ℝ) ≤ 1 + g * (1 + g) + g := by positivity
    rcases i with i | i <;> rcases j with j | j <;> simp [matrixInProof_12, this, p]
  · rcases i with i | i <;> rcases j with j | j <;> simp [matrixInProof_12, aevalEqZero_2, add_comm]

end OptimalSubvarieties.subringConditionYPairCondition
