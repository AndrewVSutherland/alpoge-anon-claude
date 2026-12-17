import P.MixedShimuraVarieties.MixedShimuraData.RelativeInequalityAt
import P.PureShimuraVarieties.HermitianSymmetricDomains.OfRealAmToLinearMap

set_option autoImplicit false
noncomputable section
namespace MixedShimura.SiegelModel.subringInProof_7
open Matrix Complex PureShimura PureShimura.L
open SiegelModularVarieties (matrixSymplecticGroup Pt SubringIsHomogeneousOneData ofRealIdentity pNeEval coefficientNormImpl)
open OptimalSubvarieties (analyticAtIdentity bkImpl mulMembership detEqFromCols e3Impl matrixInProof_12 low detEqUniv ssImpl rankLeMinpoly morGt mvPolynomialEqAeval SubringSubalgebraCondition CharZeroSymplecticGroupCondition MorGtIsSymmCondition DetMatrixCondition subringInProof_9 subalgebraInProof_3)
variable {n g r : ℕ}

section
variable {γ X : matrixSymplecticGroup g ℝ} (h : γ ∈ symplecticGroup (Fin g) ℝ)
include h
theorem i1Impl : γ * γ⁻¹ = 1 := mul_nonsing_inv _ (SymplecticGroup.symplectic_det h)
theorem i2Impl : γ⁻¹ * γ = 1 := nonsing_inv_mul _ (SymplecticGroup.symplectic_det h)
theorem overEqLift {A B : matrixSymplecticGroup g ℝ} (e : A * γ = B * γ) : A = B := by rw [← mul_one A, ← i1Impl h, ← mul_assoc, e, mul_assoc, i1Impl h, mul_one]
theorem mvPolynomialInProof_22 : γᵀ * J (Fin g) ℝ = J (Fin g) ℝ * γ⁻¹ := overEqLift h (by rw [SymplecticGroup.mem_iff'.1 h, mul_assoc, i2Impl h, mul_one])
theorem symInProof : J (Fin g) ℝ * γ = γ⁻¹ᵀ * J (Fin g) ℝ := by
  conv_rhs => rw [← SymplecticGroup.mem_iff'.1 h, ← mul_assoc, ← mul_assoc, ← transpose_mul, i1Impl h, transpose_one, one_mul]
theorem symplecticGroupMembership_19 : γ⁻¹ ∈ symplecticGroup (Fin g) ℝ := SymplecticGroup.mem_iff'.2 (by rw [← symInProof h, mul_assoc, i1Impl h, mul_one])
theorem transposeMulLinearCombination (x : SubringIsHomogeneousOneData X) : SubringIsHomogeneousOneData (γ * X * γ⁻¹) := by
  rw [SubringIsHomogeneousOneData] at x ⊢
  rw [transpose_mul, transpose_mul]
  linear_combination (norm := noncomm_ring) γ⁻¹ᵀ * x * γ⁻¹ + γ⁻¹ᵀ * Xᵀ * mvPolynomialInProof_22 h + symInProof h * X * γ⁻¹
theorem mulIdentity_177 (p q : subringInProof_9 g r ℝ) : bkImpl (γ * p) (γ * q) = bkImpl p q := by
  have e : ∀ p q : subringInProof_9 g r ℝ, (γ * p)ᵀ * J (Fin g) ℝ * (γ * q) = pᵀ * J (Fin g) ℝ * q := fun p q => by
    rw [transpose_mul, Matrix.mul_assoc pᵀ, mvPolynomialInProof_22 h, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc γ⁻¹, i2Impl h, Matrix.one_mul,
      Matrix.mul_assoc]
  rw [bkImpl, bkImpl, e, e]
end
theorem mulIdentity_1206 {X : matrixSymplecticGroup g ℝ} (x : SubringIsHomogeneousOneData X) (p q : subringInProof_9 g r ℝ) : bkImpl p (X * q) = -(qᵀ * (J (Fin g) ℝ * X) * p) - pᵀ * (J (Fin g) ℝ * X) * q := by
  rw [bkImpl, transpose_mul, Matrix.mul_assoc qᵀ, eq_neg_of_add_eq_zero_left x]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
theorem transposeNegMatrixEq (p q : subringInProof_9 g r ℝ) : bkImpl p (-q) = -bkImpl p q := by
  simp only [bkImpl, transpose_neg, Matrix.mul_neg, Matrix.neg_mul]; abel
theorem hasFDerivAtIdentity {τ : Pt g} (h : τ ∈ pNeEval g) : ∃ γ ∈ symplecticGroup (Fin g) ℝ, ofRealIdentity τ * γ = γ * J (Fin g) ℝ := by
  obtain ⟨P', P, -, i', e, -⟩ := mulEqDiagonal_3 h.2 (T := 1) (by simp)
  have i := mul_eq_one_comm.1 i'
  have t : Pᵀ * P'ᵀ = 1 := by rw [← transpose_mul, i', transpose_one]
  have t' := mul_eq_one_comm.1 t
  have x : (τ.map re)ᵀ = τ.map re := h.1.map re
  have y : (τ.map im)⁻¹ = P' * P'ᵀ := inv_eq_left_inv (by rw [e, mul_assoc, ← mul_assoc P'ᵀ, t', one_mul, i'])
  refine ⟨fromBlocks Pᵀ (τ.map re * P') 0 P', SymplecticGroup.mem_iff.2 ?_, ?_⟩
  · simp [J, fromBlocks_transpose, fromBlocks_multiply, mul_assoc, ← mul_assoc Pᵀ, i', t, x]
  · rw [ofRealIdentity, y, e]
    simp [J, fromBlocks_multiply, mul_assoc, add_mul, t', i]

theorem matrixIdentity_945 (c : ℝ) (a : matrixSymplecticGroup g ℝ) (v : subringInProof_9 g r ℝ) (S : subalgebraInProof_3 r ℝ) : matrixInProof_12 (analyticAtIdentity c a v S) = analyticAtIdentity (c : ℂ) (matrixInProof_12 a) (matrixInProof_12 v) (matrixInProof_12 S) := by
  have e : ∀ i j, ((J (Fin g) ℝ i j : ℝ) : ℂ) = J (Fin g) ℂ i j := by rintro (i | i) (j | j) <;> simp [J, one_apply, apply_ite ofReal]
  ext i j
  obtain ⟨i | i | i, rfl⟩ := (e3Impl g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (e3Impl g r).surjective j <;>
    simp [matrixInProof_12, analyticAtIdentity, detEqFromCols, mul_apply, e, one_apply, apply_ite ofReal]
def subringSubalgebra_5 (X : matrixSymplecticGroup g ℝ) (v : subringInProof_9 g r ℝ) (B : subalgebraInProof_3 r ℝ) : matrixSymplecticGroup (g + r) ℝ := analyticAtIdentity 0 X (-(X * v)) (-((2 : ℝ) • B) - (2 : ℝ)⁻¹ • bkImpl v (X * v))
def subringInProof_86 (v : subringInProof_9 g r ℝ) (A : subalgebraInProof_3 r ℝ) : matrixSymplecticGroup (g + r) ℝ := analyticAtIdentity 1 0 v ((2 : ℝ) • A)
def ofRealMulVec (μ : MatrixMvPolynomialCondition n ℂ) : MatrixMvPolynomialCondition n ℝ := fun i => -2 * (μ i).im
def xiImpl (μ : MatrixMvPolynomialCondition n ℂ) : MatrixMvPolynomialCondition n ℝ := fun i => 2 * (μ i).re
theorem ofRealIdentity_39 (a : FlipCondition n ℝ) (μ : MatrixMvPolynomialCondition n ℂ) : ofRealMulVec (a.map ofReal *ᵥ μ) = a *ᵥ ofRealMulVec μ := by
  ext i; simp [ofRealMulVec, mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
theorem ofRealIdentity_38 (a : FlipCondition n ℝ) (μ : MatrixMvPolynomialCondition n ℂ) : xiImpl (a.map ofReal *ᵥ μ) = a *ᵥ xiImpl μ := by
  ext i; simp [xiImpl, mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
theorem spanIdentity_13 : SubringIsHomogeneousOneData (0 : matrixSymplecticGroup g ℝ) := by simp [SubringIsHomogeneousOneData]

variable {ρ : MatrixMvPolynomialCondition n ℚ →ₗ[ℚ] matrixSymplecticGroup (g + r) ℚ} {T : Pt (g + r)} {μ : MatrixMvPolynomialCondition n ℂ} {p : matrixSymplecticGroup (g + r) ℝ} {a : FlipCondition n ℝ}
theorem iffRelativeInequalityAtSmul (M1Impl : SubringSubalgebraCondition) (NumberFieldValuationCondition : DetMatrixCondition) : ComplexStructureMatchesParam ρ T μ ↔ T ∈ detEqUniv g r ∧ finrankLeMinpoly ρ ℝ (ofRealMulVec μ) = subringSubalgebra_5 (ofRealIdentity (rankLeMinpoly T)) (morGt T) ((ssImpl T).map im) ∧
    finrankLeMinpoly ρ ℝ (xiImpl μ) = subringInProof_86 (morGt T) ((ssImpl T).map re) := and_congr_right fun h => by
  have k : ∀ x : MatrixMvPolynomialCondition n ℝ, finrankLeMinpoly ρ ℂ (comapIdentity x) = matrixInProof_12 (finrankLeMinpoly ρ ℝ x) := fun x => by
    ext; simp [finrankLeMinpoly, matrixInProof_12, comapIdentity, Fintype.linearCombination_apply, Matrix.sum_apply]
  have e : (2 * I) • μ = comapIdentity (ofRealMulVec μ) + I • comapIdentity (xiImpl μ) := funext fun i => Complex.ext (by simp [comapIdentity, ofRealMulVec, xiImpl]) (by simp [comapIdentity, ofRealMulVec, xiImpl])
  have f : OptimalSubvarieties.grImpl T = matrixInProof_12 (subringSubalgebra_5 (ofRealIdentity (rankLeMinpoly T)) (morGt T) ((ssImpl T).map im)) + I • matrixInProof_12 (subringInProof_86 (morGt T) ((ssImpl T).map re)) := by
    rw [(NumberFieldValuationCondition g r T h).2.2.1, subringSubalgebra_5, subringInProof_86, matrixIdentity_945, matrixIdentity_945, ((M1Impl g r).1 ℂ _ _ _ _ _ _ _ _ _).1]
    generalize bkImpl (morGt T) (ofRealIdentity (rankLeMinpoly T) * morGt T) = K
    generalize ofRealIdentity (rankLeMinpoly T) * morGt T = W
    congr 1
    · simp
    all_goals ext i j; refine Complex.ext ?_ ?_ <;> simp [matrixInProof_12]
  rw [f, ← map_smul, e, map_add, map_smul, k, k, eq_comm]
  simp [← Matrix.ext_iff, matrixInProof_12, Complex.ext_iff, forall_and]

theorem valuationStrictBound (l : coefficientNormImpl) (M1Impl : SubringSubalgebraCondition) (M2 : CharZeroSymplecticGroupCondition) (M3Impl : MorGtIsSymmCondition) (NumberFieldValuationCondition : DetMatrixCondition) {γ : matrixSymplecticGroup g ℝ} (s : γ ∈ symplecticGroup (Fin g) ℝ) {b : subringInProof_9 g r ℝ}
    {c : subalgebraInProof_3 r ℝ} (cs : c.IsSymm) (A : AdImpl ρ ℝ (mulMembership γ b c) a) (h : ComplexStructureMatchesParam ρ T μ) {τ : Pt g} (t : τ ∈ pNeEval g) (e : ofRealIdentity τ = γ * ofRealIdentity (rankLeMinpoly T) * γ⁻¹) :
    ComplexStructureMatchesParam ρ (mvPolynomialEqAeval τ (γ * morGt T + b) (ssImpl T + matrixInProof_12 (c + (2 : ℝ)⁻¹ • bkImpl b (γ * morGt T)))) (a.map ofReal *ᵥ μ) := by
  obtain ⟨m, x, y⟩ := (iffRelativeInequalityAtSmul M1Impl NumberFieldValuationCondition).1 h
  obtain ⟨m', p1, p2, p3Impl, -⟩ := (M3Impl g r).2.1 τ t (γ * morGt T + b) _ (((M3Impl g r).1 T m).2.1.add
    ((cs.add (((M1Impl g r).1 ℝ 0 0 0 0 0 b (γ * morGt T) 0 0).2.2.2.1.smul (2 : ℝ)⁻¹)).map ofReal))
  have k := (((M2 g r).1 ℝ).2.2 γ s b c).2.2
  have w : γ * (ofRealIdentity (rankLeMinpoly T) * morGt T) = ofRealIdentity τ * (γ * morGt T) := by
    rw [e, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc γ⁻¹, i2Impl s, Matrix.one_mul]
  refine (iffRelativeInequalityAtSmul M1Impl NumberFieldValuationCondition).2 ⟨m', overEqLift A.1 ?_, overEqLift A.1 ?_⟩
  · erw [p1, p2, p3Impl]
    rw [ofRealIdentity_39, A.2.2, x, subringSubalgebra_5, k _ _ _ _ ((l g).1 (rankLeMinpoly T) m.2).2.1, subringSubalgebra_5, ← e, ← mulIdentity_177 s (morGt T), Matrix.mul_neg, w, transposeNegMatrixEq]
    congr 2
    · rw [Matrix.mul_add]; module
    · rw [show (ssImpl T + (c + (2 : ℝ)⁻¹ • bkImpl b (γ * morGt T)).map ofReal).map im = (ssImpl T).map im from by ext; simp [-ofReal_add]]
      simp only [mulIdentity_1206 ((l g).1 _ t).2.1]
      simp only [transpose_add, Matrix.add_mul, Matrix.mul_add]
      module
  · erw [p2, p3Impl]
    rw [ofRealIdentity_38, A.2.2, y, subringInProof_86, k _ _ _ _ spanIdentity_13, subringInProof_86]
    congr 2
    · simp
    · simp
    · rw [show (ssImpl T + (c + (2 : ℝ)⁻¹ • bkImpl b (γ * morGt T)).map ofReal).map re = (ssImpl T).map re + (c + (2 : ℝ)⁻¹ • bkImpl b (γ * morGt T)) from by
        ext; simp [-ofReal_add], show bkImpl b (γ * 0 * γ⁻¹ * b) = 0 by simp [bkImpl]]
      module

theorem injColIdentity (l : coefficientNormImpl) (M1Impl : SubringSubalgebraCondition) (M2 : CharZeroSymplecticGroupCondition) (M3Impl : MorGtIsSymmCondition) (NumberFieldValuationCondition : DetMatrixCondition)
    (ce : ∀ g (X : matrixSymplecticGroup g ℝ), X * X = -1 → (-(J (Fin g) ℝ * X)).PosDef → ∃ τ ∈ pNeEval g, ofRealIdentity τ = X) (toAffinePoint : PrimeMatrixCondition) (pts : FamIsAlgClosedCondition) : ValuationSubringMvPolynomial_6 := by
  intro n g r 𝔲 D ρ T₀ μ₀ P h₀
  obtain ⟨inj, mulMemLinearMap, colIdentity, -, -, g2⟩ := toAffinePoint n g r 𝔲 D ρ P ℝ
  have zilberPinkConjectureEqToL := (pts n g r 𝔲 D ρ T₀ μ₀ P h₀).2
  have keep : ∀ p a, AdImpl ρ ℝ p a → ∀ μ ∈ hermitianDomain D μ₀, a.map ofReal *ᵥ μ ∈ hermitianDomain D μ₀ := fun p a A μ m => by
    obtain ⟨γ, s, b, c, cs, rfl⟩ := (((M2 g r).1 ℝ).1 p).1 ⟨A.1, A.2.1⟩
    obtain ⟨T, h⟩ := (zilberPinkConjectureEqToL μ).1 m
    obtain ⟨q1Impl, -, q2Impl, -⟩ := (l g).1 (rankLeMinpoly T) h.1.2
    obtain ⟨τ, t, e⟩ := ce g (γ * ofRealIdentity (rankLeMinpoly T) * γ⁻¹) (by
      linear_combination (norm := noncomm_ring) γ * ofRealIdentity (rankLeMinpoly T) * i2Impl s * ofRealIdentity (rankLeMinpoly T) * γ⁻¹ + γ * q1Impl * γ⁻¹ - i1Impl s) (by
      have := q2Impl.conjTranspose_mul_mul_same (B := γ⁻¹) (mulVec_injective_iff_isUnit.2 (.of_mul_eq_one _ (i2Impl s)))
      rwa [conjTranspose_eq_transpose_of_trivial, SiegelModularVarieties.matrixInProof_17, mul_neg, neg_mul, ← mul_assoc, ← symInProof s, mul_assoc (J _ _), mul_assoc (J _ _)] at this)
    exact (zilberPinkConjectureEqToL _).2 ⟨_, valuationStrictBound l M1Impl M2 M3Impl NumberFieldValuationCondition s cs A h t e⟩
  have subMembership : ∀ T μ, ComplexStructureMatchesParam ρ T μ → finrankLeMinpoly ρ ℝ (ad D.L ℝ (xiImpl μ) *ᵥ ofRealMulVec μ) = analyticAtIdentity 0 0 0 ((4 : ℝ) • (ssImpl T).map im) := fun T μ h => by
    obtain ⟨m, x, y⟩ := (iffRelativeInequalityAtSmul M1Impl NumberFieldValuationCondition).1 h
    rw [colIdentity, x, y, subringSubalgebra_5, subringInProof_86, ((M1Impl g r).1 ℝ _ _ 0 _ _ _ _ _ _).2.2.2.2 spanIdentity_13 ((l g).1 (rankLeMinpoly T) m.2).2.1, transposeNegMatrixEq]
    congr 1
    · simp
    · simp
    · module
  refine ⟨fun p a A => ?_, fun T μ h e => ?_, fun a A T μ T' h h' => ?_⟩
  · have u : IsUnit a := mulVec_injective_iff_isUnit.1 fun x y e => inj (by
      rw [← one_mul (finrankLeMinpoly ρ ℝ x), ← i2Impl A.1, mul_assoc, ← A.2.2, show a *ᵥ x = a *ᵥ y from e, A.2.2, ← mul_assoc, i2Impl A.1, one_mul])
    have d := (isUnit_iff_isUnit_det a).1 u
    refine ⟨d.ne_zero, fun x => mulVec_injective (funext fun y => inj (overEqLift A.1 ?_)), fun x m => inj (overEqLift A.1 ?_),
      (Set.image_subset_iff.2 (keep p a A)).antisymm fun μ m => ⟨_, keep p⁻¹ a⁻¹ ⟨symplecticGroupMembership_19 A.1, fun j => ?_, fun x => overEqLift A.1 ?_⟩ μ m, ?_⟩⟩
    · rw [← mulVec_mulVec, ← mulVec_mulVec, A.2.2, colIdentity, colIdentity]
      linear_combination (norm := noncomm_ring) finrankLeMinpoly ρ ℝ (a *ᵥ y) * A.2.2 x + A.2.2 y * finrankLeMinpoly ρ ℝ x - finrankLeMinpoly ρ ℝ (a *ᵥ x) * A.2.2 y - A.2.2 x * finrankLeMinpoly ρ ℝ y
    · obtain ⟨S, e⟩ := (g2 x).1 m
      obtain ⟨γ, s, b, c, -, rfl⟩ := (((M2 g r).1 ℝ).1 p).1 ⟨A.1, A.2.1⟩
      rw [A.2.2, e, (((M2 g r).1 ℝ).2.2 γ s b c).2.2 _ _ _ _ spanIdentity_13]
      simp [bkImpl]
    · conv_lhs => rw [← A.2.1 j, mulVec_mulVec, i2Impl A.1, one_mulVec]
    · have := A.2.2 (a⁻¹ *ᵥ x)
      rw [mulVec_mulVec, mul_nonsing_inv a d, one_mulVec] at this
      rw [mul_assoc, i2Impl A.1, mul_one, mul_assoc, this, ← mul_assoc, i2Impl A.1, one_mul]
    · show ofRealHom.mapMatrix a *ᵥ ofRealHom.mapMatrix a⁻¹ *ᵥ μ = μ
      rw [mulVec_mulVec, ← map_mul, mul_nonsing_inv a d, map_one, one_mulVec]
  · obtain ⟨α, s, f⟩ := hasFDerivAtIdentity (τ := rankLeMinpoly T) h.1.2
    obtain ⟨β, s', f'⟩ := hasFDerivAtIdentity (τ := rankLeMinpoly T₀) h₀.1.2
    obtain ⟨γ, s, f⟩ : ∃ γ ∈ symplecticGroup (Fin g) ℝ, ofRealIdentity (rankLeMinpoly T₀) = γ * ofRealIdentity (rankLeMinpoly T) * γ⁻¹ :=
      have k := mul_mem s' (symplecticGroupMembership_19 s)
      ⟨_, k, overEqLift k (by
        rw [mul_assoc _ _ (β * α⁻¹), i2Impl k, mul_one, ← mul_assoc, f']
        exact overEqLift s (by rw [mul_assoc, i2Impl s, mul_one, mul_assoc, f, mul_assoc, ← mul_assoc α⁻¹, i2Impl s, one_mul]))⟩
    have bs := fun p q : subringInProof_9 g r ℝ => ((M1Impl g r).1 ℝ 0 0 0 0 0 p q 0 0).2.2.2.1
    obtain ⟨b, evalIdentity⟩ : ∃ b, γ * morGt T + b = morGt T₀ := ⟨_, add_sub_cancel _ _⟩
    obtain ⟨c, cs, polynomialEqMvPolynomial⟩ : ∃ c : subalgebraInProof_3 r ℝ, c.IsSymm ∧ ssImpl T + matrixInProof_12 (c + (2 : ℝ)⁻¹ • bkImpl b (γ * morGt T)) = ssImpl T₀ :=
      ⟨(ssImpl T₀ - ssImpl T).map re - _, ((((M3Impl g r).1 _ h₀.1).2.1.sub ((M3Impl g r).1 _ h.1).2.1).map re).sub ((bs _ _).smul _), by
        rw [sub_add_cancel]
        exact Matrix.ext fun i j => Complex.ext (by simp [matrixInProof_12]) (by simpa [matrixInProof_12] using congrFun₂ e i j)⟩
    have k : ∀ x, ∃ y, finrankLeMinpoly ρ ℝ y * mulMembership γ b c = mulMembership γ b c * finrankLeMinpoly ρ ℝ x := fun x => by
      obtain ⟨t, X, v, S, a, a', q⟩ := (mulMemLinearMap _).1 ⟨x, rfl⟩
      rw [q, (((M2 g r).1 ℝ).2.2 γ s b c).2.2 _ _ _ _ a]
      exact ((mulMemLinearMap _).2 ⟨_, _, _, _, transposeMulLinearCombination s a, ((a'.add (bs _ _)).sub ((bs _ _).smul _)).add (cs.smul _), rfl⟩).imp fun _ z => by rw [z]
    choose y hy using fun i => k (Pi.single i 1)
    have q := (((M2 g r).1 ℝ).1 _).2 ⟨γ, s, b, c, cs, rfl⟩
    have A : AdImpl ρ ℝ (mulMembership γ b c) (of y)ᵀ := ⟨q.1, q.2, fun x => by
      conv_rhs => rw [pi_eq_sum_univ' x]
      rw [show (of y)ᵀ *ᵥ x = ∑ i, x i • y i from by ext; simp [mulVec, dotProduct, mul_comm]]
      simp only [map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, hy]⟩
    have := valuationStrictBound l M1Impl M2 M3Impl NumberFieldValuationCondition s cs A h h₀.1.2 f
    erw [evalIdentity, polynomialEqMvPolynomial, ((M3Impl g r).1 _ h₀.1).1] at this
    exact ⟨_, _, A, (toAffinePoint n g r 𝔲 D ρ P ℂ).1 (smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) (this.2.symm.trans h₀.2))⟩
  · have e := subMembership _ _ h'
    rw [ofRealIdentity_39, ofRealIdentity_38, mulVec_mulVec, ← A.2.1, ← mulVec_mulVec, A.2.2.1 _ ((g2 _).2 ⟨_, subMembership _ _ h⟩), subMembership _ _ h] at e
    exact smul_right_injective _ four_ne_zero (((M1Impl g r).1 ℝ _ _ 0 _ _ _ _ _ _).2.1.1 e).2.2.2.symm

end MixedShimura.SiegelModel.subringInProof_7
