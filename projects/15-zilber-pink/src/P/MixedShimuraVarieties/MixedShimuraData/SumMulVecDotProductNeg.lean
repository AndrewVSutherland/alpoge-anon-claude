import P.MixedShimuraVarieties.MixedShimuraData.MulVecSubMulVecMulVec

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura.S
open Matrix PureShimura PureShimura.L
open SiegelModularVarieties (idealMvPowerSeries_2 matrixSymplecticGroup SubringIsHomogeneousOneData)
open OptimalSubvarieties (analyticAtIdentity bkImpl subringInProof_9 subalgebraInProof_3 SubringSubalgebraCondition)
variable {n g r : ℕ} {D : Datum n} {R R' : Type} [Field R] [CharZero R] [Field R'] [CharZero R']

variable (D R) in
def matrixInProof_9 (χ : MatrixMvPolynomialCondition n ℚ) : FlipCondition n R := -((colIdentityMemValuationSubring D R)ᵀ * (of fun a => ofRealIdentity_3 R χ ᵥ* (D.L.c a).map Int.cast) * colIdentityMemValuationSubring D R)
theorem mvPolynomialEqMatrix_2 (χ : MatrixMvPolynomialCondition n ℚ) : mvPolynomialInProof_5 R (matrixInProof_9 D ℚ χ) = matrixInProof_9 D R χ := by
  rw [matrixInProof_9, matrixInProof_9, ← mvPolynomialIdentity_71 (R := R)]; ext; simp [mvPolynomialInProof_5, mul_apply, vecMul, dotProduct, ofRealIdentity_3]
theorem matrixIdentity_442 (χ : MatrixMvPolynomialCondition n ℚ) (u v : MatrixMvPolynomialCondition n R) : u ⬝ᵥ matrixInProof_9 D R χ *ᵥ v = -(ofRealIdentity_3 R χ ⬝ᵥ ad D.L R (colIdentityMemValuationSubring D R *ᵥ u) *ᵥ colIdentityMemValuationSubring D R *ᵥ v) := by
  rw [matrixInProof_9, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ad, sum_mulVec,
    dotProduct_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [smul_mulVec, dotProduct_smul, dotProduct_mulVec]; rfl)
theorem castInProof_5 (f : R →+* R') : (J (Fin g) R).map f = J (Fin g) R' := by
  ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite f]
theorem castSubringEq (f : R →+* R') (i j) : f (J (Fin g) R i j) = J (Fin g) R' i j := congrFun (congrFun (castInProof_5 f) i) j
theorem mulIdentitySurjectiveEq (f : R →+* R') (c : R) (a : matrixSymplecticGroup g R) (v : subringInProof_9 g r R) (S : subalgebraInProof_3 r R) :
    (analyticAtIdentity c a v S).map f = analyticAtIdentity (f c) (a.map f) (v.map f) (S.map f) := by
  ext i j
  obtain ⟨i | i | i, rfl⟩ := (OptimalSubvarieties.e3Impl g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (OptimalSubvarieties.e3Impl g r).surjective j <;>
    simp [analyticAtIdentity, OptimalSubvarieties.detEqFromCols, castSubringEq, mul_apply, one_apply, apply_ite f]
theorem matrixMapSubEq (f : R →+* R') (p q : subringInProof_9 g r R) : (bkImpl p q).map f = bkImpl (p.map f) (q.map f) := by
  ext; simp [bkImpl, castSubringEq, mul_apply]
theorem existsEndIsPrimitiveRoot (x : MatrixMvPolynomialCondition n R) : mapDomainEqDegree D R (subgroupEquiv_4 D R *ᵥ x) = mapDomainEqDegree D R x := by
  conv_rhs => rw [← mulEqSubring (D := D) x, mapDomainEqDegree, add_dotProduct, add_dotProduct, ← mapDomainEqDegree, ← mapDomainEqDegree, ← mapDomainEqDegree, valueEqZero_193 (matrixEqOne_4 x), valueEqZero_193 (prodEqMul x), add_zero, add_zero]

structure IsSymmSubCondition (D : Datum n) (g r : ℕ) where
  χ : Fin r → MatrixMvPolynomialCondition n ℚ
  E : Fin r → Matrix (idealMvPowerSeries_2 g) (Fin n) ℚ
  F : Fin r → Matrix (Fin n) (idealMvPowerSeries_2 g) ℚ
  one : ∑ j, E j * F j = 1
  ringHomEqMatrix : ∀ i j, F i * E j = if i = j then colIdentityMemValuationSubring D ℚ else 0
  isHomogeneousIdentity : ∀ i j, (E i)ᵀ * J (Fin g) ℚ * E j = if i = j then matrixInProof_9 D ℚ (χ j) else 0
theorem existsMatrixToLinearMap {J₀ : MatrixMvPolynomialCondition n ℝ} (h : SubRelCondition D J₀) (χ : Fin r → MatrixMvPolynomialCondition n ℚ) (p : ∀ j, addSubmonoidInProof D J₀ (ofRealIdentity_3 ℝ (χ j))) :
    ∃ g, ∃ k : IsSymmSubCondition D g r, k.χ = χ := by
  obtain ⟨B, hB⟩ : ∃ B : (Fin r → MatrixMvPolynomialCondition n ℚ) →ₗ[ℚ] (Fin r → MatrixMvPolynomialCondition n ℚ) →ₗ[ℚ] ℚ, ∀ u v, B u v = ∑ j, u j ⬝ᵥ matrixInProof_9 D ℚ (χ j) *ᵥ v j :=
    ⟨∑ j, (toLinearMap₂' ℚ (matrixInProof_9 D ℚ (χ j))).compl₁₂ (.proj j) (.proj j), fun u v => by simp [toLinearMap₂'_apply']⟩
  have sg : ∀ j v, Pi.single j (colIdentityMemValuationSubring D ℚ *ᵥ v) ∈ Submodule.pi Set.univ fun _ : Fin r => G D ℚ 1 := fun j v i _ => by
    by_cases e : i = j <;> simp [e, matrixEqOne_4]
  obtain ⟨g, b, b1Impl, b2Impl, b3Impl⟩ := vEqZero_6 B (fun u v => by
      simp only [hB, matrixIdentity_442, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [mulVecDotProductEq, dotProduct_neg])
    (Submodule.pi Set.univ fun _ => G D ℚ 1) fun v m q => funext fun j => by_contra fun z => by
      have e : matrixInProof_9 D ℚ (χ j) *ᵥ v j = 0 := dotProduct_self_eq_zero.1 (by
        have := q _ (sg j (matrixInProof_9 D ℚ (χ j) *ᵥ v j))
        rw [hB, Finset.sum_eq_single j (fun i _ e => by simp [e]) (by simp), Pi.single_eq_same, matrixIdentity_442, (subgroupEquivEqBinaryPolynomial (matrixEqOne_4 _)).2.1] at this
        rwa [matrixIdentity_442])
      have m' : ofRealIdentity_3 ℝ (v j) ∈ G D ℝ 1 := generalLinearGroupMembership (Rat.castHom ℝ) (m j trivial)
      have := matrixIdentity_442 (D := D) (χ j) (ad D.L ℝ J₀ *ᵥ ofRealIdentity_3 ℝ (v j)) (ofRealIdentity_3 ℝ (v j))
      rw [← mvPolynomialEqMatrix_2, mvPolynomialIdentity_34, e, (subgroupEquivEqBinaryPolynomial m').2.1, (subgroupEquivEqBinaryPolynomial (addMembership_2 (j := 0) h.1 m')).2.1, mulVecDotProductEq (_ *ᵥ _), dotProduct_neg, neg_neg] at this
      exact (p j _ m' fun c => z (funext fun i => Rat.cast_eq_zero.1 (congrFun c i))).ne (.trans (by simp [dotProduct]) this)
  obtain ⟨F, f1, f2, f3Impl⟩ : ∃ F : Fin r → Matrix (Fin n) (idealMvPowerSeries_2 g) ℚ, (∀ j c, F j *ᵥ c ∈ G D ℚ 1) ∧
      (∀ z k, B (b k) z = (∑ j, (F j)ᵀ *ᵥ matrixInProof_9 D ℚ (χ j) *ᵥ z j) k) ∧ ∑ j, (F j)ᵀ * (matrixInProof_9 D ℚ (χ j) * F j) = J (Fin g) ℚ :=
    ⟨fun j => of fun a i => b i j a, fun j c => by
      rw [mulVec_eq_sum]; exact sum_mem fun i _ => Submodule.smul_mem _ (c i) (b1Impl i j trivial) |> (op_smul_eq_smul (c i) (b i j) ▸ ·),
      fun z k => by rw [hB, Finset.sum_apply]; rfl, Matrix.ext fun i k => by rw [← b2Impl, hB, Matrix.sum_apply]; rfl⟩
  have p1 : ∀ j, matrixInProof_9 D ℚ (χ j) * colIdentityMemValuationSubring D ℚ = matrixInProof_9 D ℚ (χ j) ∧ (colIdentityMemValuationSubring D ℚ)ᵀ * matrixInProof_9 D ℚ (χ j) = matrixInProof_9 D ℚ (χ j) := fun j =>
    ⟨mvPolynomialIdentity_4 fun u v => by rw [← mulVec_mulVec, matrixIdentity_442, matrixIdentity_442, (subgroupEquivEqBinaryPolynomial (matrixEqOne_4 _)).2.1], mvPolynomialIdentity_4 fun u v => by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, matrixIdentity_442, matrixIdentity_442, (subgroupEquivEqBinaryPolynomial (matrixEqOne_4 _)).2.1]⟩
  have jjImpl : ∀ M : Matrix (idealMvPowerSeries_2 g) (Fin n) ℚ, J (Fin g) ℚ * (-J (Fin g) ℚ * M) = M := fun M => by
    rw [← Matrix.mul_assoc, mul_neg, J_squared, neg_neg, Matrix.one_mul]
  have ringHomEqMatrix : ∀ i j, F i * (-J (Fin g) ℚ * ((F j)ᵀ * matrixInProof_9 D ℚ (χ j))) = if i = j then colIdentityMemValuationSubring D ℚ else 0 := fun i j => aEqB_2 fun v => by
    have := congrFun (b3Impl ((fun i => F i *ᵥ (-J (Fin g) ℚ * ((F j)ᵀ * matrixInProof_9 D ℚ (χ j))) *ᵥ v) - Pi.single j (colIdentityMemValuationSubring D ℚ *ᵥ v))
      (sub_mem (fun i _ => f1 i _) (sg j v)) fun k => by
        rw [map_sub, f2, f2, Finset.sum_eq_single j (f := fun i => (F i)ᵀ *ᵥ _ *ᵥ Pi.single (M := fun _ => MatrixMvPolynomialCondition n ℚ) j _ i)
          (fun i _ e => by simp [e]) (by simp), Pi.single_eq_same]
        simp only [mulVec_mulVec (_ *ᵥ v)]
        rw [← sum_mulVec, f3Impl, mulVec_mulVec, jjImpl, mulVec_mulVec, Matrix.mul_assoc, (p1 j).1, sub_self]) i
    refine (mulVec_mulVec _ _ _).symm.trans ((sub_eq_zero.1 this).trans ?_)
    by_cases e : i = j <;> simp [e]
  refine ⟨g, ⟨χ, fun j => -J (Fin g) ℚ * ((F j)ᵀ * matrixInProof_9 D ℚ (χ j)), F, ?_, ringHomEqMatrix, fun i j => ?_⟩, rfl⟩
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_sum, f3Impl, neg_mul, J_squared, neg_neg]
  · rw [Matrix.mul_assoc, jjImpl, ← Matrix.mul_assoc, ← transpose_mul, ringHomEqMatrix]
    by_cases e : i = j <;> simp [e, eq_comm (a := j), p1]

namespace IsSymmSubCondition
variable (k : IsSymmSubCondition D g r) {x y : MatrixMvPolynomialCondition n R} {i j : Fin r}
theorem isUnitGtElim (u : idealMvPowerSeries_2 g → R) : ∑ j, mvPolynomialInProof_5 R (k.E j) *ᵥ mvPolynomialInProof_5 R (k.F j) *ᵥ u = u := by
  have := congrArg (Rat.castHom R).mapMatrix k.one
  rw [map_sum, map_one] at this
  simp only [mulVec_mulVec, ← mvPolynomialIdentity_15]
  rw [← sum_mulVec]
  exact (congrArg (· *ᵥ u) this).trans (one_mulVec u)
theorem mvPolynomialIdentity_168 (x : MatrixMvPolynomialCondition n R) : mvPolynomialInProof_5 R (k.F i) *ᵥ mvPolynomialInProof_5 R (k.E j) *ᵥ x = if i = j then colIdentityMemValuationSubring D R *ᵥ x else 0 := by
  rw [mulVec_mulVec, ← mvPolynomialIdentity_15, k.ringHomEqMatrix]
  split_ifs
  exacts [by rw [mvPolynomialIdentity_71], by simp [mvPolynomialInProof_5]]
theorem mvPolynomialIdentity_311 (x y : MatrixMvPolynomialCondition n R) : (mvPolynomialInProof_5 R (k.E i) *ᵥ x) ⬝ᵥ J (Fin g) R *ᵥ mvPolynomialInProof_5 R (k.E j) *ᵥ y =
    if i = j then -(ofRealIdentity_3 R (k.χ j) ⬝ᵥ ad D.L R (colIdentityMemValuationSubring D R *ᵥ x) *ᵥ colIdentityMemValuationSubring D R *ᵥ y) else 0 := by
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, ← castInProof_5 (Rat.castHom R)]
  change x ⬝ᵥ (mvPolynomialInProof_5 R (k.E i)ᵀ * mvPolynomialInProof_5 R _ * _) *ᵥ y = _
  rw [← mvPolynomialIdentity_15, ← mvPolynomialIdentity_15, k.isHomogeneousIdentity]
  split_ifs
  exacts [by rw [mvPolynomialEqMatrix_2, matrixIdentity_442], by simp [mvPolynomialInProof_5]]
theorem ePImpl (x : MatrixMvPolynomialCondition n R) : mvPolynomialInProof_5 R (k.E j) *ᵥ colIdentityMemValuationSubring D R *ᵥ x = mvPolynomialInProof_5 R (k.E j) *ᵥ x := by
  rw [← k.isUnitGtElim (_ *ᵥ x), Finset.sum_eq_single j (fun i _ e => by simp [k.mvPolynomialIdentity_168, e, -mulVec_mulVec]) (by simp), k.mvPolynomialIdentity_168, ite_eq_left rfl]
theorem morGt_2 (u : idealMvPowerSeries_2 g → R) : mvPolynomialInProof_5 R (k.F j) *ᵥ u ∈ G D R 1 := by
  rw [← k.isUnitGtElim u, mulVec_sum]
  exact sum_mem fun i _ => by rw [k.mvPolynomialIdentity_168]; split_ifs; exacts [matrixEqOne_4 _, zero_mem _]
theorem ext1 {M N : matrixSymplecticGroup g R} (h : ∀ j, ∀ v ∈ G D R 1, M *ᵥ mvPolynomialInProof_5 R (k.E j) *ᵥ v = N *ᵥ mvPolynomialInProof_5 R (k.E j) *ᵥ v) : M = N := aEqB_2 fun u => by
  rw [← k.isUnitGtElim u, mulVec_sum, mulVec_sum]
  exact Finset.sum_congr rfl fun j _ => h j _ (k.morGt_2 u)
section
variable (R)
def a : MatrixMvPolynomialCondition n R →ₗ[R] matrixSymplecticGroup g R where
  toFun x := ∑ j, mvPolynomialInProof_5 R (k.E j) * ad D.L R x * mvPolynomialInProof_5 R (k.F j) - mapDomainEqDegree D R x • 1
  map_add' x y := by simp only [addIdentity_2, mapDomainEqDegree, add_dotProduct, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, add_smul]; abel
  map_smul' c x := by simp [matrixMapSmulEq, mapDomainEqDegree, smul_sub, Finset.smul_sum, mul_smul]
def v : MatrixMvPolynomialCondition n R →ₗ[R] subringInProof_9 g r R where
  toFun x := of fun i j => (mvPolynomialInProof_5 R (k.E j) *ᵥ x) i
  map_add' x y := by ext; simp [mulVec_add]
  map_smul' c x := by ext; simp [mulVec_smul]
def s : MatrixMvPolynomialCondition n R →ₗ[R] subalgebraInProof_3 r R where
  toFun x := diagonal fun j => 2 * ofRealIdentity_3 R (k.χ j) ⬝ᵥ BinaryPolynomialImpl D R *ᵥ x
  map_add' x y := by simp [mulVec_add, mul_add]
  map_smul' c x := by ext; simp [mulVec_smul, diagonal_apply, mul_left_comm]
def ρ₀ (x : MatrixMvPolynomialCondition n R) : matrixSymplecticGroup (g + r) R := analyticAtIdentity (-mapDomainEqDegree D R x) (k.a R x) (k.v R x) (k.s R x)
end
theorem natDegreeNeEval (M : SubringSubalgebraCondition) (x y : MatrixMvPolynomialCondition n R) (t : R) : k.ρ₀ R (x + t • y) = k.ρ₀ R x + t • k.ρ₀ R y := by
  simp only [ρ₀, ((M g r).1 R _ _ _ _ _ _ _ _ _).1, map_add, map_smul, mapDomainEqDegree, add_dotProduct, smul_dotProduct, smul_eq_mul, neg_add, mul_neg]
variable (R) in
def ρ (M : SubringSubalgebraCondition) : MatrixMvPolynomialCondition n R →ₗ[R] matrixSymplecticGroup (g + r) R where
  toFun := k.ρ₀ R
  map_add' x y := by simpa using k.natDegreeNeEval M x y 1
  map_smul' c x := by simpa [show k.ρ₀ R 0 = 0 by simpa using k.natDegreeNeEval M 0 0 (1 : R)] using k.natDegreeNeEval M 0 x c
theorem aE (x : MatrixMvPolynomialCondition n R) (h : y ∈ G D R 1) :
    k.a R x *ᵥ mvPolynomialInProof_5 R (k.E j) *ᵥ y = mvPolynomialInProof_5 R (k.E j) *ᵥ ad D.L R (subgroupEquiv_4 D R *ᵥ x) *ᵥ y - mapDomainEqDegree D R x • mvPolynomialInProof_5 R (k.E j) *ᵥ y := by
  change (_ - _ : matrixSymplecticGroup g R) *ᵥ _ = _
  rw [sub_mulVec, smul_mulVec, one_mulVec, sum_mulVec, Finset.sum_eq_single j (fun i _ e => by
    rw [← mulVec_mulVec, k.mvPolynomialIdentity_168, ite_eq_right e, mulVec_zero]) (by simp), ← mulVec_mulVec, k.mvPolynomialIdentity_168, ite_eq_left rfl, ← mulVec_mulVec,
    (subgroupEquivEqBinaryPolynomial h).2.1, ← k.ePImpl, (singleIdentity_5 x y).2.1, (subgroupEquivEqBinaryPolynomial h).1, (subgroupEquivEqBinaryPolynomial h).2.1, mulVec_zero, add_zero]
theorem aevalEqCoeff (x : MatrixMvPolynomialCondition n R) : k.a R (subgroupEquiv_4 D R *ᵥ x) = k.a R x := k.ext1 fun _ _ h => by rw [k.aE _ h, k.aE _ h, existsEndIsPrimitiveRoot, (subgroupEquivEqBinaryPolynomial_2 (matrixEqZero_4 x)).1]
theorem valuationEqOne_9 (x : MatrixMvPolynomialCondition n R) : k.v R (colIdentityMemValuationSubring D R *ᵥ x) = k.v R x := Matrix.ext fun i _ => congrFun (k.ePImpl x) i
theorem valuationBound_18 (x : MatrixMvPolynomialCondition n R) : k.s R (BinaryPolynomialImpl D R *ᵥ x) = k.s R x := congrArg diagonal (by rw [(mulEqE (prodEqMul x)).2.2])
theorem dotProductEqDotProductSum (w : rangeFilter D) (x : MatrixMvPolynomialCondition n R) : SubringIsHomogeneousOneData (k.a R x) := k.ext1 fun j y h => dotProduct_eq _ _ fun u => by
  rw [← k.isUnitGtElim u, dotProduct_sum, zero_mulVec, zero_dotProduct]
  refine Finset.sum_eq_zero fun i _ => ?_
  have m := k.morGt_2 (j := i) u
  rw [dotProduct_comm, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_add, dotProduct_mulVec, vecMul_transpose, k.aE _ h,
    k.aE _ m]
  have := congrArg (ofRealIdentity_3 R (k.χ j) ⬝ᵥ ·) ((arithmeticEqMvPolynomial _ _ _).symm.trans (mulIdentity_77 w (subgroupEquiv_4 D R *ᵥ x) (addMembership_2 m h)))
  simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, dotProduct_add, k.mvPolynomialIdentity_311, existsEndIsPrimitiveRoot,
    (subgroupEquivEqBinaryPolynomial h).2.1, (subgroupEquivEqBinaryPolynomial m).2.1, (subgroupEquivEqBinaryPolynomial (addMembership_2 (matrixEqZero_4 x) h)).2.1, (subgroupEquivEqBinaryPolynomial (addMembership_2 (matrixEqZero_4 x) m)).2.1, smul_eq_mul] at this ⊢
  split_ifs
  exacts [by linear_combination -this, by simp]
theorem mulIdentity_591 (x y : MatrixMvPolynomialCondition n R) : k.a R (ad D.L R x *ᵥ y) = k.a R x * k.a R y - k.a R y * k.a R x := k.ext1 fun j u h => by
  simp only [sub_mulVec, ← mulVec_mulVec, k.aE _ h, mulVec_sub, mulVec_smul, k.aE _ (addMembership_2 (matrixEqZero_4 _) h), valueEqZero_154, (singleIdentity_5 x y).1, mulIdentity_3]
  module
theorem addIdentity_437 (x y : MatrixMvPolynomialCondition n R) : k.v R (ad D.L R x *ᵥ y) =
    k.a R x * k.v R y - k.a R y * k.v R x + -mapDomainEqDegree D R y • k.v R x - -mapDomainEqDegree D R x • k.v R y := Matrix.ext fun i j => congrFun (show
      mvPolynomialInProof_5 R (k.E j) *ᵥ ad D.L R x *ᵥ y = k.a R x *ᵥ mvPolynomialInProof_5 R (k.E j) *ᵥ y - k.a R y *ᵥ mvPolynomialInProof_5 R (k.E j) *ᵥ x + -mapDomainEqDegree D R y • mvPolynomialInProof_5 R (k.E j) *ᵥ x -
        -mapDomainEqDegree D R x • mvPolynomialInProof_5 R (k.E j) *ᵥ y by
    rw [← k.ePImpl, ← k.ePImpl x, ← k.ePImpl y, k.aE _ (matrixEqOne_4 _), k.aE _ (matrixEqOne_4 _), (singleIdentity_5 x y).2.1, mulVecDotProductEq (colIdentityMemValuationSubring D R *ᵥ x), mulVec_add, mulVec_neg]
    module) i
theorem submoduleInProof_258 (w : rangeFilter D) (x y : MatrixMvPolynomialCondition n R) : k.s R (ad D.L R x *ᵥ y) =
    bkImpl (k.v R x) (k.v R y) + (2 * -mapDomainEqDegree D R y) • k.s R x - (2 * -mapDomainEqDegree D R x) • k.s R y := Matrix.ext fun i j => by
  have e : ∀ x y, ((k.v R x)ᵀ * J (Fin g) R * k.v R y) i j = _ := fun x y =>
    (congrFun (congrFun (Matrix.mul_assoc _ _ _) i) j).trans (k.mvPolynomialIdentity_311 x y)
  simp only [bkImpl, s, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, e, LinearMap.coe_mk, AddHom.coe_mk, diagonal_apply,
    (singleIdentity_5 x y).2.2, mulVecDotProductEq (BinaryPolynomialImpl D R *ᵥ x), mulVecDotProductEq (colIdentityMemValuationSubring D R *ᵥ y), mulIdentity_77 w _ (prodEqMul _), existsEndIsPrimitiveRoot, dotProduct_add, dotProduct_neg, dotProduct_smul,
    smul_eq_mul]
  split_ifs with c
  exacts [by subst c; ring, by simp]
theorem mulIdentity_216 (M : SubringSubalgebraCondition) (w : rangeFilter D) (x y : MatrixMvPolynomialCondition n R) : k.ρ R M (ad D.L R x *ᵥ y) = k.ρ R M x * k.ρ R M y - k.ρ R M y * k.ρ R M x := by
  refine Eq.trans ?_ (((M g r).1 R _ _ 0 _ _ _ _ _ _).2.2.2.2 (k.dotProductEqDotProductSum w x) (k.dotProductEqDotProductSum w y)).symm
  rw [← k.mulIdentity_591, ← k.addIdentity_437, ← k.submoduleInProof_258 w, ← neg_zero, ← valueEqZero_154 (D := D) x y]; rfl
variable (f : R →+* R')
theorem mapMatrixInProof_5 (x : MatrixMvPolynomialCondition n R) : (k.a R x).map f = k.a R' (f ∘ x) := by
  change f.mapMatrix (_ - _) = _ - _
  rw [map_sub, map_sum, ← mapDotProductMvPolynomialEq]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by rw [← mapMatrixEqMvPolynomial f, ← mapMatrixEqMvPolynomial f, ← algebraMapIdentity_2, ← Matrix.map_mul, ← Matrix.map_mul]; rfl
  · ext; simp [one_apply, apply_ite f]
theorem matrixMapMulVecEq (x : MatrixMvPolynomialCondition n R) : (k.v R x).map f = k.v R' (f ∘ x) :=
  Matrix.ext fun i j => (f.map_mulVec _ x i).trans (by rw [mapMatrixEqMvPolynomial]; rfl)
theorem diagonalMapMapZeroEq_3 (x : MatrixMvPolynomialCondition n R) : (k.s R x).map f = k.s R' (f ∘ x) := (diagonal_map f.map_zero).trans (congrArg diagonal (funext fun j => by
  rw [map_mul, map_ofNat, f.map_dotProduct, mapRatCastMatrixEq_2, ← binaryPolynomialIdentity f, ← funext (f.map_mulVec _ x)]; rfl))
theorem mvPolynomialIdentity_164 (M : SubringSubalgebraCondition) (x : MatrixMvPolynomialCondition n R) : ∑ i, x i • mvPolynomialInProof_5 R (k.ρ ℚ M (Pi.single i 1)) = k.ρ R M x := by
  conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, ← show Rat.castHom R ∘ Pi.single i 1 = Pi.single i 1 from funext fun j => by by_cases e : j = i <;> simp [e]]
  exact congrArg _ ((mulIdentitySurjectiveEq (Rat.castHom R) _ _ _ _).trans (by rw [map_neg, mapDotProductMvPolynomialEq, mapMatrixInProof_5, matrixMapMulVecEq, diagonalMapMapZeroEq_3]; rfl))
end IsSymmSubCondition
end MixedShimura.S
