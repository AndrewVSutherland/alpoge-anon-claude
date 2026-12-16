module

public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix

@[expose] public section

open scoped BigOperators TensorProduct
open Filter
noncomputable section
namespace ArithmeticProofFramework.BasisTensorProductTheory
universe u

variable {K K' F : Type} [Field K] [Field K'] [Field F] [Algebra K K'] [Algebra K F] [Algebra F K']
  [IsScalarTower K F K'] {W : Type u} [AddCommGroup W] [Module K W] {n ι κ : Type} [Fintype n]
  [DecidableEq n]

def coordImpl (l : K' →ₗ[K] K) : K' ⊗[K] W →ₗ[K] W := (TensorProduct.lid K W).toLinearMap ∘ₗ l.rTensor W

@[simp] theorem coordIdentity_9 (l : K' →ₗ[K] K) (a : K') (w : W) : coordImpl l (a ⊗ₜ[K] w) = l a • w := by
  simp [coordImpl]

theorem coordIdentity_2 (l : K' →ₗ[K] K) (c : K') (y : K' ⊗[K] W) :
    coordImpl l (c • y) = coordImpl (l ∘ₗ LinearMap.mulLeft K c) y := by
  induction y using TensorProduct.inductionOn with
  | tmul a w => simp [TensorProduct.smul_tmul']
  | add y y' hy hy' => simp [smul_add, hy, hy']

def ackMembership (K' : Type) [Field K'] [Algebra K K'] (x : ι → W) : ι → K' ⊗[K] W := fun i => 1 ⊗ₜ x i

def inj (K' : Type) [Field K'] [Algebra K K'] [Algebra F K'] (b : Module.Basis n K F)
    (x : ι × n → W) :
    ι → K' ⊗[K] W := fun i => ∑ l, algebraMap F K' (b l) ⊗ₜ x (i, l)

def natDegreeIdentity (b : Module.Basis n K F) (π : K' →ₗ[F] F) (l : n) : K' →ₗ[K] K :=
  b.coord l ∘ₗ π.restrictScalars K

def existsMatrix (b : Module.Basis n K F) (π : K' →ₗ[F] F) (y : ι → K' ⊗[K] W) : ι × n → W :=
  fun p => coordImpl (natDegreeIdentity b π p.2) (y p.1)

variable (b : Module.Basis n K F) (π : K' →ₗ[F] F)

omit [Fintype n] [DecidableEq n] in
@[simp] theorem reprIdentity_7 (l : n) (a : K') : natDegreeIdentity b π l a = b.repr (π a) l := rfl

omit [IsScalarTower K F K'] [DecidableEq n] in
theorem injectiveMatrix_10 (x x' : ι × n → W) : inj K' b (x + x') = inj K' b x + inj K' b x' := by
  funext i; simp [inj, TensorProduct.tmul_add, Finset.sum_add_distrib]

omit [IsScalarTower K F K'] [DecidableEq n] in
theorem valueEqZero_239 : inj K' b (0 : ι × n → W) = 0 := by
  funext i; simp [inj]

omit [Fintype n] [DecidableEq n] in
theorem existsMatrixIdentity_2 (y y' : ι → K' ⊗[K] W) : existsMatrix b π (y + y') = existsMatrix b π y + existsMatrix b π y' := by
  funext p; simp [existsMatrix]

omit [Fintype n] [DecidableEq n] in
theorem valueEqZero_283 : existsMatrix b π (0 : ι → K' ⊗[K] W) = 0 := by
  funext p; simp [existsMatrix]

omit [IsScalarTower K F K'] [DecidableEq n] in
theorem injEqAlgebraMap (x : ι × n → W) :
    inj K' b x = ∑ l, algebraMap F K' (b l) • ackMembership (K := K) K' fun i => x (i, l) := by
  funext i
  simp [inj, ackMembership, Finset.sum_apply, TensorProduct.smul_tmul', Algebra.algebraMap_eq_smul_one]

def matrixInProof_255 (b : Module.Basis n K F) (ι : Type) [DecidableEq ι] : Matrix ι (ι × n) F :=
  Matrix.of fun i p => if i = p.1 then b p.2 else 0

omit [IsScalarTower K F K'] [DecidableEq n] in
theorem arithmeticActionEqInj [Fintype ι] [DecidableEq ι] (x : ι × n → W) :
    arithmeticAction (K' ⊗[K] W) ((matrixInProof_255 b ι).map (algebraMap F K')) (ackMembership K' x) = inj K' b x := by
  funext i
  simp [arithmeticActionEqSum, inj, ackMembership, matrixInProof_255, Fintype.sum_prod_type, apply_ite, ite_smul,
    TensorProduct.smul_tmul', Algebra.algebraMap_eq_smul_one]

omit [DecidableEq n] in
theorem algebraMapIdentity_290 (s : F) (w : W) :
    ∑ l, algebraMap F K' (b l) ⊗ₜ[K] (b.repr s l • w) = algebraMap F K' s ⊗ₜ[K] w := by
  conv_rhs => rw [← b.sum_repr s, map_sum, TensorProduct.sum_tmul]
  simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def,
    IsScalarTower.algebraMap_apply K F K']

theorem injEqArithmeticAction [Fintype ι] (t : Matrix κ ι F) (x : ι × n → W) :
    inj K' b (arithmeticAction W (matrixInProof_179 b t) x) = arithmeticAction (K' ⊗[K] W) (t.map (algebraMap F K')) (inj K' b x) := by
  funext k
  simp only [inj, arithmeticActionEqSum, TensorProduct.tmul_sum, Matrix.map_apply, Finset.smul_sum,
    TensorProduct.smul_tmul', smul_eq_mul, ← map_mul]
  rw [Finset.sum_comm]
  simp only [matrixEqRepr, algebraMapIdentity_290, Fintype.sum_prod_type]

theorem coordEqLeftMulMatrix (s : F) (y : K' ⊗[K] W) (l : n) :
    coordImpl (natDegreeIdentity b π l) (algebraMap F K' s • y) =
      ∑ m, Algebra.leftMulMatrix b s l m • coordImpl (natDegreeIdentity b π m) y := by
  induction y using TensorProduct.inductionOn with
  | tmul a w =>
    simp [TensorProduct.smul_tmul', ← Algebra.leftMulMatrix_mulVec_repr, Matrix.mulVec, dotProduct,
      Finset.sum_smul, smul_smul]
  | add y y' hy hy' => simp only [smul_add, map_add, hy, hy', Finset.sum_add_distrib]

theorem existsMatrixEqArithmeticAction [Fintype ι] (t : Matrix κ ι F) (y : ι → K' ⊗[K] W) :
    existsMatrix b π (arithmeticAction (K' ⊗[K] W) (t.map (algebraMap F K')) y) = arithmeticAction W (matrixInProof_179 b t) (existsMatrix b π y) := by
  funext p
  simp only [existsMatrix, arithmeticActionEqSum, map_sum, Matrix.map_apply, coordEqLeftMulMatrix, Fintype.sum_prod_type]
  rfl

theorem existsMatrixEqX (h : π 1 = 1) (x : ι × n → W) : existsMatrix b π (inj K' b x) = x := by
  funext p
  simp [existsMatrix, inj, Algebra.algebraMap_eq_smul_one, h, Finsupp.single_apply]

theorem algebraMapIdentity_55 (F K' : Type) [Field F] [Field K'] [Algebra F K'] :
    ∃ π : K' →ₗ[F] F, π 1 = 1 :=
  Module.Projective.exists_dual_eq_one F one_ne_zero

omit [DecidableEq n] in
theorem algebraMapEqY {J : Type} (c : Module.Basis J F K') (y : K' ⊗[K] W) :
    ∀ᶠ s : Finset J in atTop,
    ∑ j ∈ s, c j • ∑ l, algebraMap F K' (b l) ⊗ₜ[K] coordImpl (natDegreeIdentity b (c.coord j) l) y = y := by
  induction y using TensorProduct.inductionOn with
  | tmul a w =>
    refine eventually_atTop.2 ⟨(c.repr a).support, fun s hs => ?_⟩
    simp only [coordIdentity_9, reprIdentity_7, algebraMapIdentity_290, TensorProduct.smul_tmul', smul_eq_mul,
      ← TensorProduct.sum_tmul, Module.Basis.coord_apply]
    conv_rhs => rw [← c.linearCombination_repr a,
      Finsupp.linearCombination_apply_of_mem_supported F ((Finsupp.mem_supported F _).2 hs)]
    simp [Algebra.smul_def, mul_comm]
  | add y y' hy hy' =>
    filter_upwards [hy, hy'] with s h h'
    simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, smul_add, h, h']

omit [DecidableEq n] in
theorem yMemS [Finite ι] {S : Submodule K' (ι → K' ⊗[K] W)} {y : ι → K' ⊗[K] W}
    (h : ∀ π : K' →ₗ[F] F, inj K' b (existsMatrix b π y) ∈ S) : y ∈ S := by
  let c := Module.Basis.ofVectorSpace F K'
  obtain ⟨s, hs⟩ := (eventually_all.2 fun i => algebraMapEqY b c (y i)).exists
  convert S.sum_mem fun j (_ : j ∈ s) => S.smul_mem (c j) (h (c.coord j))
  funext i
  simpa [inj, existsMatrix] using (hs i).symm

end ArithmeticProofFramework.BasisTensorProductTheory
