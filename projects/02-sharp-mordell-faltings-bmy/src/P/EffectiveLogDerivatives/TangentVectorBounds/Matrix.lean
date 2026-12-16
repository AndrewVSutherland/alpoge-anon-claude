import P.EffectiveLogDerivatives.TangentVectorBounds.Chart2
import P.EffectiveLogDerivatives.TangentVectorBounds.Indep

noncomputable section

namespace Arithmetic.TangentVectorBounds.EtaleCoordinatesRowCondition

open AbcStatement Matrix Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.UltrafilterLogDerivatives Arithmetic.V.EffectiveLogDerivatives Arithmetic.Variants.LogDerivativeLemmas

variable {X : EtaleCoordinates} (A : EtaleCoordinatesBasisDerivationData X)

def fieldIdentity (X : EtaleCoordinates) (k : Fin X.m) (f : X.K) (I : Fin X.s → X.K) : Fin (X.m + X.s) → X.K :=
  Fin.append (Function.update (X.c ∘ X.j) k f) I

@[simp] theorem fieldIdentityEqF (k : Fin X.m) (f : X.K) (I : Fin X.s → X.K) :
    fieldIdentity X k f I (Fin.castAdd X.s k) = f := by
  simp [fieldIdentity]

theorem fieldIdentityIdentity_3 {k i : Fin X.m} (h : i ≠ k) (f : X.K) (I : Fin X.s → X.K) :
    fieldIdentity X k f I (Fin.castAdd X.s i) = X.c (X.j i) := by
  simp [fieldIdentity, h]

@[simp] theorem fieldIdentityIdentity_2 (k : Fin X.m) (f : X.K) (I : Fin X.s → X.K) (b : Fin X.s) :
    fieldIdentity X k f I (Fin.natAdd X.m b) = I b := by
  simp [fieldIdentity]

theorem algebraMapIdentity_150 (r : Fin (X.m + X.s)) (i : Fin X.m) :
    A.aevalEqPolynomial r (X.c (X.j i)) = if r = Fin.castAdd X.s i then 1 else 0 := by
  simpa [coordImpl, EtaleCoordinates.y] using A.dual r (Fin.castAdd X.s i)

theorem finSumFinEquivIdentity (r : Fin (X.m + X.s)) (i : Fin X.m ⊕ Fin X.s) :
    A.aevalEqPolynomial r (X.y i) = if r = finSumFinEquiv i then 1 else 0 := by
  simpa [coordImpl] using A.dual r (finSumFinEquiv i)

include A in
theorem algebraMapEqZero_15 (a : Fin X.s) (i : Fin X.m) : X.D a (X.c (X.j i)) = 0 := by
  rw [← A.vertical a, algebraMapIdentity_150, if_neg]
  intro h
  have hi := i.isLt
  have h' := congrArg Fin.val h
  simp only [Fin.coe_natAdd, Fin.coe_castAdd] at h'
  omega

def matrixInProof_710 (u : Fin (X.m + X.s) → X.K) : Matrix (Fin (X.m + X.s)) (Fin (X.m + X.s)) ℚ :=
  Matrix.of fun r i => X.z.val (A.aevalEqPolynomial r (u i) / u i)

def matrixInProof_647 (X : EtaleCoordinates) (I : Fin X.s → X.K) : Matrix (Fin X.s) (Fin X.s) ℚ := Matrix.of fun a b => X.row X.D (I b) a

theorem matrixDetEqMatrix_2 {u : Fin (X.m + X.s) → X.K} (hu : ∀ r i, A.aevalEqPolynomial r (u i) / u i ∈ X.z.A) :
    X.z.val (matrixDet_2 (⇑A.aevalEqPolynomial) u) = (matrixInProof_710 A u).det := by
  unfold matrixDet_2
  rw [WronskianSimpleTheory.detEqMatrix X.z (Matrix.of fun r i => A.aevalEqPolynomial r (u i) / u i) fun r i => hu r i]
  rfl

theorem matrixDetEqMatrix_3 {I : Fin X.s → X.K} (hI : ∀ a b, X.D a (I b) / I b ∈ X.z.A) :
    X.z.val (matrixDet_2 X.D I) = (matrixInProof_647 X I).det := by
  unfold matrixDet_2
  rw [WronskianSimpleTheory.detEqMatrix X.z (Matrix.of fun a b => X.D a (I b) / I b) fun a b => hI a b]
  rfl

theorem matrixEqUniv_4 (hS : MatrixCastAddCondition) (k : Fin X.m) (f : X.K) (I : Fin X.s → X.K) (c : Fin X.s → ℚ)
    (hc : ∀ b, X.row A.aevalEqPolynomial (I b) (Fin.castAdd X.s k) + ∑ a, c a * X.row X.D (I b) a = 0) :
    (matrixInProof_710 A (fieldIdentity X k f I)).det = (∏ i ∈ Finset.univ.erase k, X.z.val (X.c (X.j i))⁻¹) * (matrixInProof_647 X I).det *
      (X.row A.aevalEqPolynomial f (Fin.castAdd X.s k) + ∑ a, c a * X.row X.D f a) := by
  have h1 : ∀ i ≠ k, ∀ r, matrixInProof_710 A (fieldIdentity X k f I) r (Fin.castAdd X.s i) =
      if r = Fin.castAdd X.s i then X.z.val (X.c (X.j i))⁻¹ else 0 := by
    intro i hi r
    simp only [matrixInProof_710, Matrix.of_apply, fieldIdentityIdentity_3 hi, algebraMapIdentity_150]
    split_ifs <;> simp [WronskianSimpleTheory.valueEqZero_2]
  have h2 : ∀ b, matrixInProof_710 A (fieldIdentity X k f I) (Fin.castAdd X.s k) (Fin.natAdd X.m b) +
      ∑ a, c a * matrixInProof_710 A (fieldIdentity X k f I) (Fin.natAdd X.m a) (Fin.natAdd X.m b) = 0 := by
    intro b
    simpa [matrixInProof_710, EtaleCoordinates.row, A.vertical] using hc b
  have hsub : (matrixInProof_710 A (fieldIdentity X k f I)).submatrix (Fin.natAdd X.m) (Fin.natAdd X.m) = matrixInProof_647 X I := by
    ext a b
    simp [matrixInProof_710, matrixInProof_647, EtaleCoordinates.row, A.vertical]
  rw [hS ℚ X.m X.s k _ _ c h1 h2, hsub]
  congr 1
  simp [matrixInProof_710, EtaleCoordinates.row, A.vertical]

include A in
theorem matrixDetEqZero (v : Fin X.s → X.K) (b : Fin X.s) (i : Fin X.m) (hvImpl : v b = X.c (X.j i)) :
    matrixDet_2 X.D v = 0 := by
  unfold matrixDet_2
  exact Matrix.det_eq_zero_of_column_eq_zero b fun a => by simp [hvImpl, algebraMapEqZero_15 A]

theorem matrixDetNeZero_5 (hT : ∀ b, X.T b ≠ 0) : matrixDet_2 X.D X.T ≠ 0 := by
  have h : (Matrix.of fun a b => X.D a (X.T b) / X.T b) = Matrix.diagonal fun b => (X.T b)⁻¹ := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp [X.dual]
    · simp [X.dual, hab]
  unfold matrixDet_2
  rw [h, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun b _ => inv_ne_zero (hT b)

end Arithmetic.TangentVectorBounds.EtaleCoordinatesRowCondition
