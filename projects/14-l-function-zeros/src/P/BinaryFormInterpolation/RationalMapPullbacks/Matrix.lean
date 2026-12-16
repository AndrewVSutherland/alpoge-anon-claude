module

public import P.BinaryFormInterpolation.RationalMapPullbacks.SubErase
public import P.BinaryFormInterpolation.RationalMapPullbacks.Coeff2

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane
namespace NatDegreeMulLeReflectMulTheory
open ArithmeticProofFramework Polynomial

section MonotoneColCondition
variable {A : ArithmeticGaussianGeometry} {k : ℕ} (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k) (s : Fin k → ℕ) (e : ℕ)

def reflectMul_3 (v : Fin k) (a : Fin 2) : ℤ × ℤ := (E.existsIsUnitFactorial v a 0, E.existsIsUnitFactorial v a 1)

def reflectMul (v : Fin k) (a : Fin 2) : ℚ × ℚ := (E.g v a 0, E.g v a 1)

def reflectMul_2 (v : Fin k) : ℕ := 3 * s v + e - 2 * ∑ u, s u - 1

def supportCoeff_4 {R : Type} [CommRing R] (q : Fin k → Fin 2 → R × R) (p : Σ v, Fin (s v)) : R[X] :=
  natDegreeLinearLe (q p.1 0) ^ (p.2 : ℕ) * natDegreeLinearLe (q p.1 1) ^ (reflectMul_2 s e p.1 - p.2) *
    ∏ u ∈ Finset.univ.erase p.1, natDegreeLinearLe (q u 0) ^ (3 * s u)

def matrixInProof_142 : Matrix (Fin (e + ∑ v, s v)) (Fin e ⊕ (Σ v, Fin (s v))) ℤ := fun r c =>
  Sum.elim (fun j : Fin e => ((∏ v, natDegreeLinearLe (reflectMul_3 E v 0) ^ s v) * X ^ (j : ℕ)).coeff r)
    (fun p => (supportCoeff_4 s e (reflectMul_3 E) p).coeff r) c

variable {s e}

theorem univEqSum (he : 2 * ∑ v, s v + 1 ≤ e) (p : Σ v, Fin (s v)) :
    (p.2 : ℕ) + (reflectMul_2 s e p.1 - p.2) + ∑ u ∈ Finset.univ.erase p.1, 3 * s u = e + ∑ v, s v - 1 := by
  have h1 := Finset.sum_erase_add Finset.univ (fun u => 3 * s u) (Finset.mem_univ p.1)
  have h2 : ∑ u, 3 * s u = 3 * ∑ u, s u := by rw [Finset.mul_sum]
  have h3 : s p.1 ≤ ∑ u, s u := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  have h4 := p.2.2
  unfold reflectMul_2
  omega

theorem supportCoeffLeSum {R : Type} [CommRing R] (he : 2 * ∑ v, s v + 1 ≤ e) (q : Fin k → Fin 2 → R × R)
    (p : Σ v, Fin (s v)) : (supportCoeff_4 s e q p).natDegree ≤ e + ∑ v, s v - 1 := by
  rw [← univEqSum he p]
  exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add
    (natDegreeLeJ _ _) (natDegreeLeJ _ _))) (natDegreeLeSum _ _ _))

theorem reflectEqSupportCoeff {R : Type} [CommRing R] (he : 2 * ∑ v, s v + 1 ≤ e) (q : Fin k → Fin 2 → R × R)
    (p : Σ v, Fin (s v)) :
    reflect (e + ∑ v, s v - 1) (supportCoeff_4 s e q p) = supportCoeff_4 s e (fun v a => ((q v a).2, (q v a).1)) p := by
  rw [← univEqSum he p, supportCoeff_4, supportCoeff_4, reflect_mul _ _ (natDegree_mul_le.trans (Nat.add_le_add
    (natDegreeLeJ _ _) (natDegreeLeJ _ _))) (natDegreeLeSum _ _ _),
    reflect_mul _ _ (natDegreeLeJ _ _) (natDegreeLeJ _ _), reflectEqPow,
    reflectEqPow, reflectEqProd]

variable (s e)

theorem castRingHomIdentity_16 (v : Fin k) (a : Fin 2) :
    (natDegreeLinearLe (reflectMul_3 E v a)).map (Int.castRingHom ℚ) = natDegreeLinearLe (reflectMul E v a) := by
  simp [natDegreeLinearLe, reflectMul_3, reflectMul, E.cast v, intMatrixCast]

theorem reflectMulIdentity : subInProof_47 E s = ∏ v, natDegreeLinearLe (reflectMul E v 0) ^ s v := rfl

theorem matrixEqSupportMonomial_6 (r : Fin (e + ∑ v, s v)) (j : Fin e) :
    intMatrixCast ℚ (matrixInProof_142 E s e) r (Sum.inl j) = BinaryForms.polyMulMatrix (subInProof_47 E s) e (e + ∑ v, s v) r j := by
  have h : ((∏ v, natDegreeLinearLe (reflectMul_3 E v 0) ^ s v) * X ^ (j : ℕ)).map (Int.castRingHom ℚ) =
      subInProof_47 E s * X ^ (j : ℕ) := by
    simp [Polynomial.map_prod, castRingHomIdentity_16, reflectMulIdentity]
  simp only [intMatrixCast, Matrix.map_apply, matrixInProof_142, Sum.elim_inl, BinaryForms.polyMulMatrix]
  rw [← h, coeff_map]
  simp

theorem matrixEqSupportCoeff_2 (r : Fin (e + ∑ v, s v)) (p : Σ v, Fin (s v)) :
    intMatrixCast ℚ (matrixInProof_142 E s e) r (Sum.inr p) = (supportCoeff_4 s e (reflectMul E) p).coeff r := by
  have h : (supportCoeff_4 s e (reflectMul_3 E) p).map (Int.castRingHom ℚ) = supportCoeff_4 s e (reflectMul E) p := by
    simp [supportCoeff_4, Polynomial.map_prod, castRingHomIdentity_16]
  simp only [intMatrixCast, Matrix.map_apply, matrixInProof_142, Sum.elim_inr]
  rw [← h, coeff_map]
  simp

theorem arithmeticActionIdentity_29 (x : Fin e ⊕ (Σ v, Fin (s v)) → A.M.W) :
    arithmeticAction A.M.W (intMatrixCast ℚ (matrixInProof_142 E s e)) x =
      arithmeticAction A.M.W (BinaryForms.polyMulMatrix (subInProof_47 E s) e (e + ∑ v, s v)) (fun j => x (Sum.inl j)) +
        ∑ p, coeffInProof (e + ∑ v, s v) (supportCoeff_4 s e (reflectMul E) p) (x (Sum.inr p)) := by
  funext r
  simp only [arithmeticActionEqSum, Fintype.sum_sum_type, Pi.add_apply, Finset.sum_apply, coeffInProof, matrixEqSupportMonomial_6,
    matrixEqSupportCoeff_2]

end MonotoneColCondition

end NatDegreeMulLeReflectMulTheory

end ZeroFreeHalfPlane
