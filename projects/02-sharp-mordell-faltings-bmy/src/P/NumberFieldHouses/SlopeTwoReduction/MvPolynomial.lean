import P.NumberFieldHouses.SlopeTwoReduction.SymbolUse

noncomputable section
namespace Arithmetic.Flat.SlopeTwoReduction
open MvPolynomial
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

namespace PrimeDepCondition_10

variable (p : ℕ) [hp : Fact p.Prime]

def mvPolynomialInProof_818 : MvPolynomial (Fin 2) ℤ :=
  aeval (fun v : Fin 2 × ℕ => if v.2 = 0 then X v.1 else 0) (WittVector.wittAdd p 1)

omit hp in
theorem bindEqPow_2 {σ : Type} (f : ℕ → MvPolynomial σ ℤ) :
    bind₁ f (wittPolynomial p ℤ 1) = C (p : ℤ) * f 1 + f 0 ^ p := by
  simp [wittPolynomial_one]

theorem mvPolynomialNeZero_58 {σ : Type} : (C (p : ℤ) : MvPolynomial σ ℤ) ≠ 0 := by
  simpa using hp.out.ne_zero

theorem wittVectorEqPow_2 : C (p : ℤ) * WittVector.wittAdd p 1 =
    C (p : ℤ) * (X (0, 1) + X (1, 1)) + X (0, 0) ^ p + X (1, 0) ^ p - (X (0, 0) + X (1, 0)) ^ p := by
  have h := _root_.wittStructureInt_prop p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 1
  rw [bindEqPow_2] at h
  simp only [map_add, bind₁_X_right, wittPolynomial_one, map_mul, map_pow, rename_C, rename_X] at h
  have h0 : wittStructureInt p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 0 = X (0, 0) + X (1, 0) :=
    WittVector.wittAdd_zero p
  rw [h0] at h
  rw [WittVector.wittAdd]
  linear_combination h

theorem mvPolynomialEqPow_10 : C (p : ℤ) * mvPolynomialInProof_818 p = X 0 ^ p + X 1 ^ p - (X 0 + X 1) ^ p := by
  have h := congrArg (aeval (fun v : Fin 2 × ℕ => if v.2 = 0 then (X v.1 : MvPolynomial (Fin 2) ℤ) else 0))
    (wittVectorEqPow_2 p)
  simpa [mvPolynomialInProof_818] using h

theorem wittVectorEqRename : WittVector.wittAdd p 1 = X (0, 1) + X (1, 1) + rename (fun i => (i, 0)) (mvPolynomialInProof_818 p) := by
  apply mul_left_cancel₀ (mvPolynomialNeZero_58 p)
  have h := congrArg (rename fun i : Fin 2 => (i, 0)) (mvPolynomialEqPow_10 p)
  simp only [map_mul, map_sub, map_add, map_pow, rename_C, rename_X] at h
  linear_combination wittVectorEqPow_2 p - h

theorem wittVectorEqMvPolynomial_3 : WittVector.wittMul p 1 =
    C (p : ℤ) * X (0, 1) * X (1, 1) + X (0, 1) * X (1, 0) ^ p + X (1, 1) * X (0, 0) ^ p := by
  apply mul_left_cancel₀ (mvPolynomialNeZero_58 p)
  have h := _root_.wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 1
  rw [bindEqPow_2] at h
  simp only [map_mul, bind₁_X_right, wittPolynomial_one, map_add, map_pow, rename_C, rename_X] at h
  have h0 : wittStructureInt p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 0 = X (0, 0) * X (1, 0) :=
    WittVector.wittMul_zero p
  rw [h0] at h
  rw [WittVector.wittMul]
  linear_combination h

theorem wittVectorIdentity_149 (hp2 : p ≠ 2) : WittVector.wittNeg p 1 = -X (0, 1) := by
  apply mul_left_cancel₀ (mvPolynomialNeZero_58 p)
  have h := _root_.wittStructureInt_prop p (-X 0 : MvPolynomial (Fin 1) ℤ) 1
  rw [bindEqPow_2] at h
  simp only [map_neg, bind₁_X_right, wittPolynomial_one, map_add, map_mul, map_pow, rename_C, rename_X] at h
  have h0 : wittStructureInt p (-X 0 : MvPolynomial (Fin 1) ℤ) 0 = -X (0, 0) :=
    WittVector.wittNeg_zero p
  rw [h0, (hp.out.odd_of_ne_two hp2).neg_pow] at h
  rw [WittVector.wittNeg]
  linear_combination h

variable {p}

theorem coeffIdentity_56 {S : Type} [CommRing S] (x y : WittVector p S) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + aeval ![x.coeff 0, y.coeff 0] (mvPolynomialInProof_818 p) := by
  rw [WittVector.add_coeff, wittVectorEqRename]
  simp only [WittVector.peval, map_add, aeval_X, aeval_rename]
  have hvImpl : (Function.uncurry ![x.coeff, y.coeff] ∘ fun i : Fin 2 => (i, 0)) = ![x.coeff 0, y.coeff 0] := by
    funext i
    fin_cases i <;> rfl
  rw [hvImpl]
  rfl

theorem coeffIdentity_80 {S : Type} [CommRing S] (x y : WittVector p S) :
    (x * y).coeff 1 = p * x.coeff 1 * y.coeff 1 + x.coeff 1 * y.coeff 0 ^ p + y.coeff 1 * x.coeff 0 ^ p := by
  rw [WittVector.mul_coeff, wittVectorEqMvPolynomial_3]
  simp [WittVector.peval]

theorem coeffIdentity_388 (hp2 : p ≠ 2) {S : Type} [CommRing S] (x : WittVector p S) : (-x).coeff 1 = -x.coeff 1 := by
  rw [WittVector.neg_coeff, wittVectorIdentity_149 p hp2]
  simp [WittVector.peval]

theorem aevalIdentity_508 {S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S] (a b : S) :
    aeval ![a, b] (depInProof_6 p) = aeval ![a, b] (mvPolynomialInProof_818 p) := by
  have h := WittVector.map_coeff (p := p) (aeval ![a, b] : MvPolynomial (Fin 2) (PrimeFieldClosure p) →ₐ[PrimeFieldClosure p] S).toRingHom
    (WittVector.teichmuller p (X 0) + WittVector.teichmuller p (X 1)) 1
  rw [map_add, WittVector.map_teichmuller, WittVector.map_teichmuller, coeffIdentity_56] at h
  simp [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_pos, depInProof_6] at h ⊢
  exact h.symm

theorem depEqAlgebraMap_4 : depInProof_6 p = map (algebraMap ℤ (PrimeFieldClosure p)) (mvPolynomialInProof_818 p) := by
  have h := aevalIdentity_508 (p := p) (S := MvPolynomial (Fin 2) (PrimeFieldClosure p)) (X 0) (X 1)
  have hX : (![X 0, X 1] : Fin 2 → MvPolynomial (Fin 2) (PrimeFieldClosure p)) = X := by
    funext i
    fin_cases i <;> rfl
  rw [hX, aeval_X_left_apply, ← aeval_map_algebraMap (A := PrimeFieldClosure p), aeval_X_left_apply] at h
  exact h

variable (p) in
theorem mvPolynomialIsHomogeneous_84 : (mvPolynomialInProof_818 p).IsHomogeneous p := by
  have hx : ∀ i : Fin 2, (X i ^ p : MvPolynomial (Fin 2) ℤ).IsHomogeneous p := fun i => by
    simpa using (isHomogeneous_X ℤ i).pow p
  have h1 : (X 0 + X 1 : MvPolynomial (Fin 2) ℤ).IsHomogeneous 1 := (isHomogeneous_X ℤ 0).add (isHomogeneous_X ℤ 1)
  have h2 := h1.pow p
  rw [one_mul] at h2
  have hR : (X 0 ^ p + X 1 ^ p - (X 0 + X 1) ^ p : MvPolynomial (Fin 2) ℤ).IsHomogeneous p :=
    ((hx 0).add (hx 1)).sub h2
  rw [← mvPolynomialEqPow_10] at hR
  intro d hd
  apply hR
  rw [coeff_C_mul]
  exact mul_ne_zero (by exact_mod_cast hp.out.ne_zero) hd

end PrimeDepCondition_10

theorem coeffIdentityAevalIdentity : PrimeDepCondition_10 := by
  intro p hp hp2
  refine ⟨?_, fun S _ _ x y => ⟨?_, ?_, PrimeDepCondition_10.coeffIdentity_388 hp2 x⟩⟩
  · rw [PrimeDepCondition_10.depEqAlgebraMap_4]
    exact (PrimeDepCondition_10.mvPolynomialIsHomogeneous_84 p).map _
  · rw [PrimeDepCondition_10.coeffIdentity_56, PrimeDepCondition_10.aevalIdentity_508]
  · have hS : ((p : ℕ) : S) = 0 := by
      rw [← map_natCast (algebraMap (PrimeFieldClosure p) S), ← map_natCast (algebraMap (ZMod p) (PrimeFieldClosure p)), ZMod.natCast_self,
        map_zero, map_zero]
    rw [PrimeDepCondition_10.coeffIdentity_80, hS]
    ring

end Arithmetic.Flat.SlopeTwoReduction
