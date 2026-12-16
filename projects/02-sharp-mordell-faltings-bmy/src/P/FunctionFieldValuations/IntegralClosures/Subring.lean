import P.FunctionFieldValuations.GaussValuationExtensions.ContractDataAtlasLocContractData

noncomputable section
namespace Arithmetic.FunctionFieldValuations.BivariateRatTheory
open AlgebraicFunctionFields.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [Field L] [Algebra K L] {R : Subring K} {f z : L} {p q G : K[X][Y]}

def subringInProof_36 (R : Subring K) : Subring K[X][Y] := (mapRingHom (mapRingHom R.subtype)).range

theorem subringIffCoeff : p ∈ subringInProof_36 R ↔ ∀ i j, (p.coeff i).coeff j ∈ R := by
  refine (lifts_iff_coeff_lifts (f := mapRingHom R.subtype) p).trans (forall_congr' fun i => ?_)
  refine (lifts_iff_coeff_lifts (f := R.subtype) (p.coeff i)).trans (forall_congr' fun j => ?_)
  simp

theorem coeffEqDerivative_2 (n : ℕ) : (diagonalEqSubmoduleZMod p).coeff n = derivative (p.coeff n) := by
  rw [diagonalEqSubmoduleZMod, coeff_sum, Polynomial.sum, Finset.sum_eq_single n]
  · simp
  · intro m _ h; simp [coeff_monomial, h]
  · intro h; simp [notMem_support_iff.1 h]

theorem addIdentity_327 : diagonalEqSubmoduleZMod (p + q) = diagonalEqSubmoduleZMod p + diagonalEqSubmoduleZMod q := by ext1; simp [coeffEqDerivative_2]

theorem subIdentity_92 : diagonalEqSubmoduleZMod (p - q) = diagonalEqSubmoduleZMod p - diagonalEqSubmoduleZMod q := by ext1; simp [coeffEqDerivative_2]

theorem mulEqAdd_25 : diagonalEqSubmoduleZMod (p * q) = diagonalEqSubmoduleZMod p * q + p * diagonalEqSubmoduleZMod q := by
  ext1; simp [coeffEqDerivative_2, coeff_mul, Finset.sum_add_distrib]

theorem derivativeIdentity (a : K[X]) : diagonalEqSubmoduleZMod (C a) = C (derivative a) := by
  ext1 n; rw [coeffEqDerivative_2, coeff_C, coeff_C]; split_ifs <;> simp

theorem valueEqZero_611 : diagonalEqSubmoduleZMod (Y : K[X][Y]) = 0 := by
  ext1 n; rw [coeffEqDerivative_2, coeff_X]; split_ifs <;> simp

theorem derivativeIdentity_26 : derivative (diagonalEqSubmoduleZMod p) = diagonalEqSubmoduleZMod (derivative p) := by
  ext1 n; simp [coeffEqDerivative_2, coeff_derivative]

theorem coeffMemR (h : p ∈ subringInProof_36 R) : diagonalEqSubmoduleZMod p ∈ subringInProof_36 R := subringIffCoeff.2 fun i j => by
  rw [coeffEqDerivative_2, coeff_derivative]
  exact mul_mem (subringIffCoeff.1 h _ _) (add_mem (natCast_mem _ _) (one_mem _))

theorem derivativeMemR (h : p ∈ subringInProof_36 R) : derivative p ∈ subringInProof_36 R := by
  obtain ⟨q, rfl⟩ := h
  exact ⟨derivative q, by simp⟩

theorem evalIdentityMemSubring (h : p ∈ subringInProof_36 R) : evalIdentity_27 p ∈ subringInProof_36 R :=
  sub_mem (mul_mem (coeffMemR (coeffMemR h)) (derivativeMemR (derivativeMemR h))) (pow_mem (coeffMemR (derivativeMemR h)) _)

theorem subringMembership_56 {a : K} (h : a ∈ R) : (C (C a) : K[X][Y]) ∈ subringInProof_36 R := ⟨C (C ⟨a, h⟩), by simp⟩

theorem idealMembership_3 : (C X : K[X][Y]) ∈ subringInProof_36 R := ⟨C X, by simp⟩

theorem subringMembership_53 : (Y : K[X][Y]) ∈ subringInProof_36 R := ⟨Y, by simp⟩

theorem lamMembership_3 (hG : G ∈ subringInProof_36 R) (m : G.Monic) (h : G * q ∈ subringInProof_36 R) : q ∈ subringInProof_36 R := by
  obtain ⟨G', rfl⟩ := hG
  obtain ⟨p', e⟩ := h
  have m' : G'.Monic := (map_injective _ R.subtype_injective).monic_map_iff.2 m
  refine ⟨p' /ₘ G', ?_⟩
  simp only [coe_mapRingHom] at e m ⊢
  rw [map_divByMonic _ m', e, mul_divByMonic_cancel_left _ m]

theorem aevalAevalMemGen (h : p ∈ subringInProof_36 R) : aevalAeval f z p ∈ gen R {f, z} := by
  obtain ⟨q, rfl⟩ := h
  induction q using Polynomial.induction_on with
  | C a =>
    induction a using Polynomial.induction_on with
    | C a => simpa using algebraMapMemGen a.2
    | add a b ha hb => simpa using add_mem ha hb
    | monomial n a ih => simpa using mul_mem (algebraMapMemGen a.2) (pow_mem (genMembership (by simp)) _)
  | add a b ha hb => simpa using add_mem ha hb
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul]
    exact mul_mem ih (genMembership (by simp))

theorem valuationIdentity_17 {y : L} (h : y ∈ gen R {f, z}) : ∃ p ∈ subringInProof_36 R, aevalAeval f z p = y := by
  refine (genBound (C := (subringInProof_36 R).map (aevalAeval f z : K[X][Y] →ₐ[K] L).toRingHom)).2 ⟨fun a ha => ?_, ?_⟩ h
  · exact ⟨_, subringMembership_56 ha, by simp⟩
  · rintro _ (rfl | rfl)
    · exact ⟨_, idealMembership_3, by simp⟩
    · exact ⟨_, subringMembership_53, by simp⟩

theorem differentialEqAevalAeval (d : Derivation K L L) (p : K[X][Y]) :
    d (aevalAeval f z p) = aevalAeval f z (diagonalEqSubmoduleZMod p) * d f + aevalAeval f z (derivative p) * d z := by
  induction p using Polynomial.induction_on with
  | C a => simp [derivativeIdentity]
  | add a b ha hb => simp only [map_add, addIdentity_327, ha, hb]; ring
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, d.leibniz, ih, mulEqAdd_25 (q := Y), derivative_mul (g := Y), valueEqZero_611]
    simp only [map_add, map_mul, aevalAeval_Y, smul_eq_mul, derivative_X, map_one, map_zero]
    ring

end Arithmetic.FunctionFieldValuations.BivariateRatTheory
