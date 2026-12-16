module
public import P.EffectiveHeightBounds.FueterPolyaRationalCase.Closed

@[expose] public section

noncomputable section
namespace Arithmetic.Deduction.RationalValues
open Polynomial IntermediateField

namespace BinaryPolynomialNatDegreeCondition_2

section Construction

local instance (priority := 10000) localPriority_2 : Algebra ℚ E := OreLocalization.instAlgebra

theorem coeffEqDerivative_2 (g : BinaryPolynomialImpl) (n : ℕ) : (diagonalEqSubmoduleZMod g).coeff n = derivative (g.coeff n) := by
  rw [diagonalEqSubmoduleZMod, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

theorem oneIdentity_368 : diagonalEqSubmoduleZMod (C X) = 1 := by
  ext n : 1
  rw [coeffEqDerivative_2, coeff_C, coeff_one]
  split_ifs <;> simp

def derivationBinaryPolynomial_2 : Derivation ℚ BinaryPolynomialImpl BinaryPolynomialImpl :=
  Derivation.mk'
    { toFun := diagonalEqSubmoduleZMod
      map_add' := fun a b => by ext n : 1; simp [coeffEqDerivative_2]
      map_smul' := fun q a => by ext n : 1; simp [coeffEqDerivative_2] }
    (fun a b => by
      rw [smul_eq_mul, smul_eq_mul, mul_comm b]
      ext n : 1
      simp only [LinearMap.coe_mk, AddHom.coe_mk, coeffEqDerivative_2, coeff_mul, coeff_add, map_sum,
        derivative_mul, Finset.sum_add_distrib]
      rw [add_comm])

def derivationBinaryPolynomial : Derivation ℚ BinaryPolynomialImpl BinaryPolynomialImpl := (derivative' : Derivation ℚ[X] BinaryPolynomialImpl BinaryPolynomialImpl).restrictScalars ℚ

theorem derivativeIdentity_36 (g : BinaryPolynomialImpl) : derivationBinaryPolynomial g = derivative g := rfl

def castSuccEqLast (d : Derivation ℚ BinaryPolynomialImpl BinaryPolynomialImpl) : Derivation ℚ E E :=
  (((Algebra.linearMap BinaryPolynomialImpl E).compDer d).liftKaehlerDifferential.liftBaseChange E ∘ₗ
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℚ BinaryPolynomialImpl E).symm.toLinearMap).compDer
    (KaehlerDifferential.D ℚ E)

theorem kaehlerDifferentialTensorKaehlerEq (d : Derivation ℚ BinaryPolynomialImpl BinaryPolynomialImpl) (g : BinaryPolynomialImpl) : castSuccEqLast d (ι g) = ι (d g) := by
  simp [castSuccEqLast, ι, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

def detLogIff (f : BinaryPolynomialImpl) : Derivation ℚ E E :=
  castSuccEqLast derivationBinaryPolynomial_2 - (ι (diagonalEqSubmoduleZMod f) / ι (derivative f)) • castSuccEqLast derivationBinaryPolynomial

theorem derivativeIdentity_59 (f g : BinaryPolynomialImpl) :
    detLogIff f (ι g) = ι (diagonalEqSubmoduleZMod g) - ι (diagonalEqSubmoduleZMod f) / ι (derivative f) * ι (derivative g) := by
  simp [detLogIff, kaehlerDifferentialTensorKaehlerEq, derivationBinaryPolynomial_2, derivativeIdentity_36]

end Construction

theorem existsDerivation_19 {a₁ a₂ : Algebra ℚ E} {m₁ m₂ : Module ℚ E}
    (D : @Derivation ℚ E E _ _ _ a₁ _ m₁) :
    ∃ D' : @Derivation ℚ E E _ _ _ a₂ _ m₂, ∀ z, D' z = D z := by
  obtain rfl : a₁ = a₂ := Subsingleton.elim _ _
  obtain rfl : m₁ = m₂ := Subsingleton.elim _ _
  exact ⟨D, fun _ => rfl⟩

def intermediateFieldInProof_25 (D : Derivation ℚ E E) : IntermediateField ℚ E where
  carrier := {z | D z = 0}
  mul_mem' {a b} ha hb := by simp_all [D.leibniz]
  one_mem' := D.map_one_eq_zero
  add_mem' {a b} ha hb := by simp_all
  zero_mem' := D.map_zero
  algebraMap_mem' q := D.map_algebraMap q
  inv_mem' a ha := by simp_all [D.leibniz_inv]

theorem valueEqZero_50 (D : Derivation ℚ E E) (k : IntermediateField ℚ E)
    (hk : ∀ c ∈ k, D c = 0) {z : E} (hz : IsAlgebraic k z) : D z = 0 := by
  let D' : Derivation k E E := Derivation.mk'
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun c a => by simp [Algebra.smul_def, D.leibniz, hk c c.2] }
    (fun a b => D.leibniz a b)
  have h := D'.map_aeval (minpoly k z) z
  rw [minpoly.aeval, D'.map_zero, smul_eq_mul] at h
  have hsep : aeval z (derivative (minpoly k z)) ≠ 0 :=
    (minpoly.irreducible hz.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval k z)
  exact (mul_eq_zero.mp h.symm).resolve_left hsep

theorem trdegIdentity_9 : Algebra.trdeg ℚ E = 2 := by
  have : FaithfulSMul BinaryPolynomialImpl E :=
    (faithfulSMul_iff_algebraMap_injective BinaryPolynomialImpl E).mpr (IsFractionRing.injective BinaryPolynomialImpl E)
  have h1 : Algebra.trdeg ℚ BinaryPolynomialImpl = 2 := by
    rw [← trdeg_add_eq ℚ ℚ[X] (A := BinaryPolynomialImpl), Polynomial.trdeg_of_isDomain,
      Polynomial.trdeg_of_isDomain]
    norm_num
  have h2 : Algebra.trdeg BinaryPolynomialImpl E = 0 := by
    have := IsLocalization.isAlgebraic (S := E) (nonZeroDivisors BinaryPolynomialImpl)
    exact trdeg_eq_zero
  have : @IsScalarTower ℚ BinaryPolynomialImpl E _ Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  rw [← trdeg_add_eq ℚ BinaryPolynomialImpl (A := E), h1, h2, add_zero]

theorem transcendentalInProof_38 (f : BinaryPolynomialImpl) (hf : ι (derivative f) ≠ 0) : Transcendental ℚ (ι f) := by
  intro h
  obtain ⟨algebraMapIdentity_8, hDy⟩ := existsDerivation_19 (a₂ := DivisionRing.toRatAlgebra)
    (m₂ := OreLocalization.instModuleOfIsScalarTower) (castSuccEqLast derivationBinaryPolynomial)
  have h0 := valueEqZero_50 algebraMapIdentity_8 ⊥
    (fun c hc => by obtain ⟨q, rfl⟩ := mem_bot.mp hc; exact Derivation.map_algebraMap _ q)
    (h.extendScalars (algebraMap ℚ (⊥ : IntermediateField ℚ E)).injective)
  rw [hDy, kaehlerDifferentialTensorKaehlerEq] at h0
  exact hf h0

end BinaryPolynomialNatDegreeCondition_2

open BinaryPolynomialNatDegreeCondition_2 in
theorem derivationSubalgebraOpens : BinaryPolynomialNatDegreeCondition_2 := by
  intro f hf hc
  have hfy : derivative f ≠ 0 := fun h => by
    have := derivative_eq_zero.mp h
    omega
  have hDerivativeDistinct_8 : ι (derivative f) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective BinaryPolynomialImpl E)).mpr hfy
  obtain ⟨D, hDD⟩ := existsDerivation_19 (a₂ := DivisionRing.toRatAlgebra)
    (m₂ := OreLocalization.instModuleOfIsScalarTower) (detLogIff f)
  have hD : ∀ g, D (ι g) * ι (derivative f) = ι (diagonalEqSubmoduleZMod g * derivative f - derivative g * diagonalEqSubmoduleZMod f) := by
    intro g
    rw [hDD, derivativeIdentity_59]
    have h' := hDerivativeDistinct_8
    simp only [ι, map_sub, map_mul] at h' ⊢
    field_simp
  have hDf : D (ι f) = 0 := by
    have : D (ι f) * ι (derivative f) = 0 := by
      rw [hD f]
      simp [ι, mul_comm]
    exact (mul_eq_zero.mp this).resolve_right hDerivativeDistinct_8
  have hDx : D (ι (C X)) = 1 := by
    rw [hDD, derivativeIdentity_59, oneIdentity_368, derivative_C]
    simp [ι]
  have hkerImpl : ∀ z, D z = 0 ↔ z ∈ ℚ⟮ι f⟯ := by
    intro z
    constructor
    · intro hz
      by_contra hnot
      have degreeOfInProof_3 : ¬ IsAlgebraic ℚ⟮ι f⟯ z := fun h => hnot (hc z h)
      have hle1 : Algebra.adjoin ℚ (Set.range fun _ : Unit => ι f) ≤ ℚ⟮ι f⟯.toSubalgebra :=
        Algebra.adjoin_le (by rintro _ ⟨_, rfl⟩; exact mem_adjoin_simple_self ℚ (ι f))
      have hind : AlgebraicIndependent ℚ (fun o : Option Unit => o.elim z fun _ => ι f) :=
        AlgebraicIndependent.option_iff.mpr
          ⟨algebraicIndependent_unique_type_iff.mpr (transcendentalInProof_38 f hDerivativeDistinct_8),
            fun h => degreeOfInProof_3 (h.tower_top_of_subalgebra_le hle1)⟩
      have hb := hind.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [trdegIdentity_9]; simp)
      have halg := hb.isAlgebraic
      have hle : Algebra.adjoin ℚ (Set.range fun o : Option Unit => o.elim z fun _ => ι f) ≤
          (intermediateFieldInProof_25 D).toSubalgebra := by
        rw [Algebra.adjoin_le_iff]
        rintro _ ⟨o, rfl⟩
        cases o
        exacts [hz, hDf]
      have h0 := valueEqZero_50 D (intermediateFieldInProof_25 D) (fun c hc => hc)
        ((Algebra.IsAlgebraic.isAlgebraic (ι (C X))).tower_top_of_subalgebra_le hle)
      rw [hDx] at h0
      exact one_ne_zero h0
    · intro hz
      exact (adjoin_simple_le_iff.mpr hDf : ℚ⟮ι f⟯ ≤ intermediateFieldInProof_25 D) hz
  exact ⟨D, hDx, hD, hkerImpl⟩

end Arithmetic.Deduction.RationalValues
