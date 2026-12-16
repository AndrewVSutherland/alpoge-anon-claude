module
public import P.FaltingsHeightBounds.GaussValuationResidues.ValuationFinrankCondition
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Dual.Lift
open Module Polynomial IntermediateField

namespace PrimeFinrankCondition_2

variable {E F : Type} [Field E] [Field F] [Algebra E F]

theorem yMemRange_3 {l : ℕ} (σ : F ≃ₐ[E] F) (hl : l.Prime) (hd : finrank E F = l) (hσ : σ ≠ 1) :
    orderOf σ = l ∧ ∀ y : F, σ y = y → y ∈ Set.range (algebraMap E F) := by
  have : FiniteDimensional E F := Module.finite_of_finrank_pos (hd ▸ hl.pos)
  set K := fixedField (Subgroup.zpowers σ) with hK
  have hKLeF : finrank K F = orderOf σ := by
    rw [hK, finrank_fixedField_eq_card, Nat.card_zpowers]
  have htower := Module.finrank_mul_finrank E K F
  rw [hKLeF, hd] at htower
  have hdvd : orderOf σ ∣ l := ⟨finrank E K, by rw [← htower, mul_comm]⟩
  have hNeInProof : orderOf σ ≠ 1 := fun h => hσ (orderOf_eq_one_iff.mp h)
  have hordImpl : orderOf σ = l := (hl.eq_one_or_self_of_dvd _ hdvd).resolve_left hNeInProof
  refine ⟨hordImpl, fun y hy => ?_⟩
  have hBoundedDegreeMemUniv : finrank E K = 1 := by
    rw [hordImpl] at htower
    exact Nat.eq_of_mul_eq_mul_right hl.pos (by rw [one_mul]; exact htower)
  have hbot : K = ⊥ := finrank_eq_one_iff.mp hBoundedDegreeMemUniv
  have hIsIntegralIdentity : y ∈ K := by
    rw [hK, mem_fixedField_iff]
    intro τ hτ
    have hpowImpl : ∀ n : ℕ, (σ ^ n) y = y := by
      intro n
      induction n with
      | zero => simp
      | succ i ih => rw [pow_succ, AlgEquiv.mul_apply, hy, ih]
    obtain ⟨n, rfl⟩ := mem_powers_iff_mem_zpowers.mpr hτ
    exact hpowImpl n
  rw [hbot] at hIsIntegralIdentity
  exact mem_bot.mp hIsIntegralIdentity

end PrimeFinrankCondition_2

public theorem finiteDimensionalFiniteOfFinrank : PrimeFinrankCondition_2 := by
  intro E F _ _ _ _ _ _ l σ hl hd hσ
  have : FiniteDimensional E F := Module.finite_of_finrank_pos (hd ▸ hl.pos)
  obtain ⟨hordImpl, hfix⟩ := PrimeFinrankCondition_2.yMemRange_3 σ hl hd hσ
  haveI : NeZero (l : AlgebraicClosureCarrier) := ⟨Nat.cast_ne_zero.mpr hl.ne_zero⟩
  obtain ⟨ζ, hIsAlgClosedExistsRoot⟩ := IsAlgClosed.exists_root (cyclotomic l AlgebraicClosureCarrier) (degree_cyclotomic_pos l AlgebraicClosureCarrier hl.pos).ne'
  have hζ : IsPrimitiveRoot ζ l := isRoot_cyclotomic_iff.mp hIsAlgClosedExistsRoot
  have hIsPrimitiveRootEqMapOfInjective_2 : IsPrimitiveRoot (algebraMap AlgebraicClosureCarrier E ζ) l := hζ.map_of_injective (algebraMap AlgebraicClosureCarrier E).injective
  have oneLeExpExp : IsRoot (minpoly E σ.toLinearMap) (algebraMap AlgebraicClosureCarrier E ζ) := by
    rw [minpoly_algEquiv_toLinearMap σ (isOfFinOrder_of_finite σ), hordImpl]
    simp [hIsPrimitiveRootEqMapOfInjective_2.pow_eq_one]
  obtain ⟨z, hz⟩ := (Module.End.hasEigenvalue_of_isRoot oneLeExpExp).exists_hasEigenvector
  have hAlgebraMapIdentity_11 : σ z = algebraMap AlgebraicClosureCarrier F ζ * z := by
    have h := hz.apply_eq_smul
    rw [AlgEquiv.toLinearMap_apply] at h
    rw [h, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
  have hz0Impl : z ≠ 0 := hz.2
  have hζ1 : ζ ≠ 1 := hζ.ne_one hl.one_lt
  refine ⟨ζ, z, hζ, hz0Impl, hAlgebraMapIdentity_11, ?_, ?_⟩
  · apply hfix
    rw [map_pow, hAlgebraMapIdentity_11, mul_pow, ← map_pow, hζ.pow_eq_one, map_one, one_mul]
  · have htower := Module.finrank_mul_finrank E E⟮z⟯ F
    rw [hd] at htower
    rcases hl.eq_one_or_self_of_dvd _ ⟨_, htower.symm⟩ with h1 | hl'
    · exfalso
      have hIntermediateFieldMembership : z ∈ (⊥ : IntermediateField E F) := finrank_eq_one_iff.mp h1 ▸ mem_adjoin_simple_self E z
      obtain ⟨e, rfl⟩ := mem_bot.mp hIntermediateFieldMembership
      rw [AlgEquiv.commutes] at hAlgebraMapIdentity_11
      have h0 : (algebraMap AlgebraicClosureCarrier F ζ - 1) * algebraMap E F e = 0 := by
        rw [sub_mul, ← hAlgebraMapIdentity_11, one_mul, sub_self]
      rcases mul_eq_zero.mp h0 with h | h
      · apply hζ1
        rw [sub_eq_zero, ← map_one (algebraMap AlgebraicClosureCarrier F)] at h
        exact (algebraMap AlgebraicClosureCarrier F).injective h
      · exact hz0Impl h
    · rw [hl'] at htower
      exact finrank_eq_one_iff_eq_top.mp (Nat.eq_of_mul_eq_mul_left hl.pos (by rw [mul_one]; exact htower))

end Arithmetic.AbelianHeights.Dual.Lift
