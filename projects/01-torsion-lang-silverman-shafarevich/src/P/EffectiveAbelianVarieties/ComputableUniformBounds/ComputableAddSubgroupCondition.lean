import P.EffectiveAbelianVarieties.ComputableUniformBounds.ComputableCondition2
import P.EffectiveAbelianVarieties.ComputableUniformBounds.Dense

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix MvPolynomial Filter Topology

variable {g M : ℕ} {ι : Type} [Fintype ι] {f f' : (Fin g → ℂ) → ι → ℂ} {Λ Λ' : AddSubgroup (Fin g → ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

def addSubgroupInProof_3 (Ω : Matrix (Fin g) (Fin g) ℂ) : AddSubgroup (Fin g → ℂ) :=
  ((fromCols Ω (1 : Matrix (Fin g) (Fin g) ℂ)).mulVecLin.toAddMonoidHom.comp ((Int.castAddHom ℂ).compLeft _)).range

def AddSubgroupCondition_2 (Λ Λ' : AddSubgroup (Fin g → ℂ)) : Prop :=
  ∃ T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ), ∀ v, T v ∈ Λ' ↔ v ∈ Λ

structure AddSubgroupDifferentiableData (f : (Fin g → ℂ) → ι → ℂ) (Λ : AddSubgroup (Fin g → ℂ)) : Prop where
  differentiable : Differentiable ℂ f
  ne_zero : ∀ z, f z ≠ 0
  matrixIsSymm : ∀ z t (c : ℂ), fderiv ℂ f z t = c • f z → t = 0
  fibre : ∀ z w, (∃ c : ℂ, f z = c • f w) ↔ z - w ∈ Λ
  compact : ∃ K, IsCompact K ∧ ∀ z, ∃ w ∈ K, z - w ∈ Λ

def factorialInProof_6 (g : ℕ) : ℕ := 2 * ((4 ^ g + 1) * denseInProof_4 g 2).factorial

def NumberFieldDimCondition_10 (n : ℕ) (Λ : AddSubgroup (Fin g → ℂ)) : Prop := open GaloisIsCommMonObjOfIsProperOfTheory NumberField in
  ∃ (K : snocLast) (_ : NumberField K) (A : OverSpecGrpGaloisData K) (σ : K →+* ℂ) (U : _) (t : Fin (dim A) → _) (u : _ →+ Pt A σ)
    (Ω N : Matrix (Fin (dim A)) (Fin (dim A)) ℂ) (h : dim A = g), (Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n) ∧
    (∀ (w : MatrixSubmoduleArithmeticAction K) (E : RankMatrixCondition w), n < E.p → MvPolynomialSubtypeCondition A w) ∧ OpensSurjSurjectiveData (U := U) t u ∧ subringMvPolynomial Ω ∧ N.det ≠ 0 ∧
    (∀ z, u (N *ᵥ z) = 0 → z ∈ addSubgroupInProof_3 Ω) ∧ (∀ z ∈ addSubgroupInProof_3 Ω, n.factorial • u (N *ᵥ z) = 0) ∧ Λ = h ▸ u.ker

def ComputableAddSubgroupCondition : Prop := ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, ∀ g ≤ n, ∃ S : Finset (AddSubgroup (Fin g → ℂ)),
  S.card ≤ B n ∧ ∀ Λ, NumberFieldDimCondition_10 n Λ → ∃ Λ' ∈ S, AddSubgroupCondition_2 Λ Λ'

end ExplicitAbelianVarieties
