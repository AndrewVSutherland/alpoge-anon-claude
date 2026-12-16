import P.PureShimuraVarieties.SymplecticEmbeddings.IsKillingLieAlgebra

set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomialImpl
open Matrix
open Lie (colIdentity Sub)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def IsAlgClosedSubmoduleCondition_2 : Prop := CharZeroLieRingCondition fun F _ 𝔤 _ _ => IsAlgClosed F → ∀ m (ρ : 𝔤 →ₗ⁅F⁆ FlipCondition m F),
  (∀ x ∈ Submodule.span F {z | ∃ a r : 𝔤, (∀ b, (ρ r * ρ b).trace = 0) ∧ z = ⁅a, r⁆}, IsNilpotent (ρ x)) ∧
  ((∀ r, (∀ b, (ρ r * ρ b).trace = 0) → r = 0) → LieAlgebra.IsKilling F (LieAlgebra.derivedSeries F 𝔤 1) ∧
    IsCompl (LieAlgebra.derivedSeries F 𝔤 1) (LieAlgebra.center F 𝔤))
structure Loc {n : ℕ} (L : LieLattice n) (ι : Type) [Fintype ι] [DecidableEq ι] (c₀ : ℕ) {K : Type} [Field K]
    (O : ValuationSubring K) (β : K) (U : subringInProof_5 n K) where
  Z : subringInProof_5 n K
  𝔢 : subringInProof_5 n K
  𝔰 : subringInProof_5 n K
  e : Fin n → FlipCondition n K
  ρ : MatrixMvPolynomialCondition n K →ₗ[K] Matrix ι ι K
  Γ : Subgroup (GL (Fin n) K × GL ι K)
  hasDerivAtGtDet : SubringIntSubmoduleIsKillingData L c₀ Z 𝔢 U 𝔰
  tor : DimFinrankCondition L O β Z 𝔰 e
  aevalIdentity : β ∈ O ∧ submonoidInProof_5 L O β 𝔢
  rep : Set.InjOn ρ U ∧ ∀ x ∈ U, (∀ x' ∈ U, ρ (colIdentity L K x x') = ρ x * ρ x' - ρ x' * ρ x) ∧ (subalgebraInProof O x → DiagonalMvPolynomialCondition O (β • ρ x)) ∧
    ((∀ a ∈ U, DiagonalMvPolynomialCondition O (ρ a) → (ρ x * ρ a).trace ∈ O) → DiagonalMvPolynomialCondition O (β • ρ x))
  grp : ∀ γ ∈ Γ, DiagonalMvPolynomialCondition O γ.1.1 ∧ DiagonalMvPolynomialCondition O γ.2.1 ∧ ∀ x ∈ U, γ.1.1 *ᵥ x ∈ U ∧ (x ∈ 𝔰 ⊔ 𝔢 → γ.1.1 *ᵥ x ∈ 𝔰 ⊔ 𝔢) ∧
    γ.2.1 * ρ x = ρ (γ.1.1 *ᵥ x) * γ.2.1
def Loc.SubmoduleSpanCondition {n : ℕ} {L : LieLattice n} {ι : Type} [Fintype ι] [DecidableEq ι] {c₀ : ℕ} {K : Type} [Field K]
    {O : ValuationSubring K} {β : K} {U : subringInProof_5 n K} (d : Loc L ι c₀ O β U) : Prop :=
  ∀ Γ' ≤ d.Γ, Γ'.relIndex d.Γ ≠ 0 → Γ'.relIndex d.Γ ≤ Fintype.card ι →
    (∃ π : K, π ≠ 0 ∧ ∀ γ ∈ d.Γ, DiagonalMvPolynomialCondition O (π⁻¹ • (γ.2.1 - 1)) → γ ∈ Γ') →
    ∀ x ∈ U, DiagonalMvPolynomialCondition O (d.ρ x) → β • d.ρ x ∈ Submodule.span O ((·.2.1) '' (Γ' : Set (GL (Fin n) K × GL ι K)))
def FrameConditionCondition : Prop := ∀ n (L : LieLattice n) (ι : Type) [Fintype ι] [DecidableEq ι] (c₀ : ℕ), (pts L).Nonempty → ∃ c : ℕ,
  ∀ (O : ValuationSubring ℂ) β U (d : Loc L ι c₀ O β U), d.SubmoduleSpanCondition → submonoidInProof_5 L O ((c.factorial * β) ^ c) U

end PureShimura.BinaryPolynomialImpl
