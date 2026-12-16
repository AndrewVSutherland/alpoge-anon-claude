import P.PadicFrobeniusMethod.SenTheory.MvPowerSeriesX

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius
open Matrix IsLocalRing
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
structure matrixInProof_24 (p ε : ℕ) (K F : Type) [Field K] [Field F] where
  ι : K →+* F
  W : ValuationSubring K
  O : ValuationSubring F
  ϖ : Kˣ
  v : Fˣ
  ζ : Fˣ
  σ : K ≃+* K
  s : F ≃+* F
  τ : F ≃+* F
  int : ∀ a, ι a ∈ O ↔ a ∈ W
  isDiscreteValuationRingNeTop : ChevalleyGroups.IsNoetherianRingMaximalIdeal W ϖ ∧ ChevalleyGroups.IsNoetherianRingMaximalIdeal O v ∧ ϖ.1 = p ∧ v.1 ^ ε = p ∧ p.Prime ∧ 0 < ε
  tendstoGtCompletion : IsAdicComplete (maximalIdeal W) W ∧ IsAdicComplete (maximalIdeal O) O ∧ IsAlgClosed (ResidueField W) ∧
    IsAlgClosed (ResidueField O)
  overSpec : (∀ a, s (ι a) = ι (σ a)) ∧ s v = v ∧ τ v = ζ * v ∧ τ ζ = ζ ∧ τ ^ ε = 1 ∧ ζ ^ ε = 1 ∧ (∀ x, τ x = x ↔ ∃ a, ι a = x) ∧
    ∀ i : ℕ, (ζ.1 ^ i - 1) / v ∈ O → ε ∣ i
  iso : ∀ x, (s x ∈ O ↔ x ∈ O) ∧ (τ x ∈ O ↔ x ∈ O) ∧ (x ∈ O → (s x - x ^ p) / v ∈ O ∧ (τ x - x) / v ∈ O ∧
    ∃ P : Polynomial W, P.eval₂ (ι.comp W.subtype) v = x)
variable {p : ℕ} (e : Loc p)
def Loc.subsemiringDep (τ : ℂ ≃+* ℂ) : Prop := ∀ a, e.v.ν (τ a) = e.v.ν a
structure Loc.SrcCompatAevalIffTgtData {ε : ℕ} {F : Subfield ℂ} (T : matrixInProof_24 p ε e.K F) : Prop where
  base : (∀ a, (T.ι a : ℂ) = a) ∧ T.W = e.W ∧ T.ϖ = e.ϖ ∧ T.σ = e.σ ∧ ∀ x : F, x ∈ T.O ↔ e.v.ν x ≤ 1
  ext : ∀ g ∈ ({T.s, T.τ} : Set (F ≃+* F)), ∃ τ, e.subsemiringDep τ ∧ ∀ x : F, (g x : ℂ) = τ x
  root : ∀ d, d ∣ ε → ∀ (Γ : Subgroup (ℂ ≃+* ℂ)) (Q : Type) [Group Q] (φ : Γ →* Q), (∀ τ, τ ∈ Γ ↔ e.subsemiringDep τ ∧ ∀ a ∈ e.K, τ a = a) →
    Nat.card Q ∣ d → ∀ x, IsAlgebraic e.K x → (∀ τ, φ τ = 1 → τ.1 x = x) → x ∈ F ∧
      (x ≠ 0 → ∃ r : ℤ, e.v.ν x = e.v.ν (T.v.1 : F) ^ ((ε / d : ℕ) * r))
def FiniteDimensionalFinrankCondition : Prop := ∀ p (e : Loc p) (F : IntermediateField e.K ℂ) (x y : ℂ), Algebra.IsAlgebraic e.K F → IsAlgebraic F x →
  Polynomial.aeval y (minpoly F x) = 0 → ∃ τ, e.subsemiringDep τ ∧ (∀ a ∈ F, τ a = a) ∧ τ x = y
def LocSubfieldCondition : Prop := ∀ p (e : Loc p) ε, 0 < ε → ε < p → ∃ (F : Subfield ℂ) (T : matrixInProof_24 p ε e.K F), e.SrcCompatAevalIffTgtData T
def SubalgebraForAllDataCondition_4 : Prop := SubringCountableCondition → FiniteDimensionalFinrankCondition → LocSubfieldCondition
def IntermediateFieldIsAlgClosed : Prop := ChevalleyGroups.ForAllDataInProof fun H c Λ => ∀ (K F : Type) [Field K] [Field F] (ι : K →+* F), ChevalleyGroups.SubringLamCondition c (⊤ : Subring K) →
  ∀ g : FlipCondition _ K, g.map ι ∈ ChevalleyGroups.G H Λ ⊤ → g ∈ ChevalleyGroups.G H Λ ⊤
def PtsTailGtCondition : Prop := ∀ s : submoduleInProof_7, ∃ ε c, 0 < ε ∧ ∀ p (e : Loc p), e.tosubmoduleInProof_7 = s → c < p → ∀ (F : Subfield ℂ) (T : matrixInProof_24 p ε e.K F), e.SrcCompatAevalIffTgtData T →
  ∀ Λ ϱ (B : ℕ), e.DimFinrankCondition Λ ϱ → (∀ i j, e.v.ν (ϱ i j) ≤ p ^ B) → ∃ t ∈ ChevalleyGroups.T e.H ⊤, ∃ realInProof_38 ∈ ChevalleyGroups.G e.H Λ (⊤ : Subring F),
    realInProof_38.map F.subtype = ϱ * t ∧ (∀ i j, (p : F) ^ (c * B) * realInProof_38 i j ∈ T.O) ∧
      ∀ g ∈ ({T.s, T.τ} : Set (F ≃+* F)), realInProof_38⁻¹ * realInProof_38.map g ∈ ChevalleyGroups.N e.H Λ T.O.toSubring
def CompleteSpaceCondition : Prop := IntermediateFieldIsAlgClosed → PtsTailGtCondition
def SubringSubCondition_3 : Prop := ChevalleyGroups.ForAllDataInProof fun H c Λ => ∀ μ, (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → ∀ (F : Type) [Field F] (O : ValuationSubring F) (v : Fˣ),
  ChevalleyGroups.IsNoetherianRingMaximalIdeal O v → ChevalleyGroups.SubringLamCondition c O.toSubring → ∀ k ∈ ChevalleyGroups.G H Λ O.toSubring, (∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → k i j / v ∈ O) →
    ∃ Z : MatrixMvPolynomialCondition _ F, SubmoduleCondition H μ Λ Z ∧ (∀ i, Z i / v ∈ O) ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (k * ex H Z)
def colIdentityMemValuationSubring {n : ℕ} {F : Type} [Field F] (O : ValuationSubring F) (v : Fˣ) (k : FlipCondition n F) : Prop := ∀ i j, (k - 1) i j / v ∈ O
def SubringPullCondition : Prop := ChevalleyGroups.ForAllDataInProof fun {n _} H c Λ => ∀ p ε (K F : Type) [Field K] [Field F] (T : matrixInProof_24 p ε K F) μ b ϱ, c + 2 * ε < p →
  (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → ToMonoidHomUnderTheory.AddMonoidAlgebraCondition H Λ T.W.toSubring T.ϖ μ b → b.map T.σ = b → ϱ ∈ ChevalleyGroups.G H Λ ⊤ →
  ϱ⁻¹ * b.map T.ι * ϱ ∈ ChevalleyGroups.T H ⊤ → (∀ g ∈ ({T.s, T.τ} : Set (F ≃+* F)), ϱ⁻¹ * ϱ.map g ∈ ChevalleyGroups.N H Λ T.O.toSubring) →
  ∃ h ∈ ChevalleyGroups.G H Λ (⊤ : Subring K), (∃ k ∈ ChevalleyGroups.G H Λ T.W.toSubring, h⁻¹ * b * h.map T.σ = k * H.finrankEqSubmodule μ T.ϖ) ∧
    (∀ i j, (p : F) * (ϱ⁻¹ * h.map T.ι) i j ∈ T.O) ∧
    (∀ j ∈ ChevalleyGroups.G H Λ (⊤ : Subring K), colIdentityMemValuationSubring T.O T.v (ϱ⁻¹ * j.map T.ι * ϱ) → h⁻¹ * j * h ∈ ChevalleyGroups.G H Λ T.W.toSubring) ∧
    h⁻¹ * h.map (T.σ ^ (n.factorial * ε.factorial * (p ^ (n.factorial * ε.factorial) - 1)) : K ≃+* K) ∈ ChevalleyGroups.G H Λ T.W.toSubring ∧
    ∃ w ∈ ChevalleyGroups.N H Λ (⊤ : Subring F), ∃ k ∈ ChevalleyGroups.G H Λ T.O.toSubring, colIdentityMemValuationSubring T.O T.v k ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf H μ ((ϱ * w)⁻¹ * h.map T.ι * k)
def SubmoduleSizeNumberFieldCondition : Prop := ChevalleyGroups.ForAllDataIsLocalRingCondition_2 → ChevalleyGroups.ForAllDataIsLocalRingCondition → SubringPullCondition
def ToSubringCondition_2 : Prop := LocSubfieldCondition → IntermediateFieldIsAlgClosed → PtsTailGtCondition → SubringSubCondition_3 → SubringPullCondition → SubMembershipValuationCondition

end PureShimura.PadicFrobenius
