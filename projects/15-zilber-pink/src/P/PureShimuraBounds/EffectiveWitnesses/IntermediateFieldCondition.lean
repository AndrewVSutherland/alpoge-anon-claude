import P.PureShimuraBounds.ZariskiClosureBounds.ExplicitInequalities
import P.PureShimuraBounds.SpreadingOutSubrings.LiePlaceMaxCondition
import P.PadicFrobeniusMethod.WeightSupportedMatrices.MvPowerSeriesTop
import P.PadicFrobeniusMethod.WeightSupportedMatrices.IsNilpotentExpEqSum

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.EffectiveWitnesses
open Matrix PureShimura PureShimura.PadicFrobenius PureShimura.PowerSeriesExpansions
open PureShimura.SubgroupZModCondition (MatrixSubmoduleArithmeticAction)

def subgroupInProof_8 (R : ℕ) {D : Dt} {C : D.BaseBaseIsAlgebraicYData} (g : subgroupInProof_12 D C) : Prop := mvPowerSeries_3 D R ∧ C.r 3 ≤ R ∧ MatrixDerivationCondition g.s.L R ∧ MatrixDerivationCondition g.H₀.L R ∧
  (∀ i j, IsAlgebraicSubringCondition R (g.P₀ i j)) ∧ g.N₀ ≤ R ∧ ∀ a ∈ g.𝒢, PureShimuraBounds.C.MatrixAttributeFromColsData R a
variable (F : ℕ → ℕ)
def TopSubgroupCondition (S : EvenAevalIdentityValuationData) : Prop := ∀ D R, mvPowerSeries_3 D R → Top.CastAddCondition D → ∃ (g : subgroupInProof_12 D (S.C D)) (ζ : ℂ), subgroupInProof_8 (F R) g ∧ IsAlgebraicSubringCondition (F R) ζ ∧
  ∀ (p : ℕ) [Fact p.Prime] (v : MatrixSubmoduleArithmeticAction p), F R < p → ToMonoidHomUnderTheory.affineHeightIdeal v → v.σ ζ = ζ → ∃ e : padicAlgCl D (S.C D) p, e.v = v ∧ e.tosubgroupInProof_12 = g
def SubmoduleMatrixCondition_4 : Prop := ∀ (σ τ : Type) [Fintype σ] [Fintype τ] R (x : σ → ℂ) (z : τ → ℂ) (X : ℝ), ContainsSpecialLinearImpl R → Fintype.card σ ≤ R → 2 ≤ X →
  (∀ i, TrdegGeneralTypeCondition X (x i)) → SubmoduleMatrixCondition ℂ R x z → ∀ i, TrdegGeneralTypeCondition (X ^ A 1 R) (z i)
def NumberFieldCardCondition_11 : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] R (𝓡 : Set (MvPolynomial (κ ⊕ κ') ℚ)), ContainsSpecialLinearImpl R → Fintype.card κ ≤ R →
  Fintype.card κ' ≤ R → (∀ f ∈ 𝓡, matrixInProof_9 R f) → ∀ (x : κ → ℂ) (k : H.snocLast) (X : ℝ), FiniteDimensional ℚ k → 2 ≤ X →
  (∀ i, x i ∈ k ∧ TrdegGeneralTypeCondition X (x i)) → (∃ z : κ' → ℂ, ∀ f ∈ 𝓡, MvPolynomial.aeval (Sum.elim x z) f = 0) →
  ∃ (z : κ' → ℂ) (k' : H.snocLast), k ≤ k' ∧ FiniteDimensional ℚ k' ∧ Module.finrank ℚ k' ≤ A 3 R * Module.finrank ℚ k ∧
    (∀ i, z i ∈ k' ∧ TrdegGeneralTypeCondition (X ^ A 3 R) (z i)) ∧ ∀ f ∈ 𝓡, MvPolynomial.aeval (Sum.elim x z) f = 0
def SubmoduleCharZeroCondition (Q : ∀ {D : Dt} {C : D.BaseBaseIsAlgebraicYData} (s : submoduleInProof_7) {K N}, matrixInProof_3.DomIsDomainIsUnitSubringData C s.s K N → ℕ → Prop) : Prop :=
  ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) (s : submoduleInProof_7) K N (g : matrixInProof_3.DomIsDomainIsUnitSubringData C s.s K N) R, FiniteDimensional ℚ K → ContainsSpecialLinearImpl R → C.r 3 ≤ R → MatrixDerivationCondition s.s.L R → Q s g R
def FamIsAlgClosedCondition : Prop := SubmoduleCharZeroCondition fun _ _ _ g R => ∀ n (υ : Fin n → g.R), PureShimuraBounds.C.MatrixRootCondition R υ → (∀ l, PureShimuraBounds.C.AnalyticOnNhdBallMapsToKroneckerData R υ (g.f l)) →
  ∀ x : g.R →+* ℂ, SubmoduleMatrixCondition ℂ (A 4 R) (x ∘ g.f) (x ∘ υ)
def SubfieldSubringCondition : Prop := SubmoduleCharZeroCondition fun {_ C} _ _ _ g R => ∀ ζ : ℂ, PureShimuraBounds.C.MatrixAttributeFromColsData R g → IsAlgebraicSubringCondition R ζ → ∃ n ≤ R, ∃ r : Fin n → g.R,
  (∀ S : Subring g.R, (∀ i, r i ∈ S) → ∀ a, a ∈ S) ∧ ∀ x y E k η, g.subringInProof_3 x y E → C.subalgebraInProof k y → C.DerivationMvPolynomialCondition k y η →
    ∃ k' : H.snocLast, k ≤ k' ∧ FiniteDimensional ℚ k' ∧ Module.finrank ℚ k' ≤ A 5 R * Module.finrank ℚ k ∧
      ∀ i : Option _, i.elim ζ (x ∘ r) ∈ k' ∧ TrdegGeneralTypeCondition (A 5 R * (η + 1)) (i.elim ζ (x ∘ r))
def MvPowerSeriesDegreeCondition : Prop := SubmoduleCharZeroCondition fun s K _ g R => ∀ d J, PureShimuraBounds.C.MatrixAttributeFromColsData R g → d ≤ R → J ≤ R →
  ∀ (X : ℝ) (x : g.R →+* ℂ) (ψ : g.R →+* MvPowerSeries (Fin d) ℂ) (W : MatrixMvPolynomialCondition s.s.N (MvPowerSeries (Fin d) ℂ)), 2 ≤ X →
    (∀ a, x (g.o a) = (a : K)) → BaseIntNotPairCases (d := d) s g x ψ W →
    (∀ j (ν : _ →₀ ℕ), ν.degree ≤ J → TrdegGeneralTypeCondition X ((ψ (g.f j)).coeff ν)) → ∀ i (ν : _ →₀ ℕ), ν.degree ≤ J → TrdegGeneralTypeCondition (X ^ A 7 R) ((W i).coeff ν)
def IntermediateFieldCondition : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) (g : subgroupInProof_12 D C) R, subgroupInProof_8 R g → ∀ (q : ℕ) [Fact q.Prime], F R < q → ∀ a b : (FlipCondition D.n ℚ_[q])ˣ,
  (∀ x ∈ ({a, b} : Set _), x.1.map (algebraMap _ (PadicAlgCl q)) ∈ PureShimura.PadicFrobenius.B.U D.L (PadicAlgCl q)) → (a * b * a⁻¹ * b⁻¹).1 ∈ PureShimura.PadicFrobenius.B.U D.L ℚ_[q]

end PureShimuraBounds.EffectiveWitnesses
