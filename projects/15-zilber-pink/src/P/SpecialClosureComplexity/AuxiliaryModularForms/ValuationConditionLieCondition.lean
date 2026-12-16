import P.SpecialClosureComplexity.Eigenspaces.GeneralPosition

set_option autoImplicit false
noncomputable section
namespace PureShimura.E7
open Matrix Complex NumberField PureShimura.SpecialClosureComplexity
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction isAlgebraicIff)
open E (snocLast subfieldInProof_2 canonicalHeights_3)
open PureShimura.Lie (IsUnitCondition colIdentity)

def PrimeCoprimeCondition : Prop := ∀ (D : Dt) (l M : ℕ), l.Prime → 3 ≤ M → M.Coprime l → ∀ α ∈ subfieldInProof_2 D l M, ∀ ω ∈ W.TrdegOverCondition_2 D, α * ω = ω * α
def NumberFieldPrimeCondition_18 : Prop := ∀ (F : Type) [Field F] [NumberField F] (m : ℕ) (ω : F →+* FlipCondition m ℚ) (l : ℕ) [Fact l.Prime] (ε : FlipCondition m ℚ_[l]),
  (∀ b : 𝓞 F, ∃ A, ω b = isAlgebraicIff A) → ε ∈ Submodule.span ℚ_[l] (canonicalHeights_3 '' Set.range ω) → ε * ε = ε → MvPolynomialCardCondition_2 1 ε
def MapsToBallCondition : Prop := ∀ n (L : LieLattice n) (l : ℕ) [Fact l.Prime] (h Z : MatrixMvPolynomialCondition n ℚ_[l]) (𝔰 : adjoinFiniteDimensional n ℚ_[l]) (T lam : FlipCondition n ℚ_[l]) (e : ℕ), 0 < e →
  rangeIdentity_2 L h = ⊤ → (∀ i, ∀ v ∈ wt L h i, lam *ᵥ v = ((l : ℚ_[l]) ^ e) ^ i • v) → IsUnitCondition L T → (∀ a ∈ insert h (𝔰 : Set _), T *ᵥ a = a) →
  Z ∈ 𝔰 → IsNilpotent (ad L ℚ_[l] Z) → ∃ C : ℝ, ∀ ϑ, adjugateMatrix L ϑ → (∀ g ∈ ({ϑ, ϑ⁻¹} : Set _), g ∈ Algebra.adjoin ℚ_[l]
    (ad L ℚ_[l] '' ↑(wt L h 0 ⊓ inlEqMvPolynomial L 𝔰 ⊔ ⨆ i > 0, wt L h i))) → ∀ (B : ℕ) (s : ℚ_[l]), ‖s‖ ≤ l ^ B →
    let g := IsNilpotent.exp (s • ad L ℚ_[l] Z) * lam ^ (2 * n * B) * ϑ
    MvPolynomialCardCondition_2 C (g * T * g⁻¹)
def RangeIdentityColIdentityCondition : Prop := CharZeroCondition_5 fun {n} L K _ I => ∃ h ∈ I, rangeIdentity_2 L h = ⊤ ∧ ∃ s : Finset (MatrixMvPolynomialCondition n K), (∀ a ∈ s, a ∈ I ∧ rangeIdentity_2 L a = ⊤ ∧
  ∀ b, colIdentity L K h b = 0 → colIdentity L K a b = 0) ∧ ∀ b ∈ I, colIdentity L K h b = 0 → b ∈ Submodule.span K (s : Set _)
def MinpolySeparableCondition_3 : Prop := CharZeroCondition_5 fun {n} L K _ I => ∀ (A : FlipCondition n K), ∀ x ∈ I, (minpoly K A).Separable → ad L K x ∈ Algebra.adjoin K {A} →
  ¬ I ≤ rangeIdentity_2 L x → ∃ T ∈ Algebra.adjoin K {ad L K x}, IsUnitCondition L T ∧ IsOfFinOrder T ∧ (∀ v ∈ rangeIdentity_2 L x, T *ᵥ v = v) ∧
    ∀ 𝔫, Lie.Sub L 𝔫 → (∀ v, T *ᵥ v - v ∈ 𝔫) → I ≤ 𝔫
def CharZeroIsAlgClosedCondition_3 : Prop := ∀ (l : ℕ) [Fact l.Prime] (s : Finset (intermediateFieldInProof_12 l)), (∀ τ : intermediateFieldInProof_12 l ≃+* ℂ, ∀ c ∈ s, star (τ c) = τ c) →
  ∃ (L : snocLast) (_ : NumberField L) (_ : IsTotallyReal L) (_ : IsGalois ℚ L) (j : L →+* intermediateFieldInProof_12 l), ↑s ⊆ Set.range j
def SubfieldOverCondition : Prop := ∀ n (L : LieLattice n), ∀ x ∈ pts L, ∀ s : FlipCondition n ℂ, sᵀ * isKillingDistinct L ℂ * s = isKillingDistinct L ℂ → Commute s (ad L ℂ (comapIdentity x)) →
  Commute s (s.map star) → IsOfFinOrder s → s.map star = s
def PrimeLogCondition_2 : Prop := ∀ (L : snocLast) (σ : ℂ ≃+* ℂ) (r : ℕ), FiniteDimensional ℚ L → 0 < r →
  ∃ (p : ℕ) (v : MatrixSubmoduleArithmeticAction p), ToMonoidHomUnderTheory.affineHeightIdeal v ∧ ¬ p ∣ r ∧ ∀ a ∈ L, v.σ a = σ a
def SubalgebraExpSymCondition_2 : Prop := E.EqvSymCondition → ToMonoidHomUnderTheory.ValuationSubringComapCondition → PrimeLogCondition_2
def SubalgebraExpSymCondition : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) k y (M : ℕ), C.subalgebraInProof k y → 0 < M → ∃ k' : snocLast, k ≤ k' ∧ C.subalgebraInProof k' y ∧
  ∀ u, E.DualCondition C k' y u → expSym M (u M) 1
def ValuationConditionLieCondition : Prop := ∀ (D : Dt) U y, D.SubSubmoduleCondition U y → E.CoreConditionGeneralPosition D U → ∃ V x 𝔱, D.IntegralIdentityLogCondition V y ∧ (∀ a ∈ V, ∀ b ∈ U, ad D.L ℚ a *ᵥ b ∈ U) ∧
  x ∈ D.submoduleSubmodule V y ∧ D.IntegralIdentityLogCondition 𝔱 x ∧ D.cenImpl 𝔱 = 𝔱 ∧ 𝔱 ≤ V
end PureShimura.E7
