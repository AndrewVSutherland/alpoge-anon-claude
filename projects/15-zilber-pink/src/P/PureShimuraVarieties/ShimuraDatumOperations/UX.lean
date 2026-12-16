import P.PureShimuraVarieties.LieLattices.GeneralPosition
import P.SiegelThetaBounds.IntegralClosureBounds.ForAllData

set_option autoImplicit false
noncomputable section
namespace PureShimura.H
open Matrix Complex MvPolynomial PureShimura.Dt
abbrev countableAlgebraicNumbers {n : ℕ} (γ : FlipCondition n ℤ) : FlipCondition n ℚ := γ.map Int.cast

def BaseConditionMvPolynomialCondition : Prop := BaseCondition fun D M _ _ θ => (∀ x ∈ D.X, ∀ P : MvPolynomial (Fin D.n) ℂ,
    (∀ γ ∈ D.subMembership M, eval (D.co D.y₀ (arithmeticAction γ x)) P = 0) → ∀ y ∈ D.X, eval (D.co D.y₀ y) P = 0) ∧
  ∀ W, SiegelModularVarieties.F.Subvariety D.X (SiegelModularVarieties.F.isHomogeneousIdentity θ) W → ∃ (B : Set (MatrixMvPolynomialCondition D.n ℝ)) (h : MatrixMvPolynomialCondition D.n ℝ → ℂ) (U : CoeffConstantZeroCondition D.n), B ⊆ W ∧ h ∈ SiegelModularVarieties.F.isHomogeneousIdentity θ ∧
    (∃ y ∈ W, h y ≠ 0) ∧ (∀ y ∈ W, h y ≠ 0 → y ∈ fixedFieldMemIcc (D.subMembership M) B) ∧
    (∀ f f', D.OpensDifferentiableAtToMulData f → D.OpensDifferentiableAtToMulData f' → (∀ y ∈ B, f y * f' y = 0) → (∀ y ∈ B, f y = 0) ∨ ∀ y ∈ B, f' y = 0) ∧
    ∀ y ∈ B, D.valuationPrimes U y ∧ B ⊆ D.submoduleSubmodule U y ∧ (∀ f, D.OpensDifferentiableAtToMulData f → (∀ᶠ x in nhdsWithin y B, f x = 0) → ∀ x ∈ B, f x = 0) ∧
      ∀ P : MvPolynomial (Fin D.n) ℂ, (∀ x ∈ B, eval (D.co D.y₀ x) P = 0) → ∀ x ∈ D.submoduleSubmodule U y, eval (D.co D.y₀ x) P = 0
def UniformBoundsGeneralPosition : Prop := ∀ (D : Dt) (c : D.IsCompactIndLinearIndependentYData), ∃ π : Fin 5 → FlipCondition D.n ℚ, (∀ j, π 4 *ᵥ zeroLocusGt (c.N j) = zeroLocusGt (c.N j)) ∧
  (∀ a b, π a * π b = if a = b then π a else 0) ∧ ∑ a, π a = 1 ∧
  ∀ s : ℚ, 0 < s → D.subsemiringDep D (∑ a : Fin 5, s ^ (2 - (a.val : ℤ)) • π a)
def BaseExpCondition_2 : Prop := ∀ (D : Dt) (κ : Type) [Fintype κ] (θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) 𝒯, D.Base 3 θ 𝒯 → ∀ c : D.IsCompactIndLinearIndependentYData,
  ∃ C : ℝ, ∀ y ∈ c.set, Real.exp (-(C * (1 + ‖y‖))) ≤ castSubsemiringDep D θ 𝒯 y
def SubringPrimeCondition_3 : Prop := UniformBoundsGeneralPosition → BaseExpCondition_2 → TotalDegreeIdealCondition

variable {D : Dt} (C : D.BaseBaseIsAlgebraicYData)
structure KInProof (k j l q Y : ℕ) (ζ : ℂ) (𝒜 : Set (FlipCondition D.n ℚ)) {m : ℕ} (b : Fin m → FlipCondition D.n ℚ → MatrixMvPolynomialCondition D.n ℝ → ℂ) : Prop where
  den : ∀ α ∈ 𝒜, SubalgebraEndFilterRelData D q α ∧ SubalgebraEndFilterRelData D q α⁻¹ ∧ ∀ a, D.subringInProof_4 (3 * q ^ 2) (k * j) (b a α)
  matrixEqExp : ∀ α ∈ 𝒜, ∀ γ ∈ D.subMembership 3, α * countableAlgebraicNumbers γ.1 ∈ 𝒜 ∧ countableAlgebraicNumbers γ.1 * α ∈ 𝒜 ∧ ∀ a, ∀ x ∈ D.X, b a (countableAlgebraicNumbers γ.1 * α) x = b a α x ∧
    b a α (arithmeticAction γ x) = D.castGt (γ.1.map Int.cast) x ^ (k * j) * b a (α * countableAlgebraicNumbers γ.1) x
  overSpec : ∀ σ x x' u, σ ζ = ζ → C.SrcTgtCoreConditionToRData σ x x' u → ∀ α ∈ 𝒜, ∃ β ∈ 𝒜, (∃ x'' u'', C.SrcTgtCoreConditionToRData σ (valuationStrictBound D α x) x'' u'' ∧ SrcSubMembershipConstSrcData u u'' α β) ∧
    ∀ a i, σ (b a α x / C.θ 3 x i ^ j) = b a β x' / C.θ 3 x' i ^ j
  small : ∀ a, ∃ p : Polynomial (MvPolynomial (Fin (C.r 3)) ℤ), p.Monic ∧ p.natDegree ≤ Y ∧
    (∀ e, (p.coeff e).IsHomogeneous (j * (p.natDegree - e)) ∧ ∀ ν, |(p.coeff e).coeff ν| ≤ 2 ^ Y) ∧
    ∀ α ∈ 𝒜, ∀ x ∈ D.X, p.eval₂ (aeval (C.θ 3 x)).toRingHom (b a α x) = 0
  sep : ∀ U, D.valuationPrimes U D.y₀ → ∀ α ∈ 𝒜, ∀ β ∈ 𝒜, ∀ x ∈ D.X, (∀ a, b a α x = b a β x) →
    ∃ δ ∈ D.subMembership 3, ∀ v ∈ U, β *ᵥ v = (countableAlgebraicNumbers δ.1 * α) *ᵥ v
  core : ∀ U, D.valuationPrimes U D.y₀ → ∀ w : FlipCondition D.n ℤ, IsCoprime w.det q →
    (∀ x, expSym (q ^ 2) (w * ad D.L ℤ x) (ad D.L ℤ (w *ᵥ x) * w)) →
    (∀ α ∈ 𝒜, ∀ v, zeroLocusGt v ∈ U.map α.mulVecLin → ∃ v', (α * countableAlgebraicNumbers w * α⁻¹) *ᵥ zeroLocusGt v = zeroLocusGt v') →
      D.submoduleSubmodule U D.y₀ = D.X → ∀ v, zeroLocusGt v ∈ U → ∀ i, (l : ℤ) ∣ (w *ᵥ v - v) i
def SubmoduleSubalgebraCondition_4 (S : EvenAevalIdentityValuationData) : Prop := ∀ D : Dt, ∃ (c k j m : ℕ) (ζ : ℂ), IsAlgebraic ℚ ζ ∧ (∀ i, D.subringInProof_4 3 k fun y => (S.C D).θ 3 y i) ∧
  ∀ (Z : ℕ) (N : ℤ), 2 ≤ Z → N ≠ 0 → |N| ≤ 2 ^ Z → ∃ (l q : ℕ) (𝒜 : Set (FlipCondition D.n ℚ)) (b : Fin m → _), l.Prime ∧ Z ≤ l ∧
    ¬ (l : ℤ) ∣ N ∧ l ∣ q ∧ 0 < q ∧ q ≤ Z ^ c ∧ KInProof (S.C D) k j l q (Z ^ c) ζ 𝒜 b
def YUConditionCardConditionCondition : Prop := YUCondition → BaseConditionMvPolynomialCondition → PolynomialMonicCondition_5 → N.CardCondition_2 → N.SubringExtCastGtCondition → ∀ S, SubmoduleSubalgebraCondition_4 S
def YUConditionCondition_5 : Prop := SubmoduleIsHomogeneousCondition → AnalyticAtFderivCondition → YUCondition → BaseConditionMvPolynomialCondition → TotalDegreeIdealCondition → ∀ S, NumberFieldSubalgebraCondition S
def YUConditionCondition_6 : Prop := SubmoduleIsHomogeneousCondition → AnalyticAtFderivCondition → LieDerivationCondition → CharZeroFamCondition_2 → TorCondition → YUCondition → LieValuationPrimesCondition_2 → CoreConditionSpanInsertCondition → BaseExpCondition_2 → N.ForAllDataIdealCondition_2 → N.ValueGroupValuationSubringCondition → N.CharZeroIsAlgClosedCondition_44 →
  ∀ S, SubmoduleSubalgebraCondition_4 S → ContainsSpecialLinearCondition S → SubringNumberFieldCondition_3 S
end PureShimura.H
