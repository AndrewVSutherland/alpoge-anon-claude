import P.PureShimuraVarieties.SymplecticEmbeddings.CoreConditionSubmoduleCondition
import P.PureShimuraVarieties.SymplecticEmbeddings.FreeAlgebraMulKroneckerMul
import P.PureShimuraVarieties.SymplecticEmbeddings.Count
import P.PureShimuraVarieties.SymplecticEmbeddings.Matrix4
import P.PureShimuraVarieties.SymplecticEmbeddings.MvPolynomialBound
import P.PureShimuraVarieties.SymplecticEmbeddings.ExistsFiniteDimensionalArithmetic

set_option autoImplicit false
noncomputable section
namespace PureShimura.SymplecticEmbeddings
open Matrix BinaryPolynomialImpl
open SiegelModularVarieties (matrixSymplecticGroup Pt idealMvPowerSeries_2 ofRealIdentity matrixInProof_17 pNeEval)
open E (snocLast)

section
variable {D : Dt} {g : ℕ} (y : MatrixMvPolynomialCondition D.n ℝ) (U : CoeffConstantZeroCondition D.n) (ρ : MatrixMvPolynomialCondition D.n ℚ →ₗ[ℚ] matrixSymplecticGroup g ℚ) (τ : Pt g) (i : matrixSymplecticGroup g ℚ)
abbrev subalgebraInProof_20 : Subalgebra ℚ (matrixSymplecticGroup g ℚ) := Algebra.adjoin ℚ (insert i (ρ '' U))
abbrev rulesImpl : Subalgebra ℚ (matrixSymplecticGroup g ℚ) := Subalgebra.centralizer ℚ (insert i (ρ '' U))
abbrev submoduleInProof_103 (K : Type) [Field K] [CharZero K] : Submodule K (MatrixMvPolynomialCondition D.n K) :=
  Submodule.span K ((fun (x : MatrixMvPolynomialCondition D.n ℚ) j => (x j : K)) '' U)
def subgroupInProof_8 (m l : ℕ) [Fact l.Prime] : Set (matrixSymplecticGroup g ℚ_[l]) := insert (matrixInProof_10 _ i)
  ((fun x => (m : ℚ_[l]) • matrixInProof_30 ρ _ x) '' {x ∈ submoduleInProof_103 U ℚ_[l] | ∀ j, x j ∈ PadicInt.subring l})
structure subringInProof_27 : Prop where
  dA : ∃ b b' : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g → matrixSymplecticGroup g ℚ, AddSubgroupCondition (subalgebraInProof_20 U ρ i).toSubmodule b b'
  powBoundInProof_14 : ∀ a ∈ rulesImpl U ρ i, (∀ c ∈ rulesImpl U ρ i, (a * c).trace = 0) → a = 0
  cBImpl : ∀ b ∈ rulesImpl U ρ i, matrixInProof_10 ℝ b * ofRealIdentity τ = ofRealIdentity τ * matrixInProof_10 ℝ b ∧ ringHomEqSupport b ∈ rulesImpl U ρ i
  valuationLtIsAlgebraic : ∀ (m l : ℕ) [Fact l.Prime], 0 < m → Algebra.adjoin ℚ_[l] (subgroupInProof_8 U ρ i m l) = bAImpl ℚ_[l] (subalgebraInProof_20 U ρ i)
structure TwoFamGenSymData (m M : ℕ) : Prop where
  un : subfieldInProof_2 y U ρ τ i
  pos : 0 < m
  int : ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ subgroupInProof_8 U ρ i m l, x ∈ subringMatrix_5 l
  supportLeLog : ∀ (l : ℕ) [Fact l.Prime], l ∣ M → ∀ ⦃x⦄, x ∈ subfieldInProof (subgroupInProof_8 U ρ i m l) → x ∈ subringMatrix_5 l
structure numberFieldHeight where
  τ : Pt g
  ρ' : MatrixMvPolynomialCondition D.n ℚ →ₗ[ℚ] matrixSymplecticGroup g ℚ
  γ : (matrixSymplecticGroup g ℚ)ˣ
  V : ∀ (l : ℕ) [Fact l.Prime], (matrixSymplecticGroup g ℚ_[l])ˣ
  w : ∀ (l : ℕ) [Fact l.Prime], (FlipCondition D.n ℚ_[l])ˣ
  re : Real D U ρ' y τ
  en : ∀ b ∈ rulesImpl U ρ i, matrixInProof_10 ℝ (γ.1 * b * γ⁻¹.1) * ofRealIdentity τ = ofRealIdentity τ * matrixInProof_10 ℝ (γ.1 * b * γ⁻¹.1) ∧
    ringHomEqSupport (γ.1 * b * γ⁻¹.1) = γ.1 * ringHomEqSupport b * γ⁻¹.1
  int : ∀ (l : ℕ) [Fact l.Prime], ((V l).1 ∈ subringMatrix_5 l ∧ (V l)⁻¹.1 ∈ subringMatrix_5 l) ∧ (w l).1 ∈ subringMatrix_5 l ∧ (w l)⁻¹.1 ∈ subringMatrix_5 l
  vb : ∀ (l : ℕ) [Fact l.Prime], ∀ b ∈ rulesImpl U ρ i, (V l).1 * matrixInProof_10 _ b = matrixInProof_10 _ (γ.1 * b * γ⁻¹.1) * (V l).1
  valuationLtOne_9 : ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ submoduleInProof_103 U ℚ_[l], ((w l).1 *ᵥ x ∈ submoduleInProof_103 U ℚ_[l] ∧ (w l)⁻¹.1 *ᵥ x ∈ submoduleInProof_103 U ℚ_[l]) ∧
    (V l).1 * matrixInProof_30 ρ _ x = matrixInProof_30 ρ' _ ((w l).1 *ᵥ x) * (V l).1
def SubalgebraMatrixSubalgebraCondition (r : ℕ) : Prop := ∀ a ∈ subalgebraMatrix (subalgebraInProof_20 U ρ i), ∀ z ∈ spectrum ℂ (matrixInProof_10 ℂ a), ValuationSubringIdealCondition r z
variable {y U ρ i} (c₁ c₂ : numberFieldHeight y U ρ i)
def subalgebraInProof_22 {K : Type} [Field K] [CharZero K] (φ : matrixSymplecticGroup g K) : Prop := (∀ x ∈ U, φ * matrixInProof_10 K (c₁.ρ' x) = matrixInProof_10 K (c₂.ρ' x) * φ) ∧
  ∀ b ∈ rulesImpl U ρ i, φ * matrixInProof_10 K (c₁.γ.1 * b * c₁.γ⁻¹.1) = matrixInProof_10 K (c₂.γ.1 * b * c₂.γ⁻¹.1) * φ
def SubalgebraEndMatrixCondition (T φ : matrixSymplecticGroup g ℚ) : Prop := subalgebraInProof_22 c₁ c₂ φ ∧ ∀ ψ, subalgebraInProof_22 c₂ c₁ ψ → (ψ * φ).trace = (ψ * T).trace
def SubalgebraCondition_21 (l : ℕ) [Fact l.Prime] : Prop := ∃ χ : (matrixSymplecticGroup g ℚ_[l])ˣ, subalgebraInProof_22 c₁ c₂ χ.1 ∧ χ.1 ∈ subringMatrix_5 l ∧ χ⁻¹.1 ∈ subringMatrix_5 l
end
def ValuationSubringPrimeCondition_7 (P : ∀ {D : Dt} {g : ℕ}, MatrixMvPolynomialCondition D.n ℝ → CoeffConstantZeroCondition D.n → (MatrixMvPolynomialCondition D.n ℚ →ₗ[ℚ] matrixSymplecticGroup g ℚ) → Pt g → matrixSymplecticGroup g ℚ → ℕ → Prop) : Prop :=
  ∀ (D : Dt) g, ∃ c : ℕ, ∀ y U ρ τ i, @P D g y U ρ τ i c

def SubmoduleMatrixCondition_6 : Prop := ∀ (D : Dt) g U ρ y (τ : Pt g), Real D U ρ y τ → ∀ x ∈ submoduleInProof_2 U,
  (matrixInProof_30 ρ ℝ x)ᵀ * matrixInProof_17 τ = -(matrixInProof_17 τ * matrixInProof_30 ρ ℝ (L.matrixInProof_21 D.L y *ᵥ x)) ∧
    ofRealIdentity τ * matrixInProof_30 ρ ℝ x - matrixInProof_30 ρ ℝ x * ofRealIdentity τ = (2 : ℝ) • matrixInProof_30 ρ ℝ (ad D.L ℝ y *ᵥ x)
def SubfieldSubringCondition_2 : Prop := ValuationSubringPrimeCondition_7 fun y U ρ τ i _ => subfieldInProof_2 y U ρ τ i → subringInProof_27 U ρ τ i
def IsOfFinOrderExpCondition : Prop := ValuationSubringPrimeCondition_7 fun {D g} y U ρ τ i _ => subfieldInProof_2 y U ρ τ i → ∀ ρ' (τ' : Pt g) i', Real D U ρ' y τ' → i' * i' = -1 →
  (∀ x ∈ U, i' * ρ' x = ρ' x * i') → ∃ α : matrixSymplecticGroup g ℚ →ₗ[ℚ] matrixSymplecticGroup g ℚ, α 1 = 1 ∧ α i = i' ∧ (∀ x ∈ U, α (ρ x) = ρ' x) ∧
    ∀ a ∈ subalgebraInProof_20 U ρ i, ∀ b ∈ subalgebraInProof_20 U ρ i, α (a * b) = α a * α b
def SubfieldCardCondition : Prop := ValuationSubringPrimeCondition_7 fun y U ρ τ i _ => subfieldInProof_2 y U ρ τ i → ∀ r, OverValuationCondition U ρ r → SubalgebraMatrixSubalgebraCondition U ρ i (2 * r)
def SubfieldCardCondition_2 : Prop := ValuationSubringPrimeCondition_7 fun {_ g} y U ρ τ i m => subfieldInProof_2 y U ρ τ i → ∀ M, 0 < M →
  ∃ ρ', ∃ τ' : Pt (4 * Fintype.card (idealMvPowerSeries_2 g)), ∃ i', TwoFamGenSymData y U ρ' τ' i' m M ∧ ∀ r, OverValuationCondition U ρ r → OverValuationCondition U ρ' r
def idealInProof_17 (S : EvenAevalIdentityValuationData) : Prop := ValuationSubringPrimeCondition_7 fun {D _} y U ρ τ i c => subfieldInProof_2 y U ρ τ i → ∀ k, (S.C D).subalgebraInProof k y → ∃ k₁ : snocLast, k ≤ k₁ ∧
  FiniteDimensional ℚ k₁ ∧ Module.finrank ℚ k₁ ≤ c * Module.finrank ℚ k ∧ ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k₁, σ a = a) →
    ∃ (d : numberFieldHeight y U ρ i) (v : _), SiegelModularVarieties.SrcTgtCoreConditionToRData σ τ d.τ v
def IsHomogeneousAevalCondition : Prop := ValuationSubringPrimeCondition_7 fun {D _} y U ρ τ i c => ∀ m M N, TwoFamGenSymData y U ρ τ i m M → D.MatrixSubmoduleCondition U N → ∀ (c₁ c₂ : numberFieldHeight y U ρ i) (l : ℕ)
  [Fact l.Prime], ¬l ∣ c.factorial * m * N → ∀ T, EvalElimCondition T → ∃ φ, SubalgebraEndMatrixCondition c₁ c₂ T φ ∧ matrixInProof_10 ℚ_[l] φ ∈ subringMatrix_5 l
def ContainsSpecialLinearCardCondition_2 : Prop := ValuationSubringPrimeCondition_7 fun {_ g} y U ρ τ i c => subfieldInProof_2 y U ρ τ i → ∃ f : numberFieldHeight y U ρ i → Fin c, ∀ c₁ c₂, f c₁ = f c₂ →
  (∃ φ : (matrixSymplecticGroup g ℚ)ˣ, subalgebraInProof_22 c₁ c₂ φ.1) ∧ ∀ φ, subalgebraInProof_22 c₁ c₂ φ → matrixInProof_10 ℝ φ * ofRealIdentity c₁.τ = ofRealIdentity c₂.τ * matrixInProof_10 ℝ φ
def MvPolynomialBallCondition : Prop := ValuationSubringPrimeCondition_7 fun {_ g} y U ρ τ i c => ∀ m M, TwoFamGenSymData y U ρ τ i m M → ∀ (l : ℕ) [Fact l.Prime], l ∣ M →
  (∃ f : numberFieldHeight y U ρ i → Fin c, ∀ c₁ c₂, f c₁ = f c₂ → (∃ φ : (matrixSymplecticGroup g ℚ)ˣ, subalgebraInProof_22 c₁ c₂ φ.1) → SubalgebraCondition_21 c₁ c₂ l) ∧
    ∀ r, SubalgebraMatrixSubalgebraCondition U ρ i r → ∀ (c₁ c₂ : numberFieldHeight y U ρ i) T φ, SubalgebraCondition_21 c₁ c₂ l → EvalElimCondition T → SubalgebraEndMatrixCondition c₁ c₂ T φ →
      matrixInProof_10 ℚ_[l] (((c.factorial * r : ℕ) : ℚ) • φ) ∈ subringMatrix_5 l

end PureShimura.SymplecticEmbeddings
