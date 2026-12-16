import P.PureShimuraVarieties.LieLattices.ContainsSpecialLinear2
import P.PureShimuraVarieties.LieLattices.Std

set_option autoImplicit false
noncomputable section
namespace PureShimura.ToMonoidHomUnderTheory
open Matrix Complex Dt NumberField
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction TrdegOverCondition_2 natDegreeBound SingleSubmoduleSpanCoprimeData)
open MulFinTwoEtaFinTwoTheory (ValuationCondition SubmoduleParSubalgebraMatrixBindData subringInProof_5 CoeffEvalCondition)

def affineHeightIdeal {p : ℕ} (v : MatrixSubmoduleArithmeticAction p) : Prop := ∃ (_ : Fact p.Prime) (j : ℂ ≃+* ℂ_[p]), ∀ a, v.ν a = ‖j a‖
def ValuationSubringComapCondition : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
  (τ : L →+* ℂ) (σ : L ≃ₐ[K] L) (p : ℕ) (Q : Ideal (𝓞 L)), p.Prime → ¬ (p : ℤ) ∣ discr L → Q.IsMaximal →
  Ideal.absNorm (Q.under (𝓞 K)) = p → IsArithFrobAt (𝓞 K) σ Q → ∃ v : MatrixSubmoduleArithmeticAction p, affineHeightIdeal v ∧ (∀ a, v.σ (τ a) = τ (σ a)) ∧
    (∀ a : 𝓞 L, v.ν (τ a) < 1 ↔ a ∈ Q) ∧ ∀ (a : K) (ε : ℝ), 0 < ε → ∃ q : ℚ, v.ν (τ (algebraMap K L a) - q) < ε
def PrimeTopCondition (S : EvenAevalIdentityValuationData) : Prop := ∀ D, Top.CastAddCondition D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∃ (c c' : ℕ) (ζ : ℂ), 0 < c ∧
  IsAlgebraic ℚ ζ ∧ ∀ p (v : MatrixSubmoduleArithmeticAction p) y γ, affineHeightIdeal v → subringInProof_5 D r₀ y → expSym r₀ (γ r₀) 1 → c' < p → v.σ ζ = ζ → ValuationCondition (S.C D) v y →
    (S.C D).SrcTgtCoreConditionToRData v.σ y y γ →
    ∃ E e x w 𝔱 δ₀ δ, SubmoduleParSubalgebraMatrixBindData (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ natDegreeBound c p ∧ TrdegOverCondition_2 p (p ^ c') γ w δ
def BoxSubmoduleCondition (S : EvenAevalIdentityValuationData) : Prop := NumberFieldDifferentiableOnCondition → ∀ D, Top.CastAddCondition D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∃ c c' : ℕ, 0 < c ∧
  ∀ y k η U (t : MatrixMvPolynomialCondition D.n ℤ) (B : ℕ), subringInProof_5 D r₀ y → (S.C D).subalgebraInProof k y → (S.C D).DerivationMvPolynomialCondition k y η → D.IntegralIdentityLogCondition U y → D.MatrixSubmoduleCondition U B →
  (∀ i, |t i| ≤ B) → zeroLocusGt t ∈ U → (∀ a ∈ U, ad D.L ℚ (zeroLocusGt t) *ᵥ a = 0) →
  (∀ a ∈ U, (∀ a' ∈ U, ad D.L ℚ a *ᵥ a' = 0) → ∀ b, ad D.L ℚ (zeroLocusGt t) *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0) →
  (∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U) → let X : ℝ := Module.finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁), 0 < r ∧ Real.log r ≤ X ^ c' ∧
    Module.finrank ℚ k₁ ≤ c' * Module.finrank ℚ k ∧ Module.finrank ℚ ↥(k ⊔ k₁) ≤ c' * Module.finrank ℚ k ∧
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ discr k₁ → q ∣ r) ∧
    ∀ p (v : MatrixSubmoduleArithmeticAction p) γ, affineHeightIdeal v → ¬ p ∣ r → (∀ a ∈ k₁, v.σ a = a) → (S.C D).SrcTgtCoreConditionToRData v.σ y y γ → expSym r₀ (γ r₀) 1 → CoeffEvalCondition r₀ γ t →
      ∃ E e x w 𝔱 δ₀ δ, SubmoduleParSubalgebraMatrixBindData (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ natDegreeBound c p ∧ (E : ℝ) ≤ (X + p) ^ c' ∧
        SubgroupZModCondition.Sub p E U t y x γ w 𝔱
theorem toSubringInProof_12 {S : EvenAevalIdentityValuationData} (h : MulFinTwoEtaFinTwoTheory.PrimeTopCondition S) : PrimeTopCondition S := fun D s r₀ _ hr =>
  let ⟨c, c', ζ, a, b, f⟩ := h D s r₀ hr
  ⟨c, c', ζ, a, b, fun p v y γ _ => f p v y γ⟩

variable {n l : ℕ} (H : SingleSubmoduleSpanCoprimeData n l) (Λ : ChevalleyGroups.LtImpl l) {R : Type} [CommRing R] (A : Subring R) (ϖ : Rˣ)
def AddMonoidAlgebraCondition (μ : Fin l → ℤ) (b : FlipCondition n R) : Prop := ∃ k ∈ ChevalleyGroups.G H Λ A, ∃ k' ∈ ChevalleyGroups.G H Λ A, b = k * H.finrankEqSubmodule μ ϖ * k'
def intermediateFieldInProof_12 (ν : Fin l → ℤ) (k : FlipCondition n R) : Prop := k ∈ ChevalleyGroups.G H Λ A ∧ H.finrankEqSubmodule (-ν) ϖ * k * H.finrankEqSubmodule ν ϖ ∈ ChevalleyGroups.G H Λ A
def DifferentiableAnalyticAtCondition : Prop := ChevalleyGroups.ForAllDataInProof fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) ϖ, ChevalleyGroups.IsNoetherianRingMaximalIdeal O ϖ → ChevalleyGroups.SubringLamCondition c O.toSubring →
  ∀ μ ν b, (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → AddMonoidAlgebraCondition H Λ O.toSubring ϖ μ b →
    AddMonoidAlgebraCondition H Λ O.toSubring ϖ μ (H.finrankEqSubmodule (-ν) ϖ * b * H.finrankEqSubmodule ν ϖ) → ∃ μ' k₀ k k',
      (∃ w ∈ ChevalleyGroups.G H Λ O.toSubring, ∀ u, w * H.finrankEqSubmodule μ u = H.finrankEqSubmodule μ' u * w) ∧ intermediateFieldInProof_12 H Λ O.toSubring ϖ ν k₀ ∧
      intermediateFieldInProof_12 H Λ O.toSubring ϖ (ν + μ') k ∧ intermediateFieldInProof_12 H Λ O.toSubring ϖ ν k' ∧ b = k₀ * k * H.finrankEqSubmodule μ' ϖ * k'
def SubalgebraForAllDataCondition : Prop := ChevalleyGroups.ForAllDataInProof fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) (ϖ : Fˣ), ϖ.1 ∈ O →
  ChevalleyGroups.SubringLamCondition c O.toSubring → ∀ ν k, intermediateFieldInProof_12 H Λ O.toSubring ϖ ν k → ∃ B : FlipCondition _ (Polynomial F),
    (∀ i j, (B i j).natDegree ≤ c) ∧ B.map (Polynomial.eval 0) = k ∧ B.map (Polynomial.eval 1) ∈ ChevalleyGroups.T H O.toSubring ∧
    intermediateFieldInProof_12 H Λ (Polynomial.mapRingHom O.subtype).range (Units.map (Polynomial.C : F →+* Polynomial F).toMonoidHom ϖ) ν B

end PureShimura.ToMonoidHomUnderTheory
