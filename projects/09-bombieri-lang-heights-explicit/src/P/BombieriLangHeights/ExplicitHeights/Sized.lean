module
public import P.BombieriLangHeights.ExplicitHeights.Regular

@[expose] public section

noncomputable section
namespace Arithmetic.ExplicitHeights.LiftHeightTransferCondition
open AbcStatement NumberField MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.UltrafilterLogDerivatives

def indepInProof_9 (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (h : AlgebraicIndependent ℚ (P.x ∘ T)) :
    FieldCharZeroCharZeroQuotData where
  K := P.K
  τ := Fin P.n
  y := P.x ∘ T
  indep := h

structure SizedImpl (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (g₁ m k : ℕ) {t N : ℕ} (u : Fin t → P.K)
    (f : Fin N → P.K) : Prop where
  card : P.n + P.M + 2 * t + t ^ P.n + 2 ≤ g₁
  coord : ∀ b, AlgOfSize g₁ (P.x ∘ T) (P.x b) ∧ AlgOfSize g₁ (P.x ∘ T) (P.x b)⁻¹
  ratio : ∀ i b, AlgOfSize g₁ (P.x ∘ T) (P.x i / P.x b)
  unit : ∀ l, AlgOfSize g₁ (P.x ∘ T) (u l) ∧ AlgOfSize g₁ (P.x ∘ T) (u l)⁻¹
  jac : ∀ I I' : Fin P.n → Fin t, AlgOfSize g₁ (P.x ∘ T) (P.matrixDet (u ∘ I)) ∧
    AlgOfSize g₁ (P.x ∘ T) (P.matrixDet (u ∘ I))⁻¹ ∧
    AlgOfSize g₁ (P.x ∘ T) (P.matrixDet (u ∘ I') / P.matrixDet (u ∘ I))
  form : ∀ j b, AlgOfSize g₁ (P.x ∘ T) (aeval (fun i => P.x i / P.x b) (P.g j)) ∧
    AlgOfSize g₁ (P.x ∘ T) (aeval (fun i => P.x i / P.x b) (P.g j))⁻¹
  sec : ∀ i, AlgOfSize g₁ (P.x ∘ T) (f i) ∧ AlgOfSize g₁ (P.x ∘ T) (f i)⁻¹
  quot : ∀ (I : Fin P.n → Fin t) b i,
    AlgOfSize g₁ (P.x ∘ T) (P.x b ^ k * P.matrixDet (u ∘ I) ^ m / f i)

end Arithmetic.ExplicitHeights.LiftHeightTransferCondition
