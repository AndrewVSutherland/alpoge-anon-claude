import P.TranscendenceValuations.FunctionFieldHeights.RelfinrankIdentity
import P.TranscendenceValuations.FunctionFieldHeights.TowerConstants
import P.TranscendenceValuations.FunctionFieldHeights.ValuationSubringSubalgebraCondition
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuationHeightToolkit
open MvPolynomial IntermediateField Filter FunctionFieldHeights ENNReal
noncomputable section

def IsAlgClosedTowerConstantsCondition_2 : Prop := ∀ (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] [IsAlgClosed Ω] (T : SubringAppAlgCoeMkData S Ω),
  (∀ β, CompletionCondition {u | ¬ T.SubmoduleLiftCondition u β}) ∨ ∃ s E m β, T.IntermediateFieldLargePosCoeMkData s E m β
def IsAlgClosedTowerConstantsCondition : Prop := ∀ t, ∃ C : ℕ, ∀ (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) (x) (σ : UltrafilterTendstoAtTopRepData) (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] [IsAlgClosed Ω]
  (T : TowerConstantsImpl S x σ Ω), S.OverValuationCondition_2 x → T.t = t → ∀ (u n : ℕ) (ι : Type) [Fintype ι] (a : ι → Ω), (∀ i, a i ∈ T.A u n) →
    σ.gam (T.e.val ∘ a) ≤ C * n * σ.gam (T.e.val ∘ T.w u)
def ValuationAlgebraMapNatTraceDualData : Prop := ∀ (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) (x) (σ : UltrafilterTendstoAtTopRepData) (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] [IsAlgClosed Ω]
  (T : TowerConstantsImpl S x σ Ω), S.OverValuationCondition_2 x → (∀ β, CompletionCondition {u | ¬ T.SubmoduleLiftCondition u β}) → ∀ (l : ℕ) (ε : ℝ≥0∞), ε ≠ 0 →
    CompletionCondition {u | ¬ σ.finiteDimensionalNeIsIntegral.mass {q | ∃ τ : Ω ≃ₐ[AlgebraicClosureCarrier] Ω, (∀ a ∈ T.polynomialMvPolynomial_6 u, τ a = a) ∧ ∃ a ∈ totalDegreeEqAeval (τ ∘ T.w (u + l)),
      T.e.val a ∉ σ.finiteDimensionalNeIsIntegral.subfieldInProof_2 q} ≤ ε * σ.gam (T.e.val ∘ T.w u)}
def IsHomogeneousAevalCondition_3 : Prop := ∀ (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) (x) (D), S.OverValuationCondition_2 x → S.IsPrimeTrdegCondition D → Hom D → ¬ S.PushLamCondition D → ∃ (i₁ : ℕ) (c : ℝ≥0∞), c ≠ 0 ∧
  ∀ (σ : UltrafilterTendstoAtTopRepData) (n : σ.I → ℕ), σ.SubringMapsCondition S.d n →
    (∀ (m : ℕ) (P : S.R), P.IsHomogeneous m → aeval (σ.fixedFieldMemIcc S x n) P = 0 → P ∈ S.I) → c * σ.gam (σ.fixedFieldMemIcc S x n) ≤
      σ.finiteDimensionalNeIsIntegral.mass {q | ∃ i ≤ i₁, ∀ P ∈ D, (σ.finiteDimensionalNeIsIntegral.O q).valuation (aeval (S.eNNRealIdentity^[i] (σ.fixedFieldMemIcc S x n)) P) < 1}
def IsAlgClosedToNatCondition : Prop := ∀ (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) (x) (σ : UltrafilterTendstoAtTopRepData) (n : σ.I → ℕ) (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] [IsAlgClosed Ω]
  (e : σ.Pt Ω) (y y' : ℤ → S.ι → Ω), S.OverValuationCondition_2 x → σ.SubringMapsCondition S.d n → S.GeneralPositionIdealCondition y → S.GeneralPositionIdealCondition y' → (∃ a, y a = y' a) →
  (∀ b i, y b i ∈ e.O ∧ e.val (y b i) = σ.fixedFieldMemIcc S x (fun j => (n j - b).toNat) i) →
  (∀ (m : ℕ) (P : S.R), P.IsHomogeneous m → aeval (σ.fixedFieldMemIcc S x n) P = 0 → P ∈ S.I) →
  (∀ b, ∀ a ∈ totalDegreeEqAeval (y' b), σ.MatrixDerivationCondition (e.val a)) → S.SubDegLowFlagData y y'
def IsAlgClosedLamCondition_3 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (S : TwoLeIdealMvPolynomialTrdegData k), S.lamInProof → ∀ (Ω : Type) [Field Ω] [Algebra k Ω]
  [IsAlgClosed Ω] (y y' : ℤ → S.ι → Ω) (O : ValuationSubring Ω) (z : ℤ → S.ι → k) (π : ℕ), S.ValuationSubringMvPolynomial y y' → Over k O →
  0 < π → (∀ b, z (b + π) = z b) → S.SubringEvalCondition_3 (z 0) →
  (∀ b i, O.valuation (y b i - algebraMap k Ω (z b i)) < 1 ∧ O.valuation (y' b i - algebraMap k Ω (z b i)) < 1) → y = y'
def KillingFormToSubmoduleCondition : Prop := ∀ (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) (x), S.OverValuationCondition_2 x → ∃ m : ℕ, 0 < m ∧ ∀ (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] [IsAlgClosed Ω]
  (y y' : ℤ → S.ι → Ω) (O : ValuationSubring Ω) (p : ℕ), p.Prime → ¬ p ∣ m → O.valuation (p : Ω) < 1 → S.ValuationSubringMvPolynomial y y' →
  (∀ b, ∃ n, ∀ i, O.valuation (y b i - algebraMap AlgebraicClosureCarrier Ω (S.eNNRealIdentity^[n] x i)) < 1 ∧
    O.valuation (y' b i - algebraMap AlgebraicClosureCarrier Ω (S.eNNRealIdentity^[n] x i)) < 1) → y = y'
def IntermediateFieldFiniteDimensional_16 : Prop := ∀ (K : IntermediateField ℚ AlgebraicClosureCarrier) [FiniteDimensional ℚ K] (O : ValuationSubring AlgebraicClosureCarrier), O ≠ ⊤ →
  ∀ (ι : Type) [Fintype ι] (G : ι → MvPolynomial ι AlgebraicClosureCarrier) (ζ : ℤ → ι → AlgebraicClosureCarrier) (N : ℕ → ℕ),
  (∀ i α, (G i).coeff α ∈ K ∧ (G i).coeff α ∈ O) → (∀ b i, eval (ζ b) (G i) = ζ (b + 1) i) →
  (∀ i, ζ 0 i ∈ K ∧ ζ 0 i ∈ O) → (∀ b i, O.valuation (ζ b i - ζ 0 i) < 1) →
  (∀ b : ℕ, {z | ∃ ρ : AlgebraicClosureCarrier ≃ₐ[K] AlgebraicClosureCarrier, (∀ a ∈ O, O.valuation (ρ a - a) < 1) ∧ z = ρ ∘ ζ (-b)}.ncard ≤ N b) →
  (∀ c r : ℕ, ∃ b, c * N (r * b) < 2 ^ b) → ∀ H : MvPolynomial ι AlgebraicClosureCarrier, {j : ℕ | eval (ζ j) H = 0}.Infinite →
    ∃ a b : ℕ, 0 < b ∧ ∀ j : ℕ, eval (ζ (a + b * j : ℕ)) H = 0

def FullConditionCondition_7 : Prop := ArithmeticUnivCondition → IsAlgClosedTowerConstantsCondition → ValuationSubringSubalgebraCondition → ValuationAlgebraMapNatTraceDualData
def FullConditionCondition_6 : Prop := ArithmeticUnivCondition → IsAlgClosedTowerConstantsCondition
def FullCondition_8 : Prop := ArithmeticUnivCondition → IsHomogeneousAevalCondition_3
def FullCondition_9 : Prop := ArithmeticUnivCondition → IsAlgClosedTowerConstantsCondition_2 → ValuationAlgebraMapNatTraceDualData → IsHomogeneousAevalCondition_3 → IsAlgClosedToNatCondition
def FullCondition_7 : Prop := IsAlgClosedLamCondition_3 → KillingFormToSubmoduleCondition
def FullCondition_10 : Prop := IsAlgClosedTowerConstantsCondition_2 → ValuationAlgebraMapNatTraceDualData → IsAlgClosedToNatCondition → KillingFormToSubmoduleCondition → IntermediateFieldFiniteDimensional_16 → ∀ S : EvenAevalIdentityValuationData AlgebraicClosureCarrier, S.IsHomogeneousEvalCondition_2
def FullCondition_4 : Prop := (∀ S : EvenAevalIdentityValuationData AlgebraicClosureCarrier, S.IsHomogeneousEvalCondition_2) → FullImpl

theorem fullInProof_2 (hV : ArithmeticUnivCondition) (c : IsAlgClosedTowerConstantsCondition_2) (s : ValuationSubringSubalgebraCondition) (a : FullConditionCondition_6) (p : FullConditionCondition_7) (w : FullCondition_8) (x : FullCondition_9) (z : IsAlgClosedLamCondition_3)
    (r : FullCondition_7) (l : IntermediateFieldFiniteDimensional_16) (t : FullCondition_10) (f : FullCondition_4) : FullImpl :=
  f (t c (p hV (a hV) s) (x hV c (p hV (a hV) s) (w hV)) (r z) l)

end
end ValuationHeightToolkit
