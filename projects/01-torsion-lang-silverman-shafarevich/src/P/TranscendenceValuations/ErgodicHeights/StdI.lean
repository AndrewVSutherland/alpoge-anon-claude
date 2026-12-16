import P.TranscendenceValuations.ErgodicHeights.NeBotIsPrime

set_option autoImplicit false
noncomputable section
namespace ErgodicHeights.A
open MvPolynomial MeasureTheory Filter Topology Classical
open scoped BoundedContinuousFunction ENNReal
open DynamicalSetting
def arithmeticAbelianHeights_3 {g : ℕ} (q : (Fin g → ℂ) → ℝ) : Prop := ∃ (B : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ) (l : (Fin g → ℂ) →ᵃ[ℝ] ℝ), ∀ z, q z = B z z + l z
def fderivInProof {g : ℕ} (q : (Fin g → ℂ) → ℝ) (v : Fin g → ℂ) : ℝ := q v + q (-v) + q (Complex.I • v) + q (-(Complex.I • v)) - 4 * q 0
section hom
variable {M D : ℕ} {θ : MvPolynomialIsHomogeneousAlgebraic ℂ M D} {B : Set (Fin (M + 1) → ℂ)} (H : HomogeneousImpl θ B)
def weierstrassPIdentity : Submodule ℤ (Fin H.g → ℂ) := .span ℤ (Set.range H.basis)
def IsGreatestFderivCondition (q : (Fin H.g → ℂ) → ℝ) (κ : (Fin H.g → ℂ) → Fin H.t → ℝ) : Prop := arithmeticAbelianHeights_3 q ∧ (∀ j, arithmeticAbelianHeights_3 (κ · j)) ∧ (∀ z, κ (H.φ z) = (D : ℝ) • κ z) ∧
  (∀ z u, IsGreatest {x | ∃ i, H.ϑ i z ≠ 0 ∧ x = ∑ j, H.χ i j * ((u j).re - κ z j)} (grImpl θ.F D (H.Φ (z, u)) - q z)) ∧
  (∀ i, H.ϑ i ≠ 0 → ∀ v, 0 ≤ fderivInProof (fun z => q z - ∑ j, H.χ i j * κ z j) v) ∧ (∀ v, fderivInProof q (H.φ v) = D * fderivInProof q v) ∧
  (∀ v ≠ 0, ∃ i, H.ϑ i ≠ 0 ∧ 0 < fderivInProof (fun z => q z - ∑ j, H.χ i j * κ z j) v) ∧
  ∀ z (w : Fin H.t → ℝ), w ≠ 0 → ∀ i, H.ϑ i ≠ 0 → ∃ i', H.ϑ i' z ≠ 0 ∧ ∑ j, H.χ i j * w j ≤ ∑ j, H.χ i' j * w j ∧ ∃ i'', H.ϑ i'' z ≠ 0 ∧ ∑ j, H.χ i'' j * w j < ∑ j, H.χ i' j * w j
def differentiableOnIdentity (z : Fin H.g → ℂ) : Fin (M + 1) → ℂ := fun i => if H.χ i = 0 then H.ϑ i z else 0
def aevalDistinct (o : Fin H.g → ℂ) : Set (Fin 3 → Fin (M + 1) → ℂ) := {x | ∃ (z z' : _) (c : Fin 3 → ℂ), x = ![c 0 • differentiableOnIdentity H z, c 1 • differentiableOnIdentity H z', c 2 • differentiableOnIdentity H (z - z' + o)]}
def Std : Prop := (∀ i j, 0 ≤ H.χ i j) ∧ (∀ z, differentiableOnIdentity H z ≠ 0 ∧ (∀ z' (c : ℂ), differentiableOnIdentity H z' = c • differentiableOnIdentity H z → z' - z ∈ weierstrassPIdentity H) ∧ ∀ j, ∃ i, H.χ i = Pi.single j 1 ∧ H.ϑ i z ≠ 0) ∧
  (∀ q κ, IsGreatestFderivCondition H q κ → ∀ z, κ (Complex.I • z) = κ z) ∧ (∀ z v, v ≠ 0 → LinearIndependent ℂ ![differentiableOnIdentity H z, fderiv ℂ (differentiableOnIdentity H) z v]) 
def subgroupInProof : Prop := ∀ τ : IsUnitCondition, ∃ (θ' : MvPolynomialIsHomogeneousAlgebraic ℂ M D) (H' : HomogeneousImpl θ' ((τ ∘ ·) '' B)), θ'.F = mapDomainEqDegree τ θ.F ∧ Std H' ∧ ∀ i, H'.χ i = 0 ↔ H.χ i = 0
def ZcImpl (T : Set (Fin (M + 1) → ℂ)) : Set (Fin (M + 1) → ℂ) := {x | x ≠ 0 ∧ ∀ P, (∀ y ∈ T, ∀ c : ℂ, eval (c • y) P = 0) → eval x P = 0}
end hom
def HomogeneousIntermediateField (P : ∀ {M D : ℕ} {θ : MvPolynomialIsHomogeneousAlgebraic ℂ M D} {B : Set (Fin (M + 1) → ℂ)}, HomogeneousImpl θ B → Prop) : Prop :=
  ∀ M D (θ : MvPolynomialIsHomogeneousAlgebraic ℂ M D) B (H : HomogeneousImpl θ B), 2 ≤ D → P H
def intermediateFieldInProof {g : ℕ} (b : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ)) (β : Fin (2 * g) → (Fin g → ℂ) →ᵃ[ℂ] ℂ) : Set ((Fin g → ℂ) → ℂ) :=
  {η | Differentiable ℂ η ∧ ∀ l z, η (z + b l) = Complex.exp (β l z) * η z}
def IntermediateFieldFderivCondition : Prop := ∀ g b β, ∀ η ∈ intermediateFieldInProof (g := g) b β, η ≠ 0 → ∃ q, arithmeticAbelianHeights_3 q ∧ (∀ l z, q (z + b l) = q z + (β l z).re) ∧ (∀ v, 0 ≤ fderivInProof q v) ∧
  ∀ v, fderivInProof q v = 0 → ∃ (a : (Fin g → ℂ) →ᵃ[ℂ] ℂ) (c : ℂ), ∀ η' ∈ intermediateFieldInProof b β, ∀ z (s : ℂ), η' (z + s • v) = Complex.exp (s * a z + c * s ^ 2) * η' z
def BasisIntermediateFieldCondition : Prop := ∀ g (b : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ)), ∃ c : ℝ, ∀ β, ∀ η ∈ intermediateFieldInProof b β, ∀ (q : (Fin g → ℂ) → ℝ) (K : ℝ) (m : ℕ), Continuous q →
  (∀ l z, q (z + b l) = q z + (β l z).re) → (∀ z, |q z| ≤ K * (1 + ‖z‖ ^ 2)) → c * K < m → η =O[𝓝 0] (‖·‖ ^ m) → η = 0
def SubmoduleFinrankCondition_4 : Prop := HomogeneousIntermediateField fun H => ∃ q κ, IsGreatestFderivCondition H q κ
def ratFuncAlgebraicClosure : Prop := HomogeneousIntermediateField fun H => ∀ p₀ (L : Submodule ℂ ((Fin H.g → ℂ) × (Fin H.t → ℂ))), IrredInlCondition (ZcImpl ((H.Φ <| p₀ + ·) '' L)) ∧ Module.finrank ℂ L + 1 ≤ dim (ZcImpl ((H.Φ <| p₀ + ·) '' L))
def IsOfFinOrderExpCondition_2 : Prop := HomogeneousIntermediateField fun {_ _ θ _} H => ∃ α : (Fin H.g → ℂ) → Fin H.t → ℂ, (∀ j, arithmeticAbelianHeights_3 (fun z => (α z j).re) ∧ arithmeticAbelianHeights_3 fun z => (α z j).im) ∧ α 0 = 0 ∧
  (∀ l ∈ weierstrassPIdentity H, ∃ a : (Fin H.g → ℂ) →ₗ[ℂ] Fin H.t → ℂ, (∀ z u, ∃ c : ℂ, H.Φ (z + l, u + a z + α l) = c • H.Φ (z, u)) ∧
    (∀ j, IsOfFinOrder (Complex.exp ((α l - α (-l)) j))) ∧ ∀ l' ∈ weierstrassPIdentity H, ∀ j, IsOfFinOrder (Complex.exp ((α (l + l') - α l - α l' - a l') j))) ∧
  ∀ z u, H.Φ (z, u) ∈ θ.cardLeFinrank ↔ (∃ n : ℕ, 0 < n ∧ n • z ∈ weierstrassPIdentity H) ∧ ∀ j, IsOfFinOrder (Complex.exp (u j - α z j))
def MvPolynomialAnalyticOnNhdCondition : Prop := ∀ g (b : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ)) (L : Submodule ℝ (Fin g → ℂ)), let Λ := Submodule.span ℤ (Set.range b)
  L ≤ .span ℝ ((L : Set _) ∩ Λ) ∨ ∃ L', L < L' ∧ (L' : Set (Fin g → ℂ)) ⊆ closure {x | ∃ v ∈ L, x - v ∈ Λ}
def TorsionValuationSubringCondition : Prop := HomogeneousIntermediateField fun {_ _ θ _} H => ∀ S, H.TorsionImpl S → MvPolynomialEvalCondition_8 θ.cardLeFinrank S
def ValuationSubringAevalCondition_5 : Prop := ∀ (A : NumberFieldFinrankCondition_4) (ι κ Ω : Type) [Fintype ι] [Fintype κ] [Field Ω] [Algebra ℂ Ω] (y : ι → Ω) (a b : κ → valuationSubringInProof ι),
  (∀ k, aeval y (a k) ≠ 0 ∧ aeval y (b k) ≠ 0) → (∀ ε > 0, ∃ᶠ x in gen (ValuationHeightToolkit.colLeSpan ℂ y), ∀ k, A.h ![eval x (a k), eval x (b k)] < ε) →
    ∃ Λ : Submodule ℤ (κ → ℤ), ValuationHeightToolkit.algebraicIndependentEqZero ℂ (Set.range fun k => aeval y (a k) / aeval y (b k)) + Module.finrank ℤ Λ = Fintype.card κ ∧
      ∀ n ∈ Λ, IsOfFinOrder (∏ k, (aeval y (a k) / aeval y (b k)) ^ n k)
def BasisDifferentiableCondition : Prop := ∀ g n m (b : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ)) (ϑ : Fin n → (Fin g → ℂ) → Fin m → ℂ), (∀ i, Differentiable ℂ (ϑ i) ∧ (∀ z, ϑ i z ≠ 0) ∧
  ∀ l, ∃ β : (Fin g → ℂ) →ᵃ[ℂ] ℂ, ∀ z, ϑ i (z + b l) = Complex.exp (β z) • ϑ i z) → let E := {x : Fin n × Fin m → ℂ | ∃ (z : _) (c : Fin n → ℂ), ∀ i j, x (i, j) = c i * ϑ i z j}
  dim E ≤ g + n ∧ (dim E = g + n → Closed Set.univ E)
def StdHomogeneousCondition : Prop := HomogeneousIntermediateField fun {M D θ B} H => Std H → ∀ (τ : IsUnitCondition) (θ' : MvPolynomialIsHomogeneousAlgebraic ℂ M D) (H' : HomogeneousImpl θ' ((τ ∘ ·) '' B)), θ'.F = mapDomainEqDegree τ θ.F → Std H' → (∀ i, H'.χ i = 0 ↔ H.χ i = 0) →
  ∃ o, aevalDistinct H' o = (fun x i => τ ∘ x i) '' aevalDistinct H 0
def StdSingleCondition : Prop := HomogeneousIntermediateField fun {_ _ _ B} H => Std H → ∀ x ∈ B, (∃ i, H.χ i = 0 ∧ x i ≠ 0) → (∀ j, ∃ i, H.χ i = Pi.single j 1 ∧ x i ≠ 0) → ∃ p, ∃ c : ℂ, x = c • H.Φ p
def IdealValuationSubringCondition_10 : Prop := ∀ (A : NumberFieldFinrankCondition_4) (κ κ' : Type) [Fintype κ] [Fintype κ'] (J : Ideal (valuationSubringInProof (κ ⊕ κ'))) (J' : Ideal (valuationSubringInProof κ)),
  (∀ x y (c c' : ℂ), Sum.elim x y ∈ idealMvPolynomial_9 J → Sum.elim (c • x) (c' • y) ∈ idealMvPolynomial_9 J) → (∀ x ∉ idealMvPolynomial_9 J', ∀ k, {y | Sum.elim x y ∈ idealMvPolynomial_9 J ∧ y k = 1}.Finite) →
    ∃ c : ℝ, ∀ x ∉ idealMvPolynomial_9 J', ∀ y, x ≠ 0 → y ≠ 0 → Sum.elim x y ∈ idealMvPolynomial_9 J → A.h y ≤ c * A.h x + c
def StdSubgroupCondition : Prop := HomogeneousIntermediateField fun {_ _ θ _} H => Std H → subgroupInProof H → ∀ A V, IrredInlCondition V → V ⊆ ZcImpl (Set.range (differentiableOnIdentity H)) → DistBoundValuationSubringCondition A θ V → ∃ (z₀ : _) (n : ℕ) (L : Submodule ℂ _), 0 < n ∧ n • z₀ ∈ weierstrassPIdentity H ∧
  L.restrictScalars ℝ ≤ .span ℝ ((L : Set _) ∩ weierstrassPIdentity H) ∧ V = {x | ∃ v ∈ L, ∃ c : ℂ, c ≠ 0 ∧ x = c • differentiableOnIdentity H (z₀ + v)}
def MatrixMvPolynomialCondition_10 : Prop := HomogeneousIntermediateField fun {M _ θ _} H => Std H → subgroupInProof H → ∀ (A : NumberFieldFinrankCondition_4) (Ω : Type) [Field Ω] [Algebra ℂ Ω] (a : Fin (M + 1) → Ω) (c : Ω), a ≠ 0 → c ≠ 0 →
  (∀ P, (∀ x ∈ ZcImpl (Set.range (differentiableOnIdentity H)), eval x P = 0) → aeval a P = 0) → AlgImpl (ValuationHeightToolkit.totalDegreeEqAeval a) {c} →
  (∀ ε > 0, ∃ᶠ x in gen (ValuationHeightToolkit.colLeSpan ℂ fun o : Option (Fin (M + 1)) => o.elim c a), prodMemF A (distBound_5 θ) (x ∘ some) < ε ∧ A.h ![1, x none] < ε) → IsOfFinOrder c
def subalgebraInProof_6 : Prop := HomogeneousIntermediateField fun {_ _ θ B} H => Std H → subgroupInProof H → ∀ A S, IrredInlCondition S → S ⊆ B → (∃ p, H.Φ p ∈ S) → DistBoundValuationSubringCondition A θ S → H.TorsionImpl S ∧
  ∃ (p₀ : _) (L : Submodule ℂ ((Fin H.g → ℂ) × (Fin H.t → ℂ))), dim S = Module.finrank ℂ L + 1 ∧ ∀ p, H.Φ p ∈ S ↔ ∃ v ∈ L, ∃ l ∈ weierstrassPIdentity H,
    ∃ a : (Fin H.g → ℂ) →ᵃ[ℂ] Fin H.t → ℂ, (∀ z u, ∃ c : ℂ, H.Φ (z + l, u + a z) = c • H.Φ (z, u)) ∧ p = p₀ + v + (l, a (p₀ + v).1)

end ErgodicHeights.A
