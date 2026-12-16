import P.TranscendenceValuations.ErgodicHeights.StdI
import P.TranscendenceValuations.ErgodicHeights.SubmoduleCondition
import P.TranscendenceValuations.ErgodicHeights.DimDifferentiable

set_option autoImplicit false
noncomputable section
namespace ErgodicHeights.V
open MvPolynomial Filter Topology Classical DynamicalSetting ErgodicHeights.A
open Function (Bijective)
open Complex (exp)
open Module (finrank)

def ContinuousFderivCondition : Prop := ∀ g (q : (Fin g → ℂ) → ℝ), arithmeticAbelianHeights_3 q → (∀ q' (c c' : ℝ), arithmeticAbelianHeights_3 q' → arithmeticAbelianHeights_3 fun z => q z + c * q' z + c') ∧ Continuous q ∧
  (∀ φ : (Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ, arithmeticAbelianHeights_3 (q ∘ φ)) ∧ (∀ (s : ℝ) v, fderivInProof q (s • v) = s ^ 2 * fderivInProof q v) ∧ (∀ b : BsImpl g, (∀ l z, q (z + b l) = q z) → ∀ z, q z = q 0) ∧
  ∀ z v, ∃ a c : ℝ, ∀ s : ℝ, q (z + s • v) = q z + s * a + s ^ 2 * c
def IntermediateFieldFderivCondition_2 : Prop := ∀ g b β, ∀ η ∈ intermediateFieldInProof (g := g) b β, η ≠ 0 → ∃ q, arithmeticAbelianHeights_3 q ∧ (∀ l z, q (z + b l) = q z + (β l z).re) ∧ (∀ v, 0 ≤ fderivInProof q v) ∧
  ∀ v, fderivInProof q v = 0 → ∃ (a : (Fin g → ℂ) →ᵃ[ℂ] ℂ) (c : ℂ), (∀ η' ∈ intermediateFieldInProof b β, ∀ z (s : ℂ), η' (z + s • v) = exp (s * a z + c * s ^ 2) * η' z) ∧
    ∀ z (s : ℂ), (s * a z + c * s ^ 2).re = q (z + s • v) - q z
theorem impIntermediateField (h : IntermediateFieldFderivCondition_2) : IntermediateFieldFderivCondition := fun g b β η m n => (h g b β η m n).imp fun _ ⟨a, b, c, d⟩ => ⟨a, b, c, fun v e => (d v e).imp fun _ => .imp fun _ => And.left⟩
def IntermediateFieldLogCondition : Prop := ∀ g b β, ∀ η ∈ intermediateFieldInProof (g := g) b β, (∀ z, η z ≠ 0) → arithmeticAbelianHeights_3 (fun z => Real.log ‖η z‖) ∧ ∀ v, fderivInProof (fun z => Real.log ‖η z‖) v = 0
def PolynomialDifferentiableCondition : Prop := MvPolynomialSubringCondition_3 fun E _ _ _ => ∀ (ι : Type) [Fintype ι] (h : E → ι → ℂ) (Q : Polynomial (valuationSubringInProof ι)) (W : ℕ → E → ℂ), Differentiable ℂ h → (∀ i, Differentiable ℂ (W i)) →
  (∃ x, Q.map (eval (h x)) ≠ 0) → (∀ i x, Q.eval₂ (eval (h x)) (W i x) = 0) → ∃ i i', i < i' ∧ W i = W i'
def ExpCondition_3 {t : ℕ} (n : ℕ) (s : Fin t → ℂ) : Prop := ∀ j, exp (n * s j) = 1

section hom
variable {M D : ℕ} {θ : MvPolynomialIsHomogeneousAlgebraic ℂ M D} {B : Set (Fin (M + 1) → ℂ)} (H : HomogeneousImpl θ B)
abbrev V := Fin H.g → ℂ
abbrev U := Fin H.t → ℂ
def addSubgroupInProof_6 (l : V H) (a : V H → U H) : Prop := ∀ z u, ∃ c : ℂ, H.Φ (z + l, u + a z) = c • H.Φ (z, u)
def matrixInProof_9 (l : V H) (a : V H → U H) (b : V H → ℂ) : Prop := ∀ z u, H.Φ (z + l, u + a z) = exp (b z) • H.Φ (z, u)
def subsemiringDep (p : V H × U H) : Prop := ∀ᶠ p' in 𝓝 p, (∃ c : ℂ, H.Φ p' = c • H.Φ p) → p' = p
def expAevalIdentity (p : V H × U H) : V H × U H := (H.φ p.1, (D : ℂ) • p.2)
def matrixPowerSeries (p : V H × (Option (Fin H.t) → ℂ)) : Fin (M + 1) → ℂ := exp (p.2 none) • H.Φ (p.1, p.2 ∘ some)
def aevalIdentity_3 (i : Fin (M + 1)) (o : Option (Fin H.t)) : ℤ := o.elim 1 (H.χ i)
def SubmoduleMatrixCondition (z : V H) : Prop := ∃ n : ℕ, 0 < n ∧ n • z ∈ weierstrassPIdentity H
variable (q : V H → ℝ) (κ : V H → Fin H.t → ℝ)
def submoduleMatrix_20 (i : Fin (M + 1)) (z : V H) : ℝ := q z - ∑ j, H.χ i j * κ z j
def submoduleInProof_24 : Prop := arithmeticAbelianHeights_3 q ∧ (∀ j, arithmeticAbelianHeights_3 (κ · j)) ∧ (∀ l ∈ weierstrassPIdentity H, ∀ (a : V H →ᵃ[ℂ] U H) (b : V H →ᵃ[ℂ] ℂ), matrixInProof_9 H l a b → ∀ z, q (z + l) = q z + (b z).re ∧ ∀ j, κ (z + l) j = κ z j + (a z j).re) ∧
  (∀ i, H.ϑ i ≠ 0 → ∀ v, 0 ≤ fderivInProof (submoduleMatrix_20 H q κ i) v) ∧ ∀ v ≠ 0, ∃ i, H.ϑ i ≠ 0 ∧ 0 < fderivInProof (submoduleMatrix_20 H q κ i) v
def uniformPointsIffValuationSubring : Prop := submoduleInProof_24 H q κ ∧ (∀ z, κ (H.φ z) = (D : ℝ) • κ z) ∧ (∀ v, fderivInProof q (H.φ v) = D * fderivInProof q v) ∧
  ∀ z u, ∃ c : ℂ, θ.eNNRealIdentity (H.Φ (z, u)) = c • H.Φ (expAevalIdentity H (z, u)) ∧ ‖c‖ = Real.exp (D * q z - q (H.φ z))
variable (S : Set (Fin (M + 1) → ℂ)) (p₀ : V H × U H) (L : Submodule ℂ (V H × U H))
def DimFinrankCondition : Prop := H.Φ p₀ ∈ θ.cardLeFinrank ∧ IrredInlCondition S ∧ (∀ v ∈ L, H.Φ (p₀ + v) ∈ S) ∧ MvPolynomialEvalCondition_8 {x | ∃ v ∈ L, ∃ c : ℂ, x = c • H.Φ (p₀ + v)} S ∧ dim S = finrank ℂ L + 1
def FinrankCondition (L' : Submodule ℂ (V H)) (σ : V H →ₗ[ℂ] U H) {r : ℕ} (N : ℕ) (n m : Fin r → Fin H.t → ℤ) : Prop := 0 < N ∧ (∀ k k', ∑ j, n k j * m k' j = if k = k' then (N : ℤ) else 0) ∧
  (∀ z u, (z, u) ∈ L ↔ z ∈ L' ∧ ∀ k, ∑ j, n k j * (u - σ z) j = 0) ∧ finrank ℂ L + r = finrank ℂ L' + H.t
end hom

def ExpBasisCondition : Prop := ∀ M (T : Set (Fin (M + 1) → ℂ)), ZcImpl T = AevalMatrixCondition {x | ∃ y ∈ T, ∃ c : ℂ, x = exp c • y} \ {0} ∧ ∀ S, IrredInlCondition S → T ⊆ S → ZcImpl T ⊆ S
def BasisAevalIdentityCondition : Prop := HomogeneousIntermediateField fun {_ _ θ B} H => DifferentiableExpSubmoduleDimData H.basis (aevalIdentity_3 H) (matrixPowerSeries H) ∧ Set.range (matrixPowerSeries H) = {x | ∃ p, ∃ c : ℂ, c ≠ 0 ∧ x = c • H.Φ p} ∧ AevalMatrixCondition (Set.range (matrixPowerSeries H)) = insert 0 B ∧
  dim (Set.range (matrixPowerSeries H)) = H.g + H.t + 1 ∧ Differentiable ℂ H.Φ ∧ (∀ p, H.Φ p ≠ 0) ∧ (∀ l ∈ weierstrassPIdentity H, H.φ l ∈ weierstrassPIdentity H ∧ ∃ (a : V H →ᵃ[ℂ] U H) (b : V H →ᵃ[ℂ] ℂ), matrixInProof_9 H l a b) ∧
  (∀ s, ExpCondition_3 1 s → matrixInProof_9 H 0 (fun _ => s) 0) ∧ (∀ k p, ∃ c : ℂ, c ≠ 0 ∧ θ.eNNRealIdentity^[k] (H.Φ p) = c • H.Φ ((expAevalIdentity H)^[k] p)) ∧ ∀ x ∈ θ.cardLeFinrank, ∀ c : ℂ, c • x ∈ θ.cardLeFinrank
def SubsemiringDepFderivCondition : Prop := HomogeneousIntermediateField fun H => (∃ p₀, (∀ᶠ p in 𝓝 p₀, subsemiringDep H p) ∧ ∀ v (c : ℂ), fderiv ℂ H.Φ p₀ v = c • H.Φ p₀ → v = 0) ∧
  (∀ (w : U H) (c : ℂ), (∀ i, H.ϑ i ≠ 0 → ∑ j, H.χ i j * w j = c) → w = 0) ∧ Bijective H.φ ∧ Dense {z | ∀ i, H.ϑ i ≠ 0 → H.ϑ i z ≠ 0}
def AddSubgroupMatrixCondition_9 : Prop := DifferentiableAnalyticOnNhdCondition → DimRangeCondition → ValuationSubringIsHomogeneous_5 → BasisAevalIdentityCondition → SubsemiringDepFderivCondition
def AddSubgroupMatrixCondition : Prop := HomogeneousIntermediateField fun {_ D _ _} H => ∃ N > 0, ∀ l ∈ weierstrassPIdentity H, ∀ a : V H →ᵃ[ℂ] U H, addSubgroupInProof_6 H l a → (∃ b : V H →ᵃ[ℂ] ℂ, matrixInProof_9 H l a b) ∧
  (∀ a' : V H →ᵃ[ℂ] U H, addSubgroupInProof_6 H l a' → ∃ s, ExpCondition_3 N s ∧ ∀ z, a' z = a z + s) ∧ ∃ a' : V H →ᵃ[ℂ] U H, addSubgroupInProof_6 H (H.φ l) a' ∧ ∀ z, a' (H.φ z) = (D : ℂ) • a z
def SubmoduleDifferentiableCondition_2 : Prop := BasisAevalIdentityCondition → SubsemiringDepFderivCondition → AddSubgroupMatrixCondition
def SubmoduleDifferentiableCondition : Prop := HomogeneousIntermediateField fun H => ∃ q κ, submoduleInProof_24 H q κ
def DifferentiableCondition_6 : Prop := ContinuousFderivCondition → IntermediateFieldFderivCondition_2 → BasisAevalIdentityCondition → SubsemiringDepFderivCondition → SubmoduleDifferentiableCondition
def DifferentiableCondition_2 : Prop := HomogeneousIntermediateField fun {_ _ θ _} H => ∃ c : V H → ℂ, Differentiable ℂ c ∧ ∀ z, c z ≠ 0 ∧ ∀ u, θ.eNNRealIdentity (H.Φ (z, u)) = c z • H.Φ (expAevalIdentity H (z, u))
def DensCondition : Prop := BasisAevalIdentityCondition → SubsemiringDepFderivCondition → DifferentiableCondition_2
def DenseCondition : Prop := HomogeneousIntermediateField fun H => ∃ q κ, uniformPointsIffValuationSubring H q κ
def DenseConditionDenseCondition : Prop := ContinuousFderivCondition → IntermediateFieldLogCondition → BasisAevalIdentityCondition → AddSubgroupMatrixCondition → SubmoduleDifferentiableCondition → DifferentiableCondition_2 → DenseCondition
def DenseDenseConditionCondition : Prop := HomogeneousIntermediateField fun {_ D _ _} H => (∀ X : Set (V H), X.Nonempty → (∀ z ∈ X, ∀ l ∈ weierstrassPIdentity H, z + l ∈ X) → (∀ z, H.φ z ∈ X → z ∈ X) → Dense X) ∧
  (∀ m > 0, ∀ z, H.φ^[m] z = z → z = 0) ∧ ∀ z, H.φ z = (D : ℂ) • z → z = 0
def DenseConditionAevalIdentityCondition : Prop := ContinuousFderivCondition → SubsemiringDepFderivCondition → DenseCondition → DenseDenseConditionCondition
def AevalIdentityDenseConditionCondition : Prop := HomogeneousIntermediateField fun H => (∀ z (w : Fin H.t → ℝ) i, H.ϑ i ≠ 0 → ∃ i', H.ϑ i' z ≠ 0 ∧ ∑ j, H.χ i j * w j ≤ ∑ j, H.χ i' j * w j) ∧ ∀ p, Bd (aevalIdentity_3 H) (matrixPowerSeries H) (H.Φ p)
def DenseConditionSubsemiringDep : Prop := ValuationSubringIsHomogeneous → BasisAevalIdentityCondition → SubsemiringDepFderivCondition → DifferentiableCondition_2 → DenseDenseConditionCondition → AevalIdentityDenseConditionCondition
def DenseConditionSubsemiringDep_2 : Prop := ValuationSubringIsHomogeneous → ContinuousFderivCondition → BasisAevalIdentityCondition → SubsemiringDepFderivCondition → DenseCondition → AevalIdentityDenseConditionCondition → SubmoduleFinrankCondition_4
def SubsemiringDepCondition : Prop := HomogeneousIntermediateField fun H => ∀ p, subsemiringDep H p
def AddSubgroupCondition_13 : Prop := ValuationSubringIsHomogeneous_5 → BasisAevalIdentityCondition → SubsemiringDepFderivCondition → DenseDenseConditionCondition → SubsemiringDepCondition
def AddSubgroupCondition_6 : Prop := ExpBasisCondition → LieCardCondition → DifferentiableAnalyticAtCondition → DifferentiableDimCondition → DifferentiableIdealCondition → BasisAevalIdentityCondition → SubsemiringDepCondition → ratFuncAlgebraicClosure
def AddSubgroupCondition_8 : Prop := HomogeneousIntermediateField fun H => ∀ p₀, ∃ F : Set (V H × U H), F.Finite ∧ ∀ z u (c : ℂ), H.Φ (z, u) = c • H.Φ p₀ →
  ∃ l ∈ weierstrassPIdentity H, ∃ a : V H →ᵃ[ℂ] U H, addSubgroupInProof_6 H l a ∧ (z + l, u + a z) ∈ F
def AddSubgroupCondition_11 : Prop := ClosureRangeCondition → BasisAevalIdentityCondition → AevalIdentityDenseConditionCondition → SubsemiringDepCondition → AddSubgroupCondition_8
def AddSubgroupCondition_12 : Prop := HomogeneousIntermediateField fun H => ∃ (β : V H →ₗ[ℝ] V H →ₗ[ℝ] U H) (ℓ : V H →ₗ[ℝ] U H) (A : V H →ₗ[ℝ] V H →ₗ[ℂ] U H), ∀ l ∈ weierstrassPIdentity H,
  addSubgroupInProof_6 H l (fun z => A l z + (β l l + ℓ l)) ∧ ∀ l' ∈ weierstrassPIdentity H, addSubgroupInProof_6 H 0 fun _ => β l l' + β l' l - A l l'
def IsOfFinOrderExpCondition_3 : Prop := BasisAevalIdentityCondition → AddSubgroupCondition_12
def IsOfFinOrderExpCondition : Prop := HomogeneousIntermediateField fun {_ D _ _} H => ∃ α : V H → U H, (∀ j, arithmeticAbelianHeights_3 (fun z => (α z j).re) ∧ arithmeticAbelianHeights_3 fun z => (α z j).im) ∧ α 0 = 0 ∧
  (∀ l ∈ weierstrassPIdentity H, ∃ a : V H →ₗ[ℂ] U H, (∀ z u, ∃ c : ℂ, H.Φ (z + l, u + a z + α l) = c • H.Φ (z, u)) ∧
    (∀ j, IsOfFinOrder (exp ((α l - α (-l)) j))) ∧ ∀ l' ∈ weierstrassPIdentity H, ∀ j, IsOfFinOrder (exp ((α (l + l') - α l - α l' - a l') j))) ∧
  ∀ n > 0, ∃ N > 0, ∀ z, n • z ∈ weierstrassPIdentity H → ExpCondition_3 N (α (H.φ z) - (D : ℂ) • α z) ∧ ∀ l ∈ weierstrassPIdentity H, ∀ a : V H →ᵃ[ℂ] U H, addSubgroupInProof_6 H l a → ExpCondition_3 N (α (z + l) - α z - a z)
def FinrankConditionCondition_4 : Prop := InjectiveSubmoduleCondition → BasisAevalIdentityCondition → AddSubgroupMatrixCondition → DenseDenseConditionCondition → AddSubgroupCondition_12 → IsOfFinOrderExpCondition
def FinrankConditionCondition_5 : Prop := InjectiveSubmoduleCondition → BasisAevalIdentityCondition → SubsemiringDepFderivCondition → DenseDenseConditionCondition → AddSubgroupCondition_8 → IsOfFinOrderExpCondition → IsOfFinOrderExpCondition_2
def FinrankConditionHomogeneousCondition : Prop := HomogeneousIntermediateField fun H => ∀ S p₀ L, DimFinrankCondition H S p₀ L → ∃ L' σ r N, ∃ n m : Fin r → _, FinrankCondition H L L' σ N n m
def HomogeneousSubmoduleCondition : Prop := ExpBasisCondition → LieCardCondition → SubmoduleCondition_73 → SubmoduleExpCondition_5 → BasisAevalIdentityCondition → ratFuncAlgebraicClosure → FinrankConditionHomogeneousCondition
def FinrankConditionDimCondition (P : ∀ {M D : ℕ} {θ : MvPolynomialIsHomogeneousAlgebraic ℂ M D} {B : Set (Fin (M + 1) → ℂ)} (H : HomogeneousImpl θ B), V H × U H → Submodule ℂ (V H × U H) → Submodule ℂ (V H) →
    (V H →ₗ[ℂ] U H) → ∀ {r : ℕ}, (Fin r → Fin H.t → ℤ) → Prop) : Prop :=
  HomogeneousIntermediateField fun H => ∀ S p₀ L L' σ r N (n m : Fin r → _), DimFinrankCondition H S p₀ L → FinrankCondition H L L' σ N n m → P H p₀ L L' σ n
def DimFinrankCondition_2 : Prop := FinrankConditionDimCondition fun H p₀ _ L' σ _ n => dim (ZcImpl ((H.Φ <| p₀ + ·) '' {v | v.1 ∈ L'})) ≤ finrank ℂ L' + H.t + 1 ∧
  ∀ k, IsAlgebraicSubringCondition (fun x : L' × U H × ℂ => exp x.2.2 • H.Φ (p₀ + (x.1.1, x.2.1))) fun x => exp (∑ j, n k j * (x.2.1 - σ x.1) j)
def SubmoduleDimCondition_4 : Prop := ExpBasisCondition → LieCardCondition → DifferentiableIdealCondition → BasisAevalIdentityCondition → ratFuncAlgebraicClosure → DimFinrankCondition_2
def SubmoduleDimCondition : Prop := HomogeneousIntermediateField fun H => ∀ p₀ (L' : Submodule ℂ (V H)), dim (ZcImpl ((H.Φ <| p₀ + ·) '' {v | v.1 ∈ L'})) ≤ finrank ℂ L' + H.t + 1 →
  L'.restrictScalars ℝ ≤ .span ℝ ((L' : Set _) ∩ weierstrassPIdentity H)
def ExpConditionCondition_16 : Prop := ExpBasisCondition → LieCardCondition → DifferentiableAnalyticOnNhdCondition → MvPolynomialAnalyticOnNhdCondition → BasisAevalIdentityCondition → ratFuncAlgebraicClosure → SubmoduleDimCondition
def ExpConditionCondition_2 : Prop := FinrankConditionDimCondition fun {_ _ θ _} H p₀ L L' _ _ _ => ∀ z ∈ L', SubmoduleMatrixCondition H z → ∃ u, (z, u) ∈ L ∧ ∀ s, ∀ N > 0, ExpCondition_3 N s → H.Φ (p₀ + (z, u + s)) ∈ θ.cardLeFinrank
def ThmCondition_4 : Prop := ContinuousFderivCondition → PolynomialDifferentiableCondition → BasisAevalIdentityCondition → IsOfFinOrderExpCondition_2 → DimFinrankCondition_2 → ExpConditionCondition_2
def ThmCondition_5 : Prop := DifferentiableAnalyticOnNhdCondition → BasisAevalIdentityCondition → FinrankConditionHomogeneousCondition → DimFinrankCondition_2 → SubmoduleDimCondition → ExpConditionCondition_2 → TorsionValuationSubringCondition
def ThmCondition : Prop := LieCardCondition → SubmonoidCondition → DimRangeCondition → DimRangeCondition_2 → BasisDifferentiableCondition
def ThmCondition_2 : Prop := ClosureRangeCondition → DimRangeCondition_2 → BasisAevalIdentityCondition → StdSingleCondition
def ThmCondition_3 : Prop := IdealValuationSubringCondition_2 → ValuationSubringIsHomogeneous_5 → MaximalInrCondition → SubringPrimeCondition → IsDomainFiniteTypeCondition_11 → IdealValuationSubringCondition_7 → TorsionValuationSubringCondition → ValuationSubringIdealCondition_8

theorem all (neBotIffMemIff : IdealValuationSubringCondition_2) (dom : IsAlgClosedDenCondition) (impCoprimeFactorialOfLt : ValuationSubringIsHomogeneous) (rat : MvPolynomialAnalyticOnNhdCondition) (conn : Z.ClosureIsPreconnectedCondition) (dim : LieCardCondition) (vanishingIdealEqIdeal_2 : DifferentiableAnalyticOnNhdCondition) (fact : DifferentiableAnalyticOnNhdCondition → DifferentiableAnalyticAtCondition) (submoduleInProof_140 : DifferentiableAnalyticOnNhdCondition → LieCardCondition → DifferentiableDimCondition) (hMap_318 : DifferentiableAnalyticOnNhdCondition → LieCardCondition → DifferentiableIdealCondition)
    (etaleLam : Z.ElimInrBindCondition) (idealMembership_2 : Z.ElimInrBindCondition → CharZeroIsAlgClosedCondition_5) (aevalEqSpan : SubmonoidCondition)
    (symDistinct : ValuationSubringClosedBallCondition) (thm : InjectiveFderivCondition_2) (hMap_313 : DifferentiableAnalyticOnNhdCondition → InjectiveFderivCondition) (mvPolynomialIffAeval : ClosureRangeCondition) (ringHomIff : InjectiveSubmoduleCondition_2) (mulEqPrime : InjectiveSubmoduleCondition) (submoduleCondition_67 : SubmoduleCondition_73) (char : SubmoduleExpCondition_5) (hIntegrableGt_3 : ValuationSubringIsHomogeneous_5) (core : SubringPullCondition) (idealEqLog : PtsTailGtCondition) (valuationLtOne : ContainsSpecialLinearCardCondition_3)
    (thmInProof : ValuationSubringIdealCondition_12) (mulIdentity_519 : IdealValuationSubringCondition_2 → ValuationSubringIdealCondition_11) (matrixInProof_78 : MaximalInrCondition_2) (isLocallyConstantInProof : IdealValuationSubringCondition_2 → SubringPullCondition → MaximalInrCondition) (existsDifferentiableOnMetric : IdealValuationSubringCondition_2 → IsAlgClosedDenCondition → SubringPrimeCondition) (constInProof_6 : IsNoetherianRingSubmoduleCondition) (subringMatrix_4 : DimCondition_8) (idealSpan_3 : ContinuousFderivCondition) 
    (q2Impl : ContinuousFderivCondition → DifferentiableAnalyticOnNhdCondition → IntermediateFieldFderivCondition_2) (triv : ContinuousFderivCondition → IntermediateFieldFderivCondition_2 → IntermediateFieldLogCondition) (root : DifferentiableAnalyticOnNhdCondition → PolynomialDifferentiableCondition)
    (zc : ExpBasisCondition) (cone : SubmonoidCondition → LieCardCondition → BasisAevalIdentityCondition) (imm : AddSubgroupMatrixCondition_9) (grp : SubmoduleDifferentiableCondition_2) (countableInProof : DifferentiableCondition_6) (zeroLocusGt : DensCondition) (singleEqAdd : DenseConditionDenseCondition) (mvPolynomialEqSupport_5 : DenseConditionAevalIdentityCondition) (hz : DenseConditionSubsemiringDep) (faceInProof_3 : DenseConditionSubsemiringDep_2) (metricStrictBound : AddSubgroupCondition_13) (rk : AddSubgroupCondition_6)
    (boundBoundZeroMem : AddSubgroupCondition_11) (isLocalizationLift : IsOfFinOrderExpCondition_3) (relativeInequalityAtMono : FinrankConditionCondition_4) (pre : FinrankConditionCondition_5) (filterMembership_4 : HomogeneousSubmoduleCondition) (toSubtypeValuationIdentity : SubmoduleDimCondition_4) (chartSubgroupEq : ExpConditionCondition_16) (thmCondition : ThmCondition_4) (addBound_2 : ThmCondition_5) (subringInProof_26 : ThmCondition)
    (faceInProof_2 : ThmCondition_2) (conv : ThmCondition_3) : IntermediateFieldFderivCondition ∧ SubmoduleFinrankCondition_4 ∧ ratFuncAlgebraicClosure ∧ IsOfFinOrderExpCondition_2 ∧ TorsionValuationSubringCondition ∧ ValuationSubringIdealCondition_8 ∧ BasisDifferentiableCondition ∧ StdSingleCondition ∧ AtTopSubmoduleCondition := by
  have fact := fact vanishingIdealEqIdeal_2
  have hMap_318 := hMap_318 vanishingIdealEqIdeal_2 dim
  have q2Impl := q2Impl idealSpan_3 vanishingIdealEqIdeal_2
  have cone := cone aevalEqSpan dim
  have thm := thm dim vanishingIdealEqIdeal_2 fact symDistinct
  have ringHomIff := ringHomIff dim vanishingIdealEqIdeal_2 hMap_318 (idealMembership_2 etaleLam) thm (hMap_313 vanishingIdealEqIdeal_2) mvPolynomialIffAeval conn
  have imm := imm vanishingIdealEqIdeal_2 thm hIntegrableGt_3 cone
  have grp := grp cone imm
  have zeroLocusGt := zeroLocusGt cone imm
  have singleEqAdd := singleEqAdd idealSpan_3 (triv idealSpan_3 q2Impl) cone grp (countableInProof idealSpan_3 q2Impl cone imm) zeroLocusGt
  have mvPolynomialEqSupport_5 := mvPolynomialEqSupport_5 idealSpan_3 imm singleEqAdd
  have hz := hz impCoprimeFactorialOfLt cone imm zeroLocusGt mvPolynomialEqSupport_5
  have metricStrictBound := metricStrictBound hIntegrableGt_3 cone imm mvPolynomialEqSupport_5
  have rk := rk zc dim fact (submoduleInProof_140 vanishingIdealEqIdeal_2 dim) hMap_318 cone metricStrictBound
  have pre := pre mulEqPrime cone imm mvPolynomialEqSupport_5 (boundBoundZeroMem mvPolynomialIffAeval cone hz metricStrictBound) (relativeInequalityAtMono mulEqPrime cone grp mvPolynomialEqSupport_5 (isLocalizationLift cone))
  have toSubtypeValuationIdentity := toSubtypeValuationIdentity zc dim hMap_318 cone rk
  have addBound_2 := addBound_2 vanishingIdealEqIdeal_2 cone (filterMembership_4 zc dim submoduleCondition_67 char cone rk) toSubtypeValuationIdentity (chartSubgroupEq zc dim vanishingIdealEqIdeal_2 rat cone rk) (thmCondition idealSpan_3 (root vanishingIdealEqIdeal_2) cone pre toSubtypeValuationIdentity)
  exact ⟨impIntermediateField q2Impl, faceInProof_3 impCoprimeFactorialOfLt idealSpan_3 cone imm singleEqAdd hz, rk, pre, addBound_2, 
    conv neBotIffMemIff hIntegrableGt_3 (isLocallyConstantInProof neBotIffMemIff core) (existsDifferentiableOnMetric neBotIffMemIff dom) (thmInProof neBotIffMemIff dom idealEqLog valuationLtOne) (matrixInProof_78 neBotIffMemIff dom core (mulIdentity_519 neBotIffMemIff)) addBound_2, subringInProof_26 dim aevalEqSpan thm ringHomIff,
    faceInProof_2 mvPolynomialIffAeval ringHomIff cone, subringMatrix_4 constInProof_6⟩
end ErgodicHeights.V
