import P.PadicFrobeniusMethod.FrobeniusEigenvalues.PowerSeriesSubring
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.SubgroupZModModelCondition
import P.PureShimuraVarieties.SymplecticEmbeddings.IsKillingLieAlgebra

set_option autoImplicit false
noncomputable section
namespace PureShimura.FlipClosedCondition
open Matrix Complex Polynomial
open PadicPlaces (addSubmonoidInProof intermediateFieldMatrix evalEqFderivGt factorialContainsSpecialLinear ev IsAlgClosedCharZeroCondition_7)
open SpecialPointFrobenius (submoduleMatrix_2 One rtImpl)
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction)
open Lie (colIdentity IsUnitCondition)
open NormedSpace (exp)

def numberFieldHeight {V : Type} [Sub V] (B : V → V → V) : V → V → Prop := Relation.ReflTransGen fun x y => B x y = y - x ∨ B x y = x - y
variable {n m : ℕ}
abbrev idealEqFinrank (α : Matrix (Fin m) (Fin n) ℚ) : Matrix (Fin m) (Fin n) ℂ := α.map Rat.cast
def evalGtIdentity (y : MatrixMvPolynomialCondition n ℝ) : MatrixMvPolynomialCondition n ℂ := -I • comapIdentity y
def residueIdentity (A : FlipCondition n ℂ) (z : ℂ) : FlipCondition n ℂ := 1 + (z - 1) • (2 : ℂ)⁻¹ • (A ^ 2 + A) + (z⁻¹ - 1) • (2 : ℂ)⁻¹ • (A ^ 2 - A)
def polynomialEqMvPolynomial (Q : addSubmonoidInProof n ℂ) (A : FlipCondition n ℂ) : ℂ := MvPolynomial.eval (fun i => A i.1 i.2) Q
def monotoneAffineHeight {p : ℕ} [Fact p.Prime] (j : ℚ_[p] →+* ℂ) (a : FlipCondition n ℤ_[p]) : FlipCondition n ℂ := (evalEqFderivGt a).map j
def CharZeroModelCondition_2 (g : FlipCondition n ℂ) : Prop := ∀ z ∈ Subgroup.closure {z : ℂˣ | z.1 ∈ spectrum ℂ g}, IsOfFinOrder z → z = 1
section
variable (L : LieLattice n)
def MvPolynomialIdealCondition (x : MatrixMvPolynomialCondition n ℂ) : Prop := ad L ℂ x ^ 3 = ad L ℂ x
def submonoidInProof_4 : Submonoid (FlipCondition n ℂ) := .closure (Set.range fun a => exp (ad L ℂ a))
def ZsImpl {r : ℕ} (e f : Fin r → MatrixMvPolynomialCondition n ℂ) (σ : ℂ ≃+* ℂ) (a : MatrixMvPolynomialCondition n ℂ) : Prop := ∀ i, colIdentity L ℂ a (σ ∘ e i) = 0 ∧ colIdentity L ℂ a (σ ∘ f i) = 0
structure subsemiringMvPolynomial (μ : MatrixMvPolynomialCondition n ℂ) (k : ℕ) {d : ℕ} (R : FlipCondition d (addSubmonoidInProof n ℂ)) (inrGt : MatrixMvPolynomialCondition n ℂ →ₗ[ℂ] FlipCondition d ℂ) : Prop where
  mul : ∀ g ∈ submonoidInProof_4 L, ∀ h, R.map (polynomialEqMvPolynomial · (g * h)) = R.map (polynomialEqMvPolynomial · g) * R.map (polynomialEqMvPolynomial · h)
  lie : ∀ a b, inrGt (colIdentity L ℂ a b) = inrGt a * inrGt b - inrGt b * inrGt a
  ex : ∀ a, R.map (polynomialEqMvPolynomial · (exp (ad L ℂ a))) = exp (inrGt a)
  wt : ∀ (P P' : FlipCondition n ℂ) a x (q : ℂ[X]) h, P' * P = 1 → P * diagonal a * P' ∈ submonoidInProof_4 L → ad L ℂ h = P * diagonal x * P' →
    (∀ J : Fin k → Fin n, q.eval (∏ s, a (J s)) = ∑ s, x (J s)) → aeval (R.map (polynomialEqMvPolynomial · (P * diagonal a * P'))) q = inrGt h
  top : (k : ℂ) ∈ spectrum ℂ (inrGt μ) ∧ ∀ x, MvPolynomialIdealCondition L x → (ad L ℂ x ^ 2).trace = (ad L ℂ μ ^ 2).trace → (k : ℂ) ∈ spectrum ℂ (inrGt x) →
    numberFieldHeight (colIdentity L ℂ) μ x
end

def PrimeAddSubmonoidCondition : Prop := ∀ (n p : ℕ) [Fact p.Prime] (j : ℚ_[p] →+* ℂ) (a : FlipCondition n ℤ_[p]), (∀ i i', (2 * p : ℤ_[p]) ∣ (a - 1) i i') → CharZeroModelCondition_2 (monotoneAffineHeight j a)
def UltrafilterDerivationCondition : Prop := ∀ (n p : ℕ) [Fact p.Prime] (j : ℚ_[p] →+* ℂ) (𝒮 : Set (FlipCondition n ℤ_[p])) (Q : addSubmonoidInProof n ℂ), (∀ a ∈ 𝒮, polynomialEqMvPolynomial Q (monotoneAffineHeight j a) = 0) →
  (∀ a, (∀ m : ℕ, ∃ b ∈ 𝒮, ∀ i i', (p : ℤ_[p]) ^ m ∣ a i i' - b i i') → polynomialEqMvPolynomial Q (monotoneAffineHeight j a) = 0) ∧
  ∀ Θ, (∀ Q', (∀ a ∈ 𝒮, ev (RingHom.id _) Q' (evalEqFderivGt a) = 0) → factorialContainsSpecialLinear j Q' Θ) → ∀ t : ℂ, polynomialEqMvPolynomial Q (exp (t • Θ)) = 0
def MvPolynomialIdealCondition_4 : Prop := ∀ (n : ℕ) (Φ : ℕ ⊕ ℕ → MvPolynomial (Fin n) ℂ) (𝔞 : Ideal (MvPolynomial (Fin n) ℂ)) (c : ℕ ⊕ ℕ → ℂ),
  (∀ j, Φ (.inl j) = ∑ i, .X i ^ j) → (∀ F, MvPolynomial.aeval Φ F ∈ 𝔞 → MvPolynomial.eval c F = 0) →
  ∃ x, (∀ f ∈ 𝔞, MvPolynomial.eval x f = 0) ∧ ∀ s, MvPolynomial.eval x (Φ s) = c s
def GenNeBotCondition : Prop := ∀ r (A : Matrix (Fin r) (Fin r) ℤ), Lie.TwoNegPosLieSubalgebraData A → ¬ (Aᵀ = A ∧ 2 ≤ r) → ∃ μ₀, ∀ μ, Lie.TwoNegCondition_2 A μ → μ ≠ 0 → Lie.TwoNegCondition A μ μ₀

def SubmonoidColIdentityCondition : Prop := ∀ D : Dt, (∀ g ∈ submonoidInProof_4 D.L, IsUnitCondition D.L g ∧ g⁻¹ ∈ submonoidInProof_4 D.L ∧ ∀ x, MvPolynomialIdealCondition D.L x → numberFieldHeight (colIdentity D.L ℂ) x (g *ᵥ x)) ∧
  (∀ y ∈ D.X, MvPolynomialIdealCondition D.L (evalGtIdentity y) ∧ numberFieldHeight (colIdentity D.L ℂ) (evalGtIdentity D.y₀) (evalGtIdentity y)) ∧ ∀ x x', numberFieldHeight (colIdentity D.L ℂ) x x' → numberFieldHeight (colIdentity D.L ℂ) x' x ∧ (MvPolynomialIdealCondition D.L x → MvPolynomialIdealCondition D.L x')
def PrimrecSubringCondition : Prop := ∀ (D : Dt) μ, MvPolynomialIdealCondition D.L μ → ∃ k d R inrGt, subsemiringMvPolynomial D.L μ k (d := d) R inrGt
def SubmonoidInrGtCondition : Prop := ∀ (D : Dt) g, IsUnitCondition D.L g → CharZeroModelCondition_2 g → g ∈ submonoidInProof_4 D.L
def SubringNumberFieldCondition : Prop := ∀ (D : Dt) (d : ℕ) (inrGt : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] FlipCondition d ℂ) x x', (∀ a b, inrGt (colIdentity D.L ℂ a b) = inrGt a * inrGt b - inrGt b * inrGt a) →
  (∀ Q, PadicPlaces.IsAlgebraicInlIdentityCondition D Q → MvPolynomial.aeval x Q = MvPolynomial.aeval x' Q) → ∀ t : ℂ, (exp (t • inrGt x)).trace = (exp (t • inrGt x')).trace
def InjectiveMulVecCondition_2 : Prop := ∀ (D D' : Dt) α, (∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α) → Function.Injective α.mulVec →
  Top.SubfieldWittVectorCondition D' (LinearMap.range α.mulVecLin) → ∃ β : Matrix (Fin D.n) (Fin D'.n) ℂ, β * idealEqFinrank α = 1 ∧
    ∀ x, β * ad D'.L ℂ x = ad D.L ℂ (β *ᵥ x) * β
def MatrixAnalyticOnNhdCondition : Prop := ∀ (D : Dt) E r A (P : Lie.IntermediateFieldMatrixSubmoduleData D.L D.y₀ E (r := r) A ⊤), ¬ (Aᵀ = A ∧ 2 ≤ r) → ∀ x x', MvPolynomialIdealCondition D.L x → MvPolynomialIdealCondition D.L x' →
  (∀ σ, ZsImpl D.L P.e P.f σ x ↔ ZsImpl D.L P.e P.f σ x') → numberFieldHeight (colIdentity D.L ℂ) x x'
def BinaryPolynomialLieCondition : Prop := BinaryPolynomialImpl.NumberFieldValuationSubringCondition → SubmonoidColIdentityCondition → GenNeBotCondition → MatrixAnalyticOnNhdCondition
def LieRangeCondition_3 : Prop := ∀ (D : Dt) E r A (P : Lie.IntermediateFieldMatrixSubmoduleData D.L D.y₀ E (r := r) A ⊤), Lie.FiniteDimensionalStarCondition E → D.y₀ ≠ 0 → Lie.Ab A (Set.range P.μ) →
  ∃ (D' : Dt) (α : _), Top.KInProof D D' α 0 ∧ Function.Injective α.mulVec ∧ Nonempty (Top.submoduleInProof_22 D' E) ∧ Lie.SubmoduleColIdentityCondition D'.L ∧
    (∀ σ, ∃ K : Submodule ℂ (MatrixMvPolynomialCondition D'.n ℂ), (∀ x, ∀ y ∈ K, colIdentity D'.L ℂ x y ∈ K) ∧ ∀ a, idealEqFinrank α *ᵥ a ∈ K ↔ ZsImpl D.L P.e P.f σ a) ∧
    ∀ c, ad D'.L ℂ c * idealEqFinrank α = 0 → (∀ b, ad D'.L ℂ b * idealEqFinrank α = 0 → colIdentity D'.L ℂ c b = 0) → c = 0
def ColIdentityValuationPrimesCondition (D D' : Dt) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) : Prop := ∀ x h h', MvPolynomialIdealCondition D'.L (idealEqFinrank α *ᵥ x) → numberFieldHeight (colIdentity D'.L ℂ) (idealEqFinrank α *ᵥ x) h' →
  ad D'.L ℂ h' * idealEqFinrank α = idealEqFinrank α * ad D.L ℂ h → (∀ b, ad D'.L ℂ b * idealEqFinrank α = 0 → colIdentity D'.L ℂ h' b = 0) → numberFieldHeight (colIdentity D.L ℂ) x h
def AddSubgroupSubmoduleCondition_2 : Prop := ∀ D : Dt, D.valuationPrimes ⊤ D.y₀ → ∃ D' α U₀, D.Hom D' α ∧ Function.Injective α.mulVec ∧ Top.SubmoduleForAllDataCondition D' U₀ ∧
  (∀ x, α *ᵥ x ∈ U₀) ∧ ColIdentityValuationPrimesCondition D D' α
def LiePtsConditionCondition_2 : Prop := Lie.PtsBijOnCondition → Lie.PtsCondition → Lie.MatrixCondition_9 → Top.NumberFieldFinrankCondition_2 → Top.LieFinrankCondition → SubmonoidColIdentityCondition → InjectiveMulVecCondition_2 → MatrixAnalyticOnNhdCondition → LieRangeCondition_3 → AddSubgroupSubmoduleCondition_2

def ValuationPrimesSubgroupZModCondition : Prop := (∀ (D : Dt) U y, D.valuationPrimes U y → ∃ (D₁ : Dt) (α : _), AdelicGaloisAction.subalgebraInProof_9 D₁ D ⊤ α D₁.y₀ y ∧ Function.Injective α.mulVec ∧
    U = LinearMap.range α.mulVecLin) ∧ ∀ (D₁ D : Dt) (C₁ : D₁.BaseBaseIsAlgebraicYData) (C : D.BaseBaseIsAlgebraicYData) α y₁ y, AdelicGaloisAction.subalgebraInProof_9 D₁ D ⊤ α y₁ y →
  (∀ σ u₁ u, C₁.SrcTgtCoreConditionToRData σ y₁ y₁ u₁ → C.SrcTgtCoreConditionToRData σ y y u → SrcSubMembershipConstSrcData u₁ u α α) ∧
  ∀ k, (Function.Injective α.mulVec → C.subalgebraInProof k y → ∃ k', k ≤ k' ∧ C₁.subalgebraInProof k' y₁) ∧
    (D₁.Hom D α → y = matrixInProof_4 α *ᵥ y₁ → C₁.subalgebraInProof k y₁ → ∃ k', k ≤ k' ∧ C.subalgebraInProof k' y)
def SubmoduleMeasureCondition : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) k y (l : ℕ) [Fact l.Prime], C.subalgebraInProof k y → ∃ ρ : (ℂ ≃+* ℂ) → FlipCondition D.n ℤ_[l],
  (∀ σ, submoduleMatrix_2 k σ → (∀ a, intermediateFieldMatrix C σ y y a ↔ a = ρ σ) ∧ IsUnitCondition D.L (ρ σ) ∧ (∀ i : ℕ, ρ (σ ^ i) = ρ σ ^ i) ∧
    ∀ u, C.SrcTgtCoreConditionToRData σ y y u → ∀ j i i', (l : ℤ_[l]) ^ j ∣ ρ σ i i' - u (l ^ j) i i') ∧
  ∀ (k' : Top.dualNumber) (r m : ℕ) σ, FiniteDimensional ℚ k' → k ≤ k' → 0 < r → submoduleMatrix_2 k' σ → ∃ (q : ℕ) (v : MatrixSubmoduleArithmeticAction q), ¬ q ∣ r ∧ One v k' ∧
    ∀ i i', (l : ℤ_[l]) ^ m ∣ ρ σ i i' - ρ v.σ i i'
def AddSubgroupMatrixCondition_4 (S : EvenAevalIdentityValuationData) : Prop := ∀ D, Top.CastAddCondition D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∀ y k, MulFinTwoEtaFinTwoTheory.subringInProof_5 D r₀ y → (S.C D).subalgebraInProof k y →
  ∃ (c r : ℕ) (k' : Top.dualNumber), 0 < r ∧ FiniteDimensional ℚ k' ∧ ∀ q (v : MatrixSubmoduleArithmeticAction q), ¬ q ∣ r → One v k' → ∃ (e N : ℕ) (δ : FlipCondition D.n ℚ),
    0 < e ∧ 0 < N ∧ IsUnitCondition D.L (idealEqFinrank δ) ∧ (minpoly ℚ δ).Separable ∧ (∀ b ∈ rtImpl δ, ‖b‖ = 1 ∧ IsIntegral ℤ (q ^ c * b)) ∧
    ∀ (l : ℕ) [Fact l.Prime] (j : ℚ_[l] →+* ℂ) a, l ≠ q → intermediateFieldMatrix (S.C D) v.σ y y a → ∃ W ∈ submonoidInProof_4 D.L, W * idealEqFinrank δ ^ e = monotoneAffineHeight j a ^ N * W
def SubgroupZModSubalgebraCondition_3 : Prop := AdelicGaloisAction.ArithmeticActionSpanBoundCondition → SpecialPointFrobenius.DetMatrixCondition_2 → SpecialPointFrobenius.MvPolynomialEvalCondition_4 → SpecialPointFrobenius.SubMembershipValuationCondition → PrimeAddSubmonoidCondition → SubmonoidInrGtCondition → ∀ S, ToMonoidHomUnderTheory.PrimeTopCondition S → AddSubgroupMatrixCondition_4 S
def AdjoinRangeCondition_3 (S : EvenAevalIdentityValuationData) : Prop := ∀ D, Top.CastAddCondition D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∀ y k, MulFinTwoEtaFinTwoTheory.subringInProof_5 D r₀ y → (S.C D).subalgebraInProof k y →
  ∀ (l : ℕ) [Fact l.Prime] (j : ℚ_[l] →+* ℂ), ∃ h, numberFieldHeight (colIdentity D.L ℂ) (evalGtIdentity y) h ∧ ∀ Q,
    (∀ σ a, submoduleMatrix_2 k σ → intermediateFieldMatrix (S.C D) σ y y a → polynomialEqMvPolynomial Q (monotoneAffineHeight j a) = 0) → ∀ z, z ≠ 0 → polynomialEqMvPolynomial Q (residueIdentity (ad D.L ℂ h) z) = 0
def SubalgebraPrimeCondition_5 : Prop := SpecialPointFrobenius.MvPolynomialEvalCondition_4 → SpecialPointFrobenius.PrimeNatDegreeCondition_2 → PrimeAddSubmonoidCondition → UltrafilterDerivationCondition → MvPolynomialIdealCondition_4 → SubmonoidColIdentityCondition → PrimrecSubringCondition → SubmonoidInrGtCondition → SubringNumberFieldCondition → SubmoduleMeasureCondition → ∀ S, AddSubgroupMatrixCondition_4 S → IsAlgClosedCharZeroCondition_7 S → AdjoinRangeCondition_3 S
def SubalgebraPrimeCondition_6 (S : EvenAevalIdentityValuationData) : Prop := ∀ D y k, (S.C D).subalgebraInProof k y → ∀ (l : ℕ) [Fact l.Prime] (j : ℚ_[l] →+* ℂ), ∃ (s : ℕ) (Z : Fin s → MatrixMvPolynomialCondition D.n ℂ)
  (g : FlipCondition D.n ℂ), (∀ i, Z i ∈ Submodule.span ℂ (comapIdentity '' (submoduleInProof_2 (D.subDep y) : Set (MatrixMvPolynomialCondition D.n ℝ))) ∧ ad D.L ℂ (Z i) ^ 3 = 0) ∧
  g = (List.ofFn fun i => D.e2 (Z i)).prod ∧ ∀ (A : FlipCondition D.n ℚ) (Q : addSubmonoidInProof D.n ℂ), (∀ a, A *ᵥ a ∈ D.aevalEqPolynomial (D.subDep y)) →
    (∀ σ a, submoduleMatrix_2 k σ → intermediateFieldMatrix (S.C D) σ y y a → polynomialEqMvPolynomial Q (monotoneAffineHeight j a * idealEqFinrank A) = 0) →
    ∀ z : ℂ, z ≠ 0 → polynomialEqMvPolynomial Q (g * (1 + (z - 1) • D.natDegreeNeEval_2 y + (z⁻¹ - 1) • D.pm y) * g⁻¹ * idealEqFinrank A) = 0
def SubgroupZModCondition_7 : Prop := AdelicGaloisAction.MvPolynomialSubgroupCondition → AdelicGaloisAction.ArithmeticActionSpanBoundCondition → CoreConditionSpanInsertCondition → MulFinTwoEtaFinTwoTheory.TopPrimeCondition → SubmonoidColIdentityCondition → ValuationPrimesSubgroupZModCondition → SubmoduleMeasureCondition → AddSubgroupSubmoduleCondition_2 → ∀ S, AdjoinRangeCondition_3 S → SubalgebraPrimeCondition_6 S
def TopCondition_4 : Prop := ∀ S, SubalgebraPrimeCondition_6 S → MulFinTwoEtaFinTwoTheory.SubalgebraSubmoduleCondition S

end PureShimura.FlipClosedCondition
