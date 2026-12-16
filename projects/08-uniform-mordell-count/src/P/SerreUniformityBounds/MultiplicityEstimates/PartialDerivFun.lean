module
public import P.SerreUniformityBounds.IsogenySeriesCoefficients.Algebraic
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Order
public import Mathlib.RingTheory.MvPowerSeries.Inverse

@[expose] public section

noncomputable section
namespace Corollaries.EllipticTranscendence
open MvPowerSeries IsLocalRing Module

abbrev subringInProof_51 (R : Type) : Type := MvPowerSeries (Fin 2) R

def filterInProof_3 (v : Fin 2 → ℂ) (F : subringInProof_51 ℂ) : subringInProof_51 ℂ := ∑ i, v i • pderiv i F

def subringInProof_194 (μ : Fin 2 →₀ ℕ) (F : subringInProof_51 ℂ) : subringInProof_51 ℂ := (pderiv 0)^[μ 0] ((pderiv 1)^[μ 1] F)

def shift (F : subringInProof_51 ℂ) : subringInProof_51 (subringInProof_51 ℂ) := fun μ => (((μ 0).factorial * (μ 1).factorial : ℕ) : ℂ)⁻¹ • subringInProof_194 μ F

def SubringOrderCondition : Prop := ∀ (F : subringInProof_51 ℂ) (T : ℕ), ((T : ℕ∞) ≤ F.order ↔ ∀ v, ∀ k < T, constantCoeff ((filterInProof_3 v)^[k] F) = 0) ∧
  ((T : ℕ∞) ≤ F.order ↔ F ∈ maximalIdeal (subringInProof_51 ℂ) ^ T)

def SubringOrderCondition_2 : Prop := ∀ (Γ κ : Type) [Fintype κ] (F : subringInProof_51 ℂ) (T : ℕ) (U : Γ → subringInProof_51 (subringInProof_51 ℂ)) (g : κ → subringInProof_51 ℂ)
  (f : Γ → κ → subringInProof_51 ℂ), F ≠ 0 → ((2 * T + 1 : ℕ) : ℕ∞) ≤ F.order → (∀ γ, IsUnit (U γ)) →
  (∀ γ, shift F * U γ = ∑ i, C (g i) * map C (f γ i)) →
    (∃ v ≠ 0, ∀ (μ : Fin 2 →₀ ℕ) (k : ℕ), μ 0 + μ 1 ≤ T → constantCoeff ((filterInProof_3 v)^[k] (subringInProof_194 μ F)) = 0) ∨
    ∀ γ, ∃ M : ℕ, maximalIdeal (subringInProof_51 ℂ) ^ M ≤
      Ideal.span {y | ∃ c : κ → ℂ, (∀ γ', (T : ℕ∞) ≤ (∑ i, c i • f γ' i).order) ∧ y = ∑ i, c i • f γ i}

def TopologicalSpaceSubmoduleCondition_2 : Prop := ∀ (B Γ : Type) [CommRing B] [Algebra ℂ B] [Fintype Γ] (ι : Γ → B →ₐ[ℂ] subringInProof_51 ℂ) (R : ℕ → Submodule ℂ B)
  (m T : ℕ), (∀ a b, R a * R b ≤ R (a + b)) → (∀ n, Module.rank ℂ (R n) ≤ ((2 * n + 1) ^ 2 : ℕ)) →
  (∃ u ∈ R m, ∀ γ, IsUnit (ι γ u)) → (∀ M : ℕ, ∃ n, ∀ y : Γ → subringInProof_51 ℂ, ∃ h ∈ R n, ∀ γ, (M : ℕ∞) ≤ (ι γ h - y γ).order) →
  (∀ γ, ∃ M : ℕ, maximalIdeal (subringInProof_51 ℂ) ^ M ≤ Ideal.span (ι γ '' {h | h ∈ R m ∧ ∀ γ', (T : ℕ∞) ≤ (ι γ' h).order})) →
    Fintype.card Γ * T ^ 2 ≤ 16 * m ^ 2

def polynomialEqEval_2 : Subalgebra ℂ ((Fin 2 → ℂ) → ℂ) where
  carrier := {f | AnalyticOnNhd ℂ f Set.univ}
  mul_mem' := AnalyticOnNhd.mul
  add_mem' := AnalyticOnNhd.add
  algebraMap_mem' _ := analyticOnNhd_const

def partialDerivFun (i : Fin 2) (f : (Fin 2 → ℂ) → ℂ) (z : Fin 2 → ℂ) : ℂ := fderiv ℂ f z (Pi.single i 1)

def supportMemIdeal (x : Fin 2 → ℂ) (f : (Fin 2 → ℂ) → ℂ) : subringInProof_51 ℂ := fun μ =>
  (((μ 0).factorial * (μ 1).factorial : ℕ) : ℂ)⁻¹ * (partialDerivFun 0)^[μ 0] ((partialDerivFun 1)^[μ 1] f) x

def SubringInjectiveCondition : Prop := ∀ x : Fin 2 → ℂ, (∃ ι : polynomialEqEval_2 →ₐ[ℂ] subringInProof_51 ℂ, Function.Injective ι ∧ ∀ f, ι f = supportMemIdeal x f) ∧
  ∀ f ∈ polynomialEqEval_2, (∀ i, partialDerivFun i f ∈ polynomialEqEval_2 ∧ supportMemIdeal x (partialDerivFun i f) = pderiv i (supportMemIdeal x f)) ∧
    (∀ y, supportMemIdeal x (fun z => f (z + y)) = supportMemIdeal (x + y) f) ∧
    ∀ v k, iteratedDeriv k (fun t : ℂ => f (x + t • v)) 0 = constantCoeff ((filterInProof_3 v)^[k] (supportMemIdeal x f))

def AnalyticOnNhdUnivCondition_5 : Prop := ∀ (κ : Type) [Fintype κ] (f : (Fin 2 → ℂ) → ℂ) (U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ)
  (g h : κ → (Fin 2 → ℂ) → ℂ) (x₀ x : Fin 2 → ℂ), f ∈ polynomialEqEval_2 → AnalyticOnNhd ℂ U Set.univ → U 0 ≠ 0 →
  (∀ i, g i ∈ polynomialEqEval_2 ∧ h i ∈ polynomialEqEval_2) → (∀ a ε, f (x₀ + a + ε) * U (a, ε) = ∑ i, g i a * h i (x + ε)) →
    ∃ U' : subringInProof_51 (subringInProof_51 ℂ), IsUnit U' ∧ shift (supportMemIdeal x₀ f) * U' = ∑ i, C (supportMemIdeal 0 (g i)) * map C (supportMemIdeal x (h i))

structure AddSubmonoidModelCondition (Λ : PeriodPair) (η : ℂ →ₗ[ℝ] ℂ) (θ : ℂ → ℂ) : Prop where
  differentiable : Differentiable ℂ θ
  zero_iff : ∀ z, θ z = 0 ↔ z ∈ Λ.lattice
  simple : ∀ z ∈ Λ.lattice, deriv θ z ≠ 0
  period : ∀ ω ∈ Λ.lattice, ∃ s : ℤˣ, ∀ z, θ (z + ω) = (s : ℤ) * Complex.exp (η ω * (z + ω / 2)) * θ z

def WittVectorMvPolynomialCondition (Λ : PeriodPair) (η : ℂ →ₗ[ℝ] ℂ) (N : ℕ) (u : ℂ → ℂ) : Prop :=
  Differentiable ℂ u ∧ ∀ ω ∈ Λ.lattice, ∀ z, u (z + ω) = Complex.exp (N * η ω * (2 * z + ω)) * u z

def specialisesLeLogHeight (Λ : PeriodPair) (η : ℂ →ₗ[ℝ] ℂ) (N : ℕ) : Submodule ℂ ((Fin 2 → ℂ) → ℂ) :=
  Submodule.span ℂ {f | ∃ u v, WittVectorMvPolynomialCondition Λ η N u ∧ WittVectorMvPolynomialCondition Λ η N v ∧ f = fun z => u (z 0) * v (z 1)}

def ProjectiveVarietiesCondition_36 : Prop := ∀ Λ : PeriodPair, ∃ η θ, AddSubmonoidModelCondition Λ η θ

def PeriodPairLatticeCondition_14 : Prop := ∀ (Λ : PeriodPair) η θ, AddSubmonoidModelCondition Λ η θ → ∀ (N T : ℕ) (u : ℂ → ℂ) (Γ : Type) [Fintype Γ] (x : Γ → ℂ),
  WittVectorMvPolynomialCondition Λ η N u → (∀ γ γ', x γ - x γ' ∈ Λ.lattice → γ = γ') → (∀ γ, ∀ k < T, iteratedDeriv k u (x γ) = 0) →
    u = 0 ∨ Fintype.card Γ * T ≤ 2 * N

def SchemeOpensCondition : Prop := ∀ (Λ : PeriodPair) η θ, AddSubmonoidModelCondition Λ η θ → ∀ N : ℕ, (∀ f ∈ specialisesLeLogHeight Λ η N, f ∈ polynomialEqEval_2 ∧
    ∀ z i, WittVectorMvPolynomialCondition Λ η N fun t => f (Function.update z i t)) ∧
  (∀ N', specialisesLeLogHeight Λ η N * specialisesLeLogHeight Λ η N' ≤ specialisesLeLogHeight Λ η (N + N')) ∧ Module.rank ℂ (specialisesLeLogHeight Λ η N) ≤ ((2 * N + 1) ^ 2 : ℕ)

def InfiniteMvPolynomialCondition_4 : Prop := ∀ (Λ : PeriodPair) η θ, AddSubmonoidModelCondition Λ η θ → ∀ (N : ℕ) (Γ : Type) [Fintype Γ] (x : Γ → Fin 2 → ℂ),
  ∀ f ∈ specialisesLeLogHeight Λ η N, ∃ (n : ℕ) (U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ) (g h : Fin n → (Fin 2 → ℂ) → ℂ),
    AnalyticOnNhd ℂ U Set.univ ∧ (∀ γ, U (0, x γ) ≠ 0) ∧ (∀ i, g i ∈ polynomialEqEval_2 ∧ h i ∈ specialisesLeLogHeight Λ η (N + 1)) ∧
      ∀ a z, f (z + a) * U (a, z) = ∑ i, g i a * h i z

def NumberFieldIsGaloisCondition_3 : Prop := ∀ (Λ : PeriodPair) η θ, AddSubmonoidModelCondition Λ η θ → ∀ (Γ : Type) [Fintype Γ] (x : Γ → Fin 2 → ℂ),
  (∀ γ γ', (∀ i, x γ i - x γ' i ∈ Λ.lattice) → γ = γ') → (∀ N, ∃ u ∈ specialisesLeLogHeight Λ η N, ∀ γ, u (x γ) ≠ 0) ∧
    ∀ M : ℕ, ∃ n, ∀ y : Γ → subringInProof_51 ℂ, ∃ h ∈ specialisesLeLogHeight Λ η n, ∀ γ, (M : ℕ∞) ≤ (supportMemIdeal (x γ) h - y γ).order

def CorollariesCondition_299 (P : Set (Fin 2 → ℂ)) (f : (Fin 2 → ℂ) → ℂ) : Prop :=
  ∀ γ ∈ P, ∃ e ∈ polynomialEqEval_2, ∀ z, e z ≠ 0 ∧ f (z + γ) = e z * f z

def LatticeCardCondition (Λ : PeriodPair) (P : Set (Fin 2 → ℂ)) (T n : ℕ) : Prop := ∃ ℓ : Fin 2 → ℂ, ℓ ≠ 0 ∧ ∀ i, ℓ i ≠ 0 →
  ∀ (Γ : Type) [Fintype Γ] (x : Γ → Fin 2 → ℂ), (∀ γ, x γ ∈ P) →
    (∀ γ γ', ℓ ⬝ᵥ (x γ - x γ') / ℓ i ∈ Λ.lattice → γ = γ') → Fintype.card Γ * T ≤ n

def PeriodPairOrderCondition : Prop := ∀ (Λ : PeriodPair) η θ, AddSubmonoidModelCondition Λ η θ → ∀ (N T : ℕ) (P : Set (Fin 2 → ℂ)) (x₀ : Fin 2 → ℂ)
  (Γ : Type) [Fintype Γ] (x : Γ → Fin 2 → ℂ), ∀ f ∈ specialisesLeLogHeight Λ η N, f ≠ 0 → CorollariesCondition_299 P f →
  ((2 * T + 1 : ℕ) : ℕ∞) ≤ (supportMemIdeal x₀ f).order → (∀ γ, x γ ∈ P) → (∀ γ γ', (∀ i, x γ i - x γ' i ∈ Λ.lattice) → γ = γ') →
    Fintype.card Γ * T ^ 2 ≤ 16 * (N + 1) ^ 2 ∨ LatticeCardCondition Λ P T (2 * N)

def addSubgroupInProof_3 {p : ℕ} (Λ : PeriodPair) (A : AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod p))) : Set (Fin 2 → ℂ) :=
  {γ | ∃ a ∈ A, ∀ i, γ i - elimCexp Λ (a i) ∈ Λ.lattice}

def PeriodPairPrimeCondition_3 : Prop := ∀ (Λ : PeriodPair) η θ, AddSubmonoidModelCondition Λ η θ → ∀ (p : ℕ) [Fact p.Prime]
  (A : AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod p))) (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (T : ℕ), 3 ≤ p → c ≠ 0 →
  (∀ a ∈ A, ∀ m, c (m + a) = c m) → (∀ v, ∀ k < T, iteratedDerivInProof Λ c v k = 0) →
    ∃ f ∈ specialisesLeLogHeight Λ η (p ^ 2), f ≠ 0 ∧ CorollariesCondition_299 (addSubgroupInProof_3 Λ A) f ∧
      ∀ (v : Fin 2 → ℂ), ∀ k < T, iteratedDeriv k (fun t : ℂ => f (![Λ.ω₁ / 2, Λ.ω₂ / 2] + t • v)) 0 = 0

def PrimePeriodPairCondition_7 : Prop := ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (A : AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod p))) (T n : ℕ),
  LatticeCondition_6 Λ → 1 ≤ T → LatticeCardCondition Λ (addSubgroupInProof_3 Λ A) T n → ∃ ν : Fin 2 → ℤ, IsCoprime (ν 0) (ν 1) ∧
    max (ν 0).natAbs (ν 1).natAbs ^ 2 * {v | ∃ a ∈ A, v = Matrix.vecMul (fun i => (ν i : ZMod p)) a}.ncard * T ≤ n

def PrimePeriodPairCondition_4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (a b : Fin 2 → ZMod p),
  elimCexp Λ a - elimCexp Λ b ∈ Λ.lattice → a = b

def ArithmeticConditionCondition_76 : Prop := SubringOrderCondition → SubringOrderCondition_2
def ArithmeticCondition_163 : Prop := SubringOrderCondition → TopologicalSpaceSubmoduleCondition_2
def CorollariesCondition_484 : Prop := SubringInjectiveCondition → AnalyticOnNhdUnivCondition_5
def ArithmeticSmoothCurveCondition_4 : Prop := PeriodPairLatticeCondition_14 → SchemeOpensCondition
def ArithmeticAbelianHeightsCondition_69 : Prop := SchemeOpensCondition → InfiniteMvPolynomialCondition_4
def CorollariesCondition_48 : Prop := SubringOrderCondition → SubringInjectiveCondition → SchemeOpensCondition → NumberFieldIsGaloisCondition_3
def CorollariesCondition_474 : Prop := SubringOrderCondition → SubringInjectiveCondition → AnalyticOnNhdUnivCondition_5 → SubringOrderCondition_2 → TopologicalSpaceSubmoduleCondition_2 → PeriodPairLatticeCondition_14 → SchemeOpensCondition →
  InfiniteMvPolynomialCondition_4 → NumberFieldIsGaloisCondition_3 → PeriodPairOrderCondition

structure OrderCountThetaPeriodPairData : Prop where
  order : SubringOrderCondition
  addSubgroupPoint : ArithmeticConditionCondition_76
  count : ArithmeticCondition_163
  matrixNeZero : SubringInjectiveCondition
  periodPair_25 : CorollariesCondition_484
  theta : ProjectiveVarietiesCondition_36
  zeros : PeriodPairLatticeCondition_14
  bGt : ArithmeticSmoothCurveCondition_4
  translation : ArithmeticAbelianHeightsCondition_69
  natDegreeNatDegreePos : CorollariesCondition_48
  sumLeSubmoduleSubfield : CorollariesCondition_474
  idealDistinct_3 : PeriodPairPrimeCondition_3
  line : PrimePeriodPairCondition_7
  distinct : PrimePeriodPairCondition_4

theorem unfoldFunProp_2 (s : OrderCountThetaPeriodPairData) : PrimeIsAlgClosedCondition_2 := by
  intro p _ Λ A c T hp hΛ hc hA hT matrixInProof_954
  obtain ⟨η, θ, hθ⟩ := s.theta Λ
  obtain ⟨f, hf, pairIdentity, hper, hordImpl⟩ := s.idealDistinct_3 Λ η θ hθ p A c _ hp hc hA matrixInProof_954
  have bGt := s.bGt s.zeros
  have := Fintype.ofFinite A
  have p1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (by omega)
  refine (s.sumLeSubmoduleSubfield s.order s.matrixNeZero (s.periodPair_25 s.matrixNeZero) (s.addSubgroupPoint s.order) (s.count s.order) s.zeros bGt
    (s.translation bGt) (s.natDegreeNatDegreePos s.order s.matrixNeZero bGt) Λ η θ hθ _ T _ ![Λ.ω₁ / 2, Λ.ω₂ / 2] A
    (fun a i => elimCexp Λ (a.1 i)) f hf pairIdentity hper ((s.order _ _).1.2 fun v k hk => ?_)
    (fun a => ⟨a.1, a.2, fun i => by simp⟩) fun a b h => Subtype.ext (funext fun i => s.distinct p Λ _ _ (h i))).imp
    (fun h => ?_) fun h => ?_
  · exact (((s.matrixNeZero _).2 f ((bGt Λ η θ hθ _).1 f hf).1).2.2 v k).symm.trans (hordImpl v k (by omega))
  · rw [Nat.card_eq_fintype_card]
    exact h.trans (by nlinarith)
  · obtain ⟨ν, h₁, h₂⟩ := s.line p Λ A T _ hΛ hT h
    exact ⟨ν, h₁, h₂.trans (by omega)⟩

end Corollaries.EllipticTranscendence
