import P.NumberFieldAbc.RelativeForm.Regular
import P.AbcRelativeForms.TowerExponentBounds.MaxFieldWideLeafData
import P.NumberFieldAbc.HasseDerivatives.ArithmeticOneCondition
import P.NumberFieldAbc.DenominatorBounds.CutOutInWeight
import P.AbcPolynomialMethod.AbcStatements.RelativeAt

noncomputable section
namespace Arithmetic.RelativeForm
open MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm Arithmetic.One modularFormCard
open Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)
open Arithmetic.V.WittTaylorExpansion (IsPointInProof)
open Arithmetic.WittVectorMethod.Core (ModelInProof)
open AbcStatement (ht)
open Fintype (card)

section Defs
variable {F : Type} [Field F] [NumberField F]

def order (w : FinitePlace F) (x : F) : ℤ := -WithZero.log (w.maximalIdeal.valuation F x)

def IdealAbsNormCondition {ι : Type} (w : FinitePlace F) (x v : ι → F) : Prop :=
  ∃ c : F, w c ≤ Ideal.absNorm w.maximalIdeal.asIdeal ∧ ∀ l, w (v l / x l - c * order w (x l)) ≤ 1

def FinitePlaceInfinitePlaceCondition {σ ι : Type} [Fintype σ] [DecidableEq σ] (x : ι → F) (V : Matrix σ ι F)
    (G : ℝ) : Prop :=
  ∃ (S : Finset (FinitePlace F)) (o : FinitePlace F → ℝ) (o' : InfinitePlace F → ℝ),
      (∀ w ∉ S, o w = 0) ∧
    finrank ℚ F * G ≤ ∑ w ∈ S, o w + ∑ w : InfinitePlace F, w.mult * o' w ∧ ∀ C : Matrix σ σ F,
        C.det ≠ 0 →
      (∀ w, (∀ a, IdealAbsNormCondition w x ((C * V) a)) → o w ≤ -Real.log (w C.det)) ∧
      ∀ w : InfinitePlace F, (∀ a l, w ((C * V) a l / x l) ≤ 1) → o' w ≤ -Real.log (w C.det)

def heightImpl {γ : Type} [Fintype γ] (c : γ → F) : ℝ := 1 + ∑ k, ht (c k)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : IsAlgClosedCharZeroCondition_2 σ r) (c : 𝓛.γ → F)

def DerivationPderivCondition (x v : σ ⊕ Fin r → F) : Prop :=
  ∀ i, ∑ l, derivationInProof_2 c x (pderiv (.inr l) (𝓛.ρ i)) * v l = 0

structure EtalePointTangentFrames (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) :
    Prop where
  ne_zero : ∀ l, x l ≠ 0
  zero : ∀ i, derivationInProof_2 c x (𝓛.ρ i) = 0
  hAevalNeZero : aeval x (matrixDependent fun i => subst c (𝓛.ρ i)) ≠ 0
  etale : AevalPderivCondition (Finset.univ.map 𝓛.e) (fun i => subst c (𝓛.R i)) (x ∘ .inl)
  dual : ∀ i j, V i (.inl j) = if i = j then 1 else 0
  tangent : ∀ i, DerivationPderivCondition 𝓛 c x (V i)
  existsSubmoduleSpan : ∀ i j, A i (.inl (𝓛.e j)) = if i = j then 1 else 0
  cInProof : ∀ k, DerivationPderivCondition 𝓛 c x (A k) ∧
    ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l, derivationInProof_2 c (x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * A k (.inl l) = 0

def MatrixIsSymmHermiteHermiteData {s r' : ℕ} {ι : Type} (x : ι → F) (A : Matrix (Fin s) ι F) (ν : Matrix (Fin r') ι F)
    (q : F → Prop) : Prop :=
  ∃ B : Fin s → ι, (A.submatrix id B).det ≠ 0 ∧ ∀ b y, (∀ j, (ν b + Matrix.vecMul y A) (B j) = 0) →
    ∀ l, q ((ν b + Matrix.vecMul y A) l / x l)

def SubMatrixLowRelEqCases {r' : ℕ} (x : σ ⊕ Fin r → F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F)
    (ν : Matrix (Fin r') (σ ⊕ Fin r) F)
    (Λ : ℝ) : Prop :=
  (∀ b, DerivationPderivCondition 𝓛 c x (ν b)) ∧ (∀ z : σ → F, ∃ y y', ∀ i, z i =
      (Matrix.vecMul y A + Matrix.vecMul y' ν) (.inl i)) ∧
    ∃ m : 𝓞 F, m ≠ 0 ∧ varLocalHeight m ≤ Λ ∧ (∀ w : FinitePlace F, MatrixIsSymmHermiteHermiteData x A ν fun t => w (m * t) ≤ 1) ∧
      ∀ w : InfinitePlace F, MatrixIsSymmHermiteHermiteData x A ν fun t => w t ≤ Real.exp Λ

def MatrixCardCondition_2 (x : σ ⊕ Fin r → F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (g : ℕ)
    (Λ : ℝ) : Prop :=
  ∃ (γ' : Type) (_ : Fintype γ') (c' : γ' → F) (r' : ℕ) (ν : Matrix (Fin r') (σ ⊕ Fin r) F),
      card γ' ≤ g ∧
    (∀ k, ht (c' k) ≤ Λ) ∧ r' ≤ card σ ∧ (∀ b l, QuotOfSize g (Sum.elim c' x) (ν b l)) ∧
        SubMatrixLowRelEqCases 𝓛 c x A ν Λ

def arithmeticRelativeForm {ι : Type} {s s' r' : ℕ} (ε : Fin s → σ) (x : ι → F) (V : Matrix σ ι F)
    (A : Matrix (Fin s') ι F)
    (ν : Matrix (Fin r') ι F) : PrimeSubfieldCondition ι s s' r' F :=
  ⟨x, fun l a => V (ε a) l / x l, fun l a => A a l / x l, fun l a => ν a l / x l⟩

def adjoinRootMaximalIdeal (u : Bool × Bool → Fˣ) (b : Bool) (y : F × F × ℤ × ℤ) : F :=
  y.1 / y.2.1 * (u (false, b) : F) ^ y.2.2.1 * (u (true, b) : F) ^ y.2.2.2
end Defs

def NumberFieldMatrixCondition_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ]
    [DecidableEq σ]
  (r r' s K k D W l' : ℕ) (𝓛 : IsAlgClosedCharZeroCondition_2 σ r) (c : 𝓛.γ → F) (ε : Fin s ≃ σ) (x : σ ⊕ Fin r → F)
  (V : Matrix σ (σ ⊕ Fin r) F)
  (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (J Λ : ℝ), 0 < r →
      s + r ≤ K → 0 < k → l' ≤ D →
  D ≤ W → 2 * k * (K * (D - l') + 4 * (K + 1) ^ 2) ≤ l' → EtalePointTangentFrames 𝓛 c x V A → SubMatrixLowRelEqCases 𝓛 c x A ν Λ →
  (100 * (K + 1) * (W + 1) ^ 2 : ℕ) * (cfInProof_2 F + Λ) ≤ J → ∑ l, ht (x l) ≤ K * J →
      FinitePlaceInfinitePlaceCondition x V (J / k) →
  let z := arithmeticRelativeForm ε x V A ν
  ∃ (u : Bool × Bool → Fˣ) (infinitePlaceInProof : InfinitePlace F → EtaleCoordinates σ s 𝓛.s r)
      (κ₁ : FinitePlace F → EtaleCoordinates σ s 𝓛.s r),
    (∀ b, ht (u b : F) ≤ (6 * K + 1) * J) ∧ (∀ κ ∈ Set.range infinitePlaceInProof ∪ Set.range κ₁, κ.RegularImpl z W) ∧
    (∀ (w : InfinitePlace F) i, w (adjoinRootMaximalIdeal u (infinitePlaceInProof w).real ((infinitePlaceInProof w).evalIdentity_2 z i)) ≤ 1) ∧
    (∀ (w : FinitePlace F) i, w (adjoinRootMaximalIdeal u (κ₁ w).real ((κ₁ w).evalIdentity_2 z i)) ≤ 1) ∧
    finrank ℚ F * J ≤ infinitePlaceMult_2 (fun κ : EtaleCoordinates σ s 𝓛.s r => adjoinRootMaximalIdeal u κ.real (κ.mvPolynomialInProof_4 z D W l')) infinitePlaceInProof κ₁

variable (a : ℕ) (G : ℕ → ℕ)

def NumberFieldMatrixCondition_26 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ γ' : Type) [Fintype σ]
    [DecidableEq σ] [Fintype γ']
  (s r r' δ g D W l' : ℕ) (𝓛 : IsAlgClosedCharZeroCondition_2 σ r) (c₀ : 𝓛.γ → F) (ε : Fin s ≃ σ) (c' : γ' → F)
  (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (Λ : ℝ), 0 < 𝓛.s → s + r ≤ a → r' ≤ s → l' ≤ D → D ≤ W → W ≤
      a ^ 3 → 𝓛.CardNatAbsCondition g →
  card γ' ≤ g → (∀ k, ht (c' k) ≤ Λ) → (∀ i, (subst c₀ (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) →
      EtalePointTangentFrames 𝓛 c₀ x V A →
  SubMatrixLowRelEqCases 𝓛 c₀ x A ν Λ → (∀ b l, QuotOfSize g (Sum.elim c' x) (ν b l)) →
  (MvPolynomialAevalCondition_2 (G g) (G g * (heightImpl c₀ + Λ)) fun i => x (.inl (𝓛.e i))) ∨
  ∃ (γ Φ ψ : Type) (_ : Fintype γ) (_ : Fintype Φ) (_ : Fintype ψ) (𝓜 : ModelInProof γ 𝓛.s Φ Unit)
      (I : Ideal (MvPolynomial γ ℤ))
    (c : γ → F) (j : 𝓛.γ → γ) (𝒩 : NameSpanChartKindData σ s 𝓛.s r r' Φ ψ) (ϑ : F) (v : Φ → F), IsAdmissibleImpl (G g) 𝓜 I ∧
        𝒩.classes.CardNatAbsCondition (G g) ∧
    AevalCondition_2 I c ∧ (∀ k, ht (c k) ≤ G g * (heightImpl c₀ + Λ)) ∧
    (∀ (S : Type) [CommRing S] (c'' : γ → S) T Θ (v' : Φ → S), AevalCondition_2 I c'' →
        IsPointInProof 𝓜 c'' T Θ v' →
      𝒩.MatrixPosCardBitsData 𝓛 δ D W l' (c'' ∘ j) T v') ∧
    IsPointInProof 𝓜 c (fun i => x (.inl (𝓛.e i))) ϑ v ∧
        (∀ f, ht (v f) ≤ G g * (heightImpl c₀ + Λ + ∑ l, ht (x l))) ∧
    (𝒩.name.map fun o => o.elim 0 v) = arithmeticRelativeForm ε x V A ν ∧
    ∀ κ : EtaleCoordinates σ s 𝓛.s r, κ.RegularImpl (arithmeticRelativeForm ε x V A ν) W → κ ∈ Set.range 𝒩.chartImpl

def NumberFieldCardCondition : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ]
    [DecidableEq σ] (r : ℕ) (𝓛 : IsAlgClosedCharZeroCondition_2 σ r)
  (c : 𝓛.γ → F) (K k δ l y g Q : ℕ) (x : σ ⊕ Fin r → F) V A (J Λ : ℝ), 0 < r → 0 < 𝓛.s → 0 < k →
      card σ + r ≤ K →
  (∀ i, (subst c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) → (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y →
  100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a → 𝓛.CardNatAbsCondition g → EtalePointTangentFrames 𝓛 c x V A →
      MatrixCardCondition_2 𝓛 c x A g Λ →
  (Q + 2) ^ G g * (heightImpl c + Λ + logFinrank (G g) F) ≤ J → ∑ l, ht (x l) ≤ K * J →
      FinitePlaceInfinitePlaceCondition x V (J / k) →
    MvPolynomialAevalCondition_2 (G g) (J / (Q + 1)) fun i => x (.inl (𝓛.e i))

def NumberFieldRelativeInequalityAt : Prop := ∀ (F : Type) [Field F] [NumberField F] (K k L Q s r : ℕ)
    (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r) (c : 𝓛.γ → F)
  (x : Fin s ⊕ Fin r → F) V A (J : ℝ), 0 < k → k ≤ 2 ^ L → 0 < s → 0 < r → s + r ≤ K → 𝓛.s = s →
      𝓛.CardNatAbsCondition (2 ^ 2 ^ L) →
  EtalePointTangentFrames 𝓛 c x V A → ((Q + 2) ^ 2 ^ 2 ^ arithmeticOne_2 K k L : ℕ) *
      (heightImpl c + logFinrank (2 ^ 2 ^ arithmeticOne_2 K k L) F) ≤ J →
  ∑ l, ht (x l) ≤ K * J → FinitePlaceInfinitePlaceCondition x V (J / k) →
      MvPolynomialAevalCondition_2 (2 ^ 2 ^ arithmeticOne_2 K k L) (J / (Q + 1)) (x ∘ .inl)

def ArithmeticRelativeFormCondition_5 : Prop := NumberFieldFinitePlaceCondition_2 → NumberFieldInfinitePlaceCondition_13 → NumberFieldMatrixCondition_4
def ArithmeticRelativeFormCondition : Prop := MvPolynomialBoundedDegreeCondition → MonotoneConditionCondition → ∀ a G G', GrowthSteps.MatrixTranslateIsSymmPhaseCases a G G' → NumberFieldMvPolynomialCondition_7 a G →
    NumberFieldMatrixCondition_26 a G'
def ArithmeticRelativeFormCondition_7 : Prop := NumberFieldLogFinrankCondition → MonotoneConditionCondition → NumberFieldMatrixCondition_4 → ModelIdealCondition_8 → ∀ a G G',
    GrowthSteps.MatrixTranslateIsSymmPhaseCases a G G' →
  NumberFieldMatrixCondition_26 a G → ModelIsAdmissibleCondition_2 a G → NumberFieldCardCondition a G'
def ArithmeticRelativeFormCondition_3 : Prop := NumberFieldLogFinrankCondition → MonotoneConditionCondition → (∀ a, NumberFieldCardCondition a (existsLogCard a 8)) → NumberFieldRelativeInequalityAt

end Arithmetic.RelativeForm

end

noncomputable section
namespace Arithmetic.RelativeForm
open Polynomial NumberField Module Arithmetic.One Arithmetic.AllDegreesForm
open AbcStatement (ht logarithmicRadical)

section Defs
variable (k : Type) {F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]

def lmulCharpoly (d : ℕ) (x₀ : F) : Fin d → k := fun i => (Algebra.lmul k F x₀).charpoly.coeff i

def integralIdentityCoeffIdentity (x₀ : F) : ℝ := ht x₀ - logarithmicRadical x₀ - cfInProof F

variable {k} {d : ℕ}

def valuationIdentity_5 (x₀ : F) (u : Fin d → k) : F :=
  let μ := rootMultiplicity x₀ ((arithmeticOne_3 (lmulCharpoly k d x₀)).map (algebraMap k F)) - 1;
  -aeval x₀ (hasseDeriv μ (∑ i, C (u i) * X ^ (i : ℕ))) / aeval x₀
      (derivative (hasseDeriv μ (arithmeticOne_3 (lmulCharpoly k d x₀))))

def PowerSeriesCoeffCondition (t u : Fin d → k) (γ : Fin d → PowerSeries k) : Prop :=
  (∀ l, PowerSeries.coeff 0 (γ l) = t l ∧ PowerSeries.coeff 1 (γ l) = u l) ∧
    ∀ f ∈ rangeCoeffSymbols γ, PowerSeries.coeff 0 f = 0 → f = 0

def valuationIdentity_9 (t u : Fin d → k) (f : MvPolynomial (Fin d) ℚ) : k :=
  (∑ l, MvPolynomial.aeval t (MvPolynomial.pderiv l f) * u l) / MvPolynomial.aeval t f

def PowerSeriesCoeffCondition_3 {σ ι : Type} [Fintype σ] (ξ : ι → MvPolynomial (Fin d) ℤ) (a : Fin d → k)
    (v : Matrix σ (Fin d) k) : Prop :=
  ∀ c : σ → k, ∃ γ : Fin d → PowerSeries k, (∀ l, PowerSeries.coeff 0 (γ l) = a l ∧
    PowerSeries.coeff 1 (γ l) = ∑ b, c b * v b l) ∧ ∀ i, MvPolynomial.aeval a (ξ i) = 0 →
        MvPolynomial.aeval γ (ξ i) = 0

def AlgebraMapDefsCondition (P : FinitePlace F) (w : FinitePlace k) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ z, P (algebraMap k F z) = w z ^ m
end Defs

def MvPolynomialEffectiveFormCondition : Prop := ∀ d : ℕ, ∃ (N : ℕ) (ξ : Fin N → MvPolynomial (Fin d) ℤ), N ≤ factorialInProof_3 d ∧
  (∀ i, V.EffectiveForm.Bounded (factorialInProof_3 d) (ξ i)) ∧
      ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (x₀ : F) (s : ℕ) (v : Matrix (Fin s) (Fin d) k), finrank k F = d → x₀ ≠ 0 →
        x₀ ≠ 1 →
    LinearIndependent k v.row → PowerSeriesCoeffCondition_3 ξ (lmulCharpoly k d x₀) v →
    FinitePlaceInfinitePlaceCondition (fun i : {i // MvPolynomial.aeval (lmulCharpoly k d x₀) (ξ i) ≠ 0} =>
        MvPolynomial.aeval (lmulCharpoly k d x₀) (ξ i))
      (Matrix.of fun b i => ∑ l, MvPolynomial.aeval (lmulCharpoly k d x₀)
          (MvPolynomial.pderiv l (ξ i)) * v b l)
      (s * integralIdentityCoeffIdentity x₀ - factorialInProof_3 d)

def CharZeroIsAlgClosedCondition_57 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (w : AbsoluteValue L ℝ) (d n q : ℕ) (N : ℝ)
  (ρ : L) (g : (PowerSeries L)[X]) (x : PowerSeries L), n ≤ d → g.Monic → g.natDegree = n →
      g.eval x = 0 → x ≠ 0 →
  (∀ s ∈ rangeCoeff_2 n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (powerSeriesCoeff s) ≤ 1) → q.Prime → d < q →
      IsNonarchimedean w →
  w q < 1 → 1 < N → w ρ ≤ 1 →
  (∀ s ∈ rangeCoeff_2 n g, s ≠ 0 → ∃ e : ℤ, w (PowerSeries.coeff 0 s) = N ^ (-e) ∧
      w (powerSeriesCoeff s - ρ * e) < 1) →
    ∃ e : ℚ, ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 x) = N ^ (-(e : ℝ)) ∧ w (powerSeriesCoeff x - ρ * e) < 1

def NumberFieldCharZeroCondition_3 : Prop := ∀ (k F L : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] [Field L]
  [CharZero L] [IsAlgClosed L] [Algebra k L] (d : ℕ) (x₀ : F) (σ : Fin d ≃ (F →ₐ[k] L))
      (u : Fin d → k)
  (γ : Fin d → PowerSeries k), finrank k F = d → PowerSeriesCoeffCondition (lmulCharpoly k d x₀) u γ → ∃ η : Fin d →
      PowerSeries L,
    arithmeticOne_3 (fun l => PowerSeries.map (algebraMap k L) (γ l)) = ∏ i, (X - C (η i)) ∧
      ∀ i, PowerSeries.coeff 0 (η i) = σ i x₀ ∧ PowerSeries.coeff 1 (η i) = σ i (valuationIdentity_5 x₀ u)

def NumberFieldAbsoluteValueCondition : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
  (w : AbsoluteValue F ℝ) (d : ℕ) (x₀ : F) (u : Fin d → k) (γ : Fin d → PowerSeries k),
      finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
  PowerSeriesCoeffCondition (lmulCharpoly k d x₀) u γ → (IsNonarchimedean w ∨ ∃ τ : F →+* ℂ, ∀ z, w z = ‖τ z‖) →
  let 𝒮 := rangeCoeffSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
  (∀ f ∈ 𝒮, w (algebraMap k F (valuationIdentity_9 (lmulCharpoly k d x₀) u f)) ≤ 1) →
    w (valuationIdentity_5 x₀ u) ≤ (4 * d * 4 ^ d * max 1 (w (d.factorial : F))⁻¹) ^ d * min (w x₀) (w (1 - x₀)) ∧
    ∀ q : ℕ, q.Prime → d < q → w q < 1 → w (valuationIdentity_5 x₀ u) ≤ min (w x₀) (w (1 - x₀)) ∧
      ∀ (N : ℝ) (ρ : k), 1 < N → w (algebraMap k F ρ) ≤ 1 →
          (∀ f ∈ 𝒮, MvPolynomial.aeval (lmulCharpoly k d x₀) f ≠ 0 →
        ∃ e : ℤ, w (algebraMap k F (MvPolynomial.aeval (lmulCharpoly k d x₀) f)) = N ^ (-e) ∧
          w (algebraMap k F (valuationIdentity_9 (lmulCharpoly k d x₀) u f - ρ * e)) < 1) → w x₀ = 1 →
              w (valuationIdentity_5 x₀ u) < 1

def NumberFieldMatrixCondition_8 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d s : ℕ) (x₀ : F)
  (v : Matrix (Fin s) (Fin d) k), finrank k F = d → LinearIndependent k v.row →
      (∀ b, ∃ γ, PowerSeriesCoeffCondition (lmulCharpoly k d x₀) (v b) γ) →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra k L) (ψ : Fin s → F →ₐ[k] L),
      (Matrix.of fun b a => ψ a (valuationIdentity_5 x₀ (v b))).det ≠ 0 ∧ ∀ C : Matrix (Fin s) (Fin s) k,
        (Matrix.of fun b a => ψ a (valuationIdentity_5 x₀ ((C * v) b))).det =
          algebraMap k L C.det * (Matrix.of fun b a => ψ a (valuationIdentity_5 x₀ (v b))).det

def NumberFieldBelowCondition : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    (ι : K →+* L),
  (∃ (below : FinitePlace L → FinitePlace K) (m : FinitePlace L → ℕ),
      (∀ W, 0 < m W ∧ ∀ z, W (ι z) = below W z ^ m W) ∧
    ∀ w, ∃ s : Finset (FinitePlace L), (∀ W, W ∈ s ↔ below W = w) ∧ finrank ℚ K * ∑ W ∈ s, m W =
        finrank ℚ L) ∧
  ∀ f : InfinitePlace K → ℝ, (finrank ℚ K : ℝ) * ∑ W : InfinitePlace L, W.mult * f (W.comap ι) =
    finrank ℚ L * ∑ w : InfinitePlace K, w.mult * f w

def NumberFieldFinitePlaceCondition_5 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
  (s : Finset (FinitePlace F)) (e : FinitePlace F → ℤ),
  (∀ P ∈ s, ∃ (w : FinitePlace k) (π : k), AlgebraMapDefsCondition P w ∧ order w π = 1 ∧
      order P (algebraMap k F π) = e P) →
    ∑ P ∈ s, ((e P : ℝ) - 1) * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) ≤
        finrank ℚ F * cfInProof F

def NumberFieldInfinitePlaceCondition_8 : Prop := ∀ (F : Type) [Field F] [NumberField F] (y : F), y ≠ 0 → y ≠ 1 →
  ∑ w : InfinitePlace F, w.mult * Real.log (min (w y) (w (1 - y))) +
    ∑ᶠ P : FinitePlace F, Real.log (min (P y) (P (1 - y))) ≤ finrank ℚ F * (2 - ht y)

def NumberFieldFinrankCondition_116 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d : ℕ) (x₀ : F),
  finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 → ∃ (s : Finset (FinitePlace F)) (logInProof : FinitePlace F → ℝ),
      (∀ P ∉ s, logInProof P = 0) ∧
    ∑ P ∈ s, logInProof P ≤ finrank ℚ F * (logarithmicRadical x₀ + cfInProof F + 10 * (d + 1) ^ 3) ∧
    ∀ (P : FinitePlace F) (w : FinitePlace k) (u : Fin d → k) (c : k) (e : ℕ), AlgebraMapDefsCondition P w →
      (∀ t : k, ∃ γ, PowerSeriesCoeffCondition (lmulCharpoly k d x₀) (t • u) γ) → w c ≤
          Ideal.absNorm w.maximalIdeal.asIdeal →
      (∀ f ∈ rangeCoeffSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
          MvPolynomial.aeval (lmulCharpoly k d x₀) f ≠ 0 →
        w (valuationIdentity_9 (lmulCharpoly k d x₀) u f -
          c * order w ((d.factorial : k) ^ e * MvPolynomial.aeval (lmulCharpoly k d x₀) f)) ≤ 1) →
      P (valuationIdentity_5 x₀ u) ≤ Real.exp (logInProof P) * min (P x₀) (P (1 - x₀))

def NumberFieldMatrixCondition_9 : Prop := ∀ (k F ι : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d s e : ℕ)
  (x₀ : F) (v : Matrix (Fin s) (Fin d) k) (x : ι → k) (V : Matrix (Fin s) ι k), finrank k F = d →
      x₀ ≠ 0 → x₀ ≠ 1 →
  LinearIndependent k v.row → (∀ c : Fin s → k, ∃ γ,
      PowerSeriesCoeffCondition (lmulCharpoly k d x₀) (fun l => ∑ b, c b * v b l) γ) →
  (∀ f ∈ rangeCoeffSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      MvPolynomial.aeval (lmulCharpoly k d x₀) f ≠ 0 →
    ∃ l, x l = (d.factorial : k) ^ e * MvPolynomial.aeval (lmulCharpoly k d x₀) f ∧
      ∀ b, V b l / x l = valuationIdentity_9 (lmulCharpoly k d x₀) (v b) f) →
  FinitePlaceInfinitePlaceCondition x V (s * integralIdentityCoeffIdentity x₀ - factorialInProof_3 d)

def ArithmeticRelativeFormCondition_13 : Prop := IsDomainAevalCondition → CharZeroIsAlgClosedCondition_24 → CharZeroIsAlgClosedCondition_12 → CharZeroIsAlgClosedCondition_57
def ArithmeticRelativeFormCondition_4 : Prop := MvPolynomialFactorialCondition → CharZeroIsAlgClosedCondition_24 → NumberFieldCharZeroCondition_3
def ArithmeticRelativeFormCondition_10 : Prop := MvPolynomialFactorialCondition → NumberFieldCharZeroCondition_3 → CharZeroIsAlgClosedCondition_19 → CharZeroIsAlgClosedCondition_18 →
    CharZeroIsAlgClosedCondition_57 → NumberFieldAbsoluteValueCondition
def ArithmeticRelativeFormCondition_9 : Prop := NumberFieldCharZeroCondition_3 → NumberFieldMatrixCondition_8
def ArithmeticRelativeFormCondition_12 : Prop := NumberFieldAbsoluteValueCondition → NumberFieldFinitePlaceCondition_5 → NumberFieldFinrankCondition_116
def ArithmeticRelativeFormCondition_11 : Prop := NumberFieldAbsoluteValueCondition → NumberFieldMatrixCondition_8 → NumberFieldBelowCondition → NumberFieldInfinitePlaceCondition_8 → NumberFieldFinrankCondition_116 → NumberFieldMatrixCondition_9
def ArithmeticRelativeFormCondition_8 : Prop := MvPolynomialFactorialCondition → NumberFieldMatrixCondition_9 → MvPolynomialEffectiveFormCondition

end Arithmetic.RelativeForm

end

noncomputable section
namespace Arithmetic.RelativeForm
open MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm Arithmetic.One Arithmetic.AllDegreesForm
  Arithmetic.AllDegreesForm.UniformVojtaSteps
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)
open AbcStatement (ht tower)

section Defs
variable {k : Type} [Field k] {d : ℕ} (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin d) 0) (c : 𝓛.γ → k) (a : Fin d → k)
def LamAevalCondition : Prop := AevalPderivCondition (Finset.univ.map 𝓛.e) (fun i => subst c (𝓛.R i)) a
def UnivDerivationCondition (v : Matrix (Fin 𝓛.s) (Fin d) k) : Prop :=
  (∀ i j, v i (𝓛.e j) = if i = j then 1 else 0) ∧
  ∀ b, ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l, derivationInProof_2 c a (pderiv (.inr l) (𝓛.R i)) * v b l = 0
end Defs

def ArithmeticRelativeFormCondition_2 : Prop := ∀ (k : Type) [Field k] (d : ℕ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin d) 0) (c : 𝓛.γ → k)
    (a : Fin d → k),
  LamAevalCondition 𝓛 c a → ∃ v, UnivDerivationCondition 𝓛 c a v

def MvPolynomialAevalCondition_18 : Prop := ∀ (k ι : Type) [Field k] [Fintype ι] (T : Finset ι)
    (ρ : ι → MvPolynomial ι k) (a u : ι → k),
  AevalPderivCondition T ρ a → (∀ i ∉ T, ∑ l, u l * aeval a (pderiv l (ρ i)) = 0) → ∃ γ : ι → PowerSeries k,
    (∀ l, PowerSeries.coeff 0 (γ l) = a l ∧ PowerSeries.coeff 1 (γ l) = u l) ∧ ∀ i ∉ T,
        aeval γ (ρ i) = 0

def NumberFieldCardCondition_2 : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g : ℕ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin d) 0)
    (c : 𝓛.γ → k) (a : Fin d → k)
  (h : ℝ), 𝓛.CardNatAbsCondition g → LamAevalCondition 𝓛 c a → MvPolynomialAevalCondition_2 g h (a ∘ 𝓛.e) →
      ∃ (renameInProof_8 : IsAlgClosedCharZeroCondition_2 (Fin d) 0) (c' : renameInProof_8.γ → k),
    renameInProof_8.CardNatAbsCondition ((g + 2) ^ (d + 3)) ∧ LamAevalCondition renameInProof_8 c' a ∧ renameInProof_8.s + 1 = 𝓛.s ∧ heightImpl c' ≤
        heightImpl c + (g + 1) ^ d * h

variable (b : ℕ) (G : ℕ → ℕ)

def NumberFieldHeightCondition_2 : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g : ℕ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin d) 0)
    (c : 𝓛.γ → k) (a : Fin d → k),
  d ≤ b → 𝓛.CardNatAbsCondition g → LamAevalCondition 𝓛 c a → 𝓛.s = 0 → ∑ l, ht (a l) + d < G g * heightImpl c

def NumberFieldMatrixCondition_15 : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g N : ℕ)
    (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin d) 0) (c : 𝓛.γ → k)
  (a : Fin d → k) (v : Matrix (Fin 𝓛.s) (Fin d) k) (ξ : Fin N → MvPolynomial (Fin d) ℤ), d ≤ b →
      𝓛.CardNatAbsCondition g → LamAevalCondition 𝓛 c a →
  UnivDerivationCondition 𝓛 c a v → (∀ i, Bounded g (ξ i)) → MvPolynomialAevalCondition_2 (G g) (G g * heightImpl c) (a ∘ 𝓛.e) ∨
      PowerSeriesCoeffCondition_3 ξ a v

def NumberFieldMatrixCondition_6 : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g e N : ℕ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin d) 0)
    (c : 𝓛.γ → k)
  (a : Fin d → k) (v : Matrix (Fin 𝓛.s) (Fin d) k) (ξ : Fin N → MvPolynomial (Fin d) ℤ), 0 < e → e ≤
      g → 𝓛.CardNatAbsCondition g →
  LamAevalCondition 𝓛 c a → UnivDerivationCondition 𝓛 c a v → (∀ i, Bounded e (ξ i)) → (∀ i, a (𝓛.e i) ≠ 0) →
  ∃ (r : ℕ) (renameInProof_8 : IsAlgClosedCharZeroCondition_2 (Fin 𝓛.s) r) (c' : renameInProof_8.γ → k) (x : Fin 𝓛.s ⊕ Fin r → k) (V : _) (A : _)
    (f : {i // aeval a (ξ i) ≠ 0} → Fin 𝓛.s ⊕ Fin r), 0 < r ∧ 𝓛.s + r ≤ d + N + 1 ∧ renameInProof_8.s = 𝓛.s ∧
        renameInProof_8.CardNatAbsCondition (2 * g + 1) ∧
    heightImpl c' = heightImpl c ∧ EtalePointTangentFrames renameInProof_8 c' x V A ∧ x ∘ .inl = a ∘ 𝓛.e ∧
    (∀ i, x (f i) = aeval a (ξ i) ∧ ∀ j, V j (f i) = ∑ l, aeval a (pderiv l (ξ i)) * v j l) ∧
    ∀ l, ∃ P : MvPolynomial (Fin d) ℤ, Bounded e P ∧ x l = aeval a P

def NumberFieldFinrankCondition_26 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d : ℕ)
  (x₀ : F), finrank k F = d → ht x₀ ≤ ∑ l, ht (lmulCharpoly k d x₀ l) + d ∧
    ∀ (e : ℕ) (P : MvPolynomial (Fin d) ℤ), Bounded e P → ht (aeval (lmulCharpoly k d x₀) P) ≤
        e * d ^ 2 * (ht x₀ + 1) + e

def NumberFieldMatrixCondition_3 : Prop := ∀ (k σ ι ι' : Type) [Field k] [NumberField k] [Fintype σ] [DecidableEq σ]
    (f : ι → ι') (x : ι' → k)
  (V : Matrix σ ι' k) (g g' : ℝ), g' ≤ g → FinitePlaceInfinitePlaceCondition (x ∘ f) (V.submatrix id f) g →
      FinitePlaceInfinitePlaceCondition x V g'

def NumberFieldFinrankCondition_24 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d n L Q : ℕ) (x₀ : F)
  (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 → 𝓛.CardNatAbsCondition (2 ^ 2 ^ L) →
  LamAevalCondition 𝓛 c (lmulCharpoly k d x₀) → 0 < 𝓛.s → d + n + 2 ≤ L → ht x₀ / (n + 2) ≤ integralIdentityCoeffIdentity x₀ →
  ((Q + 2) ^ 2 ^ 2 ^ factorialInProof_18 d n L : ℕ) * (heightImpl c + logFinrank (2 ^ 2 ^ factorialInProof_18 d n L) k) ≤ ht x₀ →
  MvPolynomialAevalCondition_2 (2 ^ 2 ^ factorialInProof_18 d n L) (ht x₀ / (Q + 1)) (lmulCharpoly k d x₀ ∘ 𝓛.e)

def valuationEqAlgebraMap (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, L => existsLogCard d 3 (2 ^ 2 ^ L)
  | s + 1, L => (2 * (2 ^ 2 ^ factorialInProof_18 d n L + 1) ^ d * valuationEqAlgebraMap d n s
                  (factorialInProof_18 d n L + d + 3) + 2) ^ 2 ^ 2 ^ factorialInProof_18 d n L

def arithmeticRelativeForm_2 (d n : ℕ) : ℕ := 2 * valuationEqAlgebraMap d n d (d + n + 2)
def arithmeticRelativeForm_3 (d n : ℕ) : ℕ := 2 ^ 2 ^ (fun L => factorialInProof_18 d n L + d + 3)^[d] (d + n + 2)

def LiftCardConditionCondition : Prop := PrimeCharPCondition.CutOutInWeightImpl → NumberFieldCardCondition_2
def LangCondition_7 : Prop := ∀ b G G', GrowthSteps.MatrixTranslateIsSymmPhaseCases b G G' → LangImpl.NumberFieldPolynomialCondition G → CharZeroMvPolynomialCondition_4 b G →
    NumberFieldHeightCondition_2 b G'
def ArithmeticRelativeFormCondition_6 : Prop := MvPolynomialAevalCondition_18 → ∀ b G G', GrowthSteps.MatrixTranslateIsSymmPhaseCases b G G' → NumberFieldQuotOfSizeCondition G →
    CharZeroMvPolynomialCondition_4 b G →
  NumberFieldMatrixCondition_15 b G'
def AbcRelativeFixedDegreeCondition_2 : Prop := NumberFieldLogFinrankCondition → MonotoneConditionCondition → ArithmeticRelativeFormCondition_2 →
    (∀ d, NumberFieldMatrixCondition_15 d (existsLogCard d 3)) → NumberFieldMatrixCondition_6 →
  NumberFieldFinrankCondition_26 → NumberFieldMatrixCondition_3 → MvPolynomialEffectiveFormCondition → NumberFieldRelativeInequalityAt → NumberFieldFinrankCondition_24
def AbcRelativeFixedDegreeCondition : Prop := NumberFieldLogFinrankCondition → NumberFieldCardCondition_2 → (∀ d, NumberFieldHeightCondition_2 d (existsLogCard d 3)) →
    NumberFieldFinrankCondition_26 → NumberFieldFinrankCondition_24 →
  ∀ d n : ℕ, RelativeAt d n (arithmeticRelativeForm_2 d n) (arithmeticRelativeForm_3 d n)
def TowerFactorialCondition : Prop := MonotoneConditionCondition → ∀ d n : ℕ,
  arithmeticRelativeForm_2 d n ≤ tower 3 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) ∧
  arithmeticRelativeForm_3 d n ≤ tower 2 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1))

end Arithmetic.RelativeForm

end
