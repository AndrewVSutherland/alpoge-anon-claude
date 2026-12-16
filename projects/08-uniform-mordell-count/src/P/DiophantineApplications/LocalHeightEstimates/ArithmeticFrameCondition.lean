module
public import P.DiophantineApplications.PlaneModelHeights.LiftCondition
public import P.DiophantineApplications.LocalHeightEstimates.AbsoluteValueIsNonarchimedean
public import P.DiophantineApplications.LocalHeightEstimates.ArithmeticFrameCondition2
public import P.DiophantineApplications.LocalHeightEstimates.NumberFieldFinitePlaceCondition

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement Corollaries.ModelValuationSubringFieldAdjoinData Finset

open Classical in
def CharZeroSmoothCondition : Prop := CharZeroCardCarrierCondition → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K],
  IsCurveFunctionField k K → ∀ 𝓑 : MatrixIsSymmHermiteHermiteData k K, 𝓑.SmoothImpl → ∀ (M : Type) [Fintype M] [DecidableEq M]
    (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ M)) (j : 𝓑.CardCarrier ↪ M) (o : M) (a₀ a₁ : 𝓑.CardCarrier), o ∉ Set.range j → a₀ ≠ a₁ →
    ∀ (finiteSet_6 : M → Finset P.L) (finiteSet_2 fixInProof_5 : Finset K),
    (∀ i, ∀ u ∈ finiteSet_6 i, u ∈ P.intermediateFieldGt (insert (.inr i) (Set.range Sum.inl)) ∧ P.pd (.inr i) u ≠ 0) →
    (∀ u ∈ finiteSet_2, 𝓑.D u ≠ 0) → (∀ u ∈ fixInProof_5, 𝓑.D u ≠ 0) → ∃ Ξ hyInProof_2 : M → Finset P.L,
      FromBlocksDetCondition (P.pd ∘ Sum.inr) Ξ ∧ FromBlocksDetCondition (P.pd ∘ Sum.inr) hyInProof_2 ∧
      (∀ i, finiteSet_6 i ∪ (finiteSet_2 ∪ fixInProof_5).map ⟨P.x (.inr i), (P.x (.inr i)).injective⟩ ⊆ Ξ i ∩ hyInProof_2 i) ∧
      (∀ i l, l ≠ i → P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t ∈ Ξ i ∪ hyInProof_2 i) ∧
      (∀ i ∉ insert o (Set.range j), matrixIdentity_3 P j o a₀ a₁ i ∈ Ξ i) ∧
      ∀ i, ∀ u ∈ Ξ i ∪ hyInProof_2 i, u ∈ finiteSet_6 i ∨ (∃ f ∈ finiteSet_2 ∪ fixInProof_5, u = P.x (.inr i) f) ∨
        (∃ l, l ≠ i ∧ u = P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) ∨
          (i ∉ insert o (Set.range j) ∧ u = matrixIdentity_3 P j o a₀ a₁ i)

def CharZeroAbsoluteValueCondition_6 : Prop := ∀ (F M : Type) [Field F] [CharZero F] [Fintype M] (L : ℕ) (w : AbsoluteValue F ℝ)
  (μ : M → ℝ) (ν θ : ℝ), (∀ i, 0 < μ i) → 1 ≤ ν → 1 ≤ θ → (IsNonarchimedean w ∨ 2 ≤ θ) →
    (∀ j : ℕ, j ≤ L → w (j : F)⁻¹ ≤ θ) →
      ∃ S : ProjectiveVarietiesCondition_2 F M L, ∀ α ρ l a, a ∈ S.V α ρ l ↔ w a ≤ θ ^ l * (∏ i, μ i ^ α i) * ν ^ ρ

variable (G : ℕ → ℕ)

def NumberFieldCardCarrierCondition_18 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : MatrixIsSymmHermiteHermiteData F K)
  (P₀ : F[X][X]) (y : K) (g : ℕ) (H₀ H : ℝ) (q : 𝓑.CardCarrier → pointsImpl F K) (M : Type) [Fintype M] [DecidableEq M]
  (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ M)) (j : 𝓑.CardCarrier ↪ M) (o : M) (a₀ a₁ : 𝓑.CardCarrier), SizedImpl 𝓑 P₀ y g H₀ → H₀ ≤ H →
    (∀ b, MvPolynomialLenData 𝓑 y H (q b)) → ConstAlgebraMapClosedNData 𝓑 q → Fintype.card M ≤ g → o ∉ Set.range j → a₀ ≠ a₁ →
    ∃ (n : ℕ) (Φ : Fin n → K) (𝒰 : Finset P.L) (B : Set (pointsImpl F K)),
      n + 𝒰.card ≤ G g ∧ (∀ f, InlCondition F 𝓑.t y (G g) (G g * (1 + H₀)) (Φ f)) ∧
      (∀ u ∈ 𝒰, u ≠ 0 ∧ QuotOfSize (G g) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2)) u) ∧ B.encard ≤ G g ∧
      ∀ (x : M → pointsImpl F K) (z : PointImpl P.L F), (∀ i, x i ∉ B ∧ MvPolynomialLenData 𝓑 y H (x i) ∧ ∀ f, Φ f ∈ (x i).1) →
        DerivationPointPointsErrData P z (Sum.elim q x) → (∀ u ∈ 𝒰, z.val u ≠ 0) →
          (Matrix.of fun b c => valueImpl (x (j c)) (𝓑.s b)).det ≠ 0 ∧ (∀ a, z.val (subalgebraOpensDualNumber P j a o) ≠ 0) ∧
          ∀ i ∉ insert o (Set.range j), z.val (subalgebraOpensDualNumber P j a₀ i) ≠ 0 ∧ z.val (valuationIdentity_5 P j o a₀ a₁ i) ≠ 0 ∧
            ∀ i' ∉ insert o (Set.range j), i ≠ i' → z.val (matrixIdentity_3 P j o a₀ a₁ i) ≠ z.val (matrixIdentity_3 P j o a₀ a₁ i')

def NumberFieldCardCarrierCondition_23 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : MatrixIsSymmHermiteHermiteData F K)
  (P₀ : F[X][X]) (y : K) (g k : ℕ) (H₀ H : ℝ) (q : 𝓑.CardCarrier → pointsImpl F K) (M : Type) [Fintype M] [DecidableEq M]
  (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ M)) (j : 𝓑.CardCarrier ↪ M), SizedImpl 𝓑 P₀ y g H₀ → H₀ ≤ H → (∀ b, MvPolynomialLenData 𝓑 y H (q b)) →
    ConstAlgebraMapClosedNData 𝓑 q → Fintype.card M ≤ g →
    ∃ (n : ℕ) (Φ : Fin n → K) (𝒰 : Finset P.L) (S : Finset F) (Ξ : M → Finset P.L) (c : 𝓑.CardCarrier → F)
      (h : M → P.L) (m : 𝓑.CardCarrier → ℕ) (e : 𝓑.CardCarrier → 𝓑.CardCarrier → ℕ) (r N : ℕ) (B : Set (pointsImpl F K)),
      n + 𝒰.card ≤ G (g + k) ∧ (∀ f, InlCondition F 𝓑.t y (G (g + k)) (G (g + k) * (1 + H)) (Φ f)) ∧
      (∀ u ∈ 𝒰, u ≠ 0 ∧ QuotOfSize (G (g + k)) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2)) u) ∧
      S.card ≤ G g ∧ (∀ s ∈ S, s ≠ 0 ∧ ht s ≤ G g * (1 + H)) ∧
      (∀ i, ∀ u ∈ Ξ i, u ∈ 𝒰 ∧ P.pd (.inr i) u ∈ 𝒰 ∧ u ∈ P.intermediateFieldGt {.inr i}) ∧
      (∀ a, c a ≠ 0 ∧ 0 < m a ∧ ∀ b, e a b ≤ 2 ^ Fintype.card 𝓑.CardCarrier * m a) ∧ (∀ i, h i ∈ 𝒰) ∧ 0 < r ∧
      0 < N ∧ N ≤ 2 ^ G (g + k) ∧ B.encard ≤ G g ∧
      ∀ (x : M → pointsImpl F K) (z : PointImpl P.L F), (∀ i, x i ∉ B ∧ MvPolynomialLenData 𝓑 y H (x i) ∧ ∀ f, Φ f ∈ (x i).1) →
        DerivationPointPointsErrData P z (Sum.elim q x) → (∀ u ∈ 𝒰, z.val u ≠ 0) → ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ),
          (∀ i, 0 < μ i) →
          (∀ ν : ℝ, 1 ≤ ν → (∀ s ∈ S, w s ≤ ν) → (∀ i, ∀ u ∈ Ξ i, w (z.val (P.pd (.inr i) u / u)) ≤ μ i) →
            (∀ i, w (z.val (h i)) ≤
              max 1 (w (N : F)) * max 1 (w (N : F)⁻¹) * μ i ^ r * ν ^ ((r : ℝ) / (k + 1))) ∧
            ((∀ i l, l ≠ i → w (z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t))⁻¹ ≤ μ i) → ∀ a i,
              w (c a * z.val (subalgebraOpensDualNumber P j a i) ^ m a) ≤ max 1 (w (N : F)) * max 1 (w (N : F)⁻¹) *
                ((∏ b, μ (j b) ^ e a b) * μ i ^ m a * ν ^ ((m a : ℝ) / (k + 1))))) ∧
          (IsNonarchimedean w → (∀ s ∈ S, w s ≤ 1) → w (N : F) = 1 →
            (∀ i a, w (z.val (inlIdentity P (.inr i) a)) ≤ μ i) →
            (∀ i, w (z.val (h i)) ≤ μ i ^ r) ∧ ∀ a b, w (c a * z.val (matrixInlIdentity P j a b) ^ m a) ≤
              ∏ b', μ (j b') ^ e a b')

def NumberFieldSizedCondition_3 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : MatrixIsSymmHermiteHermiteData F K)
  (P₀ : F[X][X]) (y : K) (g : ℕ) (H₀ : ℝ), SizedImpl 𝓑 P₀ y g H₀ → 2 ≤ functionFieldGenus F K →
    ∃ (finiteSet_2 : Finset K) (S₀ : Finset F) (B : Set (pointsImpl F K)), finiteSet_2.card + S₀.card ≤ G g ∧
      (∀ u ∈ finiteSet_2, 𝓑.D u ≠ 0 ∧ InlCondition F 𝓑.t y (G g) (G g * (1 + H₀)) u) ∧ (∀ s ∈ S₀, s ≠ 0 ∧ ht s ≤ G g * (1 + H₀)) ∧
      B.encard ≤ G g ∧ ∀ (L : Type) [Field L] [Algebra F L] (D : Derivation F L L) (ι : K →ₐ[F] L)
        (z : PointImpl L F) (O : pointsImpl F K) (S : Finset L) (E : ℝ), O ∉ B →
        (∀ f ∈ O.1, ι f ∈ z.A ∧ z.val (ι f) = valueImpl O f) →
        (∀ s : F, algebraMap F L s ∈ z.A ∧ z.val (algebraMap F L s) = s) → (∀ f, D (ι f) = ι (𝓑.D f)) →
        (∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A) → (∀ u ∈ finiteSet_2, u ∈ O.1 ∧ 𝓑.D u ∈ O.1 ∧ valueImpl O u ≠ 0) →
        (∀ s ∈ S₀, algebraMap F L s ∈ S) → 0 ≤ E →
        MatrixDerivationCondition (fun _ : Unit => D) z S (fun _ => finiteSet_2.map ⟨ι, ι.injective⟩) E →
          ht (valueImpl O 𝓑.t) + ht (valueImpl O y) ≤ G g * (1 + H₀ + E)

def LiftCondition_119 : Prop := ValuationConditionJumpCondition → MvPolynomialBoundedDegreeCondition → DerivationValuationCondition → DerivationLinearIndependentCondition → CharZeroCardCarrierCondition →
  ∀ G G', Lift G G' → SubmonoidConditionRepCondition G → NumberFieldCardCarrierCondition_18 G'

def ArithmeticFrameCondition_9 : Prop := CharZeroAbsoluteValueCondition_6 → Arithmetic.SuperellipticCurves.Frame.LocalImpl.NumberFieldSupportCondition_2 → ValuationConditionJumpCondition → CharZeroDerivationCondition_4 → NumberFieldDerivationCondition →
  CardCarrierPowerSeriesCondition → CharZeroLinearIndependentCondition → DerivationLinearIndependentCondition → CardNatAbsCondition_2 → MvPolynomialCoeffCondition_2 → ∀ G G', Lift G G' → SubmonoidConditionRepCondition G →
    NumberFieldSizedCondition G → NumberFieldCardCarrierCondition_2 G → NumberFieldCardCarrierCondition G → NumberFieldCardCarrierCondition_3 G → CharZeroMvPolynomialCondition_11 G → NumberFieldCardCarrierCondition_23 G'

def LiftCondition_121 : Prop := ValuationConditionJumpCondition → DerivationValuationCondition → CharZeroLinearIndependentCondition → ∀ G G', Lift G G' → SubmonoidConditionRepCondition G → NumberFieldSizedCondition G →
  NumberFieldSizedCondition_3 G'

def ArithmeticFrameCondition_6 : Prop := Arithmetic.SuperellipticCurves.Frame.LocalImpl.NumberFieldSupportCondition →
  Arithmetic.SuperellipticCurves.Frame.LocalImpl.NumberFieldSupportCondition_2 → Arithmetic.CurveFunctionFields.CoeffWeightedHomogeneousComponent.ArithmeticCondition_66 → Arithmetic.CurveFunctionFields.CoeffWeightedHomogeneousComponent.MaxCondition_6 →
  Arithmetic.CurveFunctionFields.CoeffWeightedHomogeneousComponent.ArithmeticCondition_99 → Arithmetic.CurveFunctionFields.CoeffWeightedHomogeneousComponent.AbsoluteValueIsNonarchimedean_2 → Arithmetic.CurveFunctionFields.CoeffWeightedHomogeneousComponent.NumberFieldDerivationCondition_2 → CharZeroSmoothCondition → CharZeroAbsoluteValueCondition_6 → LiftCondition_119 → ArithmeticFrameCondition_9 →
    LiftCondition_121 → LiftCondition_40

end Corollaries.Curves
