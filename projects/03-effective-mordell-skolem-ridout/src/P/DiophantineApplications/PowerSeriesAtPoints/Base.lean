module
public import P.DiophantineApplications.CurveFunctionFields.Smooth
public import P.EffectiveVojtaInequality.UltrafilterFrames.Dominates

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic.V AbcStatement Finset

structure Base (σ : Type) : Type 1 where
  k : Type
  [field : Field k]
  [charZero : CharZero k]
  b : σ → k
  adjoin_eq : adjoin ℚ (Set.range b) = ⊤

attribute [instance] Base.field Base.charZero

section Defs
variable {k F : Type} [Field k] [Field F]

def TendstoHeightPushCondition (z : PointImpl k F) (Γ : Finset k) : Prop := (∀ g ∈ Γ, g ∈ z.A) ∧ ∀ q : ℚ, (q : k) ∈ z.A

def supportMonomial_8 (z : PointImpl k F) (B : k[X]) : F[X] := ∑ j ∈ B.support, monomial j (z.val (B.coeff j))

def spec (z : PointImpl k F) (G : k[X][X]) : F[X][X] := ∑ i ∈ G.support, monomial i (supportMonomial_8 z (G.coeff i))

def Over {L : Type} [Field L] [Algebra k L] (z : PointImpl L F) (z₀ : PointImpl k F) : Prop :=
  ∀ c ∈ z₀.A, algebraMap k L c ∈ z.A ∧ z.val (algebraMap k L c) = z₀.val c

def BirationalImpl (G G' : k[X][X]) : Prop := ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (t y t' y' : K),
  IsModel G t y ∧ IsModel G' t' y'

def IsNonarchimedeanCondition (w : AbsoluteValue F ℝ) (N : ℕ) (x : F) (B : ℝ) : Prop := w x ≤ N * B ∧ (IsNonarchimedean w → w x ≤ B)

def infinitePlaceMult_5 [NumberField F] (a : InfinitePlace F → F) (b : FinitePlace F → F) : ℝ :=
  (∑ v : InfinitePlace F, v.mult * Real.log (v (a v)) + ∑ᶠ w : FinitePlace F, Real.log (w (b w))) / finrank ℚ F

def MatrixDerivationCondition {L M : Type} [Field L] [Algebra k L] [Fintype M] [NumberField F] (D : M → Derivation k L L) (z : PointImpl L F)
    (S : Finset L) (Ξ : M → Finset L) (E : ℝ) : Prop :=
  ∀ (a : M → InfinitePlace F → L) (b : M → FinitePlace F → L), (∀ i v, a i v ∈ Ξ i) → (∀ i w, b i w ∈ Ξ i) →
    (∀ w : FinitePlace F, (∀ c ∈ S, w (z.val c) = 1) → ∀ i, w (z.val (b i w)) = 1) →
      ∑ i, infinitePlaceMult_5 (fun v => z.val (D i (a i v) / a i v)) (fun w => z.val (D i (b i w) / b i w)) ≤ E

def FromBlocksDetCondition {L M : Type} [Field L] [Algebra k L] (D : M → Derivation k L L) (Ξ : M → Finset L) : Prop :=
  ∃ r : M → ℕ, Function.Injective r ∧ ∀ i, ∀ u ∈ Ξ i, D i u ≠ 0 ∧ ∀ j, r i < r j → D j u = 0

variable {K : Type} [Field K] [Algebra k K] {𝓑 : MatrixIsSymmHermiteHermiteData k K} {M : Type} [DecidableEq M]
  (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ M)) (j : 𝓑.CardCarrier ↪ M)

def matrixInlIdentity (a b : 𝓑.CardCarrier) : P.L := (Matrix.of fun b' c => inlIdentity P (.inr (j c)) b')⁻¹ a b

def subalgebraOpensDualNumber (a : 𝓑.CardCarrier) (i : M) : P.L := ∑ b, matrixInlIdentity P j a b * inlIdentity P (.inr i) b

def matrixIdentity_3 (o : M) (a₀ a : 𝓑.CardCarrier) (i : M) : P.L :=
  subalgebraOpensDualNumber P j a i / subalgebraOpensDualNumber P j a o / (subalgebraOpensDualNumber P j a₀ i / subalgebraOpensDualNumber P j a₀ o)

def valuationIdentity_5 (o : M) (a₀ a₁ : 𝓑.CardCarrier) (i : M) : P.L := P.pd (.inr i) (matrixIdentity_3 P j o a₀ a₁ i) / subalgebraOpensDualNumber P j a₀ i
end Defs

def UnivFilterCondition : Prop := ∀ (σ : Type) [Finite σ] (Γ : (X : Base σ) → Finset X.k), ∃ (n : ℕ) (X : Fin n → Base σ),
  ∀ (F : Type) [Field F] [CharZero F] (b : σ → F), ∃ (i : Fin n) (z : PointImpl (X i).k F), TendstoHeightPushCondition z (Γ (X i)) ∧
    ∀ s, (X i).b s ∈ z.A ∧ z.val ((X i).b s) = b s

def MatrixTranslateIsSymmPhaseCases : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X]) (t y : K)
  (D : Derivation k K K), IsModel G t y → ∀ Γ : Finset K, ∃ (Γ₀ : Finset k) (B : k[X]), B.Monic ∧
    (∀ i, B.coeff i ∈ Γ₀) ∧ ∀ (F : Type) [Field F] (z₀ : PointImpl k F), TendstoHeightPushCondition z₀ Γ₀ → ∀ t' y' : F,
      (spec z₀ G).evalEval t' y' = 0 → (supportMonomial_8 z₀ B).eval t' ≠ 0 → ∃ z : PointImpl K F, TendstoHeightPushCondition z Γ ∧ Over z z₀ ∧
        z.val t = t' ∧ z.val y = y' ∧ ∀ D' : Derivation ℤ F F, D t = 1 → (∀ c, D' (z₀.val c) = 0) →
          ∀ g ∈ Γ, D' (z.val g) = z.val (D g) * D' t'

def MvPolynomialNumberFieldCondition : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X]) (t y : K)
  (D : Derivation k K K), IsModel G t y → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (P : PadicAlgClCondition D ι)
    (Γ : Finset P.L), ∃ (Γ₀ : Finset k) (N : ℕ), ∀ (F : Type) [Field F] (z₀ : PointImpl k F), TendstoHeightPushCondition z₀ Γ₀ →
      ∀ T : Set (F × F), (∀ p ∈ T, (spec z₀ G).evalEval p.1 p.2 = 0) → N < (Prod.fst '' T).encard →
        ∃ z : PointImpl P.L F, TendstoHeightPushCondition z Γ ∧ Over z z₀ ∧ ∀ i, (z.val (P.x i t), z.val (P.x i y)) ∈ T

def CharZeroPointCondition_4 : Prop := ∀ (k : Type) [Field k] [CharZero k] (G : k[X][X]),
  (∃ (K : Type) (_ : Field K) (_ : Algebra k K) (t y : K), IsCurveFunctionField k K ∧ IsModel G t y) ∨
    ∃ Γ : Finset k, ∀ (F : Type) [Field F] [CharZero F] (z : PointImpl k F), TendstoHeightPushCondition z Γ →
      ∀ (K : Type) [Field K] [Algebra F K] (t y : K), IsCurveFunctionField F K → ¬ IsModel (spec z G) t y

def CharZeroPointCondition_3 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X]) (t y : K),
  IsCurveFunctionField k K → IsModel G t y → ∃ Γ : Finset k, ∀ (F : Type) [Field F] [CharZero F] (z : PointImpl k F), TendstoHeightPushCondition z Γ →
    ∀ (K' : Type) [Field K'] [Algebra F K'] (t' y' : K'), IsModel (spec z G) t' y' → functionFieldGenus F K' = functionFieldGenus k K

def CharZeroBirationalCondition : Prop := ∀ (k : Type) [Field k] [CharZero k] (G G' : k[X][X]), BirationalImpl G G' → ∃ Γ : Finset k,
  ∀ (F : Type) [Field F] (z : PointImpl k F), TendstoHeightPushCondition z Γ → ∀ (K : Type) [Field K] [Algebra F K] (t y : K),
    IsModel (spec z G) t y → ∃ t' y' : K, IsModel (spec z G') t' y'

def CharZeroIsAlgebraicCondition_2 : Prop := ∀ (K : Type) [Field K] [CharZero K] (τ : Type) [Fintype τ] (y : τ → K) (f : K),
  IsAlgebraic (adjoin ℚ (Set.range y)) f → ∃ (Γ : Finset K) (C : ℝ), 0 ≤ C ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : PointImpl K F), TendstoHeightPushCondition z Γ → ht (z.val f) ≤ C * (1 + ∑ i, ht (z.val (y i)))

def NumberFieldIsGaloisCondition_3 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (G : k[X][X]) (t y : K) (n : ℕ),
  IsModel G t y → G.IsPrimitive → DegreeLe G n → ∀ (k₀ : Subfield k) (p : Fin (2 * n ^ 2 + 1) → k × k),
    Function.Injective (Prod.fst ∘ p) → (∀ i, (p i).1 ∈ k₀ ∧ (p i).2 ∈ k₀ ∧ G.evalEval (p i).1 (p i).2 = 0) →
      ∃ c : k, c ≠ 0 ∧ ∀ i j, c * (G.coeff i).coeff j ∈ k₀

def CharZeroDegreeLeCondition_4 : Prop := ∀ n, ∃ c : ℕ, ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X])
  (t y : K), IsCurveFunctionField k K → IsModel G t y → DegreeLe G n →
    (pointsImpl k K).encard ≤ c * ((Prod.fst '' {p : k × k | G.evalEval p.1 p.2 = 0}).encard + 1) ∧
      (G.IsPrimitive → {p : k × k | G.evalEval p.1 p.2 = 0}.encard ≤ (pointsImpl k K).encard + c) ∧ functionFieldGenus k K ≤ c

def NormedAddCommGroupInnerProduct_3 (n : ℕ → ℕ) : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  2 ≤ functionFieldGenus k K → ∃ (G : k[X][X]) (t y : K), IsModel G t y ∧ DegreeLe G (n (functionFieldGenus k K))

def TowerConstantsImpl (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop := ∀ (σ : Type) [Fintype σ] (X : Base σ), ∃ T : Finset X.k, 0 ∉ T ∧
  ∀ (K : Type) [Field K] [Algebra X.k K] (G : X.k[X][X]) (t y : K) (D : Derivation X.k K K), IsModel G t y → D t = 1 →
    ∀ (A M : Type) [Fintype A] [Fintype M] [DecidableEq A] [DecidableEq M] (P : PadicAlgClCondition D (A ⊕ M)) (S : Finset P.L)
      (Ξ : M → Finset P.L), 0 ∉ S → (∀ c ∈ T, algebraMap X.k P.L c ∈ S) → (∀ a, P.x (.inl a) t ∈ S) →
      FromBlocksDetCondition (P.pd ∘ Sum.inr) Ξ → ∀ ε > (0 : ℝ), ∃ Γ : Finset P.L, ∀ d ∈ 𝒟, ∃ C : ℝ,
        ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (z : PointImpl P.L F) (H : ℝ), TendstoHeightPushCondition z Γ → 0 ≤ H →
          (∀ s, ht (z.val (algebraMap X.k P.L (X.b s))) ≤ H) → (∀ i, ht (z.val (P.x i t)) + ht (z.val (P.x i y)) ≤ H) →
            MatrixDerivationCondition (P.pd ∘ Sum.inr) z S Ξ (2 * ∑ c ∈ S, ht (z.val c) + ε * H + err C (Real.log |(discr F : ℝ)|) / d)

def SpaceAnalyticOnNhdCondition : Prop := ∀ (σ : Type) [Fintype σ] (X : Base σ) (K : Type) [Field K] [Algebra X.k K]
  (𝓑 : MatrixIsSymmHermiteHermiteData X.k K) (y : K), IsCurveFunctionField X.k K → 2 ≤ functionFieldGenus X.k K →
    ∃ (Ξ Γ : Finset K) (S : Finset X.k) (C : ℝ), (∀ u ∈ Ξ, 𝓑.D u ≠ 0) ∧ 0 ∉ S ∧ 0 ≤ C ∧
      ∀ (F : Type) [Field F] [NumberField F] (z : PointImpl K F) (E : ℝ) (S' : Finset K), TendstoHeightPushCondition z Γ → 0 ≤ E →
        (∀ c ∈ S, algebraMap X.k K c ∈ S') → MatrixDerivationCondition (fun _ : Unit => 𝓑.D) z S' (fun _ => Ξ) E →
          ht (z.val 𝓑.t) + ht (z.val y) ≤ C * (1 + ∑ s, ht (z.val (algebraMap X.k K (X.b s))) + E)

def CharZeroCardCarrierCondition : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  ∀ (𝓑 : MatrixIsSymmHermiteHermiteData k K) (M : Type) [DecidableEq M] (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ M)) (j : 𝓑.CardCarrier ↪ M),
    (∀ a, ∀ i ∉ Set.range j, subalgebraOpensDualNumber P j a i ≠ 0) ∧ ∀ o ∉ Set.range j, ∀ a₀ a₁, a₀ ≠ a₁ →
      ∀ i ∉ insert o (Set.range j), valuationIdentity_5 P j o a₀ a₁ i ≠ 0 ∧
        ∀ i' ∉ insert o (Set.range j), i' ≠ i → P.pd (.inr i') (matrixIdentity_3 P j o a₀ a₁ i) = 0

def CharZeroSmoothCondition_7 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  ∀ 𝓑 : MatrixIsSymmHermiteHermiteData k K, 𝓑.SmoothImpl → Nonempty 𝓑.CardCarrier → ∀ (M : Type) [Fintype M] [DecidableEq M]
    (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ M)) (j : 𝓑.CardCarrier ↪ M), ∃ Γ₁ : Finset P.L, ∀ η > (0 : ℝ),
      ∃ (S Γ : Finset P.L) (Ξ : M → Finset P.L) (c : 𝓑.CardCarrier → P.L) (h : M → P.L) (m : 𝓑.CardCarrier → ℕ)
        (e : 𝓑.CardCarrier → 𝓑.CardCarrier → ℕ) (n N : ℕ), (∀ g ∈ S, g ∈ P.intermediateFieldGt (Set.range Sum.inl)) ∧
        (∀ i, ∀ u ∈ Ξ i, u ∈ P.intermediateFieldGt (insert (.inr i) (Set.range Sum.inl)) ∧ P.pd (.inr i) u ≠ 0) ∧
        (∀ a, c a ≠ 0 ∧ 0 < m a ∧ ∀ b, e a b ≤ 2 ^ Fintype.card 𝓑.CardCarrier * m a) ∧ (∀ i, h i ≠ 0) ∧ 0 < n ∧
        ∀ (F : Type) [Field F] (z : PointImpl P.L F), TendstoHeightPushCondition z Γ → ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ),
          (∀ i, 0 < μ i) →
          (∀ ν : ℝ, 1 ≤ ν → (∀ g ∈ Γ₁, w (z.val g) ≤ ν) → (∀ i, ∀ u ∈ Ξ i, w (z.val (P.pd (.inr i) u / u)) ≤ μ i) →
            (∀ i, IsNonarchimedeanCondition w N (z.val (h i)) (μ i ^ n * ν ^ (η * n))) ∧
            ((∀ i l, w (z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t)⁻¹) ≤ μ i) → ∀ a i,
              IsNonarchimedeanCondition w N (z.val (c a * subalgebraOpensDualNumber P j a i ^ m a))
                ((∏ b, μ (j b) ^ e a b) * μ i ^ m a * ν ^ (η * m a)))) ∧
          (IsNonarchimedean w → (∀ g ∈ S, w (z.val g) ≤ 1) → (∀ i a, w (z.val (inlIdentity P (.inr i) a)) ≤ μ i) →
            (∀ i, w (z.val (h i)) ≤ μ i ^ n) ∧
              ∀ a b, w (z.val (c a * matrixInlIdentity P j a b ^ m a)) ≤ ∏ b', μ (j b') ^ e a b')

def CharZeroSmoothCondition_5 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  ∀ 𝓑 : MatrixIsSymmHermiteHermiteData k K, 𝓑.SmoothImpl → ∀ (M : Type) [Fintype M] [DecidableEq M] (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ M))
    (j : 𝓑.CardCarrier ↪ M) (o : M) (a₀ a₁ : 𝓑.CardCarrier), o ∉ Set.range j → a₀ ≠ a₁ → ∃ (Γ₁ : Finset P.L) (C₁ : ℝ), 0 ≤ C₁ ∧
      ∀ η > (0 : ℝ), ∀ finiteSet_2 : Finset K, (∀ u ∈ finiteSet_2, 𝓑.D u ≠ 0) → ∃ (S₀ Γ : Finset P.L) (Ξ hyInProof_2 : M → Finset P.L) (C : ℝ),
        0 ∉ S₀ ∧ (∀ g ∈ S₀, g ∈ P.intermediateFieldGt (Set.range Sum.inl)) ∧ FromBlocksDetCondition (P.pd ∘ Sum.inr) Ξ ∧
        FromBlocksDetCondition (P.pd ∘ Sum.inr) hyInProof_2 ∧ ∀ (F : Type) [Field F] [NumberField F] (z : PointImpl P.L F) (S : Finset P.L)
          (E H : ℝ), TendstoHeightPushCondition z Γ → S₀ ⊆ S → 0 ≤ E → 0 ≤ H → (∀ g ∈ Γ₁, ht (z.val g) ≤ H) →
          MatrixDerivationCondition (P.pd ∘ Sum.inr) z S Ξ E → MatrixDerivationCondition (P.pd ∘ Sum.inr) z S hyInProof_2 E →
            (∀ i, MatrixDerivationCondition (fun _ : Unit => P.pd (.inr i)) z S (fun _ => finiteSet_2.map ⟨P.x (.inr i), (P.x (.inr i)).injective⟩)
              (C₁ * (E + η * H) + C)) ∧
            ∀ i i', i ∉ insert o (Set.range j) → i' ∉ insert o (Set.range j) →
              (∀ a, ht (z.val (matrixIdentity_3 P j o a₀ a i)) ≤ C₁ * (E + η * H) + C) ∧
                ht (z.val (valuationIdentity_5 P j o a₀ a₁ i / valuationIdentity_5 P j o a₀ a₁ i')) ≤ C₁ * (E + η * H) + C

def CharZeroSmoothCondition_3 (n : ℕ → ℕ) : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  ∀ (𝓑 : MatrixIsSymmHermiteHermiteData k K) (G : k[X][X]) (y : K), 𝓑.SmoothImpl → IsModel G 𝓑.t y → ∀ (M : Type) [Fintype M] [DecidableEq M]
    (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ M)) (j : 𝓑.CardCarrier ↪ M) (o : M) (a₀ a₁ : 𝓑.CardCarrier), o ∉ Set.range j → a₀ ≠ a₁ →
    functionFieldGenus k K + 2 * n (functionFieldGenus k K) ^ 2 + 2 ≤ Fintype.card M →
      ∃ G' : P.L[X][X], BirationalImpl (G.map (mapRingHom (algebraMap k P.L))) G' ∧ DegreeLe G' (n (functionFieldGenus k K)) ∧
        ∀ l l', (G'.coeff l).coeff l' ∈ adjoin ℚ {g | ∃ i i' a, i ∉ insert o (Set.range j) ∧
          i' ∉ insert o (Set.range j) ∧ (g = matrixIdentity_3 P j o a₀ a i ∨ g = valuationIdentity_5 P j o a₀ a₁ i / valuationIdentity_5 P j o a₀ a₁ i')}

def toAffinePoint_2 (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop := ∀ n, ∃ (N : ℕ) (C₁ : ℝ), ∀ d ∈ 𝒟, ∃ C : ℝ,
  ∀ (F₀ F K : Type) [Field F₀] [NumberField F₀] [Field F] [Algebra F₀ F] [Field K] [Algebra F K] (G : F₀[X][X])
    (t y : K), finrank ℚ F₀ = d → IsCurveFunctionField F K → 2 ≤ functionFieldGenus F K → IsModel (G.map (mapRingHom (algebraMap F₀ F))) t y →
    DegreeLe G n → (Prod.fst '' {p : F₀ × F₀ | G.evalEval p.1 p.2 = 0 ∧
      C₁ * (1 + height G + max 0 (err C (Real.log |(discr F₀ : ℝ)|))) < ht p.1 + ht p.2}).encard ≤ N

def CenterInvariant (n : ℕ → ℕ) (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop := ∀ g, 2 ≤ g → ∀ η > (0 : ℝ), ∃ (C₁ : ℝ) (N : ℕ),
  ∀ d ∈ 𝒟, ∃ C : ℝ, ∀ (F₀ F K : Type) [Field F₀] [NumberField F₀] [Field F] [Algebra F₀ F] [Field K] [Algebra F K]
    (G : F₀[X][X]) (t y : K) (T : Set (F₀ × F₀)) (H : ℝ), finrank ℚ F₀ = d → IsCurveFunctionField F K → functionFieldGenus F K = g →
    IsModel (G.map (mapRingHom (algebraMap F₀ F))) t y → DegreeLe G (n g) → height G ≤ H →
    (∀ p ∈ T, G.evalEval p.1 p.2 = 0 ∧ ht p.1 + ht p.2 ≤ H) → N < (Prod.fst '' T).encard →
      (∃ (G' : F₀[X][X]) (t' y' : K), IsModel (G'.map (mapRingHom (algebraMap F₀ F))) t' y' ∧ DegreeLe G' (n g) ∧
        height G' ≤ η * (H + max 0 (err C (Real.log |(discr F₀ : ℝ)|))) + C) ∧
      ∃ p ∈ T, ht p.1 + ht p.2 ≤ C₁ * height G + η * (H + max 0 (err C (Real.log |(discr F₀ : ℝ)|))) + C

def NumberFieldFinrankCondition_20 : Prop :=
  (∀ d, ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (T : Set F) (H : ℝ), finrank ℚ F ≤ d → adjoin ℚ T = ⊤ →
    0 ≤ H → (∀ x ∈ T, ht x ≤ H) → Real.log |(discr F : ℝ)| ≤ c * (1 + H)) ∧
  (∀ (d : ℕ) (H : ℝ), ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    {x : F | ht x ≤ H}.encard ≤ B) ∧
  ∀ (F₀ F : Type) [Field F₀] [NumberField F₀] [Field F] [NumberField F] (f : F₀ →+* F) (x : F₀), ht (f x) = ht x

def CardConditionDistConditionCondition : Prop := CharZeroCondition.CharZeroIntermediateFieldCondition_20 → UnivFilterCondition
def ArithmeticConditionCondition_127 : Prop := MatrixTranslateIsSymmPhaseCases → MvPolynomialNumberFieldCondition
def DualConditionErrCondition_4 : Prop := CharZeroAdjoinCondition → CharZeroPointCondition_4
def DualConditionErrCondition_2 : Prop := CharZeroTranscendentalCondition_2 → CharZeroLinearIndependentCondition → UniformlyEncardCondition → MatrixTranslateIsSymmPhaseCases → CharZeroPointCondition_3
def DualConditionErrCondition_3 : Prop := MatrixTranslateIsSymmPhaseCases → CharZeroBirationalCondition
def DualConditionErrCondition : Prop := CharZeroCondition.CharZeroIntermediateFieldCondition_13 → CharZeroIsAlgebraicCondition_2
def DualConditionErrCondition_5 : Prop := NumberFieldIsIntegralCondition → CharZeroDegreeLeCondition_4
def ArithmeticCondition_22 : Prop := CharZeroTranscendentalCondition_2 → CharZeroLinearIndependentCondition → ∀ n, EtaleCoordinatesFrameCurParData n → NormedAddCommGroupInnerProduct_3 n
def TowerConstantsFinrankCondition : Prop := DualCondition_2 → ∀ 𝒟 err, PairNumberFieldCondition_2 𝒟 err → TowerConstantsImpl 𝒟 err
def ArithmeticCondition_35 : Prop := CharZeroLinearIndependentCondition → UniformlyEncardCondition → CharZeroIsAlgebraicCondition_2 → SpaceAnalyticOnNhdCondition
def CorollariesCurvesCondition_6 : Prop := CharZeroLinearIndependentCondition → DerivationLinearIndependentCondition → CharZeroCardCarrierCondition
def CardConditionCondition_39 : Prop := CharZeroLinearIndependentCondition → DerivationLinearIndependentCondition → CardCarrierPowerSeriesCondition → CharZeroSmoothCondition_2 → CharZeroCardCarrierCondition_10 → ValuationCoeffTaylorData →
  MvPolynomialIsHomogeneousCondition_80 → CharZeroMvPolynomialCondition_15 → FiniteTypeIsAdmissibleCondition → CharZeroSmoothCondition_7
def CardConditionErrCondition : Prop := CharZeroCardCarrierCondition → UniformlyEncardCondition → CharZeroSmoothCondition_7 → CharZeroSmoothCondition_5
def CardConditionErrCondition_2 : Prop := CharZeroAdjoinCondition → CharZeroLinearIndependentCondition → DerivationLinearIndependentCondition → CharZeroCardCarrierCondition → CharZeroPointCondition_3 → NumberFieldIsGaloisCondition_3 →
  ∀ n, EtaleCoordinatesFrameCurParData n → CharZeroSmoothCondition_3 n
def CardCondition_15 : Prop := UnivFilterCondition → CharZeroPointCondition_4 → CharZeroPointCondition_3 → CharZeroTranscendentalCondition_2 → MatrixTranslateIsSymmPhaseCases → SpaceAnalyticOnNhdCondition → CharZeroCondition.CharZeroIntermediateFieldCondition_13 →
  ∀ 𝒟 err, (∀ L, 0 ≤ L → Monotone fun C => err C L) → TowerConstantsImpl 𝒟 err → toAffinePoint_2 𝒟 err
def CenterInvariantDualCondition : Prop := UnivFilterCondition → CharZeroPointCondition_4 → CharZeroPointCondition_3 → CharZeroTranscendentalCondition_2 → CharZeroLinearIndependentCondition → CharZeroDerivationCondition_4 → DerivationRangeCondition →
  MvPolynomialNumberFieldCondition → CharZeroBirationalCondition → SpaceAnalyticOnNhdCondition → CharZeroSmoothCondition_5 → CharZeroCondition.CharZeroIntermediateFieldCondition_13 → ∀ n, CharZeroSmoothCondition_3 n →
    ∀ 𝒟 err, (∀ L, 0 ≤ L → Monotone fun C => err C L) → TowerConstantsImpl 𝒟 err → CenterInvariant n 𝒟 err
def CenterInvariantUnivCondition : Prop := CharZeroDegreeLeCondition_4 → NumberFieldFinrankCondition_20 → ∀ n, NormedAddCommGroupInnerProduct_3 n →
  (∀ d, toAffinePoint_2 {d} fun C L => C * (1 + L)) → (∀ d, CenterInvariant n {d} fun C L => C * (1 + L)) → NumberFieldGenusCondition_5
def UnivCenterInvariantCondition : Prop := CharZeroDegreeLeCondition_4 → ∀ n, NormedAddCommGroupInnerProduct_3 n →
  (toAffinePoint_2 Set.univ fun C L => C * (1 + L)) → (CenterInvariant n Set.univ fun C L => C * (1 + L)) → NumberFieldFinrankCondition_67
def ArithmeticCondition_311 : Prop := NumberFieldFinrankCondition_20 → NumberFieldFinrankCondition_67 → NumberFieldGenusCondition_6
def CenterInvariantCondition : Prop := CharZeroDegreeLeCondition_4 → NumberFieldFinrankCondition_20 → ∀ n, NormedAddCommGroupInnerProduct_3 n →
  (∀ d, toAffinePoint_2 {d} fun C L => L + C) → (∀ d, CenterInvariant n {d} fun C L => L + C) → NumberFieldFinrankCondition_33
def ArithmeticCondition_79 : Prop := CharZeroDegreeLeCondition_4 → NumberFieldFinrankCondition_33 → NumberFieldFinrankCondition_63

theorem boundRange_2 {n : ℕ → ℕ} (compare : CharZeroDegreeLeCondition_4) (facts : NumberFieldFinrankCondition_20) (model : NormedAddCommGroupInnerProduct_3 n)
    (towerImpl : ∀ 𝒟 err, PairNumberFieldCondition_2 𝒟 err → TowerConstantsImpl 𝒟 err)
    (largeImpl : ∀ 𝒟 err, (∀ L, 0 ≤ L → Monotone fun C => err C L) → TowerConstantsImpl 𝒟 err → toAffinePoint_2 𝒟 err)
    (key : ∀ 𝒟 err, (∀ L, 0 ≤ L → Monotone fun C => err C L) → TowerConstantsImpl 𝒟 err → CenterInvariant n 𝒟 err)
    (field : CenterInvariantUnivCondition) (powLeDist : UnivCenterInvariantCondition) (evalEqMul_2 : ArithmeticCondition_311) (degree : CenterInvariantCondition)
    (finsuppEqAdd : ArithmeticCondition_79) : CMFieldPropertiesRangeSumCondition := by
  have weak : ∀ L : ℝ, 0 ≤ L → Monotone fun C : ℝ => C * (1 + L) := fun L hL _ _ h =>
    mul_le_mul_of_nonneg_right h (by linarith)
  have elimInProof_3 : ∀ L : ℝ, 0 ≤ L → Monotone fun C : ℝ => L + C := fun L _ _ _ h => by simpa using h
  refine ⟨fun h => field compare facts n model (fun d => largeImpl _ _ weak (towerImpl _ _ (h d)))
    fun d => key _ _ weak (towerImpl _ _ (h d)), fun h => ?_, fun h => ?_⟩
  · have hs := powLeDist compare n model (largeImpl _ _ weak (towerImpl _ _ h)) (key _ _ weak (towerImpl _ _ h))
    exact ⟨hs, evalEqMul_2 facts hs⟩
  · have hd := degree compare facts n model (fun d => largeImpl _ _ elimInProof_3 (towerImpl _ _ (h d)))
      fun d => key _ _ elimInProof_3 (towerImpl _ _ (h d))
    exact ⟨hd, finsuppEqAdd compare hd⟩

end Corollaries.Curves
