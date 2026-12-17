import P.TranscendenceValuations.UncountableBaseFields.UncountableOver
import P.TranscendenceValuations.ResidueMaps.SubalgebraAckMembershipCondition

set_option autoImplicit false
noncomputable section
namespace UniformPoints.P
open MvPolynomial IntermediateField Set Module
open UniformBounds (CharZeroCondition_5 DerivationSubringCondition FrameElimCondition_2 subringInProof_4 BoundedByJacobianPower subalgebraInProof_8 KillKillData IsTranscendenceBasisValuation IooCarrierCondition ht)
open UniformPoints.W (TrdegOverCondition subalgebraInProof Pa)
open SmoothHypersurfaces.EffectiveFormImpl (affineHeightIdeal)
open ValuationHeightToolkit (colLeSpan Over)
open UniformBoundedness.ReductionModP.J (evalInProof)
open Fintype (card)
open EffectiveDefinability.subalgebraInProof_5
section uniformMordellCountSharpEqRoot
variable (k : Type) {K ι κ σ : Type} [Field k] [Field K] [Algebra k K] [Fintype ι] [Fintype κ] [Fintype σ] [DecidableEq σ]
def primrecSucc (O : ValuationSubring K) (a : K) : ℕ := sSup {e | ∀ π, IooCarrierCondition O π → O.valuation a ≤ O.valuation π ^ e}
def submoduleInProof_106 (A : Finset K) (h : σ → K) : Prop := (∀ i, h i ∈ A) ∧ ∃ D, subringInProof_4 (k := k) h D ∧ ∀ i a, subalgebraInProof k A a → subalgebraInProof k A (D i a)
def Sc (z : ι → K) (p : K) (A : Finset K) (h : σ → K) (η : K) : Prop := submoduleInProof_106 k A h ∧ η ∈ range z ∧ ∀ O : ValuationSubring K, Over k O → (∀ a ∈ A, a ∈ O) →
  O.valuation η = ht z O ∧ ((∀ i, O.valuation (h i) = 1) → O.valuation η = 1 ∧ O.valuation p = 1)
variable (σ) in
def genSubgroupEquiv (z : ι → K) (p : K) (Ξ : Set K) : Prop := ∀ O : ValuationSubring K, Over k O → ∃ (A : Finset K) (h : σ → K) (η : K), ↑A ⊆ Ξ ∧ (∀ a ∈ A, a ∈ O) ∧ Sc k z p A h η
def BallEvalCondition_3 (O : ValuationSubring K) (h : σ → K) : Prop := ∃ (i : σ) (y : σ → K), IsTranscendenceBasisValuation k O y i ∧ y i = h i ∧ ∀ j ≠ i, y j = h j ^ primrecSucc O (h i) / h i ^ primrecSucc O (h j)
def submoduleCompletion (n s : ℕ) (Λ : ℕ → Submodule k K) (x : ι → K) : Prop := (∀ i j, Λ i * Λ j ≤ Λ (i + j)) ∧ (∃ u ≠ 0, ∀ i, u * x i ∈ Λ 1) ∧ 1 ∈ Λ 0 ∧ ∀ j > 0, (Λ j).FG ∧ finrank k (Λ j) ≤ (s * j) ^ n
variable {k} (D : σ → Derivation k K K) (μ : ValuationSubring K → ℕ)
def matrixInProof_19 (O : ValuationSubring K) (m : ℕ) (g : K) (γ : O.ValueGroup) : Prop := ∀ π, IooCarrierCondition O π → BoundedByJacobianPower D O m (g * π ^ (m - m ⌈/⌉ μ O)) γ
def freeAlgebraLePow (z : ι → K) (m c : ℕ) : Submodule k K := Submodule.span k {g | subalgebraInProof_8 D μ m (fun O => ht z O ^ c) g}
def ValuationSubringRelativeInequality (c : ℕ) (z : ι → K) : Prop := ∀ m > 0, freeAlgebraLePow D μ z m c ≠ ⊥
def ContainsSpecialLinearImpl (l : ℕ) (z : ι → K) : Prop := 0 < l ∧ ∃ u ≠ 0, subalgebraInProof_8 D μ l (fun O => (ht z O)⁻¹) u
variable (k) in
def RelativeInequalityAtElimCondition (s : ℕ) (x : ι → K) (O : ValuationSubring K) (b : ι) (J : σ → ι) : Prop := let y := fun a => x (J a) / x b
  RangeIsAlgClosedCondition k x σ O b ∧ (SubringUnivCondition k O y ∧ μ O = 1 ∨ μ O ≤ s ∧ range y ⊆ range x ∧ ∃ i, IsTranscendenceBasisValuation k O y i)
def matrixInProof_24 (s : ℕ) (z : κ → K) (x : ι → K) : Prop := (∀ O, Over k O → ∃ e, O.valuation e * ht z O = ht x O ∧ ∀ O', Over k O' → O'.valuation e * ht z O' ≤ ht x O') ∧
  ∀ m c g, (∀ O b (J : σ → ι), RelativeInequalityAtElimCondition k μ s x O b J → matrixInProof_19 D μ O m g (ht z O ^ c)) → g ∈ freeAlgebraLePow D μ z m c
end uniformMordellCountSharpEqRoot

def SubringEvalCondition : Prop := FrameElimCondition_2 fun k K σ _ _ _ _ _ _ D => ∀ μ O (h : σ → K) D' m g (e : K), KillKillData k O → subringInProof_4 (k := k) h D' → (∀ i, h i ∈ O) → e ≠ 0 → let G := g * ((∏ i, h i) / evalInProof D h) ^ m / e
  (¬ BallEvalCondition_3 k O h → G ∈ O → matrixInProof_19 D μ O m g (O.valuation e)) ∧ (BallEvalCondition_3 k O h → (∀ i c, O.valuation (h i * D' i c) ≤ O.valuation c) ∧
    (matrixInProof_19 D μ O m g (O.valuation e) ↔ G ∈ O ∧ (G ≠ 0 → m ⌈/⌉ μ O ≤ primrecSucc O G)))
def ValuationSubringAdjoinCondition : Prop := DerivationSubringCondition fun k K σ _ _ _ _ _ => ∀ A (h : σ → K) O O' (r r' : ℕ), submoduleInProof_106 k A h → (∀ a ∈ A, a ∈ O ∧ a ∈ O') → BallEvalCondition_3 k O h → BallEvalCondition_3 k O' h →
  (∀ G, subalgebraInProof k A G → O.valuation G < 1 → O'.valuation G < 1) → (∀ i, r * primrecSucc O (h i) ≤ r' * primrecSucc O' (h i)) → ∀ G ≠ 0, subalgebraInProof k A G → r * primrecSucc O G ≤ r' * primrecSucc O' G
def SubmoduleValuationSubringCondition : Prop := DerivationSubringCondition fun k K σ _ _ _ _ _ => ∀ A (h : σ → K), submoduleInProof_106 k A h →
  ((fun O : ValuationSubring K => {G | subalgebraInProof k A G ∧ O.valuation G < 1}) '' {O | (∀ a ∈ A, a ∈ O) ∧ BallEvalCondition_3 k O h}).encard ≤ (2 ^ card σ * finrank (adjoin k (range h)) K : ℕ)
def ValuationMatrixCondition_5 : Prop := FrameElimCondition_2 fun k K σ _ _ _ _ _ _ D => ∀ μ (ι : Type) [Fintype ι] (z : ι → K) p A (h : σ → K) η, Sc k z p A h η → (∀ O, Pa k σ A O → SubringUnivCondition k O h ∧ ((∀ i, O.valuation (h i) = 1) ∨ BallEvalCondition_3 k O h)) ∧
  ∀ m c g, (∀ O, Pa k σ A O → matrixInProof_19 D μ O m g (ht z O ^ c) ∧ ((∀ i, O.valuation (h i) = 1) → μ O = 1)) → subalgebraInProof k A (g * ((∏ i, h i) / evalInProof D h) ^ m / η ^ c)
def ComputableColCondition : Prop := ∀ F : ℕ → ℕ, Computable F → affineHeightIdeal fun s T => ∀ (ι : Type) (col : ι → Fin s) (v : ι → Fin s → ℕ), ∃ N, s ≤ N ∧ F N ≤ T ∧
  ∀ i, ∑ a, v i a ≤ F N → ∃ j, col j = col i ∧ v j ≤ v i ∧ ∑ a, v j a ≤ N
def CardRangeCondition : Prop := affineHeightIdeal fun s C => FinrankConditionDimCondition fun k K σ ι _ _ _ _ _ _ D ξ => ∀ μ (κ : Type) [Fintype κ] (z : κ → K) p, card ι + card κ ≤ s → 1 ∈ range z → range z ⊆ range ξ → genSubgroupEquiv k σ z p (range ξ) →
  (∀ A (h : σ → K) η O, ↑A ⊆ range ξ → Sc k z p A h η → (∀ a ∈ A, a ∈ O) → (Pa k σ A O → (∀ i, O.valuation (h i) = 1) → μ O = 1) ∧ (BallEvalCondition_3 k O h → ∀ i, μ O * primrecSucc O (h i) ≤ s)) →
    ∃ M ≤ C, ∃ x : Fin M → K, range ξ ⊆ range x ∧ TrdegOverCondition k ξ C x ∧ matrixInProof_24 D μ s z x

def CardRangeCondition_2 : Prop := affineHeightIdeal fun s a => FrameElimCondition_2 fun k K σ _ _ _ _ _ _ _ => ∀ (ι : Type) [Fintype ι] (x : ι → K) Λ, card σ ≤ s → 1 ∈ range x → submoduleCompletion k (card σ) s Λ x →
  (∀ b (J : σ → ι), let y := fun i => x (J i) / x b; AlgebraicIndependent k y → ∀ j > 0, ∀ t ∈ Λ j, ∀ t' ∈ Λ j, ∃ p ≠ (0 : MvPolynomial σ k), p.totalDegree ≤ a * j ∧
    ∀ O, Over k O → O.valuation (aeval y p * (t / t')) ≤ ht y O ^ (a * j)) ∧ (adjoin k (range x) = ⊤ → ValuationSubmonoidCondition k a x ∧ (card ι ≤ s → ∀ j ≤ s, 0 < j → ∀ (V : Submodule k K), ∀ φ ≠ (0 : K),
      (∀ g ∈ V, φ * g ∈ Λ j) → ∃ ψ ≠ (0 : K), ∃ U : Fin a → K, UniformBounds.aevalIdentity_2 k U = V ∧ ∀ i, ψ * U i ∈ UniformBounds.aevalIdentity_2 k x ^ a))
def RangeEvalCondition : Prop := FrameElimCondition_2 fun _ K σ _ _ _ _ _ _ D => ∀ μ (ι : Type) [Fintype ι] (x : ι → K) b (y u : σ → K) i m c, x b ≠ 0 → (∀ j, y j ∈ range fun l => x l / x b) → (∀ j ≠ i, u j ∈ range fun l => x l / x b) →
  evalInProof D y ≠ 0 → ∀ g ∈ freeAlgebraLePow D μ x m c, x b ^ (c + 4 * card σ) * evalInProof D y ^ (m + 1) * evalInProof D (Function.update u i (g / (x b ^ c * evalInProof D y ^ m))) ∈ freeAlgebraLePow D μ x (m + 2) (c + 4 * card σ)
def SubalgebraAckMembershipCondition_2 : Prop := FrameElimCondition_2 fun k K σ _ _ _ _ _ _ D => ∀ μ (ι : Type) [Fintype ι] (x : ι → K) O b (J : σ → ι) π m c e g, let w := evalInProof D fun a => x (J a) / x b
  1 ∈ range x → RangeIsAlgClosedCondition k x σ O b → (SubringUnivCondition k O fun a => x (J a) / x b) → IooCarrierCondition O π → g ∈ freeAlgebraLePow D μ x m c → O.valuation (π ^ (e + 1) * x b ^ c * w ^ m) ≤ O.valuation g →
    ∃ g' ∈ freeAlgebraLePow D μ x (m + 2) (c + 4 * card σ), O.valuation (π ^ e * x b ^ (c + 4 * card σ) * w ^ (m + 2)) ≤ O.valuation g'
def IsTranscendenceBasisSubringCondition (s : ℕ) (p : ∀ (k K σ : Type) [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ], (σ → Derivation k K K) → (ValuationSubring K → ℕ) → ∀ M, (Fin M → K) → ℕ → ℕ →
    (ValuationSubring K → K → Prop) → Prop) : Prop :=
  FrameElimCondition_2 fun k K σ _ _ _ _ _ _ D => IsAlgClosed k → Nonempty σ → ∀ μ (κ : Type) [Fintype κ] (z : κ → K), ∀ M ≤ s, ∀ c ≤ s, ∀ (x : Fin M → K) l l', 1 ∈ range x → adjoin k (range x) = ⊤ → matrixInProof_24 D μ s z x → ValuationSubmonoidCondition k s x →
    TrdegOverCondition k z c x → ValuationSubringRelativeInequality D μ c z → ContainsSpecialLinearImpl D μ l' z → (∀ j > 0, (freeAlgebraLePow D μ z (l * j) (2 * c * j)).FG ∧ finrank k (freeAlgebraLePow D μ z (l * j) (2 * c * j)) ≤ (s * j) ^ card σ) → 0 < l →
      p k K σ D μ M x l c fun O π => ∀ j, ∀ t ∈ freeAlgebraLePow D μ z (l * j) (2 * c * j), matrixInProof_19 D μ O (l * j) t (O.valuation π ^ j * ht z O ^ (2 * c * j))
def CardValuationCondition : Prop := affineHeightIdeal fun s e => IsTranscendenceBasisSubringCondition s fun k K σ _ _ _ _ _ D μ M x l c Γ => ∀ m > 0, m < l → ∀ O b (J : σ → Fin M) π, RelativeInequalityAtElimCondition k μ s x O b J → IooCarrierCondition O π → Γ O π ∨
  ∃ r ≤ (e + 1) * (2 * s + 3), ((SubringUnivCondition k O fun a => x (J a) / x b) → μ O = 1 → r = 0) ∧ ∃ g ∈ freeAlgebraLePow D μ x (m + 2 * e) (c + 4 * card σ * e), ∀ u : σ → K, (∀ j, u j ∈ O) →
    O.valuation (π ^ r * x b ^ (c + 4 * card σ * e) * evalInProof D u ^ (m + 2 * e)) ≤ O.valuation (g * π ^ (m + 2 * e - (m + 2 * e) ⌈/⌉ μ O))
def CharZeroIsAlgClosedCondition : Prop := ∀ s, IsTranscendenceBasisSubringCondition s fun k K σ _ _ _ _ _ _ μ M x _ _ Γ => ∀ f : K, (∀ O b (J : σ → Fin M) π, RelativeInequalityAtElimCondition k μ s x O b J → IooCarrierCondition O π → Γ O π ∨ f ∈ O) → IsAlgebraic k f
def SubringPullCondition : Prop := affineHeightIdeal fun s B => IsTranscendenceBasisSubringCondition s fun _ _ _ _ _ _ _ _ _ _ _ _ l _ _ => l ≤ B
def filterInProof_5 (s l : ℕ) {k K σ ι : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] [Fintype ι] (D : σ → Derivation k K K) (μ : ValuationSubring K → ℕ) (z : ι → K) (p : K) : Prop :=
  ContainsSpecialLinearImpl D μ l z ∧ ValuationSubringRelativeInequality D μ s z ∧ (∀ j > 0, (freeAlgebraLePow D μ z (l * j) 0).FG ∧ finrank k (freeAlgebraLePow D μ z (l * j) 0) ≤ (s * j) ^ card σ) ∧ ∀ O, (∀ i, z i ∈ O) → O.valuation p = 1 → μ O = 1
def IsAlgClosedCardCondition_2 : Prop := affineHeightIdeal fun s B => FinrankConditionDimCondition fun k K σ ι _ _ _ _ _ _ D ξ => IsAlgClosed k → Nonempty σ → ∀ μ (κ : Type) [Fintype κ] (z : κ → K) p l, card ι + card κ ≤ s → 1 ∈ range z → range z ⊆ range ξ →
  (∀ i, ξ i ≠ 0) → TrdegOverCondition k z s ξ → genSubgroupEquiv k σ z p (range ξ) → filterInProof_5 s l D μ z p → l ≤ B

def subalgebraMatrix {L : Type} [Field L] [Algebra ℂ L] {n M b : ℕ} (r : ℕ) (a : Fin b → Fin b → Fin M) (h : Fin b → Fin n → Fin b) (η : Fin b → Option (Fin (n + 1))) (R : Fin b → Fin b → MvPolynomial (Option (Fin n)) ℂ)
    (V : Fin b → Fin b → Fin n → MvPolynomial (Fin b) ℂ) (Q : (Fin b → Fin b) → Fin b → MvPolynomial (Fin b) ℂ) (z : Fin (n + 1) → L) (p : L) (ξ : Fin M → L) : Prop :=
  (∀ i, ξ i ≠ 0) ∧ (∀ w : Fin b → Fin b, ∑ c, (ξ (a c (w c)))⁻¹ * aeval (fun c => (ξ (a c (w c)))⁻¹) (Q w c) = 1) ∧ ∀ c, let e := (η c).elim 1 z; let β := (∏ i, ξ (a c (h c i))) ^ r
    (∀ o : Option (Fin (n + 1)), ∃ l, ξ (a c l) * e = o.elim 1 z) ∧ (∃ l, ξ (a c l) = β * e) ∧ (∃ l, ξ (a c l) * p = β) ∧ ∀ l, let y := fun o : Option (Fin n) => ξ (a c (o.elim l (h c)))
      aeval y (R c l) = 0 ∧ aeval y (pderiv none (R c l)) ≠ 0 ∧ ∀ i, aeval y (pderiv (some i) (R c l)) + aeval (ξ ∘ a c) (V c l i) * aeval y (pderiv none (R c l)) = 0
def ValuationSubringOverCondition (b : ℕ) {n : ℕ} (P p : MvPolynomial (Fin (n + 1)) ℂ) : Prop := ∃ M ≤ b, ∃ r ≤ b, ∃ (A : Option (Fin M) → MvPolynomial (Fin (n + 1)) ℂ) (a : Fin b → Fin b → Fin M) (h : _) (η : _) (R : _) (V : _) (Q : _),
  (∀ o, (A o).totalDegree ≤ b) ∧ (∀ c l, (R c l).totalDegree ≤ b ∧ ∀ i, (V c l i).totalDegree ≤ b) ∧ (∀ w c, (Q w c).totalDegree ≤ b) ∧ (∃ z, eval z P = 0 ∧ eval z (A none) ≠ 0) ∧
    ∀ z ξ, eval z P = 0 → eval z (A none) ≠ 0 → (∀ i, eval z (A none) * ξ i = eval z (A (some i))) → subalgebraMatrix r a h η R V Q z (eval z p) ξ
def MvPolynomialAdjoinCondition_5 : Prop := FrameElimCondition_2 fun k K σ _ _ _ _ _ _ _ => ∀ N (z : Fin N → K) (p : MvPolynomial (Fin N) k), adjoin k (range z) = ⊤ → (∀ i, z i ≠ 0) → aeval z p ≠ 0 → ∃ 𝒜 : Finset (Finset K),
  (∀ O, Over k O → ∃ A ∈ 𝒜, ∀ a ∈ A, a ∈ O) ∧ ∀ A ∈ 𝒜, ∃ (h : σ → K) (D : _) (e : ℕ), ∃ η ∈ insert 1 (range z), subringInProof_4 (k := k) h D ∧
    ∀ a ∈ range h ∪ image2 (fun i a => D i a) univ A ∪ (· / η) '' insert 1 (range z) ∪ {(∏ i, h i) ^ e * η, (∏ i, h i) ^ e / aeval z p}, a ∈ Algebra.adjoin k (A : Set K)
def ProCondition (q : ∀ {n : ℕ}, MvPolynomial (Fin (n + 1)) ℂ → MvPolynomial (Fin (n + 1)) ℂ → Prop) {n : ℕ} (P p : MvPolynomial (Fin (n + 1)) ℂ) : Prop :=
  Irreducible P → (∃ z, eval z P = 0 ∧ eval z p ≠ 0 ∧ ∀ i, z i ≠ 0) → q P p
def MvPolynomialIrreducibleCondition_3 : Prop := ∀ n (P p : MvPolynomial (Fin (n + 1)) ℂ), ∃ b, ProCondition (ValuationSubringOverCondition b) P p
def MvPolynomialIrreducibleCondition_2 : Prop := ∀ (Γ : EncArrTopEncData) b n (P p : ∀ a, MvPolynomial (Fin (n a + 1)) ℂ), PrimrecPredEncCondition Γ b → PrimrecPredEncCondition Γ n → TotalDegreeMatrixCondition Γ P → TotalDegreeMatrixCondition Γ p → MatrixPderivGtNotAndCases Γ fun a => ProCondition (ValuationSubringOverCondition (b a)) (P a) (p a)
def MvPolynomialTotalDegreeCondition_18 : Prop := affineHeightIdeal fun s c => ∀ n ≤ s, ∀ P p : MvPolynomial (Fin (n + 1)) ℂ, P.totalDegree ≤ s → p.totalDegree ≤ s → ∃ b ≤ c, ProCondition (ValuationSubringOverCondition b) P p
def IdealSpanCondition_10 : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] n b (z : Fin (n + 1) → K) P p, IsTranscendenceBasis ℂ (z ∘ Fin.succ) → adjoin ℂ (range z) = ⊤ → colLeSpan ℂ z = Ideal.span {P} → ValuationSubringOverCondition b P p →
  ∃ M ≤ b, ∃ ξ : Fin M → K, (∀ i, ξ i ≠ 0) ∧ TrdegOverCondition ℂ z b ξ ∧ genSubgroupEquiv ℂ (Fin n) (Option.elim · 1 z) (aeval z p) (range ξ)
def CardConditionCondition_5 : Prop := affineHeightIdeal fun s B => ∀ (K : Type) [Field K] [Algebra ℂ K], ∀ n ≤ s, ∀ (z : Fin (n + 1) → K) D μ (p : MvPolynomial (Fin (n + 1)) ℂ) l, 0 < n → subringInProof_4 (k := ℂ) (z ∘ Fin.succ) D → z 0 ≠ 0 →
  adjoin ℂ (range z) = ⊤ → (∃ P ≠ (0 : MvPolynomial _ ℂ), P.totalDegree ≤ s ∧ aeval z P = 0) → p.totalDegree ≤ s → aeval z p ≠ 0 → filterInProof_5 s l D μ z (aeval z p) → l ≤ B
end UniformPoints.P
