import P.TranscendenceValuations.TrdegIntermediateFields.SubalgebraExpSym
import P.TranscendenceValuations.TrdegIntermediateFields.SubfieldCountableCondition

set_option autoImplicit false
noncomputable section
namespace UniformPoints.C
open IntermediateField Set GT Module Submodule Filter
open UniformBounds (CharZeroCondition_5 DerivationSubringCondition FrameElimCondition_2 UniformBoundsCondition_2 AlgebrConditionCondition_2 UniformBoundsGeneralPosition_2 BGtPrimePrimeSetoidData subringInProof_4 IntermediateFieldCharZeroCondition BoundedByJacobianPower subalgebraInProof_8 SubalgebraDerivationCondition KillKillData IsTranscendenceBasisValuation IooCarrierCondition Box OrderLinearOrderCondition EvalSubmoduleCondition AdjoinDerivationCondition NumberFieldHeightOneSpectrum LeadInlCarrier ht finrankLeMinpoly aevalIdentity_2 finrankBound)
open UniformPoints.P (matrixInProof_19 submoduleInProof_106)
open ValuationHeightToolkit (Over)
open UniformBoundedness.ReductionModP.J (evalInProof)
open Fintype (card)
open DynamicalSetting (AlgebraicClosureCarrier)
open scoped Classical
section uniformMordellCountSharpEqRoot
variable {k K M σ ι κ : Type} [Field k] [Field K] [Field M] [Algebra k K] [Fintype σ] [DecidableEq σ] (D : σ → Derivation k K K) (μ : ValuationSubring K → ℕ)
def submoduleInProof_30 (m : ℕ) : Submodule k K := span k {g | subalgebraInProof_8 D μ m (fun _ => 1) g}
def Lw (m : ℕ) : Prop := 0 < m ∧ ∃ (y : σ → K) (g : K), IsTranscendenceBasis k y ∧ g ≠ 0 ∧ ∀ a ∈ insert 1 (range y), g * a ∈ submoduleInProof_30 D μ m
def submoduleInProof_8 (w : ℕ) (b : ι → K) (O : ValuationSubring K) : ℕ := max 1 (sInf {r | 0 < r ∧ ∀ i, matrixInProof_19 D (fun _ => r) O w (b i) 1})
def submoduleInProof_184 [Algebra K M] [Algebra k M] (y : M) (c : ℕ) : Submodule k M := span k {f | ∃ a ≤ c, ∃ g ∈ submoduleInProof_30 D μ a, f = algebraMap K M g * y ^ a}
def RelativeInequalityAtValuation_2 (Θ : K) (O : ValuationSubring K) : Prop := KillKillData k O ∧ ∀ g, BoundedByJacobianPower D O 1 g 1 → O.valuation g ≤ O.valuation Θ
def ValuationMatrixCondition (F : Type) [Field F] [Algebra F K] (Θ : K) (b : ι → K) (m : ℕ) (f : κ → K) : Prop := ∀ O, KillKillData F O → ∀ j, 1 ≤ O.valuation (f j) →
  matrixInProof_19 D 0 O m (f j * Θ ^ m) 1 ∧ ((∀ i, b i ∈ O) → BoundedByJacobianPower D O m (f j * Θ ^ m) 1)
def valuationEqMatrix (h : σ → K) : K := evalInProof D h / ∏ i, h i
def Cc (Θ : K) (b : ι → K) (m : ℕ) (f : κ → K) (A : Set K) : Prop := range f ⊆ A ∨ ∃ (ε l : K) (h : σ → K) (B : ℕ), evalInProof D h ≠ 0 ∧ l ≠ 0 ∧ l ∈ A ∧ (ε = l ∨ ε = 1 ∧ l⁻¹ ∈ range b) ∧
  (∀ i, l ^ B * h i ∈ A ∧ l ^ B / h i ∈ A) ∧ ∀ a ∈ insert 1 (range f), a / (ε * valuationEqMatrix D h / Θ) ^ m ∈ A
def RangeAdjoinCondition_5 (Θ : K) (b : ι → K) (m : ℕ) (f : κ → K) {N : ℕ} (x : Fin N → K) : Prop := 1 ∈ range x ∧ adjoin k (range x) = ⊤ ∧ ∃ (q : ℕ) (X : Fin q → K),
  (∀ i, X i ≠ 0 ∧ X i ∈ range x ∧ Cc D Θ b m f ((· / X i) '' range x)) ∧ ∀ c, ∃ e, aevalIdentity_2 k x ^ (c + e) ≤ aevalIdentity_2 k (X ^ c) * aevalIdentity_2 k x ^ e
structure castInProof_2 {F : Type} [Field F] [Algebra F K] (Θ : K) (x : ι → K) (Ψ : ℕ → ℕ → Submodule F K) : Prop where
  one : 1 ∈ Ψ 0 0 ∧ 1 ∈ Ψ 1 0 ∧ ∀ i, x i ∈ Ψ 0 1
  mul : ∀ c d c' d', Ψ c d * Ψ c' d' ≤ Ψ (c + c') (d + d')
  ext : ∀ (v : σ → K) (P : MvPolynomial σ k) g n r c c' d, evalInProof D v ≠ 0 → 0 < n → r % n = 1 % n → ∀ γ ∈ P.support, g ^ n ∈ Ψ (n * c) (n * d) →
    g ^ r * MvPolynomial.aeval v P / (∏ i, v i ^ γ i) * valuationEqMatrix D v / Θ ∈ Ψ c' (r * d) → g * valuationEqMatrix D v / Θ ∈ Ψ (c + 1) d
def pull (j : K →+* M) (O : ValuationSubring M) : ℕ := if ∀ a, j a ∈ O then 1 else μ (O.comap j)
variable (k)
def AddSubgroupEncardCondition : Prop := ∃ T : Finset K, ∀ O, KillKillData k O → (∀ t ∈ T, t ∈ O) → μ O = 1
def mulIdentity (A : Finset K) (u : σ → K) (i : σ) (O : ValuationSubring K) : Prop := IsTranscendenceBasisValuation k O u i ∧ IooCarrierCondition O (u i) ∧ submoduleInProof_106 k A u ∧ (∀ a ∈ A, a ∈ O) ∧ ∀ O', (∀ a ∈ A, a ∈ O') → IsTranscendenceBasisValuation k O' u i → O' = O
end uniformMordellCountSharpEqRoot
def FinrankConditionDimCondition (p : ∀ (k K M σ : Type) [Field k] [Field K] [Field M] [Algebra k K] [Algebra K M] [Algebra k M] [Fintype σ] [DecidableEq σ], (σ → Derivation k K K) → M →
    (Option σ → Derivation k M M) → Prop) : Prop := BGtPrimePrimeSetoidData fun k K M _ _ _ _ _ _ => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K) D (y : M) E, subringInProof_4 (k := k) z D →
  adjoin K {y} = ⊤ → subringInProof_4 (k := k) (Option.elim · y (algebraMap K M ∘ z)) E → p k K M σ D y E
def CharPPerfectFieldCondition (k : Type) [Field k] (p : ∀ (L S σ τ : Type) [Field L] [Field S] [Algebra k L] [Algebra k S] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (O : ValuationSubring L), (O →+* S) →
    (σ → L) → σ → (σ → Derivation k L L) → (τ → Derivation k S S) → Prop) : Prop := ∀ (L S σ τ : Type) [Field L] [Field S] [Algebra k L] [Algebra k S] [Fintype σ] [DecidableEq σ] [Fintype τ]
  [DecidableEq τ] (O : ValuationSubring L) (φ : O →+* S) u i E (ε : {j // j ≠ i} ≃ τ) (w : τ → S) Δ, Function.Surjective φ → IsLocalHom φ →
    (∀ c : k, ∃ h, φ ⟨algebraMap k L c, h⟩ = algebraMap k S c) → subringInProof_4 (k := k) u E → IsTranscendenceBasisValuation k O u i → IooCarrierCondition O (u i) → (∀ j, ∃ h, φ ⟨u j.1, h⟩ = w (ε j)) → subringInProof_4 (k := k) w Δ → p L S σ τ O φ u i E Δ
def CardCondition (v : Prop) (n B : ℕ) : Prop := FrameElimCondition_2 fun k K σ _ _ _ _ _ _ D => ∀ [Algebra AlgebraicClosureCarrier k] μ l, IntermediateFieldCharZeroCondition AlgebraicClosureCarrier k → (v → NumberFieldHeightOneSpectrum k K) → card σ = n → (∀ O, 0 < μ O) → AddSubgroupEncardCondition k μ → Lw D μ l → ∃ m ≤ B, Lw D μ m

def SubmoduleSubalgebraCondition_2 : Prop := FrameElimCondition_2 fun k K _ _ _ _ _ _ _ D => (∀ μ m, (∀ g, g ∈ submoduleInProof_30 D μ m ↔ subalgebraInProof_8 D μ m (fun _ => 1) g) ∧ (AddSubgroupEncardCondition k μ → (submoduleInProof_30 D μ m).FG) ∧ ((∀ O, 0 < μ O) → ∀ g ∈ submoduleInProof_30 D μ m, SubalgebraDerivationCondition D m g) ∧
    (0 < m → submoduleInProof_30 D μ m ≠ ⊥ → Algebra.IsAlgebraic (adjoin k {a | ∃ g ∈ submoduleInProof_30 D μ m, ∃ g' ∈ submoduleInProof_30 D μ m, a = g / g'}) K → Lw D μ m)) ∧
  (∀ (ι : Type) [Finite ι] (b : ι → K), ∀ w > 0, AddSubgroupEncardCondition k (submoduleInProof_8 D w b) ∧ ((∀ i, SubalgebraDerivationCondition D w (b i)) → ∀ i, b i ∈ submoduleInProof_30 D (submoduleInProof_8 D w b) w)) ∧
  ∀ (F τ : Type) [Field F] [Algebra k F] [Algebra F K] [IsScalarTower k F K] [Fintype τ] [DecidableEq τ] (y : τ → K) D', subringInProof_4 (k := F) y D' →
    ∃ c ≠ (0 : K), ∀ O, KillKillData F O → ∀ m g γ, BoundedByJacobianPower D' O m (g * c ^ m) γ ↔ BoundedByJacobianPower D O m g γ
def CardConditionSubringCondition : Prop := ∀ n B, CardCondition True n B → CardCondition False n B
def LogFinrankCondition : Prop := UniformBoundsCondition_2 fun k F _ K _ _ _ _ _ _ _ _ j => NumberFieldHeightOneSpectrum k K → LeadInlCarrier F j → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K) D D', subringInProof_4 (k := k) z D → subringInProof_4 (k := F) (j ∘ z) D' →
  (∀ μ m, AddSubgroupEncardCondition k μ → submoduleInProof_30 D' (pull μ j.toRingHom) m = span F (j '' submoduleInProof_30 D μ m)) ∧ ∀ (ι : Type) [Finite ι] (b : ι → K) μ', ∀ w > 0, (∀ O, 0 < μ' O) → (∀ i, j (b i) ∈ submoduleInProof_30 D' μ' w) →
    (∀ i, SubalgebraDerivationCondition D w (b i)) ∧ ∀ m, ∀ g ∈ submoduleInProof_30 D (submoduleInProof_8 D w b) m, j g ∈ submoduleInProof_30 D' μ' m
def ValuationSubringInsertCondition : Prop := FinrankConditionDimCondition fun _ _ M _ _ _ _ _ _ _ _ _ D y E => ∀ μ, ∃ (𝒱 : Set (ValuationSubring M)) (I : ValuationSubring M), (∀ O ∈ insert I 𝒱, RelativeInequalityAtValuation_2 E (y ^ 2)⁻¹ O) ∧ IooCarrierCondition I y⁻¹ ∧
  ∀ c f, f ∈ submoduleInProof_184 D μ y c ↔ (∀ O ∈ 𝒱, f ∈ O) ∧ I.valuation f ≤ I.valuation y ^ c
def AlgebraMapMatrixCondition : Prop := FinrankConditionDimCondition fun k K M _ _ _ _ _ _ _ _ _ D y E => ∀ w > 0, (∀ g, SubalgebraDerivationCondition D w g → ∀ O, KillKillData k O → (∃ a, algebraMap K M a ∉ O) → matrixInProof_19 E (fun _ => w) O w (algebraMap K M g * y ^ w * (y ^ 2)⁻¹ ^ w) 1) ∧
  ∀ (ι κ : Type) [Finite ι] (b : ι → K) (g : κ → K), ∀ m > 0, b ≠ 0 → (∀ i, SubalgebraDerivationCondition D w (b i)) → (∀ j, g j ∈ submoduleInProof_30 D (submoduleInProof_8 D w b) m) →
    ValuationMatrixCondition E k (y ^ 2)⁻¹ (fun i => algebraMap K M (b i) * y ^ w) m fun j => algebraMap K M (g j) * y ^ m

def ValuationSubringInsertCondition_2 : Prop := CharPPerfectFieldCondition AlgebraicClosureCarrier fun L S _ _ _ _ _ _ _ _ _ _ O φ u i E Δ => ∀ (𝒱 : Set (ValuationSubring L)) (I : ValuationSubring L) (Θ y : L) (h : u i * Θ ∈ O) (F ι : Type) [Field F] [Algebra F S]
  [Fintype ι] (x : ι → O), (∀ U ∈ insert I 𝒱, RelativeInequalityAtValuation_2 E Θ U) → IooCarrierCondition I y⁻¹ → φ ⟨u i * Θ, h⟩ ≠ 0 → range (algebraMap F S) ⊆ finrankBound φ {a | ∀ U ∈ insert I 𝒱, a ∈ U} → ∃ Ψ : ℕ → ℕ → Submodule F S,
    castInProof_2 Δ (φ ⟨_, h⟩) (φ ∘ x) Ψ ∧ ∀ c d, (Ψ c d : Set S) = finrankBound φ {f | (∀ U ∈ 𝒱, U.valuation f ≤ ht (fun i => (x i : L)) U ^ d) ∧ I.valuation f ≤ I.valuation y ^ c * ht (fun i => (x i : L)) I ^ d}
def SubmoduleLamCondition : Prop := UniformBoundsGeneralPosition_2 fun F K S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ξ _ D Δ => ∀ N (x : Fin N → K) (Ψ : ℕ → ℕ → Submodule F S) (ι κ : Type) (Θ a : K) (b : ι → K) (f : κ → K) m w lam W,
  castInProof_2 Δ (algebraMap K S Θ) (algebraMap K S ∘ x) Ψ → Θ ≠ 0 → RangeAdjoinCondition_5 D Θ b m f x → (∀ i, algebraMap K S (b i) ∈ Ψ w 0) → EvalSubmoduleCondition (Ψ (lam * W) 0) (algebraMap K S a) ξ W →
    ∃ d, ∀ J, ∀ g ∈ span F (insert 1 (range f)) ^ (W * J), algebraMap K S (a ^ (m * J) * g) ∈ Ψ ((lam + 1) * m * W * J) d
def ValuationSubringOverCondition_3 : Prop := FrameElimCondition_2 fun F K _ _ _ _ _ _ _ D => ∀ (ι κ : Type) [Finite ι] [Finite κ] (Θ : K) (b : ι → K) (f : κ → K), ∀ m > 0, Θ ≠ 0 → ValuationMatrixCondition D F Θ b m f → ∀ O : ValuationSubring K, Over F O → Cc D Θ b m f O
def ValuationSubringOverCondition_6 : Prop := FrameElimCondition_2 fun F K _ _ _ _ _ _ _ D => ∀ (ι κ : Type) [Finite κ] (Θ : K) (b : ι → K) (f : κ → K) m, (∀ O : ValuationSubring K, Over F O → Cc D Θ b m f O) → ∃ (N : ℕ) (x : Fin N → K), RangeAdjoinCondition_5 D Θ b m f x
def UniformBoundsCondition (p : ∀ (k K M σ F : Type) [Field k] [Field K] [Field M] [Field F] [Algebra k K] [Algebra K M] [Algebra k M] [Algebra k F] [Algebra F M] [Fintype σ] [DecidableEq σ],
    (σ → Derivation k K K) → (ValuationSubring K → ℕ) → M → (Option σ → Derivation k M M) → Prop) : Prop := FinrankConditionDimCondition fun k K M σ _ _ _ _ _ _ _ _ D y E => ∀ [Algebra AlgebraicClosureCarrier k] μ l (F : Type) [Field F]
  [Algebra k F] [Algebra F M] [IsScalarTower k F M], IntermediateFieldCharZeroCondition AlgebraicClosureCarrier k → NumberFieldHeightOneSpectrum k K → (∀ O, 0 < μ O) → AddSubgroupEncardCondition k μ → Lw D μ l → p k K M σ F D μ y E
def ValuationSubringContainsSpecial : Prop := FinrankConditionDimCondition fun k _ M σ _ _ _ _ _ _ _ _ D y _ => ∀ μ l, AddSubgroupEncardCondition k μ → Lw D μ l → (∀ c c', (submoduleInProof_184 D μ y c).FG ∧ submoduleInProof_184 D μ y c * submoduleInProof_184 D μ y c' ≤ submoduleInProof_184 D μ y (c + c')) ∧ ∃ J > 0,
  AdjoinDerivationCondition k (submoduleInProof_184 D μ y (2 * l * J) : Set M) ∧ ∀ i > 0, l * (i * J) ^ (card σ + 1) ≤ (card σ + 1).factorial * finrank k (submoduleInProof_184 D μ y (2 * l * J) ^ i :)
def LamBoxCondition : Prop := UniformBoundsCondition fun k _ M _ F _ _ _ _ _ _ _ _ _ _ _ D μ y E => ∀ lam, ∀ W > 0, Box k F (submoduleInProof_184 D μ y (lam * W) : Set M) (2 * W) →
  (Function.Surjective (algebraMap F M) → Algebra.IsAlgebraic (adjoin k (submoduleInProof_184 D μ y (lam + 1) : Set M)) M) ∧ ∀ (ι κ : Type) [Finite ι] [Finite κ] (b : ι → M) (f : κ → M) w, ∀ m > 0,
    (∀ i, b i ∈ submoduleInProof_184 D μ y w) → ValuationMatrixCondition E F (y ^ 2)⁻¹ b m f → ∃ w', ∀ J, ∃ θ ≠ (0 : M), ∀ g ∈ span F (insert 1 (range f)) ^ (W * J), θ * g ∈ span F (submoduleInProof_184 D μ y ((lam + 1) * m * W * J + w') : Set M)

def ValuationSubringMatrixCondition_2 : Prop := FrameElimCondition_2 fun k K σ _ _ _ _ _ _ D => ∀ (ι : Type) [Finite ι] (b : ι → K) μ (w : ℕ), AddSubgroupEncardCondition k μ → (∀ O : ValuationSubring K, if ∀ i, b i ∈ O then 0 < μ O ∧ μ O ≤ w else μ O = 0) → ∃ (N : ℕ) (x : Fin N → K)
  (𝒢 : Set (ValuationSubring K)), (∀ O ∈ 𝒢, ∃ c, RangeIsAlgClosedCondition k x σ O c) ∧ {O ∈ 𝒢 | μ O = 0}.Finite ∧ ∀ m g, (∀ O ∈ 𝒢, matrixInProof_19 D μ O m g 1) → g ∈ submoduleInProof_30 D μ m
def MulIdentityValuationSubringCondition : Prop := DerivationSubringCondition fun k K σ _ _ _ _ _ => (∀ O (u : σ → K) i (T : Finset K), IsTranscendenceBasisValuation k O u i → IooCarrierCondition O (u i) → (∀ t ∈ T, t ∈ O) → ∃ A ⊇ T, mulIdentity k A u i O) ∧
  ∀ N (x : Fin N → K), ∀ a ≠ (0 : K), {O : ValuationSubring K | O.valuation a < 1 ∧ ∃ c, RangeIsAlgClosedCondition k x σ O c}.Finite
def ValuationSubringTranscendental : Prop := FrameElimCondition_2 fun k K σ _ _ _ _ _ _ D => ∀ (ι : Type) [Finite ι] (b : ι → K) μ (w l e : ℕ) (T : ValuationSubring K → Finset K), AddSubgroupEncardCondition k μ → (∀ O : ValuationSubring K, if ∀ i, b i ∈ O then 0 < μ O ∧ μ O ≤ w else μ O = 0) →
  Lw D μ l → (∃ i, Transcendental k (b i)) → (∀ O, ∀ t ∈ T O, t ∈ O) → ∃ (O : ValuationSubring K) (u : σ → K) (i : σ) (A : Finset K) (m : ℕ) (t : K), 0 < m ∧ μ O = 0 ∧ mulIdentity k A u i O ∧ T O ⊆ A ∧
    (∀ U, KillKillData k U → (∀ a ∈ A, a ∈ U) → U.valuation (u i) = 1 → μ U = 1) ∧ subalgebraInProof_8 D μ m (fun U => (ht (Subtype.val : A → K) U)⁻¹ ^ e) t ∧ O.valuation (t * u i ^ m) = O.valuation (evalInProof D u) ^ m
def CharZeroMulIdentityCondition : Prop := ∀ (k : Type) [Field k] [CharZero k], CharPPerfectFieldCondition k fun L _ _ _ _ _ _ _ _ _ _ _ O φ u i E Δ => ∀ (A : Finset L) μ g, ∀ m > 0, mulIdentity k A u i O → AddSubgroupEncardCondition k μ → (∀ U, KillKillData k U → (∀ a ∈ A, a ∈ U) → U.valuation (u i) = 1 → μ U = 1) →
  subalgebraInProof_8 E μ m (fun U => (ht (Subtype.val : A → L) U)⁻¹) g → (∀ U ≠ O, KillKillData k U → matrixInProof_19 E (fun _ => m) U m g 1 ∧ ((∀ a ∈ A, a ∈ U) → BoundedByJacobianPower E U 1 (u i)⁻¹ 1)) ∧ ∃ h, SubalgebraDerivationCondition Δ m (φ ⟨u i ^ m * g, h⟩)
def submoduleInProof_2 {k L S σ : Type} [Field k] [Field L] [Field S] [Algebra k L] [Fintype σ] [DecidableEq σ] {O : ValuationSubring L} (φ : O →+* S) (π : L) (E : σ → Derivation k L L)
    (μ : ValuationSubring L → ℕ) (m : ℕ) : Set S := finrankBound φ ((π ^ m * ·) '' submoduleInProof_30 E μ m)
def ValuationSubringSurjectiveCondition_2 : Prop := ∀ (L S : Type) [Field L] [Field S] (O : ValuationSubring L) (φ : O →+* S), Function.Surjective φ → IsLocalHom φ → ∃ (O' : ValuationSubring (RatFunc L)) (φ' : O' →+* RatFunc S),
  Function.Surjective φ' ∧ IsLocalHom φ' ∧ O'.comap (algebraMap L (RatFunc L)) = O ∧ (∀ π, IooCarrierCondition O π → IooCarrierCondition O' (algebraMap L (RatFunc L) π)) ∧ (∃ h, φ' ⟨RatFunc.X, h⟩ = RatFunc.X) ∧
    ∀ a : O, ∃ h, φ' ⟨algebraMap L (RatFunc L) (a : L), h⟩ = algebraMap S (RatFunc S) (φ a)
def PtsMatrixCondition : Prop := ∀ (k : Type) [Field k] [Algebra AlgebraicClosureCarrier k], CharPPerfectFieldCondition k fun _ S _ _ _ _ _ _ _ _ _ _ O φ u i E Δ => ∀ μ (ι κ : Type) [Finite ι] [Finite κ] (b : ι → S) (g : κ → S), ∀ w > 0, ∀ m > 0, IntermediateFieldCharZeroCondition AlgebraicClosureCarrier k → μ O = 0 → b ≠ 0 →
  (∀ j, b j ∈ submoduleInProof_2 φ (u i) E μ w ∧ SubalgebraDerivationCondition Δ w (b j)) → AdjoinDerivationCondition k (range b) → (∃ c ≠ 0, c ∈ submoduleInProof_2 φ (u i) E μ (w + 1)) → (∀ j, g j ∈ submoduleInProof_30 Δ (submoduleInProof_8 Δ w b) m) →
    ∃ c ≠ 0, ∃ a, ∀ J, ∀ p ∈ aevalIdentity_2 k g ^ J, c * p ∈ submoduleInProof_2 φ (u i) E μ (a + m * J)
def CardAlgOfSizeCondition : Prop := ∀ (k : Type) [Field k] [Algebra AlgebraicClosureCarrier k], CharPPerfectFieldCondition k fun _ S _ τ _ _ _ _ _ _ _ _ O φ u i E _ => ∀ μ (z : τ → S) (g c : S) a w, ∀ m > 0, IntermediateFieldCharZeroCondition AlgebraicClosureCarrier k → μ O = 0 → (∀ U ≠ O, 0 < μ U) → IsTranscendenceBasis k z → g ≠ 0 → c ≠ 0 →
  (∀ j ≤ 1, ∃ c' ≠ 0, c' ∈ submoduleInProof_2 φ (u i) E μ (w + j)) → (∀ J, ∀ p ∈ span k (insert 1 (range z)) ^ J, c * (g ^ J * p) ∈ submoduleInProof_2 φ (u i) E μ (a + m * J)) →
    ∃ h ≠ 0, ∀ p ∈ insert 1 (range z), h * p ∈ submoduleInProof_2 φ (u i) E μ ((card τ + 3) * m + 1)
def CardConditionCardCondition : Prop := ∀ d B, CardCondition False d B → FrameElimCondition_2 fun k K σ _ _ _ _ _ _ D => ∀ [Algebra AlgebraicClosureCarrier k] (Θ : K) (b : Option σ → K), ∀ w > 0, IntermediateFieldCharZeroCondition AlgebraicClosureCarrier k → card σ = d + 1 → Θ ≠ 0 → (∀ o, SubalgebraDerivationCondition D w (b o * Θ ^ w)) →
  (IsTranscendenceBasis k fun i => b (some i) / b none) → ∃ m > 0, m ≤ (d + 4) * B ∧ ∃ f : σ → K, IsTranscendenceBasis k f ∧ ValuationMatrixCondition D k Θ b m f

def IdealMvPolynomialCondition_3 : Prop := UniformBoundsCondition fun _ _ M σ F _ _ _ _ _ _ _ _ _ _ _ D μ y E => ∀ d B : ℕ, CardCondition False d B → d < card σ → Algebra.trdeg F M = (d + 1 : ℕ) → ∃ (w q : ℕ) (b : Fin q → M) (f : Fin (d + 1) → M),
  ∃ m > 0, m ≤ (d + 4) * B ∧ (∀ i, b i ∈ submoduleInProof_184 D μ y w) ∧ IsTranscendenceBasis F f ∧ ValuationMatrixCondition E F (y ^ 2)⁻¹ b m f
def TrdegAdjoinCondition : Prop := FrameElimCondition_2 fun k K σ _ _ _ _ _ ξ D => ∀ J ≠ (0 : K), ∀ i₀, let γ := fun i => ξ i * D i J / J; 2 ≤ Algebra.trdeg (adjoin k (range γ)) K →
  ∃ a ≠ (0 : σ → ℤ), ∃ c : ℤ, a i₀ = 0 ∧ ∑ i, (a i : K) * γ i = c
def ValuationSubringMvPolynomial_2 : Prop := FinrankConditionDimCondition fun k _ M σ _ _ _ _ _ _ _ _ D y _ => ∀ μ c, (∀ O, 0 < μ O) → Algebra.IsAlgebraic (adjoin k (submoduleInProof_184 D μ y c : Set M)) M → ∃ m ≤ 2 * (1 + (card σ + 1) * c), Lw D μ m
def IsAlgClosedCharZeroCondition_8 : Prop := FrameElimCondition_2 fun k K σ _ _ _ _ _ f _ => ∀ N (V : Set K), ∀ θ ≠ (0 : K), (∀ g ∈ span k (insert 1 (range f)) ^ (card σ * N), θ * g ∈ V) → Box k K V N
def SubringPullCondition_2 : Prop := UniformBoundsCondition fun k _ M σ F _ _ _ _ _ _ _ _ _ _ _ D μ y _ => ∀ d B t w N : ℕ, NumberFieldHeightOneSpectrum F M → Algebra.trdeg F M = d → d ≤ card σ → 0 < B → (∀ d', d = d' + 1 → CardCondition False d' B) → 0 < w → w ≤ t * N →
  Box k F (submoduleInProof_184 D μ y w : Set M) N → ∃ m ≤ 32 * (card σ + 3) ^ 3 * B * t, Lw D μ m
def addSubgroupLam {k K : Type} [Field k] [Field K] [Algebra k K] (U : Submodule k K) (T : ℕ) : Prop := ∀ (E : IntermediateField k K) (q : ℕ), Algebra.trdeg k E = q → ∀ i > 0,
  finrank k (U ^ i :) ≤ (T * i + 1) ^ q * finrankLeMinpoly E ((U ^ i :) : Set K)
def TrdegSubmoduleCondition_3 : Prop := AlgebrConditionCondition_2 fun _ _ _ _ _ _ τ U => ∀ T, OrderLinearOrderCondition τ U T → addSubgroupLam U T
def TrdegSubmoduleCondition_2 : Prop := CharZeroCondition_5 fun k K _ _ _ => IntermediateFieldCharZeroCondition k K → NumberFieldHeightOneSpectrum k K → ∀ n : ℕ, Algebra.trdeg k K = n → 0 < n → ∀ U : Submodule k K, U.FG → AdjoinDerivationCondition k (U : Set K) → ∃ F : IntermediateField k K, F ≠ ⊥ ∧
  NumberFieldHeightOneSpectrum F K ∧ ∃ j > 0, ∃ T > 0, ∃ j' > 0, ∃ N, addSubgroupLam (U ^ j) T ∧ Box k F ((U ^ (j * j') :) : Set K) N ∧ T * j' ≤ 2 ^ (2 * (n + 2) ^ 2) * N
def SubmoduleFiniteDimensionalCondition : Prop := CharZeroCondition_5 fun k K _ _ _ => IntermediateFieldCharZeroCondition k K → NumberFieldHeightOneSpectrum k K → ∀ n : ℕ, Algebra.trdeg k K = n → ∀ (U : Submodule k K) (τ : ℕ → ℝ), U.FG → U ≠ ⊥ → AdjoinDerivationCondition k (U : Set K) → (∀ d, 0 < τ d) → Antitone τ →
  (∀ (F : IntermediateField k K) (d j N : ℕ), NumberFieldHeightOneSpectrum F K → Algebra.trdeg F K = d → d < n → 0 < j → Box k F ((U ^ j :) : Set K) N → τ d * N ≤ j) →
    ∃ᶠ i : ℕ in atTop, (finrank k (U ^ i :) : ℝ) ≤ ∏ d ∈ Finset.range n, (n * 2 ^ (2 * (n + 2) ^ 2) * i / τ d + 1)
def MonotoneCardConditionCondition : Prop := ∀ (n : ℕ) (b : ℕ → ℕ), Monotone b → 0 < b 0 → (∀ d < n, CardCondition False d (b d)) → CardCondition True n (2 ^ (4 * (n + 3) ^ 3) * ∏ d ∈ Finset.range n, b d)
def ModelSpecCondition_3 : Prop := ∀ n, CardCondition False n (2 ^ 2 ^ (n + 10))
def CardSubmoduleCondition_4 : Prop := FrameElimCondition_2 fun k K σ _ _ _ _ _ _ D => ∀ [Algebra AlgebraicClosureCarrier k] μ l, IntermediateFieldCharZeroCondition AlgebraicClosureCarrier k → (∀ O, 0 < μ O) → Lw D μ l → ∀ m ≥ (card σ + 2) * (l + 1) ^ 2, AdjoinDerivationCondition k (submoduleInProof_30 D μ m : Set K)
def CountGeneralPositionCondition : Prop := IsTranscendenceBasisAtTopTheory.IsCMCondition
def IsCMConditionUniformBoundsCondition : Prop := IsTranscendenceBasisAtTopTheory.IsCMCondition → IsTranscendenceBasisAtTopTheory.GeneralTypeAdjoinCondition
def subalgebraExpSym : Prop := UniformBounds.IdealMvPolynomialBaseDenData → IsTranscendenceBasisAtTopTheory.IsCMCondition → IsTranscendenceBasisAtTopTheory.SubfieldCountableCondition_4
end UniformPoints.C
