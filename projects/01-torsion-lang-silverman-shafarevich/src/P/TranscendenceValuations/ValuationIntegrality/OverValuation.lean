import P.TranscendenceValuations.ValuationHeightBounds.OverAlgebraicClosure
import P.ShafarevichVarieties.EffectiveVarietyCounts.CharZeroIsTranscendenceBasis
import P.TranscendenceValuations.EffectiveIdealMembership.UniformCmpCondition
import P.TranscendenceValuations.CurvePlaces.Points

set_option autoImplicit false
noncomputable section
namespace UniformPoints
open MvPolynomial IntermediateField Set GT Module
open UniformBounds (CharZeroCondition_5 IsAlgClosedCharZeroCondition_5 DerivationSubringCondition FrameElimCondition_2 subringInProof_4 IntermediateFieldCharZeroCondition BoundedByJacobianPower TwoFamGenSymData IsTranscendenceBasisValuation IooCarrierCondition DifferentiableOnIccCondition ratFuncSubmodule subringInProof NumberFieldHeightOneSpectrum ht submoduleInProof_153)
open SmoothHypersurfaces.EffectiveFormImpl (affineHeightIdeal)
open ValuationHeightToolkit (colLeSpan Over)
open UniformBoundedness.ReductionModP.J (evalInProof)
open Fintype (card)
open DynamicalSetting (AlgebraicClosureCarrier)
open EffectiveDefinability.subalgebraInProof_5
section uniformMordellCountSharpEqRoot
variable (k : Type) {K ι : Type} (σ : Type) [Field k] [Field K] [Algebra k K] [Fintype ι]
def submoduleInProof_49 (ξ : ι → K) : Prop := ∀ q : ι → k, colLeSpan k ξ ≤ colLeSpan k q → ∃ J : σ → ι, ∀ w : ι → k, (∀ F ∈ colLeSpan k ξ, ∑ i, w i * eval q (pderiv i F) = 0) → w ∘ J = 0 → w = 0
def subringInProof_5 (x : ι → K) : Prop := ∀ b, x b ≠ 0 ∧ submoduleInProof_49 k σ fun l => x l / x b
variable {σ} [Fintype σ] [DecidableEq σ]
def PrimeAlgebraicNumbersCondition (ξ : ι → K) (J : σ → ι) (Δ : K) : Prop := Δ ∈ Algebra.adjoin k (range ξ) ∧ ∀ i ∉ range J, ∃ F ∈ colLeSpan k ξ, aeval ξ (pderiv i F) = Δ ∧ ∀ l ∉ range J, l ≠ i → aeval ξ (pderiv l F) = 0
def SubringUnivCondition (O : ValuationSubring K) (y : σ → K) : Prop := (∀ i, y i ∈ O) ∧ ∃ D', subringInProof_4 (k := k) y D' ∧ ∀ a, DifferentiableOnIccCondition (D' a) O univ
variable {k} (D : σ → Derivation k K K)
def VoImpl (s l : ℕ) (x : ι → K) (u : K) : Prop := 0 < l ∧ u ≠ 0 ∧ TwoFamGenSymData D l (fun O => (ht x O)⁻¹) u ∧ ∀ b > 0, finrank k (ratFuncSubmodule D (l * b)) ≤ (s * b) ^ card σ
def ValuationSubringRelativeInequality (c : ℕ) (x : ι → K) : Prop := ∀ m > 0, ∃ g ≠ 0, TwoFamGenSymData D m (fun O => ht x O ^ c) g
def singleIdentityLeD (l : ℕ) (O : ValuationSubring K) (π : K) : Prop := ∀ j, ∀ t ∈ ratFuncSubmodule D (l * j), BoundedByJacobianPower D O (l * j) t (O.valuation π ^ j)
end uniformMordellCountSharpEqRoot
def IsTranscendenceBasisSubringCondition (s : ℕ) (p : ∀ (k K σ : Type) [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ], (σ → Derivation k K K) → ∀ M, (Fin M → K) → ℕ → Prop) : Prop :=
  FrameElimCondition_2 fun k K σ _ _ _ _ _ _ D => IsAlgClosed k → Nonempty σ → ∀ M ≤ s, ∀ (x : Fin M → K) l u, 1 ∈ range x → adjoin k (range x) = ⊤ → subringInProof_5 k σ x → ValuationSubmonoidCondition k s x → VoImpl D s l x u → ValuationSubringRelativeInequality D s x → p k K σ D M x l
def FinrankConditionDimCondition (p : ∀ (k K σ ι : Type) [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] [Fintype ι], (σ → Derivation k K K) → (ι → K) → Prop) : Prop :=
  FrameElimCondition_2 fun k K σ _ _ _ _ _ _ D => ∀ (ι : Type) [Fintype ι] (ξ : ι → K), adjoin k (range ξ) = ⊤ → p k K σ ι D ξ

def SmoothAdjoinCondition : Prop := FinrankConditionDimCondition fun k _ σ _ _ _ _ _ _ _ _ ξ => Algebra.Smooth k (Algebra.adjoin k (range ξ)) → submoduleInProof_49 k σ ξ
def CharZeroMvPolynomialCondition_3 : Prop := FinrankConditionDimCondition fun k _ σ ι _ _ _ _ _ _ _ ξ => IsAlgClosed k → submoduleInProof_49 k σ ξ → ∀ O, Over k O → (∀ l, ξ l ∈ O) →
  ∃ (J : σ → ι) (Δ : _), PrimeAlgebraicNumbersCondition k ξ J Δ ∧ O.valuation Δ = 1 ∧ IsTranscendenceBasis k (ξ ∘ J)
def IsTranscendenceBasisValuation_2 : Prop := FinrankConditionDimCondition fun k K σ ι _ _ _ _ _ _ _ ξ => ∀ (J : σ → ι) Δ O (u : σ → K) i, PrimeAlgebraicNumbersCondition k ξ J Δ → IsTranscendenceBasis k (ξ ∘ J) → (∀ l, ξ l ∈ O) → O.valuation Δ = 1 →
  IsTranscendenceBasisValuation k O u i → (∀ j ≠ i, u j ∈ range ξ) → SubringUnivCondition k O (ξ ∘ J)
def AdjoinRangeCondition_3 : Prop := FinrankConditionDimCondition fun k K σ _ _ _ _ _ _ _ _ ξ => ∀ Δ ∈ Algebra.adjoin k (range ξ), ∀ a, let p := fun O : ValuationSubring K => (∀ l, ξ l ∈ O) ∧ O.valuation Δ = 1 ∧ a ∉ O
  (∃ O, Over k O ∧ p O) → ∃ (O : _) (u : σ → K) (i : σ), IsTranscendenceBasisValuation k O u i ∧ (∀ j ≠ i, u j ∈ range ξ) ∧ p O
def OverEvalCondition_2 : Prop := FrameElimCondition_2 fun k K σ _ _ _ _ _ _ D => ∀ O (y : σ → K), Over k O → SubringUnivCondition k O y → evalInProof D y ≠ 0 ∧ (∀ m g γ, BoundedByJacobianPower D O m g γ ↔ O.valuation g ≤ γ * O.valuation (evalInProof D y) ^ m) ∧
  ∀ π, IooCarrierCondition O π → ∀ p ≠ (0 : MvPolynomial σ k), O.valuation π ^ p.totalDegree ≤ O.valuation (aeval y p)
def SubringSpanBoundCondition : Prop := FinrankConditionDimCondition fun k _ σ ι _ _ _ _ _ _ D x => IsAlgClosed k → 1 ∈ range x → subringInProof_5 k σ x → (∀ O b, RangeIsAlgClosedCondition k x σ O b → ∃ J : σ → ι, SubringUnivCondition k O fun a => x (J a) / x b) ∧
  ∀ m g, (∀ O b, RangeIsAlgClosedCondition k x σ O b → BoundedByJacobianPower D O m g 1) → g ∈ ratFuncSubmodule D m
def ValuationSubringOverCondition (b : ℕ) {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℂ) : Prop := ∃ M ≤ b, ∃ (A : Fin (M + 1) → MvPolynomial (Fin (n + 1)) ℂ) (Q : Option (Fin (n + 1)) → MvPolynomial (Fin (M + 1)) ℂ)
  (F : Fin (M + 1) → Fin b → MvPolynomial (Fin (M + 1)) ℂ), (∀ i, (A i).totalDegree ≤ b) ∧ (∀ o, (Q o).totalDegree ≤ b) ∧ (∀ c l, (F c l).totalDegree ≤ b) ∧
  let im := fun z c q => eval z P = 0 ∧ eval z (A c) ≠ 0 ∧ ∀ i, eval z (A c) * q i = eval z (A i)
  (∃ z q, im z 0 q ∧ (∀ i, q i ≠ 0) ∧ eval q (Q none) ≠ 0) ∧ (∀ z q, im z 0 q → ∀ i, eval q (Q (some i)) = z i * eval q (Q none)) ∧ (∀ z c q, im z c q → ∀ l, eval q (F c l) = 0) ∧
    ∀ c q, (∀ l, eval q (F c l) = 0) → ∃ J : Fin n → Fin (M + 1), ∀ w : Fin (M + 1) → ℂ, (∀ l, ∑ i, w i * eval q (pderiv i (F c l)) = 0) → w ∘ J = 0 → w = 0
def MvPolynomialIrreducibleCondition_3 : Prop := ∀ n (P : MvPolynomial (Fin (n + 1)) ℂ), Irreducible P → ∃ b, ValuationSubringOverCondition b P
def MvPolynomialIrreducibleCondition_2 : Prop := ∀ (Γ : EncArrTopEncData) b n (P : ∀ a, MvPolynomial (Fin (n a + 1)) ℂ), PrimrecPredEncCondition Γ b → PrimrecPredEncCondition Γ n → TotalDegreeMatrixCondition Γ P → MatrixPderivGtNotAndCases Γ fun a => Irreducible (P a) → ValuationSubringOverCondition (b a) (P a)
def MvPolynomialTotalDegreeCondition_18 : Prop := affineHeightIdeal fun s c => ∀ n ≤ s, ∀ P : MvPolynomial (Fin (n + 1)) ℂ, P.totalDegree ≤ s → Irreducible P → ∃ b ≤ c, ValuationSubringOverCondition b P
def IdealSpanCondition_12 : Prop := MvPolynomialIrreducibleCondition_3 → MvPolynomialIrreducibleCondition_2 → MvPolynomialTotalDegreeCondition_18
def IdealSpanCondition_10 : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] n b (z : Fin (n + 1) → K) P, colLeSpan ℂ z = Ideal.span {P} → ValuationSubringOverCondition b P → ∃ M ≤ b, ∃ A : Fin (M + 1) → MvPolynomial (Fin (n + 1)) ℂ, (∀ i, (A i).totalDegree ≤ b) ∧
  let x := fun i => aeval z (A i) / aeval z (A 0); subringInProof_5 ℂ (Fin n) x ∧ (∀ i, z i ∈ adjoin ℂ (range x)) ∧ ∃ φ ≠ (0 : K), ∀ O, Over ℂ O → O.valuation φ * ht z O ≤ ht x O ^ b

def BinaryPolynomialTopCondition : Prop := affineHeightIdeal fun s a => FrameElimCondition_2 fun k K σ _ _ _ _ _ _ D => card σ ≤ s → ∀ (ι : Type) [Fintype ι] (x : ι → K) l u b (J : σ → ι), VoImpl D s l x u → let y := fun i => x (J i) / x b
  AlgebraicIndependent k y → ∀ j > 0, ∀ t ∈ ratFuncSubmodule D (l * j), ∀ t' ∈ ratFuncSubmodule D (l * j), ∃ p ≠ (0 : MvPolynomial σ k), p.totalDegree ≤ a * j ∧ ∀ O, Over k O → O.valuation (aeval y p * (t / t')) ≤ ht y O ^ (a * j)
def SubringCharZeroCondition_5 : Prop := FrameElimCondition_2 fun k K σ _ _ _ _ _ _ D => ∀ (ι : Type) [Fintype ι] (x : ι → K) O b (J : σ → ι) π m c e g, let w := evalInProof D fun a => x (J a) / x b
  1 ∈ range x → RangeIsAlgClosedCondition k x σ O b → (SubringUnivCondition k O fun a => x (J a) / x b) → IooCarrierCondition O π → TwoFamGenSymData D m (fun O => ht x O ^ c) g → O.valuation (π ^ (e + 1) * x b ^ c * w ^ m) ≤ O.valuation g →
    ∃ g', TwoFamGenSymData D (m + 2) (fun O => ht x O ^ (c + 4 * card σ)) g' ∧ O.valuation (π ^ e * x b ^ (c + 4 * card σ) * w ^ (m + 2)) ≤ O.valuation g'
def CardValuationCondition : Prop := affineHeightIdeal fun s e => IsTranscendenceBasisSubringCondition s fun k _ σ _ _ _ _ _ D M x l => ∀ m > 0, m < l → ∀ O b (J : σ → Fin M) π, RangeIsAlgClosedCondition k x σ O b → (SubringUnivCondition k O fun a => x (J a) / x b) → IooCarrierCondition O π → singleIdentityLeD D (l * (2 * s + 1)) O π ∨
  ∃ g, TwoFamGenSymData D (m + 2 * e) (fun O => ht x O ^ (s + 4 * card σ * e)) g ∧ O.valuation (x b ^ (s + 4 * card σ * e) * (evalInProof D fun a => x (J a) / x b) ^ (m + 2 * e)) ≤ O.valuation g
def IsAlgClosedAlgCondition : Prop := affineHeightIdeal fun s B => IsTranscendenceBasisSubringCondition s fun k K _ _ _ _ _ _ D _ x l => ∀ m < l, ∀ c ≤ s, ∃ ψ ≠ (0 : K), ∃ U : Fin B → K, UniformBounds.aevalIdentity_2 k U = submoduleInProof_153 D m (fun O => ht x O ^ c) ∧ ∀ i, ψ * U i ∈ UniformBounds.aevalIdentity_2 k x ^ B
def CharZeroIsAlgClosedCondition : Prop := ∀ s, IsTranscendenceBasisSubringCondition s fun k K σ _ _ _ _ _ D _ x l => ∀ j, ∀ f : K, (∀ O b π, RangeIsAlgClosedCondition k x σ O b → IooCarrierCondition O π → singleIdentityLeD D (l * j) O π ∨ f ∈ O) → IsAlgebraic k f
def SubringPullCondition : Prop := affineHeightIdeal fun s B => IsTranscendenceBasisSubringCondition s fun _ _ _ _ _ _ _ _ _ _ _ l => l ≤ B
def SubmoduleSizeNumberFieldCondition : Prop := IsAlgClosedRangeCondition → CardValuationCondition → IsAlgClosedAlgCondition → CharZeroIsAlgClosedCondition → SubringPullCondition

def HsImpl (s B : ℕ) (v : Prop) (k : Type) [Field k] : Prop := ∀ (K : Type) [Field K] [Algebra k K], NumberFieldHeightOneSpectrum k K → ∀ n ≤ s, ∀ (z : Fin (n + 1) → K) D l u, 0 < n → subringInProof_4 (k := k) (z ∘ Fin.succ) D →
  adjoin k (range z) = ⊤ → (∃ P ≠ (0 : MvPolynomial _ k), P.totalDegree ≤ s ∧ aeval z P = 0) → VoImpl D s l z u → (v → ValuationSubringRelativeInequality D (n + 1) z) → l ≤ B
def CardConditionCondition_5 : Prop := affineHeightIdeal fun s B => HsImpl s B True ℂ
def NumberFieldSubalgebraCondition_3 : Prop := affineHeightIdeal fun s B => ∀ (k : Type) [Field k] [Algebra AlgebraicClosureCarrier k], IntermediateFieldCharZeroCondition AlgebraicClosureCarrier k → HsImpl s B False k
def CardCondition_49 : Prop := MvPolynomialTotalDegreeCondition_18 → IdealSpanCondition_10 → SubringPullCondition → CardConditionCondition_5
def CardTrdegCondition : Prop := FrameElimCondition_2 fun k _ σ _ _ _ _ _ z D => ∀ [Algebra AlgebraicClosureCarrier k], IntermediateFieldCharZeroCondition AlgebraicClosureCarrier k → ∀ l > 0, ratFuncSubmodule D l ≠ ⊥ → ValuationSubringRelativeInequality D (card σ + 1) z
def TrdegGeneralTypeCondition_3 : Prop := CardTrdegCondition → CardConditionCondition_5 → NumberFieldSubalgebraCondition_3
def MvPolynomialIsHomogeneousCondition (n m : ℕ) : Prop := CharZeroCondition_5 fun k K _ _ _ => ∀ [Algebra AlgebraicClosureCarrier k], IntermediateFieldCharZeroCondition AlgebraicClosureCarrier k → NumberFieldHeightOneSpectrum k K → Algebra.trdeg k K = n → GeneralType k K → subringInProof k K m
def ComputableGeneralTypeCondition : Prop := ∃ C : ℕ → ℕ → ℕ, Computable₂ C ∧ ∀ n, ∀ m > 0, (∀ d < n, MvPolynomialIsHomogeneousCondition d m) → FrameElimCondition_2 fun k K σ _ _ _ _ _ _ D => ∀ [Algebra AlgebraicClosureCarrier k], IntermediateFieldCharZeroCondition AlgebraicClosureCarrier k → NumberFieldHeightOneSpectrum k K → GeneralType k K → card σ = n →
  ∀ μ > 0, ∀ w, ∀ b > 0, w ≤ μ * b → b ^ n < finrank k (ratFuncSubmodule D w) → ∃ l > 0, l ≤ C n m * μ ∧ subringInProof k K l
def ComputableTrdegCondition : Prop := ∃ f : ℕ → ℕ → ℕ, Computable₂ f ∧ ∀ n, ∀ m > 0, (∀ d < n, MvPolynomialIsHomogeneousCondition d m) → 0 < f n m ∧ MvPolynomialIsHomogeneousCondition n (f n m)
def TrdegGeneralTypeCondition_2 : Prop := ComputableGeneralTypeCondition → NumberFieldSubalgebraCondition_3 → ComputableTrdegCondition
def SubringSubCondition : Prop := affineHeightIdeal fun n m => 0 < m ∧ CharZeroCondition_5 fun k K _ _ _ => NumberFieldHeightOneSpectrum k K → Algebra.trdeg k K ≤ n → GeneralType k K → subringInProof k K m
def SubringCondition_7 : Prop := ComputableTrdegCondition → SubringSubCondition
def GeneralPositionCountCondition : Prop := SubringSubCondition → IntermediateFieldEncardCondition → IdealMvPolynomialBaseDenData → GeneralPositionImpl.SubComapBoundInfLeDepData
def CountGeneralPositionCondition : Prop := SubringSubCondition → UniformlyEncardCondition_3 → UniformlyEncardCondition_2 → CountImpl → GeneralPositionImpl.PointsImpl
def logBound_19 : Prop := SubringSubCondition → HyperbolicImpl → IsAlgClosedAlgebraMapCondition → NumberFieldLogHeightCondition → GeneralPositionImpl.HyperbolicUniformPointsCondition
theorem existsLogCard (tb : IsAlgClosedRangeCondition) (gam : CardValuationCondition) (emb : IsAlgClosedAlgCondition) (fix : CharZeroIsAlgClosedCondition) (co : SubmoduleSizeNumberFieldCondition) (rc : MvPolynomialIrreducibleCondition_3) (coeffIffRange : MvPolynomialIrreducibleCondition_2) (submoduleInProof_2 : IdealSpanCondition_12) (finrankIdentity_2 : IdealSpanCondition_10) (lc : CardCondition_49) (normedFieldEqNorm : CardTrdegCondition) (lq : TrdegGeneralTypeCondition_3) (cl : ComputableGeneralTypeCondition) (st : TrdegGeneralTypeCondition_2)
    (le : SubringCondition_7) : SubringSubCondition := le (st cl (lq normedFieldEqNorm (lc (submoduleInProof_2 rc coeffIffRange) finrankIdentity_2 (co tb gam emb fix))))
end UniformPoints
