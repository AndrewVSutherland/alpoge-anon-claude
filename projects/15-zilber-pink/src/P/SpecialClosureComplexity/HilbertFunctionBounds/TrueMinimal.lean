import P.SpecialClosureComplexity.HilbertFunctionBounds.CanonicalHeightsSubgroupZMod
import P.PureShimuraVarieties.SiegelSets.BallAnalyticOnNhd
import P.PureShimuraBounds.EffectiveWitnesses.LieTop
import P.SpecialClosureComplexity.HilbertFunctionBounds.SubmoduleConditionCondition
import P.PureShimuraVarieties.DerivativeEstimates.NormLeFactorial
import P.SpecialClosureComplexity.HilbertFunctionBounds.TwoFamGenSymData
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.HImageDisjointAckConditionCondition

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.ReplaceNormAddLeOfLeTheory
open PureShimura ValInvImpTheory Matrix
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction isAlgebraicIff MvPolynomialIsHomogeneousCondition_2)
def trueInProof_2 {X : Prop} {α β : Type} {γ : β → Type} {P : α → ∀ b, γ b → Prop} (_ : X → ∃ a b c, P a b c) := P
variable (S : EvenAevalIdentityValuationData) (D : Dt) (n b : ℕ)

def ContainsSpecialLinearFactorial : Prop := ∀ n R, ContainsSpecialLinearImpl R → n ≤ R → ∃ c ≤ A 9 R, addBoundEvalGt n c
def FactorialPrimeCondition : Prop := ∀ n, valuationLePow (fun h : SpecialClosureComplexity.SubmoduleSpanCondition_20 => h n) (n.factorial * (n + 1) ^ (n + 1)).factorial
def PrimeSubMembershipCondition : Prop := ∀ D : Dt, valuationLePow (fun h => SpecialClosureComplexity.NeZeroOfFiniteExistsIsGreatestOfTheory.existsMvPolynomialTotalDegree_2 h D) (2 * D.n ^ 2)
def PrimeSubMembershipCondition_2 : Prop := ∀ (D : Dt) (r₀ : ℕ) [Fact r₀.Prime], ∀ γ ∈ D.subMembership 3, ∀ y, MulFinTwoEtaFinTwoTheory.subringInProof_5 D r₀ y → MulFinTwoEtaFinTwoTheory.subringInProof_5 D r₀ (arithmeticAction γ y)
def SubgroupZModMemPtsCondition : Prop := ∃ t : MatrixMvPolynomialCondition D.n ℤ, (∀ i, |t i| ≤ b) ∧ valuationLePow (fun h : AdelicGaloisAction.SubmoduleSubmoduleCondition_2 => h D) t
def MemPtsEvalGtCondition : Prop := ∃ (c : ℝ) (PP : Finset (memPts D.n)), evalGt_3 (fun h : PureShimura.SubmoduleIsHomogeneousCondition => h D) c PP ∧ PP.card ≤ b ∧ ∀ P ∈ PP,
  valuationLePow (fun h : PureShimura.LieDerivationCondition ∧ 0 < c => h.1 D P c h.2) b ∧ ∀ P' ∈ PP, valuationLePow (fun h : AdelicGaloisAction.BSImpl ∧ 0 < c => h.1 D P P' c h.2) b
def EvalGtCondition_2 : Prop := ∀ U y N v, D.SubSubmoduleCondition U y → D.AddSubmonoidFormIsHomogeneousData U N v → ∀ i j, |(v i j : ℝ)| ≤ N * SiegelSetBounds.natDegreeNeEval_2 b y
def EvalGtCondition (c : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D) : Prop := ∃ Φ T, evalGt_3 (fun h : evalGt_3 (fun _ : True => SpecialClosureComplexity.PrimrecPredEncCondition.ofRealIdentity_14 c) Φ T => h) (b : ℝ)⁻¹ b
variable (F : ℕ → ℕ)
def submoduleSubmoduleCard := SiegelSetBounds.ValuationSubringIsTranscendenc F fun D _ b => SubgroupZModMemPtsCondition D b
def submoduleInProof_154 := SiegelSetBounds.ValuationSubringIsTranscendenc F fun D _ => MemPtsEvalGtCondition D
def SubringLieCondition_4 := SiegelSetBounds.ValuationSubringIsTranscendenc F fun D _ => EvalGtCondition_2 D
def submoduleCard_17 := SiegelSetBounds.ValuationSubringIsTranscendenc F fun D R b => ∀ c : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D, SiegelSetBounds.HasDerivAtCondition D R c → EvalGtCondition D b c
def SubmoduleCardCondition_8 : Prop := ∀ D R, mvPowerSeries_3 D R → ∃ (ι : Type) (_ : Fintype ι) (E : ι → Dt) (α : ∀ j, SpecialClosureComplexity.submoduleInProof_31 D (E j)) (β : ∀ j, SpecialClosureComplexity.submoduleInProof_31 (E j) D),
  Fintype.card ι ≤ F R ∧ (∀ j, D.Hom (E j) (α j) ∧ ComplexityBounds.PlaceValuationIdentityCondition (F R) (E j) ∧ subalgebraInProof_3 (F R) (α j) ∧ subalgebraInProof_3 (F R) (β j) ∧ ∃ U₀, ComplexityBounds.SubmoduleForAllDataCondition (F R) (E j) U₀ ∧
    ∀ a, α j *ᵥ a ∈ U₀) ∧ ∀ U y, PureShimura.E.PushLamCondition D U y → Minimal (fun V => D.valuationPrimes V y ∧ V ≠ ⊥) U → ∀ a ∈ U, ∑ j, β j *ᵥ α j *ᵥ a = a

def subalgebraFinrank := SiegelSetBounds.ValuationSubringIsTranscendenc F fun D _ b => ∃ y k, (S.C D).subalgebraInProof k y ∧ (S.C D).DerivationMvPolynomialCondition k y b ∧ Module.finrank ℚ k ≤ b
def trueInProof := SiegelSetBounds.ValuationSubringIsTranscendenc F fun D _ b => ∃ c ≤ b, valuationLePow (fun h : SpecialClosureComplexity.IsCompactNNRealCondition S => h D) c
def TrueCondition {r : ℕ} (z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ) : Prop := ∀ w Δ, W.RankMatrixCondition D 3 w z Δ → W.ZsImpl D 3 w ((S.C D).θ 3) z →
  ∃ (ρ : ℂ) (d : ℕ), ∃ k ≤ b, ρ ≠ 0 ∧ 0 < d ∧ 0 < k ∧ W.KeepKeepData D.X b d k w (fun x => ρ • z x) ((S.C D).θ 3)
def TrueConditionCondition : Prop := ∃ c ≤ b, ∃ r z, trueInProof_2 (fun h : InvariantKernel.EtaleCoordinatesCondition S ∧ InvariantKernel.PlaceValuationIdentityCondition D => h.1 D h.2 n) c r z ∧ TrueCondition S D b (z D 3)
def TrueConditionCondition_2 : Prop := ∃ c ≤ b, ∃ r z, trueInProof_2 (fun h : AlgebraicCoordinates.EtaleCoordinatesCondition S ∧ InvariantKernel.PlaceValuationIdentityCondition D => h.1 D h.2 n) c r z ∧ TrueCondition S D b (z D 3)

variable {D}
def NormedAddCommGroupNormedSpace_2 (c p E : ℕ) (t : MatrixMvPolynomialCondition D.n ℤ) (γ : ℕ → FlipCondition D.n ℤ) (w : ℕ → memPts D.n) (𝔱 : CoeffConstantZeroCondition D.n) : Prop := c < p ∧
  ∀ (N : ℕ) (g : FlipCondition D.n ℚ), SubgroupZModCondition.subringInProof p N → c.factorial ∣ N → D.Hom D g → g *ᵥ zeroLocusGt t = zeroLocusGt t → MvPolynomialIsHomogeneousCondition_2 N g → (∃ A, isAlgebraicIff (γ (N ^ 2)) * g = g * isAlgebraicIff A) →
    Set.encard {Λ : Set (FlipCondition D.n ℚ) | ∃ (s : FlipCondition D.n ℚ) (d : ℕ), D.Hom D s ∧ (∀ a ∈ 𝔱, s *ᵥ a = a) ∧ d.Coprime N ∧ MvPolynomialIsHomogeneousCondition_2 d s ∧
      Λ = {B | ∃ (d' : ℕ) (A : FlipCondition D.n ℤ), d'.Coprime N ∧ (d' : ℚ) • B = s * isAlgebraicIff (w (N ^ 2))⁻¹.1 * g * isAlgebraicIff A}} ≤ E
def SubmoduleSubmoduleSubringCondition_3 (p : ℕ) (U : CoeffConstantZeroCondition D.n) (t : MatrixMvPolynomialCondition D.n ℤ) (y x : MatrixMvPolynomialCondition D.n ℝ) (w : ℕ → memPts D.n) (𝔱 : CoeffConstantZeroCondition D.n) : Prop :=
  x ∈ D.submoduleSubmodule U y ∧ 𝔱 ≤ U ∧ (∀ M, SubgroupZModCondition.subringInProof p M → (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, isAlgebraicIff (w M).1 *ᵥ a ∈ U) ∧ True
def Sub (c p E : ℕ) (U : CoeffConstantZeroCondition D.n) (t : MatrixMvPolynomialCondition D.n ℤ) (y x : MatrixMvPolynomialCondition D.n ℝ) (γ : ℕ → FlipCondition D.n ℤ) (w : ℕ → memPts D.n) (𝔱 : CoeffConstantZeroCondition D.n) : Prop :=
  NormedAddCommGroupNormedSpace_2 c p E t γ w 𝔱 ∧ SubmoduleSubmoduleSubringCondition_3 p U t y x w 𝔱
end PureShimuraBounds.ReplaceNormAddLeOfLeTheory
