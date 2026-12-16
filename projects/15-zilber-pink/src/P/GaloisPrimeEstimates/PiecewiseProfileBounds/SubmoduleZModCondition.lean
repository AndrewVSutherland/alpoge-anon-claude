module
public import P.GaloisPrimeEstimates.ProfileRealization.SrcCompatAevalIffTgtData
public import P.GaloisPrimeEstimates.PiecewiseProfileBounds.Max
public import P.LogMeasureWeights.InterlacedWeightRecursion.SubmoduleZModCondition
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.OneCoordSub

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

namespace PairMemDomUpperData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

open Classical in
def lamInProof_18 (P : Nat.Primes) : 𝓞 L → AlgebraicClosureZMod P :=
  if hP : P ∈ w.submoduleAddSubmonoid then w.ι P hP else fun _ => 0

end PairMemDomUpperData

structure LamMatrixDetEqToNNRealData {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L) (Hn : ℕ)
    (t₀ lam σ : ℝ) where
  k : ℕ
  existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)
  det_eq : ∀ v, (existsIsUnitFactorial v).det = 1
  matrixInProof_15 : Pairwise fun v v' : Fin k => existsIsUnitFactorial v 0 0 * existsIsUnitFactorial v' 0 1 ≠ existsIsUnitFactorial v 0 1 * existsIsUnitFactorial v' 0 0
  normLeHeight : ∀ v i j, NumberField.house ((existsIsUnitFactorial v i j : 𝓞 L) : L) ≤ Hn
  hMulEqLam : (k : ℝ) * t₀ = lam
  filterLocal : Fin k → PartitionPath MixedAlphabetIndex
  finiteIndexInProof_2 : Fin k → PartitionPath MixedAlphabetIndex
  plus : ∀ v, (filterLocal v).IsFinitelySupportedFiltration ∧ (finiteIndexInProof_2 v).IsFinitelySupportedFiltration
  filterLeB : ∀ v, radius (w.W.F (filterLocal v)) ≤ σ ∧ radius (w.W.F (finiteIndexInProof_2 v)) ≤ σ
  read : ∀ v, existsIsUnitFactorial v 0 1 ≠ 0

namespace LamMatrixDetEqToNNRealData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : PairMemDomUpperData L} {Hn : ℕ} {t₀ lam σ : ℝ}
  (D : LamMatrixDetEqToNNRealData w Hn t₀ lam σ)

open Classical in
def existsIdealMvPolynomial (P : Nat.Primes) (v : Fin D.k) : OnePoint (AlgebraicClosureZMod P) :=
  if w.lamInProof_18 P (D.existsIsUnitFactorial v 0 0) = 0 then OnePoint.infty
  else ((-(w.lamInProof_18 P (D.existsIsUnitFactorial v 0 1)) / w.lamInProof_18 P (D.existsIsUnitFactorial v 0 0) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))

def ValuationCondition (P : Nat.Primes) : Prop :=
  Function.Injective (D.existsIdealMvPolynomial P) ∧ ∀ v, D.existsIdealMvPolynomial P v ≠ ((0 : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))

open Classical in
def logSqrt (P : Nat.Primes) (W : GaussianGeometry (AlgebraicClosureZMod P)) (u : W.M.F) : W.M.F :=
  lam.toNNReal⁻¹ • frobeniusLimit (P : ℕ) (Finset.univ.image (D.existsIdealMvPolynomial P))
    (fun x => if h : ∃ v, D.existsIdealMvPolynomial P v = x then
      t₀.toNNReal • ((u ⊞₂ W.F (D.filterLocal h.choose)) ⊞₂ W.F (D.finiteIndexInProof_2 h.choose)) else 0)
    ((0 : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))

end LamMatrixDetEqToNNRealData

namespace PairMemDomUpperData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

open Classical in
def MatrixMatrixCarrierCarrier (ω : TotalDegreeRegularCondition) (S : ℝ) (n : ℕ) (V : Fin 2 → MixedSampleSpace → 𝓞 L) (γ : ℝ → ℝ) (e : ℝ) (i₀ : ℕ)
    (o : ℝ) (Hn : ℕ) (t₀ lam σ : ℝ) : Prop :=
  ∀ om : ℕ → ℝ → ℝ≥0, MeasurableCondition i₀ om → (∀ i μ, (om i μ : ℝ) ≤ S) →
    (∀ i μ, (om i μ : ℝ) ≤ om (i + 1) μ + max (γ μ) 0) →
    (∀ i μ μ', 0 < μ → 0 < μ' → |(om i μ : ℝ) - om i μ'| ≤ S * |Real.log μ - Real.log μ'|) →
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (D : Θ → LamMatrixDetEqToNNRealData w Hn t₀ lam σ), ∀ P ∈ ω.S,
      ((Finset.univ.filter fun θ => ¬ (D θ).ValuationCondition P).card : ℝ) / Fintype.card Θ ≤ o ∧
      ∃ E : Fin 2 → MixedSampleSpace → ZMod ((P : ℕ) ^ n), w.SubmoduleCondition_2 P n (rankLeMinpoly S) E V ∧
        (∑ θ, if (D θ).ValuationCondition P then
            dist ((D θ).logSqrt P (w.A.res P) (w.derivationInProof.lNeCard P n ![om, om] E))
              (w.derivationInProof.lNeCard P n ![ZeroFreeHalfPlane.toNNRealInProof_2 γ e om, ZeroFreeHalfPlane.toNNRealInProof_3 e om] E)
          else 0) / Fintype.card Θ ≤ o

def MeasurableConditionCondition_2 (ω : TotalDegreeRegularCondition) (S G : ℝ) (n : ℕ) (V : Fin 2 → MixedSampleSpace → 𝓞 L) : Prop :=
  ∀ (a c : ℕ → ℝ → ℝ≥0) (B e : ℝ), MeasurableCondition n a → MeasurableCondition n c → (∀ i μ, (a i μ : ℝ) ≤ S) → c ≤ a →
    B ≤ G → e ≤ 1 → w.FamilyCondition ω S n (fun _ => ![a, c]) V B e →
      w.FamilyCondition ω S n (fun _ => ![fun i μ => (a i μ + c i μ) / 2, fun i μ => (a i μ + c i μ) / 2]) V
        (B + S ^ 30) (e + 2 / S)

def MeasurableConditionCondition_3 (ω : TotalDegreeRegularCondition) (S G : ℝ) (n : ℕ) (V : Fin 2 → MixedSampleSpace → 𝓞 L) (β : L ≃ₐ[ℚ] L) (q : ℕ) [NeZero q] :
    Prop :=
  ∀ (a c : ℕ → ℝ → ℝ≥0) (B e : ℝ), MeasurableCondition n a → MeasurableCondition n c → (∀ i μ, (a i μ : ℝ) ≤ S) → c ≤ a →
    B ≤ G → e ≤ 1 → w.FamilyCondition ω S n (fun _ => ![a, c]) V B e →
      w.SrcCompatAevalIffTgtData ω S n (fun _ _ => a) β (fun _ : Unit => q) (B + S ^ 30) (e + 1 / S)

def SubmoduleZModCondition_3 (ω : TotalDegreeRegularCondition) (S : ℝ) (n : ℕ) (V : Fin 2 → MixedSampleSpace → 𝓞 L) (β : L ≃ₐ[ℚ] L) (q : ℕ) [NeZero q] :
    Prop :=
  (∀ i, Loc (V i)) ∧ (∃ U : MixedSampleSpace → expIdentity w.D q, IsUniformLocal U ∧ V 0 = w.submoduleInProof_5 β U) ∧
    (∃ g : mixedRenamingGroup, moveVar g (V 0) = (fun o => V 0 o + V 1 o) ∧ moveVar g (V 1) = fun o => -V 1 o) ∧
    ∀ P ∈ ω.S, ∃ E : Fin 2 → MixedSampleSpace → ZMod ((P : ℕ) ^ n), w.SubmoduleCondition_2 P n (rankLeMinpoly S) E V ∧
      Indep (E 1) (pairVariables (V 0) (E 0))

end PairMemDomUpperData

end ZeroFreeHalfPlane.Field.QuantitativeImpl
