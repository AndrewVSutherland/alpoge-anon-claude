module
public import P.ResidueConePoints.PrimewiseSpans.SrcCompatAevalIffTgtData
public import P.GaloisPrimeEstimates.PiecewiseProfileBounds.Max
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.OneCoordSub

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

structure LamMatrixDetEqToNNRealData (A : ArithmeticGaussianGeometry) (Hn : ℕ) (t₀ lam σ : ℝ) where
  k : ℕ
  existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) ℤ
  det_eq : ∀ v, (existsIsUnitFactorial v).det = 1
  matrixInProof_15 : Pairwise fun v v' : Fin k => existsIsUnitFactorial v 0 0 * existsIsUnitFactorial v' 0 1 ≠ existsIsUnitFactorial v 0 1 * existsIsUnitFactorial v' 0 0
  sup_le : ∀ v, maxEntryNatAbs (existsIsUnitFactorial v) ≤ Hn
  hMulEqLam : (k : ℝ) * t₀ = lam
  filterLocal : Fin k → PartitionPath MixedAlphabetIndex
  finiteIndexInProof_2 : Fin k → PartitionPath MixedAlphabetIndex
  plus : ∀ v, (filterLocal v).IsFinitelySupportedFiltration ∧ (finiteIndexInProof_2 v).IsFinitelySupportedFiltration
  filterLeB : ∀ v, radius (A.F (filterLocal v)) ≤ σ ∧ radius (A.F (finiteIndexInProof_2 v)) ≤ σ
  read : ∀ v, existsIsUnitFactorial v 0 1 ≠ 0

namespace LamMatrixDetEqToNNRealData
variable {A : ArithmeticGaussianGeometry} {Hn : ℕ} {t₀ lam σ : ℝ} (D : LamMatrixDetEqToNNRealData A Hn t₀ lam σ)

open Classical in
def existsIdealMvPolynomial (P : Nat.Primes) (v : Fin D.k) : OnePoint (AlgebraicClosureZMod P) :=
  if ((D.existsIsUnitFactorial v 0 0 : ℤ) : AlgebraicClosureZMod P) = 0 then OnePoint.infty
  else ((-((D.existsIsUnitFactorial v 0 1 : ℤ) : AlgebraicClosureZMod P) / ((D.existsIsUnitFactorial v 0 0 : ℤ) : AlgebraicClosureZMod P) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))

def ValuationCondition (P : Nat.Primes) : Prop :=
  Function.Injective (D.existsIdealMvPolynomial P) ∧ ∀ v, D.existsIdealMvPolynomial P v ≠ ((0 : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))

open Classical in
def logSqrt (P : Nat.Primes) (W : GaussianGeometry (AlgebraicClosureZMod P)) (u : W.M.F) : W.M.F :=
  lam.toNNReal⁻¹ • frobeniusLimit (P : ℕ) (Finset.univ.image (D.existsIdealMvPolynomial P))
    (fun x => if h : ∃ v, D.existsIdealMvPolynomial P v = x then
      t₀.toNNReal • ((u ⊞₂ W.F (D.filterLocal h.choose)) ⊞₂ W.F (D.finiteIndexInProof_2 h.choose)) else 0)
    ((0 : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))

end LamMatrixDetEqToNNRealData

def toNNRealInProof_2 (γ : ℝ → ℝ) (e : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => (MaxLeMaxAntitoneTheory.toNNRealInProof_2 (γ μ) e (fun j => (om j μ : ℝ)) i).toNNReal

def toNNRealInProof_3 (e : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => (MaxLeMaxAntitoneTheory.toNNRealInProof_3 e (fun j => (om j μ : ℝ)) i).toNNReal

def aevalIdentity_4 (γ : ℝ → ℝ) (e : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => (MaxLeMaxAntitoneTheory.aevalIdentity_4 (γ μ) e (fun j => (om j μ : ℝ)) i).toNNReal

def pairIdentity_3 (γ : ℝ → ℝ) (e : ℝ) (N : ℕ) : ℕ → ℝ → ℝ≥0 := fun i μ => (MaxLeMaxAntitoneTheory.pairIdentity_3 (γ μ) e N i).toNNReal

open Classical in
def MatrixMatrixCarrierCarrier (w : PairMemDomUpperData) (ω : TotalDegreeRegularCondition) (S : ℝ) (n : ℕ) (V : Fin 2 → MixedSampleSpace → ℤ) (γ : ℝ → ℝ) (e : ℝ) (i₀ : ℕ)
    (o : ℝ) (Hn : ℕ) (t₀ lam σ : ℝ) : Prop :=
  ∀ om : ℕ → ℝ → ℝ≥0, MeasurableCondition i₀ om → (∀ i μ, (om i μ : ℝ) ≤ S) →
    (∀ i μ, (om i μ : ℝ) ≤ om (i + 1) μ + max (γ μ) 0) →
    (∀ i μ μ', 0 < μ → 0 < μ' → |(om i μ : ℝ) - om i μ'| ≤ S * |Real.log μ - Real.log μ'|) →
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (D : Θ → LamMatrixDetEqToNNRealData w.A Hn t₀ lam σ), ∀ P ∈ ω.S,
      ((Finset.univ.filter fun θ => ¬ (D θ).ValuationCondition P).card : ℝ) / Fintype.card Θ ≤ o ∧
      ∃ E : Fin 2 → MixedSampleSpace → ZMod ((P : ℕ) ^ n), SubmoduleCondition_2 (rankLeMinpoly S) E V ∧
        (∑ θ, if (D θ).ValuationCondition P then
            dist ((D θ).logSqrt P (w.A.res P) (w.lNeCard P n ![om, om] E)) (w.lNeCard P n ![toNNRealInProof_2 γ e om, toNNRealInProof_3 e om] E)
          else 0) / Fintype.card Θ ≤ o

def MeasurableConditionCondition_2 (w : PairMemDomUpperData) (ω : TotalDegreeRegularCondition) (S G : ℝ) (n : ℕ) (V : Fin 2 → MixedSampleSpace → ℤ) : Prop :=
  ∀ (a c : ℕ → ℝ → ℝ≥0) (B e : ℝ), MeasurableCondition n a → MeasurableCondition n c → (∀ i μ, (a i μ : ℝ) ≤ S) → c ≤ a →
    B ≤ G → e ≤ 1 → w.FamilyCondition ω S n (fun _ => ![a, c]) V B e →
      w.FamilyCondition ω S n (fun _ => ![fun i μ => (a i μ + c i μ) / 2, fun i μ => (a i μ + c i μ) / 2]) V (B + S ^ 30)
        (e + 2 / S)

def MeasurableConditionCondition_3 (w : PairMemDomUpperData) (ω : TotalDegreeRegularCondition) (S G : ℝ) (n : ℕ) (V : Fin 2 → MixedSampleSpace → ℤ) (q : ℕ) [NeZero q] : Prop :=
  ∀ (a c : ℕ → ℝ → ℝ≥0) (B e : ℝ), MeasurableCondition n a → MeasurableCondition n c → (∀ i μ, (a i μ : ℝ) ≤ S) → c ≤ a →
    B ≤ G → e ≤ 1 → w.FamilyCondition ω S n (fun _ => ![a, c]) V B e →
      w.SrcCompatAevalIffTgtData ω S n (fun _ _ => a) (fun _ : Unit => q) (B + S ^ 30) (e + 1 / S)

def SubmoduleZModCondition_3 (ω : TotalDegreeRegularCondition) (S : ℝ) (n : ℕ) (V : Fin 2 → MixedSampleSpace → ℤ) (q : ℕ) [NeZero q] (HsImpl : ℕ) : Prop :=
  (∃ U : MixedSampleSpace → ZMod q, IsUniformLocal U ∧ V 0 = lieLeNorm U) ∧
    (∃ g : mixedRenamingGroup, moveVar g (V 0) = (fun o => V 0 o + (HsImpl : ℤ) * V 1 o) ∧ moveVar g (V 1) = fun o => -V 1 o) ∧
    ∀ P ∈ ω.S, ¬ (P : ℕ) ∣ HsImpl ∧
      ∃ E : Fin 2 → MixedSampleSpace → ZMod ((P : ℕ) ^ n), SubmoduleCondition_2 (rankLeMinpoly S) E V ∧ Indep (E 1) (pairVariables (V 0) (E 0))

end ZeroFreeHalfPlane
