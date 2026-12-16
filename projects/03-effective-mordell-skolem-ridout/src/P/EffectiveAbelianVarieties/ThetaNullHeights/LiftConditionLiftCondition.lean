import P.ThetaNullHeights.SiegelMatrices.Positivity
import P.EffectiveAbelianVarieties.HermiteReduction.PhaseNull
import P.EffectiveAbelianVarieties.ThetaNullHeights.MatrixDetCondition
import P.EffectiveAbelianVarieties.QExpansionSystems.Sized

noncomputable section
namespace Arithmetic.AbelianHeights.ThetaNullHeight
open MvPolynomial Arithmetic.V.EffectiveForm NumberField Height Module Fintype ExplicitAbelianVarieties QExpansionSystems
open scoped Nat

variable {g M : ℕ}

structure IteratedPreimageCoordCondition (s : PhaseSurjectiveSurjectivePhaseData g M) (Ω W : Matrix (Fin g) (Fin g) ℂ) (κ : ℂ) (A : Matrix (Fin g) (Fin g) ℂ) :
    Prop where
  det : A.det ^ 4 = κ ^ 8
  null : expInProof M Ω = κ • s.null W
  gradient : ∀ e j, prodCexp {j} M Ω 0 e = κ * s.phase e * ∑ i, prodCexp {i} M W 0 (s.map e) * A i j
  harmonic : ∀ c P, evalCexp Ω c P = κ ^ 2 * s.phase c.1 * s.phase c.2 *
    evalCexp W (s.map c.1, s.map c.2) (aeval (fun j => ∑ i, X i * C (A i j)) P)

def EquivPermCondition_5 : Prop := ∀ g M, 0 < M → 4 ∣ M → ∀ T : SymMapSymSymMapData (Fin g), ∃ (s : PhaseSurjectiveSurjectivePhaseData g M)
  (π : Equiv.Perm (EvenCarrier g M)), (∀ e, (π e).1 = s.map e.1) ∧
    ∀ Ω W κ, SiegelImpl Ω → SiegelImpl W → T.MatrixDetCondition_2 Ω W κ → ∃ A, IteratedPreimageCoordCondition s Ω W κ A

def MatrixSiegelCondition_96 : Prop := ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M),
  SiegelImpl τ → IsLinearMap ℂ (evalCexp τ c) ∧ ∀ (ι : Type) [DecidableEq ι] (s : Finset ι) (l : ι → Fin g),
    evalCexp τ c (∏ i ∈ s, X (l i)) = ∑ t ∈ s.powerset, Complex.I ^ (s \ t).card *
      (prodCexp (t.val.map l) M τ 0 c.1 * prodCexp ((s \ t).val.map l) M τ 0 c.2)

section Vector
variable (M) {δ : Type} (Φ : Matrix (Fin g) (Fin g) ℂ → δ → ℂ)

def EquivPermCondition_9 (k : ℕ) : Prop := ∀ T : SymMapSymSymMapData (Fin g), ∃ (s : PhaseSurjectiveSurjectivePhaseData g M) (π : Equiv.Perm δ) (ζ : δ → ℂ),
  (∀ j, ζ j ^ (4 * M ^ 2) = 1) ∧ ∀ Ω W κ, SiegelImpl Ω → SiegelImpl W → T.MatrixDetCondition_2 Ω W κ →
    expInProof M Ω = κ • s.null W ∧ ∀ j, Φ Ω j ^ 4 = κ ^ (4 * k) * (ζ j * Φ W (π j)) ^ 4

structure PosCardLeCardVectorData [Fintype δ] (n A : ℕ) : Prop where
  pos : 0 < n
  card_le : card δ ≤ A
  domainGtNull : ∀ j, DegreeMvPowerSeriesCondition {ξ | SiegelImpl (matrixInProof_94 M ξ)} A fun ξ => n * Φ (matrixInProof_94 M ξ) j
  norm_le : ∀ Ω, SiegelImpl Ω → PhaseCondition_2 (1 / (4 * (g + 1)! : ℕ)) Ω → ∀ j, ‖n * Φ Ω j‖ ≤ A

def ExpVectorCondition (r : ℝ) : Prop :=
  ∃ c > (0 : ℝ), ∀ Ω, MatrixIsSymmHermiteHermiteData Ω → ∃ j, c * Real.exp (-(r * ExplicitAbelianVarieties.hermiteInProof Ω)) ≤ ‖Φ Ω j‖
end Vector

def MatrixFactorialCondition (P : ∀ (g _ _ _ _ : ℕ) (δ : Type) [Fintype δ], (Matrix (Fin g) (Fin g) ℂ → δ → ℂ) → Prop) : Prop :=
  ∀ (g M k n A : ℕ) (δ : Type) [Fintype δ] (Φ : Matrix (Fin g) (Fin g) ℂ → δ → ℂ), factorialInProof g ≤ M → 4 ∣ M → 0 < k →
    EquivPermCondition_9 M Φ k → PosCardLeCardVectorData M Φ n A → P g M k n A δ Φ

def matrixDetSubtype (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (E : Fin g → EvenCarrier g M) : ℂ :=
  matrixDet_5 M τ (Subtype.val ∘ E)

variable (G : ℕ → ℕ)

def SizedFibreCondition : Prop := MatrixFactorialCondition fun g M k n A δ _ Φ => ∃ (S : Type) (_ : Fintype S)
  (X : DomainReducedBaseDomainData (Sym2 (Fin g)) (CharZeroDerivationRankGermData g M) Unit δ S (4 * k) 0), X.SizedImpl (G (g + M + A)) ∧
    (∀ χ, PhaseCondition χ → X.ReducedBaseCondition χ (Real.pi / (32 * (g + 1)!))) ∧ (∀ r, ExpVectorCondition Φ r → X.toAffinePoint_2 (4 * r)) ∧
    (∀ s ξ, X.fibre s ξ = 1) ∧ X.denominator = 0 ∧ ∃ s, ∀ Ω, SiegelImpl Ω → ∃ ξ ∈ X.domain,
      X.base s ξ = expInProof M Ω ∧ X.form s ξ = fun j => (n * Φ Ω j) ^ 4

def SiegelNumberFieldCondition_2 : Prop := MatrixFactorialCondition fun g M k _ A δ _ Φ => ∀ τ, SiegelImpl τ → ∀ (L : Type) [Field L] [NumberField L]
  (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L), ArithmeticAbelianHeightsCondition i (expInProof M τ) y →
    ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (i' : L' →+* ℂ) (w : δ → L'),
      i'.comp (algebraMap L L') = i ∧ ArithmeticAbelianHeightsCondition i' (Φ τ) w ∧
        logHeightFinrank_3 L w ≤ (k + 1) * logHeight y + G (g + M + k + A) * finrank ℚ L

def SiegelNumberFieldCondition_3 : Prop := MatrixFactorialCondition fun g M k _ A δ _ Φ => ∀ (e : ℕ) (r : ℝ), ExpVectorCondition Φ r →
  4 ^ g * (e + 1) * (4 * r) < Real.pi / (32 * (g + 1)!) → ∀ τ, SiegelImpl τ → Φ τ ≠ 0 ∧ ∀ (L : Type) [Field L]
    [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L) (w : δ → L), ArithmeticAbelianHeightsCondition i (expInProof M τ) y →
      ArithmeticAbelianHeightsCondition i (Φ τ) w →
        (k - 1 / (e + 1 : ℝ)) * logHeight y ≤ logHeight w + G (g + M + k + A + e) * finrank ℚ L

def ArithmeticAbelianHeightsCondition_418 : Prop := ∀ g M, 0 < M → 4 ∣ M → EquivPermCondition_9 M (matrixDetSubtype (g := g) M) (g + 2) ∧
  ∀ s D, EquivPermCondition_9 M (fun τ => evalCexpMvPolynomial (g := g) (M := M) (s := s) (D := D) τ) (D * (g + 1) + 2 * s)

def ArithmeticAbelianHeightsCondition_432 : Prop := ∀ g M, 0 < M → PosCardLeCardVectorData M (matrixDetSubtype (g := g) M) (M ^ g) (G (g + M)) ∧
  ∀ s D, PosCardLeCardVectorData M (fun τ => evalCexpMvPolynomial (g := g) (M := M) (s := s) (D := D) τ) (M ^ (g * D)) (G (g + M + s + D))

def ArithmeticAbelianHeightsCondition_416 (N : ℕ → ℕ) : Prop := ∀ g M, N g ≤ M → 4 ∣ M → ExpVectorCondition (matrixDetSubtype (g := g) M) (N g / M ^ 2)

def factorialInProof_114 (M₁ : ℕ → ℕ → ℕ) (N : ℕ → ℕ) (g n : ℕ) : ℕ :=
  M₁ g n * (4 * (factorialInProof g + 128 * 4 ^ g * (n + 1) * (g + 1)! * N g))

def LiftCondition_219 : Prop := ∀ G G', Lift G G' → SizedFibreCondition G'
def LiftLiftConditionCondition_8 : Prop := ∀ G G', Lift G G' → SizedFibreCondition G → SiegelNumberFieldCondition_2 G'
def LiftLiftConditionCondition_11 : Prop := ∀ G G', Lift G G' → SizedFibreCondition G → SiegelNumberFieldCondition_3 G'
def LiftLiftConditionCondition_12 : Prop := EquivPermCondition_5 → MatrixSiegelCondition_96 → ArithmeticAbelianHeightsCondition_418
def LiftLiftConditionCondition_5 : Prop := MatrixSiegelCondition_96 → ∀ G G', Lift G G' → ArithmeticAbelianHeightsCondition_432 G'
def LiftConditionLiftCondition_8 : Prop := LiftCondition_219 → LiftLiftConditionCondition_8 → LiftLiftConditionCondition_11 → ArithmeticAbelianHeightsCondition_418 →
  (∀ G G', Lift G G' → ArithmeticAbelianHeightsCondition_432 G') → ∀ M₁ N, MvPolynomialTotalDegreeCondition_20 M₁ → ArithmeticAbelianHeightsCondition_416 N →
    LiftPositivityCondition_3 (factorialInProof_114 M₁ N)

end Arithmetic.AbelianHeights.ThetaNullHeight
