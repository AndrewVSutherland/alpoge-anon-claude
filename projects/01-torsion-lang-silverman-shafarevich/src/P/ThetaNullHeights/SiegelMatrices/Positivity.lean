module
public import P.ThetaNullHeights.SiegelMatrices.MatrixSiegelCondition2
public import P.ThetaNullHeights.SymmetricForms.Below
public import P.ThetaNullHeights.PDerivationLifts.ConeCondition
public import P.ThetaNullHeights.SizedThetaPresentations.ConeLift
public import P.ThetaNullHeights.SiegelMatrices.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.ThetaNullHeight
open MvPolynomial Arithmetic.V.EffectiveForm NumberField Height Module Fintype Matrix SizedThetaPresentations
open scoped Nat

variable {g M : ℕ}

abbrev EvenCarrier (g M : ℕ) : Type := {e : CharZeroDerivationRankGermData g M // ∀ j, Even (e.1 j : ℕ) ∧ Even (e.2 j : ℕ)}

def prodCexp_4 (τ : Matrix (Fin g) (Fin g) ℂ) (e : EvenCarrier g M) (j : Fin g) : ℂ := prodCexp {j} M τ 0 e

def evalCexp (τ : Matrix (Fin g) (Fin g) ℂ) (c : CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M)
    (P : MvPolynomial (Fin g) ℂ) : ℂ := ∑' n : (Fin g → ℤ) × (Fin g → ℤ),
  let u : Fin g → ℝ := fun j => n.1 j + ((c.1.1 j : ℕ) : ℝ) / M
  let u' : Fin g → ℝ := fun j => n.2 j + ((c.2.1 j : ℕ) : ℝ) / M
  eval (fun j => u j + Complex.I * u' j) P * cexpInProof τ (fun j => ((c.1.2 j : ℕ) : ℂ) / M) u *
    cexpInProof τ (fun j => ((c.2.2 j : ℕ) : ℂ) / M) u'

def mvPolynomialInProof_264 (τ : Matrix (Fin g) (Fin g) ℂ) (q : (Fin g → EvenCarrier g M) × Fin g) :
    MvPolynomial (Fin g) ℂ := ((Matrix.of fun i l => C (prodCexp_4 τ (q.1 i) l)).updateRow q.2 X).det

def evalCexpMvPolynomial (τ : Matrix (Fin g) (Fin g) ℂ) {s D : ℕ} (q : (Fin s → CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M) ×
    (Fin D → Fin s × (Fin g → EvenCarrier g M) × Fin g)) : ℂ :=
  ∏ j, evalCexp τ (q.1 j) (∏ i with (q.2 i).1 = j, mvPolynomialInProof_264 τ (q.2 i).2)

def SiegelNumberFieldCondition (M₀ : ℕ → ℕ → ℕ) (P : ∀ (g _ M : ℕ) (_ : Matrix (Fin g) (Fin g) ℂ) (L : Type) [Field L]
    [NumberField L], (L →+* ℂ) → (CharZeroDerivationRankGermData g M → L) → Prop) : Prop :=
  ∀ g n, 2 ≤ g → 0 < M₀ g n ∧ ∀ M, 0 < M → M₀ g n ∣ M → ∀ τ, SiegelImpl τ → ∀ (L : Type) [Field L] [NumberField L]
    (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L), ArithmeticAbelianHeightsCondition i (expInProof M τ) y → P g n M τ L i y

variable (M₀ : ℕ → ℕ → ℕ) (G : ℕ → ℕ)

def MvPolynomialTotalDegreeCondition_20 : Prop := SiegelNumberFieldCondition M₀ fun g n M τ _ _ _ _ _ => ∀ P : MvPolynomial (Fin g) ℂ, P ≠ 0 →
  P.totalDegree ≤ n → ∃ c : CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M, evalCexp τ c P ≠ 0

def NumberFieldAlgebraMapCondition_8 : Prop := SiegelNumberFieldCondition M₀ fun g n M τ L _ _ i y => ∀ s D, s + D ≤ n →
  ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (i' : L' →+* ℂ) (w : _ → L'),
    i'.comp (algebraMap L L') = i ∧ ArithmeticAbelianHeightsCondition i' (evalCexpMvPolynomial (M := M) (s := s) (D := D) τ) w ∧
      logHeightFinrank_3 L w ≤ (D * (g + 1) + 2 * s + 1) * logHeight y + G (g + n + M) * finrank ℚ L

def EvenCarrierMatrixDetCondition : Prop := SiegelNumberFieldCondition M₀ fun g n M τ L _ _ i y =>
  let D := fun E : Fin g → EvenCarrier g M => matrixDet_5 M τ (Subtype.val ∘ E)
  D ≠ 0 ∧ ∀ w : _ → L, ArithmeticAbelianHeightsCondition i D w →
    (g + 2 - 1 / (n + 1 : ℝ)) * logHeight y ≤ logHeight w + G (g + n + M) * finrank ℚ L

def PositivityImpl : Prop := SiegelNumberFieldCondition M₀ fun g n M τ L _ _ i y => ∀ (H : EvenCarrier g M → Fin g → L)
  (Λ : Matrix (Fin g) (Fin g) ℂ), (∀ e, prodCexp_4 τ e = (i ∘ H e) ᵥ* Λ) → ∀ D ≤ 2 * g ^ 3,
    MvPolynomialIsHomogeneousCondition_10 H D ((D - 1 / (n + 1 : ℝ)) * logHeight y - G (g + n + M) * finrank ℚ L)

def BoundedDegreeIsWeightedHomogeneous (s : ℕ) (R : CharZeroDerivationRankGermData g M → EvenCarrier g M → EvenCarrier g M → CharZeroDerivationRankGermData g M →
    MvPolynomial (Option (CharZeroDerivationRankGermData g M)) ℤ) : Prop := ∀ a e e',
  (∀ c, Bounded s (R a e e' c) ∧ (R a e e' c).IsWeightedHomogeneous (fun o => o.elim 0 fun _ => 1) 3) ∧
  ∀ τ, SiegelImpl τ → let r := fun c => aeval (fun o : Option _ => o.elim (expInProof_7 M) (expInProof M τ)) (R a e e' c)
    ∑ c, r c * expInProof M τ c = 0 ∧ ∀ j k, 2 ^ g * expInProof M τ a ^ 2 *
      (prodCexp_4 τ e j * prodCexp_4 τ e' k + prodCexp_4 τ e k * prodCexp_4 τ e' j) = ∑ c, r c * prodCexp {j, k} M τ 0 c

def ArithmeticAbelianHeightsCondition_321 : Prop := ∀ g M, 0 < M → 2 ∣ M → ∃ R, BoundedDegreeIsWeightedHomogeneous (g := g) (M := M) (G (g + M)) R

def coneInProof_16 (T : ConeConeFrameData g M) (R : CharZeroDerivationRankGermData g M → EvenCarrier g M → EvenCarrier g M →
    CharZeroDerivationRankGermData g M → MvPolynomial (Option (CharZeroDerivationRankGermData g M)) ℤ)
    (U : T.cone.A → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) : ConeFintypeDecEqLabelData T.cone g where
  E := EvenCarrier g M
  D E := T.D (Subtype.val ∘ E)
  R a e e' c := aeval (fun o : Option _ => o.elim T.root fun b => X (.inl (T.hConeEquiv.symm b))) (R (T.hConeEquiv a) e e' (T.hConeEquiv c))
  U := U

def BoundedDegreeConeCondition (P : ∀ (g M _ : ℕ) (T : ConeConeFrameData g M), ConeFintypeDecEqLabelData T.cone g → Prop) : Prop :=
  ∀ (g M s : ℕ) (T : ConeConeFrameData g M) R U, ArithmeticAbelianHeightsCondition_13 g M → LevelCardFrameConeData T s → BoundedDegreeIsWeightedHomogeneous s R →
    (∀ α, Bounded s (U α) ∧ ∃ n a : ℕ, n ∣ s ! ^ a ∧ T.cone.Δ α = n • U α) → P g M s T (coneInProof_16 T R U)

def SizedCondition : Prop := BoundedDegreeConeCondition fun _ _ s _ 𝓗 => 𝓗.SizedImpl (G s)

def ModelConditionCondition : Prop := BoundedDegreeConeCondition fun _ _ _ _ 𝓗 => 𝓗.ModelCondition

def ConeRankCondition : Prop := BoundedDegreeConeCondition fun g M s T 𝓗 =>
  ∃ (N : ℕ) (F : OpenFrameMemberRedData T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) g) (ι : 𝓗.E → F.carrierInProof_4), T.N₀ ∣ N ∧ N ∣ (G s)! ∧
    F.supportLeLog ∣ (G s)! ∧ F.rank ≤ G s ∧ F.monicConditionFactorial ≤ G s ∧ card F.carrierInProof_3 ≤ s ∧
    (∀ a, ∃ c, F.coord a = algebraMapSubalgebraOpens M c) ∧ Nonempty (T.AddSubmonoidIsOpenIsOpenAnalyticOn N F) ∧
    MinorMatrixCondition F ι (𝓗.encodeBound rfl (Ideal.Quotient.mk T.cone.I))

def ArithmeticAbelianHeightsCondition_381 : Prop := BoundedDegreeConeCondition fun _ _ s _ 𝓗 => ∃ b ≤ G s, 𝓗.PrimeSubfieldCondition b (G s)

def DerivationMvPolynomialCondition_3 : Prop := ∀ (g M : ℕ) (T : ConeConeFrameData g M) (τ : Matrix (Fin g) (Fin g) ℂ) (κ : ℂ), SiegelImpl τ → κ ≠ 0 →
  (∃ E, matrixDet_5 M τ E ≠ 0) → ∃ x : T.cone.θ ⊕ T.cone.η → ℂ, (∀ P ∈ T.cone.I, aeval x P = 0) ∧
    (∀ a, x (.inl a) = κ * expInProof M τ (T.hConeEquiv a)) ∧ aeval x T.root = expInProof_7 M ∧
    (∀ f, aeval x (T.cone.W f) = T.c * κ ^ arithmeticAbelianHeights_2 g * genFinsuppMembership M τ (T.hConeEquivFrame f)) ∧
    (∀ E, aeval x (T.D E) = T.c * κ ^ (g + 2) * matrixDet_5 M τ E) ∧ (∃ α, aeval x (T.cone.Δ α) ≠ 0) ∧
    ∀ v, ConeFintypeDecEqLabelData.EqnCondition T.cone x v → ∃ (μ : ℂ) (B : Matrix (Fin g) (Fin g) ℂ), B.IsSymm ∧
      ∀ a, v (.inl a) = μ * x (.inl a) + ∑ j, ∑ k, B j k * prodCexp {j, k} M τ 0 (T.hConeEquiv a)

def SpaceBallCondition : Prop := BoundedDegreeConeCondition fun g M s T 𝓗 => ∀ N, M₀ g N ∣ M → ∀ τ, SiegelImpl τ → ∀ (L : Type) [Field L]
  [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L) a₀, ArithmeticAbelianHeightsCondition i (expInProof M τ) y →
  y (T.hConeEquiv a₀) = 1 → ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (x : _ → L') (E₀ : _),
    𝓗.ValuationCondition N (G (s + N + finrank ℚ L)) (y ∘ T.hConeEquiv) x a₀ E₀

def ArithmeticAbelianHeightsCondition_130 (M₁ : ℕ → ℕ) : Prop := ∀ g, 2 ≤ g → 0 < M₁ g ∧ ∀ M, 0 < M → M₁ g ∣ M →
  ArithmeticAbelianHeightsCondition_13 g M ∧ ∀ s₀, ∃ s, s₀ ≤ s ∧ s ≤ G (g + M + s₀) ∧ ∃ T : ConeConeFrameData g M, LevelCardFrameConeData T s

def arithmeticAbelianHeights_60 (g n : ℕ) : ℕ := 100 * (g + 1) ^ 8 * (n + 1)

def LiftPositivityCondition_3 : Prop := MvPolynomialTotalDegreeCondition_20 M₀ ∧ ∀ G G', ClosedConditionDimCondition 1 G G' → NumberFieldAlgebraMapCondition_8 M₀ G' ∧ EvenCarrierMatrixDetCondition M₀ G'
def LiftPositivityCondition : Prop := ∀ M₁ G G', Lift G G' → MvPolynomialTotalDegreeCondition_20 M₁ → NumberFieldAlgebraMapCondition_8 M₁ G → EvenCarrierMatrixDetCondition M₁ G →
  PositivityImpl (fun g n => M₁ g (arithmeticAbelianHeights_60 g n)) G'
def LiftSizedConditionCondition_3 : Prop := ∀ G G', Lift G G' → ArithmeticAbelianHeightsCondition_321 G'
def LiftSizedConditionCondition_2 : Prop := ∀ G G', Lift G G' → SizedCondition G'
def LiftPositivityCondition_4 : Prop := ∀ G G', Lift G G' → ArithmeticAbelianHeightsCondition_8 G → LinearOrderFamCondition G → ConeRankCondition G'
def LiftPositivityCondition_5 : Prop := IsNoetherianRingCharZeroCondition → PrimeCharPCondition_138 → ConeCondition_6 →
  ∀ G G', Lift G G' → ArithmeticAbelianHeightsCondition_8 G → ConeRankCondition G → ArithmeticAbelianHeightsCondition_381 G'
def LiftPositivityCondition_2 : Prop := DerivationMvPolynomialCondition_3 → ∀ M₁ M₂ M₃ G G', Lift G G' →
  (ArithmeticAbelianHeightsCondition_32 M₁ fun g n M d => G (g + n + M) * d) → EvenCarrierMatrixDetCondition M₂ G → PositivityImpl M₃ G →
    SpaceBallCondition (fun g n => M₁ g n * M₂ g n * M₃ g n) G'
def LiftSizedConditionCondition : Prop := MatrixSiegelCondition_47 → ModelConditionCondition → ∀ M₁ M₂ G G', Lift G G' → (∀ g n, 2 ≤ g → 0 < M₂ g n) →
  ArithmeticAbelianHeightsCondition_130 G M₁ → ArithmeticAbelianHeightsCondition_321 G → SizedCondition G → ArithmeticAbelianHeightsCondition_381 G → SpaceBallCondition M₂ G → BelowCondition G →
    MatrixSiegelCondition_20 (fun g n => M₁ (max g 2) * M₂ (max g 2) (powLeAdd (max g 2) n)) fun g n M d => G' (g + n + M + d)

end Arithmetic.AbelianHeights.ThetaNullHeight
