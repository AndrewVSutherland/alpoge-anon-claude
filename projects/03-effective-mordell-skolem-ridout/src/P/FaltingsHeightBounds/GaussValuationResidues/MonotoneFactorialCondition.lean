import P.FaltingsHeightBounds.GaussValuationExtensions.ArithmeticAbelianHeightsCondition
import P.FaltingsHeightBounds.ThetaUniformization.InjInjectiveEq
import P.EffectiveAbelianVarieties.RiemannForms.MatrixFromCols
import P.EffectiveAbelianVarieties.LangSilvermanBound.Factorial

noncomputable section
namespace Arithmetic.AbelianHeights.Dual
open AlgebraicNumberSetting AllData ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 ThetaConstants ThetaConstants.repEqZero NumberField Module Height

def MatrixCastAddCondition_2 {g : ℕ} (L : AddSubgroup (ZmultiplesCarrier (Fin g))) (φ : Fin 8 → ZmultiplesCarrier (Fin (8 * g)) →ₗ[ℚ] ZmultiplesCarrier (Fin g)) : Prop :=
  ∃ a : Matrix (Fin 4) (Fin 4) ℤ, ∀ b, b ∈ ChartsAndUniformization.submoduleInProof_19 _ ↔ ∀ i : Fin 4,
    AddSubgroupCondition L (φ (i.castAdd 4) b) ∧ φ (i.natAdd 4) b - ∑ j, a i j • φ (j.castAdd 4) b ∈ L

def AlgebraicNumbersSubfieldCondition : Prop := ∀ (K M : snocLast) (A : OverSpecGrpGaloisData K) (e : AlgebraicNumbers →+* ℂ) (ε : ℚ → AlgebraicNumbers) (g : ℕ) (X : Ab M e ε (Fin g))
  (π : ZmultiplesCarrier (Fin g) →+ AllData.MatrixMvPolynomialMatrixZeroLocus A), KerIsOfFinAddOrderRangeKerData A X π →
    ∃ W φ l, subfieldInProof_2 X π W φ l ∧ (∀ γ, subgroupRingAut A ε γ → KInProof ε π φ γ) ∧ MatrixCastAddCondition_2 π.ker φ

def MatrixAlgebraMapCondition : Prop := ∀ [Algebra AlgebraicClosureCarrier ℂ] (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) c ε θ,
  AlgebraicNumbersMatrixIntermediate (algebraMap AlgebraicClosureCarrier ℂ) Ω c ε θ → SiegelAlgebraMapCondition Ω

def NumberFieldAbelianVarietyCondition_4 : Prop := ∀ [Algebra AlgebraicClosureCarrier ℂ] (K M : snocLast) [NumberField K] (A : AbelianVariety K) (ε : ℚ → AlgebraicNumbers) (g : ℕ)
  (X : Ab M (algebraMap AlgebraicClosureCarrier ℂ) ε (Fin g)) π, KerIsOfFinAddOrderRangeKerData (⟨A.toOver, A.grp, A.proper, A.integral⟩ : OverSpecGrpGaloisData K) X π →
    ∃ m u, 0 < m ∧ AbelianVarietyMatrixPointsIntCast A (algebraMap K AlgebraicClosureCarrier) X.Ω m u ∧
      ∀ b : ZmultiplesCarrier (Fin g), Dual.mapsToIdentity X.Ω (Sum.elim b.1 b.2) ∈ u.ker ↔ b ∈ π.ker

def MatrixAddSubgroupCondition_4 : Prop := ∀ (g l : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (W : Matrix (Fin (8 * g)) (Fin (8 * g)) ℂ)
  (L : AddSubgroup (ZmultiplesCarrier (Fin g))) (φ : Fin 8 → ZmultiplesCarrier (Fin (8 * g)) →ₗ[ℚ] ZmultiplesCarrier (Fin g)) (Λ : AddSubgroup (Fin g → ℂ)),
  subringMvPolynomial Ω → subringMvPolynomial W → subsemiringDep W Ω φ l → (∀ x : Fin 8 → ZmultiplesCarrier (Fin g), ∃ b, ∀ i, φ i b = x i) → MatrixCastAddCondition_2 L φ →
  (∀ z ∈ Λ, BijectiveCondition Ω 1 z) → (∀ b : ZmultiplesCarrier (Fin g), Dual.mapsToIdentity Ω (Sum.elim b.1 b.2) ∈ Λ ↔ b ∈ L) → ∃ T, BijectiveConditionCondition Ω Λ W T

def MatrixNumberFieldCondition_4 : Prop := ∀ (g R : ℕ) (W : Matrix (Fin g) (Fin g) ℂ) (L : Type) [Field L] [NumberField L] (i : L →+* ℂ)
  (y : CharZeroDerivationRankGermData g R → L), expInProof R W ≠ 0 → ArithmeticAbelianHeightsCondition i (expInProof R W) y →
    GroundNumberFieldCondition_3 W R (2 * logHeight y / finrank ℚ L)

def factorialInProof_95 (R : ℕ → ℕ → ℕ) (C : ℕ → ℕ) (g n d : ℕ) : ℕ :=
  let D := BotLtDvdMulTheory.factorialInProof_4 (g + R g n + d)
  (4 * g + 1) * (D.factorial + BotLtDvdMulTheory.factorialInProof_70 D) + C (8 * g + n + R g n + D)

def MonotoneFactorialCondition : Prop := BijectiveConditionDenseRange → AlgebraicNumbersSubfieldCondition → MatrixAlgebraMapCondition → NumberFieldAbelianVarietyCondition_4 → MatrixAddSubgroupCondition_4 → MatrixNumberFieldCondition_4 →
  ∀ (M₁ R : ℕ → ℕ → ℕ) (C : ℕ → ℕ), Monotone C → (ThetaNullHeight.MatrixSiegelCondition_20 M₁ fun g n M d => C (g + n + M + d)) →
    (∀ g n, 0 < R g n ∧ 8 ∣ R g n ∧ M₁ (8 * g) n ∣ R g n) → IntermediateFieldNumberField R (factorialInProof_95 R C)

end Arithmetic.AbelianHeights.Dual
