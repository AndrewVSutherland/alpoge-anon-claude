module
public import P.GaloisReductionEstimates.LiftingModels.Height

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0

def Ext.linearIndependentMemSubmodule {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) (τ : L ≃ₐ[ℚ] L) :
    Module.Basis h.D ℤ (𝓞 L) :=
  h.ω.map (MulSemiringAction.toAlgEquiv ℤ (𝓞 L) τ).toLinearEquiv

namespace SubmoduleMaskElimMaskData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L) (algebraMapInProof : ℝ) (m0 : ℕ)

def InlBoundHeightCondition : Prop := ∀ (x : PartitionPath MixedAlphabetIndex) (δ θ : ℝ) (hδ : 0 < δ) (a : ℝ≥0), x.IsFinitelySupportedFiltration →
  h.RangeStepCondition (((h.W.F x).discretize δ θ hδ).truncate a) ∧
    h.heightImpl (((h.W.F x).discretize δ θ hδ).truncate a) ≤ algebraMapInProof * (radius (h.W.F x) + δ)

def EvalValuationSubringCondition : Prop := ∀ {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k), ∃ evalInProof_2 : valuationSubringInProof L → ℝ, (∀ p, 0 ≤ evalInProof_2 p) ∧
  (∀ s : Finset (valuationSubringInProof L), ∑ p ∈ s, evalInProof_2 p * h.logCard p ≤
    2 * E.sumR * (∑ v, h.heightImpl (E.z v) + algebraMapInProof * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR))) ∧
  ∀ (p : valuationSubringInProof L) (E' : BinaryForms.Data (h.A.res p.1.P).M k), E.ResCondition p E' →
    (∀ (q : L × L) (q' : AlgebraicClosureZMod p.1.P × AlgebraicClosureZMod p.1.P), q ≠ 0 → q' ≠ 0 →
      radius ((E'.h (h.A.res p.1.P).mass).fiber q') ^ 2 = radius ((E.h h.W.mass).fiber q) ^ 2 + 2 * evalInProof_2 p) ∧
    ∀ q : 𝓞 L × 𝓞 L, E'.subalgebraMvPolynomial (p.1.ι q.1, p.1.ι q.2) →
      dist (h.resInProof p (E.ringHomBound ((q.1 : L), (q.2 : L)))) (E'.ringHomBound (p.1.ι q.1, p.1.ι q.2)) ^ 2 ≤ 4 * E.sumR * evalInProof_2 p

def IdealReprCondition : Prop := ∀ (τ : L ≃ₐ[ℚ] L) (𝔞 : Ideal (𝓞 L)), 𝔞 ≠ ⊥ → ∀ x : 𝓞 L, ∃ y : 𝓞 L, x - y ∈ 𝔞 ∧
  ∀ j, (|(h.linearIndependentMemSubmodule τ).repr y j| : ℝ) ≤ algebraMapInProof * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card h.D)

def ReprAlgebraMapCondition : Prop := ∀ (τ : L ≃ₐ[ℚ] L) (a : 𝓞 L),
  (∀ j, (|(h.linearIndependentMemSubmodule τ).repr a j| : ℝ) ≤ algebraMapInProof * NumberField.house (a : L)) ∧
    NumberField.house (a : L) ≤ algebraMapInProof * ∑ j, (|(h.linearIndependentMemSubmodule τ).repr a j| : ℝ)

def IdealSpanCondition_8 : Prop := ∀ 𝔞 : Ideal (𝓞 L), 𝔞 ≠ ⊥ → ∃ π ∈ 𝔞, ∃ 𝔪 : Ideal (𝓞 L),
  Ideal.span {π} = 𝔞 * 𝔪 ∧ Ideal.span {((m0 : ℕ) : 𝓞 L)} ≤ 𝔪 ∧ ∀ φ : L →+* ℂ,
    ‖φ π‖ ≤ algebraMapInProof * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card h.D) ∧
      (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card h.D) ≤ algebraMapInProof * ‖φ π‖

end SubmoduleMaskElimMaskData

namespace SubmoduleMaskElimMaskData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

def resMatrix (p : valuationSubringInProof L) (y z : h.W.M.F) (R : ℝ) : ℝ :=
  (radius (h.resInProof p y ⊞₂ h.resInProof p z).shiftByNegFirstMoment ^ 2 -
    conePairing (h.resInProof p (y ⊞₂ z)).shiftByNegFirstMoment (h.resInProof p y ⊞₂ h.resInProof p z).shiftByNegFirstMoment) / (4 * R)

def LogPrimesLogCondition (algebraMapInProof : ℝ) : Prop :=
  ∀ (y z : h.W.M.F) (δ R : ℝ), 0 < δ → δ ≤ R → h.RangeStepCondition y → h.RangeStepCondition z → StepLogCondition y δ R → StepLogCondition z δ R →
    ∀ (ν : h.CharZeroInjectiveCondition) (s : Finset (valuationSubringInProof L)), (∀ p ∈ s, ∀ q ∈ ν.supp, p.1.P ≠ q.1.P) →
      h.suppLog ν (y ⊞₂ z) + ∑ p ∈ s, h.logCard p * h.resMatrix p y z R ≤
        h.suppLog ν y + h.suppLog ν z + algebraMapInProof * R * Real.log (2 * R / δ)

def HeightAlgebraMapCondition (algebraMapInProof : ℝ) : Prop :=
  ∀ {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k),
    (∀ s : 𝓞 L, E.subalgebraMvPolynomial ((s : L), 1) → h.RangeStepCondition (E.ringHomBound ((s : L), 1)) ∧
      h.heightImpl (E.ringHomBound ((s : L), 1)) ≤ ∑ v, h.heightImpl (E.z v) +
        algebraMapInProof * (E.sumR : ℝ) ^ 2 * Real.log (2 * (E.H + NumberField.house (s : L)) * (E.sumR + 1))) ∧
    ∀ p : ℤ × ℤ, IsCoprime p.1 p.2 → E.subalgebraMvPolynomial ((p.1 : L), (p.2 : L)) →
      h.RangeStepCondition (E.ringHomBound ((p.1 : L), (p.2 : L))) ∧
      h.heightImpl (E.ringHomBound ((p.1 : L), (p.2 : L))) ≤ ∑ v, h.heightImpl (E.z v) +
        algebraMapInProof * (E.sumR : ℝ) ^ 2 * (Real.log (2 * E.H * (E.sumR + 1)) + ht p)

structure SubAntiAntitoneErrData {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (s : Fin k → ℕ) (W : ℤ → h.W.M.Sub Unit) : Prop where
  anti : Antitone W
  word : ∀ j, h.W.IsStepGenerated (W j)
  pos : ∀ v, 1 ≤ s v
  le : ∀ v (j : ℤ), W (j + 1) ≤ (E.z v).step ((j : ℝ) * s v)
  ge : ∀ v (j : ℤ), (E.z v).step ((j : ℝ) * s v) ≤ W (j - 1)

def SubSupportMonomialCondition_2 (algebraMapInProof : ℝ) : Prop :=
  ∀ {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k), 1 ≤ k → E.subalgebraMvPolynomial (0, 1) → ∀ (s : Fin k → ℕ) (W : ℤ → h.W.M.Sub Unit),
    h.SubAntiAntitoneErrData E s W → ∀ m : ℕ, (∀ v, BinaryForms.IsIntegerStepWithin (E.z v) (m * s v)) →
      h.heightImpl (E.ringHomBound (0, 1)) ≤ ∑ v, h.heightImpl (E.z v) + algebraMapInProof * ((∑ v, s v : ℕ) : ℝ) ^ 2 * Real.log (2 * E.H) +
        algebraMapInProof * (m + 2) * (∑ v, s v : ℕ) * Real.log (24 * (∑ v, s v : ℕ))

def HeightLogCondition (algebraMapInProof : ℝ) : Prop :=
  ∀ {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) {R Q : ℕ}, 1 ≤ k → 1 ≤ R → 1 ≤ Q → (∀ v, E.R v = R) → E.H = k →
    (∀ v, E.existsIsUnitFactorial v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) →
    h.heightImpl (E.ringHomBound ((Q : L), 1)) ≤ ∑ v, h.heightImpl (E.z v) +
      Real.log Q * (∑ v, conePairing (E.z v) (E.saturatedFiltration.fiber (-((v : ℕ) : L), 1)) - radius (E.ringHomBound ((Q : L), 1)) ^ 2) +
      algebraMapInProof * (k : ℝ) ^ 3 * (R : ℝ) ^ 2 * Real.log (4 * Fintype.card h.D * (k : ℝ) ^ 2 * R)

def algebraMapHeight (algebraMapInProof : ℝ) {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (Hp : ℕ) : ℝ :=
  algebraMapInProof * ((E.sumR : ℝ) + 1) ^ 2 * (∑ v, h.heightImpl (E.z v) +
    ((E.sumR : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.sumR : ℝ) + 1)) + ((E.sumR : ℝ) + 1) * Real.log Hp)

def NumberFieldHouseCondition_7 (algebraMapInProof : ℝ) : Prop :=
  ∀ {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (p : 𝓞 L × 𝓞 L) (Hp : ℕ), p ≠ 0 → 1 ≤ Hp →
    NumberField.house (p.1 : L) ≤ Hp → NumberField.house (p.2 : L) ≤ Hp →
    h.RangeStepCondition (E.saturatedFiltration.fiber ((p.1 : L), (p.2 : L))) ∧
    h.heightImpl (E.saturatedFiltration.fiber ((p.1 : L), (p.2 : L))) ≤ h.algebraMapHeight algebraMapInProof E Hp ∧
    ∃ err : valuationSubringInProof L → ℝ, (∀ q, 0 ≤ err q) ∧ (∀ s : Finset (valuationSubringInProof L), ∑ q ∈ s, err q * h.logCard q ≤ h.algebraMapHeight algebraMapInProof E Hp) ∧
      ∀ (q : valuationSubringInProof L) (E' : BinaryForms.Data (h.A.res q.1.P).M k), E.ResCondition q E' → (q.1.ι p.1, q.1.ι p.2) ≠ 0 →
        dist (h.resInProof q (E.saturatedFiltration.fiber ((p.1 : L), (p.2 : L)))) (E'.saturatedFiltration.fiber (q.1.ι p.1, q.1.ι p.2)) ^ 2 ≤
          4 * E.sumR * err q

end SubmoduleMaskElimMaskData


namespace SubmoduleMaskElimMaskData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

def suppLog_2 (ν : h.CharZeroInjectiveCondition) : ℝ := ∑ p ∈ ν.supp, h.logCard p * dist (ν.n p) L2Point.o

def IsRatDisjointCondition (algebraMapInProof : ℝ) : Prop :=
  ∀ (y : h.W.M.F) (R B δ : ℝ) (I I₀ : Finset MixedAlphabetIndex), h.IsRat y R B → ResidueGeometry.RenamingDisjointCondition I y → 1 ≤ R → 0 < δ →
    δ ≤ 1 → ∃ (y' : h.W.M.F) (J : Finset MixedAlphabetIndex), Disjoint J I₀ ∧ ResidueGeometry.RenamingDisjointCondition (I ∪ J) y' ∧
      h.IsRat y' (algebraMapInProof * R) (B + algebraMapInProof * R * Real.log (2 * R / δ)) ∧
      dist y' y ≤ algebraMapInProof * radius (ResidueGeometry.polynomialIff y) + δ ∧ radius (ResidueGeometry.polynomialIff y') ≤ δ ∧
      ∀ ν : h.CharZeroInjectiveCondition, h.suppLog ν y' ≤ h.suppLog ν y + algebraMapInProof * R * Real.log (2 * R / δ) + dist y' y * h.suppLog_2 ν

def HeightDisjointCondition (algebraMapInProof : ℝ) : Prop :=
  ∀ (S₀ : h.W.M.F) (R B κ δ : ℝ) (J I' : Finset MixedAlphabetIndex), h.RangeStepCondition S₀ → StepLogCondition S₀ δ R → ResidueGeometry.RenamingDisjointCondition J S₀ →
    h.heightImpl S₀ ≤ B → Disjoint I' J → 1 ≤ R → 0 ≤ B → 0 < κ → κ ≤ 1 → 0 < δ → δ ≤ κ / (B + 3) →
    ∃ subringMvPolynomial : h.W.M.F, h.RangeStepCondition subringMvPolynomial ∧ StepLogCondition subringMvPolynomial δ (R + 1) ∧ (∃ J' : Finset MixedAlphabetIndex, ResidueGeometry.RenamingDisjointCondition J' subringMvPolynomial ∧ Disjoint J' I') ∧
      dist subringMvPolynomial S₀ ≤ κ ∧ h.heightImpl subringMvPolynomial ≤ B + 1 ∧
      ∀ x : h.W.M.F, h.RangeStepCondition x → StepLogCondition x δ R → ResidueGeometry.RenamingDisjointCondition I' x → radius (ResidueGeometry.polynomialIff x) ≤ κ / (B + 3) →
        h.heightImpl subringMvPolynomial - algebraMapInProof - algebraMapInProof * R * Real.log (2 * R / δ) ^ 2 ≤ h.heightImpl (subringMvPolynomial ⊞₂ x)

end SubmoduleMaskElimMaskData

structure ModelCondition {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L) (algebraMapInProof : ℝ) (m0 : ℕ) :
    Prop where
  hundred : 100 ≤ algebraMapInProof
  finrankPos : (Fintype.card h.D : ℝ) ≤ algebraMapInProof
  hM0Pos : 0 < m0
  hAlgebraMapBound_2 : (m0 : ℝ) ≤ algebraMapInProof
  filterLocal : h.InlBoundHeightCondition algebraMapInProof
  box : h.LogPrimesLogCondition algebraMapInProof
  multiplicityLeMul : h.HeightAlgebraMapCondition algebraMapInProof
  subInProof_19 : h.SubSupportMonomialCondition_2 algebraMapInProof
  algebraMapInProof_20 : h.HeightLogCondition algebraMapInProof
  node : h.NumberFieldHouseCondition_7 algebraMapInProof
  algebraMapInProof_18 : h.IsRatDisjointCondition algebraMapInProof
  algebraMapInProof_21 : h.HeightDisjointCondition algebraMapInProof
  goodReduction : h.EvalValuationSubringCondition algebraMapInProof
  cover : h.IdealReprCondition algebraMapInProof
  house : h.ReprAlgebraMapCondition algebraMapInProof
  short : h.IdealSpanCondition_8 algebraMapInProof m0

end ZeroFreeHalfPlane.Field
