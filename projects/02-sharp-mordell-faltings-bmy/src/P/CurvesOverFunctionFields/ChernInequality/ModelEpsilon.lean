import P.CurvesOverFunctionFields.ChernInequality.AffineHeight

noncomputable section

namespace Arithmetic.Parshin

open Module FunctionFieldCurves IntermediateField
open scoped NNReal Classical Matrix

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

def ValuationConditionConjCondition (b : Valuation Ω ℝ≥0) (V : ValuationSubring F) : Prop := ∀ a, b a ≤ 1 → algebraMap Ω F a ∈ V

def valuationSubringInProof_38 (P : PlaceImpl Ω F) (b : Valuation Ω ℝ≥0) : ValuationSubring F :=
  Classical.epsilon fun V => ∀ f, f ∈ V ↔ P.oneLeFinrank 0 f ∧ b (P.val f) ≤ 1

section Model

variable {S : FintFieldAlgRedData L} (M : EtaleCoordinates Ω F S) (G : S.endInProof → F)

def valuationSubringInProof_17 (β : S.endInProof) : ValuationSubring F :=
  Classical.epsilon fun V => ∀ f, f ∈ V ↔ M.v β.1 f ≤ 1 ∧ β.2.oneLeFinrank 0 (M.red β.1 f)

structure TopSizeFinModelData : Prop where
  ne : ∀ β, G β ≠ 0
  topInProof : ∀ β, G (S.topInProof β) / G β ∈ M.idealMvPowerSeries β
  size : ∀ i P P', M.v i (G ⟨i, P⟩) = M.v i (G ⟨i, P'⟩)
  fin : {x : PlaceImpl Ω F | x.valuationIdentity (G (M.sp x)) ≠ 0}.Finite

def hdivImpl : EqnLocallyOpensToBaseData Ω F := .wittVector_11 fun x => -x.valuationIdentity (G (M.sp x))

def wittVectorIdeal (i : S.ι) : EqnLocallyOpensToBaseData L (S.K i) := .wittVector_11 fun P => -M.idealInProof Ω ⟨i, P⟩ (G ⟨i, P⟩)

def arithmeticInProof_19 (i : S.ι) : ℤ := (wittVectorIdeal M G i).asIdealEqP

def arithmeticInProof_21 (i : S.ι) : ℝ≥0 := ⨆ P, M.v i (G ⟨i, P⟩)

def univSup_3 (φ : F) : ℝ≥0 := Finset.univ.sup fun i => M.v i φ / arithmeticInProof_21 M G i

def arithmeticInProof_51 : Set F := {φ | ∀ β, φ / G β ∈ M.idealMvPowerSeries β}

def toAffinePoint_2 (T : Set S.ι) : Prop :=
  S.OrderDualCondition T ∧ (∀ i ∈ T, 2 * (genusImpl L (S.K i) : ℤ) - 2 < arithmeticInProof_19 M G i) ∧ ∀ i ∉ T, S.d i < arithmeticInProof_19 M G i

def SignIdentityWittVectorCondition (Φ : Finset F) : Prop := ∀ u ∈ Φ, ∀ β, u ∈ M.idealMvPowerSeries β ∨ u⁻¹ ∈ M.idealMvPowerSeries β

end Model

structure GenIndexLocRedData (L F : Type) {Ω : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (t : Ω) where
  S : FieldPointAbsoluteValueStrictData L t → FintFieldAlgRedData L
  M : ∀ b, EtaleCoordinates Ω F (S b)

structure UnivRelativeInequalityAtCondition {t : Ω} (𝒜 : GenIndexLocRedData L F t) (X : Frame Ω F) (Φ : Finset F) : Prop where
  model : ∀ b, ValuationEtaleCoordinatesSlopePar b.1 (𝒜.M b)
  completionIdentityGt : ∀ b, SignIdentityWittVectorCondition (𝒜.M b) Φ
  flat : CharZeroIsHomogeneousCondition fun b => Subsingleton (𝒜.S b).ι ∧ ∀ i, ContinuousOnPtsCondition b.1 ((𝒜.M b).v i) X.x
  type : ∃ Z : Finset (F → L), ∀ b, Subsingleton (𝒜.S b).ι ∨ ∃ R : Set (𝒜.S b).endInProof,
    (∀ i, ∃ β ∈ R, β.1 = i) ∧ (∀ β ∈ (𝒜.S b).rangeBound, β ∈ R) ∧
      ∀ β ∈ R, ∃ ζ ∈ Z, ∀ u ∈ Φ, (𝒜.M b).ev β u = ζ u

end Arithmetic.Parshin
