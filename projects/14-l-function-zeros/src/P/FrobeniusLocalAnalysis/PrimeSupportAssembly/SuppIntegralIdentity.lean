module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ShiftLastCoord

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B} {K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl : ℕ}

namespace SubalgebraGamPrimitiveElementData

variable (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl) (v : R.supp → Fin subalgebraInProof.I → LocalResolutionData.PrimesResLargeErrData L)
  (X : R.cardCharZero → MixedSampleSpace → expIdentity subalgebraInProof.w.D subalgebraInProof.q) (Xb : Fin subalgebraInProof.I → MixedSampleSpace → expIdentity subalgebraInProof.w.D R.q')

open Classical in
def suppSubmoduleEqv (p : valuationSubringInProof L) : (R.valuationSubringSubalgebra p).X :=
  if hp : p ∈ R.supp then
    if K₀ < (p.1.P : ℕ) then (R.valuationSubringSubalgebra p).isUnitIffEval (R.submoduleEqv p hp (v ⟨p, hp⟩) X Xb) else (R.valuationSubringSubalgebra p).isUnitIffEval (R.subalgebraInProof_21 X Xb)
  else L2Point.o

theorem integralIdentityEqZero_8 (p : valuationSubringInProof L) : (R.valuationSubringSubalgebra p).integralIdentity (R.suppSubmoduleEqv v X Xb p) = 0 := by
  unfold suppSubmoduleEqv
  split_ifs
  · exact ((R.valuationSubringSubalgebra p).surjectiveIffValuation.integralIdentityIdentity _ (R.subalgebraInProof_21 X Xb)).2.1
  · exact ((R.valuationSubringSubalgebra p).surjectiveIffValuation.integralIdentityIdentity _ (R.subalgebraInProof_21 X Xb)).2.1
  · exact (R.valuationSubringSubalgebra p).surjectiveIffValuation.integralIdentityEqZero

def suppIntegralIdentity_5 : ToExtValuationSubringSuppToExtData R.valuationSubringSubalgebra where
  supp := R.supp
  n := R.suppSubmoduleEqv v X Xb
  integralIdentity := R.integralIdentityEqZero_8 v X Xb

open Classical in
def suppIntegralIdentity_3 : ToExtValuationSubringSuppToExtData R.valuationSubringSubalgebra where
  supp := R.supp
  n := fun p => if K₀ < (p.1.P : ℕ) then L2Point.o else R.suppSubmoduleEqv v X Xb p
  integralIdentity := fun p => by
    split_ifs
    · exact (R.valuationSubringSubalgebra p).surjectiveIffValuation.integralIdentityEqZero
    · exact R.integralIdentityEqZero_8 v X Xb p

theorem submoduleEqvIdentity_2 (p : R.supp) (hp : K₀ < (p.1.1.P : ℕ)) :
    R.suppSubmoduleEqv v X Xb p.1 = (R.valuationSubringSubalgebra p.1).isUnitIffEval (R.submoduleEqv p.1 p.2 (v p) X Xb) := by
  unfold suppSubmoduleEqv
  rw [dif_pos p.2, if_pos hp]

theorem subalgebraIdentity_17 (p : R.supp) (hp : (p.1.1.P : ℕ) = Q) :
    R.suppSubmoduleEqv v X Xb p.1 = (R.valuationSubringSubalgebra p.1).isUnitIffEval (R.subalgebraInProof_21 X Xb) := by
  have hQ := R.hQBound
  unfold suppSubmoduleEqv
  rw [dif_pos p.2, if_neg (by omega)]

theorem memFilterIfPosEq {p : valuationSubringInProof L} (hp : p ∈ R.natDegreeLtOfLeOfLt) : (R.suppIntegralIdentity_3 v X Xb).n p = L2Point.o := by
  have h := (Finset.mem_filter.1 hp).2
  simp only [suppIntegralIdentity_3, if_pos h]

theorem memFilterIfNegEq {p : valuationSubringInProof L} (hp : p ∈ R.valuationSubringInProof_42) : (R.suppIntegralIdentity_3 v X Xb).n p = (R.suppIntegralIdentity_5 v X Xb).n p := by
  have h := (Finset.mem_filter.1 hp).2
  have hQ := R.hQBound
  simp only [suppIntegralIdentity_3, suppIntegralIdentity_5, if_neg (show ¬ K₀ < (p.1.P : ℕ) by omega)]

open Classical in
theorem valuationSubringEqSupp : R.natDegreeLtOfLeOfLt ∪ R.valuationSubringInProof_42 = R.supp := by
  ext p
  simp only [natDegreeLtOfLeOfLt, valuationSubringInProof_42, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (h | h)
    · exact h.1
    · exact h.1
  · intro hp
    by_cases h : K₀ < (p.1.P : ℕ)
    · exact Or.inl ⟨hp, h⟩
    · right
      refine ⟨hp, ?_⟩
      rcases (R.mem_supp p).1 hp with h' | h'
      · exact absurd h'.1 h
      · exact h'

theorem disjointValuationSubring : Disjoint R.natDegreeLtOfLeOfLt R.valuationSubringInProof_42 := by
  have hQ := R.hQBound
  refine Finset.disjoint_filter.2 fun p _ h1 h2 => ?_
  omega

theorem sumEqN (f : valuationSubringInProof L → ℝ) : ∑ p ∈ R.logLeFinrank, f p.1 = ∑ p ∈ R.natDegreeLtOfLeOfLt, f p := by
  unfold logLeFinrank natDegreeLtOfLeOfLt
  rw [Finset.sum_filter, Finset.sum_filter]
  exact Finset.sum_attach R.supp (fun p => if K₀ < (p.1.P : ℕ) then f p else 0)

theorem suppEqValuationSubring (f : valuationSubringInProof L → ℝ) : ∑ p ∈ R.suppInProof_2, f p.1 = ∑ p ∈ R.valuationSubringInProof_42, f p := by
  unfold suppInProof_2 valuationSubringInProof_42
  rw [Finset.sum_filter, Finset.sum_filter]
  exact Finset.sum_attach R.supp (fun p => if (p.1.P : ℕ) = Q then f p else 0)

theorem memFilterLt {p : R.supp} (hp : p ∈ R.logLeFinrank) : K₀ < (p.1.1.P : ℕ) := (Finset.mem_filter.1 hp).2

theorem qIdentity_16 {p : R.supp} (hp : p ∈ R.suppInProof_2) : (p.1.1.P : ℕ) = Q := (Finset.mem_filter.1 hp).2

end SubalgebraGamPrimitiveElementData

end ArtinLSeries
