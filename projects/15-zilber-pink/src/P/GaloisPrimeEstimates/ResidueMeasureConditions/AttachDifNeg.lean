module
public import P.GaloisPrimeEstimates.ProfileRealization.SrcCompatAevalIffTgtData
public import P.GaloisReductionEstimates.FiltrationReduction.DistBound
public import P.GaloisReductionEstimates.FiltrationReduction.ResIdentity
public import P.RationalPointApproximation.TruncationBounds.SupportMonomialEqRed
public import P.GaloisPrimeEstimates.ParameterInequalities.EvalGtNcardConditionMono
public import P.ResidueConePoints.PrimewiseSpans.DistLeLog
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.RenamingSubgroup
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LogBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

namespace PairMemDomUpperData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

theorem polynomialIdentityIffValuation {P : Nat.Primes} (hP : P ∈ w.submoduleAddSubmonoid) (y : w.W.M.F) : w.polynomialIdentity P y = w.resInProof (w.pairNode P hP) y := by
  simp [polynomialIdentity, pairNode, hP]

theorem distBound_52 (P : Nat.Primes) (y z : w.W.M.F) : dist (w.polynomialIdentity P y) (w.polynomialIdentity P z) ≤ dist y z := by
  by_cases hP : P ∈ w.submoduleAddSubmonoid
  · simp only [polynomialIdentity, dif_pos hP]
    exact SubmoduleMaskElimMaskData.distBound_3 _ _ y z
  · simp only [polynomialIdentity, dif_neg hP, dist_self]
    exact dist_nonneg

theorem polynomialIdentityEqResidue (P : Nat.Primes) (t : ℝ≥0) (y : w.W.M.F) : w.polynomialIdentity P (t • y) = t • w.polynomialIdentity P y := by
  by_cases hP : P ∈ w.submoduleAddSubmonoid
  · simp only [polynomialIdentity, dif_pos hP, SubmoduleMaskElimMaskData.resInProof]
    exact DepSubalgebraEndDegreeDepData.resIdentity _ t y
  · simp only [polynomialIdentity, dif_neg hP]
    simp

theorem polynomialIdentityIdentity_7 (P : Nat.Primes) (y : w.W.M.F) : w.polynomialIdentity P y.shiftByNegFirstMoment = (w.polynomialIdentity P y).shiftByNegFirstMoment := by
  by_cases hP : P ∈ w.submoduleAddSubmonoid
  · simp only [polynomialIdentity, dif_pos hP, SubmoduleMaskElimMaskData.resInProof]
    exact DepSubalgebraEndDegreeDepData.resIdentity_6 _ y
  · simp only [polynomialIdentity, dif_neg hP]
    exact L2Filtration.valueEqZero_42.symm

theorem polynomialIdentityEqZero (P : Nat.Primes) : w.polynomialIdentity P 0 = 0 := by
  by_cases hP : P ∈ w.submoduleAddSubmonoid
  · simp only [polynomialIdentity, dif_pos hP, SubmoduleMaskElimMaskData.resInProof]
    have h0 := DepSubalgebraEndDegreeDepData.resIdentity (w.res ⟨⟨P, w.ι P hP⟩, w.valuationCondition P hP⟩) 0 (0 : w.W.M.F)
    simpa only [RadialMetricAction.valueEqZero_3] using h0
  · simp only [polynomialIdentity, dif_neg hP]

section attachInProof
variable {P : Nat.Primes} (hP : P ∈ w.submoduleAddSubmonoid)
include hP

theorem polynomialIdentityIdentity_6 (g : mixedRenamingGroup) (y : w.W.M.F) : w.polynomialIdentity P (g • y) = g • w.polynomialIdentity P y := by
  rw [GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.arithmeticActionLeftMulMatrix, w.polynomialIdentityIffValuation hP, w.polynomialIdentityIffValuation hP]
  exact SubmoduleMaskElimMaskData.resIdentity_5 _ _ g y

theorem polynomialIdentityEqRes (g : renamingGroup MixedAlphabetIndex) (y : w.W.M.F) : w.polynomialIdentity P (w.W.actFiltration g y) = (w.A.res P).actFiltration g (w.polynomialIdentity P y) := by
  rw [w.polynomialIdentityIffValuation hP, w.polynomialIdentityIffValuation hP]
  exact SubmoduleMaskElimMaskData.resIdentity_5 _ _ g y

theorem polynomialIdentityIdentity_4 (y : w.W.M.F) : (w.polynomialIdentity P y).firstMoment = y.firstMoment ∧ radius (w.polynomialIdentity P y) = radius y := by
  rw [w.polynomialIdentityIffValuation hP]
  exact SubmoduleMaskElimMaskData.resIdentity_2 _ _ y

theorem supportMonomialPolynomialIdentity {y : w.W.M.F} {R : ℕ} (h : BinaryForms.IsIntegerStepWithin y R) : BinaryForms.IsIntegerStepWithin (w.polynomialIdentity P y) R := by
  rw [w.polynomialIdentityIffValuation hP]
  exact DepSubalgebraEndDegreeDepData.supportMonomialRes_2 _ h

theorem polynomialIdentityMemResidueField (x : PartitionPath MixedAlphabetIndex) (hx : x.IsFinitelySupportedFiltration) : w.polynomialIdentity P (w.W.F x) = (w.A.res P).F x := by
  rw [w.polynomialIdentityIffValuation hP]
  exact SubmoduleMaskElimMaskData.resIdentity_8 _ _ x hx

theorem polynomialIdentityEqRes_2 {Γ : Type} {Z : MixedSampleSpace → Γ} (h : Loc Z) : w.polynomialIdentity P (entropyFiltration w.W Z) = entropyFiltration (w.A.res P) Z := by
  exact w.polynomialIdentityMemResidueField hP _ (ResidueGeometry.setoidKer h)

theorem polynomialIdentityEqRes_3 (I : Finset MixedAlphabetIndex) : w.polynomialIdentity P (negCoordinateFiltration w.W I) = negCoordinateFiltration (w.A.res P) I := by
  exact w.polynomialIdentityMemResidueField hP _ (ResidueGeometry.submoduleCondition I)

end attachInProof

theorem IsRat.g {y : w.W.M.F} {R B : ℝ} (h : w.IsRat y R B) (g : mixedRenamingGroup) : w.IsRat (g • y) R B := by
  rw [GaussianGeometry.arithmeticActionLeftMulMatrix]
  exact h.valuationStrictBound g

theorem cardPos : 0 < Fintype.card w.D := by
  rw [← Module.finrank_eq_card_basis w.b]
  exact Module.finrank_pos

theorem cardLeAlgebraMap : (Fintype.card w.D : ℝ) ≤ w.algebraMapInProof := by
  exact w.algebraMapInProof_5.finrankPos

theorem cardEqFinrank : Fintype.card w.D = Module.finrank ℚ L := by
  exact (Module.finrank_eq_card_basis w.b).symm

theorem oneLeCard : 1 ≤ Fintype.card w.D := w.cardPos

section UltrafilterFilterAtTopUniformOnData
variable {ω : TotalDegreeRegularCondition} {S G : ℝ} (h : w.UltrafilterFilterAtTopUniformOnData ω S G)
include h

theorem UltrafilterFilterAtTopUniformOnData.derivationInProof : ZeroFreeHalfPlane.UltrafilterFilterAtTopUniformOnData ω S G := h.1

theorem UltrafilterFilterAtTopUniformOnData.subalgebraInProof_10 : w.subalgebraInProof ω := h.2.1

theorem UltrafilterFilterAtTopUniformOnData.algebraMapLeS : w.algebraMapInProof ≤ S := by
  have h1 : (1 : ℝ) ≤ w.algebraMapInProof := le_trans (by norm_num) w.algebraMapInProof_5.hundred
  exact le_trans (le_self_pow₀ h1 (by norm_num)) h.2.2

theorem UltrafilterFilterAtTopUniformOnData.finrankLeNcard : (Fintype.card w.D : ℝ) ≤ S := by
  exact le_trans w.cardLeAlgebraMap h.algebraMapLeS

theorem UltrafilterFilterAtTopUniformOnData.cardBound_104 : (Fintype.card w.D : ℝ) * Real.sqrt S ≤ S / 2 := by
  have hc := w.algebraMapInProof_5.hundred
  have hS : w.algebraMapInProof ^ 10 ≤ S := h.2.2
  have h8Impl : (100 : ℝ) ^ 8 ≤ w.algebraMapInProof ^ 8 := pow_le_pow_left₀ (by norm_num) hc 8
  have h4 : 4 * w.algebraMapInProof ^ 2 ≤ S := by
    have : w.algebraMapInProof ^ 10 = w.algebraMapInProof ^ 8 * w.algebraMapInProof ^ 2 := by ring
    nlinarith [sq_nonneg w.algebraMapInProof]
  have hS0 : 0 ≤ S := le_trans (by positivity) h4
  set s := Real.sqrt S with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg S
  have hss : s ^ 2 = S := Real.sq_sqrt hS0
  have h2 : 2 * w.algebraMapInProof ≤ s := by nlinarith
  have hd : (Fintype.card w.D : ℝ) ≤ w.algebraMapInProof := w.cardLeAlgebraMap
  nlinarith

end UltrafilterFilterAtTopUniformOnData

section MatrixPosCardBitsData
variable {σ : Type} [Fintype σ] [DecidableEq σ] {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {q : σ → ℕ}

theorem MatrixPosCardBitsData.derivationInProof (h : w.MatrixPosCardBitsData ω S n q) : ZeroFreeHalfPlane.MatrixPosCardBitsData ω S n q := by
  intro α
  refine ⟨?_, (h α).2⟩
  have hd : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.oneLeCard
  exact le_trans (le_mul_of_one_le_left (Real.log_natCast_nonneg _) hd) (h α).1

end MatrixPosCardBitsData

theorem cardGtPairNode {ω : TotalDegreeRegularCondition} (hω : w.subalgebraInProof ω) (f : valuationSubringInProof L → ℝ) (hf : ∀ q, 0 ≤ f q) {B K : ℝ}
    (hB : ∀ T : Finset (valuationSubringInProof L), ∑ q ∈ T, f q * w.logCard q ≤ B) (hK : 0 < K) :
    ω.EvalGtNcardCondition ((Fintype.card w.D : ℝ) * B / (K * ω.Λ)) fun P => ∀ hP : P ∈ w.submoduleAddSubmonoid, f (w.pairNode P hP) < K := by
  classical
  have hd0Impl : (0 : ℝ) < Fintype.card w.D := by exact_mod_cast w.cardPos
  let g : Nat.Primes → ℝ := fun P => if hP : P ∈ w.submoduleAddSubmonoid then f (w.pairNode P hP) else 0
  have hg : ∀ P, 0 ≤ g P := fun P => by
    simp only [g]
    split_ifs
    · exact hf _
    · exact le_rfl
  let φ : {P // P ∈ ω.S} → valuationSubringInProof L := fun P => w.pairNode P.1 (hω P.2)
  have hinj : Set.InjOn φ (ω.S.attach : Set {P // P ∈ ω.S}) := by
    intro P _ Q _ hPQ
    exact Subtype.ext (congrArg (fun p : valuationSubringInProof L => p.1.P) hPQ)
  have hsum : ∑ P ∈ ω.S, g P * Real.log P ≤ (Fintype.card w.D : ℝ) * B := by
    calc ∑ P ∈ ω.S, g P * Real.log P = ∑ P ∈ ω.S.attach, g P.1 * Real.log P.1 :=
          (Finset.sum_attach ω.S (fun P => g P * Real.log P)).symm
      _ = ∑ P ∈ ω.S.attach, (Fintype.card w.D : ℝ) * (f (φ P) * w.logCard (φ P)) := by
          refine Finset.sum_congr rfl fun P _ => ?_
          simp only [g, φ, dif_pos (hω P.2), Ext.logCard, pairNode]
          field_simp
      _ = (Fintype.card w.D : ℝ) * ∑ q ∈ ω.S.attach.image φ, f q * w.logCard q := by
          rw [Finset.mul_sum, Finset.sum_image hinj]
      _ ≤ (Fintype.card w.D : ℝ) * B := mul_le_mul_of_nonneg_left (hB _) hd0Impl.le
  have hm := ω.mulGt g hg hK hsum
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono (ω := ω) (h := hm) (hε := le_rfl) (hQ := fun P _ hlt hP => ?_)
  simpa only [g, dif_pos hP] using hlt

end PairMemDomUpperData

end ZeroFreeHalfPlane.Field.QuantitativeImpl
