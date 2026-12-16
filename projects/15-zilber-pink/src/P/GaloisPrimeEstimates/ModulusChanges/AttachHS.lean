module
public import P.RationalPointApproximation.RationalPointSteps.NeZeroSubmoduleZModDigitsData
public import P.GaloisPrimeEstimates.ParameterInequalities.EvalGtNcardConditionMono
import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.MatrixLeStep
import P.RationalPointApproximation.PlaceApproximation.IsRatExt

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

namespace PairMemDomUpperData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

private theorem cardStrictBound_7 : (0 : ℝ) < Fintype.card w.D := by
  have h := Module.finrank_eq_card_basis w.b
  have h0 : 0 < Module.finrank ℚ L := Module.finrank_pos
  rw [h] at h0
  exact_mod_cast h0

private theorem polynomialIdentityEqRes_5 {P : Nat.Primes} (hP : P ∈ w.submoduleAddSubmonoid) (y : w.W.M.F) : w.polynomialIdentity P y = w.resInProof (w.pairNode P hP) y := by
  unfold PairMemDomUpperData.polynomialIdentity
  rw [dif_pos hP]
  rfl

private theorem cardGtPairNode_2 {ω : TotalDegreeRegularCondition} (hω : w.subalgebraInProof ω) (f : valuationSubringInProof L → ℝ) (hf : ∀ q, 0 ≤ f q) {B K : ℝ}
    (hK : 0 < K) (hB : ∀ T : Finset (valuationSubringInProof L), ∑ q ∈ T, f q * w.logCard q ≤ B) :
    ω.EvalGtNcardCondition ((Fintype.card w.D : ℝ) * B / (K * ω.Λ)) fun P => ∀ hP : P ∈ w.submoduleAddSubmonoid, f (w.pairNode P hP) < K := by
  classical
  set g : Nat.Primes → ℝ := fun P => if hP : P ∈ w.submoduleAddSubmonoid then f (w.pairNode P hP) else 0 with hg
  have hg0 : ∀ P, 0 ≤ g P := by
    intro P
    simp only [hg]
    split_ifs
    · exact hf _
    · exact le_rfl
  have hd := cardStrictBound_7 w
  have hT := hB (ω.S.attach.image fun P => w.pairNode P.1 (hω P.2))
  rw [Finset.sum_image (by
    intro P _ Q _ hPQ
    exact Subtype.ext (congrArg (fun q : valuationSubringInProof L => q.1.P) hPQ))] at hT
  have key : ∑ P ∈ ω.S.attach, g P * Real.log P =
      (Fintype.card w.D : ℝ) * ∑ P ∈ ω.S.attach, f (w.pairNode P.1 (hω P.2)) * w.logCard (w.pairNode P.1 (hω P.2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    simp only [hg, dif_pos (hω P.2), ZeroFreeHalfPlane.Field.Ext.logCard, PairMemDomUpperData.pairNode]
    field_simp
  have hsum : ∑ P ∈ ω.S, g P * Real.log P ≤ (Fintype.card w.D : ℝ) * B := by
    calc ∑ P ∈ ω.S, g P * Real.log P = ∑ P ∈ ω.S.attach, g P * Real.log P :=
          (Finset.sum_attach ω.S (fun P => g P * Real.log P)).symm
      _ = _ := key
      _ ≤ _ := mul_le_mul_of_nonneg_left hT hd.le
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω (TotalDegreeRegularCondition.mulGt ω g hg0 hK hsum) le_rfl ?_
  intro P _ h hP
  simpa [hg, dif_pos hP] using h

theorem cardPos_3 {x x' : w.W.M.F} {R R' B B' e e' δ S : ℝ} (hx : w.IsHomogeneousSubalgebraCondition x R B e)
    (hx' : w.IsHomogeneousSubalgebraCondition x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) :
    ∃ y z : w.W.M.F, dist y x ≤ e + 2 * δ ∧ dist z x' ≤ e' + 2 * δ ∧ w.RangeStepCondition (y ⊞₂ z) ∧
      StepCondition (y ⊞₂ z) (R + R' + 4 * δ) ∧ w.heightImpl (y ⊞₂ z) ≤ B + B' + w.algebraMapInProof * S * (2 * S / δ) ∧
      ∀ (ω : TotalDegreeRegularCondition), w.subalgebraInProof ω → ∀ (K : ℝ), 0 < K →
        ω.EvalGtNcardCondition ((Fintype.card w.D : ℝ) * (B + B' + w.algebraMapInProof * S * (2 * S / δ)) / (K * ω.Λ)) fun P =>
          dist (w.polynomialIdentity P (y ⊞₂ z)) (w.polynomialIdentity P y ⊞₂ w.polynomialIdentity P z) ^ 2 ≤ 8 * S * K ∧
            dist y z ^ 2 ≤ dist (w.polynomialIdentity P y) (w.polynomialIdentity P z) ^ 2 + 8 * S * K := by
  obtain ⟨y₀, hy₀, hdy⟩ := hx
  obtain ⟨z₀, hz₀, hDistStrictBound⟩ := hx'
  obtain ⟨y, z, f, h1, h2, h3, h4, h5, rEqZero, hfsImpl, hred⟩ :=
    ZeroFreeHalfPlane.Field.SubmoduleMaskElimMaskData.distBound_31 w.toSubmoduleMaskElimMaskData w.algebraMapInProof_5.box hy₀ hz₀ hδ hS hS'
  have hR0Impl : 0 ≤ R := ArithmeticProofFramework.ResidueGeometry.StepCondition.valueNonneg_3 hy₀.range (ZeroFreeHalfPlane.Field.IntegralNonposBasicTheory.matrixIdentity_7 w.toExt)
  have hS0 : 0 < S := by linarith
  have hc : 0 ≤ w.algebraMapInProof * S := mul_nonneg (by linarith [w.algebraMapInProof_5.hundred]) hS0.le
  have hq : 0 < 2 * S / δ := div_pos (by linarith) hδ
  have differentiableOnEqExp : Real.log (2 * S / δ) ≤ 2 * S / δ := (Real.log_le_sub_one_of_pos hq).trans (by linarith)
  have hH : B + B' + w.algebraMapInProof * S * Real.log (2 * S / δ) ≤ B + B' + w.algebraMapInProof * S * (2 * S / δ) := by
    linarith [mul_le_mul_of_nonneg_left differentiableOnEqExp hc]
  refine ⟨y, z, (dist_triangle y y₀ x).trans (by linarith), (dist_triangle z z₀ x').trans (by linarith), h3, h4,
    h5.trans hH, ?_⟩
  intro ω hω K hK
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω (cardGtPairNode_2 w hω f rEqZero hK fun T => (hfsImpl T).trans hH) le_rfl ?_
  intro P errInProof_14 hP
  have hSp : P ∈ w.submoduleAddSubmonoid := hω errInProof_14
  have hSK : 8 * S * f (w.pairNode P hSp) ≤ 8 * S * K :=
    mul_le_mul_of_nonneg_left (hP hSp).le (by linarith)
  obtain ⟨hr1, hr2Impl⟩ := hred (w.pairNode P hSp)
  simp only [polynomialIdentityEqRes_5 w hSp]
  exact ⟨hr1.trans hSK, hr2Impl.trans (add_le_add le_rfl hSK)⟩

theorem distBound_24 (P : Nat.Primes) (x x' : w.W.M.F) : dist (w.polynomialIdentity P x) (w.polynomialIdentity P x') ≤ dist x x' := by
  unfold PairMemDomUpperData.polynomialIdentity
  split_ifs with hP
  · exact ZeroFreeHalfPlane.Field.SubmoduleMaskElimMaskData.distBound_3 w.toSubmoduleMaskElimMaskData _ x x'
  · simp

theorem distLeSqrt {x x' : w.W.M.F} {R R' B B' e e' δ S K η ε : ℝ} (hx : w.IsHomogeneousSubalgebraCondition x R B e)
    (hx' : w.IsHomogeneousSubalgebraCondition x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) (hK : 0 < K)
    (ω : TotalDegreeRegularCondition) (hω : w.subalgebraInProof ω) (h : ω.EvalGtNcardCondition ε fun P => dist (w.polynomialIdentity P x) (w.polynomialIdentity P x') ≤ η)
    (hε : ε + (Fintype.card w.D : ℝ) * (B + B' + w.algebraMapInProof * S * (2 * S / δ)) / (K * ω.Λ) < 1) :
    dist x x' ≤ η + 2 * (e + e' + 4 * δ) + Real.sqrt (8 * S * K) := by
  have hR0Impl : 0 ≤ R := by
    obtain ⟨y₀, hy₀, -⟩ := hx
    exact ArithmeticProofFramework.ResidueGeometry.StepCondition.valueNonneg_3 hy₀.range (ZeroFreeHalfPlane.Field.IntegralNonposBasicTheory.matrixIdentity_7 w.toExt)
  have hS0 : 0 ≤ S := by linarith
  obtain ⟨y, z, hyx, hzx, -, -, -, hallImpl⟩ := w.cardPos_3 hx hx' hδ hS hS'
  obtain ⟨P, -, hP1, -, hP2⟩ := TotalDegreeRegularCondition.EvalGtNcardCondition.exists ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt ω h (hallImpl ω hω K hK)) hε
  have hr1 := w.distBound_24 P y x
  have hr2Impl := w.distBound_24 P x' z
  have primeCondition_25 : dist (w.polynomialIdentity P y) (w.polynomialIdentity P z) ≤ e + 2 * δ + η + (e' + 2 * δ) := by
    have := dist_triangle4 (w.polynomialIdentity P y) (w.polynomialIdentity P x) (w.polynomialIdentity P x') (w.polynomialIdentity P z)
    rw [dist_comm x' z] at hr2Impl
    linarith
  set s := Real.sqrt (8 * S * K) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2Impl : s ^ 2 = 8 * S * K := Real.sq_sqrt (by positivity)
  have ha0 : 0 ≤ dist (w.polynomialIdentity P y) (w.polynomialIdentity P z) := dist_nonneg
  have hd0Impl : 0 ≤ dist y z := dist_nonneg
  have hyz : dist y z ≤ dist (w.polynomialIdentity P y) (w.polynomialIdentity P z) + s := by
    nlinarith [mul_nonneg ha0 hs0]
  have := dist_triangle4 x y z x'
  rw [dist_comm x y] at this
  linarith

theorem IsHomogeneousSubalgebraCondition.mono {x : w.W.M.F} {R R' B B' e e' : ℝ} (h : w.IsHomogeneousSubalgebraCondition x R B e) (hR : R ≤ R') (hB : B ≤ B')
    (he : e ≤ e') : w.IsHomogeneousSubalgebraCondition x R' B' e' := by
  obtain ⟨y, hy, hd⟩ := h
  exact ⟨y, ⟨hy.fin, hy.mean, hy.range.mono hR, hy.ht.trans hB⟩, hd.trans he⟩

theorem IsHomogeneousSubalgebraCondition.evalBoundInProof_4 {x x' : w.W.M.F} {R B e r : ℝ} (h : w.IsHomogeneousSubalgebraCondition x R B e) (hx : dist x x' ≤ r) :
    w.IsHomogeneousSubalgebraCondition x' R B (e + r) := by
  obtain ⟨y, hy, hd⟩ := h
  exact ⟨y, hy, (dist_triangle y x x').trans (by linarith)⟩

end PairMemDomUpperData

end ZeroFreeHalfPlane.Field.QuantitativeImpl
