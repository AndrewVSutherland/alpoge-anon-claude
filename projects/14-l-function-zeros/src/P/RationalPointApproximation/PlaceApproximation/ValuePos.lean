module

public import P.RationalPointApproximation.PlaceApproximation.Iterate
public import P.GaloisReductionEstimates.RationalPointHeights.PolynomialIffBound
import P.RationalPointApproximation.PlaceApproximation.IsRatExt
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.PrimePowerFiltrations.EquivariantRules.BinEntropyLogCondition
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.AddMonoidAlgebraCondition

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AmSumUnionTheory

variable {h : SubmoduleMaskElimMaskData L} {c : ExtSpecSubgroupEquivToExtData h.toExt}

theorem valueNonneg_26 (h : SubmoduleMaskElimMaskData L) (p : valuationSubringInProof L) : 0 ≤ h.logCard p :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)) (Nat.cast_nonneg _)

theorem valueNonneg_50 (S : ∀ p : valuationSubringInProof L, LamDenseIsDenseLamData h c p) (s : Finset (valuationSubringInProof L)) : 0 ≤ aevalIdentity_4 S s :=
  Finset.sum_nonneg fun p _ => mul_nonneg (valueNonneg_26 h p) (S p).expNonneg

theorem heightToExtEq {S : ∀ p : valuationSubringInProof L, LamDenseIsDenseLamData h c p} (ν : ToExtValuationSubringSuppToExtData S) (y : h.W.M.F) : ν.DsImpl y.shiftByNegFirstMoment = ν.DsImpl y := by
  have hFinrankIdentity : h.heightImpl y.shiftByNegFirstMoment = h.heightImpl y := IntegralNonposBasicTheory.heightIdentity_10 h.toExt (-y.firstMoment) y
  have hs : ∑ p ∈ ν.supp, h.logCard p * ((S p).off y.shiftByNegFirstMoment + (S p).b y.shiftByNegFirstMoment (ν.n p)) =
      ∑ p ∈ ν.supp, h.logCard p * ((S p).off y + (S p).b y (ν.n p)) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    have e := (S p).surjectiveIffValuation.natAbsEqMul 1 (-y.firstMoment) y (ν.n p)
    rw [one_smul, NNReal.coe_one, one_mul] at e
    have e' : (S p).b y.shiftByNegFirstMoment (ν.n p) = (S p).b y (ν.n p) := e
    rw [← (S p).unfoldMatrixIdentityEq y, e']
  simp only [ToExtValuationSubringSuppToExtData.DsImpl]
  rw [hFinrankIdentity, hs]

theorem suppIdentity_23 {S : ∀ p : valuationSubringInProof L, LamDenseIsDenseLamData h c p} (ν : ToExtValuationSubringSuppToExtData S) (y : h.W.M.F) :
    ν.DsImpl y = HsImpl S ν.supp y - ∑ p ∈ ν.supp, h.logCard p * (S p).b y (ν.n p) := by
  simp only [ToExtValuationSubringSuppToExtData.DsImpl, HsImpl, mul_add, Finset.sum_add_distrib]
  ring

open Classical in
theorem sumIdentity_727 {S : ∀ p : valuationSubringInProof L, LamDenseIsDenseLamData h c p} (ν hPadicAlgCl_20 : ToExtValuationSubringSuppToExtData S) {cn isAdicCompleteIdeal : Finset (valuationSubringInProof L)} (hd : Disjoint cn isAdicCompleteIdeal)
    (hQ : hPadicAlgCl_20.supp = cn ∪ isAdicCompleteIdeal) (hcqImpl : ∀ p ∈ isAdicCompleteIdeal, hPadicAlgCl_20.n p = ν.n p) (hcnImpl : ∀ p ∈ cn, hPadicAlgCl_20.n p = L2Point.o)
    (y : h.W.M.F) : hPadicAlgCl_20.DsImpl y = HsImpl S (cn ∪ isAdicCompleteIdeal) y - ∑ p ∈ isAdicCompleteIdeal, h.logCard p * (S p).b y (ν.n p) := by
  rw [suppIdentity_23 hPadicAlgCl_20 y, hQ, Finset.sum_union hd]
  have e1 : ∑ p ∈ cn, h.logCard p * (S p).b y (hPadicAlgCl_20.n p) = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [hcnImpl p hp, show (S p).b y L2Point.o = 0 from (S p).surjectiveIffValuation.valueEqZero_16 y, mul_zero]
  have e2 : ∑ p ∈ isAdicCompleteIdeal, h.logCard p * (S p).b y (hPadicAlgCl_20.n p) = ∑ p ∈ isAdicCompleteIdeal, h.logCard p * (S p).b y (ν.n p) :=
    Finset.sum_congr rfl fun p hp => by rw [hcqImpl p hp]
  rw [e1, e2, zero_add]

theorem aevalIdentityBound_22 (S : ∀ p : valuationSubringInProof L, LamDenseIsDenseLamData h c p) (s : Finset (valuationSubringInProof L)) {y : h.W.M.F} {R B δ₀ : ℝ}
    (hy : h.IsRat y R B) (hp : radius (polynomialIff y) ≤ δ₀) : HsImpl S s y ≤ B + δ₀ * aevalIdentity_4 S s := by
  have key : ∀ p ∈ s, -(h.logCard p * (S p).off y) ≤ h.logCard p * (δ₀ * (S p).len) := by
    intro p _
    have e := (S p).placeCondition_4 y hy.mean
    have e2 : radius (polynomialIff y) * (S p).len ≤ δ₀ * (S p).len := mul_le_mul_of_nonneg_right hp (S p).expNonneg
    have e3Impl : -(S p).off y ≤ δ₀ * (S p).len := by linarith
    calc -(h.logCard p * (S p).off y) = h.logCard p * (-(S p).off y) := by ring
      _ ≤ h.logCard p * (δ₀ * (S p).len) := mul_le_mul_of_nonneg_left e3Impl (valueNonneg_26 h p)
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_neg_distrib] at hsum
  have ht : δ₀ * aevalIdentity_4 S s = ∑ p ∈ s, h.logCard p * (δ₀ * (S p).len) := by
    unfold aevalIdentity_4
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  unfold HsImpl
  linarith [hy.ht]

theorem logBound_494 {R R' δ₀ A : ℝ} (hR : 1 ≤ R) (hδ₀ : 0 < δ₀) (memComplSingletonIff : 20 * δ₀ ≤ 1) (hA : 1 ≤ A) (hR1 : 1 ≤ R')
    (hR' : R' ≤ 3 * R) :
    R' * Real.log (2 * R' / (δ₀ / A)) ≤ 6 * (R * Real.log (R * A / δ₀) ^ 2) := by
  have hRA : 1 ≤ R * A := by nlinarith
  have hX : 20 ≤ R * A / δ₀ := by
    rw [le_div_iff₀ hδ₀]
    nlinarith
  have hXPos : 0 < R * A / δ₀ := by linarith
  have e : 2 * R' / (δ₀ / A) = 2 * R' * A / δ₀ := by
    field_simp
  have h1 : 2 * R' / (δ₀ / A) ≤ 6 * (R * A / δ₀) := by
    rw [e, mul_div_assoc']
    exact div_le_div_of_nonneg_right (by nlinarith) hδ₀.le
  have hgeImpl : 1 ≤ 2 * R' / (δ₀ / A) := by
    rw [e, le_div_iff₀ hδ₀]
    nlinarith
  have hpos : 0 < 2 * R' / (δ₀ / A) := by linarith
  have logInProof_152 : Real.log (2 * R' / (δ₀ / A)) ≤ Real.log 6 + Real.log (R * A / δ₀) := by
    rw [← Real.log_mul (by norm_num) hXPos.ne']
    exact Real.log_le_log hpos h1
  have hLogLePow_17 : Real.log 6 ≤ Real.log (R * A / δ₀) := Real.log_le_log (by norm_num) (by linarith)
  have hLogEqLogLeLog : 1 ≤ Real.log (R * A / δ₀) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (R * A / δ₀) := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hLogNonneg : 0 ≤ Real.log (2 * R' / (δ₀ / A)) := Real.log_nonneg hgeImpl
  calc R' * Real.log (2 * R' / (δ₀ / A)) ≤ (3 * R) * (2 * Real.log (R * A / δ₀)) :=
        mul_le_mul hR' (by linarith) hLogNonneg (by linarith)
    _ = 6 * (R * Real.log (R * A / δ₀)) := by ring
    _ ≤ 6 * (R * Real.log (R * A / δ₀) ^ 2) := by
        have hq : Real.log (R * A / δ₀) ≤ Real.log (R * A / δ₀) ^ 2 := by nlinarith
        have := mul_le_mul_of_nonneg_left hq (by linarith : (0 : ℝ) ≤ R)
        linarith

theorem logBound_502 {R R₂ δ₀ Θ W : ℝ} (hR : 1 ≤ R) (hδ₀ : 0 < δ₀) (memComplSingletonIff : 20 * δ₀ ≤ 1) (hΘ : 0 ≤ Θ)
    (hW : 0 ≤ W) (hR1 : 1 ≤ R₂) (hR₂ : R₂ ≤ 6 * R) :
    R₂ * Real.log (2 * R₂ * (1 + Θ)) ^ 2 ≤ 6 * (R * Real.log (R * (1 + Θ + W) / δ₀) ^ 2) := by
  have hpos : 0 < 2 * R₂ * (1 + Θ) := by positivity
  have hle : 2 * R₂ * (1 + Θ) ≤ R * (1 + Θ + W) / δ₀ := by
    rw [le_div_iff₀ hδ₀]
    calc 2 * R₂ * (1 + Θ) * δ₀ = R₂ * ((1 + Θ) * (2 * δ₀)) := by ring
      _ ≤ (6 * R) * ((1 + Θ) * (2 * δ₀)) := mul_le_mul_of_nonneg_right hR₂ (by positivity)
      _ = R * (1 + Θ) * (12 * δ₀) := by ring
      _ ≤ R * (1 + Θ) * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ R * (1 + Θ + W) := by nlinarith
  have hLogNonneg : 0 ≤ Real.log (2 * R₂ * (1 + Θ)) := Real.log_nonneg (by nlinarith)
  have hLogEqBy_5 : Real.log (2 * R₂ * (1 + Θ)) ≤ Real.log (R * (1 + Θ + W) / δ₀) := Real.log_le_log hpos hle
  have hsq : Real.log (2 * R₂ * (1 + Θ)) ^ 2 ≤ Real.log (R * (1 + Θ + W) / δ₀) ^ 2 := by nlinarith
  calc R₂ * Real.log (2 * R₂ * (1 + Θ)) ^ 2 ≤ (6 * R) * Real.log (R * (1 + Θ + W) / δ₀) ^ 2 :=
        mul_le_mul hR₂ hsq (sq_nonneg _) (by linarith)
    _ = 6 * (R * Real.log (R * (1 + Θ + W) / δ₀) ^ 2) := by ring

end AmSumUnionTheory

open Classical in
theorem LamDenseIsDenseLamData.valuePos_84 : ∃ C : ℝ, 0 < C ∧ ∀ (h : SubmoduleMaskElimMaskData L) (algebraMapInProof : ℝ) (m0 : ℕ), ModelCondition h algebraMapInProof m0 →
    ∀ (c : ExtSpecSubgroupEquivToExtData h.toExt) (S : ∀ p : valuationSubringInProof L, LamDenseIsDenseLamData h c p) (ν hPadicAlgCl_20 : ToExtValuationSubringSuppToExtData S) (cn isAdicCompleteIdeal : Finset (valuationSubringInProof L)),
    Disjoint cn isAdicCompleteIdeal → ν.supp = cn ∪ isAdicCompleteIdeal → hPadicAlgCl_20.supp = cn ∪ isAdicCompleteIdeal → (∀ p ∈ isAdicCompleteIdeal, hPadicAlgCl_20.n p = ν.n p) →
    (∀ p ∈ cn, hPadicAlgCl_20.n p = L2Point.o) →
    ∀ (yp submoduleSubfield_4 y₂ : h.W.M.F) (R B₁ B₂ B₃ δ₀ W : ℝ), 1 ≤ R → h.IsRat yp R B₁ → h.IsRat submoduleSubfield_4 R B₂ →
    h.IsRat y₂ R B₃ → radius (polynomialIff yp) ≤ δ₀ → radius (polynomialIff submoduleSubfield_4) ≤ δ₀ → radius (polynomialIff y₂) ≤ δ₀ → 0 < δ₀ →
    20 * δ₀ * (1 + aevalIdentity_4 S (cn ∪ isAdicCompleteIdeal)) ≤ 1 → 0 ≤ W →
    ∑ p ∈ cn ∪ isAdicCompleteIdeal, h.logCard p * dist (ν.n p) L2Point.o ≤ W →
    ∃ p₁ p₂ : h.W.M.F, p₁.firstMoment = 0 ∧ p₂.firstMoment = 0 ∧
      dist p₁ (yp ⊞₂ submoduleSubfield_4) ≤ 8 * (δ₀ / (1 + aevalIdentity_4 S (cn ∪ isAdicCompleteIdeal) + W)) ∧
      dist p₂ (p₁ ⊞₂ y₂) ≤ 8 * (δ₀ / (1 + aevalIdentity_4 S (cn ∪ isAdicCompleteIdeal) + W)) ∧
      ν.DsImpl p₁ ≤ B₁ + B₂ - ∑ p ∈ cn ∪ isAdicCompleteIdeal, h.logCard p * ((S p).b yp (ν.n p) + (S p).b submoduleSubfield_4 (ν.n p)) +
          (C * algebraMapInProof * R * Real.log (R * (1 + aevalIdentity_4 S (cn ∪ isAdicCompleteIdeal) + W) / δ₀) ^ 2 + 10) ∧
      hPadicAlgCl_20.DsImpl p₁ = ν.DsImpl p₁ + ∑ p ∈ cn, h.logCard p * (S p).b p₁ (ν.n p) ∧
      -(C * algebraMapInProof * R * Real.log (R * (1 + aevalIdentity_4 S (cn ∪ isAdicCompleteIdeal) + W) / δ₀) ^ 2 + 10) ≤
        hPadicAlgCl_20.DsImpl p₁ + B₃ - ∑ p ∈ isAdicCompleteIdeal, h.logCard p * (S p).b y₂ (ν.n p) +
          ∑ p ∈ isAdicCompleteIdeal, h.logCard p * (S p).b p₂ (ν.n p) := by
  obtain ⟨submoduleExt, hCF, hRangeFilterMembership⟩ := LamDenseIsDenseLamData.aevalIdentityLeAlgebraMap (L := L)
  refine ⟨6 * submoduleExt + 12, by positivity, ?_⟩
  intro h algebraMapInProof m0 hL c S ν hPadicAlgCl_20 cn isAdicCompleteIdeal hdisj zMod_271 hSMemQ hcqImpl hcnImpl yp submoduleSubfield_4 y₂ R B₁ B₂ B₃ δ₀ W hR hyp hyA hy₂ hpp hCoeffMemComap hp2
    hδ₀ finsuppSingle_53 hW hUnivIdentity_5
  have hm := IntegralNonposBasicTheory.matrixIdentity_7 h.toExt
  have hAlgebraMapLeT : 0 ≤ algebraMapInProof := by linarith [hL.hundred]
  have hΘ : 0 ≤ aevalIdentity_4 S (cn ∪ isAdicCompleteIdeal) := AmSumUnionTheory.valueNonneg_50 S _
  obtain ⟨Θ, hFinitePlace_23⟩ : ∃ Θ, Θ = aevalIdentity_4 S (cn ∪ isAdicCompleteIdeal) := ⟨_, rfl⟩
  rw [← hFinitePlace_23] at finsuppSingle_53 hΘ ⊢
  have hA : 1 ≤ 1 + Θ + W := by linarith
  obtain ⟨δ, hAddIdentity_8⟩ : ∃ δ, δ = δ₀ / (1 + Θ + W) := ⟨_, rfl⟩
  rw [← hAddIdentity_8]
  have hValuationEqZeroLtIff : 0 < δ := by rw [hAddIdentity_8]; exact div_pos hδ₀ (by linarith)
  have hMulEqResidue : δ * (1 + Θ + W) = δ₀ := by rw [hAddIdentity_8]; exact div_mul_cancel₀ δ₀ (by linarith)
  have hPowEqLeSelfPow_2 : δ ≤ δ₀ := by rw [hAddIdentity_8]; exact div_le_self hδ₀.le hA
  have memComplSingletonIff : 20 * δ₀ ≤ 1 := by nlinarith
  have hMulIdentity_196 : δ₀ * Θ ≤ 1 / 20 := by nlinarith
  have h4 : ∀ x : ℝ, x ≤ W → 4 * δ * (Θ + x) ≤ 4 * δ₀ := by
    intro x hx
    nlinarith [mul_le_mul_of_nonneg_left hx hValuationEqZeroLtIff.le]
  have hℓ : 0 ≤ algebraMapInProof * (R * Real.log (R * (1 + Θ + W) / δ₀) ^ 2) := by positivity
  have hDecIdentity : 0 ≤ submoduleExt * (algebraMapInProof * (R * Real.log (R * (1 + Θ + W) / δ₀) ^ 2)) := by positivity
  obtain ⟨maxMatrix, relIntermediateField, elimInProof_8, -, ad, am, ap, matrixInProof_233⟩ := LamDenseIsDenseLamData.heightBound_19 S hyp hValuationEqZeroLtIff
  obtain ⟨yb, bindEqAlgebraMap, bM, -, valuationLePow, boundedDegreeRename_2, bp, derivOfComplex⟩ := LamDenseIsDenseLamData.heightBound_19 S hyA hValuationEqZeroLtIff
  have hBoxIdentity_11 := LamDenseIsDenseLamData.algebraMapBound_9 ν hL.box hValuationEqZeroLtIff (by linarith only [hR, hValuationEqZeroLtIff] : δ ≤ R + 2 * δ) relIntermediateField bindEqAlgebraMap elimInProof_8 bM
  have wLeCen : |(maxMatrix ⊞₂ yb).firstMoment| ≤ 4 * δ := by
    have am' := abs_le.1 am
    have hAbsLeIdentity_14 := abs_le.1 boundedDegreeRename_2
    rw [L2Filtration.addIdentity]
    exact abs_le.2 ⟨by linarith only [am'.1, hAbsLeIdentity_14.1], by linarith only [am'.2, hAbsLeIdentity_14.2]⟩
  have transLeZeroLeOne : dist (maxMatrix ⊞₂ yb).shiftByNegFirstMoment (maxMatrix ⊞₂ yb) = |(maxMatrix ⊞₂ yb).firstMoment| := TranscendentalAevalCondition.distIdentity_7 hm _
  have d1 : dist (maxMatrix ⊞₂ yb).shiftByNegFirstMoment (yp ⊞₂ submoduleSubfield_4) ≤ 8 * δ := by
    have t1 := dist_triangle (maxMatrix ⊞₂ yb).shiftByNegFirstMoment (maxMatrix ⊞₂ yb) (yp ⊞₂ submoduleSubfield_4)
    have t2 := distBound maxMatrix yb yp submoduleSubfield_4
    linarith only [t1, t2, transLeZeroLeOne, wLeCen, ad, valuationLePow]
  have hMaxMatrixIdentity_2 := AmSumUnionTheory.heightToExtEq ν (maxMatrix ⊞₂ yb)
  have hMatrixIdentity_220 := matrixInProof_233 ν
  have hAmInProof := derivOfComplex ν
  rw [zMod_271, ← hFinitePlace_23] at hMatrixIdentity_220 hAmInProof
  have hSuppIdentityIdentity_4 := AmSumUnionTheory.suppIdentity_23 ν yp
  have hSuppIdentityIdentity_2 := AmSumUnionTheory.suppIdentity_23 ν submoduleSubfield_4
  rw [zMod_271] at hSuppIdentityIdentity_4 hSuppIdentityIdentity_2
  have Hyp := AmSumUnionTheory.aevalIdentityBound_22 S (cn ∪ isAdicCompleteIdeal) hyp hpp
  have hUnionIdentity_11 := AmSumUnionTheory.aevalIdentityBound_22 S (cn ∪ isAdicCompleteIdeal) hyA hCoeffMemComap
  rw [← hFinitePlace_23] at Hyp hUnionIdentity_11
  have hsplit : ∑ p ∈ cn ∪ isAdicCompleteIdeal, h.logCard p * ((S p).b yp (ν.n p) + (S p).b submoduleSubfield_4 (ν.n p)) =
      ∑ p ∈ cn ∪ isAdicCompleteIdeal, h.logCard p * (S p).b yp (ν.n p) + ∑ p ∈ cn ∪ isAdicCompleteIdeal, h.logCard p * (S p).b submoduleSubfield_4 (ν.n p) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => mul_add _ _ _
  have hE1 := AmSumUnionTheory.logBound_494 (R' := R + 2 * δ) hR hδ₀ memComplSingletonIff hA (by linarith only [hR, hValuationEqZeroLtIff])
    (by linarith only [hR, hPowEqLeSelfPow_2, memComplSingletonIff])
  rw [← hAddIdentity_8] at hE1
  have hPowBoundEqZero := mul_le_mul_of_nonneg_left hE1 hAlgebraMapLeT
  have symNeZero_2 : ν.DsImpl (maxMatrix ⊞₂ yb).shiftByNegFirstMoment ≤ B₁ + B₂ -
      ∑ p ∈ cn ∪ isAdicCompleteIdeal, h.logCard p * ((S p).b yp (ν.n p) + (S p).b submoduleSubfield_4 (ν.n p)) +
        ((6 * submoduleExt + 12) * algebraMapInProof * R * Real.log (R * (1 + Θ + W) / δ₀) ^ 2 + 10) := by
    have t := h4 _ hUnivIdentity_5
    linarith only [hMaxMatrixIdentity_2, hBoxIdentity_11, hMatrixIdentity_220, hAmInProof, t, hSuppIdentityIdentity_4, hSuppIdentityIdentity_2, Hyp, hUnionIdentity_11, hsplit, hPowBoundEqZero, hMulIdentity_196, memComplSingletonIff, hℓ, hDecIdentity]
  have r1 : h.IsRat (maxMatrix ⊞₂ yb).shiftByNegFirstMoment (2 * R + 8 * δ) (h.heightImpl (maxMatrix ⊞₂ yb)) :=
    IntegralNonposBasicTheory.mono (IntegralNonposBasicTheory.isMaximalIffAlgebraMap (IntegralNonposBasicTheory.piFiniteIccLe h.toExt relIntermediateField bindEqAlgebraMap) (StepCondition.box ⟨elimInProof_8.2.1, elimInProof_8.2.2⟩ ⟨bM.2.1, bM.2.2⟩))
      (by linarith only [wLeCen]) le_rfl
  have r2 : h.IsRat y₂ (2 * R + 8 * δ) B₃ := IntegralNonposBasicTheory.mono hy₂ (by linarith only [hR, hValuationEqZeroLtIff]) le_rfl
  obtain ⟨q, hQMemF, mulLePow_21, -, fderivGt, idealSpan_2, qp, naturalInProof_52⟩ := LamDenseIsDenseLamData.heightBound_19 S r1 hValuationEqZeroLtIff
  obtain ⟨z, wittVector_4, wittVectorLow, -, cardIdentityEqZero, idealEqTop, zp, fderivEqZero_2⟩ := LamDenseIsDenseLamData.heightBound_19 S r2 hValuationEqZeroLtIff
  have hBoxIdentity_12 := LamDenseIsDenseLamData.algebraMapBound_9 hPadicAlgCl_20 hL.box hValuationEqZeroLtIff (by linarith only [hR, hValuationEqZeroLtIff] : δ ≤ 2 * R + 8 * δ + 2 * δ) hQMemF wittVector_4 mulLePow_21 wittVectorLow
  have hMulEqBy_133 : |(q ⊞₂ z).firstMoment| ≤ 4 * δ := by
    have canonicalHeightsIdentity := abs_le.1 idealSpan_2
    have mvPolynomialNeAeval_8 := abs_le.1 idealEqTop
    rw [L2Filtration.addIdentity]
    exact abs_le.2 ⟨by linarith only [canonicalHeightsIdentity.1, mvPolynomialNeAeval_8.1], by linarith only [canonicalHeightsIdentity.2, mvPolynomialNeAeval_8.2]⟩
  have transLeMatrix : dist (q ⊞₂ z).shiftByNegFirstMoment (q ⊞₂ z) = |(q ⊞₂ z).firstMoment| := TranscendentalAevalCondition.distIdentity_7 hm _
  have d2 : dist (q ⊞₂ z).shiftByNegFirstMoment ((maxMatrix ⊞₂ yb).shiftByNegFirstMoment ⊞₂ y₂) ≤ 8 * δ := by
    have t1 := dist_triangle (q ⊞₂ z).shiftByNegFirstMoment (q ⊞₂ z) ((maxMatrix ⊞₂ yb).shiftByNegFirstMoment ⊞₂ y₂)
    have t2 := distBound q z (maxMatrix ⊞₂ yb).shiftByNegFirstMoment y₂
    linarith only [t1, t2, transLeMatrix, hMulEqBy_133, fderivGt, cardIdentityEqZero]
  have addBound : h.IsRat (q ⊞₂ z).shiftByNegFirstMoment (4 * R + 24 * δ) (h.heightImpl (q ⊞₂ z)) :=
    IntegralNonposBasicTheory.mono (IntegralNonposBasicTheory.isMaximalIffAlgebraMap (IntegralNonposBasicTheory.piFiniteIccLe h.toExt hQMemF wittVector_4) (StepCondition.box ⟨mulLePow_21.2.1, mulLePow_21.2.2⟩ ⟨wittVectorLow.2.1, wittVectorLow.2.2⟩))
      (by linarith only [hMulEqBy_133]) le_rfl
  have hpr : radius (polynomialIff (q ⊞₂ z).shiftByNegFirstMoment) ≤ 19 * δ₀ := by
    have e1 := ShareDistSmulTheory.distBound_16 (q ⊞₂ z).shiftByNegFirstMoment (q ⊞₂ z)
    have e2 := SubmoduleMaskElimMaskData.polynomialIffBound_3 h q z
    have e3Impl := ShareDistSmulTheory.distBound_16 (maxMatrix ⊞₂ yb).shiftByNegFirstMoment (maxMatrix ⊞₂ yb)
    have e4 := SubmoduleMaskElimMaskData.polynomialIffBound_3 h maxMatrix yb
    linarith only [e1, e2, e3Impl, e4, transLeZeroLeOne, transLeMatrix, wLeCen, hMulEqBy_133, qp, zp, ap, bp, hpp, hCoeffMemComap, hp2, hPowEqLeSelfPow_2]
  have hfl : radius (polynomialIff (q ⊞₂ z).shiftByNegFirstMoment) * (1 + aevalIdentity_4 S (cn ∪ isAdicCompleteIdeal)) ≤ 1 := by
    rw [← hFinitePlace_23]
    have t := mul_le_mul_of_nonneg_right hpr (by linarith only [hΘ] : (0 : ℝ) ≤ 1 + Θ)
    linarith only [t, finsuppSingle_53]
  have fl := (hRangeFilterMembership h algebraMapInProof m0 hL c S (cn ∪ isAdicCompleteIdeal) (q ⊞₂ z).shiftByNegFirstMoment (4 * R + 24 * δ) _ addBound (by linarith only [hR, hValuationEqZeroLtIff]) hfl).1
  rw [← hFinitePlace_23] at fl
  have hF := AmSumUnionTheory.logBound_502 (R₂ := 4 * R + 24 * δ) (W := W) hR hδ₀ memComplSingletonIff hΘ hW
    (by linarith only [hR, hValuationEqZeroLtIff]) (by linarith only [hR, hPowEqLeSelfPow_2, memComplSingletonIff])
  have hF' := mul_le_mul_of_nonneg_left hF (by positivity : (0 : ℝ) ≤ submoduleExt * algebraMapInProof)
  have hE2Impl := AmSumUnionTheory.logBound_494 (R' := 2 * R + 8 * δ + 2 * δ) hR hδ₀ memComplSingletonIff hA
    (by linarith only [hR, hValuationEqZeroLtIff]) (by linarith only [hR, hPowEqLeSelfPow_2, memComplSingletonIff])
  rw [← hAddIdentity_8] at hE2Impl
  have powBoundInProof_1964 := mul_le_mul_of_nonneg_left hE2Impl hAlgebraMapLeT
  have hWLePow : ∑ p ∈ cn ∪ isAdicCompleteIdeal, h.logCard p * dist (hPadicAlgCl_20.n p) L2Point.o ≤ W := by
    refine le_trans (Finset.sum_le_sum fun p hp => ?_) hUnivIdentity_5
    rcases Finset.mem_union.1 hp with hp | hp
    · rw [hcnImpl p hp, dist_self, mul_zero]
      exact mul_nonneg (AmSumUnionTheory.valueNonneg_26 h p) dist_nonneg
    · rw [hcqImpl p hp]
  have hAmInProof_3 := naturalInProof_52 hPadicAlgCl_20
  have hAmInProof_2 := fderivEqZero_2 hPadicAlgCl_20
  rw [hSMemQ, ← hFinitePlace_23] at hAmInProof_3 hAmInProof_2
  have hAmInProof_4 := AmSumUnionTheory.heightToExtEq hPadicAlgCl_20 (q ⊞₂ z)
  have RowMatrixCondition := AmSumUnionTheory.sumIdentity_727 ν hPadicAlgCl_20 hdisj hSMemQ hcqImpl hcnImpl (q ⊞₂ z).shiftByNegFirstMoment
  have hSumIdentityIdentity_7 := AmSumUnionTheory.sumIdentity_727 ν hPadicAlgCl_20 hdisj hSMemQ hcqImpl hcnImpl y₂
  have hUnionIdentity_12 := AmSumUnionTheory.aevalIdentityBound_22 S (cn ∪ isAdicCompleteIdeal) hy₂ hp2
  rw [← hFinitePlace_23] at hUnionIdentity_12
  have AevalIdentityArithmeticAction := AmSumUnionTheory.sumIdentity_727 ν hPadicAlgCl_20 hdisj hSMemQ hcqImpl hcnImpl (maxMatrix ⊞₂ yb).shiftByNegFirstMoment
  have hSuppIdentityIdentity_3 := AmSumUnionTheory.suppIdentity_23 ν (maxMatrix ⊞₂ yb).shiftByNegFirstMoment
  rw [zMod_271, Finset.sum_union hdisj] at hSuppIdentityIdentity_3
  refine ⟨(maxMatrix ⊞₂ yb).shiftByNegFirstMoment, (q ⊞₂ z).shiftByNegFirstMoment, L2Filtration.valueEqZero_13 hm _, L2Filtration.valueEqZero_13 hm _, d1, d2, symNeZero_2, ?_, ?_⟩
  · rw [AevalIdentityArithmeticAction, hSuppIdentityIdentity_3]
    ring
  · have t := h4 _ hWLePow
    linarith only [fl, hF', RowMatrixCondition, hAmInProof_4, hBoxIdentity_12, hAmInProof_3, hAmInProof_2, t, hSumIdentityIdentity_7, hUnionIdentity_12, powBoundInProof_1964, hℓ, hDecIdentity, hMulIdentity_196, memComplSingletonIff]

end ArtinLSeries
