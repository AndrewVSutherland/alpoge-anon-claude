import P.FunctionFieldValuations.GaussValuationExtensions.ContractDataAtlasLocContractData

noncomputable section
namespace Arithmetic.FunctionFieldValuations.BivariateRatTheory
open AlgebraicFunctionFields.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

class RealDepData {K : Type} [Field K] (W : ValuationSubring K) : Prop where
  h : AdjoinIdentityContractData
  rat : ∀ q : ℚ, (q : K) ∈ W
  alg : IsAlgClosed (ResidueField W)
  char : CharZero (ResidueField W)

attribute [instance] RealDepData.alg RealDepData.char

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [submoduleInProof_4 K L]
  {W : ValuationSubring K}

theorem basicInProof (L : Type) [Field L] [Algebra K L] [submoduleInProof_4 K L] (h : AdjoinIdentityContractData) (r : ∀ q : ℚ, (q : K) ∈ W) : RealDepData W :=
  ⟨h, r, (h.basic K L W r).1, (h.basic K L W r).2.1⟩

theorem valuationIffComap {U : ValuationSubring L} {x : L} : U.valuation x ≤ 1 ↔ x ∈ U := U.valuation_le_one_iff x

theorem algebraMapMemSubring_2 {R : Subring K} {f : L} {a : K} (h : a ∈ R) : algebraMap K L a ∈ subringInProof_23 R f :=
  isIntegral_algebraMap (x := (⟨_, algebraMapMemGen h⟩ : gen R {f}))

theorem subringMembership_8 {R : Subring K} {f : L} : f ∈ subringInProof_23 R f :=
  isIntegral_algebraMap (x := (⟨_, genMembership rfl⟩ : gen R {f}))

theorem valuationIff_19 {U : ValuationSubring L} (h : HermiteCondition W U) {a : K} :
    U.valuation (algebraMap K L a) < 1 ↔ W.valuation a < 1 := by
  rcases eq_or_ne a 0 with rfl | a0
  · simp
  have := h a⁻¹
  rw [← valuationIffComap, ← W.valuation_le_one_iff, map_inv₀, map_inv₀, map_inv₀, inv_le_one₀ (by simpa [zero_lt_iff]),
    inv_le_one₀ (by simpa [zero_lt_iff])] at this
  rw [← not_le, ← not_le, this]

variable [H : RealDepData W] {f x y : L} {U U' : ValuationSubring L} {b b' : AnalyticOnNhdSubfieldCondition L W} {V : OrderEmbOfFinCondition L W}

instance (V : OrderEmbOfFinCondition L W) : submoduleInProof_4 (ResidueField W) V.AlgebraicClosureMvPolynomialCarrier := ((H.h.basic K L W H.rat).2.2.1 V).1

theorem transcendentalResidueField (h : MatrixAlgCondition K V.V x) : Transcendental (ResidueField W) (V.polynomialIdentity x) :=
  (((H.h.basic K L W H.rat).2.2.1 V).2.2.1 x).1 h

theorem basicRat (b : AnalyticOnNhdSubfieldCondition L W) : HermiteCondition W b.ring := ((H.h.basic K L W H.rat).2.2.2.1 b).1

theorem notBasicRat (b : AnalyticOnNhdSubfieldCondition L W) (x : L) : ¬ MatrixAlgCondition K b.ring x := (((H.h.basic K L W H.rat).2.2.2.1 b).2 x).1

theorem isIntegralIff_3 : x ∈ b.ring ↔ x ∈ b.1.V ∧ b.2.1 (b.1.polynomialIdentity x) ≤ 1 := (((H.h.basic K L W H.rat).2.2.2.1 b).2 x).2.1

theorem valuationIffPolynomialIdentity : b.ring.valuation x < 1 ↔ x ∈ b.1.V ∧ b.2.1 (b.1.polynomialIdentity x) < 1 :=
  (((H.h.basic K L W H.rat).2.2.2.1 b).2 x).2.2

theorem valuationIffPolynomialIdentity_2 : b.ring.valuation x = 1 ↔ x ∈ b.1.V ∧ b.2.1 (b.1.polynomialIdentity x) = 1 := by
  rw [le_antisymm_iff, le_antisymm_iff, valuationIffComap, isIntegralIff_3, ← not_lt (a := b.ring.valuation x), valuationIffPolynomialIdentity,
    ← not_lt (a := b.2.1 _) (b := 1)]
  tauto

variable (W) in
theorem bijectiveKer_2 (Q : valuationSubringInProof K L) : HermiteCondition W (bijectiveKer W Q) := ((H.h.basic K L W H.rat).2.2.2.2 Q).1

variable (W) in
theorem notBijectiveKer (Q : valuationSubringInProof K L) (x : L) : ¬ MatrixAlgCondition K (bijectiveKer W Q) x := (((H.h.basic K L W H.rat).2.2.2.2 Q).2 x).1

theorem bijectiveKerIff {Q : valuationSubringInProof K L} : x ∈ bijectiveKer W Q ↔ Q.1 x ≤ 1 ∧ Q.ev x ∈ W :=
  (((H.h.basic K L W H.rat).2.2.2.2 Q).2 x).2.1

theorem bijectiveKerLtOne {Q : valuationSubringInProof K L} (h : Q.1 x < 1) : (bijectiveKer W Q).valuation x < 1 :=
  (((H.h.basic K L W H.rat).2.2.2.2 Q).2 x).2.2.2 ⟨h.le, by simp [(Q.valuationIff_7 h.le).2 h]⟩

variable (hf : Transcendental K f)
include hf

theorem closureRat : (isReducedCompleteOrthogonal W f).Finite := (H.h.closure K L W H.rat f hf).1

include H in
theorem xMemSub : x ∈ subringInProof_23 (⊤ : Subring K) f ↔ ∀ Q : valuationSubringInProof K L, Q.1 f ≤ 1 → Q.1 x ≤ 1 :=
  (H.h.closure K L W H.rat f hf).2.2.2.1 x

theorem valuationBound_12 : x ∈ subringInProof_23 W.toSubring f ↔ (∀ Q : valuationSubringInProof K L, Q.1 f ≤ 1 → Q.1 x ≤ 1) ∧ ∀ V ∈ isReducedCompleteOrthogonal W f, x ∈ V.V := by
  rw [← xMemSub (W := W) hf]; exact (H.h.closure K L W H.rat f hf).2.2.2.2.1 x

theorem cardLePow_5 (hV : V ∈ isReducedCompleteOrthogonal W f) (h : x ∈ subringInProof_23 W.toSubring f) : x ∈ V.V := ((valuationBound_12 hf).1 h).2 V hV

theorem detLogIffSubring (hU : HermiteCondition W U) (h : f ∈ U) :
    x ∈ detLog W f U ↔ ∃ s ∈ subringInProof_23 W.toSubring f, U.valuation s = 1 ∧ s * x ∈ subringInProof_23 W.toSubring f :=
  (H.h.contractInProof K L W H.rat f hf U hU).1 f (.inl rfl) h x

theorem subringLeDetLog (hU : HermiteCondition W U) (h : f ∈ U) : subringInProof_23 W.toSubring f ≤ detLog W f U := fun x hx =>
  (detLogIffSubring hf hU h).2 ⟨1, one_mem _, map_one _, by rwa [one_mul]⟩

theorem logHeightLeFinrank_4 (hU : HermiteCondition W U) (h : x ∈ detLog W f U) : x ∈ U := (H.h.contractInProof K L W H.rat f hf U hU).2.2.1 h

theorem detLogMembership (hU : HermiteCondition W U) (h : x ∈ detLog W f U) (h' : U.valuation x = 1) : x⁻¹ ∈ detLog W f U :=
  (H.h.contractInProof K L W H.rat f hf U hU).2.2.2.1 x h h'

theorem submoduleEqZ_2 (hU : HermiteCondition W U) : detLog W f⁻¹ U = detLog W f U := (H.h.contractInProof K L W H.rat f hf U hU).2.1

theorem valuationLtOne_23 (hU : HermiteCondition W U) (hU' : HermiteCondition W U') (e : detLog W f U = detLog W f U') (h : x ∈ detLog W f U)
    (h' : U.valuation x < 1) : U'.valuation x < 1 :=
  ((((H.h.contractInProof K L W H.rat f hf U hU).2.2.2.2.2.2.2.1 U' hU').1 e) x h).2 h'

theorem detLogEqUniv (hU : HermiteCondition W U) (hU' : HermiteCondition W U') (e : detLog W f U = detLog W f U') (h : x ∈ detLog W f U)
    (h' : U.valuation x = 1) : U'.valuation x = 1 :=
  (valuationIffComap.2 (logHeightLeFinrank_4 hf hU' (e ▸ h))).antisymm (not_lt.1 fun c => (valuationLtOne_23 hf hU' hU e.symm (e ▸ h) c).ne h')

theorem fMembership_11 (hU : HermiteCondition W U) (hU' : HermiteCondition W U') (e : detLog W f U = detLog W f U') (h : f ∈ U) : f ∈ U' :=
  logHeightLeFinrank_4 hf hU' (e ▸ subringLeDetLog hf hU h subringMembership_8)

theorem polynomialIdentityLeOne (h : f ∈ b.ring) (hx : x ∈ subringInProof_23 W.toSubring f) : b.2.1 (b.1.polynomialIdentity x) ≤ 1 :=
  (isIntegralIff_3.1 (logHeightLeFinrank_4 hf (basicRat b) (subringLeDetLog hf (basicRat b) h hx))).2

omit hf in
theorem polynomialIdentityIdentity_14 (h : x ∈ V.V) (a : W) :
    V.polynomialIdentity (x - algebraMap K L a) = V.polynomialIdentity x - algebraMap _ _ (residue W a) := by
  rw [V.redIdentity h ((V.above _).2 a.2), V.polynomialIdentityEqAlgebraMap]

omit hf in
theorem mvPolynomialEqAeval_7 (h : x ∈ b.ring) : ∃ a : W, b.ring.valuation (x - algebraMap K L a) < 1 := by
  obtain ⟨h1, h2⟩ := isIntegralIff_3.1 h
  obtain ⟨a, e⟩ := residue_surjective (b.2.ev (b.1.polynomialIdentity x))
  exact ⟨a, valuationIffPolynomialIdentity.2 ⟨sub_mem h1 ((b.1.above _).2 a.2), by rw [polynomialIdentityIdentity_14 h1, e]; exact b.2.specMapIdentity h2⟩⟩

theorem notIsUnitConstantCoeff (h : f ∈ b.ring) (e : b.detLog f = b'.detLog f) (hx : x ∈ b.detLog f) :
    b.2.ev (b.1.polynomialIdentity x) = b'.2.ev (b'.1.polynomialIdentity x) := by
  have m := logHeightLeFinrank_4 hf (basicRat b) hx
  have m' := logHeightLeFinrank_4 hf (basicRat b') (show x ∈ b'.detLog f from e ▸ hx)
  obtain ⟨a, ha⟩ := mvPolynomialEqAeval_7 m
  have ha' := valuationLtOne_23 hf (basicRat b) (basicRat b') e
    (sub_mem hx (subringLeDetLog hf (basicRat b) h (algebraMapMemSubring_2 a.2))) ha
  have h1 := (valuationIffPolynomialIdentity.1 ha).2
  have h2 := (valuationIffPolynomialIdentity.1 ha').2
  rw [polynomialIdentityIdentity_14 (isIntegralIff_3.1 m).1] at h1
  rw [polynomialIdentityIdentity_14 (isIntegralIff_3.1 m').1] at h2
  rw [b.2.optionEquivLeftEqAeval h1, b'.2.optionEquivLeftEqAeval h2]

theorem valuationLeOneIffMapDivMem (h : f ∈ b.ring) (e : b.detLog f = b'.detLog f) (hx : x ∈ subringInProof_23 W.toSubring f) (hy : y ∈ subringInProof_23 W.toSubring f)
    (hu : b.2.1 (b.1.polynomialIdentity y) = 1) : b.2.ev (b.1.polynomialIdentity x / b.1.polynomialIdentity y) = b'.2.ev (b'.1.polynomialIdentity x / b'.1.polynomialIdentity y) := by
  have x1 := subringLeDetLog hf (basicRat b) h hx
  have y1Impl := subringLeDetLog hf (basicRat b) h hy
  have u1 := valuationIffPolynomialIdentity_2.2 ⟨(isIntegralIff_3.1 (logHeightLeFinrank_4 hf (basicRat b) y1Impl)).1, hu⟩
  have primrecGtUnpair := (valuationIffPolynomialIdentity_2.1 (detLogEqUniv hf (basicRat b) (basicRat b') e y1Impl u1)).2
  rw [← b.1.redIdentity_3 (isIntegralIff_3.1 (logHeightLeFinrank_4 hf (basicRat b) x1)).1 (b.1.polynomialIdentityIffValuation_2.1 fun c => by simp [c] at hu),
    ← b'.1.redIdentity_3 (isIntegralIff_3.1 (logHeightLeFinrank_4 hf (basicRat b') (show x ∈ b'.detLog f from e ▸ x1))).1
      (b'.1.polynomialIdentityIffValuation_2.1 fun c => by simp [c] at primrecGtUnpair), div_eq_mul_inv]
  exact notIsUnitConstantCoeff hf h e (mul_mem x1 (detLogMembership hf (basicRat b) y1Impl u1))

theorem evalIff (x0 : x ≠ 0) (hx : ∀ Q : valuationSubringInProof K L, Q.1 f ≤ 1 → Q.1 x ≤ 1) : ∃ μ : K, μ ≠ 0 ∧
    (∃ V ∈ isReducedCompleteOrthogonal W f, V.V.valuation x = V.V.valuation (algebraMap K L μ)) ∧
      x / algebraMap K L μ ∈ subringInProof_23 W.toSubring f := by
  choose a ha using fun V : OrderEmbOfFinCondition L W => ((H.h.basic K L W H.rat).2.2.1 V).2.1 x
  have a0 (V) : a V ≠ 0 := fun c => x0 (by simpa [c] using ha V)
  obtain ⟨V₀, h₀, hm⟩ := Set.exists_max_image _ (fun V => W.valuation (a V)) (closureRat (W := W) hf)
    (H.h.closure K L W H.rat f hf).2.1
  refine ⟨a V₀, a0 _, ⟨V₀, h₀, ha _⟩, (valuationBound_12 hf).2 ⟨fun Q hQ => ?_, fun V hV => ?_⟩⟩
  · rw [map_div₀, Q.2.2 _ (a0 _), div_one]; exact hx Q hQ
  · rw [← valuationIffComap, map_div₀, ha, ← map_div₀, ← map_div₀, valuationIffComap, V.above, ← W.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (hm V hV) zero_le

theorem valuationEqAlgebraMap_2 (hx : x ∈ subringInProof_23 W.toSubring f) (h : ∀ V ∈ isReducedCompleteOrthogonal W f, V.polynomialIdentity x = 0) :
    ∃ μ : W, W.valuation (μ : K) < 1 ∧ ∃ r ∈ subringInProof_23 W.toSubring f, x = algebraMap K L μ * r := by
  rcases eq_or_ne x 0 with rfl | x0
  · exact ⟨0, by simp, 0, zero_mem _, by simp⟩
  obtain ⟨μ, valueNeZero_2, ⟨V, hV, e⟩, m⟩ := evalIff (W := W) hf x0 ((valuationBound_12 hf).1 hx).1
  have := (valuationIff_19 V.above).1 (e ▸ (V.aevalAevalEqZero (cardLePow_5 hf hV hx)).1 (h V hV))
  exact ⟨⟨μ, (W.valuation_le_one_iff _).1 this.le⟩, this, _, m, (mul_div_cancel₀ _ (by simpa)).symm⟩

end Arithmetic.FunctionFieldValuations.BivariateRatTheory
