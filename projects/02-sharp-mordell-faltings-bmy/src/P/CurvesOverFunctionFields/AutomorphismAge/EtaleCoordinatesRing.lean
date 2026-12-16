import P.CurvesOverFunctionFields.PlacesAndReductionData.ParRed
import P.CurvesOverFunctionFields.AdelicNormedSpaces.ValuationIdentityIdentity
import P.CurvesOverFunctionFields.AdelicNormedSpaces.DropFinBasis

noncomputable section

namespace Arithmetic.FunctionFieldCurves

open Module
open scoped NNReal Classical

set_option linter.unusedSectionVars false

theorem powEqMul_6 (a : ℝ≥0) (n : ℤ) : logLeNatAbs (a ^ n) = n * logLeNatAbs a := by
  unfold logLeNatAbs
  rw [NNReal.coe_zpow, Real.log_zpow]
  ring

theorem iffUnfoldNegLeNegIff {a a' : ℝ≥0} (ha : a ≠ 0) (ha' : a' ≠ 0) : logLeNatAbs a ≤ logLeNatAbs a' ↔ a' ≤ a := by
  unfold logLeNatAbs
  rw [neg_le_neg_iff, Real.log_le_log_iff (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha'))
    (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha))]
  exact NNReal.coe_le_coe

theorem iffUnfoldNegPos {a : ℝ≥0} (ha : a ≠ 0) : 0 < logLeNatAbs a ↔ a < 1 := by
  unfold logLeNatAbs
  rw [neg_pos, Real.log_neg_iff (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha))]
  exact NNReal.coe_lt_one

theorem aDistinct_4 {a : ℝ≥0} (h : logLeNatAbs a = 1) : a ≠ 0 ∧ a < 1 := by
  have ha : a ≠ 0 := by
    rintro rfl
    simp [logLeNatAbs] at h
  exact ⟨ha, (iffUnfoldNegPos ha).mp (by rw [h]; exact one_pos)⟩

section ValuationRedRedData

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
variable {b : Valuation Ω ℝ≥0} {S : FintFieldAlgRedData L} {M : ValuationRedRedData F S}

namespace ValuationAlgebraMapInjRedData
variable (h : ValuationAlgebraMapInjRedData b M)
include h

theorem redEqZero (i : S.ι) : M.red i 0 = 0 :=
  (h.polynomialIdentityEqZero i 0 (by simp)).mpr (by simp)

theorem redEqOne (i : S.ι) : M.red i 1 = 1 := by
  simpa using h.polynomialIdentityEqAlgebraMap i 1

theorem redIdentity_7 {i : S.ι} {f : F} (hf : M.v i f ≤ 1) : M.red i (-f) = -M.red i f := by
  have h1 := h.polynomialIdentityIdentity_2 i f (-f) hf (by rwa [Valuation.map_neg])
  rw [add_neg_cancel, h.redEqZero i] at h1
  exact (neg_eq_of_add_eq_zero_right h1.symm).symm

theorem redIdentity {i : S.ι} {f f' : F} (hf : M.v i f ≤ 1) (hf' : M.v i f' ≤ 1) :
    M.red i (f - f') = M.red i f - M.red i f' := by
  rw [sub_eq_add_neg, h.polynomialIdentityIdentity_2 i f (-f') hf (by rwa [Valuation.map_neg]), h.redIdentity_7 hf', sub_eq_add_neg]

theorem subLeOne {i : S.ι} {f f' : F} (hf : M.v i f ≤ 1) (hf' : M.v i f' ≤ 1) : M.v i (f - f') ≤ 1 :=
  le_trans (Valuation.map_sub _ _ _) (max_le hf hf')

theorem addLeOne {i : S.ι} {f f' : F} (hf : M.v i f ≤ 1) (hf' : M.v i f' ≤ 1) : M.v i (f + f') ≤ 1 :=
  le_trans (Valuation.map_add _ _ _) (max_le hf hf')

theorem mulLeOne {i : S.ι} {f f' : F} (hf : M.v i f ≤ 1) (hf' : M.v i f' ≤ 1) : M.v i (f * f') ≤ 1 := by
  rw [Valuation.map_mul]
  exact mul_le_one' hf hf'

theorem redIdentity_4 {i : S.ι} {f : F} (hf : M.v i f ≤ 1) (n : ℕ) : M.red i (f ^ n) = M.red i f ^ n := by
  induction n with
  | zero => simpa using h.redEqOne i
  | succ n ih =>
    rw [pow_succ, h.polynomialIdentityIdentity i _ _ (by rw [Valuation.map_pow]; exact pow_le_one₀ (by simp) hf) hf, ih, pow_succ]

theorem polynomialIdentityEqIsLocalRing {i : S.ι} {ι : Type} (s : Finset ι) (g : ι → F) (hg : ∀ j ∈ s, M.v i (g j) ≤ 1) :
    M.red i (∑ j ∈ s, g j) = ∑ j ∈ s, M.red i (g j) ∧ M.v i (∑ j ∈ s, g j) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using h.redEqZero i, by simp⟩
  | insert a s ha ih =>
    have ih' := ih fun j hj => hg j (Finset.mem_insert_of_mem hj)
    have hga := hg a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, h.polynomialIdentityIdentity_2 i _ _ hga ih'.2, ih'.1]
    exact ⟨rfl, h.addLeOne hga ih'.2⟩

theorem redIdentity_10 {i : S.ι} {ι : Type} (s : Finset ι) (g : ι → F) (hg : ∀ j ∈ s, M.v i (g j) ≤ 1) :
    M.red i (∏ j ∈ s, g j) = ∏ j ∈ s, M.red i (g j) ∧ M.v i (∏ j ∈ s, g j) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using h.redEqOne i, by simp⟩
  | insert a s ha ih =>
    have ih' := ih fun j hj => hg j (Finset.mem_insert_of_mem hj)
    have hga := hg a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, h.polynomialIdentityIdentity i _ _ hga ih'.2, ih'.1]
    exact ⟨rfl, h.mulLeOne hga ih'.2⟩

theorem redIff {i : S.ι} {f : F} (hf : M.v i f ≤ 1) : M.v i f = 1 ↔ M.red i f ≠ 0 := by
  rw [Ne, h.polynomialIdentityEqZero i f hf, not_lt]
  exact ⟨fun e => e.ge, fun e => le_antisymm hf e⟩

theorem redIdentity_2 {i : S.ι} {f : F} (hf : M.v i f = 1) : M.red i f⁻¹ = (M.red i f)⁻¹ := by
  have rEqZero : f ≠ 0 := by
    rintro rfl
    simp at hf
  have hi : M.v i f⁻¹ = 1 := by rw [map_inv₀, hf, inv_one]
  have h1 := h.polynomialIdentityIdentity i f f⁻¹ hf.le hi.le
  rw [mul_inv_cancel₀ rEqZero, h.redEqOne i] at h1
  exact (eq_inv_of_mul_eq_one_right h1.symm)

theorem redIdentity_3 {i : S.ι} {f g : F} (hf : M.v i f ≤ 1) (hg : M.v i g = 1) :
    M.red i (f / g) = M.red i f / M.red i g := by
  have hi : M.v i g⁻¹ = 1 := by rw [map_inv₀, hg, inv_one]
  rw [div_eq_mul_inv, h.polynomialIdentityIdentity i _ _ hf hi.le, h.redIdentity_2 hg, div_eq_mul_inv]

theorem redIdentity_6 {i : S.ι} {f : F} (hf : M.v i f = 1) (n : ℤ) : M.red i (f ^ n) = M.red i f ^ n := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, zpow_natCast, h.redIdentity_4 hf.le]
  · have hm : M.v i (f ^ m) = 1 := by rw [Valuation.map_pow, hf, one_pow]
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, h.redIdentity_2 hm, h.redIdentity_4 hf.le]

theorem polynomialIdentityIffCoeff {i : S.ι} {f f' : F} (hf : M.v i f ≤ 1) (hf' : M.v i f' ≤ 1) :
    M.red i f = M.red i f' ↔ M.v i (f - f') < 1 := by
  rw [← sub_eq_zero, ← h.redIdentity hf hf']
  exact h.polynomialIdentityEqZero i _ (h.subLeOne hf hf')

theorem mulIdentity_27 (i : S.ι) (c : Ω) (f : F) : M.v i (c • f) = b c * M.v i f := by
  rw [Algebra.smul_def, Valuation.map_mul, h.ext]

theorem redEqAlgebraMap_2 {i : S.ι} {c : L} (hc : b (algebraMap L Ω c) ≤ 1) {f : F} (hf : M.v i f ≤ 1) :
    M.red i (algebraMap L Ω c • f) = algebraMap L (S.K i) c * M.red i f := by
  rw [Algebra.smul_def, h.polynomialIdentityIdentity i _ _ (by rw [h.ext]; exact hc) hf, h.polynomialIdentityEqAlgebraMap]

theorem redEqAlgebraMap {i : S.ι} {c : Ω} {c0 : L} (hc0 : b (algebraMap L Ω c0) ≤ 1)
    (hc : b (c - algebraMap L Ω c0) < 1) : M.red i (algebraMap Ω F c) = algebraMap L (S.K i) c0 := by
  rw [← h.polynomialIdentityEqAlgebraMap i c0]
  have h0 : M.v i (algebraMap Ω F (algebraMap L Ω c0)) ≤ 1 := by rw [h.ext]; exact hc0
  have h1 : M.v i (algebraMap Ω F c) ≤ 1 := by
    rw [h.ext]
    calc b c = b ((c - algebraMap L Ω c0) + algebraMap L Ω c0) := by rw [sub_add_cancel]
      _ ≤ max (b (c - algebraMap L Ω c0)) (b (algebraMap L Ω c0)) := Valuation.map_add _ _ _
      _ ≤ 1 := max_le hc.le hc0
  rw [h.polynomialIdentityIffCoeff h1 h0, ← map_sub, h.ext]
  exact hc

end ValuationAlgebraMapInjRedData

end ValuationRedRedData

section ValuationAlgebraicIndependent
variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem FieldPointAbsoluteValueStrictData.algebraMapEqOne (b : FieldPointAbsoluteValueStrictData L t) {a : L} (ha : a ≠ 0) : b.1 (algebraMap L Ω a) = 1 := b.2.1 a ha

theorem FieldPointAbsoluteValueStrictData.algebraMapLeOne_2 (b : FieldPointAbsoluteValueStrictData L t) (a : L) : b.1 (algebraMap L Ω a) ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  · exact (b.algebraMapEqOne ha).le

theorem FieldPointAbsoluteValueStrictData.oneStrictBound_7 (b : FieldPointAbsoluteValueStrictData L t) : ∃ c : Ω, c ≠ 0 ∧ b.1 c < 1 := by
  rcases b.2.2 with h | ⟨c, h⟩
  · have h' : logLeNatAbs (b.1 t⁻¹) = 1 := by rw [map_inv₀, logInvEq, h]; norm_num
    obtain ⟨h1, h2⟩ := aDistinct_4             h'
    exact ⟨t⁻¹, fun e => h1 (by rw [e,     map_zero]), h2⟩
  · obtain ⟨h1, h2⟩ := aDistinct_4 h
    exact ⟨_, fun e => h1 (by rw [e, map_zero]), h2⟩

theorem FieldPointAbsoluteValueStrictData.powLtR (b : FieldPointAbsoluteValueStrictData L t) {r : ℝ≥0} (hr : 0 < r) {c : Ω} (hc : b.1 c < 1) :
    ∃ N : ℕ, b.1 (c ^ N) < r := by
  obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one hr hc
  exact ⟨N, by rwa [map_pow]⟩

theorem ElimInrCondition.sIdentity_4 (hB : ElimInrCondition L t) (c : Ω) {k : ℕ} (hk : 0 < k) : ∃ ξ : Ω, ξ ^ k = c := by
  haveI := hB.closed
  exact IsAlgClosed.exists_pow_nat_eq c hk

theorem ElimInrCondition.infiniteInProof (hB : ElimInrCondition L t) : Infinite L := by
  haveI := hB.isAlgClosedInProof_2
  infer_instance

end ValuationAlgebraicIndependent

namespace FintFieldAlgRedData
variable {L : Type} [Field L] (S : FintFieldAlgRedData L)

theorem rangeBoundIffOnePoint {β : S.endInProof} : β ∈ S.rangeBound ↔ S.topInProof β ≠ β := by
  unfold rangeBound
  rw [Set.Finite.mem_toFinset]
  rfl

theorem rangeBoundIffTop {β : S.endInProof} : β ∉ S.rangeBound ↔ S.topInProof β = β := by
  rw [S.rangeBoundIffOnePoint, not_not]

theorem involutiveTop : Function.Involutive S.topInProof := S.hTopIdentity

theorem injectiveTop : Function.Injective S.topInProof := S.involutiveTop.injective

theorem bijectiveTop : Function.Bijective S.topInProof := S.involutiveTop.bijective

theorem topMemRangeBound {β : S.endInProof} : S.topInProof β ∈ S.rangeBound ↔ β ∈ S.rangeBound := by
  rw [S.rangeBoundIffOnePoint, S.rangeBoundIffOnePoint, S.hTopIdentity, ne_comm]

theorem placeNotMemRangeBound (hI : InfinitePlaceCondition) (i : S.ι) :
    {P : PlaceImpl L (S.K i) | (⟨i, P⟩ : S.endInProof) ∉ S.rangeBound}.Infinite := by
  haveI := hI L (S.K i)
  have hfin : {P : PlaceImpl L (S.K i) | (⟨i, P⟩ : S.endInProof) ∈ S.rangeBound}.Finite :=
    Set.Finite.preimage sigma_mk_injective.injOn S.rangeBound.finite_toSet
  have h2 := (Set.infinite_univ (α := PlaceImpl L (S.K i))).diff hfin
  convert h2 using 1
  ext P
  simp

end FintFieldAlgRedData

namespace EtaleCoordinates
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
variable {S : FintFieldAlgRedData L} (M : EtaleCoordinates Ω F S)

theorem overInProof (x : PlaceImpl Ω F) : M.Over x (M.sp x) := Or.inl rfl

theorem overIff {x : PlaceImpl Ω F} {β : S.endInProof} : M.Over x (S.topInProof β) ↔ M.Over x β := by
  unfold Over
  rw [S.hTopIdentity]
  exact Or.comm

theorem qIdentity_2 {x : PlaceImpl Ω F} {β γ : S.endInProof} (hβ : M.Over x β) (hγ : M.Over x γ) :
    γ = β ∨ γ = S.topInProof β := by
  rcases hβ with h1 | h1 <;> rcases hγ with h2 | h2
  · left
    rw [← h2, h1]
  · right
    calc γ = S.topInProof (S.topInProof γ) := (S.hTopIdentity γ).symm
      _ = S.topInProof β := by rw [← h2, h1]
  · right
    rw [← h2, h1]
  · left
    exact S.injectiveTop (h2.symm.trans h1)

theorem topIdentity_4 (β : S.endInProof) : M.idealMvPowerSeries (S.topInProof β) = M.idealMvPowerSeries β := by
  ext a
  simp only [idealMvPowerSeries, Set.mem_setOf_eq, M.overIff, S.hTopIdentity]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h3, h2⟩

variable [IrreducibleSubmoduleCondition Ω F]

def ring (hC : CardInjectiveSupportMonomialPrimes) (β : S.endInProof) : Subring F where
  carrier := M.idealMvPowerSeries β
  zero_mem' := ⟨fun x _ => x.inlInProof_5 0, by simp, by simp⟩
  one_mem' := ⟨fun x _ => by simpa using x.algebraMapInProof_4 hC.ratFunc (1 : Ω), by simp, by simp⟩
  add_mem' := fun {a a'} ha ha' => ⟨fun x hx => hC.addValuationWithTop Ω F x 0 a a' (ha.1 x hx) (ha'.1 x hx),
    le_trans (Valuation.map_add _ _ _) (max_le ha.2.1 ha'.2.1),
    le_trans (Valuation.map_add _ _ _) (max_le ha.2.2 ha'.2.2)⟩
  mul_mem' := fun {a a'} ha ha' => ⟨fun x hx => by simpa using x.algebraMapInProof_3 hC.unfoldVAdd (ha.1 x hx) (ha'.1 x hx),
    by rw [Valuation.map_mul]; exact mul_le_one' ha.2.1 ha'.2.1,
    by rw [Valuation.map_mul]; exact mul_le_one' ha.2.2 ha'.2.2⟩
  neg_mem' := fun {a} ha => ⟨fun x hx => x.unfoldMapNeg hC.unfoldVAdd (ha.1 x hx),
    by rw [Valuation.map_neg]; exact ha.2.1, by rw [Valuation.map_neg]; exact ha.2.2⟩

theorem etaleCoordinatesEq (hC : CardInjectiveSupportMonomialPrimes) (β : S.endInProof) : (M.ring hC β : Set F) = M.idealMvPowerSeries β := rfl

theorem isIntegralIff_3 (hC : CardInjectiveSupportMonomialPrimes) (β : S.endInProof) {a : F} : a ∈ M.ring hC β ↔ a ∈ M.idealMvPowerSeries β := Iff.rfl

theorem algebraMapMembership_3 (hC : CardInjectiveSupportMonomialPrimes) {b : Valuation Ω ℝ≥0} (h : ValuationAlgebraMapInjRedData b M.toValuationRedRedData) (β : S.endInProof) {c : Ω}
    (hc : b c ≤ 1) : algebraMap Ω F c ∈ M.idealMvPowerSeries β :=
  ⟨fun x _ => x.algebraMapInProof_4 hC.ratFunc c, by rw [h.ext]; exact hc, by rw [h.ext]; exact hc⟩

theorem powMembership_21 (hC : CardInjectiveSupportMonomialPrimes) (β : S.endInProof) {a : F} (ha : a ∈ M.idealMvPowerSeries β) (n : ℕ) : a ^ n ∈ M.idealMvPowerSeries β :=
  (M.ring hC β).pow_mem ha n

theorem sumMembership_73 (hC : CardInjectiveSupportMonomialPrimes) (β : S.endInProof) {ι : Type} (s : Finset ι) (g : ι → F)
    (hg : ∀ j ∈ s, g j ∈ M.idealMvPowerSeries β) : ∑ j ∈ s, g j ∈ M.idealMvPowerSeries β :=
  (M.ring hC β).sum_mem hg

theorem prodMembership_25 (hC : CardInjectiveSupportMonomialPrimes) (β : S.endInProof) {ι : Type} (s : Finset ι) (g : ι → F)
    (hg : ∀ j ∈ s, g j ∈ M.idealMvPowerSeries β) : ∏ j ∈ s, g j ∈ M.idealMvPowerSeries β :=
  (M.ring hC β).prod_mem hg

end EtaleCoordinates


section Values
variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] (P : PlaceImpl k F)

namespace PlaceImpl

theorem algebraMapInProof_11 (hC : CardInjectiveSupportMonomialPrimes) {a : F} (ha : P.oneLeFinrank 0 a) : P.oneLeFinrank 1 (a - algebraMap k F (P.val a)) :=
  P.algebraMapInProof_8 hC.ratFunc_2 ha

theorem valuationEqOne (hC : CardInjectiveSupportMonomialPrimes) : P.val (1 : F) = 1 := by
  simpa using P.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (1 : k)

theorem mapNegNegMemEq (hC : CardInjectiveSupportMonomialPrimes) {a : F} (ha : P.oneLeFinrank 0 a) : P.val (-a) = -P.val a := by
  apply P.aevalEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2
  have h : -a - algebraMap k F (-P.val a) = -(a - algebraMap k F (P.val a)) := by rw [map_neg]; ring
  rw [h]
  exact P.unfoldMapNeg hC.unfoldVAdd (P.algebraMapInProof_11 hC ha)

theorem valuationBound_11 (hC : CardInjectiveSupportMonomialPrimes) {a a' : F} (ha : P.oneLeFinrank 0 a) (ha' : P.oneLeFinrank 0 a') :
    P.val (a - a') = P.val a - P.val a' := by
  rw [sub_eq_add_neg, P.addNePadicValRat hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 ha (P.unfoldMapNeg hC.unfoldVAdd ha'),
    P.mapNegNegMemEq hC ha', sub_eq_add_neg]

theorem powMem (hC : CardInjectiveSupportMonomialPrimes) {a : F} (ha : P.oneLeFinrank 0 a) (n : ℕ) : P.oneLeFinrank 0 (a ^ n) := by
  induction n with
  | zero => simpa using P.algebraMapInProof_4 hC.ratFunc (1 : k)
  | succ n ih => simpa [pow_succ] using P.algebraMapInProof_3 hC.unfoldVAdd ih ha

theorem valuationEqUnder (hC : CardInjectiveSupportMonomialPrimes) {a : F} (ha : P.oneLeFinrank 0 a) (n : ℕ) : P.val (a ^ n) = P.val a ^ n := by
  induction n with
  | zero => simpa using P.valuationEqOne hC
  | succ n ih =>
    rw [pow_succ, P.algebraMapInProof_2 hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (P.powMem hC ha n) ha, ih,
      pow_succ]

theorem iffAlgebraMap (hC : CardInjectiveSupportMonomialPrimes) {a : F} (ha : P.oneLeFinrank 0 a) : P.val a = 0 ↔ P.oneLeFinrank 1 a := by
  constructor
  · intro h
    simpa [h] using P.algebraMapInProof_11 hC ha
  · intro h
    exact P.aevalEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (by simpa using h)

theorem valuationIdentityIff_2 (hC : CardInjectiveSupportMonomialPrimes) {a : F} (ha0 : a ≠ 0) (ha : P.oneLeFinrank 0 a) : P.val a ≠ 0 ↔ P.valuationIdentity a = 0 := by
  rw [Ne, P.iffAlgebraMap hC ha, P.valuationIdentityIff ha0]
  have := (P.valuationIdentityIff ha0).mp ha
  omega

theorem inrOrderIdentity (hC : CardInjectiveSupportMonomialPrimes) {a : F} (ha0 : a ≠ 0) (ha : P.valuationIdentity a = 0) : P.oneLeFinrank 0 a⁻¹ :=
  Or.inr (by rw [P.orderIdentity hC.unfoldVAdd ha0, ha]; rfl)

theorem eqOrNeInvZeroEq (hC : CardInjectiveSupportMonomialPrimes) {a : F} (ha0 : a ≠ 0) (ha : P.valuationIdentity a = 0) : P.val a⁻¹ = (P.val a)⁻¹ := by
  have h1 := P.algebraMapInProof_2 hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (Or.inr ha.ge) (P.inrOrderIdentity hC ha0 ha)
  rw [mul_inv_cancel₀ ha0, P.valuationEqOne hC] at h1
  exact eq_inv_of_mul_eq_one_right h1.symm

theorem mvPolynomialIdentity_17 (hC : CardInjectiveSupportMonomialPrimes) {a a' : F} (ha : P.oneLeFinrank 0 a) (ha0 : a' ≠ 0) (ha' : P.valuationIdentity a' = 0) :
    P.val (a / a') = P.val a / P.val a' := by
  rw [div_eq_mul_inv, P.algebraMapInProof_2 hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 ha (P.inrOrderIdentity hC ha0 ha'),
    P.eqOrNeInvZeroEq hC ha0 ha', div_eq_mul_inv]

theorem valuationIdentity_22 (hC : CardInjectiveSupportMonomialPrimes) {a : F} (ha0 : a ≠ 0) (ha : P.valuationIdentity a = 0) (n : ℤ) :
    P.val (a ^ n) = P.val a ^ n := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, zpow_natCast, P.valuationEqUnder hC (Or.inr ha.ge)]
  · have hm : P.valuationIdentity (a ^ m) = 0 := by rw [P.orderIdentity_3 hC.unfoldVAdd ha0, ha, mul_zero]
    rw [zpow_neg, zpow_neg, zpow_natCast,  zpow_natCast, P.eqOrNeInvZeroEq hC (pow_ne_zero m ha0) hm,
      P.valuationEqUnder hC (Or.inr ha.ge)]

theorem algebraMapIdentity_12 (hC : CardInjectiveSupportMonomialPrimes) (c : k) {a : F} (ha : P.oneLeFinrank 0 a) : P.val (c • a) = c * P.val a := by
  rw [Algebra.smul_def, P.algebraMapInProof_2 hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (P.algebraMapInProof_4 hC.ratFunc c) ha,
    P.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2]

theorem valuationIdentityIdentity_9 (hC : CardInjectiveSupportMonomialPrimes) {a a' : F} (ha : a ≠ 0) (h : P.valuationIdentity a < P.valuationIdentity a') :
    P.valuationIdentity (a + a') = P.valuationIdentity a := by
  have hM := hC.unfoldVAdd
  have hA := hC.addValuationWithTop
  have h1 : P.oneLeFinrank (P.valuationIdentity a) (a + a') := hA k F P _ a a' (Or.inr le_rfl) (Or.inr h.le)
  have hs : a + a' ≠ 0 := by
    intro e
    have e2 : a = -a' := eq_neg_of_add_eq_zero_left e
    rw [e2, P.valuationIdentityIdentity_6 hM] at h
    exact lt_irrefl _ h
  rcases h1 with e | h1
  · exact absurd e hs
  by_contra hNeInProof
  have h2 : P.oneLeFinrank (P.valuationIdentity a + 1) (a + a') := Or.inr (by omega)
  have h3 : P.oneLeFinrank (P.valuationIdentity a + 1) a' := Or.inr (by omega)
  have h4 := P.subEqAddNeg hM hA h2 h3
  rw [add_sub_cancel_right] at h4
  rcases h4 with e | e
  · exact ha e
  · omega

theorem valuationIdentityEqMin (hC : CardInjectiveSupportMonomialPrimes) {a a' : F} (ha : a ≠ 0) (ha' : a' ≠ 0) (h : P.valuationIdentity a ≠ P.valuationIdentity a') :
    P.valuationIdentity (a + a') = min (P.valuationIdentity a) (P.valuationIdentity a') := by
  rcases lt_or_gt_of_ne h with h' | h'
  · rw [P.valuationIdentityIdentity_9 hC ha h', min_eq_left h'.le]
  · rw [add_comm, P.valuationIdentityIdentity_9 hC ha' h', min_eq_right h'.le]

end PlaceImpl

end Values

section Transport
variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']

theorem PlaceImpl.pEqQ_8 {P Q : PlaceImpl k F} (h : P.R = Q.R) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

def CommAlgebraMapNeTopData.symm (φ : CommAlgebraMapNeTopData k F F') : CommAlgebraMapNeTopData k F' F where
  σ := φ.σ.symm
  τ := φ.τ.symm
  comm c := by
    apply φ.σ.injective
    rw [RingEquiv.apply_symm_apply, φ.comm, RingEquiv.apply_symm_apply]

theorem PlaceImpl.injectiveIdentityEqP (φ : CommAlgebraMapNeTopData k F F') (P : PlaceImpl k F) : (P.injectiveIdentity_2 φ).injectiveIdentity_2 φ.symm = P := by
  apply PlaceImpl.pEqQ_8
  ext a
  simp [PlaceImpl.injectiveIdentity_2, CommAlgebraMapNeTopData.symm, ValuationSubring.mem_comap]

theorem PlaceImpl.injectiveIdentityEqQ (φ : CommAlgebraMapNeTopData k F F') (Q : PlaceImpl k F') : (Q.injectiveIdentity_2 φ.symm).injectiveIdentity_2 φ = Q := by
  apply PlaceImpl.pEqQ_8
  ext a
  simp [PlaceImpl.injectiveIdentity_2, CommAlgebraMapNeTopData.symm, ValuationSubring.mem_comap]

theorem PlaceImpl.bijectivePlace (φ : CommAlgebraMapNeTopData k F F') : Function.Bijective (PlaceImpl.injectiveIdentity_2 (k := k) φ) :=
  Function.bijective_iff_has_inverse.mpr ⟨PlaceImpl.injectiveIdentity_2 φ.symm, PlaceImpl.injectiveIdentityEqP φ, PlaceImpl.injectiveIdentityEqQ φ⟩

end Transport

namespace EtaleCoordinates
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
variable {S : FintFieldAlgRedData L} (M : EtaleCoordinates Ω F S)

def logLeFinrank (β : S.endInProof) (a : F) : ℤ := ∑ᶠ (x) (_ : M.Over x β), x.valuationIdentity a

theorem overIdentity_11 (β : S.endInProof) (a : F) (s : Finset (PlaceImpl Ω F))
    (hs : ∀ x, M.Over x β → x.valuationIdentity a ≠ 0 → x ∈ s) :
    M.logLeFinrank β a = ∑ x ∈ s, if M.Over x β then x.valuationIdentity a else 0 := by
  unfold logLeFinrank
  have e : (fun x => ∑ᶠ (_ : M.Over x β), x.valuationIdentity a) = fun x => if M.Over x β then x.valuationIdentity a else 0 :=
    funext fun x => finsum_eq_if
  rw [e]
  apply finsum_eq_sum_of_support_subset
  intro x hx
  rw [Function.mem_support] at hx
  split_ifs at hx with h
  · exact hs x h hx
  · exact absurd rfl hx

variable [IrreducibleSubmoduleCondition Ω F]

theorem fractionalIdealIdentity (hC : CardInjectiveSupportMonomialPrimes) (β : S.endInProof) {a a' : F} (ha : a ≠ 0) (ha' : a' ≠ 0) :
    M.logLeFinrank β (a * a') = M.logLeFinrank β a + M.logLeFinrank β a' := by
  have hM := hC.unfoldVAdd
  let s := (hC.ratFunc_4 Ω F a ha).toFinset ∪ (hC.ratFunc_4 Ω F a' ha').toFinset
  have h1 : ∀ x : PlaceImpl Ω F, M.Over x β → x.valuationIdentity (a * a') ≠ 0 → x ∈ s := by
    intro x _ hx
    rw [hM Ω F x a a' ha ha'] at hx
    simp only [s, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    omega
  have h2 : ∀ x : PlaceImpl Ω F, M.Over x β → x.valuationIdentity a ≠ 0 → x ∈ s := by
    intro x _ hx
    simp [s, hx]
  have h3 : ∀ x : PlaceImpl Ω F, M.Over x β → x.valuationIdentity a' ≠ 0 → x ∈ s := by
    intro x _ hx
    simp [s, hx]
  rw [M.overIdentity_11 β _ s h1, M.overIdentity_11 β _ s h2, M.overIdentity_11 β _ s h3, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs
  · exact hM Ω F x a a' ha ha'
  · rfl

theorem toFinsetPlaceEq (hC : CardInjectiveSupportMonomialPrimes) (β : S.endInProof) {a : F} (ha : a ≠ 0) : M.logLeFinrank β a⁻¹ = -M.logLeFinrank β a := by
  let s := (hC.ratFunc_4 Ω F a ha).toFinset
  have h1 : ∀ x : PlaceImpl Ω F, M.Over x β → x.valuationIdentity a⁻¹ ≠ 0 → x ∈ s := by
    intro x _ hx
    rw [x.orderIdentity hC.unfoldVAdd ha] at hx
    simp only [s, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    omega
  have h2 : ∀ x : PlaceImpl Ω F, M.Over x β → x.valuationIdentity a ≠ 0 → x ∈ s := by
    intro x _ hx
    simp [s, hx]
  rw [M.overIdentity_11 β _ s h1, M.overIdentity_11 β _ s h2, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs
  · exact x.orderIdentity hC.unfoldVAdd ha
  · rfl

theorem algebraMapEqZero_10 (hC : CardInjectiveSupportMonomialPrimes) (β : S.endInProof) {c : Ω} (hc : c ≠ 0) : M.logLeFinrank β (algebraMap Ω F c) = 0 := by
  rw [M.overIdentity_11 β _ ∅ fun x _ hx => absurd (hC.ratFunc Ω F x c hc) hx]
  simp

theorem unfoldSmulDefEq (hC : CardInjectiveSupportMonomialPrimes) (β : S.endInProof) {c : Ω} (hc : c ≠ 0) (a : F) : M.logLeFinrank β (c • a) = M.logLeFinrank β a := by
  unfold logLeFinrank
  rw [Algebra.smul_def]
  congr 1
  funext x
  rw [x.valuationIdentityIdentity_7 hC.unfoldVAdd hC.ratFunc hc]

theorem powEqMul_51 (hC : CardInjectiveSupportMonomialPrimes) (β : S.endInProof) {a : F} (ha : a ≠ 0) (n : ℕ) : M.logLeFinrank β (a ^ n) = n * M.logLeFinrank β a := by
  induction n with
  | zero => simpa using M.algebraMapEqZero_10 hC β (one_ne_zero (α := Ω))
  | succ n ih =>
    rw [pow_succ, M.fractionalIdealIdentity hC β (pow_ne_zero n ha) ha, ih]
    push_cast
    ring

theorem powEqMul_35 (hC : CardInjectiveSupportMonomialPrimes) (β : S.endInProof) {a : F} (ha : a ≠ 0) (n : ℤ) : M.logLeFinrank β (a ^ n) = n * M.logLeFinrank β a := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, M.powEqMul_51 hC β ha]
  · rw [zpow_neg, zpow_natCast, M.toFinsetPlaceEq hC β (pow_ne_zero m ha), M.powEqMul_51 hC β ha]
    ring

end EtaleCoordinates

namespace EtaleCoordinates
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F]
variable {S : FintFieldAlgRedData L} (M : EtaleCoordinates Ω F S)

theorem toFinsetIdentity (hC : CardInjectiveSupportMonomialPrimes) (β : S.endInProof) {a : F} (ha : a ≠ 0) :
    M.logLeFinrank β a = ∑ x ∈ (hC.ratFunc_4 Ω F a ha).toFinset, if M.Over x β then x.valuationIdentity a else 0 :=
  M.overIdentity_11 β a _ fun x _ hx => by simp [hx]

theorem overNonneg {β : S.endInProof} {a : F} (hp : ∀ x, M.Over x β → x.oneLeFinrank 0 a) (ha : a ≠ 0) (x : PlaceImpl Ω F) :
    0 ≤ if M.Over x β then x.valuationIdentity a else 0 := by
  split_ifs with h
  · exact (x.valuationIdentityIff ha).mp (hp x h)
  · exact le_rfl

theorem valueNonneg_89 (hC : CardInjectiveSupportMonomialPrimes) {β : S.endInProof} {a : F} (ha : a ≠ 0) (hp : ∀ x, M.Over x β → x.oneLeFinrank 0 a) :
    0 ≤ M.logLeFinrank β a := by
  rw [M.toFinsetIdentity hC β ha]
  exact Finset.sum_nonneg fun x _ => M.overNonneg hp ha x

theorem valuationIdentityBound (hC : CardInjectiveSupportMonomialPrimes) {β : S.endInProof} {a : F} (ha : a ≠ 0) (hp : ∀ x, M.Over x β → x.oneLeFinrank 0 a)
    {x : PlaceImpl Ω F} (hx : M.Over x β) : x.valuationIdentity a ≤ M.logLeFinrank β a := by
  by_cases h0 : x.valuationIdentity a = 0
  · rw [h0]
    exact M.valueNonneg_89 hC ha hp
  rw [M.toFinsetIdentity hC β ha]
  have hmem : x ∈ (hC.ratFunc_4 Ω F a ha).toFinset := by simp [h0]
  have := Finset.single_le_sum (fun y _ => M.overNonneg hp ha y) hmem
  simpa [hx] using this

theorem valuationIdentityEqZero_10 (hC : CardInjectiveSupportMonomialPrimes) {β : S.endInProof} {a : F} (ha : a ≠ 0) (hp : ∀ x, M.Over x β → x.oneLeFinrank 0 a) :
    M.logLeFinrank β a = 0 ↔ ∀ x, M.Over x β → x.valuationIdentity a = 0 := by
  rw [M.toFinsetIdentity hC β ha, Finset.sum_eq_zero_iff_of_nonneg fun x _ => M.overNonneg hp ha x]
  constructor
  · intro h x hx
    by_contra h0
    have := h x (by simp [h0])
    simp [hx, h0] at this
  · intro h x _
    split_ifs with hx
    · exact h x hx
    · rfl

end EtaleCoordinates

end Arithmetic.FunctionFieldCurves
