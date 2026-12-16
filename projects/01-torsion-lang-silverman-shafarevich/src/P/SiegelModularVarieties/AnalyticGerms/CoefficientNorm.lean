import Mathlib
import P.SiegelModularVarieties.AnalyticGerms.Pre
import P.SiegelModularVarieties.AnalyticGerms.PosIioData

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace SiegelOptimalBounds.DeprecatedContDiffTheory
open Finset MaxSynthPendingDepthDifferentiableTheory MaxSynthPendingDepthDifferentiableTheory.A Real
open scoped ContDiff

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : List (submoduleInProof_4 ι)} {α D : ℕ}

theorem cardBound_2 {κ : Type} (hL : MvPolynomialReflMoveIntegerCases α L) {F : κ → submoduleInProof_4 ι} (hF : ∀ a, subringInProof_5 (F a) ∧ ∀ j, pderivEqTotalDegree j (F a) ∈ W (F a :: L) ^ α)
    (l : List κ) : MvPolynomialReflMoveIntegerCases α (l.map F ++ L) := by
  induction l with
  | nil => exact hL
  | cons a l ih => exact ⟨ih, (hF a).1, fun j => intermediateFieldGt (List.cons_subset_cons _ (List.subset_append_right ..)) ((hF a).2 j)⟩

omit [DecidableEq ι] in
theorem fderivIdentity_31 {u : submoduleInProof_4 ι} {h : ℝ → ℝ} {q : ℝ} {x : ι → ℝ} (hu : DifferentiableAt ℝ u x) (hh : HasDerivAt h q (u x))
    (ξ : ι → ℝ) : fderiv ℝ (fun y => h (u y)) x ξ = q * fderiv ℝ u x ξ :=
  DFunLike.congr_fun (hh.comp_hasFDerivAt x hu.hasFDerivAt).fderiv ξ

omit [DecidableEq ι] in
theorem contDiffInProof_4 (h : ∀ f ∈ L, ContDiff ℝ ω f) {f : submoduleInProof_4 ι} (hf : f ∈ W L ^ D) : ContDiff ℝ ω f := by
  induction hf using Submodule.pow_induction_on_left' with
  | algebraMap c => exact contDiff_const
  | add x y i _ _ a b => exact a.add b
  | mem_mul m hm i x hx a =>
    refine ContDiff.mul ?_ a
    induction hm using Submodule.span_induction with
    | mem g hg =>
      obtain (rfl | ⟨i, rfl⟩) | hg := hg
      exacts [contDiff_const, contDiff_apply .., h g hg]
    | zero => exact contDiff_const
    | add x y _ _ a b => exact a.add b
    | smul c x _ a => exact a.const_smul c

theorem addMemContDiff_2 {κ : Type} (hL : MvPolynomialReflMoveIntegerCases α L ∧ ∀ f ∈ L, ContDiff ℝ ω f) {u q : κ → submoduleInProof_4 ι} {h : ℝ → ℝ} (hu : ∀ a, u a ∈ W L ^ D)
    (hh : ∀ a x, HasDerivAt h (q a x) (u a x) ∧ ContDiffAt ℝ ω h (u a x)) (hq : ∀ a, q a ∈ W ((fun x => h (u a x)) :: L) ^ 2)
    (l : List κ) : MvPolynomialReflMoveIntegerCases (2 + (D + α)) ((l.map fun a x => h (u a x)) ++ L) ∧
      ∀ f ∈ (l.map fun a x => h (u a x)) ++ L, ContDiff ℝ ω f := by
  have c := (subsetAppendLeftSubsetAppendRight.1 ι L α 0).2.2.2.2.2.2.1 hL.1
  have analyticAtGtPolynomial : ∀ a, ContDiff ℝ ω fun x => h (u a x) := fun a =>
    contDiff_iff_contDiffAt.2 fun x => (hh a x).2.comp x (contDiffInProof_4 hL.2 (hu a)).contDiffAt
  refine ⟨cardBound_2 (c.2.1 _ (by omega)) (fun a => ⟨fun k => (analyticAtGtPolynomial a).of_le le_top, fun j => ?_⟩) l, fun f hf => ?_⟩
  · have n := mvPolynomialMemP c.1 (hu a)
    exact Set.mem_of_eq_of_mem (funext fun x => fderivIdentity_31 (subringInProof_5.d n.1 x) (hh a x).1 _)
      (mulMemIteratedPreimage (hq a) (intermediateFieldGt (List.subset_cons_self ..) (n.2 j)))
  · rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hf
      exact analyticAtGtPolynomial a
    · exact hL.2 f hf

omit [Fintype ι] [DecidableEq ι] in
theorem w1Impl {f : submoduleInProof_4 ι} (h : f ∈ L) : f ∈ W L ^ 1 := (pow_one (W L)).ge (fMembership_12 h)
omit [Fintype ι] [DecidableEq ι] in
theorem univMembership_5 {κ : Type} [Fintype κ] (F : κ → submoduleInProof_4 ι) (a : κ) : F a ∈ univ.toList.map F ++ L :=
  List.mem_append_left _ (List.mem_map_of_mem (mem_toList.2 (mem_univ a)))
omit [Fintype ι] [DecidableEq ι] in
theorem mulMemPow_4 {f : submoduleInProof_4 ι} : -(f * f) ∈ W (f :: L) ^ 2 :=
  neg_mem (mulMemIteratedPreimage (D := 1) (D' := 1) (w1Impl List.mem_cons_self) (w1Impl List.mem_cons_self))
end

theorem hasDerivAtGtContDiffAt {s : ℝ} (h : s ≠ 0) : HasDerivAt (fun s : ℝ => s⁻¹) (-(s⁻¹ * s⁻¹)) s ∧ ContDiffAt ℝ ω (fun s : ℝ => s⁻¹) s :=
  ⟨(hasDerivAt_inv h).congr_deriv (by rw [sq, mul_inv]), contDiffAt_inv ℝ h⟩

def polynomialMvPolynomial (s : ℝ) : ℝ := 2 / π * arctan s

theorem oneStrictBound_14 (s : ℝ) : |polynomialMvPolynomial s| < 1 := by
  rw [polynomialMvPolynomial, abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div, div_lt_one pi_pos]
  linarith [abs_lt.2 ⟨neg_pi_div_two_lt_arctan s, arctan_lt_pi_div_two s⟩]

theorem tanEqU {u : ℝ} (h : |u| < 1) : polynomialMvPolynomial (tan (π / 2 * u)) = u := by
  rw [abs_lt] at h
  rw [polynomialMvPolynomial, arctan_tan (by nlinarith [pi_pos]) (by nlinarith [pi_pos])]
  field_simp

theorem sEqT_2 {s t : ℝ} (h : polynomialMvPolynomial s = polynomialMvPolynomial t) : s = t := arctan_injective (mul_left_cancel₀ (by positivity) h)

abbrev ConstVarSaturationData (g : ℕ) := {p : Fin g × Fin g // p.1 ≤ p.2}
abbrev EncArrTopEncData (g : ℕ) := ConstVarSaturationData g ⊕ ConstVarSaturationData g
variable {g : ℕ}

def matrixLog (p : ConstVarSaturationData g) : submoduleInProof_4 (EncArrTopEncData g) := fun t => polynomialMvPolynomial (t (.inl p))
def isUnitIffEval (i j : Fin g) : submoduleInProof_4 (EncArrTopEncData g) :=
  if h : i < j then fun t => polynomialMvPolynomial (t (.inr ⟨(i, j), h.le⟩)) else fun _ => if i = j then 1 else 0
def rangeInclusion (l : ℕ) : submoduleInProof_4 (EncArrTopEncData g) :=
  if h : l < g then fun t => 2 + 2 * polynomialMvPolynomial (t (.inr ⟨(⟨l, h⟩, ⟨l, h⟩), le_rfl⟩)) else fun _ => 1
def eeImpl (k : ℕ) : submoduleInProof_4 (EncArrTopEncData g) := ∏ l ∈ range k, rangeInclusion l
def ddImpl (k : Fin g) : submoduleInProof_4 (EncArrTopEncData g) := fun t => (eeImpl (k + 1) t)⁻¹
def pointSubmodule_2 (i j : Fin g) : submoduleInProof_4 (EncArrTopEncData g) := fun t => iioInProof (fun a b => isUnitIffEval a b t) (fun k => ddImpl k t) i j
def coefficientNormImpl (g : ℕ) : List (submoduleInProof_4 (EncArrTopEncData g)) := (univ.toList.map fun l t => (1 + t l * t l)⁻¹) ++ []
def TendstoFilterCondition (g : ℕ) : List (submoduleInProof_4 (EncArrTopEncData g)) := (univ.toList.map fun l t => arctan (t l)) ++ coefficientNormImpl g
def SubmoduleFinrankCondition (g : ℕ) : List (submoduleInProof_4 (EncArrTopEncData g)) := univ.toList.map ddImpl ++ TendstoFilterCondition g
def ModelSequenceOfBlowupsCondition (g : ℕ) : List (submoduleInProof_4 (EncArrTopEncData g)) := (univ.toList.map fun (p : ConstVarSaturationData g) t => exp (-(2 * π) * pointSubmodule_2 p.1.1 p.1.2 t)) ++ SubmoduleFinrankCondition g

theorem addEqRangeInclusion (k : ℕ) (t : EncArrTopEncData g → ℝ) : eeImpl (k + 1) t = eeImpl k t * rangeInclusion k t := congrFun (prod_range_succ _ k) t

theorem rangeInclusionPos (l : ℕ) (t : EncArrTopEncData g → ℝ) : 0 < rangeInclusion l t ∧ rangeInclusion l t ≤ 4 := by
  unfold rangeInclusion
  split_ifs with h
  · have := abs_lt.1 (oneStrictBound_14 (t (.inr ⟨(⟨l, h⟩, ⟨l, h⟩), le_rfl⟩)))
    constructor <;> linarith [this.1, this.2]
  · norm_num

theorem valuePos_81 (k : ℕ) (t : EncArrTopEncData g → ℝ) : 0 < eeImpl k t := by
  induction k with
  | zero => exact one_pos
  | succ k ih => rw [addEqRangeInclusion]; exact mul_pos ih (rangeInclusionPos k t).1

theorem powBoundInProof_889 {k n : ℕ} (h : k ≤ n) (hn : n ≤ g) (t : EncArrTopEncData g → ℝ) : eeImpl n t ≤ 4 ^ g * eeImpl k t := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) (valuePos_81 k t).le)
  clear hn
  induction h with
  | refl => exact le_mul_of_one_le_left (valuePos_81 k t).le (one_le_pow₀ (by norm_num))
  | step _ ih =>
    rw [addEqRangeInclusion, pow_succ, mul_right_comm]
    exact mul_le_mul ih (rangeInclusionPos _ t).2 (rangeInclusionPos _ t).1.le (mul_pos (by positivity) (valuePos_81 k t)).le

theorem ptsLeDetIdentity (t : EncArrTopEncData g → ℝ) : PosIioData (4 ^ g) fun k => ddImpl k t :=
  ⟨fun _ => inv_pos.2 (valuePos_81 _ t), fun i => (le_mul_inv_iff₀ (valuePos_81 _ t)).2
    ((one_mul _).trans_le ((powBoundInProof_889 (Nat.zero_le _) i.2 t).trans_eq (mul_one _))), fun _ i h =>
      (le_mul_inv_iff₀ (valuePos_81 _ t)).2 ((inv_mul_le_iff₀ (valuePos_81 _ t)).2
        ((powBoundInProof_889 (Nat.succ_le_succ h) i.2 t).trans_eq (mul_comm _ _)))⟩

theorem integralIdentityEq {i j : Fin g} (h : j < i) : isUnitIffEval i j = fun _ => 0 := by rw [isUnitIffEval, dif_neg h.not_gt, if_neg h.ne']

theorem aevalIdentity (t : EncArrTopEncData g → ℝ) : submonoidInProof_5 fun a b => isUnitIffEval a b t :=
  ⟨fun i => by simp [isUnitIffEval], fun _ _ h => by simp only [integralIdentityEq h], fun i j => by
    unfold isUnitIffEval
    split_ifs
    exacts [(oneStrictBound_14 _).le, by simp, by simp]⟩

theorem expMemSubmodule (l : EncArrTopEncData g) : (fun t => polynomialMvPolynomial (t l)) ∈ W (TendstoFilterCondition g) ^ 1 :=
  Submodule.smul_mem _ (2 / π) (w1Impl (univMembership_5 (fun l (t : EncArrTopEncData g → ℝ) => arctan (t l)) l))

theorem integralIdentityMem (i j : Fin g) : isUnitIffEval i j ∈ W (TendstoFilterCondition g) ^ 1 := by
  unfold isUnitIffEval
  by_cases h : i < j
  · rw [dif_pos h]; exact expMemSubmodule _
  · rw [dif_neg h]; exact supportedMembership _

theorem kMembership_7 (k : ℕ) : eeImpl k ∈ W (TendstoFilterCondition g) ^ k := by
  induction k with
  | zero => exact supportedMembership 1
  | succ k ih =>
    rw [eeImpl, prod_range_succ]
    refine mulMemIteratedPreimage ih ?_
    unfold rangeInclusion
    split_ifs
    exacts [add_mem (supportedMembership 2) (Submodule.smul_mem _ (2 : ℝ) (expMemSubmodule _)), supportedMembership 1]

theorem pointSubmoduleEqSum_2 (i j : Fin g) : pointSubmodule_2 i j = ∑ k, ddImpl k * isUnitIffEval k i * isUnitIffEval k j := funext fun t => by simp [pointSubmodule_2, iioInProof]

theorem pointSubmoduleMemPow (i j : Fin g) : pointSubmodule_2 i j ∈ W (SubmoduleFinrankCondition g) ^ 3 := by
  have h : ∀ a b, isUnitIffEval a b ∈ W (SubmoduleFinrankCondition g) ^ 1 := fun a b => intermediateFieldGt (List.subset_append_right _ (TendstoFilterCondition g)) (integralIdentityMem a b)
  have h' : ∀ k, ddImpl k ∈ W (SubmoduleFinrankCondition g) ^ 1 := fun k => w1Impl (univMembership_5 ddImpl k)
  rw [pointSubmoduleEqSum_2]
  exact sum_mem fun k _ => A.mulMemIteratedPreimage (A.mulMemIteratedPreimage (h' k) (h k i)) (h k j)

theorem addMemContDiff (g : ℕ) : MvPolynomialReflMoveIntegerCases (g + 14) (ModelSequenceOfBlowupsCondition g) ∧ ∀ f ∈ ModelSequenceOfBlowupsCondition g, ContDiff ℝ ω f := by
  have co : ∀ (L : List (submoduleInProof_4 (EncArrTopEncData g))) l, (fun t => t l) ∈ W L ^ 1 := fun L l => (pow_one (W L)).ge (coneLam l)
  have c1 := addMemContDiff_2 (L := []) (α := 0) (D := 2) (u := fun l (t : EncArrTopEncData g → ℝ) => 1 + t l * t l) (h := fun s => s⁻¹)
    ⟨trivial, by simp⟩ (fun l => add_mem (supportedMembership 1) (A.mulMemIteratedPreimage (co _ l) (co _ l)))
    (fun l t => hasDerivAtGtContDiffAt (by nlinarith [mul_self_nonneg (t l)])) (fun _ => mulMemPow_4) univ.toList
  have c2 := addMemContDiff_2 (L := coefficientNormImpl g) (q := fun l t => (1 + t l * t l)⁻¹) (h := arctan) c1 (co _)
    (fun l t => ⟨sq (t l) ▸ hasDerivAt_arctan' _, contDiff_arctan.contDiffAt⟩)
    (fun l => up one_le_two (w1Impl (List.mem_cons_of_mem _ (univMembership_5 (fun l (t : EncArrTopEncData g → ℝ) => (1 + t l * t l)⁻¹) l))))
    univ.toList
  have c3Impl := addMemContDiff_2 (L := TendstoFilterCondition g) (D := g) (u := fun k : Fin g => eeImpl (k + 1)) (h := fun s => s⁻¹) c2
    (fun k => up k.2 (kMembership_7 _)) (fun _ t => hasDerivAtGtContDiffAt (valuePos_81 _ t).ne') (fun _ => mulMemPow_4) univ.toList
  have ofNatCond := addMemContDiff_2 (L := SubmoduleFinrankCondition g) (u := fun (p : ConstVarSaturationData g) t => -(2 * π) * pointSubmodule_2 p.1.1 p.1.2 t) (h := exp) c3Impl
    (fun p => Submodule.smul_mem _ (-(2 * π)) (pointSubmoduleMemPow _ _)) (fun _ _ => ⟨hasDerivAt_exp _, contDiff_exp.contDiffAt⟩)
    (fun _ => up one_le_two (w1Impl List.mem_cons_self)) univ.toList
  exact ⟨((subsetAppendLeftSubsetAppendRight.1 _ _ _ 0).2.2.2.2.2.2.1 ofNatCond.1).2.1 _ (by omega), ofNatCond.2⟩

theorem cardLeMul_5 (g : ℕ) : Fintype.card (ConstVarSaturationData g) ≤ g * g := (Fintype.card_subtype_le _).trans_eq (by simp)

theorem addBound_262 (g : ℕ) : (ModelSequenceOfBlowupsCondition g).length ≤ 5 * (g * g) + g := by
  have := cardLeMul_5 g
  simp only [ModelSequenceOfBlowupsCondition, SubmoduleFinrankCondition, TendstoFilterCondition, coefficientNormImpl, List.length_append, List.length_map, length_toList, card_univ, Fintype.card_sum,
    Fintype.card_fin, List.length_nil]
  omega

theorem powBoundInProof_348 {D : ℕ} : W (TendstoFilterCondition g) ^ D ≤ W (ModelSequenceOfBlowupsCondition g) ^ D :=
  intermediateFieldGt fun _ h => List.mem_append_right _ (List.mem_append_right _ h)

theorem tIdentity_14 {t t' : EncArrTopEncData g → ℝ} (hx : ∀ p, matrixLog p t = matrixLog p t') (hy : ∀ i j, i ≤ j → pointSubmodule_2 i j t = pointSubmodule_2 i j t') : t = t' := by
  have h1 := fun i j hij => (mulIdentity_201 (aevalIdentity t) (ptsLeDetIdentity t).pos (fun _ _ _ => rfl) i j hij).symm.trans
    (mulIdentity_201 (aevalIdentity t') (ptsLeDetIdentity t').pos hy i j hij)
  have h2 : ∀ i, ddImpl i t = ddImpl i t' := fun i => by simpa only [(aevalIdentity t).one, (aevalIdentity t').one, mul_one] using h1 i i le_rfl
  have h3 : ∀ k ≤ g, eeImpl k t = eeImpl k t' := fun k hk => by
    cases k with
    | zero => rfl
    | succ k => exact inv_injective (h2 ⟨k, hk⟩)
  funext l
  rcases l with p | ⟨⟨i, j⟩, hij⟩
  · exact sEqT_2 (hx p)
  rcases hij.eq_or_lt with e | l
  · obtain rfl : i = j := e
    have h4 := h3 (i + 1) i.2
    rw [addEqRangeInclusion, addEqRangeInclusion, h3 i i.2.le, mul_right_inj' (valuePos_81 _ _).ne', rangeInclusion, dif_pos i.2] at h4
    exact sEqT_2 (by linarith)
  · have h4 := h1 i j hij
    rw [h2, mul_right_inj' ((ptsLeDetIdentity t').pos i).ne', isUnitIffEval, dif_pos (show i < j from l)] at h4
    exact sEqT_2 h4

theorem pointSubmoduleIdentity_2 {ν Y : Fin g → Fin g → ℝ} {d : Fin g → ℝ} {η : ℝ} (X : ConstVarSaturationData g → ℝ) (hX : ∀ p, |X p| < 1)
    (n1 : ∀ i, ν i i = 1) (n2Impl : ∀ i j, i < j → |ν i j| ≤ 1 / 2) (d0 : ∀ i, 0 < d i)
    (d1 : ∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 2 * d j) (d2 : ∀ i : Fin g, (i : ℕ) = 0 → 1 / 2 ≤ d i)
    (hη : ∀ i, 8 * η ≤ d i) (h : ∀ i j, i ≤ j → |valuationLtOne_5 Y i j - d i * ν i j| ≤ η) :
    ∃ t, (∀ p, matrixLog p t = X p) ∧ (∀ i, ddImpl i t = valuationLtOne_5 Y i i) ∧ ∀ i j, i ≤ j → pointSubmodule_2 i j t = Y i j := by
  have w : ∀ i, d i - η ≤ valuationLtOne_5 Y i i ∧ valuationLtOne_5 Y i i ≤ d i + η := fun i => by
    have := abs_le.1 (h i i le_rfl)
    rw [n1] at this
    constructor <;> linarith [this.1, this.2]
  have finsuppStrictBound : ∀ i, 0 < valuationLtOne_5 Y i i := fun i => by linarith [(w i).1, hη i, d0 i]
  let D : ℕ → ℝ := fun k => k.casesOn 1 fun k => if h : k < g then valuationLtOne_5 Y ⟨k, h⟩ ⟨k, h⟩ else 1
  have D1 : ∀ i : Fin g, D (i + 1) = valuationLtOne_5 Y i i := fun i => dif_pos i.2
  have D2 : ∀ i : Fin g, 0 < D i ∧ D i < 4 * valuationLtOne_5 Y i i := by
    rintro ⟨_ | k, hk⟩
    · exact ⟨one_pos, show (1 : ℝ) < _ by linarith [(w ⟨0, hk⟩).1, hη ⟨0, hk⟩, d2 ⟨0, hk⟩ rfl]⟩
    · have hk' := Nat.lt_of_succ_lt hk
      rw [show D (⟨k + 1, hk⟩ : Fin g) = _ from D1 ⟨k, hk'⟩]
      exact ⟨finsuppStrictBound _, by linarith [(w ⟨k, hk'⟩).2, (w ⟨k + 1, hk⟩).1, hη ⟨k + 1, hk⟩, d1 ⟨k, hk'⟩ ⟨k + 1, hk⟩ rfl, d0 ⟨k + 1, hk⟩]⟩
  let t : EncArrTopEncData g → ℝ := fun l => tan (π / 2 * l.elim X fun p =>
    if p.1.1 = p.1.2 then D p.1.1 / valuationLtOne_5 Y p.1.1 p.1.1 / 2 - 1 else valuationLtOne_5 Y p.1.1 p.1.2 / valuationLtOne_5 Y p.1.1 p.1.1)
  have r : ∀ i : Fin g, rangeInclusion i t = D i / valuationLtOne_5 Y i i := fun i => by
    have a := div_pos (D2 i).1 (finsuppStrictBound i)
    have b := (div_lt_iff₀ (finsuppStrictBound i)).2 (D2 i).2
    rw [rangeInclusion, dif_pos i.2]
    simp only [t, Sum.elim_inr, if_true, Fin.eta]
    rw [tanEqU (abs_lt.2 ⟨by linarith, by linarith⟩)]
    ring
  have e : ∀ k ≤ g, eeImpl k t = (D k)⁻¹ := fun k hk => by
    induction k with
    | zero => exact inv_one.symm
    | succ k ih =>
      rw [addEqRangeInclusion, ih (Nat.le_of_succ_le hk), r ⟨k, hk⟩, D1 ⟨k, hk⟩, div_eq_mul_inv, inv_mul_cancel_left₀ (D2 ⟨k, hk⟩).1.ne']
  have e1 : ∀ i, ddImpl i t = valuationLtOne_5 Y i i := fun i => by rw [ddImpl, e _ i.2, inv_inv, D1]
  have e2 : ∀ i j, i ≤ j → isUnitIffEval i j t = valuationLtOne_5 Y i j / valuationLtOne_5 Y i i := fun i j hij => by
    rcases hij.eq_or_lt with rfl | l
    · rw [div_self (finsuppStrictBound i).ne']; exact (aevalIdentity t).one i
    · rw [isUnitIffEval, dif_pos l]
      simp only [t, Sum.elim_inr, if_neg l.ne]
      refine tanEqU ?_
      have a := abs_sub_abs_le_abs_sub (valuationLtOne_5 Y i j) (d i * ν i j)
      rw [abs_mul, abs_of_pos (d0 i)] at a
      rw [abs_div, abs_of_pos (finsuppStrictBound i), div_lt_one (finsuppStrictBound i)]
      linarith [h i j hij, (w i).1, hη i, d0 i, mul_le_mul_of_nonneg_left (n2Impl i j l) (d0 i).le]
  refine ⟨t, fun p => tanEqU (hX p), e1, fun i j hij => ?_⟩
  rw [pointSubmodule_2, iioIdentity_4 (aevalIdentity t), e1, e2 i j hij, mul_div_cancel₀ _ (finsuppStrictBound i).ne', logIdentity_16, sub_add_eq_add_sub, sub_eq_iff_eq_add, add_right_inj]
  refine sum_congr rfl fun k hk => ?_
  have hk := (mem_Iio.1 hk).le
  rw [e1, e2 k i hk, e2 k j (hk.trans hij), mul_div_cancel₀ _ (finsuppStrictBound k).ne', mul_div_assoc]

theorem fderivPointSubmodule {t ξ : EncArrTopEncData g → ℝ} {Λ : ℝ} (h1 : ∀ i j, |fderiv ℝ (isUnitIffEval i j) t ξ| ≤ Λ)
    (h2 : ∀ k : Fin g, |fderiv ℝ (eeImpl (k + 1)) t ξ| ≤ Λ) (i j : Fin g) :
    |fderiv ℝ (pointSubmodule_2 i j) t ξ| ≤ g * (3 * ((4 ^ g * ddImpl i t) ^ 2 * Λ)) := by
  have differentiableOnGtEval : ∀ {f : submoduleInProof_4 (EncArrTopEncData g)} {D}, f ∈ W (ModelSequenceOfBlowupsCondition g) ^ D → DifferentiableAt ℝ f t := fun h =>
    ((contDiffInProof_4 (addMemContDiff g).2 h).differentiable (by simp)) t
  have a := fun a b => differentiableOnGtEval (powBoundInProof_348 (integralIdentityMem a b))
  have b := fun k => differentiableOnGtEval (w1Impl (List.mem_append_right _ (univMembership_5 ddImpl k)))
  have hValueNonneg_39 := (abs_nonneg _).trans (h1 i j)
  rw [pointSubmoduleEqSum_2, fderiv_sum fun k _ => ((b k).mul (a k i)).mul (a k j), ContinuousLinearMap.sum_apply]
  refine absSumLeSumAbsSumLeCardNsmul _ (by positivity) fun k _ => ?_
  rcases le_or_gt k i with l | l
  · have e := fderivIdentity_31 (differentiableOnGtEval (powBoundInProof_348 (kMembership_7 (k + 1)))) (hasDerivAtGtContDiffAt (valuePos_81 (k + 1) t).ne').1 ξ
    change fderiv ℝ (ddImpl k) t ξ = -(ddImpl k t * ddImpl k t) * _ at e
    rw [fderiv_mul ((b k).mul (a k i)) (a k j), fderiv_mul (b k) (a k i)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Pi.mul_apply, e]
    have g1 := (ptsLeDetIdentity t).le k i l
    have g2 := (ptsLeDetIdentity t).one i
    have g0Impl := (ptsLeDetIdentity t).pos k
    generalize 4 ^ g * ddImpl i t = A at g1 g2 ⊢
    have m : ∀ c u v, 0 ≤ c → c ≤ A ^ 2 → |u| ≤ 1 → |v| ≤ Λ → |c * u * v| ≤ A ^ 2 * Λ := fun c u v c0 hc hu hvImpl => by
      rw [abs_mul, abs_mul, abs_of_nonneg c0]
      exact mul_le_mul ((mul_le_of_le_one_right c0 hu).trans hc) hvImpl (abs_nonneg _) (sq_nonneg _)
    have m1 := abs_le.1 (m _ _ _ g0Impl.le (by nlinarith) ((aevalIdentity t).le k i) (h1 k j))
    have prodEqMul := abs_le.1 (m _ _ _ g0Impl.le (by nlinarith) ((aevalIdentity t).le k j) (h1 k i))
    have maxLeMaxRightMap := abs_le.1 (m (ddImpl k t * ddImpl k t) (isUnitIffEval k i t * isUnitIffEval k j t) _ (mul_self_nonneg _) (by nlinarith)
      ((abs_mul _ _).trans_le ((mul_le_of_le_one_left (abs_nonneg _) ((aevalIdentity t).le k i)).trans ((aevalIdentity t).le k j))) (h2 k))
    rw [abs_le]
    constructor <;> linarith [m1.1, m1.2, prodEqMul.1, prodEqMul.2, maxLeMaxRightMap.1, maxLeMaxRightMap.2]
  · rw [integralIdentityEq l, show ddImpl k * (fun _ => 0) * isUnitIffEval k j = fun _ => 0 from funext fun _ => by simp]
    simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.zero_apply, abs_zero]
    positivity

open Complex in
theorem cexpEqExp_3 (u y : ℝ) : cexp (2 * π * I * (polynomialMvPolynomial u + y * I)) =
    ((1 + I * u) * (1 + I * u) * ((1 + u * u)⁻¹ : ℝ)) * ((1 + I * u) * (1 + I * u) * ((1 + u * u)⁻¹ : ℝ)) *
      (Real.exp (-(2 * π) * y) : ℝ) := by
  have h : cexp (2 * Real.arctan u * I) = (1 + I * u) * (1 + I * u) * ((1 + u * u)⁻¹ : ℝ) := by
    rw [mul_assoc, two_mul, Complex.exp_add, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_arctan, Real.sin_arctan, ← sq u]
    conv_rhs => rw [← Real.sq_sqrt (show 0 ≤ 1 + u ^ 2 by positivity)]
    push_cast; ring
  rw [← h, ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, polynomialMvPolynomial]
  generalize Real.arctan u = a
  have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 pi_ne_zero
  congr 1
  push_cast
  field_simp
  linear_combination (π * y) * I_sq

end SiegelOptimalBounds.DeprecatedContDiffTheory
