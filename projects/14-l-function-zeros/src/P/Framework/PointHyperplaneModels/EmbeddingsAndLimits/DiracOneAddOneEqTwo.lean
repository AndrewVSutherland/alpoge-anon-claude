module
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.L2FiltrationFlat
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.MatrixBound

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.DiracSFiniteTheory
open RadialMetricAction L2Filtration
variable {L : Type*} [CompleteRankLattice L]

def measureInProof_8 (c : ℝ) : Measure ℝ := (1 / 2 : ℝ≥0∞) • (Measure.dirac c + Measure.dirac (-c))

theorem measureEqIndicator (c : ℝ) (s : Set ℝ) : measureInProof_8 c s = (s.indicator 1 c + s.indicator 1 (-c)) / 2 := by
  rw [measureInProof_8, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply, Measure.dirac_apply, smul_eq_mul,
    one_div, ENNReal.div_eq_inv_mul]

instance (c : ℝ) : IsProbabilityMeasure (measureInProof_8 c) :=
  ⟨by simp only [measureEqIndicator, indicator_univ, Pi.one_apply]
      rw [one_add_one_eq_two, ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top]⟩

theorem measureEqAdd (c a : ℝ) :
    (measureInProof_8 c).real (Ici a) = ((if a ≤ c then 1 else 0) + if a ≤ -c then 1 else 0) / 2 := by
  simp only [measureReal_def, measureEqIndicator, indicator_apply, mem_Ici, Pi.one_apply]
  split_ifs <;> norm_num [ENNReal.toReal_div]

def mulMemOfReal (S : L) : L2Filtration L := (ofLatticeElement S).shift (-(1 / 2))

theorem stepEqBot_8 (S : L) (a : ℝ) : (mulMemOfReal S).step a = if a ≤ -(1 / 2) then ⊤ else if a ≤ 1 / 2 then S else ⊥ := by
  rw [mulMemOfReal, natAbsEqStep, stepEqBot_2]
  split_ifs <;> first | rfl | (exfalso; linarith)

theorem lowIteEqLeft_2 (S : L) : LowStepFtopData (mulMemOfReal S) (1 / 2) :=
  ⟨fun a ha => by rw [stepEqBot_8, ite_eq_left ha],
    fun a ha => by rw [stepEqBot_8, ite_eq_right (not_le.2 (by linarith)), ite_eq_right (not_le.2 ha)]⟩

theorem matrixIdentity_533 (z : L2Filtration L) (S : L) : conePairing z (mulMemOfReal S) = conePairing z (ofLatticeElement S) - z.firstMoment / 2 := by
  rw [mulMemOfReal, matrixIdentity_26]; ring

theorem matrixIdentity_286 {S T U : L} (hS : val (U ⊓ S) = val U / 2) (hT : val (U ⊓ T) = val U / 2) :
    PairingsCancelAt (mulMemOfReal S) (mulMemOfReal T) U := by
  show conePairing (ofLatticeElement U) (mulMemOfReal S) + conePairing (ofLatticeElement U) (mulMemOfReal T) = 0
  rw [matrixIdentity_533, matrixIdentity_533, matrixIdentity_29, matrixIdentity_29, matrixIdentityEq, hS, hT]; ring

variable (hm : totalRank L = 1) {S T : L} (hS : val S = 1 / 2)
include hm hS

theorem valueEqZero_746 : (mulMemOfReal S).firstMoment = 0 := by
  rw [mulMemOfReal, natAbsEqAdd, matrixIdentityEq, hS, hm]; norm_num

theorem matrixEqSub_4 (hT : val T = 1 / 2) : conePairing (mulMemOfReal S) (mulMemOfReal T) = val (S ⊓ T) - 1 / 4 := by
  rw [matrixIdentity_533, valueEqZero_746 hm hS, mulMemOfReal, matrixIdentity_33, matrixIdentity_29, matrixIdentityEq, hT]; ring

theorem sqEqSqValueNonnegEq_3 : radius (mulMemOfReal S) = 1 / 2 := by
  have h := matrixEqSub_4 hm hS hS
  have h0 : 0 ≤ radius (mulMemOfReal S) := dist_nonneg
  rw [matrixEqPow, inf_idem, hS] at h
  rw [← Real.sqrt_sq h0, h,
    show (1 / 2 - 1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem valBot (hT : val T = 1 / 2) (h : S ⊓ T = ⊥) : IsOpposite (mulMemOfReal S) (mulMemOfReal T) := by
  show mulMemOfReal S ⊞₂ mulMemOfReal T = 0
  refine valueEqZero_68 (by rw [sqEqSqValueNonnegEq_3 hm hT, sqEqSqValueNonnegEq_3 hm hS]) ?_
  rw [matrixEqSub_4 hm hS hT, h, CompleteRankLattice.val_bot, sqEqSqValueNonnegEq_3 hm hS]; norm_num

theorem subEqStep : (mulMemOfReal S).rankMeasure = measureInProof_8 (1 / 2) := by
  refine Measure.ext_of_Ici _ _ fun a => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def,
    ← measureReal_def, rankMeasure_Ici_eq_val_step, measureEqAdd, stepEqBot_8]
  have htop : val (⊤ : L) = 1 := hm
  split_ifs <;> first | (exfalso; linarith) | norm_num [htop, hS, CompleteRankLattice.val_bot]

omit hm hS

theorem measureIdentity_27 {x : L2Filtration L} {r : ℝ} (hx : x.rankMeasure = measureInProof_8 r) {c : ℝ≥0} (hc : c ≠ 0) :
    (c • x).rankMeasure = measureInProof_8 (c * r) := by
  rw [mulIdentity_105, hx, measureInProof_8, measureInProof_8, Measure.map_smul, Measure.map_add, Measure.map_dirac, Measure.map_dirac]
  · simp only [mul_neg]
  all_goals fun_prop

theorem LowStepFtopData.box {x y : L2Filtration L} {R R' : ℝ} (hx : LowStepFtopData x R) (hy : LowStepFtopData y R') : LowStepFtopData (x ⊞₂ y) (R + R') := by
  rw [constIff] at hx hy ⊢
  have key (s t : ℝ) : (const s : L2Filtration L) ⊞₂ const t = const (s + t) := by
    rw [constEqNatAbs]; ext a; simp only [natAbsEqStep, constEqBot, sub_le_iff_le_add]
  have lo : const (-R) ⊞₂ const (-R') ≤ x ⊞₂ y := boxInclusion hx.1 hy.1
  have hi : x ⊞₂ y ≤ const R ⊞₂ const R' := boxInclusion hx.2 hy.2
  rw [key, ← neg_add] at lo; rw [key] at hi
  exact ⟨lo, hi⟩

theorem LowStepFtopData.isometryOfDistEq {L' : Type*} [CompleteRankLattice L'] (f : L →o L') (hvImpl) (ht) {x : L2Filtration L} {R : ℝ} (hx : LowStepFtopData x R) :
    LowStepFtopData (mapRankPreserving f hvImpl ht x) R :=
  ⟨fun a ha => by rw [stepIdentity_2, hx.low a ha, ht],
    fun a ha => by rw [stepIdentity_2, hx.high a ha, botIdentity_2 f hvImpl]⟩

theorem realEqStep_3 (x : L2Filtration L) {a b : ℝ} (h : a ≤ b) : x.rankMeasure.real (Ico a b) = val (x.step a) - val (x.step b) := by
  rw [← Ici_sdiff_Ici, measureReal_sdiff (Ici_subset_Ici.2 h) measurableSet_Ici, rankMeasure_Ici_eq_val_step, rankMeasure_Ici_eq_val_step]
end ArithmeticProofFramework.ResidueGeometry.DiracSFiniteTheory
