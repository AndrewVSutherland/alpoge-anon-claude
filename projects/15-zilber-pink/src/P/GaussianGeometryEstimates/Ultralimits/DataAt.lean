module

public import P.GaussianGeometryEstimates.Ultralimits.SubfieldLam
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits.OfDistEqIsIsometricSMulTheory
open IndepCondition (valueEqZero_7)

def submoduleInProof_112 (m : ℕ) (ℓ : Nat.Primes) : ℝ := Real.log ℓ / Real.log m

theorem submoduleNonneg (m : ℕ) (ℓ : Nat.Primes) : 0 ≤ submoduleInProof_112 m ℓ := by
  unfold submoduleInProof_112; positivity
theorem factorizationStrictBound {m : ℕ} (ℓ : valueEqZero_7 m) : (0 : ℝ) < m.factorization ℓ.1 := 
  Nat.cast_pos.2 (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1
    ((Nat.support_factorization m).symm ▸ Finset.mem_subtype.1 ℓ.2)))
theorem submodulePos_2 {m : ℕ} (ℓ : valueEqZero_7 m) : 0 < submoduleInProof_112 m ℓ.1 := 
  div_pos (Real.log_pos (Nat.one_lt_cast.2 ℓ.1.2.one_lt)) (Real.log_pos (Nat.one_lt_cast.2
    (ℓ.1.2.one_lt.trans_le (Nat.le_of_mem_primeFactors (Finset.mem_subtype.1 ℓ.2)))))
theorem submoduleEqOne {m : ℕ} (hm : 2 ≤ m) :
    ∑ ℓ : valueEqZero_7 m, submoduleInProof_112 m ℓ.1 * m.factorization ℓ.1 = 1 := by
  simp only [submoduleInProof_112, div_mul_eq_mul_div, mul_comm (Real.log _), ← Finset.sum_div,
    div_eq_one_iff_eq (Real.log_pos (Nat.one_lt_cast.2 hm)).ne']
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization,
    Finset.sum_coe_sort (valueEqZero_7 m) fun ℓ : Nat.Primes => (m.factorization ℓ : ℝ) * Real.log ℓ,
    IndepCondition.valueEqZero_7]
  exact (Finset.sum_subtype_eq_sum_filter fun p => (m.factorization p : ℝ) * Real.log p).trans
    (by rw [Finset.filter_true_of_mem fun p => Nat.prime_of_mem_primeFactors])
def evalIff {m : ℕ} (ℓ : valueEqZero_7 m) : {c : ℝ // 0 < c} :=
  ⟨√(submoduleInProof_112 m ℓ.1 / m.factorization ℓ.1), Real.sqrt_pos.2 (div_pos (submodulePos_2 ℓ) (factorizationStrictBound ℓ))⟩

variable (A : ArithmeticGaussianGeometry)
abbrev IntegralIdentityPrimesCarrier (ℓ : Nat.Primes) : Type := {n ∈ (A.pl ℓ).B | (A.pl ℓ).integralIdentity n = 0}
instance (ℓ : Nat.Primes) : IsCompleteCAT0 (IntegralIdentityPrimesCarrier A ℓ) := (A.pl ℓ).integralIdentityIdentity_5.iccHaveI
def PiLpEvalIffCarrier (m : ℕ) : Type := PiLp 2 fun ℓ : valueEqZero_7 m => metricSpaceDist (evalIff ℓ) (IntegralIdentityPrimesCarrier A ℓ.1)
instance (m : ℕ) : MetricSpace (PiLpEvalIffCarrier A m) :=
  inferInstanceAs (MetricSpace (PiLp 2 fun ℓ : valueEqZero_7 m => metricSpaceDist (evalIff ℓ) (IntegralIdentityPrimesCarrier A ℓ.1)))
instance (m : ℕ) : IsCompleteCAT0 (PiLpEvalIffCarrier A m) :=
  inferInstanceAs (IsCompleteCAT0 (PiLp 2 fun ℓ : valueEqZero_7 m => metricSpaceDist (evalIff ℓ) (IntegralIdentityPrimesCarrier A ℓ.1)))

namespace PiLpEvalIffCarrier
variable {A} {m : ℕ}
def coordImpl (p : PiLpEvalIffCarrier A m) (ℓ : valueEqZero_7 m) : A.X ℓ.1 := (show IntegralIdentityPrimesCarrier A ℓ.1 from WithLp.ofLp p ℓ).1
theorem integralIdentityEqZero_4 (p : PiLpEvalIffCarrier A m) (ℓ : valueEqZero_7 m) : (A.pl ℓ.1).integralIdentity (p.coordImpl ℓ) = 0 := 
  (show IntegralIdentityPrimesCarrier A ℓ.1 from WithLp.ofLp p ℓ).2.2
theorem nMemIntegralIdentity {ℓ : Nat.Primes} {n : A.X ℓ} (h : (A.pl ℓ).integralIdentity n = 0) :
    n ∈ {n ∈ (A.pl ℓ).B | (A.pl ℓ).integralIdentity n = 0} := 
  ⟨A.B_pl_eq_univ ℓ ▸ Set.mem_univ n, h⟩
def mk (n : ∀ ℓ : valueEqZero_7 m, A.X ℓ.1) (h : ∀ ℓ, (A.pl ℓ.1).integralIdentity (n ℓ) = 0) : PiLpEvalIffCarrier A m :=
  WithLp.toLp 2 fun ℓ => (⟨n ℓ, nMemIntegralIdentity (h ℓ)⟩ : IntegralIdentityPrimesCarrier A ℓ.1)
@[simp] theorem coordIdentity_15 (n : ∀ ℓ : valueEqZero_7 m, A.X ℓ.1) (h) (ℓ : valueEqZero_7 m) :
    (mk n h).coordImpl ℓ = n ℓ := rfl
theorem ext {p q : PiLpEvalIffCarrier A m} (h : ∀ ℓ, p.coordImpl ℓ = q.coordImpl ℓ) : p = q := 
  WithLp.ofLp_injective 2 (funext fun ℓ => Subtype.ext (h ℓ))
theorem distEqSubmodule (p q : PiLpEvalIffCarrier A m) :
    dist p q ^ 2 =
      ∑ ℓ : valueEqZero_7 m, submoduleInProof_112 m ℓ.1 / m.factorization ℓ.1 * dist (p.coordImpl ℓ) (q.coordImpl ℓ) ^ 2 := by
  refine (congrArg (· ^ 2) (PiLp.dist_eq_sum (by norm_num) p q)).trans ?_
  simp only [ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, Real.rpow_two]
  rw [Real.sq_sqrt (by positivity)]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  change (√(submoduleInProof_112 m ℓ.1 / m.factorization ℓ.1) * dist (p.coordImpl ℓ) (q.coordImpl ℓ)) ^ 2 = _
  rw [mul_pow, Real.sq_sqrt (div_nonneg (submoduleNonneg _ _) (factorizationStrictBound ℓ).le)]
theorem coordIdentity_13 (p q : PiLpEvalIffCarrier A m) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (ℓ : valueEqZero_7 m) :
    (IsCompleteCAT0.geodesicPoint p q t).coordImpl ℓ = IsCompleteCAT0.geodesicPoint (p.coordImpl ℓ) (q.coordImpl ℓ) t := 
  (congrArg Subtype.val (IsCompleteCAT0.ofLpIdentity p q ht ℓ)).trans
    ((congrArg Subtype.val (IsCompleteCAT0.pIdentityDist (evalIff ℓ)
      (show IntegralIdentityPrimesCarrier A ℓ.1 from WithLp.ofLp p ℓ) (WithLp.ofLp q ℓ) ht)).trans
      ((A.pl ℓ.1).integralIdentityIdentity_5.haveIInProof _ _ ht))
theorem distLeLam_2 (hm : 2 ≤ m) (p q : PiLpEvalIffCarrier A m) :
    ∑ ℓ : valueEqZero_7 m, submoduleInProof_112 m ℓ.1 * dist (p.coordImpl ℓ) (q.coordImpl ℓ) ≤ dist p q := by
  refine le_of_pow_le_pow_left₀ two_ne_zero dist_nonneg ?_
  have := Finset.sq_sum_div_le_sum_sq_div Finset.univ (fun ℓ : valueEqZero_7 m =>
    submoduleInProof_112 m ℓ.1 * dist (p.coordImpl ℓ) (q.coordImpl ℓ)) fun ℓ _ => mul_pos (submodulePos_2 ℓ) (factorizationStrictBound ℓ)
  rw [submoduleEqOne hm, div_one] at this
  refine this.trans_eq ((Finset.sum_congr rfl fun ℓ _ => ?_).trans (distEqSubmodule p q).symm)
  field_simp [(submodulePos_2 ℓ).ne', (factorizationStrictBound ℓ).ne'] <;> ring
def valuationStrictBound (g : subgroupEquiv) (p : PiLpEvalIffCarrier A m) : PiLpEvalIffCarrier A m :=
  mk (fun ℓ => g • p.coordImpl ℓ) fun ℓ => (A.integralIdentityIdentity_3 ℓ.1 g _).1.trans (p.integralIdentityEqZero_4 ℓ)
theorem nIdentity_2 (p : PiLpEvalIffCarrier A m) : valuationStrictBound 1 p = p := 
  PiLpEvalIffCarrier.ext fun ℓ => one_smul subgroupEquiv (p.coordImpl ℓ)
theorem mulIdentity_18 (g h : subgroupEquiv) (p : PiLpEvalIffCarrier A m) : valuationStrictBound (g * h) p = valuationStrictBound g (valuationStrictBound h p) := 
  PiLpEvalIffCarrier.ext fun ℓ => mul_smul g h (p.coordImpl ℓ)
instance : MulAction subgroupEquiv (PiLpEvalIffCarrier A m) where
  smul := valuationStrictBound
  one_smul := nIdentity_2
  mul_smul := mulIdentity_18
@[simp] theorem coordIdentity_2 (g : subgroupEquiv) (p : PiLpEvalIffCarrier A m) (ℓ : valueEqZero_7 m) :
    (g • p).coordImpl ℓ = g • p.coordImpl ℓ := rfl
theorem isometryGt_2 (g : subgroupEquiv) : Isometry fun p : PiLpEvalIffCarrier A m => g • p := 
  Isometry.of_dist_eq fun p q => (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1
    (by simp only [PiLpEvalIffCarrier.distEqSubmodule, coordIdentity_2, _root_.dist_smul])
instance : IsIsometricSMul subgroupEquiv (PiLpEvalIffCarrier A m) := ⟨isometryGt_2⟩
def algebraMapIdentity : PiLpEvalIffCarrier A m := mk (fun _ => L2Point.o) fun ℓ => (A.pl ℓ.1).integralIdentityEqZero
theorem factorizationSubmoduleEq (g : subgroupEquiv) : g • (algebraMapIdentity : PiLpEvalIffCarrier A m) = algebraMapIdentity := 
  PiLpEvalIffCarrier.ext fun ℓ => (A.integralIdentityIdentity_3 ℓ.1 g L2Point.o).2
def isUnitIffEval (y : A.M.F) : PiLpEvalIffCarrier A m :=
  mk (fun ℓ => (A.pl ℓ.1).isUnitIffEval ((m.factorization ℓ.1 : ℝ≥0) • y))
    fun ℓ => ((A.pl ℓ.1).integralIdentityIdentity _ 0).2.1
def b (y : A.M.F) (p : PiLpEvalIffCarrier A m) : ℝ := ∑ ℓ : valueEqZero_7 m, submoduleInProof_112 m ℓ.1 * (A.pl ℓ.1).b y (p.coordImpl ℓ)

variable (hm : 2 ≤ m)

private theorem mulIdentity_823 (ℓ : Nat.Primes) (t : ℝ≥0) (y : A.M.F) (n : A.X ℓ) :
    (A.pl ℓ).b (t • y) n = t * (A.pl ℓ).b y n := by
  rw [← (A.pl ℓ).natAbsEqMul t 0, L2Filtration.natAbsEqX]
include hm in
private theorem submoduleEqPow_3 (a : ℝ) :
    ∑ ℓ : valueEqZero_7 m, submoduleInProof_112 m ℓ.1 / m.factorization ℓ.1 * (m.factorization ℓ.1 * a) ^ 2 = a ^ 2 := by
  rw [← one_mul (a ^ 2), ← submoduleEqOne hm, Finset.sum_mul]
  exact Finset.sum_congr rfl fun ℓ _ => by field_simp [(factorizationStrictBound ℓ).ne'] <;> ring
include hm in
private theorem distBound_26 (y y' : A.M.F) : dist (isUnitIffEval y : PiLpEvalIffCarrier A m) (isUnitIffEval y') ≤ dist y y' := by
  refine le_of_pow_le_pow_left₀ two_ne_zero dist_nonneg ?_
  rw [PiLpEvalIffCarrier.distEqSubmodule, ← submoduleEqPow_3 hm]
  refine Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg
    (((A.pl ℓ.1).integralIdentityIdentity _ _).1.trans ?_) 2) (div_nonneg (submoduleNonneg _ _) (factorizationStrictBound ℓ).le)
  rw [L2Filtration.eqOrNeFieldSimpEq, L2Filtration.eqOrNeFieldSimpEq, RadialMetricAction.distIdentity, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (L2Filtration.distBound_2 (A.pl ℓ.1).totalRank_eq_one y y') (factorizationStrictBound ℓ).le
include hm in
private theorem distIdentity_145 (y : A.M.F) : dist (isUnitIffEval y : PiLpEvalIffCarrier A m) algebraMapIdentity = RadialMetricAction.radius y.shiftByNegFirstMoment := by
  refine (pow_left_inj₀ dist_nonneg (RadialMetricAction.valueNonneg _) two_ne_zero).1 ?_
  rw [PiLpEvalIffCarrier.distEqSubmodule, ← submoduleEqPow_3 hm]
  refine Finset.sum_congr rfl fun ℓ _ => congrArg (_ * · ^ 2) (((A.pl ℓ.1).distIdentity_5 _).trans ?_)
  rw [L2Filtration.eqOrNeFieldSimpEq, RadialMetricAction.valuationIdentity_3, NNReal.coe_natCast]
include hm in
private theorem subLeDist_3 (y y' : A.M.F) (p q : PiLpEvalIffCarrier A m) :
    (b y p - b y' p) - (b y q - b y' q) ≤ dist y y' * dist p q := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (distLeLam_2 hm p q) dist_nonneg)
  simp only [b, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  nlinarith [(le_abs_self _).trans ((((A.pl ℓ.1).integralIdentityIdentity y y').2.2.2.2 _ _ (p.integralIdentityEqZero_4 ℓ)
    (q.integralIdentityEqZero_4 ℓ)).trans (mul_le_mul_of_nonneg_right (L2Filtration.distBound_2 (A.pl ℓ.1).totalRank_eq_one y y')
    dist_nonneg)), submoduleNonneg m ℓ.1]
include hm in
private theorem matrixBound_9 (y z : A.M.F) : RadialMetricAction.conePairing y.shiftByNegFirstMoment z.shiftByNegFirstMoment ≤ b y (isUnitIffEval z : PiLpEvalIffCarrier A m) := by
  rw [← one_mul (RadialMetricAction.conePairing y.shiftByNegFirstMoment z.shiftByNegFirstMoment), ← submoduleEqOne hm, Finset.sum_mul]
  refine Finset.sum_le_sum fun ℓ _ => (mul_assoc _ _ _).trans_le
    (mul_le_mul_of_nonneg_left ?_ (submoduleNonneg _ _))
  rw [← NNReal.coe_natCast, ← RadialMetricAction.matrixIdentity_2, ← L2Filtration.eqOrNeFieldSimpEq]
  exact ((A.pl ℓ.1).matrixEqDist y _).1
include hm in
private theorem distBound_124 (y : A.M.F) (p : PiLpEvalIffCarrier A m) :
    dist p (isUnitIffEval y) ^ 2 ≤ dist p algebraMapIdentity ^ 2 + RadialMetricAction.radius y ^ 2 - 2 * b y p := by
  have := L2Filtration.rBound_2 (A.pl default).totalRank_eq_one y
  refine le_trans ?_
    (by nlinarith [RadialMetricAction.valueNonneg y.shiftByNegFirstMoment] : dist p algebraMapIdentity ^ 2 + RadialMetricAction.radius y.shiftByNegFirstMoment ^ 2 - 2 * b y p ≤ _)
  rw [PiLpEvalIffCarrier.distEqSubmodule, PiLpEvalIffCarrier.distEqSubmodule, ← submoduleEqPow_3 hm, b, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  have := ((A.pl ℓ.1).matrixEqDist ((m.factorization ℓ.1 : ℝ≥0) • y) y).2 _ (p.integralIdentityEqZero_4 ℓ)
  rw [L2Filtration.eqOrNeFieldSimpEq, RadialMetricAction.valuationIdentity_3, mulIdentity_823, NNReal.coe_natCast] at this
  simp only [isUnitIffEval, algebraMapIdentity, coordIdentity_15]
  linear_combination mul_le_mul_of_nonneg_left this (div_nonneg (submoduleNonneg _ _) (factorizationStrictBound ℓ).le) -
    2 * (A.pl ℓ.1).b y (p.coordImpl ℓ) * div_mul_cancel₀ (submoduleInProof_112 m ℓ.1) (factorizationStrictBound ℓ).ne'
private theorem placeEq (g : subgroupEquiv) (y : A.M.F) : (isUnitIffEval (g • y) : PiLpEvalIffCarrier A m) = g • isUnitIffEval y := 
  PiLpEvalIffCarrier.ext fun ℓ => (congrArg (A.pl ℓ.1).isUnitIffEval (A.toGaussianGeometry.subgroupEquivNatAbsEq g _ y).symm).trans
    (A.placeEq ℓ.1 g _ 0 L2Point.o).1
private theorem distSubZero (y : A.M.F) : IsCompleteCAT0.IsGeodesicallyConcave (b y : PiLpEvalIffCarrier A m → ℝ) := by
  intro p q t ht
  simp only [b, Finset.mul_sum, ← Finset.sum_add_distrib, coordIdentity_13 p q ht]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  nlinarith [(A.pl ℓ.1).distSubZero y (p.coordImpl ℓ) (q.coordImpl ℓ) t ht, submoduleNonneg m ℓ.1]
private theorem valueEqZero_54 (y : A.M.F) : b y (algebraMapIdentity : PiLpEvalIffCarrier A m) = 0 := 
  Finset.sum_eq_zero fun ℓ _ => mul_eq_zero_of_right _ ((A.pl ℓ.1).valueEqZero_16 y)
private theorem natAbsEqMul (t : ℝ≥0) (y : A.M.F) (p : PiLpEvalIffCarrier A m) : b (t • y) p = t * b y p := by
  simp only [b, mulIdentity_823, Finset.mul_sum, mul_left_comm]
private theorem sumCongrEq (g : subgroupEquiv) (y : A.M.F) (p : PiLpEvalIffCarrier A m) : b (g • y) (g • p) = b y p := 
  Finset.sum_congr rfl fun ℓ _ => congrArg (submoduleInProof_112 m ℓ.1 * ·) (A.placeEq ℓ.1 g 0 y (p.coordImpl ℓ)).2
end PiLpEvalIffCarrier

def dataAt (m : ℕ) : MetricSpaceCountablePolynomialDep A :=
  { P := PiLpEvalIffCarrier A m, o := .algebraMapIdentity, hOIdentity := PiLpEvalIffCarrier.factorizationSubmoduleEq, ν := PiLpEvalIffCarrier.isUnitIffEval,
    b := PiLpEvalIffCarrier.b }

theorem dataAt_2 {m : ℕ} (hm : 2 ≤ m) : (dataAt A m).ModelCondition := 
  ⟨PiLpEvalIffCarrier.placeEq, PiLpEvalIffCarrier.distBound_26 hm, PiLpEvalIffCarrier.distIdentity_145 hm, PiLpEvalIffCarrier.distSubZero,
    PiLpEvalIffCarrier.valueEqZero_54 (m := m), PiLpEvalIffCarrier.natAbsEqMul, PiLpEvalIffCarrier.sumCongrEq, PiLpEvalIffCarrier.subLeDist_3 hm,
    PiLpEvalIffCarrier.matrixBound_9 hm,
    PiLpEvalIffCarrier.distBound_124 hm⟩
end ArithmeticProofFramework.Ultralimits.OfDistEqIsIsometricSMulTheory
