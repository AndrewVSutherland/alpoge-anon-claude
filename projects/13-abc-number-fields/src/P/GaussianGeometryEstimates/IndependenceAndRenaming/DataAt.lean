import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound
import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegralFinsetSumMeasureBotUnique
import P.GaussianGeometryEstimates.IndependenceAndRenaming.StepCondition
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply
import P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure
import P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership
import P.Framework.SubmoduleSystems.L2Filtrations.CompStep
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
import P.GaussianGeometryEstimates.Ultralimits.SupIdentityBoxEq
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.InlBound
import P.GaussianGeometryMethod.RandomIntegerVariables.ArithmeticElimInr2
import P.GaussianGeometryMethod.RandomIntegerVariables.OfDiscreteIndepFun

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard
open Arithmetic.E (submoduleInProof_16 LocMeasureCondition)

namespace SubmoduleCardCondition

structure MetricSpaceCountablePolynomialDep (A : SubmoduleMaskElimMaskData) (n : ℕ) where
  V : Type
  R : Type
  gramInProof : Fintype V
  gramInProof_2 : DecidableEq V
  gramInProof_3 : Fintype R
  gramInProof_5 : DecidableEq R
  Z : V → submoduleInProof_16
  z : V → ℝ
  w : R → V → A.idealMvPowerSeries
  a : R × Fin n → ℝ≥0
  y : A.M.F
  e : ℝ
  c : ℕ

attribute [local instance] MetricSpaceCountablePolynomialDep.gramInProof MetricSpaceCountablePolynomialDep.gramInProof_2 MetricSpaceCountablePolynomialDep.gramInProof_3 MetricSpaceCountablePolynomialDep.gramInProof_5

variable {A : SubmoduleMaskElimMaskData} {n : ℕ}

def ElimInlInrCondition (K : RealDepData A n) (s : MetricSpaceCountablePolynomialDep A n) (p : subgroupEquiv × (s.V → submoduleInProof_16)) : Prop :=
  LocMeasureCondition (Sum.elim s.Z p.2) (Sum.elim s.z s.z) 0 ∧
    K.subsemiringMvPolynomial (Sum.elim s.Z p.2) (inlInr_4 s.w s.w) (inlInr_5 s.a s.a) (s.y ⊞₂ p.1 • s.y)
      (2 * s.e + 1) 100 (2 * s.c + 1) ∧
    valuationLtOne K.S (inlInr_5 s.a s.a) 0 = √2 * valuationLtOne K.S s.a 0

open Classical in
def comapEqValuation (K : RealDepData A n) (s : MetricSpaceCountablePolynomialDep A n) : subgroupEquiv × (s.V → submoduleInProof_16) :=
  if h : ∃ p, ElimInlInrCondition K s p then h.choose else (1, s.Z)

theorem unfoldInProof_11 {K : RealDepData A n} {s : MetricSpaceCountablePolynomialDep A n} (h : ∃ p, ElimInlInrCondition K s p) :
    ElimInlInrCondition K s (comapEqValuation K s) := by
  unfold comapEqValuation
  split
  · next h' => exact h'.choose_spec
  · contradiction

def next (K : RealDepData A n) (s : MetricSpaceCountablePolynomialDep A n) : MetricSpaceCountablePolynomialDep A n where
  V := s.V ⊕ s.V
  R := s.R ⊕ s.R
  gramInProof := inferInstance
  gramInProof_2 := inferInstance
  gramInProof_3 := inferInstance
  gramInProof_5 := inferInstance
  Z := Sum.elim s.Z (comapEqValuation K s).2
  z := Sum.elim s.z s.z
  w := inlInr_4 s.w s.w
  a := inlInr_5 s.a s.a
  y := s.y ⊞₂ (comapEqValuation K s).1 • s.y
  e := 2 * s.e + 1
  c := 2 * s.c + 1

def dataAt (K : RealDepData A n) (s₀ : MetricSpaceCountablePolynomialDep A n) : ℕ → MetricSpaceCountablePolynomialDep A n
  | 0 => s₀
  | l + 1 => next K (dataAt K s₀ l)

structure SizeCardRepGramData (K : RealDepData A n) (N : ℕ) (g : ℝ) (l : ℕ) (s : MetricSpaceCountablePolynomialDep A n) : Prop where
  hElimGt : LocMeasureCondition s.Z s.z 0
  size : ∀ α, K.realInProof_2 ≤ s.z α
  card : Fintype.card s.V ≤ 2 ^ l * N
  rep : K.subsemiringMvPolynomial s.Z s.w s.a s.y s.e 100 s.c
  err : s.e + 1 = 2 ^ l * (K.erImpl 60 + 1)
  logLeFinrank : s.c + 1 = 2 ^ (l + 1)
  gram : valuationLtOne K.S s.a 0 = √2 ^ l * g

theorem powLeExp {K : RealDepData A n} (hK : K.LamLowDepData) {l : ℕ} (hl : l ≤ K.j₀) :
    2 ^ (l + 1) ≤ 4 * K.Q ^ 42 := by
  have h₁ : 2 ^ l ≤ 2 ^ K.j₀ := Nat.pow_le_pow_right (by norm_num) hl
  rw [pow_succ]
  linarith [hK.depth.2.1]

theorem powBoundPowSucc {K : RealDepData A n} (hK : K.LamLowDepData) (hD : SubmoduleSubgroupEquivCondition_2) {N : ℕ} {g : ℝ} {l : ℕ}
    {s : MetricSpaceCountablePolynomialDep A n} (hl : l < K.j₀) (I : SizeCardRepGramData K N g l s) :
    SizeCardRepGramData K N g (l + 1) (next K s) := by
  have hc : 2 * s.c ≤ K.Q ^ 60 := by
    have h₁ : 2 ^ (l + 1 + 1) ≤ 4 * K.Q ^ 42 := powLeExp hK hl
    have h₂ := hK.powBoundInProof_13 (i := 42) (j := 60) (by norm_num)
    have h₃ : 2 ^ (l + 1 + 1) = 2 * 2 ^ (l + 1) := by rw [pow_succ, mul_comm]
    linarith [I.logLeFinrank]
  obtain ⟨g', Z', elimInProof_171, hrep, transvectionInProof_6⟩ := hD K hK s.Z s.z s.w s.a s.y s.e 100 s.c I.hElimGt I.rep hc
  obtain ⟨h₁, h₂, h₃⟩ := unfoldInProof_11 ⟨(g', Z'), elimInProof_171, hrep, transvectionInProof_6⟩
  refine ⟨h₁, ?_, ?_, h₂, ?_, ?_, ?_⟩
  · rintro (α | α) <;> exact I.size α
  · change Fintype.card (s.V ⊕ s.V) ≤ 2 ^ (l + 1) * N
    rw [Fintype.card_sum, pow_succ]
    linarith [I.card]
  · change 2 * s.e + 1 + 1 = 2 ^ (l + 1) * (K.erImpl 60 + 1)
    rw [pow_succ]
    linear_combination 2 * I.err
  · change 2 * s.c + 1 + 1 = 2 ^ (l + 1 + 1)
    rw [pow_succ 2 (l + 1)]
    linarith [I.logLeFinrank]
  · change valuationLtOne K.S (inlInr_5 s.a s.a) 0 = √2 ^ (l + 1) * g
    rw [h₃, I.gram, pow_succ]
    ring

theorem dataAt_3 {K : RealDepData A n} (hK : K.LamLowDepData) (hD : SubmoduleSubgroupEquivCondition_2) {N : ℕ} {g : ℝ} {s₀ : MetricSpaceCountablePolynomialDep A n}
    (h₀ : SizeCardRepGramData K N g 0 s₀) : ∀ l ≤ K.j₀, SizeCardRepGramData K N g l (dataAt K s₀ l)
  | 0, _ => h₀
  | l + 1, hl => powBoundPowSucc hK hD hl (dataAt_3 hK hD h₀ l (Nat.le_of_succ_le hl))

theorem submoduleConditionLePow {K : RealDepData A n} (hK : K.LamLowDepData) (hM : ArithmeticCondition_8) (hB : SubmoduleCardCondition_5) (hR : FamDistCondition)
    {N : ℕ} (hN : N ≤ K.Q ^ 15 * 2 ^ K.r) {g : ℝ} {l : ℕ} {s : MetricSpaceCountablePolynomialDep A n} (hl : l ≤ K.j₀)
    (I : SizeCardRepGramData K N g l s) :
    K.SubmoduleCondition_8 (K.Q ^ 43) s.y ∧ radius s.y.shiftByNegFirstMoment ≤ √2 ^ l * g + 2 ^ l * (2 * K.erImpl 60) := by
  have h₄ := powLeExp hK hl
  have indepInProof_50 := hK.powBoundInProof_13 (i := 42) (j := 43) (by norm_num)
  have hPowBoundIdentity_6 := hK.powBoundInProof_13 (i := 42) (j := 59) (by norm_num)
  have hPowBoundIdentity_4 := hK.powBoundInProof_13 (i := 57) (j := 60) (by norm_num)
  have hcnt := I.logLeFinrank
  refine ⟨(hM K hK).mono s.c _ s.y I.rep.1 (by linarith), ?_⟩
  have hcard : Fintype.card s.V ≤ K.Q ^ 60 * 2 ^ K.r := by
    have h₁ : 2 ^ l ≤ 2 ^ K.j₀ := Nat.pow_le_pow_right (by norm_num) hl
    calc Fintype.card s.V ≤ 2 ^ l * N := I.card
      _ ≤ 2 ^ K.j₀ * (K.Q ^ 15 * 2 ^ K.r) := Nat.mul_le_mul h₁ hN
      _ ≤ 2 * K.Q ^ 42 * (K.Q ^ 15 * 2 ^ K.r) := Nat.mul_le_mul_right _ hK.depth.2.1
      _ = 2 * K.Q ^ 57 * 2 ^ K.r := by ring
      _ ≤ K.Q ^ 60 * 2 ^ K.r := Nat.mul_le_mul_right _ (by linarith [Nat.zero_le (K.Q ^ 57)])
  have hfam := ((hB K hK).1 s.Z s.z 10 I.hElimGt I.size hcard (by norm_num)).1
  have sqrtLog_7 := (hR K hK s.Z s.w s.a s.a s.y s.y s.e s.e 100 100 s.c s.c hfam I.rep I.rep
    (by norm_num) (by norm_num) (by linarith)).2.2.1
  have torsionPoints_2 := hK.oneBound_7 (i := 60) le_rfl
  have h2 : (0 : ℝ) ≤ 2 ^ l := by positivity
  have hmul := mul_le_mul_of_nonneg_left torsionPoints_2 h2
  have hErrBound := I.err
  rw [I.gram] at sqrtLog_7
  linarith [(abs_sub_le_iff.1 sqrtLog_7).1]

end SubmoduleCardCondition

open SubmoduleCardCondition BlockCopies in
theorem hsizeHcard : DepConditionCondition := by
  intro hM _ hB hR hD A n K hK 𝒜 σ _ _ _ _ Z z w a y elimInProof_171 hsize hcard hrep
  let s₀ : MetricSpaceCountablePolynomialDep A n := ⟨𝒜, σ, inferInstance, inferInstance, inferInstance, inferInstance,
    Z, z, w, a, y, K.erImpl 60, 1⟩
  have h₀ : SizeCardRepGramData K (K.Q ^ 15 * 2 ^ K.r) (valuationLtOne K.S a 0) 0 s₀ :=
    ⟨elimInProof_171, hsize, by simpa using hcard, hrep, by simp [s₀], by simp [s₀], by simp [s₀]⟩
  refine ⟨fun l => (dataAt K s₀ l).y, fun l => (comapEqValuation K (dataAt K s₀ l)).1, rfl, fun _ => rfl, ?_⟩
  intro l hl
  exact submoduleConditionLePow hK hM hB hR le_rfl hl (dataAt_3 hK hD h₀ l hl)

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

end

section

open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open Arithmetic.E.RuleSystemTransfer (depInProof_3 eNNRealIdentity)
open Arithmetic.E (submoduleInProof_16 subalgebraMvPolynomial submoduleInProof_21)
open ArithmeticProofFramework RadialMetricAction

private theorem negAddRevEq_2 {L : Type*} [CompleteRankLattice L] (u v : L2Filtration L) : u.shiftByNegFirstMoment ⊞₂ v.shiftByNegFirstMoment = (u ⊞₂ v).shiftByNegFirstMoment := by
  rw [L2Filtration.shiftByNegFirstMoment, L2Filtration.shiftByNegFirstMoment, L2Filtration.shiftByNegFirstMoment, L2Filtration.natAbsIdentity_2, RadialMetricAction.boxMidIdentityEq, L2Filtration.natAbsIdentity_2, RadialMetricAction.boxMidIdentityEq,
    L2Filtration.natAbsIdentity, L2Filtration.addIdentity, neg_add_rev]

private theorem powBoundInProof_301 {a v e s k δ : ℝ} (a0 : 0 ≤ a) (v0 : 0 ≤ v) (e0 : 0 ≤ e) (e1 : e ≤ 1)
    (mvPolynomialInProof : 0 ≤ k)
    (δ0 : 0 ≤ δ) (hv2Impl : v ^ 2 = a ^ 2 + k ^ 2 * e ^ 2 + 2 * (k * s)) (hcs : s ≤ e * a) :
    -a ^ 2 + δ * a + v * a + δ * v ≤ k * s + k ^ 2 / 2 + δ * (2 * a + k) := by
  have mulIdentity_8 : k * s ≤ k * (e * a) := mul_le_mul_of_nonneg_left hcs mvPolynomialInProof
  have h1 : v ^ 2 ≤ (a + k * e) ^ 2 := by nlinarith
  have finsuppStrictBound : 0 ≤ a + k * e := add_nonneg a0 (mul_nonneg mvPolynomialInProof e0)
  have h2 : v ≤ a + k * e := by nlinarith
  have castHomIdentity : k * e ≤ k := mul_le_of_le_one_right mvPolynomialInProof e1
  have he2Impl : k ^ 2 * e ^ 2 ≤ k ^ 2 := mul_le_of_le_one_right (sq_nonneg k) (pow_le_one₀ e0 e1)
  have hOneLeMul_7 : δ * v ≤ δ * (a + k) := mul_le_mul_of_nonneg_left (by linarith) δ0
  nlinarith [sq_nonneg (v - a)]

theorem hdistLog : DepConditionHeightTransferCondition := by
  intro A C J δ X Y q Λ p x T R k hB hR hk hx hxR hT hΛ hp hJImpl hδ hdist hb hX hY
  show (k : ℝ) * A.polynomialInProof_2 q p T ≤ X + Y + C * R * Real.log (2 * R) +
    J * (k * conePairing (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment x.shiftByNegFirstMoment + (k : ℝ) ^ 2 / 2 + δ * (2 * radius x.shiftByNegFirstMoment + k))
  have hX' : -A.logInProof_2 q Λ (x ⊞₂ (k : ℝ≥0) • L2Filtration.ofLatticeElement T) ≤ X := hX
  have hY' : A.logInProof_2 q Λ x ≤ Y := hY
  have hLogEqHdist : Real.log q * dist p Λ ≤ J * (radius x.shiftByNegFirstMoment + δ) := hdist
  have hb' : Real.log q * (A.natDegreeNeEval_2 q).b x Λ + J * radius x.shiftByNegFirstMoment ^ 2 - δ * J * radius x.shiftByNegFirstMoment ≤
      Real.log q * (A.natDegreeNeEval_2 q).b x p := by
    rw [← matrixEqPow]; exact hb
  have hI : A.RangeStepCondition ((k : ℝ≥0) • L2Filtration.ofLatticeElement T) := (SubmoduleMaskElimMaskData.RangeStepCondition.adjoinEqTop hT).smul _
  have hIR : BinaryForms.IsIntegerStepWithin ((k : ℝ≥0) • L2Filtration.ofLatticeElement T) R :=
    ((Ultralimits.InfLeSupIsModularLatticeTheory.ceilNonposCastOne T).smul k).mono (by simpa using hk)
  have hind : A.logInProof_2 q p ((k : ℝ≥0) • L2Filtration.ofLatticeElement T) = -((k : ℝ) * A.polynomialInProof_2 q p T) := by
    rw [hB.ind q p T (k : ℝ≥0) hp, NNReal.coe_natCast]
  have prodMulDistribHprod : A.logInProof_2 q p (x ⊞₂ (k : ℝ≥0) • L2Filtration.ofLatticeElement T) ≤
      A.logInProof_2 q p x + A.logInProof_2 q p ((k : ℝ≥0) • L2Filtration.ofLatticeElement T) + C * R * Real.log (2 * R) :=
    hB.box q p x ((k : ℝ≥0) • L2Filtration.ofLatticeElement T) R hp hR hx hI hxR hIR
  have hlip : |A.logInProof_2 q p (x ⊞₂ (k : ℝ≥0) • L2Filtration.ofLatticeElement T) - A.logInProof_2 q Λ (x ⊞₂ (k : ℝ≥0) • L2Filtration.ofLatticeElement T)| ≤
      Real.log q * (radius (x ⊞₂ (k : ℝ≥0) • L2Filtration.ofLatticeElement T).shiftByNegFirstMoment * dist p Λ) :=
    (hB.evalBoundInProof q p Λ hp hΛ).2.1 _
  have hAbsLeIdentity := (abs_le.1 hlip).1
  have hxp : A.logInProof_2 q p x = A.logInProof_2 q Λ x + Real.log q * ((A.natDegreeNeEval_2 q).b x Λ - (A.natDegreeNeEval_2 q).b x p) := by
    unfold SubmoduleMaskElimMaskData.logInProof_2; ring
  have e1 : radius (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment ≤ 1 := by
    have hm : ArithmeticProofFramework.totalRank (A.M.Sub Unit) = 1 := A.eNNRealLeMetric
    have existsComputableEffectiveCase := (Ultralimits.InfLeSupIsModularLatticeTheory.ceilNonposCastOne (M := A.M) T).existsComputableEffectiveCase.filterLeB
        (Nat.cast_nonneg _) hm.le
    exact (L2Filtration.rBound_2 hm _).trans (by simpa using existsComputableEffectiveCase)
  have hV : (x ⊞₂ (k : ℝ≥0) • L2Filtration.ofLatticeElement T).shiftByNegFirstMoment = x.shiftByNegFirstMoment ⊞₂ (k : ℝ≥0) • (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment := by
    rw [← negAddRevEq_2, L2Filtration.eqOrNeFieldSimpEq]
  have hv2Impl : radius (x ⊞₂ (k : ℝ≥0) • L2Filtration.ofLatticeElement T).shiftByNegFirstMoment ^ 2 =
      radius x.shiftByNegFirstMoment ^ 2 + (k : ℝ) ^ 2 * radius (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment ^ 2 + 2 *
              ((k : ℝ) * conePairing (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment x.shiftByNegFirstMoment) := by
    rw [hV, powEqMatrix, valuationIdentity_3, matrixIdentity_2, matrixIdentity x.shiftByNegFirstMoment, NNReal.coe_natCast, mul_pow]
  have hcs : conePairing (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment x.shiftByNegFirstMoment ≤ radius x.shiftByNegFirstMoment * radius (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment :=
    (le_abs_self _).trans ((matrixLeMul _ _).trans_eq (mul_comm _ _))
  set a := radius x.shiftByNegFirstMoment
  set v := radius (x ⊞₂ (k : ℝ≥0) • L2Filtration.ofLatticeElement T).shiftByNegFirstMoment
  set e := radius (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment
  set s := conePairing (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment x.shiftByNegFirstMoment
  have a0 : 0 ≤ a := valueNonneg _
  have v0 : 0 ≤ v := valueNonneg _
  have e0 : 0 ≤ e := valueNonneg _
  have mvPolynomialInProof : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have key := powBoundInProof_301 a0 v0 e0 e1 mvPolynomialInProof hδ hv2Impl (by rw [mul_comm]; exact hcs)
  have hMulLeMulOfNonnegLeftIdentity_17 := mul_le_mul_of_nonneg_left key hJImpl
  have hRangeNotMem := mul_le_mul_of_nonneg_left hLogEqHdist v0
  have hLamIdentity_2 : A.logInProof_2 q p x ≤ Y - J * a ^ 2 + δ * J * a := by linarith
  have hVleImpl : -A.logInProof_2 q p (x ⊞₂ (k : ℝ≥0) • L2Filtration.ofLatticeElement T) ≤ X + v * (J * (a + δ)) := by linarith
  have argumentInProof_22 : (k : ℝ) * A.polynomialInProof_2 q p T ≤
      A.logInProof_2 q p x - A.logInProof_2 q p (x ⊞₂ (k : ℝ≥0) • L2Filtration.ofLatticeElement T) + C * R * Real.log (2 * R) := by
        linarith
  linarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open Arithmetic.E.RuleSystemTransfer (depInProof_3 eNNRealIdentity)
open Arithmetic.E (submoduleInProof_16 subalgebraMvPolynomial submoduleInProof_21)
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction

private theorem cardPosIdentity_2 {A : SubmoduleMaskElimMaskData} (g : subgroupEquiv) (T : A.M.Sub Unit) :
    A.toMassActSubmoduleSystemChainData.actFiltration g (L2Filtration.ofLatticeElement T) = L2Filtration.ofLatticeElement (A.cardPos_2 g T) := by
  refine L2Filtration.ext (funext fun a => ?_)
  rw [A.toMassActSubmoduleSystemChainData.stepEqAct]
  simp only [L2Filtration.stepEqBot_2]
  split_ifs <;> simp [SubmoduleMaskElimMaskData.cardPos_2]

private theorem natAbsEq {A : SubmoduleMaskElimMaskData} (g : subgroupEquiv) (y : A.M.F) :
    A.toMassActSubmoduleSystemChainData.actFiltration g y.shiftByNegFirstMoment = (A.toMassActSubmoduleSystemChainData.actFiltration g y).shiftByNegFirstMoment := by
  show A.toMassActSubmoduleSystemChainData.actFiltration g (y.shift (-y.firstMoment)) =
    (A.toMassActSubmoduleSystemChainData.actFiltration g y).shift (-(A.toMassActSubmoduleSystemChainData.actFiltration g y).firstMoment)
  rw [A.toMassActSubmoduleSystemChainData.natAbsIdentity_3, A.toMassActSubmoduleSystemChainData.subgroupEquivMatrixEq]

private theorem sIdentity_38 {A : SubmoduleMaskElimMaskData} (g : subgroupEquiv) (S : A.M.Sub Unit) : A.cardPos_2 g (A.cardPos_2 g⁻¹ S) = S := by
  simp only [SubmoduleMaskElimMaskData.cardPos_2]
  rw [← A.arithmeticActionImpl.mul g g⁻¹ Unit S, mul_inv_cancel, A.arithmeticActionImpl.one]

theorem hxSub : DepConditionHeightTransferCondition_7 := by
  intro A C J c toFunFinsupp eL eg q Λ p g x x' S K mapDomainEqDegree hS hK hp hJImpl hc hx' hU hL hg
  have hm : ArithmeticProofFramework.totalRank (A.M.Sub Unit) = 1 := A.eNNRealLeMetric
  have extInProof_4 : A.cardPos_2 g (A.cardPos_2 g⁻¹ S) = S := sIdentity_38 g S
  have hArithmeticActionIdentity_2 : A.SubGenBotBotMemCases (A.cardPos_2 g⁻¹ S) := hS.arithmeticActionImpl g⁻¹
  have univPiFinset := (mapDomainEqDegree.fromColsBound q p S K hS hK).2
  have hInlIdentity_22 := hU (S ⊔ K) (Or.inl rfl)
  have hInrIdentity_27 := hU (S ⊓ K) (Or.inr rfl)
  have hXIdentity_3 := hL K
  have hCardPosIdentity := hL (A.cardPos_2 g⁻¹ S)
  have hEvalIdentityIdentity_3 := (mapDomainEqDegree.inv q g p).1 _ hArithmeticActionIdentity_2
  have hEvalIdentityIdentity_2 := (mapDomainEqDegree.inv q g Λ).1 _ hArithmeticActionIdentity_2
  rw [extInProof_4] at hEvalIdentityIdentity_3 hEvalIdentityIdentity_2
  have hgp : (A.natDegreeNeEval_2 q).integralIdentity (g • p) = 0 := by rw [(A.integralIdentityIdentity_3 q g p).1]; exact hp
  have t2 := (mapDomainEqDegree.evalBoundInProof q (g • p) p hgp hp).1 S
  have hCLeMax := (abs_le.1 t2).2
  have e1 : ∀ T : A.M.Sub Unit, conePairing (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment x.shiftByNegFirstMoment = conePairing (L2Filtration.ofLatticeElement T) x - val T * x.firstMoment :=
      fun T => by
    rw [L2Filtration.matrixIdentity_23 hm, L2Filtration.matrixIdentityEq]
  have hMatrixIdentity_30 : conePairing (L2Filtration.ofLatticeElement (A.cardPos_2 g⁻¹ S)).shiftByNegFirstMoment x.shiftByNegFirstMoment = conePairing (L2Filtration.ofLatticeElement S) (g • x) - val S * x.firstMoment := by
    rw [← A.toMassActSubmoduleSystemChainData.matrixIdentity_34 g, natAbsEq, natAbsEq, cardPosIdentity_2, extInProof_4, L2Filtration.matrixIdentity_23 hm,
        L2Filtration.matrixIdentityEq,
      A.toMassActSubmoduleSystemChainData.subgroupEquivMatrixEq]
    rfl
  have existsDerivation_6 := L2Filtration.matrixLeMul_2 (le_sup_right : K ≤ S ⊔ K) hc
  have matrixMembership_6 := L2Filtration.mulLeMatrix_2 (inf_le_left : S ⊓ K ≤ S) hx'
  have n1 := matrixLeDist (L2Filtration.ofLatticeElement S) x' x
  have n2Impl := matrixLeDist (L2Filtration.ofLatticeElement (S ⊓ K)) x x'
  have toNNRealSubmodule := matrixLeDist (L2Filtration.ofLatticeElement S) x (g • x)
  have b1Impl := ArithmeticProofFramework.ResidueGeometry.ExpectSumCommExpectConstTheory.oneBound_3 hm S
  have b2Impl := ArithmeticProofFramework.ResidueGeometry.ExpectSumCommExpectConstTheory.oneBound_3 hm (S ⊓ K)
  have d1 : radius (L2Filtration.ofLatticeElement S) * dist x' x ≤ dist x x' := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg b1Impl
  have d2 : radius (L2Filtration.ofLatticeElement (S ⊓ K)) * dist x x' ≤ dist x x' := mul_le_of_le_one_left dist_nonneg b2Impl
  have d3 : radius (L2Filtration.ofLatticeElement S) * dist x (g • x) ≤ dist (g • x) x := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg b1Impl
  have hmodImpl : val (S ⊔ K) * x.firstMoment + val (S ⊓ K) * x.firstMoment = val S * x.firstMoment + val K * x.firstMoment := by
    rw [← add_mul, ← add_mul, RealValuedLattice.val_sup_add_val_inf]
  have hrel := RealValuedLattice.relEqSub_2 S K
  have hB : conePairing (L2Filtration.ofLatticeElement (S ⊔ K)).shiftByNegFirstMoment x.shiftByNegFirstMoment + conePairing (L2Filtration.ofLatticeElement (S ⊓ K)).shiftByNegFirstMoment x.shiftByNegFirstMoment - conePairing
      (L2Filtration.ofLatticeElement K).shiftByNegFirstMoment x.shiftByNegFirstMoment -
      conePairing (L2Filtration.ofLatticeElement (A.cardPos_2 g⁻¹ S)).shiftByNegFirstMoment x.shiftByNegFirstMoment ≤
               c * RealValuedLattice.rel S K + (dist (g • x) x + 2 * dist x x') := by
    rw [e1, e1, e1, hMatrixIdentity_30, hrel]
    linarith
  have hJB := mul_le_mul_of_nonneg_left hB hJImpl
  linarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits
open Arithmetic.E (submoduleInProof_16 LocMeasureCondition DependsOnMeasureCondition)
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

private theorem leOfEq {β : Type} [Fintype β] {V : β → submoduleInProof_16} {w : β → ℝ} {I : Finset MixedAlphabetIndex}
    (h : DependsOnMeasureCondition V w I) : LocMeasureCondition V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, valueEqZero_39])⟩

private theorem filterBound_6 {A : SubmoduleMaskElimMaskData} {n : ℕ} {K : RealDepData A n} (hK : K.LamLowDepData) {σ : Type} {z : σ → ℝ}
    (hz : ∀ α, K.realInProof_2 ≤ z α) (l : σ × K.C) : K.realInProof_2 ≤ K.filterInProof_4 z l := by
  have hI : (l.2.card : ℝ) ≤ K.r := by
    exact_mod_cast (Finset.card_le_univ l.2).trans_eq (Fintype.card_fin _)
  have hoff : 0 ≤ cardInProof_18 K.x l.2 :=
    mul_nonneg (mul_nonneg zero_le_two hK.logDetEqMax.2.2.2.2.2) (sub_nonneg.2 hI)
  exact (hz l.1).trans (le_add_of_nonneg_right hoff)

theorem varArithmeticDep_6 : DepConditionHeightTransferCondition_2 := by
  intro liouvilleInProof liouvilleInProof_45 liouvilleInProof_26 existsMatrixDiagonal A n ι _ _ K dep τ hstdImpl hshapeImpl
  obtain ⟨unfoldMeasure, -, -, -, -, -, -, boxMeasureIdentity, derivationDetLaw, -⟩ := Arithmetic.E.arithmeticElimInr
  have bGt := liouvilleInProof K dep τ hstdImpl.num hshapeImpl
  obtain ⟨hDepInl, I₁, -, hIndepEqMono⟩ := boxMeasureIdentity (∅ : Finset MixedAlphabetIndex) (K.filterInProof_4 (logHeightLeFinrank_2 K dep ∘ Sum.inl))
  obtain ⟨hHdisjDep, I₂, hdisj, ratFunc_85⟩ := boxMeasureIdentity I₁ (K.filterInProof_4 (logHeightLeFinrank_2 K dep ∘ Sum.inr))
  have hDepIdentity_8 := derivationDetLaw hDepInl (K.filterInProof_4 (logHeightLeFinrank_2 K dep ∘ Sum.inl)) 0 0 hHdisjDep (fun _ _ => 0)
    (K.filterInProof_4 (logHeightLeFinrank_2 K dep ∘ Sum.inr)) (fun _ => 0) I₁ I₂ ratFunc_85 hdisj (by intro b x y h; rfl) hIndepEqMono.1
    (leOfEq hIndepEqMono) (fun _ => le_rfl) (by simp [ArithmeticProofFramework.ResidueGeometry.eventProbability])
  set Z : toLexInProof K dep × K.C → submoduleInProof_16 := Sum.elim hDepInl hHdisjDep ∘ Equiv.sumProdDistrib _ _ _ with hZImpl
  have elimInProof_171 : LocMeasureCondition Z (K.filterInProof_4 (logHeightLeFinrank_2 K dep)) 0 := by
    have := unfoldMeasure _ _ _ hDepIdentity_8 (Equiv.sumProdDistrib (DepMatrixCarrier K dep) (matrixInProof_2 dep) K.C).toEmbedding
    convert this using 1
    · funext l ω
      rcases l with ⟨x | x, c⟩ <;> simp [hZImpl]
    · funext l
      rcases l with ⟨x | x, c⟩ <;> rfl
    · simp
  have hElimIdentity_7 : LocMeasureCondition (Z ∘ Prod.map Sum.inl id) (K.filterInProof_4 (logHeightLeFinrank_2 K dep ∘ Sum.inl)) 0 :=
    unfoldMeasure _ _ _ elimInProof_171 ⟨Prod.map Sum.inl id, Sum.inl_injective.prodMap Function.injective_id⟩
  have hElimIdentity_9 : LocMeasureCondition (Z ∘ Prod.map (algebraMapIdentity K dep τ) id) (K.filterInProof_4 (logHeightLeFinrank_2 K dep ∘ algebraMapIdentity K dep τ)) 0 :=
    unfoldMeasure _ _ _ elimInProof_171 ⟨Prod.map (algebraMapIdentity K dep τ) id, bGt.injectiveInProof_2.prodMap Function.injective_id⟩
  obtain ⟨y₀, -, hy₀, -⟩ := liouvilleInProof_45 K hstdImpl (Z ∘ Prod.map Sum.inl id) (logHeightLeFinrank_2 K dep ∘ Sum.inl) (rangeInclusionDep K dep τ)
    hElimIdentity_7 (fun x => (bGt.size (.inl x)).1) bGt.card.2.1 bGt.sum.1
  obtain ⟨yp, hFilterGt, hyp, -⟩ := liouvilleInProof_45 K hstdImpl Z (logHeightLeFinrank_2 K dep) (depInProof_5 K dep τ) elimInProof_171
    (fun x => (bGt.size x).1) bGt.card.1 bGt.sum.2.1
  have hIntIdentity_2 : ∀ α : matrixInProof_2 dep, K.CardNatAbsCondition (IntMetricSpaceMulActionDepClass.int α) ((logHeightLeFinrank_2 K dep ∘ algebraMapIdentity K dep τ) α) := fun α => by
    rw [← bGt.kind.2 α]
    exact (bGt.size _).1
  choose Θ hΘ using fun ω => liouvilleInProof_45 K hstdImpl (Z ∘ Prod.map (algebraMapIdentity K dep τ) id) (logHeightLeFinrank_2 K dep ∘ algebraMapIdentity K dep τ)
    (polynomialMvPolynomial K dep τ ω) hElimIdentity_9 hIntIdentity_2 bGt.card.2.2 (bGt.sum.2.2 ω)
  have ha0 : ∀ x : toLexInProof K dep × Fin n, x.1 ∉ Set.range Sum.inl → aevalEqCoeff K dep τ x = 0 := by
    rintro ⟨x | x, j⟩ h
    · exact absurd ⟨x, rfl⟩ h
    · rfl
  have hDepIdentity_10 : K.subsemiringMvPolynomial Z (K.mvPolynomialIffEval _) (aevalEqCoeff K dep τ) y₀ (K.erImpl 60) 100 1 :=
    liouvilleInProof_26 K hstdImpl.num Sum.inl Z _ _ _ _ _ _ elimInProof_171.1 Sum.inl_injective (fun _ => rfl)
      (fun _ _ => rfl) ha0 hy₀
  have hcard : Fintype.card (toLexInProof K dep × K.C) ≤ K.Q ^ 15 * 2 ^ K.r := by
    rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ bGt.card.1
  obtain ⟨U, h, hU⟩ := existsMatrixDiagonal K hstdImpl.num Z (K.filterInProof_4 (logHeightLeFinrank_2 K dep)) (K.mvPolynomialIffEval _) (aevalEqCoeff K dep τ) y₀ elimInProof_171
    (filterBound_6 hstdImpl.num fun x => (bGt.size x).2) hcard hDepIdentity_10
  exact ⟨{
    I := I₁
    I' := I₂
    Z := Z
    y₀ := y₀
    yp := yp
    Θ := Θ
    U := U
    h := h
    disjointSpan := hdisj
    dependsOnInl := fun x c => hIndepEqMono.1 (x, c)
    dependsOnInr := fun x c => ratFunc_85.1 (x, c)
    hElimGt := elimInProof_171
    depFilter := hElimIdentity_9
    inlDep := hy₀
    depInProof_9 := hDepIdentity_10
    toPDet := ⟨hFilterGt, hyp⟩
    depMatrix := fun ω => (hΘ ω).2.1
    depInProof_16 := fun ω => liouvilleInProof_26 K hstdImpl.num (algebraMapIdentity K dep τ) Z _ _ _ _ _ _ elimInProof_171.1 bGt.injectiveInProof_2
      bGt.kind.2 (bGt.hDepIdentity ω).1 (bGt.hDepIdentity ω).2 (hΘ ω).2.1
    existsMatrixDiagonal := hU }⟩

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

end
