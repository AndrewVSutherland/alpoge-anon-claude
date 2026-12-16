module

public import P.CellFunctionalCalculus.CellStabilisers.CellStab
import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe
import P.CellFunctionalCalculus.CellStabilisers.IteratedPreimage
import P.CellFunctionalCalculus.CellStabilisers.Closed

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

namespace MatrixZModCondition
variable (m : MatrixZModCondition M)
def twoNeZeroSub (k : ℕ) : SubalgebraEndIdemSupportIdentityData_2 M := (m.existsStepStab two_ne_zero k).choose
def stabInProof_16 (k : ℕ) (φ : mvPolynomialMatrix M) : mvPolynomialMatrix M := ((m.twoNeZeroSub k).existsSpanUniv fun i => (m.twoNeZeroSub k).π i * φ).choose
def subInProof_117 (k : ℕ) (S : M.Sub Unit) : M.Sub Unit := ⨆ i, (S ⊓ (m.twoNeZeroSub k).oneLeFinrank i).subInProof_3 ((m.twoNeZeroSub k).π i)
def StabStepCondition (φ φ₀ : mvPolynomialMatrix M) : Prop :=
  (∀ a, Stab φ (m.up.step a)) ∧ Tendsto (fun k => FiniteMassSubmoduleSystem.finrankLeMinpoly (m.stabInProof_16 k φ - φ₀)) atTop (𝓝 0)
def TendstoStepCondition (x x₀ : M.F) : Prop :=
  ∀ a, Tendsto (fun k => RealValuedLattice.rankDistance (m.subInProof_117 k (x.step a)) (x₀.step a)) atTop (𝓝 0)

variable {m} {φ ψ φ₀ matrixInProof_953 : mvPolynomialMatrix M} {x y x₀ y₀ : M.F} {S T : M.Sub Unit} {k : ℕ} {c : ℝ}

private theorem stepIdentity_69 (m : MatrixZModCondition M) (k : ℕ) (i : ℤ) : (m.twoNeZeroSub k).oneLeFinrank i = m.up.step (i / 2 ^ k) := by
  simpa [twoNeZeroSub] using (m.existsStepStab two_ne_zero k).choose_spec.2.2.1 i
private theorem stepBoundInProof_59 (m : MatrixZModCondition M) (k : ℕ) (i : ℤ) :
    (m.twoNeZeroSub k).valuationStrictBound_2 i ≤ m.totalDegreeIffEval.step (-(i / 2 ^ k)) := by
  rw [show (m.twoNeZeroSub k).valuationStrictBound_2 i = _ from (m.existsStepStab two_ne_zero k).choose_spec.2.2.2 i]
  exact iSup₂_le fun b hb => m.totalDegreeIffEval.anti (by push_cast at hb ⊢; exact hb.le)
private theorem stabInProof_8 (h : ∀ a, Stab φ (m.up.step a)) (k : ℕ) (i : ℤ) :
    Stab φ ((m.twoNeZeroSub k).oneLeFinrank i) := by
  rw [stepIdentity_69]; exact h _
private theorem stabInProof_23 (h : m.MeasurableSetCellCondition S) (k : ℕ) (i : ℤ) : Stab ((m.twoNeZeroSub k).π i) S := by
  rw [show (m.twoNeZeroSub k).π i = _ from (m.existsStepStab two_ne_zero k).choose_spec.1 i]; exact stabInProof h _
private theorem subEq_3 (m : MatrixZModCondition M) (k : ℕ) (φ : mvPolynomialMatrix M) :
    m.stabInProof_16 k φ = IciIciInterIioTheory.stabInProof_16 (m.twoNeZeroSub k) φ := rfl
private theorem stabEq_3 (m : MatrixZModCondition M) (k : ℕ) (S : M.Sub Unit) :
    m.subInProof_117 k S = IciIciInterIioTheory.subInProof_117 (m.twoNeZeroSub k) S := rfl

theorem iSupMonoSubmoduleSystemLe_3 (h : S ≤ T) : m.subInProof_117 k S ≤ m.subInProof_117 k T :=
  IciIciInterIioTheory.iSupMonoSubmoduleSystemLe_3 _ h

theorem StabStepCondition.ackMembership : m.StabStepCondition 1 1 :=
  ⟨fun _ => Stab.ackMembership _, by simp [subEq_3, IciIciInterIioTheory.oneIdentity_63, FiniteMassSubmoduleSystem.iffSubIffSub_2]⟩

private theorem StabStepCondition.aevalIff : m.StabStepCondition 0 0 :=
  ⟨fun _ => Stab.aevalIff _, by simp [subEq_3, IciIciInterIioTheory.stabEqZero, FiniteMassSubmoduleSystem.iffSubIffSub_2]⟩

theorem StabStepCondition.mul (h : m.StabStepCondition φ φ₀) (h' : m.StabStepCondition ψ matrixInProof_953) : m.StabStepCondition (φ * ψ) (φ₀ * matrixInProof_953) := by
  refine ⟨fun a => (h.1 a).mul (h'.1 a), squeeze_zero (fun _ => FiniteMassSubmoduleSystem.valueNonneg_36 _) (fun k => ?_)
    (by simpa using h.2.add h'.2)⟩
  rw [subEq_3, IciIciInterIioTheory.mulIdentity_320 (stabInProof_8 h.1 k) (stabInProof_8 h'.1 k),
    show ∀ a b c d : mvPolynomialMatrix M, a * b - c * d = (a - c) * b + c * (b - d) from fun a b c d => by
      simp only [sub_mul, mul_sub]; abel]
  exact (FiniteMassSubmoduleSystem.addLeS _ _).trans (add_le_add (FiniteMassSubmoduleSystem.mulBoundInProof_19 _ _).1 (FiniteMassSubmoduleSystem.mulBoundInProof_19 _ _).2)

private theorem StabStepCondition.add (h : m.StabStepCondition φ φ₀) (h' : m.StabStepCondition ψ matrixInProof_953) : m.StabStepCondition (φ + ψ) (φ₀ + matrixInProof_953) := by
  refine ⟨fun a => (h.1 a).add (h'.1 a), squeeze_zero (fun _ => FiniteMassSubmoduleSystem.valueNonneg_36 _) (fun k => ?_)
    (by simpa using h.2.add h'.2)⟩
  rw [subEq_3, IciIciInterIioTheory.addIdentity_198, add_sub_add_comm]
  exact FiniteMassSubmoduleSystem.addLeS _ _

private theorem StabStepCondition.smul (c : K) (h : m.StabStepCondition φ φ₀) : m.StabStepCondition (c • φ) (c • φ₀) := by
  refine ⟨fun a => (h.1 a).smul c, squeeze_zero (fun _ => FiniteMassSubmoduleSystem.valueNonneg_36 _) (fun k => ?_) h.2⟩
  rw [subEq_3, IciIciInterIioTheory.smulMulAssocMulSmulCommEq, ← smul_sub]
  exact IciIciInterIioTheory.submoduleSystemSubLe_5 _ _

private theorem StabStepCondition.ecInProof {a a₀ : ℕ → mvPolynomialMatrix M} (h : ∀ n, m.StabStepCondition (a n) (a₀ n))
    (hφ : ∀ b, Stab φ (m.up.step b))
    (lim : Tendsto (fun n => FiniteMassSubmoduleSystem.finrankLeMinpoly (a n - φ)) atTop (𝓝 0))
    (hTendstoGtSub : Tendsto (fun n => FiniteMassSubmoduleSystem.finrankLeMinpoly (a₀ n - φ₀)) atTop (𝓝 0)) : m.StabStepCondition φ φ₀ := by
  refine ⟨hφ, tendsto_order.2 ⟨fun ε hε => .of_forall fun _ => hε.trans_le (FiniteMassSubmoduleSystem.valueNonneg_36 _),
    fun ε hε => ?_⟩⟩
  have e3Impl : 0 < ε / 3 := by positivity
  obtain ⟨n, hn, hn₀⟩ :=
    ((lim.eventually (gt_mem_nhds e3Impl)).and (hTendstoGtSub.eventually (gt_mem_nhds e3Impl))).exists
  filter_upwards [(h n).2.eventually (gt_mem_nhds e3Impl)] with k hk
  have e1 := IciIciInterIioTheory.transEqLe (stabInProof_8 (fun b => (hφ b).intermediateFieldGt ((h n).1 b)) k)
  rw [IciIciInterIioTheory.subIdentity_81, IciIciInterIioTheory.subIdentity_74 φ, ← subEq_3, ← subEq_3] at e1
  linarith [IciIciInterIioTheory.leadBound_2 (m.stabInProof_16 k φ) (m.stabInProof_16 k (a n)) φ₀,
    IciIciInterIioTheory.leadBound_2 (m.stabInProof_16 k (a n)) (a₀ n) φ₀]

theorem TendstoStepCondition.zeroDivStab (h : m.DifferentiableOnIccCondition x) : m.TendstoStepCondition x x := fun a =>
  (tendsto_congr fun k => by
    rw [stabEq_3, IciIciInterIioTheory.sIdentity_36 (stabInProof_23 (h a) k), RealValuedLattice.valueEqZero_30]).2 tendsto_const_nhds

private theorem stepBoundInProof_47 (h : m.DifferentiableOnIccCondition x₀) (e : x ⊞₂ m.up = x₀ ⊞₂ m.up) (k : ℕ) (a : ℝ) :
    m.subInProof_117 k (x.step a) ≤ x₀.step (a - 1 / 2 ^ k) := by
  have hz : m.DifferentiableOnIccCondition (x₀ ⊞₂ m.up) := m.topInProof.stepInProof h m.topInProof.constSmul
  refine iSup_le fun i => ?_
  have h₁ : (x.step a ⊓ (m.twoNeZeroSub k).oneLeFinrank i).subInProof_3 ((m.twoNeZeroSub k).π i) ≤ (x₀ ⊞₂ m.up).step (a + i / 2 ^ k) :=
    (SubmoduleSystem.Sub.monotoneLLe _ (by rw [stepIdentity_69, ← e]; exact L2Filtration.stepBoundInProof_3 _ _ _ _)).trans
      (stabInProof_23 (hz _) k i)
  have h₂ : (x.step a ⊓ (m.twoNeZeroSub k).oneLeFinrank i).subInProof_3 ((m.twoNeZeroSub k).π i) ≤ m.totalDegreeIffEval.step (-((i + 1 : ℤ) / 2 ^ k)) :=
    (submoduleSystemSubLe _ _).trans (((m.twoNeZeroSub k).leISupOfLeLe_2 (lt_add_one i)).trans (stepBoundInProof_59 m k (i + 1)))
  have h₃ := (le_inf h₁ h₂).trans (L2Filtration.stepBoundInProof_3 _ _ _ _)
  rwa [m.topInProof.xIdentity_4 h,
    show a + (i : ℝ) / 2 ^ k + -(((i + 1 : ℤ) : ℝ) / 2 ^ k) = a - 1 / 2 ^ k by
    push_cast; ring] at h₃

private theorem tendstoGtLog_2 (x : M.F) (a : ℝ) :
    Tendsto (fun k : ℕ => val (x.step (a - 1 / 2 ^ k))) atTop (𝓝 (val (x.step a))) := by
  have anti : Antitone fun k : ℕ => x.step (a - 1 / 2 ^ k) := fun i j hij =>
    x.anti (by gcongr <;> norm_num)
  have e : ⨅ k : ℕ, x.step (a - 1 / 2 ^ k) = x.step a := by
    refine le_antisymm ?_ (le_iInf fun k => x.anti (by have : (0 : ℝ) < 1 / 2 ^ k := by positivity
                                                       linarith))
    rw [x.left a]
    refine le_iInf₂ fun b hb => ?_
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (sub_pos.2 hb) (by norm_num : (1 / 2 : ℝ) < 1)
    rw [one_div_pow] at hk
    exact (iInf_le _ k).trans (x.anti (by linarith))
  simpa only [e] using CompleteRankLattice.tendstoGtAtTop_6 anti

theorem TendstoStepCondition.limSubConst (h : m.DifferentiableOnIccCondition x₀) (law : x.rankMeasure = x₀.rankMeasure) (e : x ⊞₂ m.up = x₀ ⊞₂ m.up) :
    m.TendstoStepCondition x x₀ := fun a => by
  have hvImpl : val (x.step a) = val (x₀.step a) := by rw [← L2Filtration.rankMeasure_Ici_eq_val_step, ← L2Filtration.rankMeasure_Ici_eq_val_step, law]
  refine squeeze_zero (fun _ => RealValuedLattice.valueNonneg_8 _ _) (fun k => ?_)
    (by simpa only [sub_self, mul_zero] using
      ((tendstoGtLog_2 x₀ a).sub_const (val (x₀.step a))).const_mul 2)
  have prodEqZero : val (m.subInProof_117 k (x.step a)) = val (x.step a) := IciIciInterIioTheory.monoMonotoneEq _ _
  have le₂ : x₀.step a ≤ x₀.step (a - 1 / 2 ^ k) :=
    x₀.anti (by have : (0 : ℝ) < 1 / 2 ^ k := by positivity
                linarith)
  have t := RealValuedLattice.relBound_4 (m.subInProof_117 k (x.step a)) (x₀.step (a - 1 / 2 ^ k)) (x₀.step a)
  rw [RealValuedLattice.subIdentity_3 (stepBoundInProof_47 h e k a),
    RealValuedLattice.supCommInfCommEq (x₀.step (a - 1 / 2 ^ k)) (x₀.step a),
    RealValuedLattice.subIdentity_3 le₂, prodEqZero, hvImpl] at t
  linarith

section stabInProof_30
variable (N : MatrixZModCondition M) (a : ℝ)

private theorem iciIdentity_9 :
    N.instMulIdentityCard ((Set.Ici a).indicator 1) * N.instMulIdentityCard ((Set.Ici a).indicator 1) =
      N.instMulIdentityCard ((Set.Ici a).indicator 1) := by
  rw [MatrixZModCondition.instMulIdentityCard, ← addIdentityIdentity (.indicatorInProof measurableSet_Ici) (.indicatorInProof measurableSet_Ici),
    ← Set.inter_indicator_one, Set.inter_self]

private theorem iciLeStep :
    integrableGtNorm (1 - N.instMulIdentityCard ((Set.Ici a).indicator 1)) ≤ N.totalDegreeIffEval.step (-a) := by
  have e : 1 - N.instMulIdentityCard ((Set.Ici a).indicator 1) =
      N.instMulIdentityCard ((Set.Iic (- -a)).indicator 1) * N.instMulIdentityCard ((Set.Iio a).indicator 1) := by
    rw [neg_neg, MatrixZModCondition.instMulIdentityCard, MatrixZModCondition.instMulIdentityCard, MatrixZModCondition.instMulIdentityCard,
      ← addIdentityIdentity (.indicatorInProof measurableSet_Iic) (.indicatorInProof measurableSet_Iio),
      ← Set.inter_indicator_one, Set.inter_eq_right.2 Set.Iio_subset_Iic_self, sub_eq_iff_eq_add',
      ← addIdentity_89 (.indicatorInProof measurableSet_Ici) (.indicatorInProof measurableSet_Iio), ← Set.compl_Ici,
      Set.indicator_self_add_compl, addIdentityEqOne]
  rw [e, ← N.iicEqStep]
  exact mulBoundInProof_24 _ _

private theorem iciEqStep_3 (ha : N.up.rankMeasure {a} = 0) :
    integrableGtNorm (1 - N.instMulIdentityCard ((Set.Ici a).indicator 1)) = N.totalDegreeIffEval.step (-a) := by
  refine FiniteMassSubmoduleSystem.aEqB_4 (iciLeStep N a) ?_
  have h₁ : FiniteMassSubmoduleSystem.rank (integrableGtNorm (N.instMulIdentityCard ((Set.Ici a).indicator 1))) +
      FiniteMassSubmoduleSystem.rank (integrableGtNorm (1 - N.instMulIdentityCard ((Set.Ici a).indicator 1))) = M.mass :=
    FiniteMassSubmoduleSystem.addIdentity_64 (SubmoduleSystem.Sub.isComplSub (iciIdentity_9 N a))
  have h₂ := FiniteMassSubmoduleSystem.addIdentity_64 (N.topInProof.isComplLinearMap ha)
  rw [N.iciEqStep] at h₁
  linarith
end stabInProof_30

private theorem StabStepCondition.iciIndicator {N N₀ : MatrixZModCondition M} (h : N.DifferentiableOnIccCondition m.up) (up : m.TendstoStepCondition N.up N₀.up)
    (totalDegreeIffEval : m.TendstoStepCondition N.totalDegreeIffEval N₀.totalDegreeIffEval)
    {a : ℝ} (ha : N₀.up.rankMeasure {a} = 0) :
    m.StabStepCondition (N.instMulIdentityCard ((Set.Ici a).indicator 1)) (N₀.instMulIdentityCard ((Set.Ici a).indicator 1)) := by
  have st : ∀ b, Stab (N.instMulIdentityCard ((Set.Ici a).indicator 1)) (m.up.step b) := fun b => stabInProof (h b) _
  refine ⟨st, squeeze_zero (fun _ => FiniteMassSubmoduleSystem.valueNonneg_36 _) (fun k => ?_)
    (by simpa using (up a).add (totalDegreeIffEval (-a)))⟩
  refine (IciIciInterIioTheory.subLeRel_2 (iciIdentity_9 N₀ a) _).trans (add_le_add ?_ ?_)
  · rw [N₀.iciEqStep]
    refine (RealValuedLattice.relBound_3 ?_ _).trans (IciIciInterIioTheory.relBound_10 _ _)
    rw [← N.iciEqStep a]
    exact IciIciInterIioTheory.topIdentityLe (stabInProof_8 st k)
  · rw [iciEqStep_3 N₀ a ha]
    refine (RealValuedLattice.relBound_3 ?_ _).trans (IciIciInterIioTheory.relBound_10 _ _)
    rw [subEq_3, ← IciIciInterIioTheory.oneIdentity_63 (m.twoNeZeroSub k), ← IciIciInterIioTheory.subIdentity_81]
    exact (IciIciInterIioTheory.topIdentityLe (stabInProof_8 (fun b => (Stab.ackMembership _).intermediateFieldGt (st b)) k)).trans
      (IciIciInterIioTheory.iSupMonoSubmoduleSystemLe_3 _ (iciLeStep N a))

theorem StabStepCondition.instMulIdentityCard {N N₀ : MatrixZModCondition M} (h : N.DifferentiableOnIccCondition m.up) (up : m.TendstoStepCondition N.up N₀.up)
    (totalDegreeIffEval : m.TendstoStepCondition N.totalDegreeIffEval N₀.totalDegreeIffEval) (f : ℝ → K) :
    m.StabStepCondition (N.instMulIdentityCard f) (N₀.instMulIdentityCard f) := by
  by_cases hf : MeasurableSetRangeCountableCellData f
  swap
  · have z : ∀ C : MeasurableSpaceMeasureFinCellData ℝ (M.Sub Unit), addIdentity_57 C f = 0 := fun C =>
      (valueEqZero_317 C).choose_spec.2.2.2.2 f hf
    rw [MatrixZModCondition.instMulIdentityCard, MatrixZModCondition.instMulIdentityCard, z, z]
    exact StabStepCondition.aevalIff
  have cl : IciIciInterIioTheory.ClosedImpl fun f => m.StabStepCondition (N.instMulIdentityCard f) (N₀.instMulIdentityCard f) :=
    { one := by rw [MatrixZModCondition.instMulIdentityCard, MatrixZModCondition.instMulIdentityCard, addIdentityEqOne, addIdentityEqOne]; exact StabStepCondition.ackMembership
      add := fun f g hf hg p q => by simpa only [MatrixZModCondition.instMulIdentityCard, addIdentity_89 hf hg] using p.add q
      mul := fun f g hf hg p q => by simpa only [MatrixZModCondition.instMulIdentityCard, addIdentityIdentity hf hg] using p.mul q
      smul := fun c f hf p => by simpa only [MatrixZModCondition.instMulIdentityCard, cellEq c hf] using p.smul c
      lim := fun f g hf hg p lim => StabStepCondition.ecInProof p (fun b => stabInProof (h b) f)
        (IciIciInterIioTheory.tendstoGtAtTop_27 _ hf hg lim) (IciIciInterIioTheory.tendstoGtAtTop_27 _ hf hg lim) }
  refine cl.allBorelSpace
    ((Measure.countable_meas_level_set_pos (μ := N₀.up.rankMeasure) measurable_id).dense_compl ℝ)
    (fun a ha => StabStepCondition.iciIndicator h up totalDegreeIffEval ?_) hf
  simpa [Set.setOf_eq_eq_singleton] using ha

private theorem StabStepCondition.tendstoGt_39 (h : m.StabStepCondition φ φ₀) {S₀ : M.Sub Unit}
    (hS : Tendsto (fun k => RealValuedLattice.rankDistance (m.subInProof_117 k S) S₀) atTop (𝓝 0)) :
    Tendsto (fun k => RealValuedLattice.rankDistance (L := M.Sub Unit) ((m.subInProof_117 k S).subInProof_3 (m.stabInProof_16 k φ))
      (S₀.subInProof_3 φ₀)) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => RealValuedLattice.valueNonneg_8 _ _) (fun k => (RealValuedLattice.relBound_4 _
    ((m.subInProof_117 k S).subInProof_3 φ₀) _).trans (add_le_add (FiniteMassSubmoduleSystem.subLeCard _ _ _)
    (IciIciInterIioTheory.subLeCard _ _ _))) ?_
  simpa using (h.2.const_mul 2).add hS

theorem TendstoStepCondition.mvPolynomialIdentity {u u₀ : (mvPolynomialMatrix M)ˣ} (h : m.StabStepCondition u.1 u₀.1) (h' : m.StabStepCondition u⁻¹.1 u₀⁻¹.1)
    (hx : m.TendstoStepCondition x x₀) :
    m.TendstoStepCondition (subgroupSub u • x) (subgroupSub u₀ • x₀) := fun a => by
  simp only [subgroupSubEqStep]
  refine (h.tendstoGt_39 (hx a)).congr fun k => ?_
  rw [stabEq_3, subEq_3, IciIciInterIioTheory.mulIdentityUnitsEq (stabInProof_8 h.1 k) (stabInProof_8 h'.1 k)]
  try rfl

theorem tendstoGtOfForall (h : m.StabStepCondition φ φ₀) (hx : m.TendstoStepCondition x x₀) (hy : m.TendstoStepCondition y y₀)
    (s : LocSubmoduleCondition_2 φ x y c) :
    LocSubmoduleCondition_2 φ₀ x₀ y₀ c := fun a =>
  RealValuedLattice.xLeY_2 (h.tendstoGt_39 (hx a)) (hy (a - c)) (.of_forall fun k =>
    (IciIciInterIioTheory.subIdentityISupMonoLe (stabInProof_8 h.1 k) _).trans (iSupMonoSubmoduleSystemLe_3 (s a)))

theorem ofForall_2 (hx : m.TendstoStepCondition x x₀) (hy : m.TendstoStepCondition y y₀) (s : CondSuccCondition x y c) : CondSuccCondition x₀ y₀ c :=
  ⟨fun a => RealValuedLattice.xLeY_2 (hx a) (hy (a - c)) (.of_forall fun _ => iSupMonoSubmoduleSystemLe_3 (s.1 a)),
    fun a => RealValuedLattice.xLeY_2 (hy a) (hx (a - c)) (.of_forall fun _ => iSupMonoSubmoduleSystemLe_3 (s.2 a))⟩
end MatrixZModCondition

end ArithmeticProofFramework.PrimePowerModules
