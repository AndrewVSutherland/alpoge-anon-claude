module

public import P.CellFunctionalCalculus.FrobeniusLimitApproximation.CeilIntCastCoeffXAddOnePow
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Cone
public import P.Framework.PointHyperplaneModels.SL2Representations.DistBound
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.DetNeZeroOnePoint
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.IsClosed
import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe

@[expose] public section

open Filter Topology
open scoped BigOperators NNReal
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.CeilSubOneCeilIntCastTheory
open BinaryForms FiniteMassSubmoduleSystem RadialMetricAction ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.SubAddChooseEqTheory

section Limits
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem aLeStep {A : M.Sub Unit} {x : ℕ → M.F} {x₀ : M.F} (hx : Tendsto x atTop (𝓝 x₀))
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) {a : ℝ}
    (h : ∀ᶠ n in atTop, RealValuedLattice.rel A ((x n).step a) ≤ ε n) : A ≤ x₀.step a := by
  rw [x₀.left a]
  refine le_iInf₂ fun c hc => RealValuedLattice.aLeB ?_
  have lim : Tendsto (fun n => ε n + dist (x n) x₀ ^ 2 / (a - c) ^ 2) atTop (𝓝 0) := by
    simpa using hε.add (((tendsto_iff_dist_tendsto_zero.1 hx).pow 2).div_const _)
  refine ge_of_tendsto lim (h.mono fun n hn => ?_)
  have hs := L2Filtration.relLeDist (x n) x₀ a (sub_pos.2 hc)
  rw [sub_sub_cancel, ← le_div_iff₀' (pow_pos (sub_pos.2 hc) 2)] at hs
  linarith [RealValuedLattice.relBound_2 A ((x n).step a) (x₀.step c)]

theorem tendstoGtDist_7 {z : M.F} (hz : ∀ a, z.step a = z.step (⌈a⌉ : ℤ)) :
    Tendsto (fun R : ℕ => dist (roundedTruncation R z) z) atTop (𝓝 0) := by
  have e (R : ℕ) : roundedTruncation R z = z.truncate R := L2Filtration.ext (funext fun a => by
    have k (m : ℤ) : ((⌈a⌉ : ℤ) : ℝ) ≤ m ↔ a ≤ m := by rw [Int.cast_le, Int.ceil_le]
    simp only [roundedTruncation, L2Filtration.inlBoundEqStep, L2Filtration.stepIdentity, sub_zero, div_one, one_mul, zero_add,
      NNReal.coe_natCast, ← hz a, ← Int.cast_natCast (R := ℝ), ← Int.cast_neg, k])
  simpa only [e, dist_comm] using L2Filtration.tendstoGtDist_2 z

theorem tendstoGtIcc (G : SubalgebraEndIdemSupportIdentityData_2 M) :
    Tendsto (fun R : ℕ => FiniteMassSubmoduleSystem.finrankLeMinpoly (1 - G.degreeOfEqMinpoly (Set.Icc (-R : ℤ) R))) atTop (𝓝 0) := by
  have e (R : ℕ) : G.degreeOfEqMinpoly (Set.Icc (-R : ℤ) R) = ∑ i ∈ Finset.Icc (-R : ℤ) R, G.π i :=
    G.fEqG fun l => by simp only [G.mulIdentity_88, sumIdentity_139, Finset.mem_Icc, Set.mem_Icc]
  simp only [e]
  exact G.tendstoGtAtTop_14.comp (tendsto_atTop_finset_of_monotone
    (fun R S h => Finset.Icc_subset_Icc (by omega) (by omega)) fun i =>
      ⟨i.natAbs, by simp only [Finset.mem_Icc]; omega⟩)

theorem relLeSub {u e : M.toSubmoduleSystem.subalgebraEnd} {P B : M.Sub Unit}
    (h : ∀ v ∈ analyticAtIdentity P, e.1 v = v → u.1 v ∈ analyticAtIdentity B) :
    RealValuedLattice.rel (P.subInProof_3 u : M.Sub Unit) B ≤ FiniteMassSubmoduleSystem.finrankLeMinpoly (1 - e) := by
  have h₁ := relLeCard u (inf_le_left (b := SubmoduleSystem.Sub.subInProof_18 (1 - e) ⊥)) (P' := B) (B := ⊥) <| by
    rintro _ ⟨x, ⟨hxP, hx⟩, rfl⟩
    have h0 := congrFun ((Submodule.mem_bot K).1 hx) ()
    simp [sub_eq_zero] at h0
    exact le_sup_left (a := B) (iffIffSub_3.2 (h _ (iffIffSub_3.1 hxP) h0.symm))
  have h₃ : rank (P.subInProof_3 (1 - e) : M.Sub Unit) ≤ FiniteMassSubmoduleSystem.finrankLeMinpoly (1 - e) :=
    powLePowLeftSuccLeSuccLe (SubmoduleSystem.Sub.monotoneLLe _ le_top)
  linarith [subIdentity_6 (1 - e) P, FiniteMassSubmoduleSystem.rank_bot (M := M) (ι := Unit)]
end Limits

variable {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)}

@[simp] theorem subfieldEqA (a b c : M.F) : onePointZMod_8 a b c ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = a := by
  simp [onePointZMod_8]
@[simp] theorem subfieldEqB (a b c : M.F) : onePointZMod_8 a b c ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = b := by
  simp [onePointZMod_8]
@[simp] theorem onePointEqC (a b c : M.F) : onePointZMod_8 a b c OnePoint.infty = c := by
  simp [onePointZMod_8]

theorem subfieldIff_5 {v : OnePoint (PrimeFieldClosure p)} :
    v ∈ onePointZMod_3 p ↔ v = (0 : PrimeFieldClosure p) ∨ v = (1 : PrimeFieldClosure p) ∨ v = OnePoint.infty := by
  simp [onePointZMod_3]

theorem sumEqIdealInclusion (f : OnePoint (PrimeFieldClosure p) → ℝ) :
    ∑ v ∈ onePointZMod_3 p, f v = f (0 : PrimeFieldClosure p) + f (1 : PrimeFieldClosure p) + f OnePoint.infty := by
  simp [onePointZMod_3, add_assoc]

theorem subfieldOnePointEq (T : ComplIsComplStepRevData M) (t : PrimeFieldClosure p) :
    frobeniusLimit p (onePointZMod_3 p) (onePointZMod_8 T.x₀ T.x₁ T.x') t = T.valuationLePow_3.saturatedFiltration.fiber (t, 1) := by
  refine singleLeSumZeroLeEq p _ _ _ T.valuationLePow_3 ![(0 : PrimeFieldClosure p), OnePoint.infty, (1 : PrimeFieldClosure p)] (fun v => ?_)
    (fun v => ?_) fun v => ?_
  · simp [subfieldIff_5, Fin.exists_fin_succ, eq_comm, or_assoc, or_comm, or_left_comm]
  · fin_cases v <;> simp [Data.natDegreeNeEval, ComplIsComplStepRevData.valuationLePow_3, ComplIsComplStepRevData.rangeBound, homogeneousCoords]
  · fin_cases v <;> simp [ComplIsComplStepRevData.valuationLePow_3]

theorem distBound_141 (a b c a' b' c' : M.F) (s : OnePoint (PrimeFieldClosure p)) :
    dist (frobeniusLimit p (onePointZMod_3 p) (onePointZMod_8 a b c) s) (frobeniusLimit p (onePointZMod_3 p) (onePointZMod_8 a' b' c') s) ≤
      dist a a' + dist b b' + dist c c' := by
  exact (distBound_8 p _ _ _ s).trans_eq (by simp [sumEqIdealInclusion])

theorem stepBoundInProof_16 {a b c a' b' c' : M.F} {α β γ : ℝ} (ha : ∀ r, a.step r ≤ a'.step (r - α))
    (hb : ∀ r, b.step r ≤ b'.step (r - β)) (hc : ∀ r, c.step r ≤ c'.step (r - γ))
    (s : OnePoint (PrimeFieldClosure p)) (r : ℝ) :
    (frobeniusLimit p (onePointZMod_3 p) (onePointZMod_8 a b c) s).step r ≤
      (frobeniusLimit p (onePointZMod_3 p) (onePointZMod_8 a' b' c') s).step (r - (α + β + γ)) := by
  classical
  let w : OnePoint (PrimeFieldClosure p) → ℝ := fun v =>
    if v = (0 : PrimeFieldClosure p) then α else if v = (1 : PrimeFieldClosure p) then β else γ
  rw [show α + β + γ = ∑ v ∈ onePointZMod_3 p, w v by simp [sumEqIdealInclusion, w], ← L2Filtration.natAbsEqStep,
    ← natAbsIdentity_7]
  refine stepBoundInProof_9 _ _ _ _ _ (fun v hvImpl a => ?_) r
  rcases subfieldIff_5.1 hvImpl with rfl | rfl | rfl <;> simp [w, ha, hb, hc]

theorem powEqSubfield (a b c : M.F) (e : ℕ) (t : PrimeFieldClosure p) :
    frobeniusLimit p (onePointZMod_3 p) (onePointZMod_8 ((p : ℝ≥0) ^ e • a) ((p : ℝ≥0) ^ e • b) ((p : ℝ≥0) ^ e • c)) t =
      (p : ℝ≥0) ^ e • frobeniusLimit p (onePointZMod_3 p) (onePointZMod_8 a b c) (t ^ p ^ e : PrimeFieldClosure p) := by
  classical
  refine (rangeConditionOnePointEq _ _ _ (fun v => (p : ℝ≥0) ^ e • onePointZMod_8 a b c v) _ fun v _ => ?_).trans ?_
  · unfold onePointZMod_8; split_ifs <;> rfl
  rw [show onePointZMod_3 p = Finset.map (onePointEmbedding p) {↑(0 : ZMod p), ↑(1 : ZMod p), OnePoint.infty} by
    ext v; simp [subfieldIff_5, onePointEmbedding], ← PerfectRingInfiniteTheory_2.valuationBoundEqOnePoint p e t, ← powIdentity_16]
  exact congrArg (frobeniusLimit p _ _) (Frobenius.sIdentity_7 _ e _).symm

variable (G : SubalgebraEndIdemSupportIdentityData_2 M) {b : M.F} (int : ∀ a, b.step a = b.step (⌈a⌉ : ℤ))
include int

theorem tendstoGtLab_3 (t : PrimeFieldClosure p) :
    Tendsto (fun R => (lab G b R).valuationLePow_3.saturatedFiltration.fiber (t, 1)) atTop
      (𝓝 (frobeniusLimit p (onePointZMod_3 p) (onePointZMod_8 (mvPolynomialInProof_3 G) b (natAbsInProof_2 G)) t)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) (.of_forall fun R => ?_) (by
    simpa using ((tendstoGtDist_7 (z := mvPolynomialInProof_3 G) fun a => by simp [mvPolynomialIdentity_53]).add
      (tendstoGtDist_7 int)).add
      (tendstoGtDist_7 (z := natAbsInProof_2 G) fun a => by simp [natAbsEqSub]))
  rw [← subfieldOnePointEq]
  exact distBound_141 ..

theorem mvPolynomialIdentity_81
    (low : ∀ n, AntiCondition (fun l : ℤ => b.step l) n (G.instMulIdentityCard (stabInProof_2 (PrimeFieldClosure p) (-1) (-1) n))) {t : PrimeFieldClosure p}
    (h₀ : t ≠ 0) (h₁ : t ≠ 1) {u : M.toSubmoduleSystem.subalgebraEndˣ} (hu : u.1 = G.instMulIdentityCard fun H => t⁻¹ ^ H) :
    frobeniusLimit p (onePointZMod_3 p) (onePointZMod_8 (mvPolynomialInProof_3 G) b (natAbsInProof_2 G)) t = subalgebraEndStep u b := by
  refine (L2Filtration.xEqY_5 (fun a => ?_) ?_).symm
  · rw [stepIdentity_6, int a]
    refine (aLeStep (tendstoGtLab_3 G int t) (tendstoGtIcc G) ?_).trans
      ((frobeniusLimit ..).anti (Int.le_ceil a))
    filter_upwards [eventually_ge_atTop ⌈a⌉.toNat] with R hR
    refine relLeSub fun v hvImpl hpr => ?_
    rw [hu]
    exact powMemLab G low hpr ((Int.self_le_toNat _).trans (by exact_mod_cast hR)) hvImpl h₀ h₁
  · simp only [sumIdentity_12, sumEqIdealInclusion, subfieldEqA, subfieldEqB, onePointEqC]
    unfold subalgebraEndStep FiniteMassSubmoduleSystem.mapFiltration
    rw [L2Filtration.measurableSndEq]
    linarith [mvPolynomialEqZero_20 G]

end ArithmeticProofFramework.PrimePowerModules.CeilSubOneCeilIntCastTheory
