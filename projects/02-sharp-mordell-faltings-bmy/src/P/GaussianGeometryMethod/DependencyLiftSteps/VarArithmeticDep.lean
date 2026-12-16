import P.GaussianGeometryMethod.DependencyLiftSteps.RangeInclusionLtMul
import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound
import P.GaussianGeometryMethod.RandomIntegerVariables.ArithmeticElimInr2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits
open Arithmetic.E (submoduleInProof_16 subalgebraMvPolynomial submoduleInProof_21)
open Arithmetic.E.RuleSystemTransfer (eNNRealIdentity SubmoduleLiftCondition)
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

variable {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : RealDepData A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem mulLeRangeInclusion (hN : K.LamLowDepData) (hS : DepTauCardDepData K dep τ) (hR : RangeInclusionDepDepData K dep τ)
    {R : DepSubmoduleSubgroupEquivDepData K dep τ} {q : Nat.Primes} {m : ℕ} (hg : ValuationCondition R q m) (l : ι) :
    τ l * K.J ≤ (m * rangeInclusion K τ l : ℕ) * Real.log (q : ℕ) ∧
      (m * rangeInclusion K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J := by
  obtain ⟨-, -, h3, h4⟩ := hR.ringHomMembership_2 l
  have hcast : ((m * rangeInclusion K τ l : ℕ) : ℝ) * Real.log (q : ℕ) =
      (rangeInclusion K τ l : ℝ) * ((m : ℝ) * Real.log (q : ℕ)) := by
    push_cast; ring
  rw [hcast]
  have hlo := hg.lo
  have hhi := hg.hi
  have maxNonnegative_9 := hN.logDetEqMax.1
  have hp : (100 : ℝ) ≤ (K.Q : ℝ) ^ 13 := by
    simpa using hN.powLeF (i := 0) (j := 13) (by norm_num)
  have hpL : (K.Q : ℝ) ^ 13 * K.L = K.J := hN.powIdentity_14
  have hb : (K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60) = K.J / (K.Q : ℝ) ^ 47 :=
    hN.powIdentity_15 K.J (by norm_num)
  have hb2 : 100 * (K.J / (K.Q : ℝ) ^ 47) ≤ K.L :=
    hN.powBoundInProof_20 hN.valuePos_3.le (i := 13) (j := 47) (by norm_num)
  have ha0 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hN.valuePos_3.le (hN.powStrictBound_2 60).le
  have hL0Impl : 0 ≤ K.L := hN.valuePos_8.le
  have ht0Impl : (0 : ℝ) ≤ τ l := (τ l).coe_nonneg
  have ht1Impl : (τ l : ℝ) ≤ 1 := by exact_mod_cast hS.tau l
  have hRrNonneg : (0 : ℝ) ≤ rangeInclusion K τ l := Nat.cast_nonneg _
  generalize K.J / (K.Q : ℝ) ^ 60 = a at *
  generalize K.J / (K.Q : ℝ) ^ 47 = b at *
  generalize (K.Q : ℝ) ^ 13 = p at *
  generalize (m : ℝ) * Real.log (q : ℕ) = x at *
  generalize (rangeInclusion K τ l : ℝ) = r at *
  generalize (τ l : ℝ) = t at *
  have hb0Impl : 0 ≤ b := by rw [← hb]; exact mul_nonneg (by linarith) ha0
  have hab : a ≤ b := by rw [← hb]; exact le_mul_of_one_le_left ha0 (by linarith)
  have lamInProof_78 : 0 ≤ K.L - a := by linarith
  constructor
  · have e1 : t * (p * K.L) = t * K.J := by rw [hpL]
    have e2 : t * (p * a) = t * b := by rw [hb]
    nlinarith [mul_le_mul_of_nonneg_left hlo hRrNonneg, mul_le_mul_of_nonneg_right h3 lamInProof_78,
      mul_le_of_le_one_left hb0Impl ht1Impl]
  · have htp : t * p ≤ p := mul_le_of_le_one_left (by linarith) ht1Impl
    have hxL : x ≤ K.L := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hxL hRrNonneg,
      mul_le_mul_of_nonneg_right (h4.trans (by linarith) : r ≤ p + 2) hL0Impl,
      mul_le_mul_of_nonneg_right hp hL0Impl]

omit [DecidableEq ι] in
private theorem depGtInr_2 (hR : RangeInclusionDepDepData K dep τ) :
    SubmoduleLiftCondition (fun β : FamElimInrDepNilData dep => algebraMapIdentity K dep τ (β, false)) fun β => (Sum.inr (β, true) : toLexInProof K dep) := by
  refine ⟨fun β β' h => (Prod.mk.inj (hR.injectiveInProof_2 h)).1, fun β β' h => ?_⟩
  exact Bool.false_ne_true (Prod.mk.inj (hR.injectiveInProof_2
    (show algebraMapIdentity K dep τ (β, false) = algebraMapIdentity K dep τ (β', true) from h))).2

private theorem expDep (hN : K.LamLowDepData) (hR : RangeInclusionDepDepData K dep τ) {R : DepSubmoduleSubgroupEquivDepData K dep τ}
    {q : Nat.Primes} {m : ℕ} (hg : ValuationCondition R q m) {z : ι → K.C → ℤ}
    (hz : ExpLogCondition K q (fun l => m * rangeInclusion K τ l) 2 z) (β : FamElimInrDepNilData dep) (I : K.C) :
    |(z (G.FamElimInrDepNilData.submatrixIdentity β) I : ℝ)| * Real.exp (logHeightLeFinrank_2 K dep τ (Sum.inr (β, true)) + K.realInProof_2) ≤
      Real.exp (logHeightLeFinrank_2 K dep τ (algebraMapIdentity K dep τ (β, false)) - K.existsMvPolynomialAeval I) := by
  have hX : logHeightLeFinrank_2 K dep τ (Sum.inr (β, true)) = K.realInProof_2 := rfl
  have hW : logHeightLeFinrank_2 K dep τ (algebraMapIdentity K dep τ (β, false)) = K.realInProof_5 + (top K τ (G.FamElimInrDepNilData.submatrixIdentity β) : ℕ) * K.L :=
    hR.hDepEqAdd β _ le_rfl
  have htop := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 (hR.top_mem (G.FamElimInrDepNilData.submatrixIdentity β)).1) hN.valuePos_8.le
  rw [hX, hW]
  have hq : (0 : ℝ) < ((q : ℕ) : ℝ) := Nat.cast_pos.2 q.2.pos
  have maxNonnegative_9 := hN.logDetEqMax.1
  have hzs := hN.logDetEqMax.2.2.2.1
  have hhi := hg.hi
  have hr0 : (0 : ℝ) ≤ (rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β) : ℕ) := Nat.cast_nonneg _
  have hpowImpl : ((q : ℕ) : ℝ) ^ (m * rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β)) ≤
      Real.exp ((rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β) : ℕ) * K.L) := by
    rw [← Real.exp_log (pow_pos hq _), Real.log_pow, Real.exp_le_exp]
    push_cast
    have h1 : (rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β) : ℝ) * ((m : ℝ) * Real.log (q : ℕ)) ≤
        (rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β) : ℝ) * K.L :=
      mul_le_mul_of_nonneg_left (by linarith) (by exact_mod_cast hr0)
    linarith
  have hz' : |(z (G.FamElimInrDepNilData.submatrixIdentity β) I : ℝ)| ≤
      2 * (((q : ℕ) : ℝ) ^ (m * rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β)) * Real.exp (K.J / (K.Q : ℝ) ^ 12 - K.existsMvPolynomialAeval I)) :=
    (hz (G.FamElimInrDepNilData.submatrixIdentity β) I).trans (mul_le_mul (by norm_num) (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (hN.logBoundLePow _ I)) (by positivity)) (by positivity) (by norm_num))
  have h2 : (2 : ℝ) ≤ Real.exp K.realInProof_2 := by linarith [Real.add_one_le_exp K.realInProof_2]
  calc |(z (G.FamElimInrDepNilData.submatrixIdentity β) I : ℝ)| * Real.exp (K.realInProof_2 + K.realInProof_2)
      ≤ Real.exp K.realInProof_2 * (Real.exp ((rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β) : ℕ) * K.L) *
          Real.exp (K.J / (K.Q : ℝ) ^ 12 - K.existsMvPolynomialAeval I)) * Real.exp (K.realInProof_2 + K.realInProof_2) :=
        mul_le_mul_of_nonneg_right (hz'.trans (mul_le_mul h2
          (mul_le_mul_of_nonneg_right hpowImpl (Real.exp_pos _).le) (by positivity)
          (Real.exp_pos _).le)) (Real.exp_pos _).le
    _ = Real.exp (K.realInProof_2 + (rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β) : ℕ) * K.L + (K.J / (K.Q : ℝ) ^ 12 - K.existsMvPolynomialAeval I) +
          (K.realInProof_2 + K.realInProof_2)) := by
        simp only [Real.exp_add]; ring
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

private theorem submoduleDep_14 (hN : K.LamLowDepData) (Z : toLexInProof K dep × K.C → submoduleInProof_16) :
    subalgebraMvPolynomial (submoduleInProof_21 1 Z) (eNNRealIdentity (depInProof_11 K dep τ 0) Z) K.π := by
  have e1 : submoduleInProof_21 1 Z = Z := rfl
  have e2 : eNNRealIdentity (depInProof_11 K dep τ 0) Z = Z := by
    funext x ω
    simp [eNNRealIdentity, depInProof_11, topBot_2]
  rw [e1, e2]
  simp [subalgebraMvPolynomial, ArithmeticProofFramework.ResidueGeometry.eventProbability, hN.arithmeticOrder.1.le]

private theorem submoduleMatrixDep_2 (depInProof_133 : DepFinrankIdentityInlDepData K dep τ) {R : DepSubmoduleSubgroupEquivDepData K dep τ} {g : subgroupEquiv}
    {z : ι → K.C → ℤ} {p : ℝ} (h : subalgebraMvPolynomial (submoduleInProof_21 g R.Z) (eNNRealIdentity (depInProof_11 K dep τ z) R.Z) p) :
    subalgebraMvPolynomial (submoduleInProof_21 g R.F) (eNNRealIdentity (matrixDep_3 K dep z) R.F) p := by
  have hmapImpl := Arithmetic.E.arithmeticElimInr.2.2.2.2.1 _ _ _ h
    (fun (α : matrixInProof_2 dep × K.C) v => v (Prod.map (algebraMapIdentity K dep τ) id α))
  have e : eNNRealIdentity (matrixDep_3 K dep z) R.F =
      fun α ω => eNNRealIdentity (depInProof_11 K dep τ z) R.Z (Prod.map (algebraMapIdentity K dep τ) id α) ω := by
    funext α ω
    exact (congrFun (depInProof_133.hDepEqFinrankIdentity z fun x => R.Z x ω) α).symm
  rw [e]
  exact hmapImpl

theorem varArithmeticDep : DepConditionCondition_3 := by
  intro injectiveAlgebraMap_26 modMonomialInProof hMBound_8 A n ι _ _ K dep τ hN hS R q m hg
  have hR := injectiveAlgebraMap_26 K dep τ hN hS
  have depInProof_133 := modMonomialInProof K dep τ hN hS
  refine ⟨fun l => mulLeRangeInclusion hN hS hR hg l, ?_⟩
  have hex : ∀ z : ι → K.C → ℤ, ∃ g : subgroupEquiv, ExpLogCondition K q (fun l => m * rangeInclusion K τ l) 2 z →
      subalgebraMvPolynomial (submoduleInProof_21 g R.Z) (eNNRealIdentity (depInProof_11 K dep τ z) R.Z) K.π := by
    intro z
    by_cases hz : ExpLogCondition K q (fun l => m * rangeInclusion K τ l) 2 z
    · obtain ⟨g, hg'⟩ := ((hMBound_8 K hN).2 R.Z (logHeightLeFinrank_2 K dep τ) R.hElimGt hR.card.1).2.2
        (fun β : FamElimInrDepNilData dep => algebraMapIdentity K dep τ (β, false)) (fun β => Sum.inr (β, true))
        (fun β => z (G.FamElimInrDepNilData.submatrixIdentity β)) (depGtInr_2 hR) (fun _ => le_rfl) (expDep hN hR hg hz)
      refine ⟨g, fun _ => ?_⟩
      unfold subalgebraMvPolynomial at hg' ⊢
      exact hg'.trans (by linarith [hN.arithmeticOrder.1])
    · exact ⟨1, fun h => absurd h hz⟩
  classical
  refine ⟨fun z => if z = 0 then 1 else Classical.choose (hex z), by simp, fun z hz => ?_⟩
  have key : subalgebraMvPolynomial (submoduleInProof_21 (if z = 0 then 1 else Classical.choose (hex z)) R.Z)
      (eNNRealIdentity (depInProof_11 K dep τ z) R.Z) K.π := by
    split_ifs with h0
    · subst h0
      exact submoduleDep_14 hN R.Z
    · exact Classical.choose_spec (hex z) hz
  refine ⟨fun l hl => funext fun I => hN.zEqZero_2 (c := (2 : ℕ)) (I := I) (rangeInclusionLtMul hN hR hg hl)
    (by norm_num) ?_, key, submoduleMatrixDep_2 depInProof_133 key⟩
  rw [Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.2 q.2.pos)]
  exact hz l I

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
