module
public import P.Framework.GaussianModels.StepRankIntegrals.CoordLeWithZero
import P.Framework.GaussianModels.StepRankIntegrals.IntegralEqZero
import P.Framework.GaussianModels.StepRankIntegrals.Isomorphic
import P.Framework.GaussianModels.StepRankIntegrals.NormIdentity

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {Q : PartitionPath N → Prop} {J f : ColumnFunctional N} {Δ : ℕ → ColumnFunctional N}

namespace ClosedSubUZeroData
variable (R : ClosedSubUZeroData Q f)
variable (hQ : PlusAevalIffScaleMoveAddData Q) (hf : ColumnFunctionalAxioms Q f) (hp : ValuationBoundCondition Q f) {x : PartitionPath N}

include hQ hf hp
private theorem submoduleSystemSubMem : R.T.o ∈ R.T.C Unit := R.U_zero ▸ R.mem _ hQ.zero
private theorem infMemMemMem (hx : Q x) (β t : ℝ) : R.subInProof_76 x β t ∈ R.T.C Unit :=
  (R.T.C Unit).inf_mem (R.submoduleSystemSubMem hQ hf hp) (R.T.scale_mem_C _ _ (R.mem _ (hQ.scale hx (Real.exp_pos t))))
theorem antitoneInProof_6 (hx : Q x) (β : ℝ) : Antitone (R.subInProof_76 x β) := fun s _ hst =>
  le_inf inf_le_left (R.evalIffBound_2 hQ hf hp hx (Real.exp_pos s) (Real.exp_le_exp.2 hst) β)
private theorem subConditionGt (hx : Q x) (β : ℝ) : R.T.SubCondition_4 (Set.range (R.subInProof_76 x β)) (R.mvPolynomialEqLam x β) ∧
    ∀ φ, R.T.toMeasuredSubmoduleSystem.CondSuccCondition atTop (R.subInProof_76 x β) fun _ => R.T.subInProof φ (R.mvPolynomialEqLam x β) :=
  ClosedSubmoduleSystem.rangeGtRel (R.infMemMemMem hQ hf hp hx β) (R.antitoneInProof_6 hQ hf hp hx β)
private theorem atTopClosedMem (hx : Q x) (β : ℝ) : R.mvPolynomialEqLam x β ∈ R.T.C Unit := (R.subConditionGt hQ hf hp hx β).1.1
private theorem atTopClosedLe (hx : Q x) (β t : ℝ) : R.mvPolynomialEqLam x β ≤ R.subInProof_76 x β t :=
  (R.subConditionGt hQ hf hp hx β).1.2.1 _ ⟨t, rfl⟩
private theorem normIdentity_52 (hx : Q x) (β : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.T.normLeN (R.mvPolynomialEqLam x β) φ = φ * gaussianRealReal x.norm β := by
  refine tendsto_nhds_unique (ClosedSubmoduleSystem.tendstoGt_23 (R.atTopClosedMem hQ hf hp hx β) (R.atTopClosedLe hQ hf hp hx β)
    ((R.subConditionGt hQ hf hp hx β).2 φ)) (((tendstoGtAtTop_50 x.norm β hφ).comp
      Real.tendsto_exp_atTop).congr fun t => ?_)
  rw [Function.comp_apply, subInProof_76, R.normIdentity_23 hQ hf hp (hQ.scale hx (Real.exp_pos t)) _ hφ,
    (hQ.plus hx).evalIffEqNorm (Real.exp_pos t)]
theorem normIdentity_6 (hx : Q x) (β : ℝ) :
    R.T.IsPure (R.mvPolynomialEqLam x β) ∧ R.T.localRank (R.mvPolynomialEqLam x β) = gaussianRealReal x.norm β := by
  have e : R.T.localRank (R.mvPolynomialEqLam x β) = gaussianRealReal x.norm β := (R.normIdentity_52 hQ hf hp hx β zero_le_one).trans
      (one_mul _)
  refine ⟨(ClosedSubmoduleSystem.mulIdentity_63 (R.atTopClosedMem hQ hf hp hx β) ?_).2 fun φ hφ => by
    rw [e, R.normIdentity_52 hQ hf hp hx β hφ], e⟩
  rw [ClosedSubmoduleSystem.nIdentity]
  exact (R.atTopClosedLe hQ hf hp hx β 0).trans inf_le_left
theorem antitoneInProof_4 (hx : Q x) : Antitone (R.mvPolynomialEqLam x) := fun β β' h =>
  (R.subConditionGt hQ hf hp hx β).1.2.2 _ (R.atTopClosedMem hQ hf hp hx β') (by
    rintro _ ⟨t, rfl⟩
    exact (R.atTopClosedLe hQ hf hp hx β' t).trans (inf_le_inf_left _ (ClosedSubmoduleSystem.subAddCancelSubNonnegLe
      (mul_le_mul_of_nonneg_left h (Real.exp_pos t).le) (R.mem _ (hQ.scale hx (Real.exp_pos t))))))
set_option linter.unusedVariables false in
theorem evalIffIdentity_7 (hx : Q x) {ξ : ℝ} (hξ : 0 < ξ) (β : ℝ) : R.mvPolynomialEqLam (x.dilate ξ) (ξ * β) = R.mvPolynomialEqLam x β := by
  have e : R.subInProof_76 (x.dilate ξ) (ξ * β) = R.subInProof_76 x β ∘ fun t => t + Real.log ξ := by
    funext t
    simp only [Function.comp_apply, subInProof_76, PartitionPath.evalIffIdentity, Real.exp_add, Real.exp_log hξ,
        mul_assoc]
  simp only [mvPolynomialEqLam, e, (add_right_surjective (Real.log ξ)).range_comp]
theorem aevalIffEqBot_2 (β : ℝ) : R.mvPolynomialEqLam PartitionPath.zero β = if β ≤ 0 then R.T.o else ⊥ := by
  obtain ⟨hP, hr⟩ := R.normIdentity_6 hQ hf hp hQ.zero β
  rw [PartitionPath.aevalIffEqZero, integrableConstLe] at hr
  split_ifs at hr ⊢
  · refine (hP.sIdentity_3 ClosedSubmoduleSystem.cardIdentity_5.1 ?_ ?_).trans (ClosedSubmoduleSystem.nIdentity _)
    · rw [ClosedSubmoduleSystem.nIdentity]; exact (R.atTopClosedLe hQ hf hp hQ.zero β 0).trans inf_le_left
    · rw [hr, ClosedSubmoduleSystem.cardIdentity_5.2]; simp
  · exact (ClosedSubmoduleSystem.subEqZero_3.1.sIdentity_3 hP bot_le (by rw [hr, ClosedSubmoduleSystem.subEqZero_3.2])).symm
theorem rangeGt_4 (hx : Q x) : R.T.SubSubConditionCondition (Set.range fun β => R.T.scale (-β) (R.mvPolynomialEqLam x β)) (R.U x) := by
  have hr := R.normIdentity_6 hQ hf hp hx
  have hi : ∀ b, R.T.localRank (R.mvPolynomialEqLam x b) - (if b < 0 then (Fintype.card Unit : ℝ) else 0) =
      gaussianRealReal x.norm b - if b < 0 then 1 else 0 := fun b => by simp [(hr b).2]
  obtain ⟨n, hn, hs, hvImpl⟩ := ClosedSubmoduleSystem.rangeEqCard (fun b => (hr b).1) (R.antitoneInProof_4 hQ hf hp hx)
    ((integrableGtSub_2 x.norm).congr (.of_forall fun b => (hi b).symm))
  have hU := R.mem x hx
  have le : n ≤ R.U x := hs.2.2 _ hU (by
    rintro _ ⟨b, rfl⟩
    have h1 : R.mvPolynomialEqLam x b ≤ R.T.scale b (R.U x) := by
      simpa [subInProof_76, PartitionPath.evalIffEqX] using (R.atTopClosedLe hQ hf hp hx b 0).trans inf_le_right
    calc R.T.scale (-b) (R.mvPolynomialEqLam x b) ≤ R.T.scale (-b) (R.T.scale b (R.U x)) :=
          (ClosedSubmoduleSystem.monotoneInProof _ (R.atTopClosedMem hQ hf hp hx b) (R.T.scale_mem_C _ _ hU)).2 h1
      _ = R.U x := by rw [← ClosedSubmoduleSystem.singleEqMul _ _ hU, neg_add_cancel, ClosedSubmoduleSystem.sIdentity hU])
  have h0 := (R.integralIdentityIdentity_13 hQ hf (fun I y y' ϑ h h' h'' => (hp I y y' ϑ h h' h'').le)
      hx).choose_spec.2
  have hv0Impl : R.T.toLatticeSystem.logIndex n = 0 := by
    rw [hvImpl]; exact (integral_congr_ae (.of_forall hi)).trans (integralEqZero_3 _)
  obtain rfl : n = R.U x := by
    by_contra hNeInProof
    exact (R.T.toLatticeSystem.strictMonoGtIntegralIdentity Unit (show (⟨n, hn⟩ : R.T.L Unit) < ⟨R.U x, R.fMembershipMem hx⟩ from
      lt_of_le_of_ne le fun h => hNeInProof (congrArg Subtype.val h))).ne (hv0Impl.trans h0.symm)
  exact hs
theorem appEqMove (a : R.T.Action (renamingGroup N)) (ha : ∀ (g : renamingGroup N) x, Q x → a.app g (R.U x) = R.U (x.move g.1))
    (g : renamingGroup N) (hx : Q x) (β : ℝ) : a.app g (R.mvPolynomialEqLam x β) = R.mvPolynomialEqLam (x.move g.1) β := by
  have ho : a.app g R.T.o = R.T.o := by simpa [ClosedSubmoduleSystem.nIdentity] using a.o g Unit
  have e : a.app g '' Set.range (R.subInProof_76 x β) = Set.range (R.subInProof_76 (x.move g.1) β) := by
    rw [← Set.range_comp]; congr 1; funext t
    have hs := hQ.scale hx (Real.exp_pos t)
    rw [Function.comp_apply, subInProof_76, subInProof_76, a.degreeOfLeN g (R.submoduleSystemSubMem hQ hf hp) (R.T.scale_mem_C _ _ (R.mem _ hs)),
      a.scale _ _ _ (R.mem _ hs), ha g _ hs, PartitionPath.evalIffEqMove, ho]
  have h := a.appInProof_3 g (by rintro _ ⟨t, rfl⟩; exact R.infMemMemMem hQ hf hp hx β t) (R.subConditionGt hQ hf
      hp hx β).1
  rw [e] at h
  refine h.isomorphicImpl ?_
  rw [mvPolynomialEqLam, ClosedSubmoduleSystem.subInProof_56]
  split_ifs with hc
  exacts [hc.choose_spec, absurd ⟨_, h⟩ hc]
private theorem tendstoGtSubmoduleSystem {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {y : κ → PartitionPath N}
    (hy : ∀ i, Q (y i)) (b : κ → ℝ) (φ : ℝ) :
    Tendsto (fun t => R.T.normLeN (SubmoduleSystem.Sub.isUnitGtElim v fun i => R.subInProof_76 (y i) (b i) t) φ) atTop
      (𝓝 (R.T.normLeN (SubmoduleSystem.Sub.isUnitGtElim v fun i => R.mvPolynomialEqLam (y i) (b i)) φ)) :=
  ClosedSubmoduleSystem.tendstoGt_23 (ClosedSubmoduleSystem.submoduleSystemMembership_2 v fun i => R.atTopClosedMem hQ hf hp (hy i) (b i))
    (fun t => Finset.sup_mono_fun fun i _ => SubmoduleSystem.Sub.scalarColumnImageInclusion _ (R.atTopClosedLe hQ hf hp (hy i) (b i) t))
    (ClosedSubmoduleSystem.submoduleSystemGt_2 v fun i => (R.subConditionGt hQ hf hp (hy i) (b i)).2 φ)
set_option linter.unusedVariables false in
theorem submoduleSystemIdentity_9 {infinitePlaceInProof : Type} (x x' : infinitePlaceInProof → PartitionPath N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    (z : ∃ a, x a = PartitionPath.zero ∧ x' a = PartitionPath.zero) (c : ℝ) (hc : 0 < c)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → infinitePlaceInProof) (ξ β : κ → ℝ),
      (∀ i, 0 < ξ i) → GaussianRealCondition v → f ⟨v, fun i => (x' (a i)).dilate (ξ i), fun i => c * β i⟩ =
        c * f ⟨v, fun i => (x (a i)).dilate (ξ i), β⟩)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → infinitePlaceInProof) (b : κ → ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.T.normLeN (SubmoduleSystem.Sub.isUnitGtElim v fun i => R.mvPolynomialEqLam (x' (a i)) (c * b i)) (c * φ) =
      c * R.T.normLeN (SubmoduleSystem.Sub.isUnitGtElim v fun i => R.mvPolynomialEqLam (x (a i)) (b i)) φ := by
  obtain ⟨a₀, h₀, h₀'⟩ := z
  have ho := R.submoduleSystemSubMem hQ hf hp
  have hs : ∀ {y : PartitionPath N}, Q y → ∀ t, Q (y.dilate (Real.exp t)) := fun hy t => hQ.scale hy
      (Real.exp_pos t)
  let V : (infinitePlaceInProof × ℝ) × ℝ → R.T.Sub Unit := fun p => R.T.scale p.2 (R.U ((x p.1.1).dilate (Real.exp
      p.1.2)))
  let V' : (infinitePlaceInProof × ℝ) × ℝ → R.T.Sub Unit := fun p => R.T.scale (c * p.2) (R.U ((x' p.1.1).dilate (Real.exp
      p.1.2)))
  have hvol := fun {ι : Type} [Fintype ι] (E P : GenDirectSumSubmodulesMatrixSubCases ℤ _ ι) => GenDirectSumSubmodulesMatrixSubCases.integralIdentityIdentity_7 R.T.toLatticeSystem
      R.T.toLatticeSystem V V'
    (fun p => ClosedSubmoduleSystem.hSTendstoMem _ (R.fMembershipMem (hs (hx _) _))) (fun p => ClosedSubmoduleSystem.hSTendstoMem _ (R.fMembershipMem (hs
        (hx' _) _)))
    (⟨c, hc.le⟩ : ℝ≥0) (fun v α hvImpl =>
    R.integralIdentityIdentity_24 hQ (fun p : infinitePlaceInProof × ℝ => (x p.1).dilate (Real.exp p.2)) (fun p => (x' p.1).dilate
        (Real.exp p.2))
      (fun p => hs (hx _) _) (fun p => hs (hx' _) _) ⟨(a₀, 0), by simp [h₀, h₀', PartitionPath.evalIffEqX]⟩ c
      (fun v a β hvImpl => e v (fun i => (a i).1) (fun i => Real.exp (a i).2) β (fun i => Real.exp_pos
          _) hvImpl) hc v hvImpl
      (fun j => (α j).1) (fun j => (α j).2)) E P
  have key : ∀ t, R.T.normLeN (SubmoduleSystem.Sub.isUnitGtElim v fun i => R.subInProof_76 (x' (a i)) (c * b i) t) (c * φ) =
      c * R.T.normLeN (SubmoduleSystem.Sub.isUnitGtElim v fun i => R.subInProof_76 (x (a i)) (b i) t) φ := fun t => by
    obtain ⟨P, hP⟩ := GenDirectSumSubmodulesMatrixSubCases.evalIdentity_21 (R := ℤ) (((a₀, 0), φ) : (infinitePlaceInProof × ℝ) × ℝ) ρ
    obtain ⟨E, hE⟩ := GenDirectSumSubmodulesMatrixSubCases.subEqSubmoduleSystem_4 v
      (fun i => .elimFromRows 1 (.gen (((a₀, 0), 0) : (infinitePlaceInProof × ℝ) × ℝ)) (.gen ((a i, t), Real.exp t * b
          i))) P
    have h := (hvol E P).2
    have hm : ∀ i, Real.exp t * (c * b i) = c * (Real.exp t * b i) := fun i => mul_left_comm _ _ _
    rw [hE, hE, hP, hP] at h
    simp only [V, V', GenDirectSumSubmodulesMatrixSubCases.eval, SubmoduleSystem.Sub.comapIffValuation_4, h₀, h₀', Real.exp_zero, PartitionPath.evalIffEqX, R.U_zero,
      mul_zero, ClosedSubmoduleSystem.sIdentity ho, MeasuredSubmoduleSystem.relIdentity] at h
    simp only [ClosedSubmoduleSystem.normLeN, subInProof_76, hm, ClosedSubmoduleSystem.univIdentitySupIdentityEq _ ho]
    rw [h, ENNReal.toReal_mul]
    exact congrArg (· * _) (ENNReal.coe_toReal _)
  exact tendsto_nhds_unique (R.tendstoGtSubmoduleSystem hQ hf hp v (fun i => hx' (a i)) (fun i => c * b i)
      (c * φ))
    (((R.tendstoGtSubmoduleSystem hQ hf hp v (fun i => hx (a i)) b φ).const_mul c).congr fun t => (key
        t).symm)
end ClosedSubUZeroData

end ArithmeticProofFramework
