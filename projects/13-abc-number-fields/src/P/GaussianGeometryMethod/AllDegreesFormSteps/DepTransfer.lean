import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound
import P.GaussianGeometryMethod.RandomIntegerVariables.ArithmeticElimInr2

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard
open Arithmetic.E (submoduleInProof_16 LocMeasureCondition subalgebraMvPolynomial submoduleInProof_21 ZModCondition)
open Arithmetic.E.RuleSystemTransfer (depInProof_3)
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

namespace DepStdCondition

variable {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem addBound_196 {K : RealDepData A n} (hK : K.LamLowDepData) : K.realInProof_2 + K.S.memOfValuationLeOne ≤ K.L := by
  have h1 := hK.logDetEqMax.2.2.1
  have h2 := hK.powBoundInProof_20 hK.valuePos_3.le (show 13 < 60 by norm_num)
  have h3 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hK.valuePos_3.le (hK.powStrictBound_2 60).le
  change _ ≤ K.J / (K.Q : ℝ) ^ 13
  linarith

theorem mulBoundInProof_128 {K : RealDepData A n} (hK : K.LamLowDepData) : 2 * K.realInProof_2 ≤ K.L := by
  have h1 := hK.logDetEqMax.2.2.1
  have h2 := hK.powBoundInProof_20 hK.valuePos_3.le (show 13 < 60 by norm_num)
  have h3 := hK.logDetEqMax.2.1
  have h4 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hK.valuePos_3.le (hK.powStrictBound_2 60).le
  change _ ≤ K.J / (K.Q : ℝ) ^ 13
  linarith

theorem divLeSelfValuePosLe {K : RealDepData A n} (hK : K.LamLowDepData) : K.L ≤ K.J :=
  div_le_self hK.valuePos_3.le (hK.oneLeLam 13)

theorem lowIdentity_8 {K : RealDepData A n} (hK : K.LamLowDepData) (matrixIdentity_5 : LowMidMonoBotData K) {c : ℕ} (y : A.M.F)
    (hy : K.SubmoduleCondition_8 (K.Q ^ 43) y) (hc : c ≤ 100) : K.S.SubmoduleCondition (((K.Q ^ c : ℕ) : ℝ≥0) • y) := by
  refine matrixIdentity_5.low _ _ (matrixIdentity_5.smul (K.Q ^ c) _ y hy) ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by have := hK.hLe_4; omega) (by omega)

theorem logBound_235 (liouvilleInProof_17 : StdLogCondition) {K : RealDepData A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
    (hK : K.LamLowDepData) (matrixIdentity_5 : MonoAndAllPData K.S) (pderivGt : RangeInclusionDepDepData K dep τ) (R : DepSubmoduleSubgroupEquivDepData K dep τ) (x : DepMatrixCarrier K dep) :
    K.S.EvalGtNcardCondition K.μ fun P => (x.2 : ℕ) + 1 ≤ rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity x.1) → ∀ m : ℕ,
      m * Real.log (P.1 : ℕ) + logHeightLeFinrank_2 K dep (zModGtSub K dep x.1 x.2) + K.realInProof_2 ≤
        logHeightLeFinrank_2 K dep (zModGtSub K dep x.1 ((x.2 : ℕ) + 1)) → m * Real.log (P.1 : ℕ) ≤ K.J →
      SubgroupEquivSubmoduleCondition (X := A.X P.1) R.Z ((A.natDegreeNeEval_2 P.1).isUnitIffEval ((m : ℝ≥0) • R.yp))
        (powNeZero (updateTop (zModGtSub K dep x.1 ((x.2 : ℕ) + 1)) (zModGtSub K dep x.1 x.2)
          (((P.1 : ℕ) : ℤ) ^ m)))
        (K.π / (K.Q : ℝ) ^ 20) (m * K.erImpl 59) := by
  by_cases hx : (x.2 : ℕ) + 1 ≤ rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity x.1)
  · have hi1 : (x.2 : ℕ) + 1 ≤ K.Q ^ 13 + 1 := hx.trans (pderivGt.ringHomMembership_2 (G.FamElimInrDepNilData.submatrixIdentity x.1)).2.1
    have hi0Impl : (x.2 : ℕ) ≤ K.Q ^ 13 + 1 := (Nat.le_succ _).trans hi1
    have hNeInProof : zModGtSub K dep x.1 ((x.2 : ℕ) + 1) ≠ zModGtSub K dep x.1 x.2 := by
      intro h
      have := (pderivGt.inlInjEqEq _ _ _ _ hi1 hi0Impl h).2
      omega
    have hSubalgebraMemArithmetic : IntMetricSpaceMulActionDepClass.int (zModGtSub K dep x.1 ((x.2 : ℕ) + 1)) = IntMetricSpaceMulActionDepClass.int (zModGtSub K dep x.1 x.2) :=
      (pderivGt.kind.1 _ _).trans (pderivGt.kind.1 _ _).symm
    have hMatrixBound : logHeightLeFinrank_2 K dep (zModGtSub K dep x.1 x.2) + 2 * K.realInProof_2 ≤
        logHeightLeFinrank_2 K dep (zModGtSub K dep x.1 ((x.2 : ℕ) + 1)) := by
      rw [pderivGt.hDepEqAdd _ _ hi0Impl, pderivGt.hDepEqAdd _ _ hi1]
      have := mulBoundInProof_128 hK
      push_cast
      linarith
    have e1 : (fun j => depInProof_5 K dep τ (zModGtSub K dep x.1 ((x.2 : ℕ) + 1), j)) =
        depInProof_3 (G.FamElimInrDepNilData.matrixDep x.1) ((x.2 : ℕ) + 1) :=
      funext fun j => pderivGt.hDepIdentity_2 _ _ j hx
    have e0 : (fun j => depInProof_5 K dep τ (zModGtSub K dep x.1 x.2, j)) = depInProof_3 (G.FamElimInrDepNilData.matrixDep x.1) x.2 :=
      funext fun j => pderivGt.hDepIdentity_2 _ _ j (Nat.le_of_succ_le hx)
    have hint : SubMembershipCondition (fun j => depInProof_5 K dep τ (zModGtSub K dep x.1 ((x.2 : ℕ) + 1), j))
        (fun j => depInProof_5 K dep τ (zModGtSub K dep x.1 x.2, j)) := by
      rw [e1, e0]
      exact pderivGt.lamBound_6 x.1 x.2
    exact matrixIdentity_5.mono (liouvilleInProof_17 K hK R.Z (logHeightLeFinrank_2 K dep) _ _ (depInProof_5 K dep τ) R.yp R.hElimGt
      (fun δ => (pderivGt.size δ).2) pderivGt.card.1 hNeInProof hSubalgebraMemArithmetic hMatrixBound R.toPDet.1 R.toPDet.2 hint) le_rfl
      fun P _ h _ => h
  · exact matrixIdentity_5.mono (matrixIdentity_5.of_forall (q := fun _ => True) fun _ _ => trivial) hK.valueNonneg_10
      fun _ _ _ h => absurd h hx

end DepStdCondition

open DepStdCondition in
theorem varArithmeticDep_2 : HeightTransferDepConditionCondition := by
  intro finishInProof transfer liouvilleInProof arithmeticCondition liouvilleInProof_17 A n ι _ _ K dep τ hN hS R finrankBound_7 M hFinrankBoundBound hM hMb
  have matrixIdentity_5 := finishInProof K.S
  have pderivGt := liouvilleInProof K dep τ hN hS
  have mk := arithmeticCondition K hN
  have hμ := hN.valueNonneg_10
  have hAlgebraMapNeZero := hN.lamBinEntropy_2.1
  have hMemFilterDistinct := hN.leMulOfOneLeLeftMulLeMulOfNonnegLe
  have stepsInProof := matrixIdentity_5.all (Finset.univ : Finset (DepMatrixCarrier K dep)) K.μ _
    fun x _ => logBound_235 liouvilleInProof_17 hN matrixIdentity_5 pderivGt R x
  have hMatrixIdentityIdentity_2 := matrixIdentity_5.all (Finset.range K.j₀) (K.S.lamBinEntropy_2 + K.S.lamBinEntropy_2)
    (fun l P => A.B.scalarColumnImage P.1 (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.U l) (R.h l • R.U l) ≤ K.S.η ∧
      A.B.scalarColumnImage P.1 (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.h l • R.U l) (R.U l) ≤ K.S.η)
    fun l hl => by
      have hU := (R.existsMatrixDiagonal.2.2 l (Finset.mem_range.1 hl).le).1
      have hSubmoduleIdentity_20 := (mk.mv (R.h l) (R.U l) hU.1).2.2.1 _ hU
      have hQ : 0 < K.Q := by have := hN.hLe_4; omega
      have hU' := mk.low _ _ hU (Nat.pow_le_pow_right hQ (by norm_num))
      have hLowIdentity_7 := mk.low _ _ hSubmoduleIdentity_20 (Nat.pow_le_pow_right hQ (by norm_num))
      exact matrixIdentity_5.and
        (matrixIdentity_5.mono (transfer K.S _ _ (lowIdentity_8 hN mk _ hU le_rfl) hLowIdentity_7).2.2 le_rfl
          fun _ _ h => h.1)
        (matrixIdentity_5.mono (transfer K.S _ _ (lowIdentity_8 hN mk _ hSubmoduleIdentity_20 le_rfl) hU').2.2 le_rfl
          fun _ _ h => h.1)
  have hy₀ : K.S.SubmoduleCondition (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) := by
    have h0 := (R.existsMatrixDiagonal.2.2 0 (Nat.zero_le _)).1
    rw [R.existsMatrixDiagonal.1] at h0
    exact lowIdentity_8 hN mk _ h0 (by norm_num)
  have argumentInProof_3 := matrixIdentity_5.all finrankBound_7.toFinset K.S.lamBinEntropy_2
    (fun ω P => A.B.scalarColumnImage P.1 (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.S.η)
    fun ω _ => matrixIdentity_5.mono (transfer K.S _ _ hy₀
      (mk.low 1 _ (R.depInProof_16 ω).1 (hN.oneLePow 200))).2.2 le_rfl fun _ _ h => h.1
  have hLevelIdentity := matrixIdentity_5.depth M (K.Q * K.J) hM hMb
  have univInvFun := matrixIdentity_5.and (matrixIdentity_5.and (matrixIdentity_5.and stepsInProof hMatrixIdentityIdentity_2) argumentInProof_3) hLevelIdentity
  have hPowEqBy_17 := hN.powStrictBound_2 15
  have hU : ((Finset.univ : Finset (DepMatrixCarrier K dep)).card : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    rw [Finset.card_univ]; exact_mod_cast pderivGt.card.2.1
  have hQ1Impl : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    simpa using hN.relLe (show 1 ≤ 15 by norm_num)
  have hQ2Impl : 2 * (K.Q : ℝ) ^ 2 ≤ (K.Q : ℝ) ^ 15 :=
    le_trans (by linarith [hN.powStrictBound_2 2]) (hN.powLeF (show 2 < 15 by norm_num))
  have hC : (finrankBound_7.toFinset.card : ℝ) ≤ (K.Q : ℝ) ^ 15 :=
    le_trans (by exact_mod_cast (List.toFinset_card_le finrankBound_7).trans hFinrankBoundBound) hQ1Impl
  have hR : ((Finset.range K.j₀).card : ℝ) ≤ (K.Q : ℝ) ^ 2 := by
    rw [Finset.card_range]; exact_mod_cast hN.depth.2.2
  have realInProof_73 : (K.Q : ℝ) * K.J ≤ K.μ :=
    (mul_le_mul_of_nonneg_right (by simpa using hN.relLe (show 1 ≤ 20 by norm_num))
      hN.valuePos_3.le).trans hN.powBoundInProof_83
  have t1 := mul_le_mul_of_nonneg_right hU hμ
  have t2 := mul_le_mul hC hMemFilterDistinct hAlgebraMapNeZero hPowEqBy_17.le
  have t3Impl : ((Finset.range K.j₀).card : ℝ) * (K.S.lamBinEntropy_2 + K.S.lamBinEntropy_2) ≤ (K.Q : ℝ) ^ 15 * K.μ :=
    calc ((Finset.range K.j₀).card : ℝ) * (K.S.lamBinEntropy_2 + K.S.lamBinEntropy_2)
        ≤ (K.Q : ℝ) ^ 2 * (K.μ + K.μ) :=
          mul_le_mul hR (by linarith) (by linarith) (hN.powStrictBound_2 2).le
      _ = 2 * (K.Q : ℝ) ^ 2 * K.μ := by ring
      _ ≤ (K.Q : ℝ) ^ 15 * K.μ := mul_le_mul_of_nonneg_right hQ2Impl hμ
  have univPiFinset : 2 * ((K.Q : ℝ) * K.J) ≤ (K.Q : ℝ) ^ 15 * K.μ :=
    calc 2 * ((K.Q : ℝ) * K.J) ≤ 2 * K.μ := by linarith
      _ ≤ (K.Q : ℝ) ^ 15 * K.μ :=
        mul_le_mul_of_nonneg_right (le_trans (by linarith [hN.leTransOnePosLe]) hQ1Impl) hμ
  have hmarkedImpl := mul_le_mul_of_nonneg_right (hN.powLeF (show 15 < 60 by norm_num)) hμ
  obtain ⟨P, hP, ⟨⟨hPs, hSubringGtMvPolynomial⟩, hPc⟩, hNatDegreeLeN⟩ := matrixIdentity_5.cardInProof_4 univInvFun (hN.xLtCard (by nlinarith))
  have hlq : Real.log (P.1 : ℕ) ≤ K.S.memOfValuationLeOne := (K.S.hP P hP).2
  have hLqNonneg : 0 < Real.log (P.1 : ℕ) := Real.log_pos (by exact_mod_cast P.1.2.one_lt)
  have hIntermediateFieldMembership := addBound_196 hN
  have fieldRangeInProof_3 := divLeSelfValuePosLe hN
  have hzJ := hN.logDetEqMax.2.2.1
  have hzs := hN.logDetEqMax.1
  have hpos : 0 ≤ (K.L - K.realInProof_2) / Real.log (P.1 : ℕ) := div_nonneg (by linarith) hLqNonneg.le
  have hhi : (⌊(K.L - K.realInProof_2) / Real.log (P.1 : ℕ)⌋₊ : ℝ) * Real.log (P.1 : ℕ) ≤ K.L - K.realInProof_2 :=
    (le_div_iff₀ hLqNonneg).1 (Nat.floor_le hpos)
  have hlo : K.L - K.realInProof_2 <
      ((⌊(K.L - K.realInProof_2) / Real.log (P.1 : ℕ)⌋₊ : ℝ) + 1) * Real.log (P.1 : ℕ) :=
    (div_lt_iff₀ hLqNonneg).1 (Nat.lt_floor_add_one _)
  have hmpos : 0 < ⌊(K.L - K.realInProof_2) / Real.log (P.1 : ℕ)⌋₊ :=
    Nat.floor_pos.2 ((one_le_div hLqNonneg).2 (by linarith))
  refine ⟨P.1, ⌊(K.L - K.realInProof_2) / Real.log (P.1 : ℕ)⌋₊,
    ⟨(hN.subInProof P hP).2, hmpos, by linarith, hhi, fun β i hi => ?_,
      fun l hl => hSubringGtMvPolynomial l (Finset.mem_range.2 hl)⟩, hNatDegreeLeN,
    fun ω hω => hPc ω (List.mem_toFinset.2 hω)⟩
  have hi1 : i < K.Q ^ 13 + 1 := Nat.lt_of_succ_le (hi.trans (pderivGt.ringHomMembership_2 (G.FamElimInrDepNilData.submatrixIdentity β)).2.1)
  have hMatrixBound : (⌊(K.L - K.realInProof_2) / Real.log (P.1 : ℕ)⌋₊ : ℝ) * Real.log (P.1 : ℕ) +
      logHeightLeFinrank_2 K dep (zModGtSub K dep β i) + K.realInProof_2 ≤ logHeightLeFinrank_2 K dep (zModGtSub K dep β (i + 1)) := by
    rw [pderivGt.hDepEqAdd β i hi1.le, pderivGt.hDepEqAdd β (i + 1) hi1]
    push_cast
    linarith
  exact hPs ⟨β, ⟨i, hi1⟩⟩ (Finset.mem_univ _) hi _ hMatrixBound (by linarith)

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction
open Arithmetic.E (submoduleInProof_16)
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

namespace DepPrimesCondition

variable {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type}

theorem depInProof_92 {σ τ ρ C : Type} (φ : (σ → ℤ) → τ → ℤ)
    (ψ : (τ → ℤ) → ρ → ℤ) :
    powNeZero (C := C) (ψ ∘ φ) = powNeZero ψ ∘ powNeZero φ := rfl

theorem depInProof_90 {σ C : Type} : powNeZero (C := C) (id : (σ → ℤ) → σ → ℤ) = id := rfl

section
variable (K : RealDepData A n) (dep : ι → ℕ)

def depInProof_54 (u : ℤ) (c : FamElimInrDepNilData dep → ℕ) (v : toLexInProof K dep → ℤ) : toLexInProof K dep → ℤ
  | .inl x => if (x.2 : ℕ) + 1 ≤ c x.1 then
      ∑ k ∈ Finset.range ((x.2 : ℕ) + 2), u ^ ((x.2 : ℕ) + 1 - k) * v (zModGtSub K dep x.1 k)
    else v (.inl x)
  | .inr x => v (.inr x)

variable {K dep}

theorem depEqId (u : ℤ) : depInProof_54 K dep u 0 = id := by
  funext v x
  cases x with
  | inl x => simp [depInProof_54]
  | inr x => rfl

theorem depIdentity_54 (τ : ι → ℝ≥0) (u : ℤ) :
    depInProof_54 K dep u (fun β => rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β)) = depInProof_8 K dep τ u := by
  funext v x
  cases x <;> rfl

theorem depEqInl_3 (β : FamElimInrDepNilData dep) {i : ℕ} (h : i < K.Q ^ 13 + 1) :
    zModGtSub K dep β (i + 1) = .inl (β, ⟨i, h⟩) := by
  change Sum.inl (β, Fin.ofNat _ i) = _
  congr
  exact Fin.ext (by simp [Nat.mod_eq_of_lt h])

theorem depEqRange_2 (u : ℤ) (c : FamElimInrDepNilData dep → ℕ) (v : toLexInProof K dep → ℤ)
    (β : FamElimInrDepNilData dep) {i : ℕ} (hi : i ≤ c β) (hQ : i ≤ K.Q ^ 13 + 1) :
    depInProof_54 K dep u c v (zModGtSub K dep β i) =
      ∑ k ∈ Finset.range (i + 1), u ^ (i - k) * v (zModGtSub K dep β k) := by
  cases i with
  | zero => simp [depInProof_54, zModGtSub]
  | succ j =>
    rw [depEqInl_3 β (by omega)]
    simp only [depInProof_54]
    simp only [hi, ↓reduceIte]

theorem depEqUpdateTop [DecidableEq ι] (u : ℤ) (c : FamElimInrDepNilData dep → ℕ) (β : FamElimInrDepNilData dep)
    (hc : c β < K.Q ^ 13 + 1) :
    depInProof_54 K dep u (c + Pi.single β 1) =
      updateTop (zModGtSub K dep β (c β + 1)) (zModGtSub K dep β (c β)) u ∘ depInProof_54 K dep u c := by
  funext v x
  have hr := depEqInl_3 (K := K) β hc
  simp only [Function.comp_apply, updateTop]
  by_cases hx : x = zModGtSub K dep β (c β + 1)
  · subst hx
    rw [Function.update_self, depEqRange_2 u c v β le_rfl hc.le, hr]
    simp only [depInProof_54, Pi.add_apply, Pi.single_eq_same, le_refl, ↓reduceIte,
      show ¬ (c β + 1 ≤ c β) from by omega]
    rw [Finset.sum_range_succ, Finset.mul_sum, add_comm, Nat.sub_self, pow_zero, one_mul, ← hr]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ c β := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show c β + 1 - k = (c β - k) + 1 by omega, pow_succ']
    ring
  · rw [Function.update_of_ne hx]
    cases x with
    | inr x => rfl
    | inl x =>
      obtain ⟨β', i'⟩ := x
      have hcondImpl : ((i' : ℕ) + 1 ≤ (c + Pi.single β 1 : FamElimInrDepNilData dep → ℕ) β') ↔
          ((i' : ℕ) + 1 ≤ c β') := by
        by_cases hb : β' = β
        · subst hb
          have hNeInProof : (i' : ℕ) ≠ c β' := by
            intro he
            apply hx
            rw [hr]
            congr
            exact Fin.ext he
          simp only [Pi.add_apply, Pi.single_eq_same]
          omega
        · simp [hb]
      simp only [depInProof_54]
      by_cases h1 : (i' : ℕ) + 1 ≤ c β'
      · simp only [h1, hcondImpl.mpr h1, ↓reduceIte]
      · have h2 := mt hcondImpl.mp h1
        simp only [h1, h2, ↓reduceIte]

end

theorem sumEqDep [Fintype ι] [DecidableEq ι] (depInProof_138 : PrimesLocCondition) {K : RealDepData A n}
    {dep : ι → ℕ} {τ : ι → ℝ≥0} (bGt : RangeInclusionDepDepData K dep τ) {q : Nat.Primes}
    (Z : toLexInProof K dep × K.C → submoduleInProof_16) (pt : A.X q) (u : ℤ)
    {p δ : ℝ} (hZImpl : ∀ α, Loc (Z α))
    (hstepImpl : ∀ (β : FamElimInrDepNilData dep) (i : ℕ), i + 1 ≤ rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β) →
      SubgroupEquivSubmoduleCondition Z pt (powNeZero (updateTop (zModGtSub K dep β (i + 1)) (zModGtSub K dep β i) u)) p δ) :
    ∀ (N : ℕ) (c : FamElimInrDepNilData dep → ℕ), (∀ β, c β ≤ rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β)) → ∑ β, c β = N →
      SubgroupEquivSubmoduleCondition Z pt (powNeZero (depInProof_54 K dep u c)) (N * p) (N * δ) := by
  obtain ⟨hidImpl, -, hcomp, -⟩ := depInProof_138 Z pt hZImpl
  intro N
  induction N with
  | zero =>
    intro c _ hsum
    have hc : c = 0 := funext fun β => (Finset.sum_eq_zero_iff.mp hsum) β (Finset.mem_univ β)
    subst hc
    simpa [depEqId, depInProof_90] using hidImpl
  | succ N ih =>
    intro c hle hsum
    obtain ⟨β, hβ⟩ : ∃ β, c β ≠ 0 := by
      by_contra hallImpl
      push Not at hallImpl
      simp [hallImpl] at hsum
    set c₀ := Function.update c β (c β - 1) with hc₀
    have hsplit : c = c₀ + Pi.single β 1 := by
      funext β'
      by_cases hb : β' = β
      · subst hb; simp [c₀]; omega
      · simp [c₀, hb]
    have hInfinitePlaceEqLog : ∑ β', c₀ β' = N := by
      have := hsum
      rw [hsplit] at this
      simpa [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single'] using this
    have hTopEqBy : ∀ β', c₀ β' ≤ rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β') := by
      intro β'
      by_cases hb : β' = β
      · subst hb; simp only [c₀, Function.update_self]; exact (Nat.sub_le _ _).trans (hle _)
      · simp only [c₀, Function.update_of_ne hb]; exact hle β'
    have hAddIdentity_53 : c₀ β + 1 = c β := by simp [c₀]; omega
    have htop : c₀ β + 1 ≤ rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β) := hAddIdentity_53 ▸ hle β
    have hQ : c₀ β < K.Q ^ 13 + 1 := by
      have := (bGt.ringHomMembership_2 (G.FamElimInrDepNilData.submatrixIdentity β)).2.1
      omega
    have algebraMapInProof_147 := hcomp _ _ _ _ _ _ (ih c₀ hTopEqBy hInfinitePlaceEqLog) (hstepImpl β (c₀ β) htop)
    rw [← depInProof_92, ← depEqUpdateTop u c₀ β hQ, ← hsplit] at algebraMapInProof_147
    convert algebraMapInProof_147 using 1 <;> push_cast <;> ring

end DepPrimesCondition

open DepPrimesCondition in
theorem depHshape : DepConditionCondition_10 := by
  intro hLtInProof_13 depInProof_138 A n ι _ _ K dep τ hPreIdentity hshapeImpl q Z pt u p δ hZImpl hp hδ hstepImpl
  have bGt := hLtInProof_13 K dep τ hPreIdentity hshapeImpl
  obtain ⟨-, hmono, -, -⟩ := depInProof_138 Z pt hZImpl
  have hN : ∑ β : FamElimInrDepNilData dep, rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β) ≤ K.Q ^ 15 :=
    calc ∑ β : FamElimInrDepNilData dep, rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β) ≤ ∑ _β : FamElimInrDepNilData dep, (K.Q ^ 13 + 1) :=
          Finset.sum_le_sum fun β _ => (bGt.ringHomMembership_2 _).2.1
      _ = Fintype.card (DepMatrixCarrier K dep) := by simp [DepMatrixCarrier, Fintype.card_prod]
      _ ≤ K.Q ^ 15 := bGt.card.2.1
  have hN' : ((∑ β : FamElimInrDepNilData dep, rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    exact_mod_cast hN
  have algebraMapInProof_147 := sumEqDep depInProof_138 bGt Z pt u hZImpl (fun β i hi => hstepImpl β i hi) _
    (fun β => rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β)) (fun _ => le_rfl) rfl
  rw [depIdentity_54] at algebraMapInProof_147
  exact hmono _ _ _ _ _ algebraMapInProof_147 (mul_le_mul_of_nonneg_right hN' hp)
    (mul_le_mul_of_nonneg_right hN' hδ)

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard
open Arithmetic.E (submoduleInProof_16 LocMeasureCondition subalgebraMvPolynomial submoduleInProof_21)
open Arithmetic.E.RuleSystemTransfer (eNNRealIdentity)
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

namespace DepPrimesCondition_4

variable {A : SubmoduleMaskElimMaskData} {q : Nat.Primes}

theorem distBound_95 (m : ℕ) (y y' : A.M.F) :
    dist ((A.natDegreeNeEval_2 q).isUnitIffEval ((m : ℝ≥0) • y)) ((A.natDegreeNeEval_2 q).isUnitIffEval ((m : ℝ≥0) • y')) ≤ m * dist y y' := by
  refine ((A.natDegreeNeEval_2 q).integralIdentityIdentity _ _).1.trans ?_
  rw [L2Filtration.eqOrNeFieldSimpEq, L2Filtration.eqOrNeFieldSimpEq, RadialMetricAction.distIdentity, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (L2Filtration.distBound_2 (A.natDegreeNeEval_2 q).totalRank_eq_one y y') (Nat.cast_nonneg m)

theorem distBound_99 (g : subgroupEquiv) (m : ℕ) (y : A.M.F) :
    dist (g • (A.natDegreeNeEval_2 q).isUnitIffEval ((m : ℝ≥0) • y)) ((A.natDegreeNeEval_2 q).isUnitIffEval ((m : ℝ≥0) • y)) ≤ m * dist (g • y) y := by
  have h : g • (A.natDegreeNeEval_2 q).isUnitIffEval ((m : ℝ≥0) • y) = (A.natDegreeNeEval_2 q).isUnitIffEval ((m : ℝ≥0) • (g • y)) :=
    (A.placeEq q g ((m : ℝ≥0) • y) y ((A.natDegreeNeEval_2 q).isUnitIffEval y)).1.symm.trans
      (congrArg (A.natDegreeNeEval_2 q).isUnitIffEval (A.toMassActSubmoduleSystemChainData.subgroupEquivNatAbsEq g (m : ℝ≥0) y))
  rw [h]
  exact distBound_95 m (g • y) y

end DepPrimesCondition_4

open DepPrimesCondition_4 in
theorem depLoc : DepConditionCondition_9 := by
  intro liouvilleInProof liouvilleInProof_4 liouvilleInProof_2 liouvilleInProof_5 liouvilleInProof_3 liouvilleInProof_13 liouvilleInProof_14 A n ι _ _ K dep τ hK hS R q m hG
  have hDepIdentity_6 := liouvilleInProof K dep τ hK hS
  have fderivInProof_19 := liouvilleInProof_4 K dep τ hK hS
  have hloc : ∀ α, Loc (R.Z α) := R.hElimGt.1
  have hbig : ∀ α, K.realInProof_2 ≤ logHeightLeFinrank_2 K dep α := fun α => (hDepIdentity_6.size α).2
  have hfam : K.S.FamImpl R.Z ((10 : ℕ) * K.π) :=
    ((liouvilleInProof_5 K hK).2 R.Z (logHeightLeFinrank_2 K dep) R.hElimGt hDepIdentity_6.card.1).1 hbig 10 (by norm_num)
  have hc : (1 : ℕ) + 1 ≤ K.Q ^ 59 := by
    have h := hK.powBoundInProof_13 (i := 0) (j := 59) (by norm_num)
    rw [pow_zero, mul_one] at h
    linarith
  have hLeRflIdentity_3 : 1 ≤ K.erImpl 60 := hK.oneBound_7 le_rfl
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨?_, ?_, ?_⟩
  ·
    have hL := liouvilleInProof_14 K dep τ hK hS q R.Z ((A.natDegreeNeEval_2 q).isUnitIffEval ((m : ℝ≥0) • R.yp)) (((q : ℕ) : ℤ) ^ m)
      (K.π / (K.Q : ℝ) ^ 20) (m * K.erImpl 59) hloc (div_nonneg hK.arithmeticOrder.1.le (hK.powStrictBound_2 20).le)
      (mul_nonneg hm (hK.valuePos_4 59).le) hG.step
    have hB := (liouvilleInProof_13 R.Z ((A.natDegreeNeEval_2 q).isUnitIffEval ((m : ℝ≥0) • R.yp)) hloc).2.2.2 _ _ _ (R.mvPolynomialEqAeval q m) hL
    have h5 := liouvilleInProof_3 K hK R.Z (K.mvPolynomialIffEval _) (aevalEqCoeff K dep τ) (depInProof_5 K dep τ) R.y₀ R.yp (K.erImpl 60) (K.erImpl 60)
      100 100 1 1 hfam R.depInProof_9 R.toPDet.2 (by norm_num) (by norm_num) hc
    have hdist : dist R.yp R.y₀ ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.erImpl 60 + K.erImpl 60 + 1) := by
      rw [dist_comm]
      linarith [(abs_le.1 h5.1).2, fderivInProof_19.topIdentity]
    have hd : dist ((A.natDegreeNeEval_2 q).isUnitIffEval ((m : ℝ≥0) • R.yp)) (R.mvPolynomialEqAeval q m) ≤
        m * (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.erImpl 60 + K.erImpl 60 + 1)) :=
      (distBound_95 m R.yp R.y₀).trans (mul_le_mul_of_nonneg_left hdist hm)
    have e1 : (K.Q : ℝ) ^ 15 * (m * K.erImpl 59) = m * K.erImpl 44 := by
      rw [mul_left_comm, hK.powIdentity_4 (a := 15) (i := 44) (j := 59) (by norm_num)]
    have hQ2Impl : 100 ≤ (K.Q : ℝ) ^ 2 := by
      have h := hK.powLeF (i := 0) (j := 2) (by norm_num)
      rwa [pow_zero, mul_one] at h
    have hunit : K.erImpl 44 + 2 * (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.erImpl 60 + K.erImpl 60 + 1)) ≤
        2 * (K.Q : ℝ) ^ 2 * K.lam := by
      have hLogIdentity_13 : K.erImpl 44 ≤ K.lam :=
        (hK.powLePowOfLeOneInvPosLe (i := 0) (j := 44) (by norm_num)).trans_eq RealDepData.LamLowDepData.lamIdentity_3
      have relIndexInProof_2 : K.erImpl 60 ≤ K.lam :=
        (hK.powLePowOfLeOneInvPosLe (i := 0) (j := 60) (by norm_num)).trans_eq RealDepData.LamLowDepData.lamIdentity_3
      have hQl : 100 * K.lam ≤ (K.Q : ℝ) ^ 2 * K.lam := mul_le_mul_of_nonneg_right hQ2Impl hK.lamStrictBound.le
      linarith [hK.lamBound_3]
    have hp : (K.Q : ℝ) ^ 15 * (K.π / (K.Q : ℝ) ^ 20) ≤ K.π / 4 := by
      rw [hK.powIdentity_15 K.π (a := 15) (i := 5) (j := 20) (by norm_num)]
      have h := hK.powLeF (i := 0) (j := 5) (by norm_num)
      rw [pow_zero, mul_one] at h
      exact div_le_div_of_nonneg_left hK.arithmeticOrder.1.le (by norm_num) (by linarith)
    refine (liouvilleInProof_13 R.Z (R.mvPolynomialEqAeval q m) hloc).2.1 _ _ _ _ _ hB hp ?_
    rw [e1]
    have hmuImpl := mul_le_mul_of_nonneg_left hunit hm
    nlinarith [hd, hmuImpl]
  ·
    intro g hoff
    have hElimIdentity_7 : LocMeasureCondition (R.Z ∘ Prod.map Sum.inl id) (K.filterInProof_4 (logHeightLeFinrank_2 K dep ∘ Sum.inl)) 0 :=
      Arithmetic.E.arithmeticElimInr.1 R.Z _ 0 R.hElimGt
        ⟨Prod.map Sum.inl id, Sum.inl_injective.prodMap Function.injective_id⟩
    have hFamIdentity_2 : K.S.FamImpl (R.Z ∘ Prod.map Sum.inl id) ((10 : ℕ) * K.π) :=
      ((liouvilleInProof_5 K hK).2 _ (logHeightLeFinrank_2 K dep ∘ Sum.inl) hElimIdentity_7 hDepIdentity_6.card.2.1).1 (fun α => hbig _) 10
        (by norm_num)
    have hpullImpl : TopBotCondition id (K.mvPolynomialIffEval (DepMatrixCarrier K dep)) (K.mvPolynomialIffEval (DepMatrixCarrier K dep)) :=
      ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
    have hoff' : subalgebraMvPolynomial (submoduleInProof_21 g (R.Z ∘ Prod.map Sum.inl id)) (eNNRealIdentity id (R.Z ∘ Prod.map Sum.inl id))
        ((1 : ℕ) * K.π) := by
      rw [Nat.cast_one, one_mul]
      exact hoff
    have h2 := (liouvilleInProof_2 K hK (R.Z ∘ Prod.map Sum.inl id) (K.mvPolynomialIffEval (DepMatrixCarrier K dep))).carry
      (R.Z ∘ Prod.map Sum.inl id) id (K.mvPolynomialIffEval (DepMatrixCarrier K dep)) g (rangeInclusionDep K dep τ) R.y₀ (K.erImpl 60) 99 1 1
      (fun α => hloc _) hoff' hpullImpl R.inlDep
    have h3 := liouvilleInProof_3 K hK (R.Z ∘ Prod.map Sum.inl id) (K.mvPolynomialIffEval (DepMatrixCarrier K dep)) (rangeInclusionDep K dep τ) (rangeInclusionDep K dep τ)
      (g • R.y₀) R.y₀ (K.erImpl 60) (K.erImpl 60) 99 100 1 1 hFamIdentity_2 h2 R.inlDep (by norm_num) (by norm_num) hc
    have hy : dist (g • R.y₀) R.y₀ ≤ 3 * K.erImpl 60 := by
      linarith [(abs_le.1 h3.1).2, h3.2.2.2.2]
    exact (distBound_99 g m R.y₀).trans (mul_le_mul_of_nonneg_left hy hm)
  ·
    have h4 := liouvilleInProof_3 K hK R.Z (K.mvPolynomialIffEval _) (aevalEqCoeff K dep τ) (aevalEqCoeff K dep τ) R.y₀ R.y₀ (K.erImpl 60) (K.erImpl 60)
      100 100 1 1 hfam R.depInProof_9 R.depInProof_9 (by norm_num) (by norm_num) hc
    have hN : 0 ≤ radius R.y₀.shiftByNegFirstMoment := by
      have h := dist_nonneg (x := (A.natDegreeNeEval_2 q).isUnitIffEval R.y₀) (y := L2Point.o)
      rwa [GeometryPlace.distIdentity_5] at h
    have hlu : m * Real.log (q : ℕ) ≤ K.L := by linarith [hG.hi, hK.logDetEqMax.1]
    unfold LogDistCondition DepSubmoduleSubgroupEquivDepData.mvPolynomialEqAeval
    rw [GeometryPlace.distIdentity_5, L2Filtration.eqOrNeFieldSimpEq, valuationIdentity_3, NNReal.coe_natCast]
    calc Real.log (q : ℕ) * (m * radius R.y₀.shiftByNegFirstMoment) = (m * Real.log (q : ℕ)) * radius R.y₀.shiftByNegFirstMoment := by ring
      _ ≤ K.L * radius R.y₀.shiftByNegFirstMoment := mul_le_mul_of_nonneg_right hlu hN
      _ ≤ K.L * (valuationLtOne K.S (aevalEqCoeff K dep τ) 0 + K.erImpl 60) :=
          mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 h4.2.2.1).2]) hK.valuePos_8.le
      _ = K.L * valuationLtOne K.S (aevalEqCoeff K dep τ) 0 + K.erImpl 73 * K.J := by rw [mul_add, RealDepData.LamLowDepData.mulEqAdd_2]
      _ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J := by
          have hLamIdentity_6 : K.erImpl 73 ≤ K.lam :=
            (hK.powLePowOfLeOneInvPosLe (i := 0) (j := 73) (by norm_num)).trans_eq RealDepData.LamLowDepData.lamIdentity_3
          have h8Impl := hK.powLeF (i := 0) (j := 8) (by norm_num)
          rw [pow_zero, mul_one] at h8Impl
          have hLamEqDivEqMulInv : K.erImpl 73 * K.J ≤ (K.Q : ℝ) ^ 8 * K.lam / 2 * K.J :=
            mul_le_mul_of_nonneg_right (by nlinarith [hK.lamStrictBound]) hK.valuePos_3.le
          linarith [fderivInProof_19.all]

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

end
