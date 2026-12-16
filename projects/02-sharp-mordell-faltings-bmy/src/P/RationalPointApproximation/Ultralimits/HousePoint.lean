import P.GaussianGeometryEstimates.Ultralimits.Shift
import P.RationalPointApproximation.Ultralimits.FieldIdentitySubmatrixCondition
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LogBound
import P.GaussianGeometryEstimates.Ultralimits.ExistsIdealMvPolynomial

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction IsCompleteCAT0
open Arithmetic.E (submoduleInProof_16 LocMeasureCondition subalgebraMvPolynomial submoduleInProof_21 ZModCondition)
open Arithmetic.E.RuleSystemTransfer (eNNRealIdentity)

namespace ElimLogCondition
variable {A : SubmoduleMaskElimMaskData} {n : ℕ} {S : SubReadSurjReadData A n} {P : A.PrImpl} {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] {w : 𝒜 → A.idealMvPowerSeries} {j : Fin n}
  {K : ℕ} {N : Fin (K + 2) → ℤ} {s : A.idealMvPowerSeries} {E : FilterPrimesPrimesCondition A n P (𝒜 ⊕ 𝒜)} {u y : Fin (K + 2) → (A.finrankBound P).M.F} {x : (A.finrankBound P).M.F}
  {e : ℝ} (hP : P ∈ S.W) (valuationIdentity_2 : IsUniformLocal fun ω α => E α ω) (frame : MatrixCondition_2 P (finsuppEqAdd w 0))
  (inj : Function.Injective fun v => (N v : ZMod P.1)) (unit : ∀ v, IsUnit (P.2 s - (N v : WittVectorSubfieldCarrier P.1)))
  (hd : ∀ v, dist (y v) (S.mvPolynomialEqAeval (finsuppEqAdd w (N v)) (arithmeticAllDegreesForm_4 j) P E) ≤ e) (hu : ∀ v, dist (u v) (ncardCard v • y v) ≤ 2)
  (hx : dist x (evalIdentity_7 P.1 (fun v => onePointAlgebraicClosure (N v : ZMod P.1)) u (onePointSubfield_2 (P.2 s))) ≤ 1)
include hP valuationIdentity_2 frame inj unit hd hu hx

theorem distLeAdd_20 : dist x ((∑ v : Fin (K + 2), ncardCard v) • S.mvPolynomialEqAeval (finsuppEqAdd w s) (arithmeticAllDegreesForm_4 j) P E) ≤
    (2 + K / 2) * e + (1 + 2 * (K + 2) + √(2 * S.κ)) := by
  have exact := (S.cont P hP).fibre E _ j K N ncardCard (P.2 s) valuationIdentity_2 frame inj unit (if_pos (by simp)) (if_pos (by simp))
    fun v => by unfold ncardCard; split_ifs <;> norm_num
  simp only [← map_intCast P.2, ← matrixIdentity_285] at exact
  have evalBoundInProof := (distBound_22 (A.finrankBound P).mass P.1 (N := fun v => onePointAlgebraicClosure (N v : ZMod P.1)) (PrimesMassTheory.injectiveGtZMod.comp inj) u
    (fun v => ncardCard v • S.mvPolynomialEqAeval (finsuppEqAdd w (N v)) (arithmeticAllDegreesForm_4 j) P E) (onePointSubfield_2 (P.2 s))).1
  have sum : ∑ v, dist (u v) (ncardCard v • S.mvPolynomialEqAeval (finsuppEqAdd w (N v)) (arithmeticAllDegreesForm_4 j) P E) ≤ (2 + K / 2) * e + 2 * (K + 2) := by
    refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (ncardCard v : ℝ) * e + 2) fun v _ => ?_).trans_eq ?_
    · have triImpl := dist_triangle (u v) (ncardCard v • y v) (ncardCard v • S.mvPolynomialEqAeval (finsuppEqAdd w (N v)) (arithmeticAllDegreesForm_4 j) P E)
      rw [RadialMetricAction.distIdentity] at triImpl
      linarith [hu v, mul_le_mul_of_nonneg_left (hd v) (ncardCard v).coe_nonneg]
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul, minEqQ]
      simp
      ring
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add hx (evalBoundInProof.trans sum)) exact).trans_eq (by ring))

theorem powLeMul_13 (mulMemOfReal : MetricSpaceDistCondition) {r ρ : ℝ} (tendstoGtAtTop : 0 < r) (he : 2 * e ≤ r) (hy : ∀ v, radius (y v) = ρ)
    (hr : ∀ t, radius (S.mvPolynomialEqAeval (finsuppEqAdd w t) (arithmeticAllDegreesForm_4 j) P E) = r ∧ (S.mvPolynomialEqAeval (finsuppEqAdd w t) (arithmeticAllDegreesForm_4 j) P E).firstMoment = 0) :
    r * ((2 + K / 2) * ρ - 2 * (K + 2) - 4 * e - 1) - K * e ^ 2 - S.κ ≤ radius x.shiftByNegFirstMoment * r := by
  have hm : ArithmeticProofFramework.totalRank ((A.finrankBound P).M.Sub Unit) = 1 := (A.finrankBound P).mass
  have aevalEqAlgebraMap := (S.cont P hP).aevalEqAlgebraMap E _ (arithmeticAllDegreesForm_4 j) (fun _ : Unit => false) (fun _ => true) (K + 2) N u (P.2 s) valuationIdentity_2 frame
    (by rintro (_ | _) (_ | _) h <;> simp_all) (fun _ => lamBound_6 j) inj unit
  simp only [← map_intCast P.2, ← matrixIdentity_285, subEqCard_3, Finset.univ_unique, Finset.sum_singleton] at aevalEqAlgebraMap
  have hDistBound_18 : ∑ v, r * (r - dist (u v) (S.mvPolynomialEqAeval (finsuppEqAdd w (N v)) (arithmeticAllDegreesForm_4 j) P E)) - S.κ ≤
      conePairing (evalIdentity_7 P.1 (fun v => onePointAlgebraicClosure (N v : ZMod P.1)) u (onePointSubfield_2 (P.2 s))) (S.mvPolynomialEqAeval (finsuppEqAdd w s) (arithmeticAllDegreesForm_4 j) P E) :=
    (hr 0).1 ▸ aevalEqAlgebraMap
  have onePointInfinite := powLeDist_5 mulMemOfReal tendstoGtAtTop he (fun v => (hr (N v)).1) hy hd hu
  have isOpenMemTarget := matrixLeDist (S.mvPolynomialEqAeval (finsuppEqAdd w s) (arithmeticAllDegreesForm_4 j) P E)
    (evalIdentity_7 P.1 (fun v => onePointAlgebraicClosure (N v : ZMod P.1)) u (onePointSubfield_2 (P.2 s))) x
  have cs := (abs_le.1 (matrixLeMul x.shiftByNegFirstMoment (S.mvPolynomialEqAeval (finsuppEqAdd w s) (arithmeticAllDegreesForm_4 j) P E).shiftByNegFirstMoment)).2
  have c₂ := mul_le_mul_of_nonneg_left ((L2Filtration.rBound_2 hm _).trans_eq (hr s).1) (valueNonneg x.shiftByNegFirstMoment)
  rw [L2Filtration.matrixIdentity_23 hm, (hr s).2, mul_zero, sub_zero, matrixIdentity] at cs
  rw [(hr s).1, dist_comm, matrixIdentity] at isOpenMemTarget
  linarith [mul_le_mul_of_nonneg_left hx tendstoGtAtTop.le]
end ElimLogCondition
open ElimLogCondition

theorem housePoint : TypConditionCardConditionCondition := by
  intro algebraMapGt house point move boxFrame finishInProof_8 mulMemOfReal finish A n L hN 𝒜 _ _ z z' w j u D c ok completionIdentity u0 hu lift Z hElimGt
  have zero : (fun b => cond b (Sum.elim 0 w) (Sum.elim w 0) : Bool → 𝒜 ⊕ 𝒜 → A.idealMvPowerSeries) = finsuppEqAdd w 0 := by
    funext b l
    cases b <;> cases l <;> simp [finsuppEqAdd]
  rw [zero] at lift
  obtain ⟨y, ⟨fin, lab, hD⟩, rep⟩ := lift Z hElimGt
  obtain ⟨K, un⟩ : ∃ K, FieldIdentitySubmatrixCondition L K := ⟨_, sumEqSubmodule hN⟩
  have M := algebraMapGt L.S
  have card : (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) ≤ L.N := by exact_mod_cast ok.card
  have cUImpl : (c : ℝ) ≤ L.U := by exact_mod_cast ok.logLeFinrank
  have hAlgebraMapNeZero_2 := hN.arithmeticOrder.1
  have K0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have evalEqZero_3 : L.S.FamImpl Z L.π := fun P hP => ((boxFrame Z _ L.x hElimGt).1 L.S ok.factorialBound P hP).imp fun E h => ⟨h.1, h.2.trans
    ((mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le).trans un.arithmeticOrder.1)⟩
  obtain ⟨N, aevalInProof_81⟩ : ∃ N : Fin (K + 2) → ℤ, ∀ v : Fin (K + 2), N v = -(((v : ℕ) : ℤ) + 1) := ⟨_, fun _ => rfl⟩
  have neg : ∀ v, N v < 0 := fun v => by rw [aevalInProof_81]; omega
  have le : ∀ v, |N v| ≤ (K + 2 : ℕ) := fun v => by
    have := v.2
    rw [abs_of_neg (neg v), aevalInProof_81]
    omega
  have atTopAlgebraMap : ∀ v, ∃ g : subgroupEquiv, subalgebraMvPolynomial (submoduleInProof_21 g Z) (eNNRealIdentity (fun x => x + shift (N v) x) Z) L.π := fun v => by
    refine ((boxFrame Z _ L.x hElimGt).2 (Set.range Sum.inl) (shift (N v)) ?_ ?_ ?_).imp fun g h => le_trans h
      ((mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le).trans un.arithmeticOrder.2)
    · rintro (α | α) x x' h
      · exact congrArg (N v * ·) (h (.inr α) (by simp))
      · rfl
    · rintro x (α | α) h
      · simp at h
      · rfl
    · rintro x hx (α | α)
      · have h₁ : |(N v : ℝ)| ≤ Real.exp L.x := le_trans (by exact_mod_cast le v) un.range.2.2.1
        simp only [shift, Sum.elim_inl, Int.cast_mul, abs_mul]
        refine (mul_le_mul h₁ (hx (.inr α)) (abs_nonneg _) (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add, Real.exp_le_exp, Sum.elim_inr]
        linarith [completionIdentity α]
      · simpa [shift] using (Real.exp_pos _).le
  choose g off using atTopAlgebraMap
  have measurableSetLeVolume : ∀ v : Fin (K + 2), ∃ y', A.FamIsClosedIInterData L.ρ (ncardCard v * A.D y) y' ∧ dist y' (ncardCard v • y) ≤ 2 := fun v => by
    unfold ncardCard
    split_ifs
    · exact ⟨y, ⟨fin, lab, by simp⟩, by simp⟩
    · obtain ⟨y', f, l, d, isOpenMemTarget⟩ := A.supportMonomialLeDist fin lab.existsComputableEffectiveCase 2⁻¹
      refine ⟨y', ⟨f, l.mono (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.ceil_le.2 ?_) (Nat.sub_one_lt (n := L.ρ) ?_))), d⟩, isOpenMemTarget⟩
      · have : (4 : ℝ) ≤ L.ρ := by exact_mod_cast un.range.2.2.2
        rw [Nat.cast_sub (by have := un.range.2.2.2; omega)]
        push_cast
        linarith
      · have := un.range.2.2.2
        omega
  choose p obj isOpenMemTarget using measurableSetLeVolume
  obtain ⟨C⟩ := L.S.bGt.aevalEqAlgebraMap.cardInProof_4 (K + 2) L.ρ (K + 2) N (fun v => g v • p v)
    (fun v v' h => Fin.ext (by rw [aevalInProof_81, aevalInProof_81] at h; omega)) le (by omega)
    fun v => ⟨(obj v).1.valuationStrictBound _, TransIsBigOCeilLtAddOneTheory.mapTopMapBot (obj v).2.1 _⟩
  have hSumEqBy : ∑ v, A.D (g v • p v) ≤ (2 + K / 2) * (D + c * L.h) := by
    refine (Finset.sum_le_sum fun v _ => (A.actNatAbsEq (g v) (obj v).1).trans_le (obj v).2.2).trans ?_
    rw [← Finset.sum_mul, minEqQ]
    exact mul_le_mul_of_nonneg_left hD (by positivity)
  have ne : ∀ v, (u : A.idealMvPowerSeries) ≠ N v := fun v h => by
    have : (u : ℤ) = N v := by exact_mod_cast h
    have := neg v
    omega
  have u1 : (0 : ℝ) < u := by exact_mod_cast u0
  have hByIdentity_47 : modularFormCard.varLocalHeight (u : A.idealMvPowerSeries) ≤ L.J := by
    have := (house (0 : A.idealMvPowerSeries) 0).2.2.2.2.2.2.1 u L.J ((Real.log_natCast_nonneg u).trans hu)
      (by simpa using (Real.log_le_iff_le_exp u1).1 hu)
    rwa [Int.cast_natCast] at this
  have ch := mul_le_mul_of_nonneg_right cUImpl un.height.1
  have red := finishInProof_8 L.S C u _ (2 * L.J) ne un.range.2.1 (le_trans (add_le_add (hSumEqBy.trans (mul_le_mul_of_nonneg_left
    (show _ ≤ L.top by linarith [ok.ht, un.height.2.1]) (by positivity))) le_rfl) un.height.2.2.2) (by linarith [un.lamBinEntropy_2.2.1])
  have good := M.mono (M.and rep red) (m' := ((c + 1 : ℕ) : ℝ) * L.μ₁) (by rw [Nat.cast_succ c]; linarith [un.lamBinEntropy_2.1]) fun _ _ h => h
  have onePointInfinite : ∀ P ∈ L.S.W, L.S.MatrixConditionZModCondition P Z (finsuppEqAdd w 0) (arithmeticAllDegreesForm_4 j) y (c * L.ε) (100 * L.π) → ∀ E,
      ZModCondition ((P.1 : ℕ) ^ n) Z E (90 * L.π) →
      (∀ v, dist (A.resInProof P (g v • y)) (L.S.mvPolynomialEqAeval (finsuppEqAdd w (N v)) (arithmeticAllDegreesForm_4 j) P E) ≤ c * L.ε) ∧
      ∀ v, dist (A.resInProof P (g v • p v)) (ncardCard v • A.resInProof P (g v • y)) ≤ 2 := fun P hP h E hE =>
    ⟨fun v => ((move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g v) _ hElimGt.1 (off v) (shiftGt_3 w (N v))).2 E
      ⟨hE.1, hE.2.trans (by linarith)⟩, fun v => by
      rw [← SubmoduleMaskElimMaskData.resIdentity, show (ncardCard v • g v • y : A.M.F) = g v • ncardCard v • y from (A.toMassActSubmoduleSystemChainData.subgroupEquivNatAbsEq _ _ _).symm]
      refine ((SubmoduleMaskElimMaskData.distBound_3 P).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul, _root_.dist_smul]
      exact isOpenMemTarget v⟩
  have frames : ∀ P ∈ L.S.W, MatrixCondition_2 P (finsuppEqAdd w 0) → ∀ t, MatrixCondition_2 P (finsuppEqAdd w t) := fun P hP f t => by
    obtain ⟨E, hE⟩ := evalEqZero_3 P hP
    have := ((point L.S P _ E hP f hE.1).mvPolynomialDvdAeval (fun _ : Unit => false) (fun _ => true) (fun _ => t)
      ⟨fun _ _ _ => rfl, by simp⟩).1
    rwa [show matrixInProof_31 (fun _ : Unit => false) (fun _ => true) (fun _ => t) (finsuppEqAdd w 0) = finsuppEqAdd w t by
      funext b l; cases b <;> cases l <;> simp [finsuppEqAdd, matrixInProof_31]] at this
  obtain ⟨k, hk⟩ : ∃ k : ℝ≥0, k = ∑ v : Fin (K + 2), ncardCard v := ⟨_, rfl⟩
  have algebraMapIdentity_6 : (k : ℝ) = 2 + K / 2 := by rw [hk, NNReal.coe_sum, minEqQ]
  have placeForm : ∀ P ∈ L.S.W, L.S.MatrixConditionZModCondition P Z (finsuppEqAdd w 0) (arithmeticAllDegreesForm_4 j) y (c * L.ε) (100 * L.π) ∧
      Function.Injective (fun v => (N v : ZMod P.1)) ∧ (∀ v, IsUnit (P.2 u - (N v : WittVectorSubfieldCarrier P.1))) ∧ dist (A.resInProof P (C.ringHomBound u))
        (evalIdentity_7 P.1 (fun v => onePointAlgebraicClosure (N v : ZMod P.1)) (fun v => A.resInProof P (g v • p v)) (onePointSubfield_2 (P.2 u))) ≤ 1 → ∀ E, ZModCondition ((P.1 : ℕ) ^ n) Z E (90 * L.π) →
      dist (A.resInProof P (C.ringHomBound u)) (k • L.S.mvPolynomialEqAeval (finsuppEqAdd w u) (arithmeticAllDegreesForm_4 j) P E) ≤ k * (c * L.ε + L.ε / 2) :=
    fun P hP h E hE => by
      have := distLeAdd_20 (x := A.resInProof P (C.ringHomBound u)) (s := (u : A.idealMvPowerSeries)) hP hE.1 h.1.1 h.2.1 h.2.2.1
        (onePointInfinite P hP h.1 E hE).1 (onePointInfinite P hP h.1 E hE).2 h.2.2.2
      rw [algebraMapIdentity_6, hk]
      linarith [un.placeForm.2.2]
  have height : A.D (C.ringHomBound u) ≤ k * (D + L.κ₁ * Real.log u + (c + 1 : ℕ) * L.h) := by
    obtain ⟨P, hP, h, inj, unit, hx⟩ := M.cardInProof_4 good
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by push_cast; linarith) un.lamBinEntropy_2.2.2.2) un.lamBinEntropy_2.2.2.1)
    obtain ⟨E, distInProof_12⟩ := evalEqZero_3 P hP
    have hE : ZModCondition ((P.1 : ℕ) ^ n) Z E (90 * L.π) := ⟨distInProof_12.1, distInProof_12.2.trans (by linarith)⟩
    have hx := hx.trans un.placeForm.2.1
    have hm : ArithmeticProofFramework.totalRank (A.M.Sub Unit) = 1 := A.eNNRealLeMetric
    have e0 : 0 ≤ c * L.ε := mul_nonneg (Nat.cast_nonneg _) un.placeForm.1.le
    have normLeEval := sumBound_41 j L.S
    obtain ⟨valueNeZero_21, lo, small, G₁, G₂⟩ := un.mvPolynomialInProof_4 (valuationLtOne L.S (arithmeticAllDegreesForm_4 j) 0) _ (Real.sqrt_nonneg _) e0 (mul_le_mul_of_nonneg_right cUImpl un.placeForm.1.le)
      normLeEval.1 (normLeEval.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ok.sum 2)
        (mul_nonneg (Nat.cast_nonneg _) L.S.hValueNonneg_3)))
    have hr := fun t => ((point L.S P _ E hP (frames P hP h.1 t) hE.1).metric (arithmeticAllDegreesForm_4 j) (arithmeticAllDegreesForm_4 j)).2
    have existsMatrixFull : ∀ (a : subgroupEquiv) (x : A.M.F), radius (a • x) = radius x := fun a x =>
      (pow_left_inj₀ (valueNonneg _) (valueNonneg _) two_ne_zero).1 (by rw [← matrixEqPow, ← matrixEqPow]; exact A.toMassActSubmoduleSystemChainData.matrixIdentity_34 a x x)
    have tendstoGtAtTop := (half_pos valueNeZero_21).trans_le lo
    have low := powLeMul_13 hP hE.1 h.1 inj unit (onePointInfinite P hP h E hE).1 (onePointInfinite P hP h E hE).2 hx mulMemOfReal tendstoGtAtTop small
      (fun v => (SubmoduleMaskElimMaskData.resIdentity_3 P _).trans (existsMatrixFull _ y)) fun t => ⟨(hr t).1, (hr t).2.1⟩
    have statement_eq_proof_type : radius (A.resInProof P (C.ringHomBound u)).shiftByNegFirstMoment = radius (C.ringHomBound u).shiftByNegFirstMoment := by
      rw [L2Filtration.shiftByNegFirstMoment, SubmoduleMaskElimMaskData.resIdentity_2, ← SubmoduleMaskElimMaskData.resIdentity_9, SubmoduleMaskElimMaskData.resIdentity_3, L2Filtration.shiftByNegFirstMoment]
    have up : radius (C.ringHomBound u).shiftByNegFirstMoment ≤ k * (valuationLtOne L.S (arithmeticAllDegreesForm_4 j) 0 + (c * L.ε + L.ε / 2)) := by
      have triImpl : radius (A.resInProof P (C.ringHomBound u)) ≤ _ + RadialMetricAction.radius (k • L.S.mvPolynomialEqAeval (finsuppEqAdd w u) (arithmeticAllDegreesForm_4 j) P E) :=
        dist_triangle (A.resInProof P (C.ringHomBound u)) (k • L.S.mvPolynomialEqAeval (finsuppEqAdd w u) (arithmeticAllDegreesForm_4 j) P E) 0
      rw [SubmoduleMaskElimMaskData.resIdentity_3, valuationIdentity_3, (hr u).1] at triImpl
      linarith [L2Filtration.rBound_2 hm (C.ringHomBound u), placeForm P hP ⟨h, inj, unit, hx⟩ E hE]
    have sumBound_17 : ∑ v, radius (g v • p v).shiftByNegFirstMoment ≤ (2 + K / 2) * radius y + 2 * (K + 2) := by
      refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (ncardCard v : ℝ) * radius y + 2) fun v _ => ?_).trans_eq ?_
      · have triImpl : radius (p v) ≤ _ + RadialMetricAction.radius (ncardCard v • y) := dist_triangle (p v) (ncardCard v • y) 0
        rw [valuationIdentity_3] at triImpl
        linarith [L2Filtration.rBound_2 hm (g v • p v), existsMatrixFull (g v) (p v), isOpenMemTarget v]
      · rw [Finset.sum_add_distrib, ← Finset.sum_mul, minEqQ]
        simp
        ring
    rw [statement_eq_proof_type] at low
    have mvPolynomialInProof := L.S.hValueNonneg_3
    have mvPolynomialInProof_4 := mulBoundInProof_15 (S := ∑ v, radius (g v • p v).shiftByNegFirstMoment) (valueNonneg _) k.coe_nonneg (by linarith [un.placeForm.1]) valueNeZero_21 lo up
      (by linarith [mul_le_mul_of_nonneg_right sumBound_17 tendstoGtAtTop.le]) (by positivity) G₁ G₂
    have law := L.S.bGt.aevalEqAlgebraMap.mvPolynomialInProof_4 C u u0 neg
    have := mul_le_mul_of_nonneg_left mvPolynomialInProof_4 (Real.log_natCast_nonneg u)
    have one := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 + K / 2 by linarith) un.height.1
    rw [algebraMapIdentity_6] at this ⊢
    push_cast at law ⊢
    have err := un.height.2.2.1
    push_cast at err
    linarith
  obtain ⟨y', obj', coeffEqAeval⟩ := finish L hN Z Z id (finsuppEqAdd w u) (finsuppEqAdd w u) (arithmeticAllDegreesForm_4 j) (C.ringHomBound u) 1 k _ (c * L.ε + L.ε / 2) _
    (by rw [← NNReal.coe_pos, algebraMapIdentity_6]; positivity) (L.S.bGt.aevalEqAlgebraMap.height C u ne).1 height
    (M.mono good le_rfl fun P hP h => ⟨frames P hP h.1.1 u, fun E hE => by
      rw [SubReadSurjReadData.mvPolynomialEqAeval, (L.S.cont P hP).matrixNeZero.smul E _ k _ hE.1 (frames P hP h.1.1 u)]
      exact placeForm P hP ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans un.placeForm.2.1⟩ E hE⟩) evalEqZero_3 hElimGt.1
    (le_trans (show eventProbability (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ 0 by simp [ResidueGeometry.eventProbability]) hAlgebraMapNeZero_2.le)
    ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩ ok.card ok.sum
  refine ⟨y', obj', ?_⟩
  rwa [show c * L.ε + L.ε / 2 + L.ε / 2 = ((c + 1 : ℕ) : ℝ) * L.ε by push_cast; ring] at coeffEqAeval

end Arithmetic.AllDegreesForm.GaussianGeometryMethod
