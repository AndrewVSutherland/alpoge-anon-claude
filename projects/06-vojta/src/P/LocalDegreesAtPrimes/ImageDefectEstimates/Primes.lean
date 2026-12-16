import P.LocalDegreesAtPrimes.ImageDefectEstimates.ArithmeticAllDegreesFormCondition
import P.LocalDegreesAtPrimes.ImageDefectEstimates.FinTransEq
import P.LocalDegreesAtPrimes.ImageDefectEstimates.MatrixGrpOver
import P.LocalDegreesAtPrimes.ImageDefectEstimates.SubIdentity
import P.LocalDegreesAtPrimes.ImageDefectEstimates.DegIdentityEquivFin
import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.HasSumLogMulPadicValInt

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace MatrixConditionCondition_9
open SubmoduleSystem SubmoduleSystem.Sub Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.ElimConditionValuationCondition

variable (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem opSupSupEqRightLe (t : Matrix κ ι A.idealMvPowerSeries) {X Y : (A.natDegreeNeEval_2 ℓ).T.toSubmoduleSystem.Sub ι} (h : X ≤ Y) :
    A.B.op ℓ t X ≤ A.B.op ℓ t Y := by
  have e := A.B.op_sup ℓ t X Y
  rw [sup_eq_right.2 h] at e
  rw [e]
  exact le_sup_left

omit [Fintype ι] [Fintype μ] in
theorem mulIdentity_230 (s : Matrix μ κ A.idealMvPowerSeries) (t : Matrix κ ι A.idealMvPowerSeries) : mvPolynomialFractionRing (s * t) = mvPolynomialFractionRing s * mvPolynomialFractionRing t :=
  Matrix.map_mul (f := algebraMap A.idealMvPowerSeries A.F)

omit [Fintype ι] in
theorem matrixEqOne_80 [DecidableEq ι] : mvPolynomialFractionRing (1 : Matrix ι ι A.idealMvPowerSeries) = 1 := by
  ext i j
  simp only [mvPolynomialFractionRing, Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp

omit [Fintype ι] in
theorem matrixIdentity_269 [DecidableEq ι] (c : A.idealMvPowerSeries) :
    mvPolynomialFractionRing (c • (1 : Matrix ι ι A.idealMvPowerSeries)) = (c : A.F) • (1 : Matrix ι ι A.F) := by
  ext i j
  simp only [mvPolynomialFractionRing, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

omit [Fintype ι] [Fintype κ] in
theorem matrixIdentity_108 (t : Matrix κ ι ℤ) : mvPolynomialFractionRing (intMatrixCast (𝓞 A.F) t) = intMatrixCast A.F t := by
  ext i j
  simp [mvPolynomialFractionRing, intMatrixCast]

theorem matrixEqX [DecidableEq ι] (X : (A.natDegreeNeEval_2 ℓ).T.toSubmoduleSystem.Sub ι) : A.B.op ℓ (1 : Matrix ι ι A.idealMvPowerSeries) X = X := by
  have e := A.B.matrixInProof_101 ℓ (1 : Matrix ι ι ℤ) X
  rwa [show intMatrixCast (𝓞 A.F) (1 : Matrix ι ι ℤ) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one,
    SubmoduleSystem.Sub.matrixEqS] at e

theorem leAntisymmMulEqOneCommEq [DecidableEq ι] {t t' : Matrix ι ι A.idealMvPowerSeries} (h : t' * t = 1) (S : A.M.Sub ι) :
    A.B.grpOver ℓ (S.map (mvPolynomialFractionRing t)) = A.B.op ℓ t (A.B.grpOver ℓ S) := by
  refine le_antisymm ?_ (A.B.matrixSub_2 ℓ t S)
  have h' : t * t' = 1 := mul_eq_one_comm.1 h
  calc A.B.grpOver ℓ (S.map (mvPolynomialFractionRing t)) = A.B.op ℓ t (A.B.op ℓ t' (A.B.grpOver ℓ (S.map (mvPolynomialFractionRing t)))) := by
        rw [← A.B.op_mul, h', matrixEqX]
    _ ≤ A.B.op ℓ t (A.B.grpOver ℓ ((S.map (mvPolynomialFractionRing t)).map (mvPolynomialFractionRing t'))) := opSupSupEqRightLe A ℓ t (A.B.matrixSub_2 ℓ t' _)
    _ = A.B.op ℓ t (A.B.grpOver ℓ S) := by
        rw [SubmoduleSystem.Sub.hIdentity, ← mulIdentity_230, h, matrixEqOne_80, SubmoduleSystem.Sub.matrixEqS]

theorem matrixMapApplyEq_2 (e : ℕ) : BinaryForms.linearMulMatrix (1 : A.idealMvPowerSeries) 0 e = intMatrixCast (𝓞 A.F) (BinaryForms.linearMulMatrix (1 : ℤ) 0 e) := by
  ext i j
  simp only [BinaryForms.linearMulMatrix, intMatrixCast, Matrix.map_apply]
  split_ifs <;> simp

theorem mulEqOne_63 (e : ℕ) : ∃ r : Matrix (Fin e) (Fin (e + 1)) ℤ, r * BinaryForms.linearMulMatrix (1 : ℤ) 0 e = 1 :=
  BinaryForms.matrixEqOne_15 isCoprime_one_left e

theorem arithmeticAllDegreesFormEq (e : ℕ) (Y : A.M.Sub (Fin e)) :
    A.B.grpOver ℓ (Y.map (mvPolynomialFractionRing (BinaryForms.linearMulMatrix (1 : A.idealMvPowerSeries) 0 e))) = (A.B.grpOver ℓ Y).map (BinaryForms.linearMulMatrix (1 : ℤ) 0 e) := by
  obtain ⟨r, hr⟩ := mulEqOne_63 e
  rw [matrixMapApplyEq_2, matrixIdentity_108]
  exact Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory.PrimesPadicValIntCondition.grpOverIdentity_8 A ℓ hr Y

theorem aevalAevalEqEvalEval (hM : IsCoprimeMatrixCondition) {s Q : A.idealMvPowerSeries} (hc : IsCoprime s Q) (e : ℕ) :
    ∃ (u u' : Matrix (Fin (e + 1)) (Fin (e + 1)) A.idealMvPowerSeries) (w w' : Matrix (Fin e) (Fin e) A.idealMvPowerSeries),
      u' * u = 1 ∧ w' * w = 1 ∧ BinaryForms.linearMulMatrix Q (-s) e = u' * (BinaryForms.linearMulMatrix (1 : A.idealMvPowerSeries) 0 e * w) := by
  obtain ⟨t, t', h⟩ := hM A.idealMvPowerSeries s Q hc
  refine ⟨t (e + 1), t' (e + 1), t e, t' e, (h (e + 1)).1, (h e).1, ?_⟩
  rw [← (h e).2.2, ← Matrix.mul_assoc, (h (e + 1)).1, Matrix.one_mul]

theorem mulIdentitySubmoduleSystemEq (hM : IsCoprimeMatrixCondition) {s Q : A.idealMvPowerSeries} (hc : IsCoprime s Q) (e : ℕ) (S : A.M.Sub (Fin e)) :
    A.B.grpOver ℓ (S.map (mvPolynomialFractionRing (BinaryForms.linearMulMatrix Q (-s) e))) = A.B.op ℓ (BinaryForms.linearMulMatrix Q (-s) e) (A.B.grpOver ℓ S) := by
  obtain ⟨u, u', w, w', hu, hw, hl⟩ := aevalAevalEqEvalEval A hM hc e
  rw [hl, mulIdentity_230, mulIdentity_230, ← SubmoduleSystem.Sub.hIdentity, ← SubmoduleSystem.Sub.hIdentity,
    leAntisymmMulEqOneCommEq A ℓ (mul_eq_one_comm.1 hu), arithmeticAllDegreesFormEq, leAntisymmMulEqOneCommEq A ℓ hw,
    ← A.B.matrixInProof_101, ← matrixMapApplyEq_2, ← A.B.op_mul, ← A.B.op_mul, Matrix.mul_assoc]

theorem mulIdentitySubmoduleSystemEq_2 (hM : IsCoprimeMatrixCondition) (hL : RelMatrixSubMixedEmbeddingData A.B) {q : Nat.Primes} {n : A.X q}
    (hn : A.B.MatrixCondition_4 q n) {s Q : A.idealMvPowerSeries} (hc : IsCoprime s Q) (e : ℕ) (S : A.M.Sub (Fin e)) :
    A.B.grpOverPrimes q (S.map (mvPolynomialFractionRing (BinaryForms.linearMulMatrix Q (-s) e))) n = A.B.grpOverPrimes q S n := by
  obtain ⟨u, u', w, w', hu, hw, hl⟩ := aevalAevalEqEvalEval A hM hc e
  obtain ⟨r, hr⟩ := mulEqOne_63 e
  rw [hl, mulIdentity_230, mulIdentity_230, ← SubmoduleSystem.Sub.hIdentity, ← SubmoduleSystem.Sub.hIdentity,
    hL.hMulIdentity_2 q u' u _ n (mul_eq_one_comm.1 hu) hn, NumberFieldPrimesPlaceDegData.grpOverPrimes, arithmeticAllDegreesFormEq,
    ClosedSubmoduleSystem.limUnderEqInfCommEq hr (A.B.hGrpOverIdentity q _).1 n.pt.2, ← NumberFieldPrimesPlaceDegData.grpOverPrimes, hL.hMulIdentity_2 q w w' S n hw hn]


omit [Fintype ι] in
theorem matrixIdentity_165 [DecidableEq ι] (c : ℤ) :
    intMatrixCast (𝓞 A.F) (c • (1 : Matrix ι ι ℤ)) = (c : A.idealMvPowerSeries) • (1 : Matrix ι ι A.idealMvPowerSeries) := by
  ext i j
  simp only [intMatrixCast, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

theorem sIdentity_26 {e : ℕ} {l : Matrix (Fin (e + 1)) (Fin e) A.idealMvPowerSeries} {r : Matrix (Fin e) (Fin (e + 1)) A.idealMvPowerSeries} {Q : ℕ}
    (hQ : 0 < Q) (hr : r * l = (Q : A.idealMvPowerSeries) ^ e • 1) (S : A.M.Sub (Fin e)) :
    (S.map (mvPolynomialFractionRing l)).map (mvPolynomialFractionRing r) = S := by
  have hu : IsUnit ((((Q : A.idealMvPowerSeries) ^ e : A.idealMvPowerSeries) : A.F)) := by
    refine Ne.isUnit ?_
    push_cast
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 hQ.ne')
  rw [SubmoduleSystem.Sub.hIdentity, ← mulIdentity_230, hr, matrixIdentity_269, SubmoduleSystem.Sub.smulMemMapSmulEq hu, SubmoduleSystem.Sub.matrixEqS]

theorem submoduleSystemEqBot {e : ℕ} {l : Matrix (Fin (e + 1)) (Fin e) A.idealMvPowerSeries} {r : Matrix (Fin e) (Fin (e + 1)) A.idealMvPowerSeries}
    {Q : ℕ} (hQ : 0 < Q) (hr : r * l = (Q : A.idealMvPowerSeries) ^ e • 1) (S : A.M.Sub (Fin e)) :
    S.map (mvPolynomialFractionRing l) ⊓ SubmoduleSystem.Sub.comap (mvPolynomialFractionRing r) (⊥ : A.M.Sub (Fin e)) = ⊥ := by
  have hu : IsUnit ((((Q : A.idealMvPowerSeries) ^ e : A.idealMvPowerSeries) : A.F)) := by
    refine Ne.isUnit ?_
    push_cast
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 hQ.ne')
  rw [← SubmoduleSystem.Sub.comapSubmoduleIdentity_2, SubmoduleSystem.Sub.comapEqV, ← mulIdentity_230, hr, matrixIdentity_269,
    SubmoduleSystem.Sub.comapSubmoduleIdentity_6 hu, SubmoduleSystem.Sub.comapIffValuation_4, inf_bot_eq, SubmoduleSystem.Sub.subEqBot_2]

theorem eNNRealIdentity_14 (hM : IsCoprimeMatrixCondition) {s : A.idealMvPowerSeries} {Q : ℕ} (hQ : 0 < Q) (hc : IsCoprime s (Q : A.idealMvPowerSeries)) {e : ℕ}
    {r : Matrix (Fin e) (Fin (e + 1)) A.idealMvPowerSeries} (hr : r * BinaryForms.linearMulMatrix (Q : A.idealMvPowerSeries) (-s) e = (Q : A.idealMvPowerSeries) ^ e • 1)
    (S : A.M.Sub (Fin e)) :
    A.B.relGrpOver_4 ℓ r (S.map (mvPolynomialFractionRing (BinaryForms.linearMulMatrix (Q : A.idealMvPowerSeries) (-s) e))) =
      ENNReal.ofReal (padicValInt ℓ ((Q : ℤ) ^ e) * FiniteMassSubmoduleSystem.rank S) := by
  have hq : ((Q : ℤ) ^ e) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hQ.ne')
  have hk := PrimesMatrixCondition_5.relEqENNReal_14 A ℓ (1 : Matrix (Fin e) (Fin e) ℤ) S (subIdentity_23 A ℓ 1 S).2.2.1
    (Nat.cast_nonneg (padicValInt ℓ ((Q : ℤ) ^ e)))
  rw [SubmoduleSystem.Sub.matrixEqS, show intMatrixCast A.F (1 : Matrix (Fin e) (Fin e) ℤ) = 1 from
    Matrix.map_one _ Int.cast_zero Int.cast_one, SubmoduleSystem.Sub.matrixEqS] at hk
  rw [NumberFieldPrimesPlaceDegData.relGrpOver_4, sIdentity_26 A hQ hr, mulIdentitySubmoduleSystemEq A ℓ hM hc, ← A.B.op_mul, hr,
    show ((Q : A.idealMvPowerSeries) ^ e) = (((Q : ℤ) ^ e : ℤ) : A.idealMvPowerSeries) by push_cast; rfl, ← matrixIdentity_165, A.B.matrixInProof_101,
    A.B.normLeN ℓ _ (A.B.hGrpOverIdentity ℓ S).1.1 _ hq]
  exact hk

def primesInProof_6 (Q : ℕ) : Finset Nat.Primes := (Finset.range (Q + 1)).subtype Nat.Prime

theorem primesEqLog_2 {Q : ℕ} (hQ : 0 < Q) (e : ℕ) :
    ∑ ℓ ∈ primesInProof_6 Q, Real.log ℓ * (padicValInt ℓ ((Q : ℤ) ^ e) : ℝ) = e * Real.log Q := by
  rw [← (hasSum_log_mul_padicValInt ((Q : ℤ) ^ e)).unique (hasSum_sum_of_ne_finset_zero ?_)]
  · push_cast
    rw [abs_of_nonneg (by positivity), Real.log_pow]
  · intro ℓ hℓ
    have hlt : Q < (ℓ : ℕ) := by
      have h : ¬ (ℓ : ℕ) < Q + 1 := fun h => hℓ (Finset.mem_subtype.2 (Finset.mem_range.2 h))
      omega
    have hnd : ¬ ((ℓ : ℕ) : ℤ) ∣ (Q : ℤ) ^ e := by
      intro hd
      rw [← Nat.cast_pow, Int.natCast_dvd_natCast] at hd
      exact absurd (Nat.le_of_dvd hQ (ℓ.2.dvd_of_dvd_pow hd)) (by omega)
    rw [padicValInt.eq_zero_of_not_dvd hnd]
    simp

theorem logBound_127 {s : A.idealMvPowerSeries} {Q : ℕ} (hQ : 0 < Q) (hs : house (s : A.F) ≤ Q) {e : ℕ} {x : A.idealMvPowerSeries}
    (hx : x = 0 ∨ ∃ a < e, x = s ^ a * (Q : A.idealMvPowerSeries) ^ (e - 1 - a)) : varLocalHeight x ≤ ((e - 1 : ℕ) : ℝ) * Real.log Q := by
  have hQ1Impl : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have key : max 1 (house (x : A.F)) ≤ (Q : ℝ) ^ (e - 1) := by
    refine max_le (one_le_pow₀ hQ1Impl) ?_
    rcases hx with rfl | ⟨a, ha, rfl⟩
    · simp [NumberField.house]
    · have e' : ((s ^ a * (Q : A.idealMvPowerSeries) ^ (e - 1 - a) : A.idealMvPowerSeries) : A.F) = ((Q ^ (e - 1 - a) : ℕ) : A.F) * (s : A.F) ^ a := by
        push_cast
        ring
      rw [e', house_nat_mul]
      calc ((Q ^ (e - 1 - a) : ℕ) : ℝ) * house ((s : A.F) ^ a) ≤ (Q : ℝ) ^ (e - 1 - a) * (Q : ℝ) ^ a := by
            push_cast
            exact mul_le_mul_of_nonneg_left ((house_pow _ a).le.trans
              (pow_le_pow_left₀ (house_nonneg _) hs a)) (by positivity)
        _ = (Q : ℝ) ^ (e - 1) := by rw [← pow_add]; congr 1; omega
  calc varLocalHeight x = Real.log (max 1 (house (x : A.F))) := rfl
    _ ≤ Real.log ((Q : ℝ) ^ (e - 1)) := Real.log_le_log (by positivity) key
    _ = ((e - 1 : ℕ) : ℝ) * Real.log Q := Real.log_pow _ _

theorem cardBound_204 (S : A.M.Sub ι) : FiniteMassSubmoduleSystem.rank S ≤ Fintype.card ι := by
  have h := FiniteMassSubmoduleSystem.strictMono_rank.monotone (le_top : S ≤ ⊤)
  rwa [FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, A.eNNRealLeMetric, mul_one] at h

end MatrixConditionCondition_9

open MatrixConditionCondition_9 in
theorem logMulNonneg : MatrixConditionCondition_9 := by
  intro hM hD A q n s Q e S himageInProof hn hQ hc hs hS
  obtain ⟨r, hr, hNormLeX⟩ := hD A.idealMvPowerSeries s (Q : A.idealMvPowerSeries) e
  have hQ1Impl : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hc0 : (0 : ℝ) ≤ ((e - 1 : ℕ) : ℝ) * Real.log Q := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hQ1Impl)
  obtain ⟨-, K⟩ := himageInProof.2 r (S.map (mvPolynomialFractionRing (BinaryForms.linearMulMatrix (Q : A.idealMvPowerSeries) (-s) e))) _ (primesInProof_6 Q)
    (SubmoduleSystem.GeneratedBy.map _ hS) hc0 fun k i => logBound_127 A hQ hs (hNormLeX k i)
  have hsum : ∑ ℓ ∈ primesInProof_6 Q, Real.log ℓ *
      (A.B.relGrpOver_4 ℓ r (S.map (mvPolynomialFractionRing (BinaryForms.linearMulMatrix (Q : A.idealMvPowerSeries) (-s) e)))).toReal = e * Real.log Q * FiniteMassSubmoduleSystem.rank S := by
    have ht : ∀ ℓ : Nat.Primes, Real.log ℓ *
        (A.B.relGrpOver_4 ℓ r (S.map (mvPolynomialFractionRing (BinaryForms.linearMulMatrix (Q : A.idealMvPowerSeries) (-s) e)))).toReal =
          Real.log ℓ * (padicValInt ℓ ((Q : ℤ) ^ e) : ℝ) * FiniteMassSubmoduleSystem.rank S := fun ℓ => by
      rw [eNNRealIdentity_14 A ℓ hM hQ hc hr, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (FiniteMassSubmoduleSystem.valueNonneg_5 _)),
        mul_assoc]
    rw [Finset.sum_congr rfl fun ℓ _ => ht ℓ, ← Finset.sum_mul, primesEqLog_2 hQ]
  rw [submoduleSystemEqBot A hQ hr, sIdentity_26 A hQ hr, (Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.ElimConditionValuationCondition.degIdentityEquivFin A).1, Fintype.card_fin, Fintype.card_fin, hsum,
    show e + 1 + e = 2 * e + 1 by omega] at K
  unfold degLog logFinrank_10
  rw [mulIdentitySubmoduleSystemEq_2 A hM himageInProof.1 hn hc]
  have hlg := cardBound_204 A S
  rw [Fintype.card_fin] at hlg
  have hValueNonneg_53 := FiniteMassSubmoduleSystem.valueNonneg_5 S
  have hσ : 0 ≤ logFinrank_6 A.F := by unfold logFinrank_6; positivity
  have differentiableOnEqExp := Real.log_nonneg hQ1Impl
  have hmid : FiniteMassSubmoduleSystem.rank S * Real.log Q ≤ e * Real.log Q * FiniteMassSubmoduleSystem.rank S - FiniteMassSubmoduleSystem.rank S * (((e - 1 : ℕ) : ℝ) * Real.log Q) := by
    rcases e with _ | e
    · have : FiniteMassSubmoduleSystem.rank S = 0 := le_antisymm (by simpa using hlg) hValueNonneg_53
      simp [this]
    · rw [Nat.add_sub_cancel]
      push_cast
      linarith
  have hσ' : FiniteMassSubmoduleSystem.rank S * logFinrank_6 A.F ≤ e * logFinrank_6 A.F := mul_le_mul_of_nonneg_right hlg hσ
  push_cast at K ⊢
  nlinarith
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
