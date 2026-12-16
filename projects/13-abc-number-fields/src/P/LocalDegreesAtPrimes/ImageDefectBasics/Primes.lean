import P.LocalDegreesAtPrimes.ImageDefectBasics.ArithmeticAllDegreesFormCondition
import P.LocalDegreesAtPrimes.ImageDefectBasics.FinTransEq
import P.LocalDegreesAtPrimes.ImageDefectBasics.MatrixSubCondition
import P.LocalDegreesAtPrimes.ImageDefectBasics.SubIdentity
import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.HasSumLogMulPadicValInt

section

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
theorem mulIdentity_230 (s : Matrix μ κ A.idealMvPowerSeries) (t : Matrix κ ι A.idealMvPowerSeries) : mvPolynomialFractionRing (s * t) =
    mvPolynomialFractionRing s * mvPolynomialFractionRing t :=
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

theorem matrixEqX [DecidableEq ι] (X : (A.natDegreeNeEval_2 ℓ).T.toSubmoduleSystem.Sub ι) :
    A.B.op ℓ (1 : Matrix ι ι A.idealMvPowerSeries) X = X := by
  have e := A.B.matrixInProof_101 ℓ (1 : Matrix ι ι ℤ) X
  rwa [show intMatrixCast (𝓞 A.F) (1 : Matrix ι ι ℤ) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one,
    SubmoduleSystem.Sub.matrixEqS] at e

theorem leAntisymmMulEqOneCommEq [DecidableEq ι] {t t' : Matrix ι ι A.idealMvPowerSeries} (h : t' * t = 1) (S : A.M.Sub ι) :
    A.B.grpOver ℓ (S.map (mvPolynomialFractionRing t)) = A.B.op ℓ t (A.B.grpOver ℓ S) := by
  refine le_antisymm ?_ (A.B.matrixSub_2 ℓ t S)
  have h' : t * t' = 1 := mul_eq_one_comm.1 h
  calc A.B.grpOver ℓ (S.map (mvPolynomialFractionRing t)) = A.B.op ℓ t
        (A.B.op ℓ t' (A.B.grpOver ℓ (S.map (mvPolynomialFractionRing t)))) := by
        rw [← A.B.op_mul, h', matrixEqX]
    _ ≤ A.B.op ℓ t (A.B.grpOver ℓ ((S.map (mvPolynomialFractionRing t)).map (mvPolynomialFractionRing t'))) :=
        opSupSupEqRightLe A ℓ t (A.B.matrixSub_2 ℓ t' _)
    _ = A.B.op ℓ t (A.B.grpOver ℓ S) := by
        rw [SubmoduleSystem.Sub.hIdentity, ← mulIdentity_230, h, matrixEqOne_80, SubmoduleSystem.Sub.matrixEqS]

theorem matrixMapApplyEq_2 (e : ℕ) : BinaryForms.linearMulMatrix (1 : A.idealMvPowerSeries) 0 e =
    intMatrixCast (𝓞 A.F) (BinaryForms.linearMulMatrix (1 : ℤ) 0 e) := by
  ext i j
  simp only [BinaryForms.linearMulMatrix, intMatrixCast, Matrix.map_apply]
  split_ifs <;> simp

theorem mulEqOne_63 (e : ℕ) : ∃ r : Matrix (Fin e) (Fin (e + 1)) ℤ,
    r * BinaryForms.linearMulMatrix (1 : ℤ) 0 e = 1 :=
  BinaryForms.matrixEqOne_15 isCoprime_one_left e

theorem arithmeticAllDegreesFormEq (e : ℕ) (Y : A.M.Sub (Fin e)) :
    A.B.grpOver ℓ (Y.map (mvPolynomialFractionRing (BinaryForms.linearMulMatrix (1 : A.idealMvPowerSeries) 0 e))) =
        (A.B.grpOver ℓ Y).map (BinaryForms.linearMulMatrix (1 : ℤ) 0 e) := by
  obtain ⟨r, hr⟩ := mulEqOne_63 e
  rw [matrixMapApplyEq_2, matrixIdentity_108]
  exact Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory.PrimesPadicValIntCondition.grpOverIdentity_8 A ℓ hr Y

theorem aevalAevalEqEvalEval (hM : IsCoprimeMatrixCondition) {s Q : A.idealMvPowerSeries} (hc : IsCoprime s Q) (e : ℕ) :
    ∃ (u u' : Matrix (Fin (e + 1)) (Fin (e + 1)) A.idealMvPowerSeries) (w w' : Matrix (Fin e) (Fin e) A.idealMvPowerSeries),
      u' * u = 1 ∧ w' * w = 1 ∧ BinaryForms.linearMulMatrix Q (-s) e = u' * (BinaryForms.linearMulMatrix (1 : A.idealMvPowerSeries) 0 e * w) := by
  obtain ⟨t, t', h⟩ := hM A.idealMvPowerSeries s Q hc
  refine ⟨t (e + 1), t' (e + 1), t e, t' e, (h (e + 1)).1, (h e).1, ?_⟩
  rw [← (h e).2.2, ← Matrix.mul_assoc, (h (e + 1)).1, Matrix.one_mul]

theorem mulIdentitySubmoduleSystemEq (hM : IsCoprimeMatrixCondition) {s Q : A.idealMvPowerSeries} (hc : IsCoprime s Q) (e : ℕ)
    (S : A.M.Sub (Fin e)) :
    A.B.grpOver ℓ (S.map (mvPolynomialFractionRing (BinaryForms.linearMulMatrix Q (-s) e))) =
        A.B.op ℓ (BinaryForms.linearMulMatrix Q (-s) e) (A.B.grpOver ℓ S) := by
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
    ClosedSubmoduleSystem.limUnderEqInfCommEq hr (A.B.hGrpOverIdentity q _).1 n.pt.2, ← NumberFieldPrimesPlaceDegData.grpOverPrimes,
        hL.hMulIdentity_2 q w w' S n hw hn]

omit [Fintype ι] in
theorem matrixIdentity_165 [DecidableEq ι] (c : ℤ) :
    intMatrixCast (𝓞 A.F) (c • (1 : Matrix ι ι ℤ)) = (c : A.idealMvPowerSeries) • (1 : Matrix ι ι A.idealMvPowerSeries) := by
  ext i j
  simp only [intMatrixCast, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

theorem sIdentity_26 {e : ℕ} {l : Matrix (Fin (e + 1)) (Fin e) A.idealMvPowerSeries}
    {r : Matrix (Fin e) (Fin (e + 1)) A.idealMvPowerSeries} {Q : ℕ}
    (hQ : 0 < Q) (hr : r * l = (Q : A.idealMvPowerSeries) ^ e • 1) (S : A.M.Sub (Fin e)) :
    (S.map (mvPolynomialFractionRing l)).map (mvPolynomialFractionRing r) = S := by
  have hu : IsUnit ((((Q : A.idealMvPowerSeries) ^ e : A.idealMvPowerSeries) : A.F)) := by
    refine Ne.isUnit ?_
    push_cast
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 hQ.ne')
  rw [SubmoduleSystem.Sub.hIdentity, ← mulIdentity_230, hr, matrixIdentity_269, SubmoduleSystem.Sub.smulMemMapSmulEq hu,
      SubmoduleSystem.Sub.matrixEqS]

theorem submoduleSystemEqBot {e : ℕ} {l : Matrix (Fin (e + 1)) (Fin e) A.idealMvPowerSeries}
    {r : Matrix (Fin e) (Fin (e + 1)) A.idealMvPowerSeries}
    {Q : ℕ} (hQ : 0 < Q) (hr : r * l = (Q : A.idealMvPowerSeries) ^ e • 1) (S : A.M.Sub (Fin e)) :
    S.map (mvPolynomialFractionRing l) ⊓ SubmoduleSystem.Sub.comap (mvPolynomialFractionRing r) (⊥ : A.M.Sub (Fin e)) = ⊥ := by
  have hu : IsUnit ((((Q : A.idealMvPowerSeries) ^ e : A.idealMvPowerSeries) : A.F)) := by
    refine Ne.isUnit ?_
    push_cast
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 hQ.ne')
  rw [← SubmoduleSystem.Sub.comapSubmoduleIdentity_2, SubmoduleSystem.Sub.comapEqV, ← mulIdentity_230, hr, matrixIdentity_269,
    SubmoduleSystem.Sub.comapSubmoduleIdentity_6 hu, SubmoduleSystem.Sub.comapIffValuation_4, inf_bot_eq, SubmoduleSystem.Sub.subEqBot_2]

theorem eNNRealIdentity_14 (hM : IsCoprimeMatrixCondition) {s : A.idealMvPowerSeries} {Q : ℕ} (hQ : 0 < Q)
    (hc : IsCoprime s (Q : A.idealMvPowerSeries)) {e : ℕ}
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
    show ((Q : A.idealMvPowerSeries) ^ e) = (((Q : ℤ) ^ e : ℤ) : A.idealMvPowerSeries) by
      push_cast; rfl, ← matrixIdentity_165, A.B.matrixInProof_101,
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
    (hx : x = 0 ∨ ∃ a < e, x = s ^ a * (Q : A.idealMvPowerSeries) ^ (e - 1 - a)) : varLocalHeight x ≤
        ((e - 1 : ℕ) : ℝ) * Real.log Q := by
  have hQ1Impl : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have key : max 1 (house (x : A.F)) ≤ (Q : ℝ) ^ (e - 1) := by
    refine max_le (one_le_pow₀ hQ1Impl) ?_
    rcases hx with rfl | ⟨a, ha, rfl⟩
    · simp [NumberField.house]
    · have e' : ((s ^ a * (Q : A.idealMvPowerSeries) ^ (e - 1 - a) : A.idealMvPowerSeries) : A.F) =
          ((Q ^ (e - 1 - a) : ℕ) : A.F) * (s : A.F) ^ a := by
        push_cast
        ring
      rw [e', house_nat_mul]
      calc ((Q ^ (e - 1 - a) : ℕ) : ℝ) * house ((s : A.F) ^ a) ≤
            (Q : ℝ) ^ (e - 1 - a) * (Q : ℝ) ^ a := by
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
  have hc0 : (0 : ℝ) ≤ ((e - 1 : ℕ) : ℝ) * Real.log Q :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hQ1Impl)
  obtain ⟨-, K⟩ := himageInProof.2 r (S.map (mvPolynomialFractionRing (BinaryForms.linearMulMatrix (Q : A.idealMvPowerSeries) (-s) e))) _ (primesInProof_6 Q)
    (SubmoduleSystem.GeneratedBy.map _ hS) hc0 fun k i => logBound_127 A hQ hs (hNormLeX k i)
  have hsum : ∑ ℓ ∈ primesInProof_6 Q, Real.log ℓ *
      (A.B.relGrpOver_4 ℓ r (S.map (mvPolynomialFractionRing (BinaryForms.linearMulMatrix (Q : A.idealMvPowerSeries) (-s) e)))).toReal =
          e * Real.log Q * FiniteMassSubmoduleSystem.rank S := by
    have ht : ∀ ℓ : Nat.Primes, Real.log ℓ *
        (A.B.relGrpOver_4 ℓ r (S.map (mvPolynomialFractionRing (BinaryForms.linearMulMatrix (Q : A.idealMvPowerSeries) (-s) e)))).toReal =
          Real.log ℓ * (padicValInt ℓ ((Q : ℤ) ^ e) : ℝ) * FiniteMassSubmoduleSystem.rank S := fun ℓ => by
      rw [eNNRealIdentity_14 A ℓ hM hQ hc hr, ENNReal.toReal_ofReal
          (mul_nonneg (Nat.cast_nonneg _) (FiniteMassSubmoduleSystem.valueNonneg_5 _)),
        mul_assoc]
    rw [Finset.sum_congr rfl fun ℓ _ => ht ℓ, ← Finset.sum_mul, primesEqLog_2 hQ]
  rw [submoduleSystemEqBot A hQ hr, sIdentity_26 A hQ hr,
      (Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.ElimConditionValuationCondition.degIdentityEquivFin A).1, Fintype.card_fin, Fintype.card_fin, hsum,
    show e + 1 + e = 2 * e + 1 by omega] at K
  unfold degLog logFinrank_10
  rw [mulIdentitySubmoduleSystemEq_2 A hM himageInProof.1 hn hc]
  have hlg := cardBound_204 A S
  rw [Fintype.card_fin] at hlg
  have hValueNonneg_53 := FiniteMassSubmoduleSystem.valueNonneg_5 S
  have hσ : 0 ≤ logFinrank_6 A.F := by unfold logFinrank_6; positivity
  have differentiableOnEqExp := Real.log_nonneg hQ1Impl
  have hmid : FiniteMassSubmoduleSystem.rank S * Real.log Q ≤ e * Real.log Q * FiniteMassSubmoduleSystem.rank S - FiniteMassSubmoduleSystem.rank S *
      (((e - 1 : ℕ) : ℝ) * Real.log Q) := by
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

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

private theorem matrixIdentity_324 {R : Type} [CommRing R] {ι : Type} [Fintype ι] (c : R)
    (t : Matrix Unit ι R) :
    (Matrix.of fun _ _ : Unit => c) * t = c • t := by
  ext x i
  simp [Matrix.mul_apply]

private theorem matrixIdentity_387 {R : Type} [CommRing R] (c d : R) :
    (Matrix.of fun _ _ : Unit => c * d) = (Matrix.of fun _ _ : Unit => c) * Matrix.of fun _ _ :
        Unit => d := by
  ext x y
  simp [Matrix.mul_apply]

private theorem supportMonomialEqMatrix {R : Type} [CommRing R] (u w : R) (e : ℕ) :
    BinaryForms.monomialRow (u, w) e = ∑ i : Fin e, (u ^ (i : ℕ) * w ^ (e - 1 - i)) • BinaryForms.coordImpl R e i := by
  ext x c
  simp [BinaryForms.monomialRow, BinaryForms.coordImpl, Matrix.sum_apply, Fin.val_inj]

private theorem supportMonomialBound_2 {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {e : ℕ}
    (V : Fin e → M.Sub Unit) (i : Fin e) :
    (BinaryForms.piSubspace V).map (BinaryForms.coordImpl K e i) ≤ V i := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' := (BinaryForms.iffEquivIdentity V x).1 hx i
  convert hx' using 1
  funext k
  simp [arithmeticActionEqSum, BinaryForms.coordImpl, Fin.val_inj]

variable (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes)

private theorem opSupSupEqRightLe {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.idealMvPowerSeries)
    {S S' : (A.natDegreeNeEval_2 ℓ).T.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left

private theorem grpOverBound_7 {ι : Type} [Fintype ι] (t : Matrix Unit ι A.idealMvPowerSeries) (S : A.M.Sub ι) :
    A.B.op ℓ t (A.B.grpOver ℓ S) ≤ (A.natDegreeNeEval_2 ℓ).T.o := by
  refine (A.B.matrixSub_2 ℓ t S).trans ?_
  rw [← (A.natDegreeNeEval_2 ℓ).subIdentity_2, ← A.B.hGrpOverIdentity_2]
  exact (A.B.grpOver ℓ).mono le_top

private theorem matrixLeV (c : A.idealMvPowerSeries) (V : A.M.Sub Unit) :
    V.map (mvPolynomialFractionRing (Matrix.of fun _ _ : Unit => c)) ≤ V := by
  rintro _ ⟨x, hx, rfl⟩
  have e : arithmeticAction A.M.W (mvPolynomialFractionRing (Matrix.of fun _ _ : Unit => c)) x = (c : A.F) • x := by
    funext k
    simp [arithmeticActionEqSum]
  rw [e]
  exact V.1.smul_mem _ hx

private theorem matrixLeGrpOver (c : A.idealMvPowerSeries) (V : A.M.Sub Unit) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.grpOver ℓ V) ≤ A.B.grpOver ℓ V :=
  (A.B.matrixSub_2 ℓ _ _).trans ((A.B.grpOver ℓ).mono (matrixLeV A _ _))

private theorem matrixEqGrpOver_2 {m : ℕ} (hm : ¬ (ℓ : ℕ) ∣ m) (V : A.M.Sub Unit) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => (m : A.idealMvPowerSeries)) (A.B.grpOver ℓ V) = A.B.grpOver ℓ V := by
  have hm0 : (m : ℤ) ≠ 0 := by
    rintro h
    exact hm (by simp [Int.natCast_eq_zero.1 h])
  have hc : (Matrix.of fun _ _ : Unit => (m : A.idealMvPowerSeries)) =
      intMatrixCast A.idealMvPowerSeries ((m : ℤ) • (1 : Matrix Unit Unit ℤ)) := by
    ext x y
    simp only [intMatrixCast, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one, Matrix.of_apply]
    push_cast
    rfl
  have hvImpl : padicValInt ℓ (m : ℤ) = 0 := by
    rw [padicValInt.of_nat]
    exact padicValNat.eq_zero_of_not_dvd hm
  rw [hc, A.B.matrixInProof_101, A.B.normLeN ℓ _ (A.B.hGrpOverIdentity ℓ V).1.1 _ hm0, hvImpl, Nat.cast_zero,
    ClosedSubmoduleSystem.sIdentity (A.B.hGrpOverIdentity ℓ V).1.1]

private theorem matrixIdentity_822 (c d : A.idealMvPowerSeries) {m : ℕ} (hm : ¬ (ℓ : ℕ) ∣ m)
    (h : (m : A.idealMvPowerSeries) * c = d)
    (V : A.M.Sub Unit) : A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.grpOver ℓ V) =
      A.B.op ℓ (Matrix.of fun _ _ : Unit => d) (A.B.grpOver ℓ V) :=
  calc A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.grpOver ℓ V)
      = A.B.op ℓ (Matrix.of fun _ _ : Unit => c)
          (A.B.op ℓ (Matrix.of fun _ _ : Unit => (m : A.idealMvPowerSeries)) (A.B.grpOver ℓ V)) := by
            rw [matrixEqGrpOver_2 A ℓ hm V]
    _ = A.B.op ℓ ((Matrix.of fun _ _ : Unit => c) * Matrix.of fun _ _ : Unit => (m : A.idealMvPowerSeries))
        (A.B.grpOver ℓ V) :=
        (A.B.op_mul ℓ _ _ _).symm
    _ = A.B.op ℓ (Matrix.of fun _ _ : Unit => d) (A.B.grpOver ℓ V) := by
      rw [← matrixIdentity_387, mul_comm, h]

theorem subStep : PrimesStepCondition_2 := by
  intro A k R H N z C ℓ s a Q e v hdvd
  obtain ⟨m, hm, b, hb⟩ := hdvd
  set u : A.idealMvPowerSeries := s - N v * Q with hu
  set Z : ℕ → A.M.Sub Unit := fun i => (z v).step ((R : ℝ) - i) with hZImpl
  set g : Matrix (Fin 2) (Fin 2) A.idealMvPowerSeries := !![1, (N v : A.idealMvPowerSeries); 0, 1] with hg
  set subringMvPolynomial_2 : Fin e → Matrix Unit (Fin e) A.idealMvPowerSeries := fun i => BinaryForms.coordImpl A.idealMvPowerSeries e i * BinaryForms.symPowMatrix g e with hCf
  have hG : C.E.sections e ≤ (BinaryForms.piSubspace fun j : Fin e => Z j).map
      (BinaryForms.symPowMatrix (intMatrixCast A.F (PrimesMassTheory.existsIdealMvPolynomial (N v))) e) := by
    have h0 : C.E.sections e ≤ (BinaryForms.piSubspace fun j : Fin e => (C.E.z v).step (C.E.R v - j)).map
        (BinaryForms.symPowMatrix (C.E.g v) e) :=
      iInf_le (fun w => (BinaryForms.piSubspace fun j : Fin e => (C.E.z w).step (C.E.R w - j)).map
          (BinaryForms.symPowMatrix (C.E.g w) e)) v
    rwa [C.E.cast v, C.existsIsUnitFactorial v, C.lab v, C.range v] at h0
  have coef : ∀ i, A.B.op ℓ (subringMvPolynomial_2 i) (A.B.grpOver ℓ (C.E.sections e)) ≤ A.B.grpOver ℓ (Z i) := by
    intro i
    refine (A.B.matrixSub_2 ℓ _ _).trans ((A.B.grpOver ℓ).mono ((SubmoduleSystem.Sub.monoIdentity _ hG).trans ?_))
    have hgn : intMatrixCast A.F (PrimesMassTheory.existsIdealMvPolynomial (N v)) * g.map (algebraMap A.idealMvPowerSeries A.F) = 1 := by
      ext x y
      fin_cases x <;> fin_cases y <;> simp [g, intMatrixCast, PrimesMassTheory.existsIdealMvPolynomial, Matrix.mul_apply,
          Fin.sum_univ_two]
    have hc : (BinaryForms.coordImpl A.idealMvPowerSeries e i).map (algebraMap A.idealMvPowerSeries A.F) = BinaryForms.coordImpl A.F e i := by
      ext x c
      simp [BinaryForms.coordImpl, apply_ite (algebraMap A.idealMvPowerSeries A.F)]
    have ht : mvPolynomialFractionRing (subringMvPolynomial_2 i) * BinaryForms.symPowMatrix (intMatrixCast A.F (PrimesMassTheory.existsIdealMvPolynomial (N v))) e =
        BinaryForms.coordImpl A.F e i := by
      rw [mvPolynomialFractionRing, Matrix.map_mul, hc, BinaryForms.matrixIdentity_35, Matrix.mul_assoc, ← BinaryForms.matrixIdentity_16, hgn,
          BinaryForms.matrixEqOne_3,
        Matrix.mul_one]
    rw [SubmoduleSystem.Sub.hIdentity, ht]
    exact supportMonomialBound_2 _ i
  have logHeightLeFinrank : BinaryForms.monomialRow (s, (Q : A.idealMvPowerSeries)) e =
      ∑ i : Fin e, (Matrix.of fun _ _ : Unit => u ^ (i : ℕ) * (Q : A.idealMvPowerSeries) ^ (e - 1 - i)) * subringMvPolynomial_2 i := by
    have h1 : BinaryForms.symPowMatrix !![1, -(N v : A.idealMvPowerSeries); 0, 1] e * BinaryForms.symPowMatrix g e = 1 := by
      rw [← BinaryForms.matrixIdentity_16]
      have : g * !![1, -(N v : A.idealMvPowerSeries); 0, 1] = 1 := by
        ext x y
        fin_cases x <;> fin_cases y <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
      rw [this, BinaryForms.matrixEqOne_3]
    calc BinaryForms.monomialRow (s, (Q : A.idealMvPowerSeries)) e
        = BinaryForms.monomialRow (s, (Q : A.idealMvPowerSeries)) e * BinaryForms.symPowMatrix !![1, -(N v : A.idealMvPowerSeries); 0, 1] e * BinaryForms.symPowMatrix g e := by
          rw [Matrix.mul_assoc, h1, Matrix.mul_one]
      _ = BinaryForms.monomialRow (u, (Q : A.idealMvPowerSeries)) e * BinaryForms.symPowMatrix g e := by
          rw [BinaryForms.matrixIdentity_38]
          congr 3 <;> simp [hu, sub_eq_add_neg]
      _ = _ := by
          rw [supportMonomialEqMatrix, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.smul_mul, matrixIdentity_324]
  have hm' : ∀ i : ℕ, ¬ (ℓ : ℕ) ∣ m ^ i := fun i h => hm (ℓ.2.dvd_of_dvd_pow h)
  have hcmImpl : ∀ i : ℕ, ((m ^ i : ℕ) : A.idealMvPowerSeries) * (u ^ i * (Q : A.idealMvPowerSeries) ^ (e - 1 - i)) =
      a ^ i * (b ^ i * (Q : A.idealMvPowerSeries) ^ (e - 1 - i)) := by
    intro i
    rw [Nat.cast_pow, ← mul_assoc, ← mul_pow, hb, mul_pow, mul_assoc]
  rw [logHeightLeFinrank]
  refine Finset.sum_induction _ (fun t => A.B.op ℓ t (A.B.grpOver ℓ (C.E.sections e)) ≤ _)
    (fun t t' ht ht' => (A.B.op_add ℓ t t' _).trans (sup_le ht ht')) ?_ fun i _ => ?_
  · rw [← Matrix.mul_zero (M := (Matrix.of fun _ _ : Unit => a ^ (2 * R) : Matrix Unit Unit A.idealMvPowerSeries))
        (o := Fin e),
      A.B.op_mul]
    exact le_sup_of_le_right (opSupSupEqRightLe A ℓ _ (grpOverBound_7 A ℓ _ _))
  rw [A.B.op_mul]
  refine (opSupSupEqRightLe A ℓ _ (coef i)).trans ?_
  rw [matrixIdentity_822 A ℓ _ _ (hm' i) (hcmImpl i)]
  rcases lt_or_ge (i : ℕ) (2 * R) with hi | hi
  · rw [matrixIdentity_387, A.B.op_mul]
    refine le_sup_of_le_left ((opSupSupEqRightLe A ℓ _ (matrixLeGrpOver A ℓ _ _)).trans ?_)
    exact Finset.le_sup (f := fun j => A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ j)
        (A.B.grpOver ℓ (Z j)))
      (Finset.mem_range.2 hi)
  · obtain ⟨c, hc⟩ : a ^ (2 * R) ∣ a ^ (i : ℕ) * (b ^ (i : ℕ) * (Q : A.idealMvPowerSeries) ^ (e - 1 - i)) :=
      (pow_dvd_pow a hi).mul_right _
    rw [hc, matrixIdentity_387, A.B.op_mul]
    exact le_sup_of_le_right (opSupSupEqRightLe A ℓ _ (grpOverBound_7 A ℓ _ _))

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

end
