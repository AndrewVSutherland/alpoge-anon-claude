module
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.PowLeAdd
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.TruncTerm

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace RedDisjointEmptyLeftTheory
open ArithmeticGaussianGeometry BinaryForms SubmoduleSystem.Sub

theorem logBound_9 {e R H m : ℕ} (he : e ≤ 3 * m) (hR : R ≤ m) (hm : 1 ≤ m) (hH : 1 ≤ H) :
    powLeAdd e (2 * R) ((2 * H) ^ (e - 1)) ≤ 90 * m ^ 2 * Real.log (2 * H * m) := by
  unfold powLeAdd lamBinEntropy
  rw [Real.log_pow]
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hHImpl : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have isLtInProof_6 : (R : ℝ) ≤ m := by exact_mod_cast hR
  have heImpl : ((e - 1 : ℕ) : ℝ) ≤ 3 * m := by exact_mod_cast (show e - 1 ≤ 3 * m by omega)
  set n := e + 2 * (2 * R)
  have hn : (n : ℝ) ≤ 7 * m := by exact_mod_cast (show n ≤ 7 * m by omega)
  set L := Real.log (2 * H * m)
  have h0 : 0 ≤ Real.log (2 * (H : ℝ)) := Real.log_nonneg (by linarith)
  have hLogEqLogLeLog_2 : Real.log (2 * (H : ℝ)) ≤ L := Real.log_le_log (by linarith) (by nlinarith)
  have h4 : Real.log (2 * n) ≤ 4 * L := by
    rw [show 4 * L = Real.log ((2 * H * m) ^ 4) by rw [Real.log_pow]; norm_num; rfl]
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, Nat.cast_zero, mul_zero, Real.log_zero]; exact Real.log_nonneg
        (one_le_pow₀ (by nlinarith))
    apply Real.log_le_log (by positivity)
    nlinarith [le_self_pow₀ hm' (show 4 ≠ 0 by norm_num),
      pow_le_pow_left₀ (by positivity) (show 2 * (m : ℝ) ≤ 2 * H * m by nlinarith) 4]
  have h1 := mul_le_mul (by linarith : 2 * (R : ℝ) ≤ 2 * m) (mul_le_mul heImpl hLogEqLogLeLog_2 h0 (by positivity))
    (by positivity) (by positivity)
  have h3 := (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg n)).trans
    (mul_le_mul_of_nonneg_right hn (by linarith : 0 ≤ 4 * L))
  have h5 : (m : ℝ) * L ≤ m ^ 2 * L := mul_le_mul_of_nonneg_right (by nlinarith) (h0.trans hLogEqLogLeLog_2)
  push_cast at h1 ⊢
  nlinarith

variable {A : ArithmeticGaussianGeometry} {k : ℕ} (E : SupportMonomialDataMatrixDegData A k)

abbrev numMemSpan (e : ℕ) : A.M.Sub (Fin e ⊕ TruncCarrier E.R) := directSumSubspace ⊤ (lam E.z E.R)
abbrev generalTypeAdjoin (e : ℕ) : Matrix (TruncCarrier E.R) (Fin e ⊕ TruncCarrier E.R) ℤ := evalDistinctElim (co E.existsIsUnitFactorial E.R e)

theorem lamIdentity_21 (e : ℕ) : E.sections e = (lam E.z E.R).comap (intMatrixCast ℚ (co E.existsIsUnitFactorial E.R e)) :=
    lamIdentity_7 E.toData E.cast E.one e

theorem redIdentity_17 {P : Nat.Primes} {E' : Data (A.res P).M k} (h : E.ResCondition P E') (e : ℕ) :
    E'.sections e = (A.red P (lam E.z E.R)).comap (intMatrixCast _ (co E.existsIsUnitFactorial E.R e)) := by
  obtain ⟨hg, hz, hR⟩ := h
  rw [lamIdentity_7 E' hg E.one e, redEqLam, show E'.z = _ from funext hz, hR]

theorem resBound {P : Nat.Primes} {E' : Data (A.res P).M k} (h : E.ResCondition P E') (e : ℕ) :
    A.red P (E.sections e) ≤ E'.sections e := by
  have key := redBound P (co E.existsIsUnitFactorial E.R e) ⊤ (lam E.z E.R)
  rw [top_inf_eq, ← lamIdentity_21] at key
  exact (redIdentity_17 E h e).symm ▸ key.trans inf_le_right

variable (d : ArakelovDegree A)

include d in
theorem subBound_10 {P : Nat.Primes} {E' : Data (A.res P).M k} (h : E.ResCondition P E') (e : ℕ) :
    FiniteMassSubmoduleSystem.rank (E'.sections e) - FiniteMassSubmoduleSystem.rank (E.sections e) ≤ A.localImageDefect P (generalTypeAdjoin E e) (numMemSpan E e) := by
  rw [redIdentity_17 E h, lamIdentity_21]
  exact resRed_4 _ d (lamInProof_20 E) P

theorem evalDistinctBound (ν : CharZeroInjectiveCondition A) {e m : ℕ} (hR : 1 ≤ E.sumR) (he : e ≤ 3 * m) (hm : E.sumR ≤ m)
    (s : Finset Nat.Primes) (hs : Disjoint s ν.supp) :
    ∑ v, -d.suppLog ν (E.z v) - d.degSupp ν (rationalImage (generalTypeAdjoin E e) (numMemSpan E e)) + ∑ ℓ ∈ s, Real.log ℓ * A.localImageDefect ℓ
        (generalTypeAdjoin E e) (numMemSpan E e) -
      90 * m ^ 2 * Real.log (2 * E.H * m) ≤ d.degSupp ν (E.sections e) := by
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast oneBound_4 E hR
  have key := evalDistinctLeComapSubmodule (co E.existsIsUnitFactorial E.R e) d ν (lamInProof_20 E)
    (one_le_pow₀ (by linarith : (1 : ℝ) ≤ 2 * E.H)) (adjAdjugate E e) s hs
  rw [lamEqSum, ← lamIdentity_21, Fintype.card_fin, cardEqSum_2] at key
  have := logBound_9 (R := ∑ v, E.R v) (H := E.H) he hm (hR.trans hm) (by exact_mod_cast hH)
  dsimp only [generalTypeAdjoin, numMemSpan]
  linarith

theorem logBound_59 (ν : CharZeroInjectiveCondition A) {e : ℕ} (he : 2 * E.sumR ≤ e) :
    ∑ v, -d.suppLog ν (E.z v) - 90 * e ^ 2 * Real.log (2 * E.H * e) ≤ d.degSupp ν (E.sections e) := by
  rcases Nat.eq_zero_or_pos E.sumR with h0 | hR
  ·
    have hlam : lam E.z E.R = ⊤ := by
      have : IsEmpty (TruncCarrier E.R) := ⟨fun ⟨v, j⟩ => by
        have := j.isLt; have := Finset.sum_eq_zero_iff.mp h0 v (Finset.mem_univ v); omega⟩
      exact (congrArg BinaryForms.piSubspace (funext isEmptyElim : _ = fun _ => ⊤)).trans BinaryForms.subEqTop
    have hs := lamEqSum E d ν
    rw [hlam, d.subEqZero_11] at hs
    rw [lamIdentity_21, hlam, SubmoduleSystem.Sub.subEqTop_2, d.subEqZero_11, ← hs]
    have := Real.log_natCast_nonneg (2 * E.H * e)
    push_cast at this
    nlinarith [sq_nonneg (e : ℝ)]
  have himgImpl : rationalImage (generalTypeAdjoin E e) (numMemSpan E e) = ⊤ := by
    change SubmoduleSystem.Sub.map (intMatrixCast ℚ (evalDistinctElim _)) _ = ⊤
    rw [oneApplyEq]
    exact subEqTop_14 _ _ (subEqTop_12 E.toData E.cast E.one he)
  have key := evalDistinctBound E d ν (e := e) (m := e) hR
      (by omega) (by omega) ∅ (Finset.disjoint_empty_left _)
  rw [himgImpl, d.subEqZero_11, Finset.sum_empty] at key
  linarith

theorem logLeDeg (hR : 1 ≤ E.sumR) {e : ℕ} (he : e ≤ 2 * E.sumR + 1) (s : Finset Nat.Primes) :
    ∑ v, -d.D (E.z v) + ∑ P ∈ s, A.localImageDefect P (generalTypeAdjoin E e) (numMemSpan E e) * Real.log P -
      90 * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR) ≤ d.deg (E.sections e) := by
  have key := evalDistinctBound E d (CharZeroInjectiveCondition.triv A) (e := e) (m := E.sumR) hR (by omega) le_rfl s
    (Finset.disjoint_empty_right s)
  simp only [d.trivEqDeg, d.trivIdentity, mul_comm (Real.log _) (A.localImageDefect _ _ _)] at key
  have himgImpl : d.deg (rationalImage (generalTypeAdjoin E e) (numMemSpan E e)) ≤ 0 :=
    d.nonpos _ (subInProof_16 _ (submoduleSystemDirectSumSubmodules subInProof_24 (lamInProof_20 E)))
  linarith

end RedDisjointEmptyLeftTheory
end ArithmeticProofFramework
