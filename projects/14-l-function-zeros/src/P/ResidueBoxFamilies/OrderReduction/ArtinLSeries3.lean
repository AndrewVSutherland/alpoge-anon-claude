module

public import P.ResidueBoxFamilies.OrderReduction.BoxValCastOfLt
import P.ResidueBoxFamilies.OrderReduction.MeasureRealMonoLe
import P.ResidueBoxFamilies.OrderReduction.CardBound
import P.ResidueBoxFamilies.OrderReduction.CardIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.InjectiveElimCondition

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

variable {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
  (e : InjectiveElimCondition Pl rInProof_4 σ)

section NullCondition

variable {q : σ → ℕ} [∀ α, NeZero (q α)]

theorem posOfNeZeroNeZeroEq_2 {v : ℤ} (hvImpl : 0 ≤ v) (X : Box q) (π : Pl) (h : v * q (e.lo π) ≤ q (e.up π)) :
    e.pairIndicatorIdentity v X π = 0 ∨ e.pairIndicatorIdentity v X π = 1 := by
  have hU : (0 : ℤ) < q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have h1 : ((X (e.up π)).val : ℤ) < q (e.up π) := by exact_mod_cast ZMod.val_lt _
  have h2 : ((X (e.lo π)).val : ℤ) < q (e.lo π) := by exact_mod_cast ZMod.val_lt _
  have h3 : v * ((X (e.lo π)).val : ℤ) ≤ q (e.up π) := le_trans (mul_le_mul_of_nonneg_left h2.le hvImpl) h
  have hn0Impl : 0 ≤ ((X (e.up π)).val : ℤ) + v * ((X (e.lo π)).val : ℤ) :=
    add_nonneg (by positivity) (mul_nonneg hvImpl (by positivity))
  have hd0Impl := Int.ediv_nonneg hn0Impl hU.le
  have hd2Impl : (((X (e.up π)).val : ℤ) + v * ((X (e.lo π)).val : ℤ)) / (q (e.up π) : ℤ) < 2 :=
    Int.ediv_lt_of_lt_mul hU (by linarith)
  unfold pairIndicatorIdentity
  omega

theorem boxIdentity_14 {v : ℤ} (hvImpl : 0 ≤ v) (X : Box q) (π : Pl) (h : v * q (e.lo π) ≤ q (e.up π)) :
    ((e.boxInProof_7 v X π : ℕ) : ℤ) = e.pairIndicatorIdentity v X π := by
  rcases e.posOfNeZeroNeZeroEq_2 hvImpl X π h with h' | h' <;> simp [boxInProof_7, h']

theorem bijectiveInProof_2 {a : ℕ} [∀ α, NeZero (e.matrixInProof_10 a q α)] (ha : e.SignIdentityWittVectorCondition a q) (wi : ℤ) :
    Function.Bijective (e.ex (q := q) a wi) :=
  (Fintype.bijective_iff_injective_and_card _).2
    ⟨AddModMulAddDivTheory.injectiveInProof_83 e ha wi, AddModMulAddDivTheory.cardIdentity_115 e ha⟩

private theorem matrixEqMul_19 (a : ℕ) (π : Pl) : e.matrixInProof_10 a q (e.up π) = a * q (e.up π) := by
  simp [matrixInProof_10, InjectiveElimCondition.up]

private theorem matrixIdentity_190 (a : ℕ) (π : Pl) : e.matrixInProof_10 a q (e.lo π) = q (e.lo π) / a := by
  simp [matrixInProof_10, InjectiveElimCondition.lo]

private theorem expIdentity_8 (a : ℕ) (wi : ℤ) (X' : Box (e.matrixInProof_10 a q)) (π : Pl) :
    e.ex a wi X' (e.up π) = ((e.boxInProof_8 a wi X' π : ℤ) : ZMod (q (e.up π))) := by
  simp [ex, InjectiveElimCondition.up]

private theorem mulEqComap (a : ℕ) (wi : ℤ) (X' : Box (e.matrixInProof_10 a q)) (π : Pl) :
    e.ex a wi X' (e.lo π) = ((e.boxInProof_2 a X' π : ℕ) : ZMod (q (e.lo π))) := by
  simp [ex, InjectiveElimCondition.lo]

private theorem zModValLtLt {a : ℕ} [∀ α, NeZero (e.matrixInProof_10 a q α)] (ha : e.SignIdentityWittVectorCondition a q) (X' : Box (e.matrixInProof_10 a q)) (π : Pl) :
    e.boxInProof_2 a X' π < q (e.lo π) := by
  have h1Impl : (X' (e.lo π)).val < q (e.lo π) / a := lt_of_lt_of_eq (ZMod.val_lt _) (e.matrixIdentity_190 a π)
  unfold boxInProof_2
  have h2 : (X' (e.up π)).val % a < a := Nat.mod_lt _ (by have := ha.1; omega)
  have h3 : a * ((X' (e.lo π)).val + 1) ≤ a * (q (e.lo π) / a) := Nat.mul_le_mul_left _ h1Impl
  have h4 : a * (q (e.lo π) / a) ≤ q (e.lo π) := Nat.mul_div_le _ _
  rw [Nat.mul_add, mul_one] at h3
  omega

private theorem ltOfLtOfEqZModLt {a : ℕ} [∀ α, NeZero (e.matrixInProof_10 a q α)] {wi : ℤ} (hw : 0 ≤ wi) (X' : Box (e.matrixInProof_10 a q))
    (π : Pl) : e.boxInProof_8 a wi X' π < q (e.up π) := by
  have hL : (X' (e.up π)).val < a * q (e.up π) := lt_of_lt_of_eq (ZMod.val_lt _) (e.matrixEqMul_19 a π)
  have lamInProof_78 : (X' (e.up π)).val / a < q (e.up π) := Nat.div_lt_of_lt_mul hL
  have hToNNRealIdentity_10 : (((X' (e.up π)).val / a : ℕ) : ℤ) < q (e.up π) := by exact_mod_cast lamInProof_78
  have h0 : (0 : ℤ) ≤ wi * (e.boxInProof_2 a X' π : ℤ) := mul_nonneg hw (by positivity)
  unfold boxInProof_8
  have : (0 : ℤ) ≤ ((X' (e.lo π)).val : ℤ) := by positivity
  linarith

private theorem posOfNeZeroNeZeroEq_3 {a : ℕ} [∀ α, NeZero (e.matrixInProof_10 a q α)] (ha : e.SignIdentityWittVectorCondition a q) (wi : ℤ) (X' : Box (e.matrixInProof_10 a q))
    (π : Pl) : e.boxInProof_9 a wi X' π = -(e.boxInProof_8 a wi X' π / q (e.up π)) := by
  have hU : (0 : ℤ) < q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have ha1Impl : (0 : ℤ) < a := by exact_mod_cast ha.1
  have hlo : ((e.ex a wi X' (e.lo π)).val : ℤ) = e.boxInProof_2 a X' π := by
    rw [e.mulEqComap, ZMod.val_natCast_of_lt (e.zModValLtLt ha X' π)]
  have hupImpl : ((e.ex a wi X' (e.up π)).val : ℤ) = e.boxInProof_8 a wi X' π % q (e.up π) := by
    rw [e.expIdentity_8, ZMod.val_intCast]
  have hL : ((X' (e.up π)).val : ℤ) =
      a * (((X' (e.up π)).val / a : ℕ) : ℤ) + (((X' (e.up π)).val % a : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod _ _).symm
  unfold boxInProof_9
  rw [hlo, hupImpl]
  have hnum : (a : ℤ) * (e.boxInProof_8 a wi X' π % q (e.up π) + wi * e.boxInProof_2 a X' π) + e.boxInProof_2 a X' π -
      ((X' (e.up π)).val : ℤ) = ((a : ℤ) * q (e.up π)) * (-(e.boxInProof_8 a wi X' π / q (e.up π))) := by
    rw [Int.emod_def, hL]
    simp only [boxInProof_8, boxInProof_2]
    push_cast
    ring
  rw [hnum, Int.mul_ediv_cancel_left _ (mul_pos ha1Impl hU).ne']

theorem valueNonneg_395 {a : ℕ} [∀ α, NeZero (e.matrixInProof_10 a q α)] (ha : e.SignIdentityWittVectorCondition a q) {wi : ℤ} (hw : 0 ≤ wi)
    (X' : Box (e.matrixInProof_10 a q)) (π : Pl) (hwq : wi * q (e.lo π) ≤ q (e.up π)) (hq : q (e.lo π) ≤ q (e.up π)) :
    0 ≤ e.boxInProof_9 a wi X' π ∧ e.boxInProof_9 a wi X' π ≤ 2 := by
  rw [e.posOfNeZeroNeZeroEq_3 ha wi X' π]
  have hU : (0 : ℤ) < q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hy1 := e.ltOfLtOfEqZModLt hw X' π
  have hx : (X' (e.lo π)).val < q (e.lo π) :=
    lt_of_lt_of_le (lt_of_lt_of_eq (ZMod.val_lt _) (e.matrixIdentity_190 a π)) (Nat.div_le_self _ _)
  have hlowImpl := e.zModValLtLt ha X' π
  have hx' : ((X' (e.lo π)).val : ℤ) < q (e.up π) := by
    have h0 := lt_of_lt_of_le hx hq
    exact_mod_cast h0
  have hwl : wi * (e.boxInProof_2 a X' π : ℤ) ≤ q (e.up π) :=
    le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hlowImpl.le) hw) hwq
  have hy2 : -(2 * (q (e.up π) : ℤ)) < e.boxInProof_8 a wi X' π := by
    unfold boxInProof_8
    have : (0 : ℤ) ≤ (((X' (e.up π)).val / a : ℕ) : ℤ) := by positivity
    linarith
  set y := e.boxInProof_8 a wi X' π
  have hr0 : 0 ≤ y % (q (e.up π) : ℤ) := Int.emod_nonneg _ hU.ne'
  have hr1 : y % (q (e.up π) : ℤ) < q (e.up π) := Int.emod_lt_of_pos _ hU
  rw [Int.emod_def] at hr0 hr1
  set d := y / (q (e.up π) : ℤ)
  constructor
  · by_contra h
    have h1 : 1 ≤ d := by omega
    nlinarith
  · by_contra h
    have h1 : d ≤ -3 := by omega
    nlinarith

theorem valueNonnegEq {a : ℕ} [∀ α, NeZero (e.matrixInProof_10 a q α)] (ha : e.SignIdentityWittVectorCondition a q) {wi : ℤ} (hw : 0 ≤ wi)
    (X' : Box (e.matrixInProof_10 a q)) (π : Pl) (hwq : wi * q (e.lo π) ≤ q (e.up π)) (hq : q (e.lo π) ≤ q (e.up π)) :
    ((e.boxInProof_6 a wi X' π : ℕ) : ℤ) = e.boxInProof_9 a wi X' π := by
  have h := e.valueNonneg_395 ha hw X' π hwq hq
  have : e.boxInProof_9 a wi X' π = 0 ∨ e.boxInProof_9 a wi X' π = 1 ∨ e.boxInProof_9 a wi X' π = 2 := by omega
  rcases this with h' | h' | h' <;> simp [boxInProof_6, h']

private theorem propextSubmoduleEq {A B : MixedSampleSpace → Prop} (h : ∀ o, A o ↔ B o) : eventProbability A = eventProbability B := by
  rw [show A = B from funext fun o => propext (h o)]

theorem posOfNeZeroNeZeroLe_2 {v : ℤ} {Hn J : ℝ} (hvImpl : 0 ≤ v) (hvH : (v : ℝ) ≤ Hn) (hJImpl : 1 ≤ J) (X : MixedSampleSpace → Box q)
    (hX : IsUniformLocal X) (π : Pl) (hq : Hn * J * q (e.lo π) ≤ q (e.up π)) :
    eventProbability (fun o => e.pairIndicatorIdentity v (X o) π ≠ 0) ≤ 2 / J := by
  have hNeInProof : e.up π ≠ e.lo π := by simp [InjectiveElimCondition.up, InjectiveElimCondition.lo]
  have hU : (0 : ℤ) < q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have submoduleZMod_125 : ((v.toNat : ℕ) : ℤ) = v := Int.toNat_of_nonneg hvImpl
  have hiff : ∀ o, e.pairIndicatorIdentity v (X o) π ≠ 0 ↔ q (e.up π) ≤ (X o (e.up π)).val + v.toNat * (X o (e.lo π)).val := by
    intro o
    have hnum : ((X o (e.up π)).val : ℤ) + v * ((X o (e.lo π)).val : ℤ) =
        (((X o (e.up π)).val + v.toNat * (X o (e.lo π)).val : ℕ) : ℤ) := by push_cast; rw [submoduleZMod_125]
    unfold pairIndicatorIdentity
    rw [hnum]
    constructor
    · intro hne0
      by_contra hlt
      rw [not_le] at hlt
      exact hne0 (Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast hlt))
    · intro hgeImpl h0
      have h1 := Int.ediv_le_ediv hU (show ((q (e.up π) : ℕ) : ℤ) ≤
        (((X o (e.up π)).val + v.toNat * (X o (e.lo π)).val : ℕ) : ℤ) by exact_mod_cast hgeImpl)
      rw [Int.ediv_self hU.ne', h0] at h1
      omega
  have hcg : (fun o => e.pairIndicatorIdentity v (X o) π ≠ 0) =
      (fun o => q (e.up π) ≤ (X o (e.up π)).val + v.toNat * (X o (e.lo π)).val) :=
    funext fun o => propext (hiff o)
  rw [hcg]
  refine (DecidableRelCoeIcoTheory.addBound_433 (fun o => X o (e.up π)) (fun o => X o (e.lo π))
    (DecidableRelCoeIcoTheory.evalAddMonoidHomZModGt_3 X hX hNeInProof) (fun b => v.toNat * b.val) (G := v.toNat * q (e.lo π))
    (fun b => Nat.mul_le_mul_left _ (ZMod.val_lt b).le)).trans ?_
  have hVrEqExp : ((v.toNat : ℕ) : ℝ) = (v : ℝ) := by exact_mod_cast submoduleZMod_125
  have hJ0Impl : (0 : ℝ) < J := by linarith
  have hU' : (0 : ℝ) < q (e.up π) := by exact_mod_cast hU
  rw [div_le_div_iff₀ hU' hJ0Impl]
  push_cast
  rw [hVrEqExp]
  have hlo : (0 : ℝ) ≤ q (e.lo π) := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right hvH (mul_nonneg hlo hJ0Impl.le)]

theorem posOfNeZeroNeZeroLe {a : ℕ} [∀ α, NeZero (e.matrixInProof_10 a q α)] (ha : e.SignIdentityWittVectorCondition a q) (ha2Impl : a ≤ 2) {wi : ℤ}
    {Hn J : ℝ} (hw : 0 ≤ wi) (hwH : (wi : ℝ) ≤ Hn) (expInProof_149 : 1 ≤ Hn) (hJImpl : 1 ≤ J) (X' : MixedSampleSpace → Box (e.matrixInProof_10 a q))
    (hX : IsUniformLocal X') (π : Pl) (hq : Hn * J * q (e.lo π) ≤ q (e.up π)) :
    eventProbability (fun o => e.boxInProof_9 a wi (X' o) π ≠ 0) ≤ 2 / J := by
  have hNeInProof : e.up π ≠ e.lo π := by simp [InjectiveElimCondition.up, InjectiveElimCondition.lo]
  have hU : (0 : ℤ) < q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have ha0 : 0 < a := ha.1
  have hwn : ((wi.toNat : ℕ) : ℤ) = wi := Int.toNat_of_nonneg hw
  set w' := wi.toNat
  have hP : ∀ o, e.boxInProof_9 a wi (X' o) π ≠ 0 →
      (X' o (e.up π)).val < ((X' o (e.lo π)).val + w' * (a * (X' o (e.lo π)).val + a)) * a := by
    intro o h
    rw [e.posOfNeZeroNeZeroEq_3 ha wi (X' o) π] at h
    have hy1 := e.ltOfLtOfEqZModLt hw (X' o) π
    have hneg : e.boxInProof_8 a wi (X' o) π < 0 := by
      by_contra hgeImpl
      rw [not_lt] at hgeImpl
      exact h (by rw [Int.ediv_eq_zero_of_lt hgeImpl hy1, neg_zero])
    have hlowImpl : e.boxInProof_2 a (X' o) π ≤ a * (X' o (e.lo π)).val + a := by
      unfold boxInProof_2
      have := Nat.mod_lt (X' o (e.up π)).val ha0
      omega
    have hLowIdentity_3 : wi * (e.boxInProof_2 a (X' o) π : ℤ) ≤ wi * ((a * (X' o (e.lo π)).val + a : ℕ) : ℤ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hlowImpl) hw
    unfold boxInProof_8 at hneg
    have hdivImpl : (X' o (e.up π)).val / a < (X' o (e.lo π)).val + w' * (a * (X' o (e.lo π)).val + a) := by
      have : ((((X' o (e.up π)).val / a : ℕ) : ℤ)) <
          (((X' o (e.lo π)).val + w' * (a * (X' o (e.lo π)).val + a) : ℕ) : ℤ) := by
        push_cast
        rw [hwn]
        push_cast at hLowIdentity_3 hneg ⊢
        linarith
      exact_mod_cast this
    exact (Nat.div_lt_iff_lt_mul ha0).1 hdivImpl
  have hg : ∀ x : ZMod (e.matrixInProof_10 a q (e.lo π)),
      (x.val + w' * (a * x.val + a)) * a ≤ (q (e.lo π) + w' * q (e.lo π)) * a := by
    intro x
    have h1 : x.val < q (e.lo π) / a := lt_of_lt_of_eq (ZMod.val_lt _) (e.matrixIdentity_190 a π)
    have h2 : a * (x.val + 1) ≤ a * (q (e.lo π) / a) := Nat.mul_le_mul_left _ h1
    have h3 : a * (q (e.lo π) / a) ≤ q (e.lo π) := Nat.mul_div_le _ _
    have h4 : x.val ≤ q (e.lo π) := le_trans h1.le (Nat.div_le_self _ _)
    rw [Nat.mul_add, mul_one] at h2
    apply Nat.mul_le_mul_right
    exact Nat.add_le_add h4 (Nat.mul_le_mul_left _ (by omega))
  refine (DecidableRelCoeIcoTheory.measureRealMonoLe_2 (fun o => X' o (e.up π)) (fun o => X' o (e.lo π))
    (DecidableRelCoeIcoTheory.evalAddMonoidHomZModGt_3 X' hX hNeInProof) _ hg hP).trans ?_
  rw [e.matrixEqMul_19 a π]
  have hwr : ((w' : ℕ) : ℝ) = (wi : ℝ) := by exact_mod_cast hwn
  have hJ0Impl : (0 : ℝ) < J := by linarith
  have hU' : (0 : ℝ) < q (e.up π) := by exact_mod_cast hU
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha0
  have haU : (0 : ℝ) < ((a * q (e.up π) : ℕ) : ℝ) := by
    have h0 : (0 : ℝ) < (a : ℝ) * q (e.up π) := mul_pos (by linarith) hU'
    exact_mod_cast h0
  rw [div_le_div_iff₀ haU hJ0Impl]
  push_cast
  rw [hwr]
  have hlo : (0 : ℝ) ≤ q (e.lo π) := Nat.cast_nonneg _
  have h1 : (1 + (wi : ℝ)) * ((q (e.lo π) : ℝ) * J) ≤ 2 * Hn * ((q (e.lo π) : ℝ) * J) :=
    mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hlo hJ0Impl.le)
  have h2 : (1 + (wi : ℝ)) * ((q (e.lo π) : ℝ) * J) ≤ 2 * (q (e.up π) : ℝ) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ a)]

theorem cardBound_126 {v : ℤ} {Hn J : ℝ} (hvImpl : 0 ≤ v) (hvH : (v : ℝ) ≤ Hn) (hJImpl : 4 ≤ J) (X : MixedSampleSpace → Box q)
    (hX : IsUniformLocal X) (hq : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) :
    H (fun o => e.boxInProof_7 v (X o)) ≤ Fintype.card Pl * (10 * Real.log J / J) := by
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  refine NegMulLogDefBinEntropyEqNegMulLogTheory_2.cardBound_91 (c := 1) (by norm_num) (fun o => e.boxInProof_7 v (X o)) (hX.1.comp (e.boxInProof_7 v)) hJImpl
    fun π => ?_
  rw [propextSubmoduleEq (fun o => show e.boxInProof_7 v (X o) π ≠ 0 ↔ e.pairIndicatorIdentity v (X o) π ≠ 0 by
    unfold boxInProof_7; split_ifs with h <;> simp [h])]
  exact e.posOfNeZeroNeZeroLe_2 hvImpl hvH hJ1 X hX π (hq π)

theorem cardBound_168 {a : ℕ} [∀ α, NeZero (e.matrixInProof_10 a q α)] (ha : e.SignIdentityWittVectorCondition a q) (ha2Impl : a ≤ 2) {wi : ℤ}
    {Hn J : ℝ} (hw : 0 ≤ wi) (hwH : (wi : ℝ) ≤ Hn) (expInProof_149 : 1 ≤ Hn) (hJImpl : 4 ≤ J) (X' : MixedSampleSpace → Box (e.matrixInProof_10 a q))
    (hX : IsUniformLocal X') (hq : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) :
    H (fun o => e.boxInProof_6 a wi (X' o)) ≤ Fintype.card Pl * (10 * Real.log J / J) := by
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  refine NegMulLogDefBinEntropyEqNegMulLogTheory_2.cardBound_91 (c := 2) le_rfl (fun o => e.boxInProof_6 a wi (X' o)) (hX.1.comp (e.boxInProof_6 a wi)) hJImpl
    fun π => ?_
  rw [propextSubmoduleEq (fun o => show e.boxInProof_6 a wi (X' o) π ≠ 0 ↔ e.boxInProof_9 a wi (X' o) π ≠ 0 by
    unfold boxInProof_6; split_ifs <;> simp_all)]
  exact e.posOfNeZeroNeZeroLe ha ha2Impl hw hwH expInProof_149 hJ1 X' hX π (hq π)

end NullCondition

section Action

variable {Q q : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)]

theorem zModIdentity_324 (v : ℤ) (B : Box Q) (D : Box q) (α : σ) (hα : ¬ e.LimitsPullbackCondition α) :
    e.mvPolynomialDvdAeval v (zMod_2 B D) α = zMod_2 (e.mvPolynomialDvdAeval v B) (e.mvPolynomialDvdAeval v D) α := by
  simp only [e.boxSurjectiveEq v _ α hα, zMod_2]

theorem zModIdentity_255 (v : ℤ) (B : Box Q) (D : Box q) (π : Pl)
    (hlo : (B (e.lo π)).val + (D (e.lo π)).val < Q (e.lo π)) :
    e.mvPolynomialDvdAeval v (zMod_2 B D) (e.up π) =
      e.mvPolynomialDvdAeval v B (e.up π) + (((e.mvPolynomialDvdAeval v D (e.up π)).val : ℕ) : ZMod (Q (e.up π))) +
        ((((q (e.up π) : ℤ) * e.pairIndicatorIdentity v D π : ℤ)) : ZMod (Q (e.up π))) := by
  rw [e.zModIdentity_23, e.zModIdentity_23, e.zModIdentity_23]
  simp only [zMod_2]
  have hMulEqBy : (D (e.lo π)).val < Q (e.lo π) := by omega
  have hvalImpl : (B (e.lo π) + (((D (e.lo π)).val : ℕ) : ZMod (Q (e.lo π)))).val =
      (B (e.lo π)).val + (D (e.lo π)).val := by
    rw [ZMod.val_add_of_lt] <;> rw [ZMod.val_natCast_of_lt hMulEqBy]
    omega
  rw [hvalImpl]
  set z : ℤ := ((D (e.up π)).val : ℤ) + v * ((D (e.lo π)).val : ℤ) with hz
  have hsh : D (e.up π) + (((v * ((D (e.lo π)).val : ℤ) : ℤ)) : ZMod (q (e.up π))) = ((z : ℤ) : ZMod (q (e.up π))) := by
    rw [hz]; push_cast; rw [ZMod.natCast_zmod_val]
  have primeInProof_33 : e.pairIndicatorIdentity v D π = z / (q (e.up π) : ℤ) := rfl
  rw [hsh, primeInProof_33]
  have hv' : (((((z : ℤ) : ZMod (q (e.up π))).val : ℕ)) : ZMod (Q (e.up π))) = ((z % (q (e.up π) : ℤ) : ℤ) : ZMod (Q (e.up π))) := by
    rw [← ZMod.val_intCast]; push_cast; rfl
  rw [hv']
  have key : ((z % (q (e.up π) : ℤ) + (q (e.up π) : ℤ) * (z / (q (e.up π) : ℤ)) : ℤ) : ZMod (Q (e.up π))) = ((z : ℤ) : ZMod (Q (e.up π))) := by
    rw [Int.emod_def]; ring_nf
  rw [hz] at key
  push_cast at key ⊢
  linear_combination -key

def artinLSeries_73 (a : ℕ) (X' : Box (e.matrixInProof_10 a Q)) (D : Box (e.matrixInProof_10 a q)) (π : Pl) : ℤ :=
  ((((X' (e.up π)).val % a + (D (e.up π)).val % a) / a : ℕ) : ℤ)

theorem zModIdentity_230 {a : ℕ} [∀ α, NeZero (e.matrixInProof_10 a Q α)] [∀ α, NeZero (e.matrixInProof_10 a q α)] (fixInProof_2 : e.SignIdentityWittVectorCondition a Q)
    (haq : e.SignIdentityWittVectorCondition a q) (wi : ℤ) (X' : Box (e.matrixInProof_10 a Q)) (D : Box (e.matrixInProof_10 a q)) (π : Pl)
    (hupImpl : (X' (e.up π)).val + (D (e.up π)).val < e.matrixInProof_10 a Q (e.up π))
    (hlo : (X' (e.lo π)).val + (D (e.lo π)).val < e.matrixInProof_10 a Q (e.lo π)) :
    e.ex a wi (zMod_2 X' D) (e.lo π) =
      e.ex a wi X' (e.lo π) + ((((e.boxInProof_2 a D π : ℕ) : ℤ) - a * e.artinLSeries_73 a X' D π : ℤ) : ZMod (Q (e.lo π))) := by
  rw [AddModMulAddDivTheory.mulEqComap, AddModMulAddDivTheory.mulEqComap, ← Int.cast_natCast (e.boxInProof_2 a (zMod_2 X' D) π),
    AddModMulAddDivTheory.zModEqAdd_7 e X' D π hupImpl hlo]
  unfold artinLSeries_73
  push_cast
  ring

theorem zModIdentity_220 {a : ℕ} [∀ α, NeZero (e.matrixInProof_10 a Q α)] [∀ α, NeZero (e.matrixInProof_10 a q α)] (fixInProof_2 : e.SignIdentityWittVectorCondition a Q)
    (haq : e.SignIdentityWittVectorCondition a q) (wi : ℤ) (X' : Box (e.matrixInProof_10 a Q)) (D : Box (e.matrixInProof_10 a q)) (π : Pl)
    (hupImpl : (X' (e.up π)).val + (D (e.up π)).val < e.matrixInProof_10 a Q (e.up π))
    (hlo : (X' (e.lo π)).val + (D (e.lo π)).val < e.matrixInProof_10 a Q (e.lo π)) :
    e.ex a wi (zMod_2 X' D) (e.up π) =
      e.ex a wi X' (e.up π) + ((e.boxInProof_8 a wi D π + e.artinLSeries_73 a X' D π * (1 + wi * a) : ℤ) : ZMod (Q (e.up π))) := by
  have ha0 : 0 < a := fixInProof_2.1
  have hd := congrArg (Nat.cast : ℕ → ℤ) (AddModMulAddDivTheory.addIdentity_390 (X' (e.up π)).val (D (e.up π)).val a ha0)
  push_cast at hd
  rw [AddModMulAddDivTheory.expIdentity_8, AddModMulAddDivTheory.expIdentity_8]
  have hU : e.boxInProof_8 a wi (zMod_2 X' D) π =
      e.boxInProof_8 a wi X' π + (e.boxInProof_8 a wi D π + e.artinLSeries_73 a X' D π * (1 + wi * a)) := by
    simp only [boxInProof_8, AddModMulAddDivTheory.zModEqAdd_7 e X' D π hupImpl hlo, AddModMulAddDivTheory.zModEqAdd_13 X' D _ hupImpl,
      AddModMulAddDivTheory.zModEqAdd_13 X' D _ hlo]
    unfold artinLSeries_73
    push_cast at hd ⊢
    linear_combination hd
  rw [hU]
  push_cast
  ring

theorem zModEqInr_2 {a : ℕ} [∀ α, NeZero (e.matrixInProof_10 a Q α)] [∀ α, NeZero (e.matrixInProof_10 a q α)] (wi : ℤ)
    (X' : Box (e.matrixInProof_10 a Q)) (D : Box (e.matrixInProof_10 a q)) (i : rInProof_4)
    (h : (X' (e (Sum.inr i))).val + (D (e (Sum.inr i))).val < e.matrixInProof_10 a Q (e (Sum.inr i))) :
    e.ex a wi (zMod_2 X' D) (e (Sum.inr i)) =
      e.ex a wi X' (e (Sum.inr i)) + (((D (e (Sum.inr i))).val : ℕ) : ZMod (Q (e (Sum.inr i)))) := by
  have hD : (D (e (Sum.inr i))).val < e.matrixInProof_10 a Q (e (Sum.inr i)) := by omega
  simp only [ex, Equiv.symm_apply_apply, zMod_2]
  rw [ZMod.val_add_of_lt] <;> rw [ZMod.val_natCast_of_lt hD]
  · push_cast; rfl
  · exact h

end Action

theorem addBound_128 {Q q : ℕ} [NeZero Q] [NeZero q] (B : MixedSampleSpace → ZMod Q) (D : MixedSampleSpace → ZMod q)
    (h : IsUniformLocal fun o => (B o, D o)) : eventProbability (fun o => Q ≤ (B o).val + (D o).val) ≤ (q : ℝ) / Q := by
  exact DecidableRelCoeIcoTheory.addBound_433 B D h (fun d => d.val) (G := q) (fun d => (ZMod.val_lt d).le)

end ArtinLSeries.BoxShearEstimates.InjectiveElimCondition
