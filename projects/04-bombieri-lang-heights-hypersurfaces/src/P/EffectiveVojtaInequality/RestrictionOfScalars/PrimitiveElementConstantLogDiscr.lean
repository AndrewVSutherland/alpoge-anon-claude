module
public import P.EffectiveVojtaInequality.DegreeOneTransfer.Specialize
public import P.EffectiveVojtaInequality.RestrictionOfScalars.LogDiscrZeroLeOne
public import P.EffectiveVojtaInequality.RestrictionOfScalars.FinrankEqSum
public import P.EffectiveVojtaInequality.RestrictionOfScalars.CharpolyHouse
public import P.EffectiveVojtaInequality.RestrictionOfScalars.LogDiscrMax
public import P.EffectiveVojtaInequality.RestrictionOfScalars.IsIntegralRingOfIntegers

@[expose] public section

noncomputable section
namespace Arithmetic.V.DegreeOneTransfer.NumberFieldHeightOneSpectrum_3
open NumberField Module
open Arithmetic.modularFormCard (varLocalHeight logDiscr)

theorem arithmeticInProof_88 : NumberFieldFinrankCondition_95 :=
  logDiscrZeroLeOne finrankEqSum isIntegralRingOfIntegers mvPolynomialDistinct_2 logDiscrMax

theorem valueNonneg_15 (n : ℤ) : 0 ≤ intLogHeight n := Real.log_nonneg (le_max_left _ _)

theorem expBound_31 (n : ℤ) : |(n : ℝ)| ≤ Real.exp (intLogHeight n) := by
  unfold intLogHeight
  rw [Real.exp_log (lt_max_of_lt_left one_pos)]
  exact le_max_right _ _

theorem unfoldLogLeLogLe {m n : ℤ} (h : |(m : ℝ)| ≤ |(n : ℝ)|) : intLogHeight m ≤ intLogHeight n := by
  unfold intLogHeight
  exact Real.log_le_log (lt_max_of_lt_left one_pos) (max_le_max le_rfl h)

theorem logBound_84 {n : ℤ} {B : ℝ} (hB : 1 ≤ B) (h : |(n : ℝ)| ≤ B) : intLogHeight n ≤ Real.log B := by
  unfold intLogHeight
  exact Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hB h)

theorem arithmeticBound (m n : ℤ) : intLogHeight (m * n) ≤ intLogHeight m + intLogHeight n := by
  unfold intLogHeight
  rw [← Real.log_mul (lt_max_of_lt_left one_pos).ne' (lt_max_of_lt_left one_pos).ne']
  apply Real.log_le_log (lt_max_of_lt_left one_pos)
  push_cast
  rw [abs_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (zero_le_one.trans (le_max_left _ _)))

theorem logIdentity_3 {w : ℕ} (hw : 1 ≤ w) : intLogHeight (w : ℤ) = Real.log w := by
  unfold intLogHeight
  have : (1 : ℝ) ≤ w := by exact_mod_cast hw
  push_cast
  rw [abs_of_nonneg (by positivity), max_eq_right this]

section Laws
variable (bGt : NumberFieldMaxCondition) {F : Type} [Field F] [NumberField F]
include bGt

theorem oneBound_5 : 1 ≤ logDiscr F := (bGt F).1

theorem mulLeAdd_3 (x y : 𝓞 F) : varLocalHeight (x * y) ≤ varLocalHeight x + varLocalHeight y := ((bGt F).2 x y).1

theorem addLeMax_5 (x y : 𝓞 F) : varLocalHeight (x + y) ≤ max (varLocalHeight x) (varLocalHeight y) + 1 := ((bGt F).2 x y).2.1

theorem houseCanonicalEmbeddingEq (x : 𝓞 F) : varLocalHeight (-x) = varLocalHeight x := ((bGt F).2 x x).2.2.1

theorem valueNonneg_7 (x : 𝓞 F) : 0 ≤ varLocalHeight x := ((bGt F).2 x x).2.2.2.1

theorem finrankBound_26 (x : 𝓞 F) {y : 𝓞 F} (hy : y ≠ 0) :
    varLocalHeight x ≤ varLocalHeight (x * y) + ((finrank ℚ F : ℝ) - 1) * varLocalHeight y :=
  ((bGt F).2 x y).2.2.2.2.1 hy

theorem infinitePlaceIff (x : 𝓞 F) {L : ℝ} (hL : 0 ≤ L) :
    varLocalHeight x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L :=
  ((bGt F).2 x x).2.2.2.2.2.2.2.2.1 L hL

theorem arithmeticEqLog (n : ℤ) : varLocalHeight (n : 𝓞 F) = intLogHeight n := ((bGt F).2 0 0).2.2.2.2.2.2.2.2.2 n

theorem valueEqZero_33 : varLocalHeight (0 : 𝓞 F) = 0 := by
  have h := arithmeticEqLog bGt (F := F) 0
  rw [Int.cast_zero] at h
  rw [h]
  simp [intLogHeight]

theorem endInProof_5 : varLocalHeight (1 : 𝓞 F) = 0 := by
  have h := arithmeticEqLog bGt (F := F) 1
  rw [Int.cast_one] at h
  rw [h]
  simp [intLogHeight]

theorem powLeMul (x : 𝓞 F) (n : ℕ) : varLocalHeight (x ^ n) ≤ n * varLocalHeight x := by
  induction n with
  | zero => simp [endInProof_5 bGt]
  | succ n ih =>
    rw [pow_succ]
    push_cast
    linarith [mulLeAdd_3 bGt (x ^ n) x]

theorem addBound_42 (n : ℤ) (x : 𝓞 F) : varLocalHeight (n • x) ≤ intLogHeight n + varLocalHeight x := by
  rw [zsmul_eq_mul, ← arithmeticEqLog bGt (F := F)]
  exact mulLeAdd_3 bGt _ _

theorem sumLeLog {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, varLocalHeight (g i) ≤ B) : varLocalHeight (∑ i ∈ s, g i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [valueEqZero_33 bGt (F := F), hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have h3 := addLeMax_5 bGt (g a) (∑ i ∈ s, g i)
    have h4 : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
    have h5 : max (varLocalHeight (g a)) (varLocalHeight (∑ i ∈ s, g i)) ≤ B + s.card := max_le (by linarith) h2
    push_cast
    linarith

end Laws

theorem primitiveElementConstantLogDiscr (bGt : NumberFieldMaxCondition) : NumberFieldFinrankCondition_126 := by
  intro d
  refine ⟨2 * (d : ℝ) * (primitiveElementConstant d : ℝ) + d, ?_⟩
  intro F _ _ hd x m hm
  obtain ⟨θ, f, Δ, co, hT⟩ := arithmeticInProof_88 F d hd
  have hD : 1 ≤ logDiscr F := oneBound_5 bGt
  have hK : varLocalHeight θ ≤ (primitiveElementConstant d : ℝ) * logDiscr F := hT.hθ
  have hΔ : intLogHeight Δ ≤ (primitiveElementConstant d : ℝ) * logDiscr F := hT.hPrimitiveElementConstantBound
  have hMulNeMulNeZero_2 : Δ * m ≠ 0 := mul_ne_zero hT.ne hm
  set q : Fin d → ℤ := fun a => co x a / (Δ * m) with hq
  set y : 𝓞 F := x - (m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ) with hy
  refine ⟨y, ⟨∑ a : Fin d, q a • θ ^ (a : ℕ), by rw [hy]; ring⟩, ?_⟩
  have key : y * (Δ : 𝓞 F) = ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) := by
    have e1 : ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) =
        ∑ a : Fin d, co x a • θ ^ (a : ℕ) - ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← sub_smul, Int.emod_def]
    have e2 : ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) =
        (Δ : 𝓞 F) * ((m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      simp only [zsmul_eq_mul]
      push_cast
      ring
    rw [e1, ← hT.coord x, e2, hy]
    ring
  have hValueNonneg_26 : (Δ : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hT.ne
  have h1 := finrankBound_26 bGt y hValueNonneg_26
  rw [hd, arithmeticEqLog bGt] at h1
  have htermImpl : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      varLocalHeight ((co x a % (Δ * m)) • θ ^ (a : ℕ)) ≤ intLogHeight Δ + intLogHeight m + d * varLocalHeight θ := by
    intro a _
    have r1 := addBound_42 bGt (co x a % (Δ * m)) (θ ^ (a : ℕ))
    have r2 : intLogHeight (co x a % (Δ * m)) ≤ intLogHeight (Δ * m) := by
      apply unfoldLogLeLogLe
      have hn := Int.emod_nonneg (co x a) hMulNeMulNeZero_2
      have hl := Int.emod_lt (co x a) hMulNeMulNeZero_2
      have : |co x a % (Δ * m)| ≤ |Δ * m| := by rw [abs_of_nonneg hn, ← Int.natCast_natAbs]; exact hl.le
      exact_mod_cast this
    have addBound := arithmeticBound Δ m
    have zMod_4 := powLeMul bGt θ a
    have hboundaryEq : (a : ℝ) * varLocalHeight θ ≤ d * varLocalHeight θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt.le) (valueNonneg_7 bGt θ)
    linarith
  have hB : 0 ≤ intLogHeight Δ + intLogHeight m + d * varLocalHeight θ := by
    have := valueNonneg_15 Δ; have := valueNonneg_15 m
    have := mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (valueNonneg_7 bGt θ)
    linarith
  have h2 := sumLeLog bGt Finset.univ _ hB htermImpl
  rw [← key, Finset.card_univ, Fintype.card_fin] at h2
  have hd1Impl : ((d : ℝ) - 1) * intLogHeight Δ ≤ d * intLogHeight Δ := by nlinarith [valueNonneg_15 Δ]
  have hFinrankLeFactorial : (d : ℝ) * intLogHeight Δ ≤ d * ((primitiveElementConstant d : ℝ) * logDiscr F) :=
    mul_le_mul_of_nonneg_left hΔ (Nat.cast_nonneg d)
  have hFinrankIdentity_4 : (d : ℝ) * varLocalHeight θ ≤ d * ((primitiveElementConstant d : ℝ) * logDiscr F) :=
    mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg d)
  have hDBound : (d : ℝ) ≤ d * logDiscr F := le_mul_of_one_le_right (Nat.cast_nonneg d) hD
  nlinarith

end Arithmetic.V.DegreeOneTransfer.NumberFieldHeightOneSpectrum_3
