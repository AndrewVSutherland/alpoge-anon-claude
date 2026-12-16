module

public import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.SubBound

@[expose] public section

open Finset Real
noncomputable section
namespace ArithmeticProofFramework.ForAllDataTranscendentalCondition.StarCondition
open FlatRealization FlatRealization.SinCosTheory
variable {V : Type} [Fintype V] [Nonempty V]

private theorem rangeLeInduction (g : ℕ → ℝ) {a b : ℕ} (h : a ≤ b) :
    |g b - g a| ≤ ∑ k ∈ range b, |g (k + 1) - g k| - ∑ k ∈ range a, |g (k + 1) - g k| := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b _ ih =>
    rw [sum_range_succ]
    linarith [abs_sub_le (g (b + 1)) (g b) (g a)]

theorem mulLeRange (g : ℕ → ℝ) {n i j : ℕ} (hn : g n = g 0) (hi : i ≤ n)
    (hj : j ≤ n) :
    2 * |g i - g j| ≤ ∑ k ∈ range n, |g (k + 1) - g k| := by
  wlog hij : i ≤ j generalizing i j
  · rw [abs_sub_comm]; exact this hj hi (by omega)
  have h1 := rangeLeInduction g (Nat.zero_le i)
  have h2 := rangeLeInduction g hij
  have h3 := rangeLeInduction g hj
  rw [range_zero, sum_empty, sub_zero] at h1
  rw [hn] at h3
  linarith [abs_sub_le (g i) (g 0) (g j), abs_sub_comm (g i) (g j)]

def AtTopHQCondition (y : V → EuclideanPlane) (θ : ℝ) (p : EuclideanPlane) : Prop := p ∈ Set.range y ∧ ∀ v, cosSin θ (y v) ≤ cosSin θ p

omit [Fintype V] [Nonempty V] in
theorem AtTopHQCondition.le {y : V → EuclideanPlane} {θ θ' : ℝ} {p q : EuclideanPlane} (hp : AtTopHQCondition y θ p) (hq : AtTopHQCondition y θ' q) :
    cosSin θ q ≤ cosSin θ p := by
  obtain ⟨v, rfl⟩ := hq.1
  exact hp.2 v

theorem AtTopHQCondition.posEqCosSin {y : V → EuclideanPlane} {θ : ℝ} {p : EuclideanPlane} (hp : AtTopHQCondition y θ p) :
    valueEqZero_7 (Set.range y) θ = cosSin θ p := by
  obtain ⟨v, rfl⟩ := hp.1
  exact le_antisymm (rangeLeC hp.2) (cosSinLeRange y v θ)

theorem atTopIdentity (y : V → EuclideanPlane) : ∃ P : ℝ → EuclideanPlane, (∀ θ, AtTopHQCondition y θ (P θ)) ∧ P (2 * π) = P 0 := by
  choose v hvImpl using fun f : EuclideanPlane → ℝ => Finite.exists_max (f ∘ y)
  have h : cosSin (2 * π) = cosSin 0 := by funext p; simp [cosSin]
  exact ⟨fun θ => y (v (cosSin θ)), fun θ => ⟨⟨_, rfl⟩, hvImpl (cosSin θ)⟩, congrArg (y ∘ v) h⟩

omit [Fintype V] [Nonempty V] in
theorem AtTopHQCondition.normLeSingle {y : V → EuclideanPlane} {φ a b : ℝ} {p q : EuclideanPlane} (hp : AtTopHQCondition y a p) (hq : AtTopHQCondition y b q) (ha : φ ≤ a)
    (hab : a < b)
    (hb : b ≤ φ + π) : cosSin φ q ≤ cosSin φ p := by
  rcases ha.eq_or_lt with rfl | ha
  · exact hp.le hq
  have h1 := hp.le hq
  have h2 := hq.le hp
  have s1 := sin_pos_of_pos_of_lt_pi (sub_pos.2 hab) (by linarith)
  have s2 : 0 ≤ sin (b - φ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have s3Impl : 0 ≤ sin (a - φ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have key : sin (b - a) * (cosSin φ q - cosSin φ p) =
      sin (b - φ) * (cosSin a q - cosSin a p) - sin (a - φ) * (cosSin b q - cosSin b p) := by
    simp only [cosSin, sin_sub]; ring
  nlinarith [mul_nonneg s2 (sub_nonneg.2 h1), mul_nonneg s3Impl (sub_nonneg.2 h2)]

private def lLeSubring (f : ℝ → ℝ) (φ M m θ : ℝ) : ℝ :=
  if θ ≤ φ then f θ else if θ ≤ φ + π then 2 * M - f θ else 2 * M + 2 * m + f θ

omit [Nonempty V] in
private theorem cosSinRange {y : V → EuclideanPlane} {P : ℝ → EuclideanPlane} (hP : ∀ θ, AtTopHQCondition y θ (P θ)) {φ a b : ℝ}
    (hφ : φ ∈ Set.Ico 0 π) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2 * π) :
    |cosSin φ (P b) - cosSin φ (P a)| ≤
      lLeSubring (fun θ => cosSin φ (P θ)) φ (valueEqZero_7 (Set.range y) φ) (valueEqZero_7 (Set.range y) (φ + π)) b -
      lLeSubring (fun θ => cosSin φ (P θ)) φ (valueEqZero_7 (Set.range y) φ) (valueEqZero_7 (Set.range y) (φ + π)) a := by
  have hM : ∀ θ, cosSin φ (P θ) ≤ valueEqZero_7 (Set.range y) φ ∧
      -cosSin φ (P θ) ≤ valueEqZero_7 (Set.range y) (φ + π) := fun θ => by
    obtain ⟨v, hvImpl⟩ := (hP θ).1
    rw [← hvImpl, ← cosSinIdentity_2]; exact ⟨cosSinLeRange y v φ, cosSinLeRange y v _⟩
  have hsub : ∀ p, cosSin (φ - π) p = -cosSin φ p := fun p => by
    have := cosSinIdentity_2 (φ - π) p; rw [sub_add_cancel] at this; linarith
  have existsMatrixFinrank : b ≤ φ → cosSin φ (P a) ≤ cosSin φ (P b) := fun h => by
    have := AtTopHQCondition.normLeSingle (φ := φ - π) (hP a) (hP b) (by linarith [hφ.2]) hab (by linarith)
    rw [hsub, hsub] at this; linarith
  have down : φ < a → b ≤ φ + π → cosSin φ (P b) ≤ cosSin φ (P a) := fun h h' =>
    AtTopHQCondition.normLeSingle (hP a) (hP b) h.le hab h'
  have valuationBound_25 : φ + π < a → cosSin φ (P a) ≤ cosSin φ (P b) := fun h => by
    have := AtTopHQCondition.normLeSingle (φ := φ + π) (hP a) (hP b) h.le hab (by linarith [hφ.1])
    rw [cosSinIdentity_2, cosSinIdentity_2] at this; linarith
  obtain ⟨ha1Impl, ha2Impl⟩ := hM a
  obtain ⟨hb1, hb2⟩ := hM b
  simp only [lLeSubring]
  rw [abs_le]
  rcases le_or_gt b φ with h1 | h1
  · rw [if_pos h1, if_pos (hab.le.trans h1)]; constructor <;> linarith [existsMatrixFinrank h1]
  rcases le_or_gt a φ with h2 | h2
  · rw [if_neg (not_le.2 h1), if_pos h2]; split_ifs <;> constructor <;> linarith
  rw [if_neg (not_le.2 h1), if_neg (not_le.2 h2)]
  rcases le_or_gt b (φ + π) with h3 | h3
  · rw [if_pos h3, if_pos (hab.le.trans h3)]; constructor <;> linarith [down h2 h3]
  rw [if_neg (not_le.2 h3)]
  rcases le_or_gt a (φ + π) with h4 | h4
  · rw [if_pos h4]; constructor <;> linarith
  · rw [if_neg (not_le.2 h4)]; constructor <;> linarith [valuationBound_25 h4]

omit [Nonempty V] in
theorem rangeBound_46 {y : V → EuclideanPlane} {P : ℝ → EuclideanPlane} (hP : ∀ θ, AtTopHQCondition y θ (P θ))
    (hP0 : P (2 * π) = P 0) {n : ℕ}
    {t : ℕ → ℝ} (ht : StrictMono t) (h0 : t 0 = 0) (hn : t n = 2 * π) (φ : ℝ) :
    ∑ i ∈ range n, |cosSin φ (P (t (i + 1)) - P (t i))| ≤
      2 * (valueEqZero_7 (Set.range y) φ + valueEqZero_7 (Set.range y) (φ + π)) := by
  have hper : Function.Periodic (fun φ => ∑ i ∈ range n, |cosSin φ (P (t (i + 1)) - P (t i))| -
      2 * (valueEqZero_7 (Set.range y) φ + valueEqZero_7 (Set.range y) (φ + π))) π := fun φ => by
    simp only [cosSinIdentity_2, abs_neg, add_assoc, ← two_mul, periodicInProof (Set.range y) φ]; ring
  rw [← sub_nonpos]
  obtain ⟨φ, hφ, e⟩ := hper.exists_mem_Ico₀ pi_pos φ
  refine e.trans_le (sub_nonpos.2 ?_)
  set C := lLeSubring (fun θ => cosSin φ (P θ)) φ (valueEqZero_7 (Set.range y) φ) (valueEqZero_7 (Set.range y) (φ + π))
    with hC
  calc _ ≤ ∑ i ∈ range n, (C (t (i + 1)) - C (t i)) := sum_le_sum fun i hi => by
        rw [cosSinIdentity]
        exact cosSinRange hP hφ (h0 ▸ ht.monotone i.zero_le) (ht i.lt_succ_self)
          (hn ▸ ht.monotone (mem_range.1 hi))
    _ = C (t n) - C (t 0) := sum_range_sub (fun i => C (t i)) n
    _ = _ := by
        rw [hn, h0, hC]
        simp only [lLeSubring]
        rw [if_neg (show ¬ 2 * π ≤ φ by linarith [hφ.2, pi_pos]),
          if_neg (show ¬ 2 * π ≤ φ + π by linarith [hφ.2]), if_pos hφ.1, hP0]
        ring

private theorem genEqAeval {n : ℕ} (hn : 0 < n) {θ : ℝ} (hθ : θ ∈ Set.Ico 0 (2 * π)) :
    ∃ i ≤ n, dist θ (i * (2 * π / n)) ≤ 2 * π / n := by
  have hα : 0 < 2 * π / n := div_pos two_pi_pos (Nat.cast_pos.2 hn)
  refine ⟨⌊θ / (2 * π / n)⌋₊, Nat.floor_le_of_le ?_, ?_⟩
  · rw [div_le_iff₀ hα]
    have : (n : ℝ) * (2 * π / n) = 2 * π := by field_simp
    linarith [hθ.2]
  have h1 := Nat.floor_le (div_nonneg hθ.1 hα.le)
  have h2 := Nat.lt_floor_add_one (θ / (2 * π / n))
  rw [le_div_iff₀ hα] at h1
  rw [div_lt_iff₀ hα] at h2
  rw [Real.dist_eq, abs_le]; constructor <;> nlinarith

theorem rangeIdentity_55 (y : V → EuclideanPlane) {η : ℝ} (hη : 0 < η) : ∃ (n : ℕ) (p : ℕ → EuclideanPlane), p n = p 0 ∧
    (∀ φ, ∑ i ∈ range n, |cosSin φ (p (i + 1) - p i)| ≤
      2 * (valueEqZero_7 (Set.range y) φ + valueEqZero_7 (Set.range y) (φ + π))) ∧
    ∀ θ, ∃ i ≤ n, valueEqZero_7 (Set.range y) θ ≤ cosSin θ (p i) + η := by
  obtain ⟨R, hR, hy⟩ := (isBoundedRange y).exists_pos_norm_le
  obtain ⟨P, hP, hP0⟩ := atTopIdentity y
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * R * (2 * π) / η)
  have hn0Impl : (0 : ℝ) < n := (div_pos (by positivity) hη).trans hn
  set α := 2 * π / n with intermediateFieldAdjoin_62
  have hα : 0 < α := div_pos two_pi_pos hn0Impl
  have hnα : (n : ℝ) * α = 2 * π := by rw [intermediateFieldAdjoin_62]; field_simp
  have hR' : 4 * R * α < η := by
    rw [div_lt_iff₀ hη] at hn
    have := congrArg (4 * R * ·) hnα
    nlinarith
  refine ⟨n, fun i => P (i * α), by simp [hnα, hP0], fun φ => ?_, fun θ => ?_⟩
  · exact rangeBound_46 hP hP0 (t := fun i => i * α)
      (fun a b h => mul_lt_mul_of_pos_right (Nat.cast_lt.2 h) hα) (by simp) hnα φ
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos θ 0
  rw [zero_add] at hk
  obtain ⟨i, hi, hd⟩ := genEqAeval (Nat.cast_pos.1 hn0Impl) hk
  rw [← intermediateFieldAdjoin_62] at hd
  have e : ∀ q, cosSin θ q = cosSin (θ - k • (2 * π)) q := fun q => by
    simp [cosSin, zsmul_eq_mul, cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi]
  refine ⟨i, hi, rangeLeC fun v => ?_⟩
  simp only [e]
  have h1 := cosSinBound_2 (θ - k • (2 * π)) (i * α) (y v)
  have h2 := cosSinBound_2 (i * α) (θ - k • (2 * π)) (P (i * α))
  rw [dist_comm] at h2
  have h3 := (hP (i * α)).2 v
  have hd0Impl := dist_nonneg (x := θ - k • (2 * π)) (y := (i : ℝ) * α)
  linarith [mul_le_mul (hy _ ⟨v, rfl⟩) hd hd0Impl hR.le, mul_le_mul (hy _ (hP (i * α)).1) hd hd0Impl hR.le]

end ArithmeticProofFramework.ForAllDataTranscendentalCondition.StarCondition
