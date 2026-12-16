module
public import P.Framework.PointHyperplaneModels.SL2Representations.ExistsMatrixTrace
public import P.Framework.PointHyperplaneModels.SL2Representations.SubMembership

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinLSeries.IndicatorProfiles

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.OnePointInftyTheory Polynomial

theorem minEqSub (a b : ℤ) : min a (2 * b - a) = b - |a - b| := by
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left (by linarith)]; ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right (by linarith)]; ring

theorem qLeAdd_2 (a : ℤ) {q : ℤ} (hq : 0 ≤ q) {m n : ℕ} (h : m ≠ n) :
    q ≤ |a - q * m| + |a - q * n| := by
  have h1 := le_abs_self (a - q * m)
  have h2 := neg_le_abs (a - q * m)
  have h3 := le_abs_self (a - q * n)
  have h4 := neg_le_abs (a - q * n)
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have hmn : (m : ℤ) + 1 ≤ n := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_left hmn hq
    nlinarith
  · have hmn : (n : ℤ) + 1 ≤ m := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_left hmn hq
    nlinarith

theorem floorLeLtFloorAddOne_2 {x : ℝ} (hx : 0 ≤ x) {o : ℕ} (ho : Odd o) :
    |x - ((2 * ⌊x / 2⌋₊ + 1 : ℕ) : ℝ)| ≤ |x - o| := by
  obtain ⟨m, rfl⟩ := ho
  have h1 : (⌊x / 2⌋₊ : ℝ) ≤ x / 2 := Nat.floor_le (by positivity)
  have h2 : x / 2 < ⌊x / 2⌋₊ + 1 := Nat.lt_floor_add_one _
  generalize ⌊x / 2⌋₊ = k at h1 h2 ⊢
  have he : |x - ((2 * k + 1 : ℕ) : ℝ)| ≤ 1 := by
    rw [abs_le]; push_cast; constructor <;> linarith
  rcases lt_trichotomy m k with h | rfl | h
  · have hmkImpl : (m : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt h
    calc _ ≤ 1 := he
      _ ≤ x - ((2 * m + 1 : ℕ) : ℝ) :=    by push_cast; linarith
      _ ≤ _ := le_abs_self _
  · exact le_refl _
  · have hmkImpl : (k : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt h
    calc _ ≤ 1 := he
      _ ≤ -(x - ((2 * m + 1 : ℕ) : ℝ))    := by push_cast; linarith
      _ ≤ _ := neg_le_abs _

variable {p : ℕ} [Fact p.Prime]

theorem oddBound_2 (a : ℕ) {N : Finset (OnePoint (ZMod p))} (h3 : N.card = 3)
    {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : maxNatDegree f g ≠ 0) :
    ∃ i : ℕ, matrixIdentityOnePoint (fun _ => a) N f g ≤ (p : ℤ) ^ i ∧
      (matrixIdentityOnePoint (fun _ => a) N f g ≤ 0 ∨ ∃ o : ℕ, Odd o ∧
        matrixIdentityOnePoint (fun _ => a) N f g ≤ (p : ℤ) ^ i - 3 * |(a : ℤ) - (p : ℤ) ^ i * o|) := by
  classical
  obtain ⟨i, f₀, g₀, rfl, rfl, hc, hW⟩ := polynomialNeZero h hD
  have hFactorialIdentity : maxNatDegree f₀ g₀ ≠ 0 := by
    intro h0; apply hD; rw [powEqMul_12, h0, mul_zero]
  refine ⟨i, ?_⟩
  rw [minIdentity_2 a N h hD]
  simp_rw [vAddIdentity_9 hc hFactorialIdentity i, powEqMul_12]
  have nhdsInProof := vAddLeCard hW N
  rw [h3] at nhdsInProof
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp h3
  rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_insert (by simp [hyz]),
    Finset.sum_singleton] at nhdsInProof ⊢
  push_cast
  simp only [minEqSub]
  have hq0Impl : (0 : ℤ) ≤ (p : ℤ) ^ i := by positivity
  generalize vAdd x (maxNatDegree f₀ g₀) (elimVAdd x f₀ g₀) = o₁ at nhdsInProof ⊢
  generalize vAdd y (maxNatDegree f₀ g₀) (elimVAdd y f₀ g₀) = o₂ at nhdsInProof ⊢
  generalize vAdd z (maxNatDegree f₀ g₀) (elimVAdd z f₀ g₀) = curInProof at nhdsInProof ⊢
  generalize maxNatDegree f₀ g₀ = D at nhdsInProof ⊢
  generalize (p : ℤ) ^ i = q at hq0Impl ⊢
  have hsN : o₁ + o₂ + curInProof ≤ 2 * D + 1 := by omega
  have hs : (o₁ : ℤ) + o₂ + curInProof ≤ 2 * D + 1 := by exact_mod_cast hsN
  have hA₁ := abs_nonneg ((a : ℤ) - q * o₁)
  have hA₂ := abs_nonneg ((a : ℤ) - q * o₂)
  have hSumIdentity_5 := abs_nonneg ((a : ℤ) - q * curInProof)
  have hqs := mul_le_mul_of_nonneg_left hs hq0Impl
  refine ⟨by nlinarith, ?_⟩
  by_cases hle : o₁ + o₂ + curInProof ≤ 2 * D
  · left
    have hs' : (o₁ : ℤ) + o₂ + curInProof ≤ 2 * D := by exact_mod_cast hle
    have := mul_le_mul_of_nonneg_left hs' hq0Impl
    nlinarith
  · have hsZ : (o₁ : ℤ) + o₂ + curInProof = 2 * D + 1 := by
      exact_mod_cast (by omega : o₁ + o₂ + curInProof = 2 * D + 1)
    have hqe : q * ((o₁ : ℤ) + o₂ + curInProof) = q * (2 * D + 1) := by rw [hsZ]
    by_cases heq : o₁ = o₂ ∧ o₂ = curInProof
    · obtain ⟨h12, h23⟩ := heq
      right
      refine ⟨o₁, Nat.odd_iff.mpr (by omega), ?_⟩
      rw [← h23, ← h12] at hqe ⊢
      nlinarith
    · left
      rcases not_and_or.mp heq with hNeInProof | hNeInProof
      · have := qLeAdd_2 (a : ℤ) hq0Impl hNeInProof
        nlinarith
      · have := qLeAdd_2 (a : ℤ) hq0Impl hNeInProof
        nlinarith

theorem oddLeMax (hp : 7 ≤ p) {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) {ω : ℝ≥0}
    (hω : 3 * (ω : ℝ) ≤ 2 * p) :
    ∃ e : ℕ, Odd e ∧ (onePointZMod_10 N ω : ℝ) ≤ max (1 / (p : ℝ)) (1 - 3 * |(ω : ℝ) - e|) := by
  refine ⟨2 * ⌊(ω : ℝ) / 2⌋₊ + 1, ⟨_, rfl⟩, ?_⟩
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hp0 : (0 : ℝ) < p := by linarith
  set e : ℕ := 2 * ⌊(ω : ℝ) / 2⌋₊ + 1 with he
  set b : ℝ := max (1 / (p : ℝ)) (1 - 3 * |(ω : ℝ) - e|) with hb
  have hb1 : 1 / (p : ℝ) ≤ b := le_max_left _ _
  have hb2 : 1 - 3 * |(ω : ℝ) - e| ≤ b := le_max_right _ _
  have hNormEqLtOfLeOfLt_2 : 0 < b := lt_of_lt_of_le (by positivity) hb1
  refine bBound_11 N ω (c := 6) ?_
  intro E f g hfg
  have hFinrankEqBy : (0 : ℝ) < (p : ℝ) ^ E := by positivity
  have hEMembership : 0 ≤ b * (p : ℝ) ^ E := mul_nonneg hNormEqLtOfLeOfLt_2.le hFinrankEqBy.le
  have ha1Impl : (subMembership p ω E : ℝ) ≤ (p : ℝ) ^ E * ω := subMembershipLePow p ω E
  have ha2Impl : (p : ℝ) ^ E * ω < subMembership p ω E + 2 := powLtSubMembership p ω E
  generalize subMembership p ω E = a at ha1Impl ha2Impl ⊢
  by_cases hD : maxNatDegree f g = 0
  · have h0 := cardBound_52 a N hfg hD
    rw [hN] at h0
    push_cast at h0
    have h0Impl : matrixIdentityOnePoint (fun _ => a) N f g ≤ 0 := by
      have : (0 : ℤ) ≤ a := Int.natCast_nonneg a
      linarith
    have : (matrixIdentityOnePoint (fun _ => a) N f g : ℝ) ≤ 0 := by exact_mod_cast h0Impl
    linarith
  obtain ⟨i, hG1Impl, hG2Impl⟩ := oddBound_2 a hN hfg hD
  have hR1 : (matrixIdentityOnePoint (fun _ => a) N f g : ℝ) ≤ (p : ℝ) ^ i := by exact_mod_cast hG1Impl
  rcases hG2Impl with h0 | ⟨o, ho, hlt⟩
  · have : (matrixIdentityOnePoint (fun _ => a) N f g : ℝ) ≤ 0 := by exact_mod_cast h0
    linarith
  have hR : (matrixIdentityOnePoint (fun _ => a) N f g : ℝ) ≤ (p : ℝ) ^ i - 3 * |(a : ℝ) - (p : ℝ) ^ i * o| := by
    exact_mod_cast hlt
  rcases lt_trichotomy i E with hi | hi | hi
  · have hpi : (p : ℝ) ^ i * p ≤ (p : ℝ) ^ E := by
      rw [← pow_succ]; exact pow_le_pow_right₀ hp1 hi
    have h1 : (p : ℝ) ^ i ≤ 1 / p * (p : ℝ) ^ E := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hp0]; linarith
    have := mul_le_mul_of_nonneg_right hb1 hFinrankEqBy.le
    linarith
  · rw [hi] at hR
    have valuationAlgebraMap_5 := floorLeLtFloorAddOne_2 ω.coe_nonneg ho
    have h1 : (p : ℝ) ^ E * |(ω : ℝ) - o| = |(p : ℝ) ^ E * ω - (p : ℝ) ^ E * o| := by
      rw [← mul_sub, abs_mul, abs_of_pos hFinrankEqBy]
    have h2 : |(p : ℝ) ^ E * ω - (p : ℝ) ^ E * o| ≤
        |(p : ℝ) ^ E * ω - a| + |(a : ℝ) - (p : ℝ) ^ E * o| := abs_sub_le _ _ _
    have h3 : |(p : ℝ) ^ E * ω - a| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith
    have h4 := mul_le_mul_of_nonneg_left valuationAlgebraMap_5 hFinrankEqBy.le
    have h5 := mul_le_mul_of_nonneg_right hb2 hFinrankEqBy.le
    nlinarith
  · have hPrimrecSuccIdentity : (1 : ℝ) ≤ o := Nat.one_le_cast.mpr ho.pos
    have hpi : (p : ℝ) ^ E * p ≤ (p : ℝ) ^ i := by
      rw [← pow_succ]; exact pow_le_pow_right₀ hp1 hi
    have h3 := mul_le_mul_of_nonneg_left hω hFinrankEqBy.le
    have habs : (p : ℝ) ^ i * o - a ≤ |(a : ℝ) - (p : ℝ) ^ i * o| := by
      rw [abs_sub_comm]; exact le_abs_self _
    have hpo : (p : ℝ) ^ i ≤ (p : ℝ) ^ i * o := le_mul_of_one_le_right (by positivity) hPrimrecSuccIdentity
    nlinarith

end ArtinLSeries.IndicatorProfiles
