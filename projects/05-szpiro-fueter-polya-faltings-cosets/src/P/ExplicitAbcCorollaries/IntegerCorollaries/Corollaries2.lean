module

public import P.ExplicitAbcCorollaries.IntegerCorollaries.PrimeConditionCondition

@[expose] public section

namespace Corollaries

open AbcStatement

private theorem powNeZero_31 {a b k : ℕ} (q : ℤ) (hb : 2 ≤ b) (hab : a.Coprime b)
    (hk : 1 ≤ k) : (a : ℤ) ^ k - q * (b : ℤ) ^ k ≠ 0 := by
  intro h
  have hdvd : b ^ k ∣ a ^ k := by
    rw [← Int.natCast_dvd_natCast]
    push_cast
    exact ⟨q, by linarith⟩
  have h1 := ((Nat.Coprime.pow k k hab).symm).eq_one_of_dvd hdvd
  rcases Nat.pow_eq_one.mp h1 with h | h <;> omega

private theorem gcdLeNatAbs_2 (hR : NaturalRadicalCondition) {x y z : ℤ} (h : x + y + z = 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    Int.gcd x y * naturalRadicalNatAbs (x / Int.gcd x y * (y / Int.gcd x y) * (z / Int.gcd x y)) ≤
      naturalRadicalNatAbs x * y.natAbs * naturalRadicalNatAbs z := by
  obtain ⟨hmul, -, hle, hdvd⟩ := hR
  set g := Int.gcd x y
  have hg : (g : ℤ) ≠ 0 := by exact_mod_cast (Int.gcd_pos_of_ne_zero_left y hx).ne'
  obtain ⟨x', hx'⟩ : (g : ℤ) ∣ x := Int.gcd_dvd_left x y
  obtain ⟨y', hy'⟩ : (g : ℤ) ∣ y := Int.gcd_dvd_right x y
  obtain ⟨z', hz'⟩ : (g : ℤ) ∣ z := by
    rw [show z = -(x + y) by linarith]
    exact (dvd_add ⟨x', hx'⟩ ⟨y', hy'⟩).neg_right
  have hdivImpl : ∀ w w' : ℤ, w = g * w' → w / g = w' := by
    rintro w w' rfl
    exact Int.mul_ediv_cancel_left _ hg
  rw [hdivImpl x x' hx', hdivImpl y y' hy', hdivImpl z z' hz']
  have hy0 : y' ≠ 0 := by rintro rfl; simp_all
  have hxr : naturalRadical x'.natAbs ≤ naturalRadical x.natAbs := hdvd _ _
    (Int.natAbs_dvd_natAbs.mpr (Dvd.intro_left _ hx'.symm)) (Int.natAbs_ne_zero.mpr hx)
  have hzr : naturalRadical z'.natAbs ≤ naturalRadical z.natAbs := hdvd _ _
    (Int.natAbs_dvd_natAbs.mpr (Dvd.intro_left _ hz'.symm)) (Int.natAbs_ne_zero.mpr hz)
  have hyr : naturalRadical y'.natAbs ≤ y'.natAbs := hle _ (Int.natAbs_pos.mpr hy0)
  unfold naturalRadicalNatAbs
  rw [Int.natAbs_mul, Int.natAbs_mul]
  calc g * naturalRadical (x'.natAbs * y'.natAbs * z'.natAbs)
      ≤ g * (naturalRadical x'.natAbs * naturalRadical y'.natAbs * naturalRadical z'.natAbs) := by
        gcongr
        exact (hmul _ _).trans (Nat.mul_le_mul_right _ (hmul _ _))
    _ ≤ g * (naturalRadical x.natAbs * y'.natAbs * naturalRadical z.natAbs) := by gcongr
    _ = naturalRadical x.natAbs * y.natAbs * naturalRadical z.natAbs := by
        rw [hy', Int.natAbs_mul, Int.natAbs_natCast]
        ring

private theorem powBoundInProof_1210 {g R P : ℕ} {K ε : ℝ} (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (hg : 1 ≤ g) (h : g * R ≤ P) : K * g * (R : ℝ) ^ (1 + ε) ≤ K * (P : ℝ) ^ (1 + ε) := by
  have hMulBound_24 : (g : ℝ) * (R : ℝ) ^ (1 + ε) ≤ (P : ℝ) ^ (1 + ε) :=
    calc (g : ℝ) * (R : ℝ) ^ (1 + ε) ≤ (g : ℝ) ^ (1 + ε) * (R : ℝ) ^ (1 + ε) := by
          gcongr
          exact Real.self_le_rpow_of_one_le (by exact_mod_cast hg) (by linarith)
      _ = ((g * R : ℕ) : ℝ) ^ (1 + ε) := by
          rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
      _ ≤ (P : ℝ) ^ (1 + ε) := by gcongr
  rw [mul_assoc]
  gcongr

theorem corollariesInProof_195 : CoprimeConditionCondition := by
  intro hR ε K hε hK hE a b k q hb hba hab hk
  obtain ⟨hmul, hpowImpl, hle, -⟩ := id hR
  have ha : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hb0Impl : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hbkImpl : (0 : ℝ) < (b : ℝ) ^ k := by positivity
  have hak : (0 : ℝ) < (a : ℝ) ^ k := by positivity
  set r : ℤ := (a : ℤ) ^ k - q * (b : ℤ) ^ k with hr
  have hr0 : r ≠ 0 := powNeZero_31 q hb hab hk
  set T := |((a : ℝ) / b) ^ k - q| with hT
  have hTr : T = |(r : ℝ)| / (b : ℝ) ^ k := by
    rw [hT, hr, ← abs_of_pos hbkImpl, ← abs_div]
    congr 1
    push_cast
    rw [eq_div_iff hbkImpl.ne', sub_mul, div_pow, div_mul_cancel₀ _ hbkImpl.ne']
  have hLatticeEqMulAdd : (1 : ℝ) ≤ 2 * a * b := by
    have : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
    have : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
    nlinarith
  have key : 1 ≤ K * (2 * a * b) ^ (1 + ε) * (a : ℝ) ^ ((k : ℝ) * ε) * T ^ (1 + ε) := by
    rcases le_or_gt 1 T with coefficientNormInProof | coefficientNormInProof
    · refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hK (Real.one_le_rpow hLatticeEqMulAdd (by linarith)))
        (Real.one_le_rpow (by exact_mod_cast (show 1 ≤ a by omega)) (by positivity)))
        (Real.one_le_rpow coefficientNormInProof (by linarith))
    have depGt_2 : |(r : ℝ)| < (b : ℝ) ^ k := by rwa [hTr, div_lt_one hbkImpl] at coefficientNormInProof
    have hqb : (q : ℝ) * (b : ℝ) ^ k = (a : ℝ) ^ k - r := by rw [hr]; push_cast; ring
    have hbaImpl : (b : ℝ) ^ k < (a : ℝ) ^ k :=
      pow_lt_pow_left₀ (by exact_mod_cast hba) hb0Impl.le (by omega)
    have hrlImpl := abs_lt.mp depGt_2
    have hq : (0 : ℝ) < q := (mul_pos_iff_of_pos_right hbkImpl).mp (by linarith)
    have hqleImpl : (q : ℝ) * b ^ k ≤ 2 * a ^ k := by linarith [hrlImpl.1]
    have hq0Impl : q ≠ 0 := by exact_mod_cast hq.ne'
    have hbz : (b : ℤ) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast hb0Impl.ne')
    have hHouseEqBy : (a : ℤ) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast ha.ne')
    have hsum : q * (b : ℤ) ^ k + r + -(a : ℤ) ^ k = 0 := by rw [hr]; ring
    have hEImpl := hE _ _ _ hsum (mul_ne_zero hq0Impl hbz) hr0 (neg_ne_zero.mpr hHouseEqBy)
    have hradImpl := gcdLeNatAbs_2 hR hsum (mul_ne_zero hq0Impl hbz) hr0
      (neg_ne_zero.mpr hHouseEqBy)
    have hx : naturalRadicalNatAbs (q * (b : ℤ) ^ k) ≤ q.natAbs * b := by
      unfold naturalRadicalNatAbs
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      calc naturalRadical (q.natAbs * b ^ k) ≤ naturalRadical q.natAbs * naturalRadical (b ^ k) := hmul _ _
        _ = naturalRadical q.natAbs * naturalRadical b := by rw [hpowImpl _ _ hk]
        _ ≤ q.natAbs * b := Nat.mul_le_mul (hle _ (Int.natAbs_pos.mpr hq0Impl)) (hle _ (by omega))
    have hz : naturalRadicalNatAbs (-(a : ℤ) ^ k) ≤ a := by
      unfold naturalRadicalNatAbs
      rw [Int.natAbs_neg, Int.natAbs_pow, Int.natAbs_natCast, hpowImpl _ _ hk]
      exact hle _ (by omega)
    have hnatImpl := hradImpl.trans (Nat.mul_le_mul (Nat.mul_le_mul_right r.natAbs hx) hz)
    have h1 : (a : ℝ) ^ k ≤ K * ((q.natAbs * b * r.natAbs * a : ℕ) : ℝ) ^ (1 + ε) := by
      refine le_trans (le_trans ?_ hEImpl) (powBoundInProof_1210 hε.le (by linarith)
        (Int.gcd_pos_of_ne_zero_left _ (mul_ne_zero hq0Impl hbz)) hnatImpl)
      push_cast
      exact le_max_of_le_right (le_max_of_le_right (le_abs.mpr (Or.inr (neg_neg _).ge)))
    have hT0Impl : 0 ≤ T := abs_nonneg _
    have hP : ((q.natAbs * b * r.natAbs * a : ℕ) : ℝ) ≤ 2 * a * b * (a : ℝ) ^ k * T := by
      rw [hTr, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_natAbs, Nat.cast_natAbs,
        Int.cast_abs, Int.cast_abs, abs_of_pos hq]
      calc (q : ℝ) * b * |(r : ℝ)| * a = (q * b ^ k) * (|(r : ℝ)| / b ^ k) * (a * b) := by
            field_simp
        _ ≤ (2 * a ^ k) * (|(r : ℝ)| / b ^ k) * (a * b) := by gcongr
        _ = 2 * a * b * (a : ℝ) ^ k * (|(r : ℝ)| / b ^ k) := by ring
    have hsplit : (2 * a * b * (a : ℝ) ^ k * T) ^ (1 + ε) =
        (2 * a * b) ^ (1 + ε) * ((a : ℝ) ^ k * (a : ℝ) ^ ((k : ℝ) * ε)) * T ^ (1 + ε) := by
      rw [Real.mul_rpow (by positivity) hT0Impl, Real.mul_rpow (by positivity) (by positivity),
        Real.rpow_add hak, Real.rpow_one, Real.rpow_mul ha.le, Real.rpow_natCast]
    refine le_of_mul_le_mul_left ?_ hak
    calc (a : ℝ) ^ k * 1 = (a : ℝ) ^ k := mul_one _
      _ ≤ K * (2 * a * b * (a : ℝ) ^ k * T) ^ (1 + ε) := h1.trans (by gcongr)
      _ = _ := by rw [hsplit]; ring
  calc (a : ℝ) ^ (-((k : ℝ) * ε)) / (K * (2 * a * b) ^ (1 + ε))
      = 1 / (K * (2 * a * b) ^ (1 + ε) * (a : ℝ) ^ ((k : ℝ) * ε)) := by
        rw [Real.rpow_neg ha.le]
        field_simp
    _ ≤ T ^ (1 + ε) := by
        rw [div_le_iff₀ (by positivity)]
        calc (1 : ℝ) ≤ _ := key
          _ = _ := by ring

end Corollaries
