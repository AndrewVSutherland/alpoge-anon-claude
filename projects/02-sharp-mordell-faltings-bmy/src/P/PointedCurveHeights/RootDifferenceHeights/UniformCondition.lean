import P.PointedCurveHeights.RootDifferenceHeights.RothCondition

noncomputable section

namespace Arithmetic.MilnorWood.CoversAndRothBounds

open NumberField Height Module Polynomial

theorem uniformCondition_4 : UniformCondition_2 := by
  intro hsize hsizeInProof_3 hsizeInProof_4 d hd ε hε
  obtain ⟨hradImpl, heightLeFinrank⟩ := hsize
  obtain ⟨cs, hcs1, hcs⟩ := heightLeFinrank d
  obtain ⟨ch, hChLeAdd, hch⟩ := hsizeInProof_3 d
  have hd0Impl : (0 : ℝ) < 2 * d := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  set e : ℝ := ε / (2 * d) with he
  have he0 : 0 < e := div_pos hε hd0Impl
  obtain ⟨BtImpl, hBt⟩ := hsizeInProof_4 d hd e he0
  set K : ℝ := cs ^ 2 * ch ^ (2 * d - 1) * ((d : ℝ) + 1) ^ d with hK
  refine ⟨((d : ℝ) + 1) ^ (d - 2) * max BtImpl 0 * (√cs * ch ^ (2 * d - 3)) * K ^ e, ?_⟩
  intro G L hG hsq hL x y H hxy hV0 hH
  set V := MvPolynomial.eval ![x, y] G with hVdef
  obtain ⟨f, t, ht, rEqZero, hfd, hD0, hfsImpl, hfG⟩ := hch G L hG hsq hL
  have hcop : IsCoprime x (y - t * x) := by
    have := hxy.add_mul_left_right (-(t : ℤ))
    convert this using 1
    ring
  have hfVImpl : V = MvPolynomial.eval ![x, y - t * x] (f.homogenize d) := (hfG x y).symm
  have hT := hBt f hfd hD0 x (y - t * x) V hcop hfVImpl hV0
  obtain ⟨hS1, -, hDb, -, -, hVbImpl⟩ := hcs f rEqZero hfd
  set S := size f
  set D := f.discr
  set H1 : ℝ := max |(x : ℝ)| |((y - t * x : ℤ) : ℝ)| with expInProof_149
  have ht' : (t : ℝ) ≤ d := by exact_mod_cast ht
  have hytImpl : ((y - t * x : ℤ) : ℝ) = (y : ℝ) - t * x := by push_cast; ring
  have hLeMaxLeftIdentity_18 : |(x : ℝ)| ≤ H1 := le_max_left _ _
  have hMulEqLeMaxRight_2 : |((y - t * x : ℤ) : ℝ)| ≤ H1 := le_max_right _ _
  have hxH : |(x : ℝ)| ≤ H := hH ▸ le_max_left _ _
  have fractionInProof : |(y : ℝ)| ≤ H := hH ▸ le_max_right _ _
  have hAbsNonnegIdentity_3 : 0 ≤ H1 := (abs_nonneg _).trans hLeMaxLeftIdentity_18
  have hAddEqBy_66 : H ≤ ((d : ℝ) + 1) * H1 := by
    rw [hH]
    apply max_le
    · nlinarith [abs_nonneg (x : ℝ)]
    · have : (y : ℝ) = ((y - t * x : ℤ) : ℝ) + t * x := by rw [hytImpl]; ring
      rw [this]
      calc |((y - t * x : ℤ) : ℝ) + t * x|
          ≤ |((y - t * x : ℤ) : ℝ)| + |(t : ℝ) * x| := abs_add_le _ _
        _ = |((y - t * x : ℤ) : ℝ)| + t * |(x : ℝ)| := by
          rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ t from Nat.cast_nonneg t)]
        _ ≤ H1 + d * H1 := by gcongr
        _ = ((d : ℝ) + 1) * H1 := by ring
  have hAddEqBy_64 : H1 ≤ ((d : ℝ) + 1) * H := by
    have hH0 : 0 ≤ H := (abs_nonneg _).trans hxH
    apply max_le
    · nlinarith [abs_nonneg (x : ℝ)]
    · rw [hytImpl]
      calc |(y : ℝ) - t * x| ≤ |(y : ℝ)| + |(t : ℝ) * x| := abs_sub _ _
        _ = |(y : ℝ)| + t * |(x : ℝ)| := by
          rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ t from Nat.cast_nonneg t)]
        _ ≤ H + d * H := by gcongr
        _ = ((d : ℝ) + 1) * H := by ring
  have hByIdentity_9 : 1 ≤ H := by
    by_cases hx : x = 0
    · subst hx
      have hu : IsUnit y := isCoprime_zero_left.mp hxy
      rcases Int.isUnit_iff.mp hu with h | h <;> subst h <;> simp at fractionInProof <;> linarith
    · have : (1 : ℝ) ≤ |(x : ℝ)| := by
        have := Int.one_le_abs hx
        exact_mod_cast this
      linarith
  have hG0Impl : G ≠ 0 := by
    rintro rfl
    exact hV0 (by simp [hVdef])
  have hL1Impl : 1 ≤ L := by
    obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.mp hG0Impl
    have : (1 : ℝ) ≤ |(G.coeff s : ℝ)| := by
      have := Int.one_le_abs hs
      exact_mod_cast this
    exact this.trans (hL s)
  have hSLImpl : S ≤ ch * L := hfsImpl
  have hS0 : 0 ≤ S := by linarith
  have hmSImpl : min (idealMembership D) √|(D : ℝ)| * S ^ (d - 2) ≤ √cs * ch ^ (2 * d - 3) * L ^ (2 * d - 3) := by
    have hsq : √|(D : ℝ)| ≤ √cs * S ^ (d - 1) := by
      calc √|(D : ℝ)| ≤ √(cs * S ^ (2 * d - 2)) := Real.sqrt_le_sqrt hDb
        _ = √cs * S ^ (d - 1) := by
          rw [Real.sqrt_mul (by linarith)]
          congr 1
          have : S ^ (2 * d - 2) = (S ^ (d - 1)) ^ 2 := by
            rw [← pow_mul]; congr 1; omega
          rw [this, Real.sqrt_sq (pow_nonneg hS0 _)]
    calc min (idealMembership D) √|(D : ℝ)| * S ^ (d - 2) ≤ √cs * S ^ (d - 1) * S ^ (d - 2) := by
          gcongr
          exact (min_le_right _ _).trans hsq
      _ = √cs * S ^ (2 * d - 3) := by
          rw [mul_assoc, ← pow_add]; congr 2; omega
      _ ≤ √cs * (ch * L) ^ (2 * d - 3) := by gcongr
      _ = √cs * ch ^ (2 * d - 3) * L ^ (2 * d - 3) := by rw [mul_pow]; ring
  have hR : idealMembership (V * D) ^ e ≤ K ^ e * (H * L) ^ ε := by
    have hVD : idealMembership (V * D) ≤ |(V : ℝ)| * |(D : ℝ)| := by
      have h1 := (hradImpl V).2.2 D
      have h2 := (hradImpl V).2.1 hV0
      have h3 := (hradImpl D).2.1 hD0
      have h4 := (hradImpl D).1
      calc idealMembership (V * D) ≤ idealMembership V * idealMembership D := h1
        _ ≤ |(V : ℝ)| * |(D : ℝ)| := mul_le_mul h2 h3 (by linarith) (abs_nonneg _)
    have hPowEqBy_238 : |(V : ℝ)| ≤ cs * S * H1 ^ d := by
      have := hVbImpl x (y - t * x)
      rw [← hfVImpl] at this
      simpa [expInProof_149] using this
    have hbound : idealMembership (V * D) ≤ K * (H * L) ^ (2 * d) := by
      have hL0Impl : 0 ≤ L := by linarith
      calc idealMembership (V * D) ≤ |(V : ℝ)| * |(D : ℝ)| := hVD
        _ ≤ (cs * S * H1 ^ d) * (cs * S ^ (2 * d - 2)) := by
          apply mul_le_mul hPowEqBy_238 hDb (abs_nonneg _); positivity
        _ = cs ^ 2 * S ^ (2 * d - 1) * H1 ^ d := by
          have : S ^ (2 * d - 1) = S * S ^ (2 * d - 2) := by
            rw [← pow_succ']; congr 1; omega
          rw [this]; ring
        _ ≤ cs ^ 2 * (ch * L) ^ (2 * d - 1) * (((d : ℝ) + 1) * H) ^ d := by gcongr
        _ = K * (L ^ (2 * d - 1) * H ^ d) := by rw [hK, mul_pow, mul_pow]; ring
        _ ≤ K * (L ^ (2 * d) * H ^ (2 * d)) := by
          have hK0 : 0 ≤ K := by positivity
          gcongr
          · omega
          · omega
        _ = K * (H * L) ^ (2 * d) := by rw [mul_pow]; ring
    have hr0 : 0 ≤ idealMembership (V * D) := by linarith [(hradImpl (V * D)).1]
    have hK0 : 0 ≤ K := by positivity
    have hHL : 0 ≤ H * L := by positivity
    calc idealMembership (V * D) ^ e ≤ (K * (H * L) ^ (2 * d)) ^ e := Real.rpow_le_rpow hr0 hbound he0.le
      _ = K ^ e * (H * L) ^ ε := by
        rw [Real.mul_rpow hK0 (pow_nonneg hHL _), ← Real.rpow_natCast, ← Real.rpow_mul hHL]
        congr 2
        rw [he]; push_cast; field_simp
  have hB0 : 0 ≤ max BtImpl 0 := le_max_right _ _
  have hIdealMembershipIdentity_4 : 0 ≤ idealMembership V := by linarith [(hradImpl V).1]
  have hm0 : 0 ≤ min (idealMembership D) √|(D : ℝ)| * S ^ (d - 2) := by
    have : 0 ≤ min (idealMembership D) √|(D : ℝ)| := le_min (by linarith [(hradImpl D).1]) (Real.sqrt_nonneg _)
    positivity
  have hIdealMembershipEqRpowNonneg : 0 ≤ idealMembership (V * D) ^ e := Real.rpow_nonneg (by linarith [(hradImpl (V * D)).1]) _
  have hT' : H1 ^ (d - 2) ≤ max BtImpl 0 * idealMembership V * (min (idealMembership D) √|(D : ℝ)| * S ^ (d - 2)) *
      idealMembership (V * D) ^ e := by
    calc H1 ^ (d - 2) ≤ BtImpl * idealMembership V * min (idealMembership D) √|(D : ℝ)| * S ^ (d - 2) * idealMembership (V * D) ^ e := hT
      _ = BtImpl * (idealMembership V * (min (idealMembership D) √|(D : ℝ)| * S ^ (d - 2)) * idealMembership (V * D) ^ e) := by ring
      _ ≤ max BtImpl 0 * (idealMembership V * (min (idealMembership D) √|(D : ℝ)| * S ^ (d - 2)) * idealMembership (V * D) ^ e) := by
        gcongr
        exact le_max_left _ _
      _ = _ := by ring
  have hH0 : 0 ≤ H := by linarith
  calc H ^ (d - 2) ≤ (((d : ℝ) + 1) * H1) ^ (d - 2) := pow_le_pow_left₀ hH0 hAddEqBy_66 _
    _ = ((d : ℝ) + 1) ^ (d - 2) * H1 ^ (d - 2) := mul_pow _ _ _
    _ ≤ ((d : ℝ) + 1) ^ (d - 2) * (max BtImpl 0 * idealMembership V * (√cs * ch ^ (2 * d - 3) * L ^ (2 * d - 3)) *
        (K ^ e * (H * L) ^ ε)) := by
      gcongr ((d : ℝ) + 1) ^ (d - 2) * ?_
      exact hT'.trans (by gcongr)
    _ = ((d : ℝ) + 1) ^ (d - 2) * max BtImpl 0 * (√cs * ch ^ (2 * d - 3)) * K ^ e * idealMembership V *
        L ^ (2 * d - 3) * (H * L) ^ ε := by ring

end Arithmetic.MilnorWood.CoversAndRothBounds
