module
public import P.FaltingsHeightBounds.HeightConjectureDefs.NumberFieldHeightCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.MatrixPrimesCondition

open IsDedekindDomain NumberField

theorem isAbovePlaceW {L L' L'' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Field L''] [NumberField L''] [Algebra L L'] [Algebra L' L''] [Algebra L L'']
    [IsScalarTower L L' L''] {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')}
    {w'' : HeightOneSpectrum (𝓞 L'')} (h : IsAbovePlace w w') (h' : IsAbovePlace w' w'') :
    IsAbovePlace w w'' := by
  intro c
  rw [IsScalarTower.algebraMap_apply L L' L'' c]
  exact (h' _).trans (h c)

theorem wIffValuation {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')}
    (h : IsAbovePlace w w') (x : L) :
    w'.valuation L' (algebraMap L L' x) ≤ 1 ↔ w.valuation L x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  have hx' : algebraMap L L' x ≠ 0 := by simpa using hx
  rw [← not_lt, ← not_lt, Valuation.one_lt_val_iff _ hx, Valuation.one_lt_val_iff _ hx',
    ← map_inv₀]
  exact not_congr (h x⁻¹)

theorem placeOrderIdentity_10 {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')}
    (h : IsAbovePlace w w') {π : L} (hπ : w.valuation L π = WithZero.exp (-1 : ℤ)) (x : L) :
    placeOrder w' (algebraMap L L' x) = placeOrder w x * placeOrder w' (algebraMap L L' π) := by
  by_cases hx : x = 0
  · simp [hx, placeOrder]
  have hValueNeZero : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  set n := placeOrder w x with hn
  have hwx : w.valuation L x = WithZero.exp (-n) := by
    rw [hn, placeOrder, neg_neg, WithZero.exp_log]
    exact (Valuation.ne_zero_iff _).2 hx
  have hValuationEqWithZero_5 : w.valuation L (π ^ n) = WithZero.exp (-n) := by
    rw [map_zpow₀, hπ, ← WithZero.exp_zsmul]
    congr 1
    simp
  set u := x / π ^ n with hu
  have hwu : w.valuation L u = 1 := by
    rw [hu, map_div₀, hwx, hValuationEqWithZero_5, div_self WithZero.exp_ne_zero]
  have hle : w'.valuation L' (algebraMap L L' u) ≤ 1 :=
    (wIffValuation h u).2 hwu.le
  have hnlt : ¬ w'.valuation L' (algebraMap L L' u) < 1 := by
    rw [h u, hwu]
    exact lt_irrefl 1
  have hu1 : w'.valuation L' (algebraMap L L' u) = 1 := le_antisymm hle (not_lt.1 hnlt)
  have hXEqDivMulCancel : x = u * π ^ n := by rw [hu, div_mul_cancel₀ _ (zpow_ne_zero _ hValueNeZero)]
  have hvImpl : w'.valuation L' (algebraMap L L' x) = (w'.valuation L' (algebraMap L L' π)) ^ n := by
    rw [hXEqDivMulCancel, map_mul, map_zpow₀, map_mul, hu1, one_mul, map_zpow₀]
  rw [placeOrder, hvImpl, WithZero.log_zpow, placeOrder, smul_eq_mul]
  ring

theorem placeOrderIdentity_11 {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')}
    (h : IsAbovePlace w w') (x z : L) :
    placeOrder w' (algebraMap L L' x) * placeOrder w z =
      placeOrder w x * placeOrder w' (algebraMap L L' z) := by
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer L
  rw [placeOrderIdentity_10 h hπ x, placeOrderIdentity_10 h hπ z]
  ring

theorem logEqPlaceOrder {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (x : L) :
    Real.log (FinitePlace.mk w x) = -(placeOrder w x : ℝ) * Real.log (Ideal.absNorm w.asIdeal) := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding']
  by_cases hx : x = 0
  · subst hx; simp [placeOrder]
  · have hvImpl : w.valuation L x ≠ 0 := by simpa using hx
    obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.mp hvImpl
    have ha' : ((a : Multiplicative ℤ) :      WithZero (Multiplicative ℤ)) ≠ 0 := WithZero.coe_ne_zero
    rw [placeOrder, ← ha, WithZeroMulInt.toNNReal_neg_apply _ ha']
    simp [Real.log_zpow]
    exact Or.inl rfl

theorem idealNeValuation {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) :
    ((Ideal.absNorm w.asIdeal : ℕ) : L) ≠ 0 ∧
      w.valuation L ((Ideal.absNorm w.asIdeal : ℕ) : L) < 1 := by
  refine ⟨Nat.cast_ne_zero.mpr (by have := NumberField.HeightOneSpectrum.one_lt_absNorm w; omega), ?_⟩
  have h := (w.valuation_lt_one_iff_mem (K := L) ((Ideal.absNorm w.asIdeal : ℕ) : 𝓞 L)).mpr
    (Ideal.absNorm_mem _)
  simpa using h

theorem primeLtOne_2 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) : ∃ l : ℕ, l.Prime ∧ w.valuation L (l : L) < 1 := by
  have hN := Ideal.absNorm_mem w.asIdeal
  have inlInr : Ideal.absNorm w.asIdeal ≠ 0 := by have := NumberField.HeightOneSpectrum.one_lt_absNorm w; omega
  rw [← Nat.prod_primeFactorsList inlInr, Nat.cast_list_prod, ← Multiset.prod_coe] at hN
  obtain ⟨z, hz, hzw⟩ := (w.isPrime.multiset_prod_mem_iff_exists_mem _).1 hN
  rw [Multiset.mem_coe, List.mem_map] at hz
  obtain ⟨p, hp, rfl⟩ := hz
  refine ⟨p, Nat.prime_of_mem_primeFactorsList hp, ?_⟩
  have h := (w.valuation_lt_one_iff_mem (K := L) (p : 𝓞 L)).mpr hzw
  simpa using h

theorem padicValNatDvdFactorial (g δ l : ℕ) (hl : l.Prime) :
    l ^ (if δ < l then 0 else g * (2 * padicValNat l δ.factorial + 2)) ∣
      δ.factorial ^ (4 * g) := by
  split_ifs with h
  · simp
  · have hl' : l ≤ δ := by omega
    have := Fact.mk hl
    have hvImpl : 1 ≤ padicValNat l δ.factorial :=
      one_le_padicValNat_of_dvd (Nat.factorial_pos δ).ne' (Nat.dvd_factorial hl.pos hl')
    calc l ^ (g * (2 * padicValNat l δ.factorial + 2))
          ∣ l ^ (padicValNat l δ.factorial * (4 * g)) := pow_dvd_pow l (by nlinarith)
      _ = (l ^ padicValNat l δ.factorial) ^ (4 * g) := by rw [pow_mul]
      _ ∣ δ.factorial ^ (4 * g) := pow_dvd_pow_of_dvd pow_padicValNat_dvd _

theorem finitePlaceDistinct {L : Type} [Field L] [NumberField L] {ι : Type}
    [Fintype ι] (w : HeightOneSpectrum (𝓞 L)) (y : ι → L) (hy : y ≠ 0) :
    ∃ b, y b ≠ 0 ∧ (⨆ c, FinitePlace.mk w (y c)) = FinitePlace.mk w (y b) ∧
      ∀ c, w.valuation L (y c / y b) ≤ 1 := by
  obtain ⟨c₀, hc₀⟩ : ∃ c, y c ≠ 0 := by
    by_contra! h; exact hy (funext h)
  have : Nonempty ι := ⟨c₀⟩
  obtain ⟨b, hb⟩ := Finite.exists_max fun c => FinitePlace.mk w (y c)
  have key : ∀ z : L, FinitePlace.mk w z ≤ 1 ↔ w.valuation L z ≤ 1 := by
    intro z
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', ← NNReal.coe_one, NNReal.coe_le_coe]
    exact WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)
  have hpos : 0 < FinitePlace.mk w (y b) :=
    lt_of_lt_of_le (FinitePlace.pos_iff.mpr hc₀) (hb c₀)
  have hyb : y b ≠ 0 := FinitePlace.pos_iff.mp hpos
  refine ⟨b, hyb, le_antisymm (ciSup_le hb)
    (le_ciSup (f := fun c => FinitePlace.mk w (y c)) (Finite.bddAbove_range _) b), fun c => ?_⟩
  rw [← key, map_div₀]
  exact (div_le_one hpos).mpr (hb c)

theorem placeOrderIdentity {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) : placeOrder w (x * y) = placeOrder w x + placeOrder w y := by
  unfold placeOrder
  rw [map_mul, WithZero.log_mul ((map_ne_zero _).2 hx) ((map_ne_zero _).2 hy)]
  ring

theorem placeOrderIdentity_8 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) : placeOrder w (x / y) = placeOrder w x - placeOrder w y := by
  unfold placeOrder
  rw [map_div₀, WithZero.log_div ((map_ne_zero _).2 hx) ((map_ne_zero _).2 hy)]
  ring

theorem placeOrderIffValuation_2 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) {x : L} (hx : x ≠ 0) :
    0 ≤ placeOrder w x ↔ w.valuation L x ≤ 1 := by
  unfold placeOrder
  rw [neg_nonneg, WithZero.log_le_iff_le_exp ((map_ne_zero _).2 hx), WithZero.exp_zero]

theorem placeOrderIffValuation {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) {x : L} (hx : x ≠ 0) :
    0 < placeOrder w x ↔ w.valuation L x < 1 := by
  unfold placeOrder
  rw [neg_pos, WithZero.log_lt_iff_lt_exp ((map_ne_zero _).2 hx), WithZero.exp_zero]

theorem placeOrderNonneg_2 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) {n : ℕ} (hn : (n : L) ≠ 0) : 0 ≤ placeOrder w (n : L) := by
  rw [placeOrderIffValuation_2 w hn]
  have := w.valuation_le_one (K := L) (n : 𝓞 L)
  simpa using this

theorem logLeNormalizedLogAbs {L L'' : Type} [Field L] [NumberField L] [Field L'']
    [NumberField L''] [Algebra L L''] {w : HeightOneSpectrum (𝓞 L)}
    {w'' : HeightOneSpectrum (𝓞 L'')} (h : IsAbovePlace w w'') (a yb : L) (c : L'')
    (lE N₁ P : ℕ) (ha : a ≠ 0) (hyb : yb ≠ 0) (hc : c ≠ 0) (hLENeZero : lE ≠ 0) (hN₁ : N₁ ≠ 0)
    (hP : P ≠ 0) (hdvd : lE * N₁ ∣ P)
    (hint : w''.valuation L'' (algebraMap L L'' ((lE : L) * N₁ * a) /
      (c * algebraMap L L'' (yb ^ 2))) ≤ 1) :
    Real.log (FinitePlace.mk w a) - 2 * Real.log (FinitePlace.mk w yb) +
      Real.log (FinitePlace.mk w (P : L)) ≤ normalizedLogAbs w w'' c := by
  obtain ⟨q, hq⟩ := hdvd
  have hq0Impl : q ≠ 0 := by rintro rfl; simp at hq; exact hP hq
  have hCastNeZeroDistinct_15 : (lE : L) ≠ 0 := Nat.cast_ne_zero.2 hLENeZero
  have hCastNeZeroDistinct_13 : (N₁ : L) ≠ 0 := Nat.cast_ne_zero.2 hN₁
  have hqL : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hq0Impl
  obtain ⟨inlInr, hIdealEqBy_4⟩ := idealNeValuation w
  set N := Ideal.absNorm w.asIdeal with hXIdentity_2
  have hNN : N ≠ 0 := fun h0 => inlInr (by rw [h0]; simp)
  have hLogEqDivLeSelf : N ≠ 1 := fun h1 => by rw [h1] at hIdealEqBy_4; simp at hIdealEqBy_4
  have hN1 : 1 < N := by omega
  have hLogBound_38 : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN1)
  have hSqrtEqLeMulOfOneLeLeft : 0 < placeOrder w (N : L) := (placeOrderIffValuation w inlInr).2 hIdealEqBy_4
  have hAlgebraMapNeMapNeZero_15 : algebraMap L L'' (N : L) ≠ 0 := (map_ne_zero _).2 inlInr
  have hPlaceOrderEqBy : 0 < placeOrder w'' (algebraMap L L'' (N : L)) := by
    rw [placeOrderIffValuation w'' hAlgebraMapNeMapNeZero_15]
    exact (h _).2 hIdealEqBy_4
  have hnum : (lE : L) * N₁ * a ≠ 0 := mul_ne_zero (mul_ne_zero hCastNeZeroDistinct_15 hCastNeZeroDistinct_13) ha
  have hden : c * algebraMap L L'' (yb ^ 2) ≠ 0 :=
    mul_ne_zero hc ((map_ne_zero _).2 (pow_ne_zero _ hyb))
  have hι : algebraMap L L'' ((lE : L) * N₁ * a) ≠ 0 := (map_ne_zero _).2 hnum
  have h0 := (placeOrderIffValuation_2 w'' (div_ne_zero hι hden)).2 hint
  rw [placeOrderIdentity_8 w'' hι hden, placeOrderIdentity w'' hc ((map_ne_zero _).2 (pow_ne_zero _ hyb))]
    at h0
  have p1 := placeOrderIdentity_11 h ((lE : L) * N₁ * a) (N : L)
  have p2 := placeOrderIdentity_11 h (yb ^ 2) (N : L)
  rw [placeOrderIdentity w (mul_ne_zero hCastNeZeroDistinct_15 hCastNeZeroDistinct_13) ha, placeOrderIdentity w hCastNeZeroDistinct_15 hCastNeZeroDistinct_13] at p1
  have hy2 : placeOrder w (yb ^ 2) = 2 * placeOrder w yb := by
    rw [pow_two, placeOrderIdentity w hyb hyb]; ring
  rw [hy2] at p2
  have hP' : placeOrder w (P : L) = placeOrder w (lE : L) + placeOrder w (N₁ : L) +
      placeOrder w (q : L) := by
    rw [hq]; push_cast
    rw [placeOrderIdentity w (mul_ne_zero hCastNeZeroDistinct_15 hCastNeZeroDistinct_13) hqL, placeOrderIdentity w hCastNeZeroDistinct_15 hCastNeZeroDistinct_13]
  have hQMembership_3 := placeOrderNonneg_2 w hqL
  have hPL : (P : L) ≠ 0 := Nat.cast_ne_zero.2 hP
  rw [logEqPlaceOrder, logEqPlaceOrder, logEqPlaceOrder, hP']
  unfold normalizedLogAbs
  rw [← hXIdentity_2]
  set A := placeOrder w'' (algebraMap L L'' ((lE : L) * N₁ * a))
  set B := placeOrder w'' (algebraMap L L'' (yb ^ 2))
  set Cc := placeOrder w'' c
  set e := placeOrder w'' (algebraMap L L'' (N : L))
  set o := placeOrder w (N : L)
  have key : (Cc : ℝ) * o / e ≤ placeOrder w (lE : L) + placeOrder w (N₁ : L) +
      placeOrder w (q : L) + placeOrder w a - 2 * placeOrder w yb := by
    have he : (0 : ℝ) < e := by exact_mod_cast hPlaceOrderEqBy
    rw [div_le_iff₀ he]
    have h0Impl : (Cc : ℝ) ≤ A - B := by exact_mod_cast (by linarith : Cc ≤ A - B)
    have ho : (0 : ℝ) ≤ o := by exact_mod_cast hSqrtEqLeMulOfOneLeLeft.le
    have p1' : (A : ℝ) * o = (placeOrder w (lE : L) + placeOrder w (N₁ : L) +
        placeOrder w a) * e := by exact_mod_cast p1
    have p2' : (B : ℝ) * o = (2 * placeOrder w yb) * e := by exact_mod_cast p2
    have hq' : (0 : ℝ) ≤ placeOrder w (q : L) := by exact_mod_cast hQMembership_3
    nlinarith
  have := mul_le_mul_of_nonneg_right key hLogBound_38.le
  push_cast
  nlinarith

end Arithmetic.AbelianHeights.MatrixPrimesCondition
