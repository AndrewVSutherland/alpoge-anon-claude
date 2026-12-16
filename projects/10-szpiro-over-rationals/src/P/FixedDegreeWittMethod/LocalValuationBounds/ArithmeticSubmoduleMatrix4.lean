module
public import P.FixedDegreeWittMethod.LocalValuationBounds.BoundedDegree2
public import P.FixedDegreeWittMethod.LocalValuationBounds.ArithmeticSubmoduleMatrix3

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.Loc
open NumberField IsDedekindDomain Arithmetic.WittVectorMethod.Core

variable {L : Type} [Field L] [NumberField L]

theorem powBoundInProof_1580 {c : WithZero (Multiplicative ℤ)} (hc : c ≤ 1) {k l : ℕ}
    (h : l ≤ k) : c ^ k ≤ c ^ l := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  exact mul_le_of_le_one_right' (pow_le_one' hc d)

theorem xEqZero_48 {x c : WithZero (Multiplicative ℤ)} (hc : c < 1)
    (h : ∀ a : ℕ, x ≤ c ^ a) : x = 0 := by
  by_contra hx
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hx (le_antisymm (by simpa using h 1) zero_le')
  have hl : WithZero.log c < 0 := by
    rw [← WithZero.exp_lt_exp, WithZero.exp_log hc0, WithZero.exp_zero]
    exact hc
  obtain ⟨a, mvPowerSeriesSlice⟩ : ∃ a : ℕ, a = (-WithZero.log x).toNat + 1 := ⟨_, rfl⟩
  have ha := h a
  rw [← WithZero.exp_log hx, ← WithZero.exp_log hc0, ← WithZero.exp_nsmul, WithZero.exp_le_exp,
    nsmul_eq_mul] at ha
  have hb : (a : ℤ) * WithZero.log c ≤ -(a : ℤ) := by nlinarith
  omega

theorem valuationLeOne_3 (w : PrImpl L) (k : ℕ) : w.valuation L (k : L) ≤ 1 := by
  rw [← map_natCast (algebraMap (𝓞 L) L) k]
  exact HeightOneSpectrum.valuation_le_one (K := L) w _

theorem asIdealEqAlgebraMap (w : PrImpl L) {z : L} (hz : w.valuation L z ≤ 1) :
    ∃ s x : 𝓞 L, s ∉ w.asIdeal ∧ algebraMap (𝓞 L) L s * z = algebraMap (𝓞 L) L x := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) z
  have hb0Impl : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbL : algebraMap (𝓞 L) L b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).2 hb0Impl
  have hvb : w.intValuation b ≠ 0 := by
    rw [← HeightOneSpectrum.valuation_of_algebraMap (K := L)]
    exact (Valuation.ne_zero_iff _).2 hbL
  have differentiableOnEqExp : WithZero.log (w.intValuation b) ≤ 0 := by
    rw [← WithZero.exp_le_exp, WithZero.exp_log hvb, WithZero.exp_zero]
    exact w.intValuation_le_one b
  set k : ℕ := (-WithZero.log (w.intValuation b)).toNat with hLogHeight_12
  have hk : w.intValuation b = WithZero.exp (-(k : ℤ)) := by
    have e : -(k : ℤ) = WithZero.log (w.intValuation b) := by omega
    rw [e, WithZero.exp_log hvb]
  have hbkImpl : b ∈ w.asIdeal ^ k := (w.intValuation_le_pow_iff_mem b k).1 hk.le
  have hPowEqHcard : b ∉ w.asIdeal ^ (k + 1) := by
    intro h
    have h2 := (w.intValuation_le_pow_iff_mem b (k + 1)).2 h
    rw [hk, WithZero.exp_le_exp] at h2
    omega
  have hak : a ∈ w.asIdeal ^ k := by
    apply (w.intValuation_le_pow_iff_mem a k).1
    have e : algebraMap (𝓞 L) L a = algebraMap (𝓞 L) L a / algebraMap (𝓞 L) L b * algebraMap (𝓞 L) L b :=
      (div_mul_cancel₀ _ hbL).symm
    have h3 : w.valuation L (algebraMap (𝓞 L) L a) ≤ w.valuation L (algebraMap (𝓞 L) L b) := by
      rw [e, map_mul]
      exact mul_le_of_le_one_left' hz
    rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap] at h3
    exact h3.trans hk.le
  obtain ⟨J, hJImpl⟩ : w.asIdeal ^ k ∣ Ideal.span {b} :=
    Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hbkImpl)
  have hValuePos_35 : ¬ J ≤ w.asIdeal := by
    intro hle
    apply hPowEqHcard
    have h4 : Ideal.span {b} ≤ w.asIdeal ^ (k + 1) := by
      rw [hJImpl, pow_succ]
      exact Ideal.mul_mono_right hle
    exact (Ideal.span_singleton_le_iff_mem _).1 h4
  obtain ⟨s, hsJImpl, hMulMemAdjoin⟩ := SetLike.not_le_iff_exists.1 hValuePos_35
  have hmem : a * s ∈ Ideal.span {b} := by
    rw [hJImpl]
    exact Ideal.mul_mem_mul hak hsJImpl
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.1 hmem
  refine ⟨s, x, hMulMemAdjoin, ?_⟩
  rw [← mul_div_assoc, div_eq_iff hbL, ← map_mul, ← map_mul, mul_comm s a, ← hx]

theorem toLinearMapEqSub (γ : L ≃ₐ[ℚ] L) (x : L) :
    (γ.toLinearMap - 1 : Module.End ℚ L) x = γ x - x := by
  simp

theorem valuationLeC (w : PrImpl L) (γ : L ≃ₐ[ℚ] L) {c : WithZero (Multiplicative ℤ)}
    (hc : c < 1) (h : ∀ y : 𝓞 L, w.valuation L (γ (algebraMap (𝓞 L) L y) - algebraMap (𝓞 L) L y) ≤ c)
    {z : L} (hz : w.valuation L z ≤ 1) : w.valuation L (γ z - z) ≤ c := by
  obtain ⟨s, x, hs, heightLeFinrank⟩ := asIdealEqAlgebraMap w hz
  set S := algebraMap (𝓞 L) L s with hS
  set X := algebraMap (𝓞 L) L x with hX
  have hvSImpl : w.valuation L S = 1 := (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := L) w (r := s)).2 hs
  have hValuationIdentity_116 : w.valuation L (γ S) = 1 := by
    rw [← hvSImpl]
    apply Valuation.map_eq_of_sub_lt
    rw [hvSImpl]
    exact (h s).trans_lt hc
  have hS0 : S ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hvSImpl]; exact one_ne_zero)
  have hValuationDistinct_55 : γ S ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hValuationIdentity_116]; exact one_ne_zero)
  have maxNonnegative_9 : z = X / S := by
    rw [eq_div_iff hS0, mul_comm]
    exact heightLeFinrank
  have key : (γ z - z) * (S * γ S) = (γ X - X) * S - X * (γ S - S) := by
    rw [maxNonnegative_9, map_div₀]
    field_simp
    ring
  have hvImpl : w.valuation L (γ z - z) = w.valuation L ((γ X - X) * S - X * (γ S - S)) := by
    rw [← key, map_mul, map_mul, hvSImpl, hValuationIdentity_116, mul_one, mul_one]
  rw [hvImpl]
  apply Valuation.map_sub_le
  · rw [map_mul, hvSImpl, mul_one]
    exact h x
  · rw [map_mul]
    exact (mul_le_of_le_one_left' (HeightOneSpectrum.valuation_le_one (K := L) w x)).trans (h s)

theorem valuationBound_93 (w : PrImpl L) {q : ℕ} (hw : Over w q) (γ : L ≃ₐ[ℚ] L) {a : ℕ}
    (h : ∀ z : L, w.valuation L z ≤ 1 → w.valuation L (γ z - z) ≤ w.valuation L (q : L) ^ a)
    (k : ℕ) {z : L} (hz : w.valuation L z ≤ 1) :
    w.valuation L (((γ.toLinearMap - 1 : Module.End ℚ L) ^ k) z) ≤ w.valuation L (q : L) ^ (k * a) := by
  induction k with
  | zero => simpa using hz
  | succ k ih =>
    have hq0Impl : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
    set x := ((γ.toLinearMap - 1 : Module.End ℚ L) ^ k) z with hx
    set Q : L := (q : L) ^ (k * a) with hQ
    have hAevalGtElim : Q ≠ 0 := pow_ne_zero _ hq0Impl
    have hValuationLtOne_3 : w.valuation L Q = w.valuation L (q : L) ^ (k * a) := map_pow _ _ _
    have hValuationDistinct_58 : w.valuation L Q ≠ 0 := (Valuation.ne_zero_iff _).2 hAevalGtElim
    have hu : w.valuation L (x / Q) ≤ 1 := by
      rw [map_div₀, div_eq_mul_inv, ← mul_inv_cancel₀ hValuationDistinct_58]
      have hxv := ih
      rw [hValuationLtOne_3] at hValuationDistinct_58 ⊢
      gcongr
    have hEvalEqEvalMapAlgebraMap : γ Q = Q := by simp [hQ]
    have hdmemInProof : γ x - x = Q * (γ (x / Q) - x / Q) := by
      rw [map_div₀, hEvalEqEvalMapAlgebraMap]
      field_simp
    rw [pow_succ', Module.End.mul_apply, toLinearMapEqSub, hdmemInProof, map_mul, hValuationLtOne_3, Nat.succ_mul, pow_add]
    gcongr
    exact h _ hu

theorem rangeEqY (γ : L ≃ₐ[ℚ] L) {n : ℕ} (hn : γ ^ n = 1) (y : L) :
    ∑ j ∈ Finset.range (n + 1), n.choose j • ((γ.toLinearMap - 1 : Module.End ℚ L) ^ j) y = y := by
  have hpowImpl : ∀ k : ℕ, (γ.toLinearMap : Module.End ℚ L) ^ k = (γ ^ k).toLinearMap := by
    intro k
    induction k with
    | zero => ext x; simp
    | succ k ih => ext x; rw [pow_succ, Module.End.mul_apply, ih, pow_succ]; simp
  have h1 : ((γ.toLinearMap - 1 : Module.End ℚ L) + 1) ^ n = 1 := by
    rw [sub_add_cancel, hpowImpl, hn]
    ext x
    simp
  rw [(Commute.one_right (γ.toLinearMap - 1 : Module.End ℚ L)).add_pow n] at h1
  have h2 := LinearMap.congr_fun h1 y
  have h3 : ∀ j : ℕ, ((γ.toLinearMap - 1 : Module.End ℚ L) ^ j) ((n.choose j : L) * y) =
      (n.choose j : L) * ((γ.toLinearMap - 1 : Module.End ℚ L) ^ j) y := fun j => by
    rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  simpa [LinearMap.sum_apply, Module.End.natCast_apply, h3] using h2

theorem valuationBound_89 (w : PrImpl L) {q : ℕ} (hw : Over w q) (γ : L ≃ₐ[ℚ] L) {a : ℕ}
    (ha : padicValNat q (Nat.card (L ≃ₐ[ℚ] L)) + 1 ≤ a)
    (h : ∀ z : L, w.valuation L z ≤ 1 → w.valuation L (γ z - z) ≤ w.valuation L (q : L) ^ a)
    {z : L} (hz : w.valuation L z ≤ 1) : w.valuation L (γ z - z) ≤ w.valuation L (q : L) ^ (a + 1) := by
  set n := Nat.card (L ≃ₐ[ℚ] L) with hn
  set c := w.valuation L (q : L) with hCEqAdd
  set δ : Module.End ℚ L := γ.toLinearMap - 1 with hδ
  have hq0Impl : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
  have hc0 : c ≠ 0 := (Valuation.ne_zero_iff _).2 hq0Impl
  have hc1 : c ≤ 1 := valuationLeOne_3 w q
  have hn0Impl : n ≠ 0 := Nat.card_pos.ne'
  obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero hn0Impl
  have hidImpl := rangeEqY γ (pow_card_eq_one' (G := L ≃ₐ[ℚ] L)) z
  rw [← hn, hn', Finset.sum_range_succ', Finset.sum_range_succ'] at hidImpl
  simp only [Nat.choose_zero_right, pow_zero, Module.End.one_apply, one_smul, zero_add, pow_one,
    Nat.choose_one_right] at hidImpl
  rw [← hn'] at hidImpl
  have hnd : n • δ z = -∑ j ∈ Finset.range n', n.choose (j + 1 + 1) • (δ ^ (j + 1 + 1)) z := by
    rw [hδ]
    linear_combination hidImpl
  have factorialInProof_189 : w.valuation L (∑ j ∈ Finset.range n', n.choose (j + 1 + 1) • (δ ^ (j + 1 + 1)) z) ≤
      c ^ (2 * a) := by
    apply Valuation.map_sum_le
    intro j _
    rw [nsmul_eq_mul, map_mul]
    refine (mul_le_of_le_one_left' (valuationLeOne_3 w _)).trans ?_
    refine (valuationBound_93 w hw γ h (j + 1 + 1) hz).trans ?_
    exact powBoundInProof_1580 hc1 (by nlinarith)
  have hm : w.valuation L (n : L) = c ^ padicValNat q n := valuationIdentity_31 hw hn0Impl
  have h3 : c ^ padicValNat q n * w.valuation L (δ z) ≤ c ^ padicValNat q n * c ^ (a + 1) := by
    have e : c ^ padicValNat q n * w.valuation L (δ z) =
        w.valuation L (∑ j ∈ Finset.range n', n.choose (j + 1 + 1) • (δ ^ (j + 1 + 1)) z) := by
      rw [← hm, ← map_mul, ← nsmul_eq_mul, hnd, Valuation.map_neg]
    rw [e, ← pow_add]
    exact factorialInProof_189.trans (powBoundInProof_1580 hc1 (by omega))
  have hcmImpl : c ^ padicValNat q n ≠ 0 := pow_ne_zero _ hc0
  have h4 : w.valuation L (δ z) ≤ c ^ (a + 1) :=
    calc w.valuation L (δ z) = (c ^ padicValNat q n)⁻¹ * (c ^ padicValNat q n * w.valuation L (δ z)) := by
          rw [inv_mul_cancel_left₀ hcmImpl]
      _ ≤ (c ^ padicValNat q n)⁻¹ * (c ^ padicValNat q n * c ^ (a + 1)) := by gcongr
      _ = c ^ (a + 1) := inv_mul_cancel_left₀ hcmImpl _
  rw [hδ, toLinearMapEqSub] at h4
  exact h4

end Arithmetic.WittVectorMethod.Loc

open NumberField IsDedekindDomain Arithmetic.WittVectorMethod.Core Arithmetic.WittVectorMethod.Loc in
theorem Arithmetic.WittVectorMethod.Loc.arithmeticSubmoduleMatrix_51 : Arithmetic.WittVectorMethod.Loc.NumberFieldIsGaloisCondition_31 := by
  intro L _ _ _ w q γ hw hγ
  by_contra hcon
  push_neg at hcon
  apply hγ
  set m := padicValNat q (Nat.card (L ≃ₐ[ℚ] L))
  set c := w.valuation L (q : L) with hCEqAdd
  have hc1 : c < 1 := by
    rw [hCEqAdd, ← map_natCast (algebraMap (𝓞 L) L) q]
    exact (w.valuation_lt_one_iff_mem (q : 𝓞 L)).2 hw.2
  have h0 : ∀ y : 𝓞 L, w.valuation L (γ (algebraMap (𝓞 L) L y) - algebraMap (𝓞 L) L y) ≤ c ^ (m + 1) := by
    intro y
    have hy := hcon (algebraMap (𝓞 L) L y) (RingOfIntegers.isIntegral_coe y)
    unfold WithTopCondition at hy
    rwa [← Nat.cast_succ, zpow_natCast, map_pow] at hy
  have hcmImpl : c ^ (m + 1) < 1 :=
    (powBoundInProof_1580 hc1.le (Nat.le_add_left 1 m)).trans_lt (by rwa [pow_one])
  have hallImpl : ∀ a, m + 1 ≤ a → ∀ z : L, w.valuation L z ≤ 1 → w.valuation L (γ z - z) ≤ c ^ a := by
    intro a ha
    induction a, ha using Nat.le_induction with
    | base => exact fun z hz => valuationLeC w γ hcmImpl h0 hz
    | succ a ha ih => exact fun z hz => valuationBound_89 w hw γ ha ih hz
  have hfix : ∀ y : 𝓞 L, γ (algebraMap (𝓞 L) L y) = algebraMap (𝓞 L) L y := by
    intro y
    have hvImpl : w.valuation L (γ (algebraMap (𝓞 L) L y) - algebraMap (𝓞 L) L y) = 0 := by
      refine xEqZero_48 hc1 fun a => ?_
      refine (hallImpl (a + (m + 1)) (Nat.le_add_left _ _) _
        (HeightOneSpectrum.valuation_le_one (K := L) w y)).trans ?_
      exact powBoundInProof_1580 hc1.le (Nat.le_add_right _ _)
    exact sub_eq_zero.1 ((Valuation.zero_iff _).1 hvImpl)
  ext z
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) z
  rw [map_div₀, hfix, hfix, AlgEquiv.one_apply]
