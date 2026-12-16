import P.ArithmeticMiyaokaYau.FrameNormalForms.HeightTransfer

noncomputable section

open scoped NNReal

namespace Arithmetic.Parshin.SpecialisationHeights

namespace EmultiplicityLtTopEmultiplicityOfTheory

def toNatInProof_12 (n : ℕ∞) : ℝ≥0 := if n = ⊤ then 0 else 2⁻¹ ^ n.toNat

lemma toNatIdentity_11 (m n : ℕ∞) : toNatInProof_12 (m + n) = toNatInProof_12 m * toNatInProof_12 n := by
  induction m using ENat.recTopCoe with
  | top => simp [toNatInProof_12]
  | coe m =>
    induction n using ENat.recTopCoe with
    | top => simp [toNatInProof_12]
    | coe n =>
      simp only [toNatInProof_12, ← Nat.cast_add, ENat.natCast_ne_top, ite_false, ENat.toNat_natCast,
        pow_add]

lemma antitoneToNat : Antitone toNatInProof_12 := by
  intro m n h
  induction n using ENat.recTopCoe with
  | top => simp [toNatInProof_12]
  | coe n =>
    induction m using ENat.recTopCoe with
    | top => simp at h
    | coe m =>
      simp only [toNatInProof_12, ENat.natCast_ne_top, ite_false, ENat.toNat_natCast]
      exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by exact_mod_cast h)

lemma toNatLeOne (n : ℕ∞) : toNatInProof_12 n ≤ 1 := by
  simpa [toNatInProof_12] using antitoneToNat (zero_le : (0 : ℕ∞) ≤ n)

lemma toNatPos {n : ℕ∞} (hn : n ≠ ⊤) : 0 < toNatInProof_12 n := by
  simp [toNatInProof_12, hn]

lemma toNatStrictBound {m n : ℕ∞} (h : m < n) (hn : n ≠ ⊤) : toNatInProof_12 n < toNatInProof_12 m := by
  induction n using ENat.recTopCoe with
  | top => exact absurd rfl hn
  | coe n =>
    induction m using ENat.recTopCoe with
    | top => simp at h
    | coe m =>
      simp only [toNatInProof_12, ENat.natCast_ne_top, ite_false, ENat.toNat_natCast]
      exact pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) (by exact_mod_cast h)

def valuationInProof_58 {R : Type} [CommRing R] [IsDomain R] {p : R} (hp : Prime p) : Valuation R ℝ≥0 where
  toFun a := toNatInProof_12 (emultiplicity p a)
  map_zero' := by simp [toNatInProof_12, emultiplicity_zero_right]
  map_one' := by simp [toNatInProof_12, emultiplicity_of_one_right hp.not_isUnit]
  map_mul' a b := by simp only [emultiplicity_mul hp, toNatIdentity_11]
  map_add_le_max' a b := by
    refine (antitoneToNat min_le_emultiplicity_add).trans ?_
    rcases le_total (emultiplicity p a) (emultiplicity p b) with h | h
    · rw [min_eq_left h]; exact le_max_left _ _
    · rw [min_eq_right h]; exact le_max_right _ _

lemma valuationEqToNat {R : Type} [CommRing R] [IsDomain R] {p : R} (hp : Prime p) (a : R) :
    valuationInProof_58 hp a = toNatInProof_12 (emultiplicity p a) := rfl

end EmultiplicityLtTopEmultiplicityOfTheory

open EmultiplicityLtTopEmultiplicityOfTheory in
theorem isFractionRingDivSurjective_3 : IntegralCoreConditionCondition := by
  intro R M _ _ _ _ _ _ c hc
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) c
  have hb0Impl : b ≠ 0 := nonZeroDivisors.ne_zero hb
  obtain ⟨p, hp, hlt⟩ : ∃ p : R, Prime p ∧ emultiplicity p a < emultiplicity p b := by
    by_contra! h
    obtain ⟨d, rfl⟩ := (UniqueFactorizationMonoid.dvd_iff_emultiplicity_le hb0Impl).2 h
    refine hc ⟨d, ?_⟩
    rw [map_mul, mul_div_cancel_left₀]
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have hfin : ∀ s : R, s ≠ 0 → emultiplicity p s ≠ ⊤ := fun s hs =>
    (emultiplicity_lt_top.2 (FiniteMultiplicity.of_not_isUnit hp.not_isUnit hs)).ne
  have hS : nonZeroDivisors R ≤ (valuationInProof_58 hp).supp.primeCompl := by
    intro s hs
    rw [Ideal.mem_primeCompl_iff, Valuation.mem_supp_iff, valuationEqToNat]
    exact (toNatPos (hfin s (nonZeroDivisors.ne_zero hs))).ne'
  refine ⟨(valuationInProof_58 hp).extendToLocalization hS M, fun x => ?_, ?_⟩
  · rw [Valuation.extendToLocalization_apply_map_apply, valuationEqToNat]
    exact toNatLeOne _
  · rw [map_div₀, Valuation.extendToLocalization_apply_map_apply,
      Valuation.extendToLocalization_apply_map_apply, valuationEqToNat, valuationEqToNat,
      one_lt_div (toNatPos (hfin b hb0Impl))]
    exact toNatStrictBound hlt (hfin b hb0Impl)

end Arithmetic.Parshin.SpecialisationHeights
