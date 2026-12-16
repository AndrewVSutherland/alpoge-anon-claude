module
public import P.GaloisPrimeEstimates.ProfileRealization.SrcCompatAevalIffTgtData
public import P.GaloisPrimeEstimates.ParameterInequalities.EvalGtNcardConditionMono

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

namespace CastHomCompZsmulZeroTheory

theorem logBound_117 (T : Finset Nat.Primes) {m : ℕ} (hm : m ≠ 0)
    (hT : ∀ P ∈ T, (P : ℕ) ∣ m) : ∑ P ∈ T, Real.log (P : ℕ) ≤ Real.log m := by
  classical
  have hprodImpl : ∏ P ∈ T, (P : ℕ) ∣ m := by
    have h := Finset.prod_primes_dvd (s := T.map ⟨Subtype.val, Subtype.val_injective⟩) m
      (fun a ha => by
        obtain ⟨P, -, rfl⟩ := Finset.mem_map.1 ha
        exact P.2.prime)
      (fun a ha => by
        obtain ⟨P, hP, rfl⟩ := Finset.mem_map.1 ha
        exact hT P hP)
    calc ∏ P ∈ T, (P : ℕ) = ∏ p ∈ T.map ⟨Subtype.val, Subtype.val_injective⟩, p :=
          (Finset.prod_map T ⟨Subtype.val, Subtype.val_injective⟩ fun x => x).symm
      _ ∣ m := h
  have hle : ∏ P ∈ T, (P : ℕ) ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hprodImpl
  have hpos : ∀ P ∈ T, ((P : ℕ) : ℝ) ≠ 0 := fun P _ => by exact_mod_cast P.2.ne_zero
  rw [← Real.log_prod hpos]
  apply Real.log_le_log
  · exact Finset.prod_pos fun P _ => by exact_mod_cast P.2.pos
  · exact_mod_cast hle

theorem neZeroPowNeZeroDvd (P : Nat.Primes) (k : ℕ) (x : ZMod ((P : ℕ) ^ k)) (hx : ¬ IsUnit x) :
    (P : ℕ) ∣ x.val := by
  have : NeZero ((P : ℕ) ^ k) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime] at hx
  by_contra hd
  exact hx (Nat.Coprime.pow_right _ (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd P.2).2 hd)))

theorem normLeFinrank_5 {L : Type} [Field L] [NumberField L] {a : 𝓞 L} {Hn : ℝ} (hH : NumberField.house (a : L) ≤ Hn) :
    ((Algebra.norm ℤ a).natAbs : ℝ) ≤ Hn ^ Module.finrank ℚ L := by
  have hd : 0 < Module.finrank ℚ L := Module.finrank_pos
  have hNeInProof : Nonempty (L →+* ℂ) := by
    rw [← Fintype.card_pos_iff, NumberField.Embeddings.card]
    exact hd
  obtain ⟨σ⟩ := hNeInProof
  have h1 := NumberField.norm_norm_le_norm_mul_house_pow (a : L) σ
  have h2 : ‖σ (a : L)‖ ≤ NumberField.house (a : L) := NumberField.norm_embedding_le_house _ σ
  have h0 : 0 ≤ NumberField.house (a : L) := NumberField.house_nonneg _
  have h3 : ((Algebra.norm ℤ a).natAbs : ℝ) = ‖Algebra.norm ℚ (a : L)‖ := by
    rw [← Algebra.coe_norm_int, ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_intCast, Nat.cast_natAbs,
      Int.cast_abs]
  rw [h3]
  calc ‖Algebra.norm ℚ (a : L)‖ ≤ ‖σ (a : L)‖ * NumberField.house (a : L) ^ (Module.finrank ℚ L - 1) := h1
    _ ≤ NumberField.house (a : L) * NumberField.house (a : L) ^ (Module.finrank ℚ L - 1) := by gcongr
    _ = NumberField.house (a : L) ^ Module.finrank ℚ L := by
      rw [← pow_succ']
      congr 1
      omega
    _ ≤ Hn ^ Module.finrank ℚ L := by gcongr

end CastHomCompZsmulZeroTheory

namespace PairMemDomUpperData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

section attachInProof
variable {P : Nat.Primes} (hP : P ∈ w.submoduleAddSubmonoid)
include hP

theorem spanIdentity_12 (n : ℕ) (a : 𝓞 L) : w.fractionRingAlgebraMap P n a = w.primesZMod P hP n a := by
  simp [fractionRingAlgebraMap, hP]

theorem mulIdentity_25 (n : ℕ) (a b : 𝓞 L) : w.fractionRingAlgebraMap P n (a * b) = w.fractionRingAlgebraMap P n a * w.fractionRingAlgebraMap P n b := by
  rw [w.spanIdentity_12 hP, w.spanIdentity_12 hP, w.spanIdentity_12 hP, map_mul]

theorem derivativeEqNatDegree (n : ℕ) : w.fractionRingAlgebraMap P n 1 = 1 := by
  rw [w.spanIdentity_12 hP, map_one]

theorem zModIdentity_29 (n : ℕ) (k : ℤ) : w.fractionRingAlgebraMap P n (k : 𝓞 L) = (k : ZMod ((P : ℕ) ^ n)) := by
  rw [w.spanIdentity_12 hP, map_intCast]

theorem zModIdentity_24 (n k : ℕ) : w.fractionRingAlgebraMap P n (k : 𝓞 L) = (k : ZMod ((P : ℕ) ^ n)) := by
  rw [w.spanIdentity_12 hP, map_natCast]

theorem zModIdentity_19 {j n : ℕ} (hj : j ≤ n) (a : 𝓞 L) :
    ZMod.castHom (pow_dvd_pow (P : ℕ) hj) (ZMod ((P : ℕ) ^ j)) (w.fractionRingAlgebraMap P n a) = w.fractionRingAlgebraMap P j a := by
  rw [w.spanIdentity_12 hP, w.spanIdentity_12 hP]
  induction n, hj using Nat.le_induction with
  | base => rw [ZMod.castHom_apply, ZMod.cast_id]
  | succ m hjm ih =>
    have : NeZero ((P : ℕ) ^ (m + 1)) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have h1 : (P : ℕ) ^ j ∣ (P : ℕ) ^ m := pow_dvd_pow _ hjm
    have h2 : (P : ℕ) ^ m ∣ (P : ℕ) ^ (m + 1) := pow_dvd_pow _ (Nat.le_succ m)
    rw [← ZMod.castHom_comp h1 h2, RingHom.comp_apply, ZMod.castHom_apply (h := h2), ← ZMod.natCast_val,
      w.primesInProof_2 P hP m a]
    exact ih

theorem existsIsUnit (β : L ≃ₐ[ℚ] L) (n : ℕ) : ∃ j, IsUnit (w.fractionRingAlgebraMap P n (w.linearIndependentMemSubmodule β j)) := by
  classical
  by_contra hNeInProof
  push Not at hNeInProof
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨j⟩ : Nonempty w.D := (w.linearIndependentMemSubmodule β).index_nonempty
    apply hNeInProof j
    have : NeZero ((P : ℕ) ^ 0) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    rw [← ZMod.natCast_zmod_val (w.fractionRingAlgebraMap P 0 (w.linearIndependentMemSubmodule β j)), ZMod.isUnit_iff_coprime]
    exact (Nat.coprime_one_right _ : Nat.Coprime _ 1)
  · have key : ∀ j, w.fractionRingAlgebraMap P 1 (w.linearIndependentMemSubmodule β j) = 0 := by
      intro j
      have : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
      rw [← w.zModIdentity_19 hP (j := 1) hn, ZMod.castHom_apply, ← ZMod.natCast_val, ZMod.natCast_eq_zero_iff,
        pow_one]
      exact CastHomCompZsmulZeroTheory.neZeroPowNeZeroDvd P n _ (hNeInProof j)
    have h1 : w.fractionRingAlgebraMap P 1 (1 : 𝓞 L) = 0 := by
      rw [← (w.linearIndependentMemSubmodule β).sum_repr 1, map_sum]
      exact Finset.sum_eq_zero fun j _ => by rw [map_zsmul, key j, zsmul_zero]
    have : Fact (1 < (P : ℕ) ^ 1) := ⟨by rw [pow_one]; exact P.2.one_lt⟩
    exact one_ne_zero ((w.derivativeEqNatDegree hP 1).symm.trans h1)

theorem iffNeZeroPowNeZero (a : 𝓞 L) : w.ι P hP a = 0 ↔ w.fractionRingAlgebraMap P 1 a = 0 := by
  have : NeZero ((P : ℕ) ^ 1) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  rw [w.hPrimesZModIdentity P hP a, w.spanIdentity_12 hP, CharP.cast_eq_zero_iff (AlgebraicClosureZMod P) (P : ℕ)]
  constructor
  · intro h
    have hlt : (w.primesZMod P hP 1 a).val < (P : ℕ) := by simpa using ZMod.val_lt (w.primesZMod P hP 1 a)
    exact (ZMod.val_eq_zero _).1 (Nat.eq_zero_of_dvd_of_lt h hlt)
  · intro h
    simp [h]

theorem idealIdentity_58 : Ideal.absNorm (RingHom.ker (w.primesZMod P hP 1)) = (P : ℕ) := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply,
    Nat.card_congr (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective (w.primesZMod P hP 1))).toEquiv,
    Nat.card_zmod, pow_one]

theorem normDivisibility {a : 𝓞 L} (h : w.fractionRingAlgebraMap P 1 a = 0) : ((P : ℕ) : ℤ) ∣ Algebra.norm ℤ a := by
  have hmem : a ∈ RingHom.ker (w.primesZMod P hP 1) := by
    rw [RingHom.mem_ker, ← w.spanIdentity_12 hP]
    exact h
  have hd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hmem)
  rw [w.idealIdentity_58 hP, Ideal.absNorm_span_singleton] at hd
  exact Int.natCast_dvd.2 hd

end attachInProof

theorem cardNeZero_2 {ω : TotalDegreeRegularCondition} (hω : w.subalgebraInProof ω) {a : 𝓞 L} (ha : a ≠ 0) {Hn : ℝ}
    (hH : NumberField.house (a : L) ≤ Hn) (h1 : 1 ≤ Hn) :
    ω.EvalGtNcardCondition ((Fintype.card w.D : ℝ) * Real.log Hn / ω.Λ) fun P => ∀ hP : P ∈ w.submoduleAddSubmonoid, w.ι P hP a ≠ 0 := by
  classical
  unfold TotalDegreeRegularCondition.EvalGtNcardCondition
  suffices key : ∀ T : Finset Nat.Primes, (∀ P ∈ T, P ∈ ω.S ∧ ¬ ∀ hP : P ∈ w.submoduleAddSubmonoid, w.ι P hP a ≠ 0) →
      ∑ P ∈ T, ω.w P ≤ (Fintype.card w.D : ℝ) * Real.log Hn / ω.Λ by
    convert key (ω.S.filter fun P => ¬ ∀ hP : P ∈ w.submoduleAddSubmonoid, w.ι P hP a ≠ 0) fun P hP => Finset.mem_filter.1 hP
  intro T hEqInProof_35
  have inlInr : (Algebra.norm ℤ a).natAbs ≠ 0 := by
    rw [Ne, Int.natAbs_eq_zero, Algebra.norm_eq_zero_iff]
    exact ha
  have hdvd : ∀ P ∈ T, (P : ℕ) ∣ (Algebra.norm ℤ a).natAbs := by
    intro P hPdimT
    obtain ⟨-, hUnivGtGood⟩ := hEqInProof_35 P hPdimT
    push Not at hUnivGtGood
    obtain ⟨hP, h0⟩ := hUnivGtGood
    exact Int.natCast_dvd.1 (w.normDivisibility hP ((w.iffNeZeroPowNeZero hP a).1 h0))
  have differentiableOnEqExp := CastHomCompZsmulZeroTheory.logBound_117 T inlInr hdvd
  have hcard : Fintype.card w.D = Module.finrank ℚ L := by
    rw [← Module.finrank_eq_card_basis w.ω, NumberField.RingOfIntegers.rank]
  have hpos : (0 : ℝ) < ((Algebra.norm ℤ a).natAbs : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero inlInr
  have hLogBound_38 : Real.log ((Algebra.norm ℤ a).natAbs : ℝ) ≤ (Fintype.card w.D : ℝ) * Real.log Hn := by
    rw [hcard, ← Real.log_pow]
    exact Real.log_le_log hpos (CastHomCompZsmulZeroTheory.normLeFinrank_5 hH)
  calc ∑ P ∈ T, ω.w P ≤ ∑ P ∈ T, Real.log (P : ℕ) / ω.Λ :=
        Finset.sum_le_sum fun P hP => ω.addLeCard_3 P (hEqInProof_35 P hP).1
    _ = (∑ P ∈ T, Real.log (P : ℕ)) / ω.Λ := by rw [Finset.sum_div]
    _ ≤ (Fintype.card w.D : ℝ) * Real.log Hn / ω.Λ := by
      apply div_le_div_of_nonneg_right _ ω.hValuePos_5.le
      exact differentiableOnEqExp.trans hLogBound_38

end PairMemDomUpperData

end ZeroFreeHalfPlane.Field.QuantitativeImpl
