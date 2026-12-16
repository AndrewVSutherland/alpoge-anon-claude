import P.AbcPolynomialMethod.NumberFieldPlaces.TowerConstants
import P.AbcPolynomialMethod.NumberFieldPlaces.AddCharZMod
import P.AbcPolynomialMethod.FinalStage.FinrankCastPos

section

noncomputable section
namespace ExplicitBounds.PadicNormAbsoluteValueTheory.mvPolynomialMatrix.NumberFieldFinitePlaceCondition_4
open NumberField IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]

theorem oneIdentity_165 (w : FinitePlace F) {m : ℕ} (h : ¬ primeAlgebraicNumbers.addCharZMod w ∣ m) :
    w (m : F) = 1 := by
  have hnot : (m : 𝓞 F) ∉ w.maximalIdeal.asIdeal := by
    rw [primeAlgebraicNumbers.maximalIdealIff_8]
    exact h
  have h' := (FinitePlace.norm_eq_one_iff_notMem (K := F) (v := w.maximalIdeal) (m : 𝓞 F)).mpr hnot
  rw [FinitePlace.norm_embedding_eq] at h'
  simpa using h'

theorem padicNormEqPow (p : ℕ) [Fact p.Prime] (k : ℕ) : padicNorm p ((p : ℚ) ^ k) =
    ((p : ℚ)⁻¹) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, padicNorm.mul, ih, padicNorm.padicNorm_p_of_prime, pow_succ]

theorem padicNormIdentity (w : FinitePlace F) {f : ℕ} (rEqZero : 0 < f)
    (hf : Ideal.absNorm w.maximalIdeal.asIdeal = primeAlgebraicNumbers.addCharZMod w ^ f) (m : ℕ) :
    w (m : F) = ((padicNorm (primeAlgebraicNumbers.addCharZMod w) m : ℚ) :
        ℝ) ^ (w.maximalIdeal.asIdeal.ramificationIdx ℤ * f) := by
  have := w.maximalIdeal.isPrime
  have : Fact (primeAlgebraicNumbers.addCharZMod w).Prime := ⟨primeAlgebraicNumbers.primeInProof_9 w⟩
  have he : 0 < w.maximalIdeal.asIdeal.ramificationIdx ℤ := Ideal.ramificationIdx_pos _ ℤ
  rcases eq_or_ne m 0 with rfl | hm
  · simp [(Nat.mul_pos he rEqZero).ne']
  obtain ⟨k, m', hm', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm _ (primeAlgebraicNumbers.primeInProof_9
      w).ne_one
  rw [Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, oneIdentity_165 w hm',
    primeAlgebraicNumbers.idealIdentity_17, hf, Nat.cast_mul, padicNorm.mul, Nat.cast_pow (α := ℚ),
        padicNormEqPow,
    (padicNorm.nat_eq_one_iff m').mpr hm']
  push_cast
  ring

theorem padicNormIdentity_4 (w : FinitePlace F) {f : ℕ} (rEqZero : 0 < f)
    (hf : Ideal.absNorm w.maximalIdeal.asIdeal = primeAlgebraicNumbers.addCharZMod w ^ f) (z : ℤ) :
    w (z : F) = ((padicNorm (primeAlgebraicNumbers.addCharZMod w) z : ℚ) :
        ℝ) ^ (w.maximalIdeal.asIdeal.ramificationIdx ℤ * f) := by
  have : Fact (primeAlgebraicNumbers.addCharZMod w).Prime := ⟨primeAlgebraicNumbers.primeInProof_9 w⟩
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · simpa using padicNormIdentity w rEqZero hf m
  · simpa [padicNorm.neg] using padicNormIdentity w rEqZero hf m

theorem padicNormIdentity_5 (w : FinitePlace F) {f : ℕ} (rEqZero : 0 < f)
    (hf : Ideal.absNorm w.maximalIdeal.asIdeal = primeAlgebraicNumbers.addCharZMod w ^ f) (x : ℚ) :
    w (x : F) = ((padicNorm (primeAlgebraicNumbers.addCharZMod w) x : ℚ) :
        ℝ) ^ (w.maximalIdeal.asIdeal.ramificationIdx ℤ * f) := by
  have : Fact (primeAlgebraicNumbers.addCharZMod w).Prime := ⟨primeAlgebraicNumbers.primeInProof_9 w⟩
  conv_rhs => rw [← Rat.num_div_den x, padicNorm.div]
  rw [Rat.cast_def, map_div₀, padicNormIdentity_4 w rEqZero hf, padicNormIdentity w rEqZero hf, Rat.cast_div, div_pow]

theorem idealBound_27 (w : FinitePlace F) {x : F} (h : w x < 1) :
    w x ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ := by
  obtain ⟨h2, hvalImpl⟩ := primeAlgebraicNumbers.idealIdentity_30 F w
  have hN : (1 : ℝ) ≤ Ideal.absNorm w.maximalIdeal.asIdeal := by exact_mod_cast (by omega : 1 ≤ _)
  rcases eq_or_ne x 0 with rfl | hx
  · rw [map_zero]
    positivity
  obtain ⟨k, hk⟩ := hvalImpl x hx
  rw [hk] at h ⊢
  have hlt : -k < 0 := by
    by_contra hc
    exact (not_le.mpr h) (one_le_zpow₀ hN (not_lt.mp hc))
  rw [← zpow_neg_one]
  exact zpow_le_zpow_right₀ hN (by omega)

end ExplicitBounds.PadicNormAbsoluteValueTheory.mvPolynomialMatrix.NumberFieldFinitePlaceCondition_4

namespace ExplicitBounds.PadicNormAbsoluteValueTheory.mvPolynomialMatrix
open NumberField IsDedekindDomain PadicNormAbsoluteValueTheory.mvPolynomialMatrix.NumberFieldFinitePlaceCondition_4

theorem finitePlace_2 : NumberFieldFinitePlaceCondition_4 := by
  intro F _ _
  classical
  have hex : ∀ w : FinitePlace F, ∃ f, 0 < f ∧ Ideal.absNorm w.maximalIdeal.asIdeal =
      primeAlgebraicNumbers.addCharZMod w ^ f := by
    intro w
    have := w.maximalIdeal.isMaximal
    obtain ⟨p, f, hf, hpP, hp, hN⟩ := Ideal.exists_prime_and_absNorm_eq_pow w.maximalIdeal.asIdeal
    have hpq : primeAlgebraicNumbers.addCharZMod w = p :=
      (Nat.prime_dvd_prime_iff_eq (primeAlgebraicNumbers.primeInProof_9 w) hp).mp
          ((primeAlgebraicNumbers.maximalIdealIff_8 w p).mp hpP)
    exact ⟨f, hf, hpq ▸ hN⟩
  choose f rEqZero hf using hex
  set e : FinitePlace F → ℕ := fun w => w.maximalIdeal.asIdeal.ramificationIdx ℤ
  have he : ∀ w, 0 < e w := fun w => by
    have := w.maximalIdeal.isPrime
    exact Ideal.ramificationIdx_pos _ ℤ
  refine ⟨fun w => ⟨primeAlgebraicNumbers.addCharZMod w, primeAlgebraicNumbers.primeInProof_9 w⟩, fun w => e w * f w, fun w =>
    ⟨Nat.mul_pos (he w) (rEqZero w), padicNormIdentity_5 w (rEqZero w) (hf w), ?_, fun x hx =>
        idealBound_27 w hx⟩, fun S => ?_⟩
  · rw [hf w]
    exact Nat.pow_le_pow_right (primeAlgebraicNumbers.primeInProof_9 w).pos (Nat.le_mul_of_pos_left _ (he w))
  ·
    have hdvd : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ^ (e w - 1) ∣ differentIdeal ℤ
        (𝓞 F) := by
      intro w
      have hq := primeAlgebraicNumbers.primeInProof_9 w
      have : (Ideal.span {((primeAlgebraicNumbers.addCharZMod w : ℕ) : ℤ)}).IsMaximal :=
        PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hq).irreducible
      refine pow_sub_one_dvd_differentIdeal (p := Ideal.span {((primeAlgebraicNumbers.addCharZMod w : ℕ) : ℤ)}) ℤ
        w.maximalIdeal.asIdeal _ (by simpa [Ideal.span_singleton_eq_bot] using hq.ne_zero) ?_
      rw [Ideal.map_span, Set.image_singleton, map_natCast]
      have h := pow_multiplicity_dvd w.maximalIdeal.asIdeal
          (Ideal.span {((primeAlgebraicNumbers.addCharZMod w : ℕ) : 𝓞 F)})
      rwa [primeAlgebraicNumbers.multiplicityEqMaximalIdeal] at h
    have hsum := SharpInequalityReduction.logBound_83 S (fun w => w.maximalIdeal) (fun w => e w - 1)
      (Finset.prod_dvd_of_coprime (fun a _ b _ hab => SharpInequalityReduction.isCoprimeAsIdeal
        (fun h => hab (FinitePlace.maximalIdeal_injective h)) _ _) fun w _ => hdvd w)
    refine le_of_eq_of_le (Finset.sum_congr rfl fun w _ => ?_) hsum
    have he1 : 1 ≤ e w := he w
    rw [hf w]
    push_cast [Nat.cast_sub he1]
    rw [Real.log_pow]
    ring

end ExplicitBounds.PadicNormAbsoluteValueTheory.mvPolynomialMatrix
