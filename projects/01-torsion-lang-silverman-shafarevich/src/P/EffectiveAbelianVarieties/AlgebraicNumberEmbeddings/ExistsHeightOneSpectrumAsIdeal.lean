import P.EffectiveAbelianVarieties.AnalyticCones.FactorialBound
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.Invariant
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SpecMap2

set_option linter.unusedSectionVars false
namespace AllData

open NumberField AlgebraicNumberSetting
variable {K : snocLast} [NumberField K]

theorem isMaximalIdeal (w : MatrixSubmoduleArithmeticAction K) : Nonempty (RankMatrixCondition w) := by
  have := w.isMaximal
  obtain ⟨p, -, -, hAevalEqPow, hp, -⟩ := Ideal.exists_prime_and_absNorm_eq_pow w.asIdeal
  have := Fact.mk hp
  have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
  let e : AlgebraicNumbers →+* PadicAlgCl p := (IsAlgClosed.lift : AlgebraicNumbers →ₐ[ℚ] PadicAlgCl p).toRingHom
  obtain ⟨Q, h1, h2⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 AlgebraicNumbers) w.asIdeal (by
    rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 AlgebraicNumbers))]
    exact bot_le)
  have key : ∀ R : Ideal (𝓞 AlgebraicNumbers), R.IsPrime → (p : 𝓞 AlgebraicNumbers) ∈ R → ∀ n : ℤ,
      (n : 𝓞 AlgebraicNumbers) ∈ R ↔ (p : ℤ) ∣ n := fun R h5 h6Impl n => by
    have h3 : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
    have h4 := h3.eq_of_le (Ideal.IsPrime.under ℤ R).ne_top
      ((Ideal.span_singleton_le_iff_mem _).2 (by simpa [Ideal.mem_comap] using h6Impl))
    rw [← Ideal.mem_span_singleton, h4, Ideal.mem_comap, eq_intCast]
  have m1 : (p : 𝓞 AlgebraicNumbers) ∈ MulLtOneOfNonnegOfLtOneRightNeTopTheory.factorialBound e := by
    change ‖e ((p : 𝓞 AlgebraicNumbers) : AlgebraicNumbers)‖ < 1
    rw [show ((p : 𝓞 AlgebraicNumbers) : AlgebraicNumbers) = p from map_natCast (algebraMap (𝓞 AlgebraicNumbers) AlgebraicNumbers) p, map_natCast,
      PadicAlgClNormedFieldTheory.padicAlgClIff]
  have prodEqMul : (p : 𝓞 AlgebraicNumbers) ∈ Q := by rwa [← h2, Ideal.mem_comap, map_natCast] at hAevalEqPow
  obtain ⟨g, hg⟩ := C2Impl.algebraicNumbersEqConj ℚ (MulLtOneOfNonnegOfLtOneRightNeTopTheory.factorialBound e) Q (Ideal.ext fun x => by
    obtain ⟨n, rfl⟩ := Rat.ringOfIntegersEquiv.symm.surjective x
    rw [Ideal.mem_comap, Ideal.mem_comap, eq_intCast, map_intCast, key _ inferInstance m1,
      key _ h1.isPrime prodEqMul])
  exact ⟨⟨p, e.comp (g : AlgebraicNumbers →+* AlgebraicNumbers), fun z => by rw [← h2, Ideal.mem_comap, hg]; rfl⟩⟩

theorem RankMatrixCondition.valuationIff_4 {w : MatrixSubmoduleArithmeticAction K} (E : RankMatrixCondition w) (n : ℤ) : Dv w n ↔ (E.p : ℤ) ∣ n := by
  rw [Dv, E.above, show (((n : 𝓞 K) : K) : AlgebraicNumbers) = n from map_intCast (algebraMap (𝓞 K) AlgebraicNumbers) n,
    map_intCast, PadicAlgClNormedFieldTheory.padicAlgClEqNorm, Padic.norm_intCast_lt_one_iff]

theorem existsHeightOneSpectrumAsIdeal {n : ℕ} (hn : n ≠ 0) : ∃ S : Finset (MatrixSubmoduleArithmeticAction K), (∀ w, w ∈ S ↔ Dv w n) ∧
    ∏ w ∈ S, dNotMemAdjoin w ≤ n ^ Module.finrank ℚ K := by
  have n0 : Ideal.span {(n : 𝓞 K)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast hn
  have fin := Ideal.finite_factors n0
  have mem (w : MatrixSubmoduleArithmeticAction K) : w ∈ fin.toFinset ↔ w.asIdeal ∣ Ideal.span {(n : 𝓞 K)} := by simp
  refine ⟨fin.toFinset, fun w => by
    rw [mem, Ideal.dvd_span_singleton, Dv, Int.cast_natCast], ?_⟩
  have d : ∏ w ∈ fin.toFinset, w.asIdeal ∣ Ideal.span {(n : 𝓞 K)} :=
    Finset.prod_dvd_of_coprime (fun v _ w _ h => v.isCoprime_of_ne w h) fun w hw => (mem w).1 hw
  have e := map_dvd Ideal.absNorm d
  rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at e
  exact Nat.le_of_dvd (Nat.pow_pos (Nat.pos_of_ne_zero hn)) e

end AllData
