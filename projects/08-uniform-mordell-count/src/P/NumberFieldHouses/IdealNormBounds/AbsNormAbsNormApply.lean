import Mathlib
import P.NumberFieldHouses.IdealNormBounds.AbcStatementRelativeInequalityAt

namespace Arithmetic.E.PosMatrixSubData
open NumberField IsDedekindDomain

noncomputable def eQImpl : 𝓞 ℚ ≃+* ℤ := Rat.ringOfIntegersEquiv

theorem iffIdealMemMapIffOfSurjective (I : Ideal (𝓞 ℚ)) (x : 𝓞 ℚ) : eQImpl x ∈ I.map eQImpl ↔ x ∈ I := by
  constructor
  · intro h
    obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective eQImpl eQImpl.surjective).1 h
    exact eQImpl.injective hyx ▸ hy
  · exact Ideal.mem_map_of_mem eQImpl

theorem idealIdentity_75 (I : Ideal (𝓞 ℚ)) :
    Ideal.absNorm I = Ideal.absNorm (I.map eQImpl) := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact Nat.card_congr (Ideal.quotientEquiv I (I.map eQImpl) eQImpl rfl).toEquiv

theorem idealIdentity_80 (I : Ideal (𝓞 ℚ)) :
    Ideal.span {((Ideal.absNorm I : ℕ) : ℤ)} = I.map eQImpl := by
  rw [idealIdentity_75]
  exact Int.ideal_span_absNorm_eq_self _

theorem idealIff_15 (I : Ideal (𝓞 ℚ)) (n : ℤ) :
    (n : 𝓞 ℚ) ∈ I ↔ ((Ideal.absNorm I : ℕ) : ℤ) ∣ n := by
  rw [← Ideal.mem_span_singleton, idealIdentity_80, ← iffIdealMemMapIffOfSurjective, map_intCast, Int.cast_id]

theorem idealAbsNorm_14 (v : HeightOneSpectrum (𝓞 ℚ)) : (Ideal.absNorm v.asIdeal).Prime := by
  haveI := v.isPrime
  have hJImpl : (v.asIdeal.map eQImpl).IsPrime := Ideal.map_isPrime_of_equiv eQImpl
  rw [← idealIdentity_80] at hJImpl
  have h0 : ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ≠ 0 := by
    rw [Nat.cast_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]
    exact v.ne_bot
  exact Nat.prime_iff_prime_int.2 ((Ideal.span_singleton_prime h0).1 hJImpl)

theorem valuationIntValuation : HeightOneSpectrumIdealCondition := by
  intro v
  refine ⟨idealAbsNorm_14 v, fun n _ => ?_⟩
  have h2 : v.valuation ℚ (n : ℚ) = v.intValuation (n : 𝓞 ℚ) := by
    have := HeightOneSpectrum.valuation_of_algebraMap (K := ℚ) v (n : 𝓞 ℚ)
    simpa using this
  rw [h2, ← idealIff_15, ← HeightOneSpectrum.intValuation_lt_one_iff_mem]
  exact ⟨fun h => lt_of_le_of_ne (HeightOneSpectrum.intValuation_le_one v _) h, ne_of_lt⟩

theorem idealAbsNorm_12 : InjectiveHeightOneSpectrumCondition := by
  intro v w h
  have h1 : Ideal.absNorm v.asIdeal = Ideal.absNorm w.asIdeal := h
  have h' : v.asIdeal.map eQImpl = w.asIdeal.map eQImpl := by
    rw [← idealIdentity_80, ← idealIdentity_80, h1]
  apply HeightOneSpectrum.ext
  ext x
  rw [← iffIdealMemMapIffOfSurjective, h', iffIdealMemMapIffOfSurjective]

end Arithmetic.E.PosMatrixSubData
