import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.KummerIndexBounds.LocalIndex
import P.ClassFieldTheory.KummerIndexBounds.EmbeddingOfIsRealIff

namespace DeductionImpl

namespace ArtinReciprocity

namespace NormIndex

namespace FieldIdentitySubmatrixCondition

open NumberField IsDedekindDomain

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private lemma fractionalIdealIdentity_11 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : 𝓞 F) :
    FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x : F)) =
      FractionalIdeal.count F v ((Ideal.span {x} : Ideal (𝓞 F)) :
        FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := by
  rw [FractionalIdeal.coeIdeal_span_singleton]

private lemma fractionalIdealNonneg {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : 𝓞 F) :
    0 ≤ FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x : F)) := by
  rw [fractionalIdealIdentity_11]
  exact FractionalIdeal.count_coe_nonneg F v _

private lemma asIdealIffFractionalIdeal {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (k : ℕ) (x : 𝓞 F) (hx : x ≠ 0) :
    x ∈ v.asIdeal ^ k ↔
      (k : ℤ) ≤ FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x : F)) := by
  classical
  have hspanImpl : (Ideal.span {x} : Ideal (𝓞 F)) ≠ 0 := by simp [hx]
  rw [fractionalIdealIdentity_11, FractionalIdeal.count_coe F v hspanImpl, Nat.cast_le,
    ← Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr hspanImpl) v.associates_irreducible,
    ← Associates.mk_pow, Associates.mk_le_mk_iff_dvd, Ideal.dvd_span_singleton]

private lemma fractionalIdealIdentity_10 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (b c : F) (hb : b ≠ 0) (hc : c ≠ 0) :
    FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (b * c)) =
      FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) b) +
      FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) c) := by
  rw [← FractionalIdeal.spanSingleton_mul_spanSingleton,
    FractionalIdeal.count_mul F v (by rwa [Ne, FractionalIdeal.spanSingleton_eq_zero_iff])
      (by rwa [Ne, FractionalIdeal.spanSingleton_eq_zero_iff])]

private lemma fractionalIdealIffAsIdeal {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : 𝓞 F) (hx : x ≠ 0) :
    FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x : F)) = 0 ↔
      x ∉ v.asIdeal := by
  have h1 := asIdealIffFractionalIdeal v 1 x hx
  rw [pow_one] at h1
  have h0 := fractionalIdealNonneg v x
  rw [h1]
  push_cast
  omega

theorem subgroupIffFractionalIdeal {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (a : Fˣ) :
    a ∈ subgroupInProof_20 F v.asIdeal 0 ↔
      FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (a : F)) = 0 := by
  classical
  have hNeInProof : ∀ x : 𝓞 F, x ∉ v.asIdeal → x ≠ 0 := fun x hx h => hx (h ▸ v.asIdeal.zero_mem)
  have hAddDistinct_9 : ∀ x : 𝓞 F, x ≠ 0 → (x : F) ≠ 0 := fun x hx h =>
    hx (FaithfulSMul.algebraMap_injective (𝓞 F) F (by simpa using h))
  constructor
  · intro h
    change a ∈ Subgroup.closure _ at h
    induction h using Subgroup.closure_induction with
    | mem b hb =>
      obtain ⟨x, y, hx, hy, hxy, -⟩ := hb
      have h1 := fractionalIdealIdentity_10 v (b : F) (y : F) b.ne_zero (hAddDistinct_9 y (hNeInProof y hy))
      rw [hxy, (fractionalIdealIffAsIdeal v x (hNeInProof x hx)).mpr hx,
        (fractionalIdealIffAsIdeal v y (hNeInProof y hy)).mpr hy] at h1
      omega
    | one => simp [FractionalIdeal.spanSingleton_one, FractionalIdeal.count_one]
    | mul b c _ _ hb hc =>
      rw [Units.val_mul, fractionalIdealIdentity_10 v _ _ b.ne_zero c.ne_zero, hb, hc, add_zero]
    | inv b _ hb =>
      rw [Units.val_inv_eq_inv_val, ← FractionalIdeal.spanSingleton_inv, FractionalIdeal.count_inv,
        hb, neg_zero]
  · intro h
    obtain ⟨n, d, hd, hnd⟩ := IsFractionRing.div_surjective (A := 𝓞 F) (a : F)
    have hd0Impl : d ≠ 0 := nonZeroDivisors.ne_zero hd
    have hHcoordEachIdentity : (d : F) ≠ 0 := hAddDistinct_9 d hd0Impl
    have hna : (n : F) = (a : F) * (d : F) := by
      rw [← hnd]
      field_simp
    have hn0Impl : n ≠ 0 := by
      rintro rfl
      have : (a : F) * (d : F) = 0 := by rw [← hna]; simp
      exact mul_ne_zero a.ne_zero hHcoordEachIdentity this
    obtain ⟨e, he⟩ : ∃ e : ℕ, FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (d : F)) = e :=
      ⟨_, (Int.toNat_of_nonneg (fractionalIdealNonneg v d)).symm⟩
    have hcnImpl : FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (n : F)) = e := by
      rw [hna, fractionalIdealIdentity_10 v _ _ a.ne_zero hHcoordEachIdentity, h, he, zero_add]
    have hdP : d ∈ v.asIdeal ^ e := (asIdealIffFractionalIdeal v e d hd0Impl).mpr he.ge
    have hNatDegreeIdentity_27 : d ∉ v.asIdeal ^ (e + 1) := by
      intro h'
      have := (asIdealIffFractionalIdeal v (e + 1) d hd0Impl).mp h'
      rw [he] at this
      push_cast at this
      omega
    have hnPImpl : n ∈ v.asIdeal ^ e := (asIdealIffFractionalIdeal v e n hn0Impl).mpr hcnImpl.ge
    obtain ⟨J, hJImpl⟩ := Ideal.dvd_span_singleton.mpr hdP
    have hJP : ¬ J ≤ v.asIdeal := by
      intro hle
      apply hNatDegreeIdentity_27
      rw [← Ideal.dvd_span_singleton, hJImpl, pow_succ]
      exact mul_dvd_mul_left _ (Ideal.dvd_iff_le.mpr hle)
    obtain ⟨y, hyJImpl, hyP⟩ := SetLike.not_le_iff_exists.mp hJP
    have hny : n * y ∈ Ideal.span {d} := hJImpl ▸ Ideal.mul_mem_mul hnPImpl hyJImpl
    obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.mp hny
    have hxF : (x : F) * (d : F) = (n : F) * (y : F) := by
      have := congrArg (fun t : 𝓞 F => (t : F)) hx
      simpa using this
    have hay : (a : F) * (y : F) = (x : F) := by
      apply mul_right_cancel₀ hHcoordEachIdentity
      rw [hxF, hna]
      ring
    have hy0 : y ≠ 0 := hNeInProof y hyP
    have hx0 : x ≠ 0 := by
      rintro rfl
      have : (a : F) * (y : F) = 0 := by rw [hay]; simp
      exact mul_ne_zero a.ne_zero (hAddDistinct_9 y hy0) this
    have hxP : x ∉ v.asIdeal := by
      rw [← fractionalIdealIffAsIdeal v x hx0, ← hay, fractionalIdealIdentity_10 v _ _ a.ne_zero (hAddDistinct_9 y hy0), h,
        (fractionalIdealIffAsIdeal v y hy0).mpr hyP, add_zero]
    refine Subgroup.subset_closure ⟨x, y, hxP, hyP, hay, ?_⟩
    rw [pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top

end FieldIdentitySubmatrixCondition

end NormIndex

end ArtinReciprocity

end DeductionImpl
