module
public import P.EllipticGaloisImages.WeierstrassAffinePoints.AlgebraicClosureEqOne
public import P.EllipticGaloisImages.WeierstrassAffinePoints.HmultHstab
public import P.EllipticGaloisImages.WeierstrassAffinePoints.TwoCubicBaseChange

@[expose] public section

namespace Corollaries

open IsDedekindDomain NumberField WeierstrassCurve Module

private theorem vAddIdentity_11 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    vAdd v (x * y) = vAdd v x + vAdd v y := by
  simp only [vAdd, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).mpr hx) ((Valuation.ne_zero_iff _).mpr hy)]
  ring

private theorem vAddIdentity_17 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : F) (n : ℕ) : vAdd v (x ^ n) = n * vAdd v x := by
  simp only [vAdd, map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private theorem vAddIdentity_48 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {ι : Type} (s : Finset ι) (f : ι → F)
    (hf : ∀ i ∈ s, f i ≠ 0) : vAdd v (∏ i ∈ s, f i) = ∑ i ∈ s, vAdd v (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [vAdd]
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.sum_cons,
      vAddIdentity_11 v (hf a (Finset.mem_cons_self a s))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_cons_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_cons_of_mem hi)]

open Classical in
private theorem addOrderOfEqZMod {F : Type} [Field F]
    (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ AlgebraMapCarrier W) (he : InjectiveRangeCondition W p e)
    (hs : ∀ σ, ∃ c : ZMod p, ∀ a, pointsAlgebraicClosure W σ (e a) = e (c • a)) (c : Option (ZMod p)) :
    addOrderOf (e (zMod_53 p c)) = p ∧
      ∀ σ, pointsAlgebraicClosure W σ (e (zMod_53 p c)) ∈ AddSubgroup.zmultiples (e (zMod_53 p c)) := by
  refine ⟨addOrderOf_eq_prime ?_ ?_, fun σ => ?_⟩
  · rw [← map_nsmul]
    have h : p • zMod_53 p c = 0 := by
      ext i
      simp
    rw [h, map_zero]
  · intro h
    have h0 : zMod_53 p c = 0 := he.1 (h.trans (map_zero e).symm)
    cases c with
    | none => simpa [zMod_53] using congrFun h0 1
    | some t => simpa [zMod_53] using congrFun h0 0
  · obtain ⟨c', hc'⟩ := hs σ
    rw [hc', ← ZMod.natCast_zmod_val c', Nat.cast_smul_eq_nsmul, map_nsmul]
    exact (AddSubgroup.zmultiples _).nsmul_mem (AddSubgroup.mem_zmultiples _) _
open Classical in
theorem algebraMapEqVAdd_2 (hTB : FInProof_2) {F : Type} [Field F] [NumberField F]
    (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] (hΔ : W.Δ ≠ 0) (hp : 3 ≤ p)
    (e : (Fin 2 → ZMod p) →+ AlgebraMapCarrier W) (he : InjectiveRangeCondition W p e)
    (hs : ∀ σ, ∃ c : ZMod p, ∀ a, pointsAlgebraicClosure W σ (e a) = e (c • a)) :
    ∃ ρ : Option (ZMod p) → F, (∀ c, algebraMap F (AlgebraicClosure F) (ρ c) =
      icoTwoCubic (W.baseChange (AlgebraicClosure F)) p (e (zMod_53 p c))) ∧
      ∀ v : HeightOneSpectrum (𝓞 F), ∑ c, vAdd v (ρ c) = -12 * vAdd v (p : F) := by
  have hpp : p.Prime := Fact.out
  choose ρ hρ using fun c => hmultHstab twoCubicBaseChange hTToAffine F W p
    _ hpp (addOrderOfEqZMod W p e he hs c).1 (addOrderOfEqZMod W p e he hs c).2
  refine ⟨ρ, hρ, fun v => ?_⟩
  have hprodImpl := algebraicClosureEqOne hTB W p hΔ hp e he
  simp only [← hρ] at hprodImpl
  have hF : (p : F) ^ (12 * (p - 1)) * ∏ c, ρ c ^ (p - 1) = 1 := by
    apply (algebraMap F (AlgebraicClosure F)).injective
    rw [map_mul, map_pow, map_natCast, map_prod, map_one]
    simpa only [map_pow] using hprodImpl
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hpp.ne_zero
  have hP : ∏ c, ρ c ^ (p - 1) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hF
    exact zero_ne_one hF
  have hNeInProof : ∀ c, ρ c ^ (p - 1) ≠ 0 := fun c => Finset.prod_ne_zero_iff.mp hP c (Finset.mem_univ _)
  have hordImpl := congrArg (vAdd v) hF
  rw [vAddIdentity_11 v (pow_ne_zero _ hp0) hP, vAddIdentity_17,
    vAddIdentity_48 v _ _ fun c _ => hNeInProof c] at hordImpl
  simp only [vAddIdentity_17, ← Finset.mul_sum] at hordImpl
  have h1 : ((p - 1 : ℕ) : ℤ) ≠ 0 := by have := hpp.two_le; omega
  have h2 : ((p - 1 : ℕ) : ℤ) * (12 * vAdd v (p : F) + ∑ c, vAdd v (ρ c)) = 0 := by
    have h3 : vAdd v (1 : F) = 0 := by simp [vAdd]
    rw [h3] at hordImpl
    rw [← hordImpl]
    push_cast
    ring
  have h4 := (mul_eq_zero.mp h2).resolve_left h1
  linarith

end Corollaries
