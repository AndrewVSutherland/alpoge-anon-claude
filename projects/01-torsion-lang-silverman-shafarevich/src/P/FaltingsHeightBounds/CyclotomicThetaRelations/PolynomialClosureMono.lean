module

public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition8
public import P.FaltingsHeightBounds.SiegelReduction.HliftZeroLocus

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

variable {ι : Type} {d : ℕ}

private lemma evalIdentity_71 (𝒢 : CoordMvPolynomialSepEqnData ι d) (x : ι → ℂ) (R : MvPolynomial (Fin d) ℂ) :
    eval x (aeval 𝒢.coord R) = eval (𝒢.imLmEqReLm x) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, aeval_X, eval_X, hp, CoordMvPolynomialSepEqnData.imLmEqReLm]

private lemma evalEqMvPolynomial_23 (𝒢 : CoordMvPolynomialSepEqnData ι d) (x : ι → ℂ) (q : MvPolynomial ι ℂ)
    (E : Polynomial (MvPolynomial (Fin d) ℂ)) :
    eval x (E.eval₂ (aeval 𝒢.coord).toRingHom q) = mvPolynomialInProof_21 E (𝒢.imLmEqReLm x) (eval x q) := by
  rw [mvPolynomialInProof_21, Polynomial.eval_map, Polynomial.hom_eval₂,
    show (eval x).comp (aeval 𝒢.coord).toRingHom = eval (𝒢.imLmEqReLm x) from
      RingHom.ext fun R => evalIdentity_71 𝒢 x R]

private lemma qMemP [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    (hP : P.IsPrime) (q : MvPolynomial ι ℂ) (hq : ∀ x ∈ zeroLocus ℂ P, eval x q = 0) :
    q ∈ P := by
  have : q ∈ vanishingIdeal ℂ (zeroLocus ℂ P) := by
    rw [mem_vanishingIdeal_iff]
    intro x hx
    simpa [MvPolynomial.coe_aeval_eq_eval] using hq x hx
  rwa [vanishingIdeal_zeroLocus_eq_radical, hP.radical] at this

private lemma monicMemP_3 [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    (hP : P.IsPrime) (𝒢 : CoordMvPolynomialSepEqnData ι d)
    (hint : ∀ i, ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
      ∀ x ∈ zeroLocus ℂ P, mvPolynomialInProof_21 E (𝒢.imLmEqReLm x) (x i) = 0) (B : MvPolynomial ι ℂ) :
    ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
      E.eval₂ (aeval 𝒢.coord).toRingHom B ∈ P := by
  set φ : MvPolynomial (Fin d) ℂ →+* MvPolynomial ι ℂ := (aeval 𝒢.coord).toRingHom
  let _ : Algebra (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) :=
    ((Ideal.Quotient.mk P).comp φ).toAlgebra
  have hmkImpl : ∀ (p : Polynomial (MvPolynomial (Fin d) ℂ)) (q : MvPolynomial ι ℂ),
      Polynomial.aeval (Ideal.Quotient.mk P q) p = Ideal.Quotient.mk P (p.eval₂ φ q) := by
    intro p q
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
    rfl
  have hX : ∀ i, IsIntegral (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P (X i)) := by
    intro i
    obtain ⟨E, rEPred_3, hE⟩ := hint i
    refine ⟨E, rEPred_3, ?_⟩
    rw [← Polynomial.aeval_def, hmkImpl, Ideal.Quotient.eq_zero_iff_mem]
    refine qMemP hP _ fun x hx => ?_
    rw [evalEqMvPolynomial_23, eval_X]
    exact hE x hx
  have hB : IsIntegral (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P B) := by
    induction B using MvPolynomial.induction_on with
    | C a =>
      have : Ideal.Quotient.mk P (C a) =
          algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (C a) := by
        simp [RingHom.algebraMap_toAlgebra, φ]
      rw [this]
      exact isIntegral_algebraMap
    | add p q hp hq =>
      rw [map_add]
      exact hp.add hq
    | mul_X p i hp =>
      rw [map_mul]
      exact hp.mul (hX i)
  obtain ⟨E, rEPred_3, hE⟩ := hB
  refine ⟨E, rEPred_3, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← hmkImpl, Polynomial.aeval_def]
  exact hE

private lemma evalNeZero_51 [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    (hP : P.IsPrime) (𝒢 : CoordMvPolynomialSepEqnData ι d)
    (hint : ∀ i, ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
      ∀ x ∈ zeroLocus ℂ P, mvPolynomialInProof_21 E (𝒢.imLmEqReLm x) (x i) = 0)
    {B : MvPolynomial ι ℂ} (hB : B ∉ P) :
    ∃ c : MvPolynomial (Fin d) ℂ, c ≠ 0 ∧
      ∀ x ∈ zeroLocus ℂ P, eval (𝒢.imLmEqReLm x) c ≠ 0 → eval x B ≠ 0 := by
  obtain ⟨E, rEPred_3, hE⟩ := monicMemP_3 hP 𝒢 hint B
  obtain ⟨q, hEqImpl, hq⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd E rEPred_3.ne_zero 0
  rw [map_zero, sub_zero, Polynomial.X_dvd_iff] at hq
  rw [map_zero, sub_zero] at hEqImpl
  have hqPImpl : q.eval₂ (aeval 𝒢.coord).toRingHom B ∈ P := by
    rw [hEqImpl, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X] at hE
    exact (hP.mem_or_mem hE).resolve_left fun h => hB (hP.mem_of_pow_mem _ h)
  refine ⟨q.coeff 0, hq, fun x hx hc h0 => hc ?_⟩
  have h : eval x (q.eval₂ (aeval 𝒢.coord).toRingHom B) = 0 := by
    simpa [MvPolynomial.coe_aeval_eq_eval] using hx _ hqPImpl
  rw [evalEqMvPolynomial_23, h0, mvPolynomialInProof_21,
    ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at h
  exact h

private def CoordMvPolynomialSepEqnData.polynomialInProof_108 (𝒢 : CoordMvPolynomialSepEqnData ι d) (c : MvPolynomial (Fin d) ℂ) :
    CoordMvPolynomialSepEqnData ι d :=
  { 𝒢 with metricStrictBound := 𝒢.metricStrictBound * c, polynomialMvPolynomial_4 := fun i => Polynomial.C c * 𝒢.polynomialMvPolynomial_4 i }

private lemma evalDistinct_24 (𝒢 : CoordMvPolynomialSepEqnData ι d) (c : MvPolynomial (Fin d) ℂ)
    (s : Fin d → ℂ) (hs : eval s (𝒢.polynomialInProof_108 c).metricStrictBound ≠ 0) :
    eval s 𝒢.metricStrictBound ≠ 0 ∧ eval s c ≠ 0 := by
  change eval s (𝒢.metricStrictBound * c) ≠ 0 at hs
  rw [map_mul] at hs
  exact mul_ne_zero_iff.mp hs

private lemma polynomialInProof_75 {P : Ideal (MvPolynomial ι ℂ)} {h : MvPolynomial ι ℂ}
    (𝒢 : CoordMvPolynomialSepEqnData ι d) (hG : 𝒢.EqnMonicCondition P h) {c : MvPolynomial (Fin d) ℂ}
    (hc : c ≠ 0) : (𝒢.polynomialInProof_108 c).EqnMonicCondition P h := by
  obtain ⟨hm, hirr, hD, hind, hint, hF, hnum, hSLeUniv, hsep⟩ := hG
  refine ⟨hm, hirr, mul_ne_zero hD hc, hind, hint, hF, fun x hx hx0 => ?_,
    fun s y hs hy => hSLeUniv s y (evalDistinct_24 𝒢 c s hs).1 hy,
    fun s hs => hsep s (evalDistinct_24 𝒢 c s hs).1⟩
  obtain ⟨hhx, hEvalNeZero⟩ := hnum x hx (evalDistinct_24 𝒢 c _ hx0).1
  refine ⟨hhx, fun i => ?_⟩
  change eval (𝒢.imLmEqReLm x) (𝒢.metricStrictBound * c) * x i =
    mvPolynomialInProof_21 (Polynomial.C c * 𝒢.polynomialMvPolynomial_4 i) (𝒢.imLmEqReLm x) (eval x 𝒢.sep)
  rw [map_mul, mvPolynomialInProof_21, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_C,
    Polynomial.eval_C, ← mvPolynomialInProof_21, ← hEvalNeZero i]
  ring

public theorem polynomialClosureMono : IdealMvPolynomialCondition_34 := by
  intro ι _ P h d 𝒢 B hP hG hB
  obtain ⟨c, hc, hCBound_2⟩ := evalNeZero_51 hP 𝒢 hG.2.2.2.2.1 hB
  refine (hliftZeroLocus ι P h d (𝒢.polynomialInProof_108 c) hP
    (polynomialInProof_75 𝒢 hG hc)).trans (closure_mono ?_)
  rintro x ⟨hx, hx0⟩
  obtain ⟨hD, hcx⟩ := evalDistinct_24 𝒢 c _ hx0
  exact ⟨hx, hD, hCBound_2 x hx hcx⟩

end Arithmetic.AbelianHeights
