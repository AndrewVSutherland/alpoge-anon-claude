module
public import P.EffectiveFunctionFields.DivisorialForms.SpecMembership

@[expose] public section

noncomputable section
namespace Arithmetic.EffectiveAlgebra.NumInvSelfTheory
open MvPolynomial

theorem denIdentity_15 {k σ ι : Type} [Field k] (V : Polynomial (MvPolynomial σ k)) (den : MvPolynomial σ k)
    (num : ι → Polynomial (MvPolynomial σ k)) (l : ι) :
    mvPolynomialDen V den num (X l) =
      polynomialMvPolynomial_34 V den (num l) * IsLocalization.Away.invSelf (Ideal.Quotient.mk (Ideal.span {V}) (Polynomial.C den)) := by
  simp [mvPolynomialDen]

theorem aevalEqEval_55 {K ι : Type} [CommRing K] {d : ℕ} (w : ι → K) (t : Fin d → K) (x : K)
    (den : MvPolynomial (Fin d) ℤ) (num : ι → Polynomial (MvPolynomial (Fin d) ℤ))
    (hnum : ∀ l, aeval t den * w l = (num l).eval₂ (aeval t).toRingHom x)
    (k : Type) [Field k] (V : Polynomial (MvPolynomial (Fin d) k)) (F : MvPolynomial ι ℤ) :
    ∃ (e : ℕ) (G : Polynomial (MvPolynomial (Fin d) ℤ)),
      aeval t den ^ e * aeval w F = G.eval₂ (aeval t).toRingHom x ∧
      mvPolynomialDen V (mvPolynomialInProof_39 k den) (fun l => (num l).map (mvPolynomialInProof_39 k)) (mvPolynomialInProof_39 k F) *
          polynomialMvPolynomial_34 V (mvPolynomialInProof_39 k den) (Polynomial.C (mvPolynomialInProof_39 k den)) ^ e =
        polynomialMvPolynomial_34 V (mvPolynomialInProof_39 k den) (G.map (mvPolynomialInProof_39 k)) := by
  set L := polynomialMvPolynomial_34 V (mvPolynomialInProof_39 k den)
  set isHomogeneousIdentity := mvPolynomialDen V (mvPolynomialInProof_39 k den) (fun l => (num l).map (mvPolynomialInProof_39 k))
  induction F using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, Polynomial.C (C a), ?_, ?_⟩
    · rw [Polynomial.eval₂_C]
      simp
    · simp [isHomogeneousIdentity, L]
  | add p q hp hq =>
    obtain ⟨e1, submonoidInProof, h1, h1Impl⟩ := hp
    obtain ⟨e2, G2, h2, h2'⟩ := hq
    refine ⟨e1 + e2, Polynomial.C den ^ e2 * submonoidInProof + Polynomial.C den ^ e1 * G2, ?_, ?_⟩
    · simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C, map_add,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h1 h2 ⊢
      linear_combination (aeval t den) ^ e2 * h1 + (aeval t den) ^ e1 * h2
    · simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, map_add, map_mul,
        map_pow] at h1Impl h2' ⊢
      linear_combination L (Polynomial.C (mvPolynomialInProof_39 k den)) ^ e2 * h1Impl + L (Polynomial.C (mvPolynomialInProof_39 k den)) ^ e1 * h2'
  | mul_X p l hp =>
    obtain ⟨e, G, h, h'⟩ := hp
    refine ⟨e + 1, G * num l, ?_, ?_⟩
    · simp only [Polynomial.eval₂_mul, map_mul, aeval_X] at h ⊢
      linear_combination (aeval t den * w l) * h + G.eval₂ (aeval t).toRingHom x * hnum l
    · have hinv : L (Polynomial.C (mvPolynomialInProof_39 k den)) *
          IsLocalization.Away.invSelf (Ideal.Quotient.mk (Ideal.span {V}) (Polynomial.C (mvPolynomialInProof_39 k den))) = 1 :=
        IsLocalization.Away.mul_invSelf (S := LocalizationAwayCarrier_3 V (mvPolynomialInProof_39 k den))
          (Ideal.Quotient.mk (Ideal.span {V}) (Polynomial.C (mvPolynomialInProof_39 k den)))
      simp only [Polynomial.map_mul, map_mul, MvPolynomial.map_X, isHomogeneousIdentity, denIdentity_15] at h' ⊢
      linear_combination (L ((num l).map (mvPolynomialInProof_39 k)) *
          IsLocalization.Away.invSelf (Ideal.Quotient.mk (Ideal.span {V}) (Polynomial.C (mvPolynomialInProof_39 k den))) *
          L (Polynomial.C (mvPolynomialInProof_39 k den))) * h' + L (G.map (mvPolynomialInProof_39 k)) * L ((num l).map (mvPolynomialInProof_39 k)) * hinv

theorem specIdentity_21 {K ι : Type} [CommRing K] {d : ℕ} (w : ι → K) (ζ : K) (t : Fin d → K) (x : K)
    (den : MvPolynomial (Fin d) ℤ) (num : ι → Polynomial (MvPolynomial (Fin d) ℤ))
    (W : Polynomial (MvPolynomial (Option (Fin d)) ℤ)) (hW : MonicNatDegreeCondition_10 ζ t x W)
    (hnum : ∀ l, aeval t den * w l = (num l).eval₂ (aeval t).toRingHom x)
    (k : Type) [Field k] (ω : k) (hω : PolynomialAevalCondition ζ ω) (F : MvPolynomial ι ℤ)
    (Q : Polynomial (MvPolynomial (Option (Fin d)) ℤ)) (hAevalEqDerivation : aeval w F = derivationInProof_2 ζ t x Q) :
    mvPolynomialDen (W.map (spec k ω)) (mvPolynomialInProof_39 k den) (fun l => (num l).map (mvPolynomialInProof_39 k)) (mvPolynomialInProof_39 k F) =
      polynomialMvPolynomial_34 (W.map (spec k ω)) (mvPolynomialInProof_39 k den) (Q.map (spec k ω)) := by
  obtain ⟨e, G, hK, hL⟩ := aevalEqEval_55 w t x den num hnum k (W.map (spec k ω)) F
  set V := W.map (spec k ω) with hV
  set L := polynomialMvPolynomial_34 V (mvPolynomialInProof_39 k den)
  set H : Polynomial (MvPolynomial (Option (Fin d)) ℤ) :=
    G.map (rename some).toRingHom - (Polynomial.C den ^ e).map (rename some).toRingHom * Q with hPInProof_3
  have hcomp : (aeval (R := ℤ) fun o : Option (Fin d) => o.elim ζ t).toRingHom.comp (rename some).toRingHom =
      (aeval t).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun j => ?_) <;> simp
  have hH : derivationInProof_2 ζ t x H = 0 := by
    simp only [derivationInProof_2] at hAevalEqDerivation
    simp only [derivationInProof_2, hPInProof_3, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_map, hcomp,
      Polynomial.eval₂_pow, Polynomial.eval₂_C, ← hAevalEqDerivation]
    linear_combination -hK
  have hW1Impl : W ≠ 1 := by
    intro h
    have := hW.2.1
    rw [h, Polynomial.natDegree_one] at this
    exact lt_irrefl 0 this
  have hdegImpl := Polynomial.natDegree_modByMonic_lt H hW.1 hW1Impl
  have hdivImpl := Polynomial.modByMonic_add_div H W
  have hR : derivationInProof_2 ζ t x (H %ₘ W) = 0 := by
    have e1 : derivationInProof_2 ζ t x H = derivationInProof_2 ζ t x (H %ₘ W) + derivationInProof_2 ζ t x W * derivationInProof_2 ζ t x (H /ₘ W) := by
      conv_lhs => rw [← hdivImpl]
      simp only [derivationInProof_2, Polynomial.eval₂_add, Polynomial.eval₂_mul]
    rw [hH, hW.2.2.1, zero_mul, add_zero] at e1
    exact e1.symm
  have aevalCoeff_5 := hW.2.2.2 (H %ₘ W) hdegImpl hR k ω hω
  have hBoundaryEqCanonicalHeights : L V = 0 := by
    change algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {V}) V) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self V), map_zero]
  have hLinearMapEqInfEqRight : L (H.map (spec k ω)) = 0 := by
    rw [← hdivImpl, Polynomial.map_add, aevalCoeff_5, zero_add, Polynomial.map_mul, map_mul, ← hV, hBoundaryEqCanonicalHeights, zero_mul]
  have hSpecIdentity_7 : H.map (spec k ω) =
      G.map (mvPolynomialInProof_39 k) - Polynomial.C (mvPolynomialInProof_39 k den) ^ e * Q.map (spec k ω) := by
    rw [hPInProof_3, Polynomial.map_sub, Polynomial.map_mul, renameIdentity_12, renameIdentity_12,
      Polynomial.map_pow, Polynomial.map_C]
  rw [hSpecIdentity_7, map_sub, map_mul, map_pow, sub_eq_zero] at hLinearMapEqInfEqRight
  rw [hLinearMapEqInfEqRight, mul_comm (L (Polynomial.C (mvPolynomialInProof_39 k den)) ^ e)] at hL
  have hu : IsUnit (L (Polynomial.C (mvPolynomialInProof_39 k den)) ^ e) :=
    (IsLocalization.Away.algebraMap_isUnit (S := LocalizationAwayCarrier_3 V (mvPolynomialInProof_39 k den))
      (Ideal.Quotient.mk (Ideal.span {V}) (Polynomial.C (mvPolynomialInProof_39 k den)))).pow e
  exact hu.mul_left_inj.mp hL

end Arithmetic.EffectiveAlgebra.NumInvSelfTheory
