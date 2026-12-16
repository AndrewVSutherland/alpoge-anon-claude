module
public import P.EllipticGaloisImages.LargeImageFrames.Frame
public import P.EllipticGaloisImages.LargeImageFrames.RangeNatDegree
public import P.EllipticGaloisImages.LargeImageFrames.PowDvdC
public import P.EllipticGaloisImages.LargeImageFrames.ExistsAnalyticAtNhds
public import P.EllipticGaloisImages.LargeImageFrames.IsRoot
public import P.EllipticGaloisImages.FrickeFunctions.HasDerivAtGtModularForm

@[expose] public section

namespace Corollaries.LargeModPImage


open Polynomial UpperHalfPlane Filter

private lemma analyticAtGtOfComplex_4 (τ : ℍ) :
    AnalyticAt ℂ (fun z : ℂ => modularFormDiscriminant (ofComplex z)) (τ : ℂ) :=
  (DifferentiableOn.analyticOnNhd (fun z hz =>
    (hasDerivAtGtOfComplex ⟨z, hz⟩).differentiableAt.differentiableWithinAt)
    isOpen_upperHalfPlaneSet) τ τ.im_pos

private lemma evalRingHomEqMvPolynomial_2 {K : Subfield ℂ} (x₀ : K) (y : ℂ) :
    (evalRingHom y).comp ((mapRingHom K.subtype).comp
      (MvPolynomial.eval₂Hom (Polynomial.C.comp (RingHom.id K)) ![Polynomial.C x₀, Polynomial.X])) =
    (MvPolynomial.eval ![(x₀ : ℂ), y]).comp (MvPolynomial.map K.subtype) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp
  · intro i
    fin_cases i <;> simp

private lemma ringHomEqMvPolynomial {K : Subfield ℂ} (Q : Polynomial (MvPolynomial (Fin 2) K))
    (x₀ : K) (y : ℂ) :
    ((mvPolynomialEval_9 (RingHom.id K) Q x₀).map (mapRingHom K.subtype)).map (evalRingHom y) =
      Q.map ((MvPolynomial.eval ![(x₀ : ℂ), y]).comp (MvPolynomial.map K.subtype)) := by
  rw [mvPolynomialEval_9, Polynomial.map_map, Polynomial.map_map, RingHom.comp_assoc,
    ← evalRingHomEqMvPolynomial_2 x₀ y]

theorem continuousAtMemRingHom {K : Subfield ℂ} (Q : Polynomial (MvPolynomial (Fin 2) K))
    (hQ : Q.Monic) {ιF : Type} [Fintype ιF] (F : ιF → ℍ → ℍ → ℂ)
    (hprodImpl : ∀ z₁ z₂ : ℍ, Q.map ((MvPolynomial.eval ![modularFormDiscriminant z₁, modularFormDiscriminant z₂]).comp
      (MvPolynomial.map K.subtype)) = ∏ k, (X - C (F k z₁ z₂)))
    (τ₀ τ₁ : ℍ) (x₀ x₁ : K) (hx₀ : (x₀ : ℂ) = modularFormDiscriminant τ₀) (hx₁ : (x₁ : ℂ) = modularFormDiscriminant τ₁)
    (h0 : modularFormDiscriminant τ₁ ≠ 0) (h1728 : modularFormDiscriminant τ₁ ≠ 1728) (e : ℕ)
    (hF : ∀ k, AnalyticAt ℂ (fun z => F k τ₀ (ofComplex z)) τ₁ ∧
      (e : ℕ∞) ≤ analyticOrderAt (fun z => F k τ₀ (ofComplex z)) τ₁) :
    (∀ i, (X - C x₁) ^ ((Q.natDegree - i) * e) ∣ (mvPolynomialEval_9 (RingHom.id K) Q x₀).coeff i) ∧
    ∀ (k₀ : ιF) (H : ℂ → ℂ), ContinuousAt H τ₁ →
      (∀ᶠ z in nhds (τ₁ : ℂ), F k₀ τ₀ (ofComplex z) = (modularFormDiscriminant (ofComplex z) - modularFormDiscriminant τ₁) ^ e * H z) →
      ∀ h : H τ₁ ∈ K, (rangeNatDegree_5 (mvPolynomialEval_9 (RingHom.id K) Q x₀) x₁ e).IsRoot ⟨H τ₁, h⟩ := by
  classical
  set S := mvPolynomialEval_9 (RingHom.id K) Q x₀ with hS
  have hMonicIdentity_13 : S.Monic := hQ.map _
  have hNatDegreeIdentity_15 : S.natDegree = Q.natDegree := hQ.natDegree_map _
  have hcard : Fintype.card ιF = Q.natDegree := by
    have h := congrArg natDegree (hprodImpl τ₀ τ₀)
    rw [hQ.natDegree_map, natDegree_prod_of_monic _ _ (fun k _ => monic_X_sub_C _)] at h
    simpa using h.symm
  have hP : ∀ w : ℍ, (S.map (mapRingHom K.subtype)).map (evalRingHom (modularFormDiscriminant w)) =
      ∏ k, (X - C (F k τ₀ w)) := by
    intro w
    rw [hS, ringHomEqMvPolynomial, hx₀]
    exact hprodImpl τ₀ w
  have hcoefImpl : ∀ i ≤ Q.natDegree, ∀ z : ℂ,
      ((S.coeff i).map K.subtype).eval (modularFormDiscriminant (ofComplex z)) =
        ∑ t ∈ (Finset.univ : Finset ιF).powersetCard (Q.natDegree - i),
          ∏ k ∈ t, -F k τ₀ (ofComplex z) := by
    intro i hi z
    have h3 := congrArg (fun p => p.coeff i) (hP (ofComplex z))
    simp only [coeff_map, coe_mapRingHom, coe_evalRingHom] at h3
    rw [h3]
    simp_rw [sub_eq_add_neg, ← map_neg C]
    rw [Finset.prod_X_add_C_coeff _ _ (by simpa [hcard] using hi)]
    simp only [Finset.card_univ, hcard]
  have hdvd : ∀ i, (X - C x₁) ^ ((Q.natDegree - i) * e) ∣ S.coeff i := by
    intro i
    by_cases hi : i ≤ Q.natDegree
    swap
    · simp [Nat.sub_eq_zero_of_le (le_of_not_ge hi)]
    apply powDvdC K.subtype _ τ₁ x₁ hx₁ h0 h1728
    rw [show (fun z : ℂ => ((S.coeff i).map K.subtype).eval (modularFormDiscriminant (ofComplex z))) =
      fun z => ∑ t ∈ (Finset.univ : Finset ιF).powersetCard (Q.natDegree - i),
          ∏ k ∈ t, -F k τ₀ (ofComplex z) from funext (hcoefImpl i hi)]
    have hg : ∀ k, ∃ g : ℂ → ℂ, AnalyticAt ℂ g τ₁ ∧
        ∀ᶠ z in nhds (τ₁ : ℂ), F k τ₀ (ofComplex z) = (z - τ₁) ^ e • g z :=
      fun k => (natCast_le_analyticOrderAt (hF k).1).mp (hF k).2
    choose g hga hgeqImpl using hg
    refine (natCast_le_analyticOrderAt ?_).mpr
      ⟨fun z => ∑ t ∈ (Finset.univ : Finset ιF).powersetCard (Q.natDegree - i),
        ∏ k ∈ t, -g k z, ?_, ?_⟩
    · exact Finset.analyticAt_fun_sum _ fun t _ =>
        Finset.analyticAt_fun_prod _ fun k _ => (hF k).1.neg
    · exact Finset.analyticAt_fun_sum _ fun t _ =>
        Finset.analyticAt_fun_prod _ fun k _ => (hga k).neg
    · filter_upwards [Filter.eventually_all.mpr hgeqImpl] with z hz
      rw [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_powersetCard] at ht
      rw [Finset.prod_congr rfl fun k _ => show -F k τ₀ (ofComplex z) =
        (z - τ₁) ^ e * -g k z by rw [hz k, smul_eq_mul]; ring]
      rw [Finset.prod_mul_distrib, Finset.prod_const, ht.2, ← pow_mul, mul_comm e]
  refine ⟨hdvd, ?_⟩
  intro k₀ H hHc hHeq hmem
  have hq : ∀ k, ∃ DenEqvCondition : ℂ → ℂ, AnalyticAt ℂ DenEqvCondition τ₁ ∧
      (∀ᶠ z in nhds (τ₁ : ℂ), F k τ₀ (ofComplex z) = (modularFormDiscriminant (ofComplex z) - modularFormDiscriminant τ₁) ^ e * DenEqvCondition z) ∧
      (analyticOrderAt (fun z => F k τ₀ (ofComplex z)) τ₁ = e → DenEqvCondition τ₁ ≠ 0) :=
    fun k => existsAnalyticAtNhds (hF k).1 h0 h1728 e (hF k).2
  choose DenEqvCondition ofComplexInProof_12 ofComplexInProof_11 _ using hq
  let H' : ιF → ℂ → ℂ := fun k => if k = k₀ then H else DenEqvCondition k
  have hInrEqEval := analyticAtGtOfComplex_4 τ₁
  have hJne : ∀ᶠ z in nhdsWithin (τ₁ : ℂ) {(τ₁ : ℂ)}ᶜ, modularFormDiscriminant (ofComplex z) ≠ (x₁ : ℂ) := by
    rcases hInrEqEval.eventually_eq_or_eventually_ne (analyticAt_const (v := (x₁ : ℂ))) with h | h
    · exfalso
      have htop : ((2 : ℕ) : ℕ∞) ≤ analyticOrderAt
          (fun z : ℂ => ((X - C x₁).map K.subtype).eval (modularFormDiscriminant (ofComplex z))) (τ₁ : ℂ) := by
        rw [analyticOrderAt_eq_top.mpr]
        · exact le_top
        · filter_upwards [h] with z hz
          simp [hz]
      have hd := powDvdC K.subtype (X - C x₁) τ₁ x₁ hx₁ h0 h1728 2 htop
      have := natDegree_le_of_dvd hd (X_sub_C_ne_zero x₁)
      simp at this
    · exact h
  have oneLeExpExp := isRootInProof_2 (Q := S.map (mapRingHom K.subtype))
    (hMonicIdentity_13.map _) (x := (x₁ : ℂ)) (z₀ := (τ₁ : ℂ)) (e := e)
    (J := fun z => modularFormDiscriminant (ofComplex z)) hInrEqEval.continuousAt
    (by simp only [ofComplex_apply, hx₁]) hJne
    (F := fun k z => F k τ₀ (ofComplex z)) (H := H')
    (fun k => by
      by_cases hk : k = k₀
      · simp only [H', hk, ite_true]; exact hHc
      · simp only [H', hk, ite_false]; exact (ofComplexInProof_12 k).continuousAt)
    (by
      refine Filter.eventually_all.mpr fun k => ?_
      by_cases hk : k = k₀
      · subst hk
        filter_upwards [hHeq] with z hz
        simp only [H', ite_true, hz, hx₁]
      · filter_upwards [ofComplexInProof_11 k] with z hz
        simp only [H', hk, ite_false, hz, hx₁])
    (Filter.Eventually.of_forall fun z => hP (ofComplex z))
    (by
      intro i
      rw [(hMonicIdentity_13).natDegree_map, hNatDegreeIdentity_15, coeff_map, coe_mapRingHom]
      simpa using Polynomial.map_dvd K.subtype (hdvd i))
    k₀
  simp only [H', ite_true] at oneLeExpExp
  rw [← isRoot_map_iff (f := K.subtype) Subtype.coe_injective, mapRingHomIdentity_7]
  exact oneLeExpExp

end Corollaries.LargeModPImage
