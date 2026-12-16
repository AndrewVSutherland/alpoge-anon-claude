module
public import P.EffectiveHeightBounds.EffectiveElimination.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

variable {ι : Type} [DecidableEq ι] {K : Type} [Field K]

private abbrev AlgebraicClosureFractionRingCarrier (y : ι) (K : Type) [Field K] : Type :=
  AlgebraicClosure (FractionRing (MvPolynomial {v // v ≠ y} K))

private def mvPolynomialInProof_935 (y : ι) :
    MvPolynomial {v // v ≠ y} K →+* AlgebraicClosureFractionRingCarrier y K :=
  (algebraMap (FractionRing (MvPolynomial {v // v ≠ y} K)) (AlgebraicClosureFractionRingCarrier y K)).comp
    (algebraMap (MvPolynomial {v // v ≠ y} K) (FractionRing (MvPolynomial {v // v ≠ y} K)))

omit [DecidableEq ι] in
private lemma injectiveMvPolynomial_13 (y : ι) :
    Function.Injective (mvPolynomialInProof_935 (K := K) y) := by
  unfold mvPolynomialInProof_935
  rw [RingHom.coe_comp]
  exact (algebraMap (FractionRing (MvPolynomial {v // v ≠ y} K))
    (AlgebraicClosureFractionRingCarrier y K)).injective.comp (IsFractionRing.injective (MvPolynomial {v // v ≠ y} K) _)

private def mvPolynomialInProof_734 (y : ι) : K →+* AlgebraicClosureFractionRingCarrier y K :=
  (mvPolynomialInProof_935 y).comp C

private def mvPolynomialPolynomial_28 (y : ι) : MvPolynomial ι K →+* Polynomial (AlgebraicClosureFractionRingCarrier y K) :=
  (Polynomial.mapRingHom (mvPolynomialInProof_935 y)).comp
    ((optionEquivLeft K {v // v ≠ y}).toRingEquiv.toRingHom.comp
      (rename (Equiv.optionSubtypeNe y).symm).toRingHom)

private lemma injectiveInProof_221 (y : ι) : Function.Injective (mvPolynomialPolynomial_28 (K := K) y) :=
  (Polynomial.map_injective _ (injectiveMvPolynomial_13 y)).comp
    ((optionEquivLeft K _).injective.comp (rename_injective _ (Equiv.injective _)))

private lemma natDegreeLeDegreeOf_6 (y : ι) (p : MvPolynomial ι K) :
    (mvPolynomialPolynomial_28 y p).natDegree ≤ p.degreeOf y := by
  rw [degreeOf_eq_natDegree y p]
  exact Polynomial.natDegree_map_le

private lemma mvPolynomialEqPolynomial_30 (y : ι) :
    mvPolynomialPolynomial_28 y (X y : MvPolynomial ι K) = Polynomial.X := by
  simp [mvPolynomialPolynomial_28, optionEquivLeft_X_none]

private lemma mvPolynomialEqPolynomial_20 {y v : ι} (h : v ≠ y) :
    mvPolynomialPolynomial_28 y (X v : MvPolynomial ι K) = Polynomial.C (mvPolynomialInProof_935 y (X ⟨v, h⟩)) := by
  simp [mvPolynomialPolynomial_28, Equiv.optionSubtypeNe_symm_of_ne h, optionEquivLeft_X_some]

private lemma mvPolynomialEqPolynomial_31 (y : ι) (a : K) :
    mvPolynomialPolynomial_28 y (C a : MvPolynomial ι K) = Polynomial.C (mvPolynomialInProof_734 y a) := by
  simp [mvPolynomialPolynomial_28, mvPolynomialInProof_734, optionEquivLeft_C]

private def baseChangeToAffine (y : ι) (ρ : AlgebraicClosureFractionRingCarrier y K) (v : ι) : AlgebraicClosureFractionRingCarrier y K :=
  if h : v = y then ρ else mvPolynomialInProof_935 y (X ⟨v, h⟩)

private lemma evalIdentity_320 (y : ι) (ρ : AlgebraicClosureFractionRingCarrier y K) (p : MvPolynomial ι K) :
    (mvPolynomialPolynomial_28 y p).eval ρ = eval₂Hom (mvPolynomialInProof_734 y) (baseChangeToAffine y ρ) p := by
  have key : (Polynomial.evalRingHom ρ).comp (mvPolynomialPolynomial_28 y) =
      eval₂Hom (mvPolynomialInProof_734 y) (baseChangeToAffine y ρ) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [mvPolynomialEqPolynomial_31]
    · intro v
      by_cases h : v = y
      · subst h
        simp [mvPolynomialEqPolynomial_30, baseChangeToAffine]
      · simp [mvPolynomialEqPolynomial_20 h, baseChangeToAffine, h]
  exact RingHom.congr_fun key p

private lemma polynomialEqPderiv_6 (y : ι) (p : MvPolynomial ι K) :
    Polynomial.derivative (mvPolynomialPolynomial_28 y p) = mvPolynomialPolynomial_28 y (pderiv y p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [mvPolynomialEqPolynomial_31]
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    rw [map_mul, Polynomial.derivative_mul, hp, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      map_add, map_mul, map_mul, pderiv_X]
    by_cases h : v = y
    · subst h
      simp [mvPolynomialEqPolynomial_30]
      ring
    · simp [mvPolynomialEqPolynomial_20 h, Ne.symm h]
      ring

private lemma evalNeZero_66 (y : ι) {p : MvPolynomial ι K} (hy : y ∉ p.vars)
    (hp : p ≠ 0) (ρ : AlgebraicClosureFractionRingCarrier y K) : (mvPolynomialPolynomial_28 y p).eval ρ ≠ 0 := by
  have h0 : (mvPolynomialPolynomial_28 y p).natDegree = 0 := by
    refine Nat.eq_zero_of_le_zero ((natDegreeLeDegreeOf_6 y p).trans (le_of_eq ?_))
    rw [degreeOf_def, Multiset.count_eq_zero]
    intro hm
    exact hy (by rw [vars_def]; exact Multiset.mem_toFinset.2 hm)
  have hc := Polynomial.eq_C_of_natDegree_eq_zero h0
  intro he
  rw [hc, Polynomial.eval_C] at he
  rw [he, map_zero, ← map_zero (mvPolynomialPolynomial_28 (K := K) y)] at hc
  exact hp (injectiveInProof_221 y hc)

omit [DecidableEq ι] in
private lemma evalIdentity_502 {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) {g₁ g₂ : ι → S} {p : MvPolynomial ι R}
    (h : ∀ v ∈ p.vars, g₁ v = g₂ v) :
    eval₂Hom f g₁ p = eval₂Hom f g₂ p :=
  eval₂Hom_congr' rfl (fun i hi _ => h i hi) rfl

omit [DecidableEq ι] in
private lemma aevalEqEval_33 {S : Type*} [CommRing S] {_ : Algebra ℤ S} (x : ι → S)
    (q : MvPolynomial ι ℤ) : aeval x q = eval₂Hom (Int.castRingHom S) x q := by
  rw [aeval_def, coe_eval₂Hom, RingHom.ext_int (algebraMap ℤ S) (Int.castRingHom S)]

omit [DecidableEq ι] in
private lemma evalIdentity_319 (y : ι) (x : ι → AlgebraicClosureFractionRingCarrier y K) (q : MvPolynomial ι ℤ) :
    eval₂Hom (mvPolynomialInProof_734 y) x (map (Int.castRingHom K) q) =
      eval₂Hom (Int.castRingHom (AlgebraicClosureFractionRingCarrier y K)) x q := by
  rw [coe_eval₂Hom, coe_eval₂Hom, eval₂_map]
  congr 1
  exact RingHom.ext_int _ _

omit [DecidableEq ι] in
private lemma mvPolynomialLeDegreeOf {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (v : ι) (p : MvPolynomial ι R) : (map f p).degreeOf v ≤ p.degreeOf v := by
  classical
  rw [degreeOf_def, degreeOf_def]
  exact Multiset.count_le_of_le _ degrees_map_le

theorem mvPolynomialCastRingHom_4 : MvPolynomialVarsCondition_3 := by
  intro ι _ V P K _ r hrv hrd hΔ hvan
  classical
  have hmapImpl : ∀ q : MvPolynomial ι ℤ, q ∣ V.Δ → map (Int.castRingHom K) q ≠ 0 := by
    intro q hq h0
    apply hΔ
    have := map_dvd (map (Int.castRingHom K)) hq
    rw [h0] at this
    exact zero_dvd_iff.mp this
  have transcendentalAlgebraMap_9 : ∀ q : MvPolynomial ι ℤ, (∀ v ∈ q.vars, v ∉ V.dependent) →
      P.towerImpl ∉ (map (Int.castRingHom K) q).vars :=
    fun q hq hy => hq _ (vars_map (p := q) (f := Int.castRingHom K) hy) P.zMembership_3
  have hG := P.hEqnEqLeading
  set G := V.eqn ⟨P.towerImpl, P.zMembership_3⟩ with hGdef
  set g := mvPolynomialPolynomial_28 P.towerImpl (map (Int.castRingHom K) G) with hgdef
  have hlead := evalNeZero_66 P.towerImpl (transcendentalAlgebraMap_9 _ P.hVNotMemDependent)
    (hmapImpl _ P.hLeadingDivisibility)
  have hTowerIdentity : (mvPolynomialPolynomial_28 P.towerImpl (map (Int.castRingHom K) P.leading)).natDegree = 0 := by
    refine Nat.eq_zero_of_le_zero ((natDegreeLeDegreeOf_6 _ _).trans (le_of_eq ?_))
    rw [degreeOf_def, Multiset.count_eq_zero]
    intro hm
    exact transcendentalAlgebraMap_9 _ P.hVNotMemDependent (by rw [vars_def]; exact Multiset.mem_toFinset.2 hm)
  have hlc := Polynomial.eq_C_of_natDegree_eq_zero hTowerIdentity
  have hc0 : (mvPolynomialPolynomial_28 P.towerImpl (map (Int.castRingHom K) P.leading)).coeff 0 ≠ 0 := by
    have h := hlead 0
    rwa [hlc, Polynomial.eval_C] at h
  have hNatDegreeMapOfLeadingCoeffNeZero : g.natDegree = P.degree := by
    rw [hgdef, hG, map_add, map_mul, map_pow, map_add, map_mul, map_pow, hlc, map_X,
      mvPolynomialEqPolynomial_30, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_C_mul_X_pow _ _ hc0
    · rw [Polynomial.natDegree_C_mul_X_pow _ _ hc0]
      exact (natDegreeLeDegreeOf_6 _ _).trans_lt
        ((mvPolynomialLeDegreeOf _ _ _).trans_lt P.hRemainderLtDegree)
  have hg0 : g ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hNatDegreeMapOfLeadingCoeffNeZero
    exact P.degree_pos.ne hNatDegreeMapOfLeadingCoeffNeZero
  have hAevalGtElim_2 : ∀ ρ, g.IsRoot ρ → ¬ (Polynomial.derivative g).IsRoot ρ := by
    intro ρ hρ hd
    have hb := congrArg (fun q => (mvPolynomialPolynomial_28 P.towerImpl (map (Int.castRingHom K) q)).eval ρ)
      P.normIdentity_2
    simp only [map_add, map_mul, Polynomial.eval_add, Polynomial.eval_mul] at hb
    rw [← pderiv_map, ← polynomialEqPderiv_6, ← hgdef] at hb
    rw [Polynomial.IsRoot.def] at hρ hd
    rw [hρ, hd, mul_zero, mul_zero, add_zero] at hb
    exact evalNeZero_66 P.towerImpl (transcendentalAlgebraMap_9 _ P.hVNotMemDependent_3)
      (hmapImpl _ P.hDiscriminantDivisibility) ρ hb.symm
  have hRootEqBy : g.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro t
    rw [Polynomial.count_roots]
    by_contra h
    obtain ⟨h0, h1⟩ := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hg0).1 (not_le.1 h)
    exact hAevalGtElim_2 t h0 h1
  have hcard : g.roots.toFinset.card = P.degree := by
    rw [Multiset.toFinset_card_of_nodup hRootEqBy, IsAlgClosed.card_roots_eq_natDegree, hNatDegreeMapOfLeadingCoeffNeZero]
  have hAevalIdentity_16 : ∀ ρ ∈ g.roots.toFinset, (mvPolynomialPolynomial_28 P.towerImpl r).eval ρ = 0 := by
    intro ρ hρ
    have oneLeExpExp : g.eval ρ = 0 := (Polynomial.mem_roots hg0).1 (Multiset.mem_toFinset.1 hρ)
    set pt := baseChangeToAffine P.towerImpl ρ with hptImpl
    set ev := eval₂Hom (Int.castRingHom (AlgebraicClosureFractionRingCarrier P.towerImpl K)) with logHeightLeFinrank
    let x : ι → AlgebraicClosureFractionRingCarrier P.towerImpl K := fun v =>
      if v ∈ V.dependent ∧ v ≠ P.towerImpl then ev pt (P.aevalDistinct_3 v) / ev pt P.denominator
      else pt v
    have hagreeImpl : ∀ v, (v ∉ V.dependent ∨ v = P.towerImpl) → x v = pt v := by
      intro v hvImpl
      simp only [x]
      rw [ite_eq_right (by tauto)]
    have hden : ev pt P.denominator ≠ 0 := by
      rw [logHeightLeFinrank, ← evalIdentity_319, ← evalIdentity_320]
      exact evalNeZero_66 P.towerImpl (transcendentalAlgebraMap_9 _ P.hVNotMemDependent_2)
        (hmapImpl _ P.hDenominatorDivisibility) ρ
    have heq : ∀ i, eval₂Hom (Int.castRingHom (AlgebraicClosureFractionRingCarrier P.towerImpl K)) x (V.eqn i) = 0 := by
      rintro ⟨i, hi⟩
      by_cases hOneDivPosIdentity : i = P.towerImpl
      · have hsub : (⟨i, hi⟩ : V.dependent) = ⟨P.towerImpl, P.zMembership_3⟩ := Subtype.ext hOneDivPosIdentity
        rw [hsub, evalIdentity_502 _ (g₂ := pt)
          (fun v hvImpl => hagreeImpl v (P.hVarsEqTower v hvImpl)), ← hGdef, ← evalIdentity_319,
          ← evalIdentity_320, ← hgdef]
        exact oneLeExpExp
      · rw [P.hTowerDistinct ⟨i, hi⟩ hOneDivPosIdentity, map_sub, map_mul, eval₂Hom_X',
          evalIdentity_502 _ (g₂ := pt)
            (fun v hvImpl => hagreeImpl v (Or.inl (P.hVNotMemDependent_2 v hvImpl))),
          evalIdentity_502 _ (g₂ := pt) (p := P.aevalDistinct_3 i)
            (fun v hvImpl => hagreeImpl v (P.dependentTower i hi hOneDivPosIdentity v hvImpl))]
        simp only [x, ite_eq_left (And.intro hi hOneDivPosIdentity)]
        rw [← logHeightLeFinrank, mul_div_cancel₀ _ hden, sub_self]
    have hr := @hvan (AlgebraicClosureFractionRingCarrier P.towerImpl K) _ (mvPolynomialInProof_734 P.towerImpl).toAlgebra x
      (fun i => by rw [aevalEqEval_33]; exact heq i)
    rw [evalIdentity_320, ← evalIdentity_502 _ (fun v hvImpl => hagreeImpl v (hrv v hvImpl))]
    exact hr
  have hzeroImpl := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (mvPolynomialPolynomial_28 P.towerImpl r)
    g.roots.toFinset hAevalIdentity_16 (by rw [hcard]; exact (natDegreeLeDegreeOf_6 _ r).trans_lt hrd)
  exact injectiveInProof_221 P.towerImpl (hzeroImpl.trans (map_zero _).symm)

end Arithmetic.AbelianHeights
