import P.PointedCurveHeights.SmoothPlaneCurves.PointedCech

open MvPolynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PlaneCurves

private lemma homogeneousComponentIdentity_10 {σ L : Type} [CommRing L]
    (A B : MvPolynomial σ L) :
    homogeneousComponent (A.totalDegree + B.totalDegree) (A * B) =
      homogeneousComponent A.totalDegree A * homogeneousComponent B.totalDegree B := by
  classical
  have key : ∀ i ∈ Finset.range (A.totalDegree + 1), ∀ j ∈ Finset.range (B.totalDegree + 1),
      homogeneousComponent (A.totalDegree + B.totalDegree)
          (homogeneousComponent i A * homogeneousComponent j B) =
        if i = A.totalDegree ∧ j = B.totalDegree then
          homogeneousComponent A.totalDegree A * homogeneousComponent B.totalDegree B else 0 := by
    intro i hi j hj
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr
      ((homogeneousComponent_isHomogeneous i A).mul (homogeneousComponent_isHomogeneous j B)))]
    simp only [Finset.mem_range] at hi hj
    by_cases h : i = A.totalDegree ∧ j = B.totalDegree
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · have h' : ¬(A.totalDegree + B.totalDegree = i + j) := by omega
      simp only [h, h', ↓reduceIte]
  have hAB : A * B = (∑ i ∈ Finset.range (A.totalDegree + 1), homogeneousComponent i A) *
      ∑ j ∈ Finset.range (B.totalDegree + 1), homogeneousComponent j B := by
    rw [sum_homogeneousComponent, sum_homogeneousComponent]
  rw [hAB, Finset.sum_mul_sum, map_sum]
  rw [Finset.sum_congr rfl fun i hi => (map_sum _ _ _).trans
    (Finset.sum_congr rfl fun j hj => key i hi j hj)]
  simp [ite_and, Finset.sum_ite_eq']

private lemma irreducibleInProof_3 {L : Type} [Field L]
    (meet : ∀ (a b : ℕ) (G H : MvPolynomial (Fin 3) L), 0 < a → 0 < b → G.IsHomogeneous a →
      H.IsHomogeneous b → ∃ x ≠ (0 : Fin 3 → L), eval x G = 0 ∧ eval x H = 0)
    {δ : ℕ} {G : MvPolynomial (Fin 3) L} (hG : G.IsHomogeneous δ) (hδ : 0 < δ) (h0 : G ≠ 0)
    (hsmooth : ∀ x : Fin 3 → L, eval x G = 0 → (∀ i, eval x (pderiv i G) = 0) → x = 0) :
    Irreducible G := by
  classical
  have hdegImpl : G.totalDegree = δ := hG.totalDegree h0
  refine irreducible_iff.mpr ⟨fun hu => ?_, fun A B hAB => ?_⟩
  · obtain ⟨v, hvImpl⟩ := hu.exists_right_inv
    have hv0Impl : v ≠ 0 := by rintro rfl; simp at hvImpl
    have := totalDegree_mul_of_isDomain h0 hv0Impl
    rw [hvImpl, totalDegree_one] at this
    omega
  · have hA0Impl : A ≠ 0 := by rintro rfl; simp_all
    have hB0 : B ≠ 0 := by rintro rfl; simp_all
    have hsum : A.totalDegree   + B.totalDegree = δ := by
      rw [← hdegImpl, hAB, totalDegree_mul_of_isDomain hA0Impl hB0]
    have isUnitIdentity : ∀ P : MvPolynomial (Fin 3) L, P ≠ 0 → P.totalDegree = 0 → IsUnit P := by
      intro P hP hd
      rw [totalDegree_eq_zero_iff_eq_C.mp hd] at hP ⊢
      exact (Ne.isUnit fun h => hP (by rw [h, C_0])).map C
    by_contra hNeInProof
    push Not at hNeInProof
    have ha : 0 < A.totalDegree := Nat.pos_of_ne_zero fun h => hNeInProof.1 (isUnitIdentity A hA0Impl h)
    have hb : 0 < B.totalDegree := Nat.pos_of_ne_zero fun h => hNeInProof.2 (isUnitIdentity B hB0 h)
    have hGeq : G = homogeneousComponent A.totalDegree A * homogeneousComponent B.totalDegree B := by
      rw [← homogeneousComponentIdentity_10, ← hAB, hsum,
        homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr hG)]
      simp
    obtain ⟨x, hx0, hxA, hxB⟩ := meet _ _ _ _ ha hb (homogeneousComponent_isHomogeneous _ A)
      (homogeneousComponent_isHomogeneous _ B)
    refine hx0 (hsmooth x (by rw [hGeq, eval_mul, hxA, zero_mul]) fun i => ?_)
    rw [hGeq, Derivation.leibniz, smul_eq_mul, smul_eq_mul, eval_add, eval_mul, eval_mul, hxA,
      hxB, zero_mul, zero_mul, add_zero]

private lemma polynomialCoeff_3 {R : Type} [CommRing R] {δ : ℕ} {G : MvPolynomial (Fin 3) R}
    (hG : G.IsHomogeneous δ) (h1 : G.coeff (Finsupp.single 0 δ) = 1) :
    (finSuccEquiv R 2 G).Monic := by
  refine Polynomial.monic_of_natDegree_le_of_coeff_eq_one δ ?_ ?_
  · rw [natDegree_finSuccEquiv]
    exact (degreeOf_le_totalDegree G 0).trans hG.totalDegree_le
  · ext m
    rw [finSuccEquiv_coeff_coeff]
    by_cases hm : m = 0
    · subst hm
      have : Finsupp.cons δ (0 : Fin 2 →₀ ℕ) = Finsupp.single 0 δ := by
        ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
      simp [this, h1]
    · have hd : (Finsupp.cons δ m).degree ≠ δ := by
        rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ]
        simp only [Finsupp.cons_zero, Finsupp.cons_succ]
        intro h
        apply hm
        ext j
        have : ∑ i : Fin 2, m i = 0 := by omega
        simpa using (Finset.sum_eq_zero_iff.mp this) j (Finset.mem_univ j)
      simp [hG.coeff_eq_zero hd, coeff_one, Ne.symm hm]

private lemma gDvdH {A B : Type} [CommRing A] [CommRing B] {f : A →+* B}
    (hf : Function.Injective f) {g h : Polynomial A} (hg : g.Monic) (hd : g.map f ∣ h.map f) :
    g ∣ h := by
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd hg]
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd (hg.map f), ← Polynomial.map_modByMonic f hg] at hd
  exact Polynomial.map_injective f hf (by simpa using hd)

private lemma qEqZero_2 {L : Type} [Field L] {k : ℕ} {Q : MvPolynomial (Fin 2) L}
    (hQ : Q.IsHomogeneous k) (h : aeval ![(HahnSeries.single 1 1 : L⸨X⸩), 1] Q = 0) : Q = 0 := by
  have hp : (aeval ![Polynomial.X, 1] Q).homogenize k = Q :=
    Polynomial.homogenize_eq_of_isHomogeneous hQ rfl
  have hmapImpl : aeval ![(HahnSeries.single 1 1 : L⸨X⸩), 1] Q =
      algebraMap (Polynomial L) L⸨X⸩ (aeval ![Polynomial.X, 1] Q) := by
    rw [aeval_def, aeval_def, hom_eval₂]
    congr 1
    · ext a m
      simp only [RingHom.coe_comp, Function.comp_apply, HahnSeries.algebraMap_apply']
      congr 2
      rw [Polynomial.algebraMap_eq, show algebraMap (Polynomial L) (PowerSeries L) (Polynomial.C a) =
        PowerSeries.C a from Polynomial.coe_C a]
      rfl
    · funext i
      fin_cases i <;> simp
  rw [hmapImpl, ← map_zero (algebraMap (Polynomial L) L⸨X⸩)] at h
  rw [← hp, Polynomial.algebraMap_hahnSeries_injective ℤ h, Polynomial.homogenize_zero]

private lemma aevalIdentity_337 {R L : Type} [CommRing R] [CommRing L] (φ : R →+* L)
    (X : Fin 3 → R⸨X⸩) (P : MvPolynomial (Fin 3) R) :
    aeval (fun i => (X i).map φ) (map φ P) = (aeval X P).map φ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    ext m
    simp only [map_C, aeval_C]
    rw [HahnSeries.algebraMap_apply', HahnSeries.algebraMap_apply']
    simp [HahnSeries.coeff_single, apply_ite φ]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    ext m
    simp
  | mul_X p i hp =>
    simp only [map_mul, map_X, aeval_X, hp]
    exact (HahnSeries.map_mul (φ : R →ₙ+* L)).symm

private lemma finSuccEquivIdentity_3 {R L : Type} [CommRing R] [CommRing L] (φ : R →+* L)
    (P : MvPolynomial (Fin 3) R) :
    (finSuccEquiv R 2 P).map (map φ) = finSuccEquiv L 2 (map φ P) := by
  have : (Polynomial.mapRingHom (map φ)).comp (finSuccEquiv R 2).toAlgHom.toRingHom =
      (finSuccEquiv L 2).toAlgHom.toRingHom.comp (map φ) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have hR := (finSuccEquiv R 2).commutes r
      have hL := (finSuccEquiv L 2).commutes (φ r)
      rw [MvPolynomial.algebraMap_eq] at hR hL
      simp [hR, hL, Polynomial.algebraMap_apply]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [finSuccEquiv_X_zero, finSuccEquiv_X_succ]
  exact RingHom.congr_fun this P

private lemma mvPolynomialEqPolynomial {L : Type} [CommRing L] (p : MvPolynomial (Fin 2) L) :
    finSuccEquiv L 2 (rename Fin.succ p) = Polynomial.C p := by
  have : ((finSuccEquiv L 2).toAlgHom.comp (rename Fin.succ)) =
      (Polynomial.CAlgHom : MvPolynomial (Fin 2) L →ₐ[L] Polynomial (MvPolynomial (Fin 2) L)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [finSuccEquiv_X_succ]
  exact congrArg (fun f => f p) this

attribute [local instance] MvPolynomial.gradedAlgebra in
private lemma finSuccEquivDivisibility {L : Type} [Field L] {δ n : ℕ}
    {G H : MvPolynomial (Fin 3) L} (hG : G.IsHomogeneous δ) (hH : H.IsHomogeneous n)
    (hirr : Irreducible G) (h1 : G.coeff (Finsupp.single 0 δ) = 1) (Y : Fin 3 → L⸨X⸩)
    (hHahnSeriesIdentity : Y 1 = HahnSeries.single 1 1) (hOneIdentity_12 : Y 2 = 1) (evalAlgebraMapInProof_5 : aeval Y G = 0)
    (hAevalEqZero_4 : aeval Y H = 0) :
    (finSuccEquiv L 2 G).map (algebraMap (MvPolynomial (Fin 2) L)
        (FractionRing (MvPolynomial (Fin 2) L))) ∣
      (finSuccEquiv L 2 H).map (algebraMap (MvPolynomial (Fin 2) L)
        (FractionRing (MvPolynomial (Fin 2) L))) := by
  classical
  set A := MvPolynomial (Fin 2) L
  set F := FractionRing A
  set e := finSuccEquiv L 2
  have hmonImpl : (e G).Monic := polynomialCoeff_3 hG h1
  have hIrreducibleEqMulEquiv_2 : Irreducible (e G) := (MulEquiv.irreducible_iff e.toMulEquiv).mpr hirr
  have hIrreducibleIdentity_3 : Irreducible ((e G).map (algebraMap A F)) :=
    hmonImpl.irreducible_iff_irreducible_map_fraction_map.mp hIrreducibleEqMulEquiv_2
  by_contra hnd
  obtain ⟨a, b, hab⟩ : IsCoprime ((e G).map (algebraMap A F)) ((e H).map (algebraMap A F)) := by
    rwa [hIrreducibleIdentity_3.dvd_iff_not_isCoprime, not_not] at hnd
  obtain ⟨uniformPointsSucc, hIsLocalizationIntegerNormalization_2, hda⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) a
  obtain ⟨dbImpl, hIsLocalizationIntegerNormalization_3, hdb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) b
  set a' := IsLocalization.integerNormalization (nonZeroDivisors A) a
  set b' := IsLocalization.integerNormalization (nonZeroDivisors A) b
  set c : A := uniformPointsSucc * dbImpl
  have hc : c ≠ 0 := mul_ne_zero (nonZeroDivisors.ne_zero hIsLocalizationIntegerNormalization_2) (nonZeroDivisors.ne_zero hIsLocalizationIntegerNormalization_3)
  have hrel : Polynomial.C dbImpl * a' * e G + Polynomial.C uniformPointsSucc * b' * e H =
      Polynomial.C c := by
    apply Polynomial.map_injective (algebraMap A F) (IsFractionRing.injective A F)
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hda, hdb, c, map_mul,
      Algebra.smul_def, Polynomial.algebraMap_apply]
    linear_combination (Polynomial.C (algebraMap A F uniformPointsSucc) * Polynomial.C (algebraMap A F dbImpl)) * hab
  have hmem : rename Fin.succ c ∈ Ideal.span {G, H} := by
    have : rename Fin.succ c = e.symm (Polynomial.C dbImpl * a') * G +
        e.symm (Polynomial.C uniformPointsSucc * b') * H := by
      apply e.injective
      rw [mvPolynomialEqPolynomial, ← hrel]
      simp only [map_add, map_mul, AlgEquiv.apply_symm_apply]
    rw [this, Ideal.mem_span_pair]
    exact ⟨_, _, rfl⟩
  have hI : (Ideal.span {G, H}).IsHomogeneous (homogeneousSubmodule (Fin 3) L) := by
    apply Ideal.homogeneous_span
    rintro x (rfl | rfl)
    · exact ⟨δ, (mem_homogeneousSubmodule δ _).mpr hG⟩
    · exact ⟨n, (mem_homogeneousSubmodule n _).mpr hH⟩
  obtain ⟨k, hk⟩ : ∃ k, homogeneousComponent k c ≠ 0 := by
    by_contra! h
    apply hc
    rw [← sum_homogeneousComponent c]
    exact Finset.sum_eq_zero fun i _ => h i
  have hq := homogeneousComponent_mem_of_mem hI hmem k
  rw [← rename_homogeneousComponent] at hq
  obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp hq
  have hzeroImpl : aeval Y (rename Fin.succ (homogeneousComponent k c)) = 0 := by
    rw [← huv]
    simp [evalAlgebraMapInProof_5, hAevalEqZero_4]
  have hYLeS : (Y ∘ Fin.succ) = ![(HahnSeries.single 1 1 : L⸨X⸩), 1] := by
    funext i
    fin_cases i <;> simp [hHahnSeriesIdentity, hOneIdentity_12]
  rw [aeval_rename, hYLeS] at hzeroImpl
  exact hk (qEqZero_2 (homogeneousComponent_isHomogeneous k c) hzeroImpl)

theorem eqZeroOrPosTotalDegreeEqZeroIffEqC : LiftEtaleCoordinatesCondition := by
  intro arithmeticInProof_224 δ R _ _ G X hpos n H hH hHLeAdd
  obtain ⟨hG, hsmImpl, h1, hClosedBallMembership, hX1, ρ, hbrImpl⟩ := hpos
  rcases Nat.eq_zero_or_pos δ with rfl | hδ
  · have hG1Impl : G = 1 := by
      rw [totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hG.totalDegree_le)]
      simpa using congrArg C h1
    simp [hG1Impl]
  set K := FractionRing R
  set L := AlgebraicClosure K
  set φ : R →+* L := (algebraMap K L).comp (algebraMap R K)
  have hφ : Function.Injective φ :=
    (algebraMap K L).injective.comp (IsFractionRing.injective R K)
  set τ : Fin 3 ≃ Fin 3 := finRotate 3
  have hτ2 : τ 2 = 0 := by decide
  have logMax_19 : (map φ G).IsHomogeneous δ := hG.map φ
  have hCoeffEqCoeffMap : (map φ G).coeff (Finsupp.single 2 δ) = 1 := by simp [coeff_map, h1]
  have hirr : Irreducible (map φ G) := by
    refine irreducibleInProof_3 (arithmeticInProof_224 L).1 logMax_19 hδ (fun h => by simp [h] at hCoeffEqCoeffMap) fun x hx hd => ?_
    refine hsmImpl L φ x (by simpa [eval_map] using hx) fun i => ?_
    simpa [pderiv_map, eval_map] using hd i
  have hirr' : Irreducible (rename τ (map φ G)) :=
    (MulEquiv.irreducible_iff (renameEquiv L τ).toMulEquiv).mpr hirr
  have h1Impl : (rename τ (map φ G)).coeff (Finsupp.single 0 δ) = 1 := by
    rw [← hτ2, ← Finsupp.mapDomain_single, coeff_rename_mapDomain _ τ.injective, hCoeffEqCoeffMap]
  set Y : Fin 3 → L⸨X⸩ := fun i => (X (τ.symm i)).map φ
  have hYMemSubmoduleDep : (fun i => Y (τ i)) = fun i => (X i).map φ := by
    funext i; simp [Y]
  have hHahnSeriesIdentity : Y 1 = HahnSeries.single 1 1 := by
    have : τ.symm 1 = 0 := by decide
    simp only [Y, this, hClosedBallMembership]
    ext m
    simp [HahnSeries.coeff_single, apply_ite φ]
  have hOneIdentity_12 : Y 2 = 1 := by
    have : τ.symm 2 = 1 := by decide
    simp only [Y, this, hX1]
    ext m
    simp [HahnSeries.coeff_one, apply_ite φ]
  have evalAlgebraMapInProof_5 : aeval Y (rename τ (map φ G)) = 0 := by
    rw [aeval_rename, Function.comp_def, hYMemSubmoduleDep, aevalIdentity_337, hbrImpl.1]
    ext m; simp
  have hAevalEqZero_4 : aeval Y (rename τ (map φ H)) = 0 := by
    rw [aeval_rename, Function.comp_def, hYMemSubmoduleDep, aevalIdentity_337, hHLeAdd]
    ext m; simp
  have hdvd := finSuccEquivDivisibility (logMax_19.rename_isHomogeneous) ((hH.map φ).rename_isHomogeneous)
    hirr' h1Impl Y hHahnSeriesIdentity hOneIdentity_12 evalAlgebraMapInProof_5 hAevalEqZero_4
  set A := MvPolynomial (Fin 2) L
  set ι : MvPolynomial (Fin 2) R →+* FractionRing A :=
    (algebraMap A (FractionRing A)).comp (MvPolynomial.map φ)
  have hι : Function.Injective ι :=
    (IsFractionRing.injective A (FractionRing A)).comp (map_injective φ hφ)
  have hmonImpl : (finSuccEquiv R 2 (rename τ G)).Monic := by
    refine polynomialCoeff_3 hG.rename_isHomogeneous ?_
    rw [← hτ2, ← Finsupp.mapDomain_single, coeff_rename_mapDomain _ τ.injective, h1]
  have key : finSuccEquiv R 2 (rename τ G) ∣ finSuccEquiv R 2 (rename τ H) := by
    refine gDvdH hι hmonImpl ?_
    have e := fun P : MvPolynomial (Fin 3) R => (Polynomial.map_map (MvPolynomial.map φ)
      (algebraMap A (FractionRing A)) (finSuccEquiv R 2 P)).symm
    rw [e, e, finSuccEquivIdentity_3, finSuccEquivIdentity_3, map_rename, map_rename]
    exact hdvd
  have keyImpl := map_dvd (rename τ.symm) (map_dvd (finSuccEquiv R 2).symm key)
  simpa [rename_rename] using keyImpl

end Arithmetic.MilnorWood.PlaneCurves
