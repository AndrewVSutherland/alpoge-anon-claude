module
public import P.EffectiveHeightBounds.WittMinpolySplitting.DepthSplitting

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Polynomial ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials depthInProof

section mulInverseCancel

variable {ι A : Type} [CommRing A]

private lemma prodIdentity_161 (T : ι → Prop) [DecidablePred T] (f : ι → A) (n : ι)
    (hu : IsUnit (f n)) (m : ι →₀ ℕ) :
    (m.prod fun i e => f i ^ e) = f n ^ sumInProof_6 T m *
      m.prod fun i e => (if T i then f i * Ring.inverse (f n) else f i) ^ e := by
  simp only [Finsupp.prod, sumInProof_6, Finsupp.sum]
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs
  · rw [← mul_pow, mul_left_comm, Ring.mul_inverse_cancel _ hu, mul_one]
  · rw [pow_zero, one_mul]

private lemma mvPolynomialEqSupport_15 (T : ι → Prop) [DecidablePred T] (n : ι) (E : MvPolynomial ι ℤ)
    (f g : ι → A) (hu : IsUnit (f n))
    (hg : ∀ i, g i = if T i then f i * Ring.inverse (f n) else f i) :
    MvPolynomial.eval₂ (Int.castRingHom A) f (mvPolynomialInProof_109 T n E) =
      f n ^ E.support.sup (sumInProof_6 T) * MvPolynomial.eval₂ (Int.castRingHom A) g E := by
  have hg' : g = fun i => if T i then f i * Ring.inverse (f n) else f i := funext hg
  subst hg'
  conv_rhs => enter [2]; rw [E.as_sum]
  simp only [mvPolynomialInProof_109, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (by simp), prodIdentity_161 T f n hu m]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le
    (Finset.le_sup (f := sumInProof_6 T) hm)
  rw [hk, Nat.add_sub_cancel_left, pow_add]
  ring

end mulInverseCancel

variable {𝒞 : Cone} {d₀ d' : ℕ} {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private lemma notInrInl {c : Bool} {t : depthInProof 𝒞 d₀ d'}
    (h : inlInr_7 c t) : ¬ inrInl_4 t := by
  rcases t with ⟨c', v⟩ | t
  · simp [inrInl_4]
  · simp [inlInr_7] at h

private lemma notSimpAll_2 {t : depthInProof 𝒞 d₀ d'} (h : inlInr_7 true t) :
    ¬ inlInr_7 false t := by
  rcases t with ⟨c', _ | v⟩ | t
  · simp [inlInr_7] at h
  · simp only [inlInr_7] at h ⊢
    simp [h]
  · simp [inlInr_7] at h

private lemma notDen (c c' : Bool) :
    ¬ inlInr_7 c (den c' : depthInProof 𝒞 d₀ d') := by
  simp [inlInr_7, den]

private lemma notInlInrInrInl (c : Bool) :
    ¬ inlInr_7 c (inrInl_3 : depthInProof 𝒞 d₀ d') := by
  simp [inlInr_7, inrInl_3]

private lemma notInrInl_2 : ¬ inrInl_4 (inrInl_3 : depthInProof 𝒞 d₀ d') := by
  simp [inrInl_4, inrInl_3]

private lemma aevalEqWittVector (x : Pt p (depthInProof 𝒞 d₀ d') S) (ht : IsUnit (x (den true)))
    (hf : IsUnit (x (den false))) (hc : IsUnit (x inrInl_3)) (E : mvPolynomialInProof_47 𝒞 d₀ d') :
    ∃ k, MvPolynomial.aeval x (mvPolynomialInProof_59 E) = k * mvPolynomialWittVector_5 x E := by
  obtain ⟨g₁, hg₁⟩ : ∃ g : depthInProof 𝒞 d₀ d' → WittVector p S,
      g = fun t => if inlInr_7 true t then wittVector_21 x t else x t := ⟨_, rfl⟩
  obtain ⟨g₂, hg₂⟩ : ∃ g : depthInProof 𝒞 d₀ d' → WittVector p S,
      g = fun t => if inrInl_4 t then x t else wittVector_21 x t := ⟨_, rfl⟩
  have v₁ : g₁ (den false) = x (den false) := by
    rw [hg₁]; simp only [notDen, ↓reduceIte]
  have v₂ : g₂ inrInl_3 = x inrInl_3 := by
    rw [hg₂]
    simp only [notInrInl_2, wittVector_21, notInlInrInrInl, ↓reduceIte]
  have e₁ : ∀ t, g₁ t =
      if inlInr_7 true t then x t * Ring.inverse (x (den true)) else x t := by
    intro t
    rw [hg₁]
    by_cases h : inlInr_7 true t
    · simp only [h, wittVector_21, ↓reduceIte]
    · simp only [h, ↓reduceIte]
  have e₂ : ∀ t, g₂ t =
      if inlInr_7 false t then g₁ t * Ring.inverse (g₁ (den false)) else g₁ t := by
    intro t
    rw [v₁, hg₁, hg₂]
    by_cases h : inlInr_7 false t
    · have h₁ := notInrInl h
      have h₂ : ¬ inlInr_7 true t := fun h' => notSimpAll_2 h' h
      simp only [h, h₁, h₂, wittVector_21, ↓reduceIte]
    · by_cases h' : inrInl_4 t
      · have h₂ : ¬ inlInr_7 true t := fun h'' => notInrInl h'' h'
        simp only [h', h, h₂, ↓reduceIte]
      · by_cases h₂ : inlInr_7 true t
        · simp only [h', h, h₂, ↓reduceIte]
        · simp only [h', h, h₂, wittVector_21, ↓reduceIte]
  have e₃ : ∀ t, wittVector_21 x t =
      if inrInl_4 t then g₂ t * Ring.inverse (g₂ inrInl_3) else g₂ t := by
    intro t
    rw [v₂, hg₂]
    by_cases h : inrInl_4 t
    · have h₁ : ¬ inlInr_7 true t := fun h' => notInrInl h' h
      have h₂ : ¬ inlInr_7 false t := fun h' => notInrInl h' h
      simp only [h, h₁, h₂, wittVector_21, ↓reduceIte]
    · simp only [h, ↓reduceIte]
  have u₁ : IsUnit (g₁ (den false)) := v₁ ▸ hf
  have lamSubmodule : IsUnit (g₂ inrInl_3) := v₂ ▸ hc
  rw [MvPolynomial.aeval_def, algebraMap_int_eq, mvPolynomialInProof_59, mvPolynomialEqSupport_15 _ _ _ x g₁ ht e₁,
    mvPolynomialEqSupport_15 _ _ _ g₁ g₂ u₁ e₂, mvPolynomialEqSupport_15 _ _ _ g₂ (wittVector_21 x) lamSubmodule e₃,
    ← mul_assoc, ← mul_assoc]
  exact ⟨_, rfl⟩

private lemma isUnitCoeff_4 {a b : WittVector p S} (h : IsUnit ((a * b).coeff 0)) :
    IsUnit (a.coeff 0) ∧ IsUnit (b.coeff 0) := by
  rw [WittVector.mul_coeff_zero] at h
  exact IsUnit.mul_iff.mp h

private lemma matrixDetIdentity {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') {c : R[X]}
    (hc : c.Monic) (d : ℕ) (h : R[X]) :
    f (matrixDet_4 c d h) = matrixDet_4 (c.map f) d (h.map f) := by
  unfold matrixDet_4
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, matrixInProof_175, coeffInProof_2,
    Matrix.of_apply]
  rw [← Polynomial.coeff_map, Polynomial.map_modByMonic f hc, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X]

private lemma matrixDetEqZero_2 {K : Type*} [Field K] {c q h : K[X]} (hc : c.Monic)
    (hq : q ≠ 0) (hNatDegreeStrictBound : q.natDegree < c.natDegree) (hdvd : c ∣ q * h) :
    matrixDet_4 c c.natDegree h = 0 := by
  unfold matrixDet_4
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun j => q.coeff j, fun h0 => hq ?_, ?_⟩
  · have := congr_fun h0 ⟨q.natDegree, hNatDegreeStrictBound⟩
    exact leadingCoeff_eq_zero.mp this
  · have key : (q * h) %ₘ c =
        ∑ j : Fin c.natDegree, q.coeff j • ((X ^ (j : ℕ) * h) %ₘ c) := by
      conv_lhs => rw [q.as_sum_range' c.natDegree hNatDegreeStrictBound]
      rw [Finset.sum_mul, ← Fin.sum_univ_eq_sum_range (fun j => monomial j (q.coeff j) * h)]
      simp only [← modByMonicHom_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← C_mul_X_pow_eq_monomial, mul_assoc, ← smul_eq_C_mul, map_smul]
    funext i
    have hz := congr_arg (fun r => r.coeff (i : ℕ)) key
    simp only [(modByMonic_eq_zero_iff_dvd hc).mpr hdvd, coeff_zero, finsetSum_coeff,
      coeff_smul, smul_eq_mul] at hz
    simp only [Matrix.mulVec, dotProduct, matrixInProof_175, coeffInProof_2, Matrix.of_apply,
      Pi.zero_apply, hz, mul_comm]

private lemma separableInProof_13 {K : Type*} [Field K] [IsAlgClosed K] {c : K[X]}
    (hc : c.Monic) (h : matrixDet_4 c c.natDegree (derivative c) ≠ 0) : c.Separable := by
  classical
  by_contra hns
  rw [← nodup_roots_iff_of_splits hc.ne_zero (IsAlgClosed.splits c),
    Multiset.nodup_iff_count_le_one] at hns
  push Not at hns
  obtain ⟨r, hr⟩ := hns
  rw [count_roots] at hr
  obtain ⟨hr₀, hr₁⟩ := (one_lt_rootMultiplicity_iff_isRoot hc.ne_zero).mp hr
  have hcqImpl : (X - C r) * (c /ₘ (X - C r)) = c := mul_divByMonic_eq_iff_isRoot.mpr hr₀
  have hq : c /ₘ (X - C r) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hcqImpl
    exact hc.ne_zero hcqImpl.symm
  obtain ⟨s, hs⟩ := dvd_iff_isRoot.mpr hr₁
  refine h (matrixDetEqZero_2 hc hq ?_ ⟨s, ?_⟩)
  · conv_rhs => rw [← hcqImpl]
    rw [natDegree_mul (X_sub_C_ne_zero r) hq, natDegree_X_sub_C]
    omega
  · conv_rhs => rw [← hcqImpl]
    rw [hs]
    ring

private lemma cEqProd {R : Type*} [CommRing R] [IsDomain R] {c : R[X]} {d : ℕ}
    (hc : c.Monic) (hd : c.natDegree = d) (ρ : Fin d → R) (hρ : Function.Injective ρ)
    (oneLeExpExp : ∀ σ, c.eval (ρ σ) = 0) : c = ∏ σ, (X - C (ρ σ)) := by
  have hsub : Finset.univ.val.map ρ ≤ c.roots := by
    rw [Multiset.le_iff_subset (Multiset.Nodup.map hρ Finset.univ.nodup)]
    intro r hr
    obtain ⟨σ, -, rfl⟩ := Multiset.mem_map.mp hr
    exact (mem_roots hc.ne_zero).mpr (oneLeExpExp σ)
  have heq : Finset.univ.val.map ρ = c.roots :=
    Multiset.eq_of_le_of_card_le hsub (by simpa [hd] using card_roots' c)
  have hprodImpl := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (p := c) (by rw [← heq]; simp [hd])
  rw [hc.leadingCoeff, C_1, one_mul, ← heq, Multiset.map_map] at hprodImpl
  rw [← hprodImpl]
  rfl

private lemma monicPolynomial (c : Bool) :
    (polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic :=
  monic_X_pow_add (degree_sum_fin_lt _)

private lemma natDegreeUnfold_2 (c : Bool) :
    (polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).natDegree = d' := by
  unfold polynomialMvPolynomial_9
  rw [natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_sum_fin_lt _),
    natDegree_X_pow]

theorem hrootsHunit_2 : DepthCondition_5 := by
  intro hroots 𝒞 d₀ d' a₀ α c p _ S _ _ _ x hunit
  have : CharP S p :=
    charP_of_injective_algebraMap (algebraMap (ResidueGeometry.PrimeFieldClosure p) S).injective p
  simp only [mvPolynomialInProof_94, map_mul, MvPolynomial.aeval_X, Fintype.prod_bool] at hunit
  obtain ⟨hunit, -⟩ := isUnitCoeff_4 hunit
  obtain ⟨hunit, -⟩ := isUnitCoeff_4 hunit
  obtain ⟨hunit, -⟩ := isUnitCoeff_4 hunit
  obtain ⟨hden, hnorm⟩ := isUnitCoeff_4 hunit
  obtain ⟨hden, hPowIdentity_9⟩ := isUnitCoeff_4 hden
  obtain ⟨hEvalIdentity_14, hfalse⟩ := isUnitCoeff_4 hden
  obtain ⟨hnt, hnfImpl⟩ := isUnitCoeff_4 hnorm
  obtain ⟨hnt, -⟩ := isUnitCoeff_4 hnt
  obtain ⟨hnt, -⟩ := isUnitCoeff_4 hnt
  obtain ⟨hnfImpl, -⟩ := isUnitCoeff_4 hnfImpl
  obtain ⟨hnfImpl, -⟩ := isUnitCoeff_4 hnfImpl
  have hdisc : IsUnit ((MvPolynomial.aeval x (mvPolynomialInProof_59 (matrixDet_4 (polynomialMvPolynomial_9 c) d'
      (derivative (polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c))))).coeff 0) := by
    cases c
    exacts [hnfImpl, hnt]
  obtain ⟨k, hk⟩ := aevalEqWittVector x
    (WittVector.isUnit_of_coeff_zero_ne_zero _ hEvalIdentity_14.ne_zero)
    (WittVector.isUnit_of_coeff_zero_ne_zero _ hfalse.ne_zero)
    (WittVector.isUnit_of_coeff_zero_ne_zero _ hPowIdentity_9.ne_zero)
    (matrixDet_4 (polynomialMvPolynomial_9 c) d' (derivative (polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c)))
  rw [hk] at hdisc
  have hvalImpl := (isUnitCoeff_4 hdisc).2
  have hmonImpl := (monicPolynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (mvPolynomialWittVector_5 x)
  have hdegImpl :
      ((polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (mvPolynomialWittVector_5 x)).natDegree = d' := by
    rw [(monicPolynomial c).natDegree_map, natDegreeUnfold_2]
  rw [matrixDetIdentity _ (monicPolynomial c), ← derivative_map] at hvalImpl
  change IsUnit (WittVector.constantCoeff _) at hvalImpl
  rw [matrixDetIdentity _ hmonImpl, ← derivative_map] at hvalImpl
  have hsep := separableInProof_13 (hmonImpl.map _)
    (by rw [hmonImpl.natDegree_map WittVector.constantCoeff, hdegImpl]; exact hvalImpl.ne_zero)
  obtain ⟨ρ, oneLeExpExp, hinj, hHroots_4⟩ := hroots p S d' _ hmonImpl hdegImpl hsep
  refine ⟨ρ, cEqProd hmonImpl hdegImpl ρ ?_ oneLeExpExp, hinj, hHroots_4⟩
  intro σ τ hστ
  exact hinj (congr_arg (fun w : WittVector p S => w.coeff 0) hστ)

end Arithmetic.AbelianHeights
