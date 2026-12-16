module
public import P.EffectiveHeightBounds.WittMinpolySplitting.DepthSplitting

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials depthInProof

section mulInverseCancel

variable {ι : Type} (T : ι → Prop) [DecidablePred T]

private theorem eIdentity_15 (n : ι) (E : MvPolynomial ι ℤ)
    (h : ∀ m ∈ E.support, ∀ i ∈ m.support, ¬ T i) : mvPolynomialInProof_109 T n E = E := by
  have h0 : ∀ m ∈ E.support, sumInProof_6 T m = 0 := by
    intro m hm
    simp only [sumInProof_6, Finsupp.sum]
    exact Finset.sum_eq_zero fun i hi => by simp [h m hm i hi]
  have hsup : E.support.sup (sumInProof_6 T) = 0 :=
    Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => (h0 m hm).le)
  unfold mvPolynomialInProof_109
  conv_rhs => rw [E.as_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [hsup, h0 m hm, Nat.sub_zero, Finsupp.single_zero, add_zero]

private theorem aevalEqSupport_5 {R : Type} [CommRing R] (n : ι) (E : MvPolynomial ι ℤ)
    (y z : ι → R) (u : Rˣ) (hn : y n = u)
    (hz : ∀ m ∈ E.support, ∀ i ∈ m.support, z i = if T i then y i * ↑u⁻¹ else y i) :
    aeval y (mvPolynomialInProof_109 T n E) = (u : R) ^ (E.support.sup (sumInProof_6 T)) * aeval z E := by
  have hE : aeval z E = ∑ m ∈ E.support, aeval z (monomial m (E.coeff m)) := by
    conv_lhs => rw [E.as_sum]
    rw [map_sum]
  unfold mvPolynomialInProof_109
  rw [hE, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : sumInProof_6 T m ≤ E.support.sup (sumInProof_6 T) := Finset.le_sup hm
  rw [aeval_monomial, aeval_monomial,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (h := fun i k => y i ^ k) (pow_zero _), hn]
  have hprodImpl : (m.prod fun i k => z i ^ k) =
      (m.prod fun i k => y i ^ k) * (↑u⁻¹ : R) ^ sumInProof_6 T m := by
    simp only [sumInProof_6, Finsupp.prod, Finsupp.sum]
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [hz m hm i hi]
    split_ifs <;> simp [mul_pow]
  rw [hprodImpl]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  rw [hk, Nat.add_sub_cancel_left, pow_add]
  have hu : (u : R) ^ sumInProof_6 T m * (↑u⁻¹ : R) ^ sumInProof_6 T m = 1 := by
    rw [← mul_pow, Units.mul_inv, one_pow]
  linear_combination (-(algebraMap ℤ R (E.coeff m) * (m.prod fun i k => y i ^ k) *
    (u : R) ^ k)) * hu

end mulInverseCancel

section cardinalInProof_3

open Polynomial

variable {R R' : Type} [CommRing R] [CommRing R']

private theorem coeffIdentity_331 (f : R →+* R') {c : R[X]} (hc : c.Monic) (d : ℕ) (h : R[X])
    (i : Fin d) : coeffInProof_2 (c.map f) d (h.map f) i = f (coeffInProof_2 c d h i) := by
  simp [coeffInProof_2, ← Polynomial.map_modByMonic f hc, Polynomial.coeff_map]

private theorem matrixDetIdentity_3 (f : R →+* R') {c : R[X]} (hc : c.Monic) (d : ℕ) (h : R[X]) :
    matrixDet_4 (c.map f) d (h.map f) = f (matrixDet_4 c d h) := by
  rw [matrixDet_4, matrixDet_4, RingHom.map_det]
  congr 1
  ext i j
  have : (Polynomial.X ^ (j : ℕ) * h.map f) = (Polynomial.X ^ (j : ℕ) * h).map f := by simp
  simp only [matrixInProof_175, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  rw [this, coeffIdentity_331 f hc]

private theorem dPos_3 [Nontrivial R] {c : R[X]} (hc : c.Monic) {d : ℕ}
    (hd : c.natDegree = d) {r : R} (hr : c.eval r = 0) : 0 < d := by
  rcases Nat.eq_zero_or_pos d with h0 | h0
  · rw [eq_one_of_monic_natDegree_zero hc (hd.trans h0), eval_one] at hr
    exact absurd hr one_ne_zero
  · exact h0

private theorem evalEqCoeff_31 [Nontrivial R] {c : R[X]} (hc : c.Monic) {d : ℕ}
    (hd : c.natDegree = d) {r : R} (hr : c.eval r = 0) (h : R[X]) :
    h.eval r = ∑ i : Fin d, coeffInProof_2 c d h i * r ^ (i : ℕ) := by
  have hd0Impl := dPos_3 hc hd hr
  have h1 : h.eval r = (h %ₘ c).eval r := by
    conv_lhs => rw [← modByMonic_add_div h c]
    simp [hr]
  have hc1 : c ≠ 1 := by
    rintro rfl
    simp at hd
    omega
  have hdegImpl : (h %ₘ c).natDegree < d := hd ▸ natDegree_modByMonic_lt h hc hc1
  rw [h1, eval_eq_sum_range' hdegImpl, Finset.sum_range]
  rfl

private theorem isUnitEval_2 [Nontrivial R] {c : R[X]} (hc : c.Monic) {d : ℕ}
    (hd : c.natDegree = d) {r : R} (hr : c.eval r = 0) (h : R[X])
    (hN : IsUnit (matrixDet_4 c d h)) : IsUnit (h.eval r) := by
  have hd0Impl := dPos_3 hc hd hr
  let M := matrixInProof_175 c d h
  let e : Fin d → R := fun i => if (i : ℕ) = 0 then 1 else 0
  let v := Matrix.mulVec M⁻¹ e
  have hvImpl : Matrix.mulVec M v = e := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hN, Matrix.one_mulVec]
  let g : R[X] := ∑ j : Fin d, Polynomial.C (v j) * Polynomial.X ^ (j : ℕ)
  have hj : ∀ j : Fin d,
      (Polynomial.X ^ (j : ℕ) * h).eval r = ∑ i : Fin d, M i j * r ^ (i : ℕ) :=
    fun j => evalEqCoeff_31 hc hd hr _
  suffices key : g.eval r * h.eval r = 1 from
    ⟨⟨h.eval r, g.eval r, by rw [mul_comm]; exact key, key⟩, rfl⟩
  calc g.eval r * h.eval r = ∑ j : Fin d, v j * (Polynomial.X ^ (j : ℕ) * h).eval r := by
        simp [g, eval_finsetSum, Finset.sum_mul, mul_assoc]
    _ = ∑ j : Fin d, v j * ∑ i : Fin d, M i j * r ^ (i : ℕ) := by simp_rw [hj]
    _ = ∑ i : Fin d, r ^ (i : ℕ) * Matrix.mulVec M v i := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = 1 := by
        rw [hvImpl, Finset.sum_eq_single ⟨0, hd0Impl⟩]
        · simp [e]
        · intro i _ hi
          have : (i : ℕ) ≠ 0 := fun h0 => hi (Fin.ext h0)
          simp [e, this]
        · simp

private theorem evalEqZero_165 [Nontrivial R] {c : R[X]} (hc : c.Monic) {d : ℕ}
    (hd : c.natDegree = d) {r : R} (hr : c.eval r = 0) (h : R[X])
    (h0 : ∀ i, coeffInProof_2 c d h i = 0) : h.eval r = 0 := by
  rw [evalEqCoeff_31 hc hd hr]
  simp [h0]

end cardinalInProof_3

section BGtPrimePrimeSetoidData

variable {𝒞 : Cone} {d₀ d' : ℕ}

private def aevalToRingHom_10 : mvPolynomialInProof_47 𝒞 d₀ d' →+* mvPolynomialInProof_47 𝒞 d₀ d' :=
  (aeval fun t : depthInProof 𝒞 d₀ d' =>
    if inlInr_7 true t then (X t : mvPolynomialInProof_47 𝒞 d₀ d') else 0).toRingHom

@[simp] private theorem inlInrIdentity_12 (t : depthInProof 𝒞 d₀ d') :
    aevalToRingHom_10 (X t) = if inlInr_7 true t then (X t : mvPolynomialInProof_47 𝒞 d₀ d') else 0 := by
  simp [aevalToRingHom_10]

private theorem supportMembership_2 {E : mvPolynomialInProof_47 𝒞 d₀ d'} (hE : aevalToRingHom_10 E = E) :
    ∀ m ∈ E.support, ∀ i ∈ m.support, inlInr_7 true i := by
  have hmem : E ∈ supported ℤ {t : depthInProof 𝒞 d₀ d' | inlInr_7 true t} := by
    rw [← hE, supported_eq_adjoin_X]
    have h1 : aevalToRingHom_10 E ∈ (aeval fun t : depthInProof 𝒞 d₀ d' =>
        if inlInr_7 true t then (X t : mvPolynomialInProof_47 𝒞 d₀ d') else 0).range := ⟨E, rfl⟩
    rw [← Algebra.adjoin_range_eq_range_aeval] at h1
    refine Algebra.adjoin_le ?_ h1
    rintro _ ⟨t, rfl⟩
    dsimp only
    split_ifs with ht
    · exact Algebra.subset_adjoin ⟨t, ht, rfl⟩
    · exact Subalgebra.zero_mem _
  intro m hm i hi
  exact (mem_supported.1 hmem) ((mem_vars_iff_mem_support i).2 ⟨m, hm, hi⟩)

private theorem notSimpAll {t : depthInProof 𝒞 d₀ d'} (ht : inlInr_7 true t) :
    ¬ inrInl_4 t := by
  rcases t with ⟨c, s⟩ | s <;> simp_all [inlInr_7, inrInl_4]

private theorem notSimpAll_2 {t : depthInProof 𝒞 d₀ d'} (ht : inlInr_7 true t) :
    ¬ inlInr_7 false t := by
  rcases t with ⟨c, _ | s⟩ | s <;> simp_all [inlInr_7]

private theorem monicNatDegree_3 (c : Bool) :
    (polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic ∧
      (polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).natDegree = d' := by
  have h := Polynomial.degree_sum_fin_lt fun k : Fin d' => (X (inlInr_22 c k) : mvPolynomialInProof_47 𝒞 d₀ d')
  refine ⟨Polynomial.monic_X_pow_add h, ?_⟩
  rw [polynomialMvPolynomial_9, Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
    Polynomial.natDegree_X_pow]

private theorem towerConstantsEqMinpoly :
    (polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map aevalToRingHom_10 = polynomialMvPolynomial_9 true := by
  simp [polynomialMvPolynomial_9, Polynomial.map_sum, inlInr_7, inlInr_22]

private theorem polynomialMapSum :
    (polynomialMvPolynomial_15 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map aevalToRingHom_10 = polynomialMvPolynomial_15 true := by
  simp [polynomialMvPolynomial_15, polynomialMvPolynomial_21, Polynomial.map_sum, inlInr_7, inlInr_36]

private theorem frameInProof_88 (v : 𝒞.θ ⊕ 𝒞.η) :
    (frameInProof_15 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true v).map aevalToRingHom_10 = frameInProof_15 true v := by
  rcases v with a | j
  · simp [frameInProof_15, polynomialMvPolynomial_25, Polynomial.map_sum, polynomialMapSum, inlInr_7, inlInr_35]
  · simp [frameInProof_15, polynomialMvPolynomial_21, Polynomial.map_sum, inlInr_7, inlInr_29]

private theorem aevalFrame (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    (aeval (frameInProof_15 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true) G).map aevalToRingHom_10 =
      aeval (frameInProof_15 true) G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add G H hG hH => simp [Polynomial.map_add, hG, hH]
  | mul_X G v hG => simp [Polynomial.map_mul, hG, frameInProof_88]

private theorem coeffInProof_51 (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (k : Fin d') :
    aevalToRingHom_10 (coeffInProof_2 (polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true) d'
      (aeval (frameInProof_15 true) G) k) =
      coeffInProof_2 (polynomialMvPolynomial_9 true) d' (aeval (frameInProof_15 true) G) k := by
  rw [← coeffIdentity_331 _ (monicNatDegree_3 true).1, towerConstantsEqMinpoly, aevalFrame]

private theorem matrixDet_28 (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    aevalToRingHom_10 (matrixDet_4 (polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true) d'
      (aeval (frameInProof_15 true) G)) = matrixDet_4 (polynomialMvPolynomial_9 true) d' (aeval (frameInProof_15 true) G) := by
  rw [← matrixDetIdentity_3 _ (monicNatDegree_3 true).1, towerConstantsEqMinpoly, aevalFrame]

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem aevalIdentity_441 (x : Pt p (depthInProof 𝒞 d₀ d') S) (ρ : WittVector p S)
    (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    aeval (frameEval true x ρ) G = ((aeval (frameInProof_15 true) G).map (mvPolynomialWittVector_5 x)).eval ρ := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add G H hG hH => simp [hG, hH]
  | mul_X G v hG => simp [hG, frameEval]

private theorem aevalEqWittVector (x : Pt p (depthInProof 𝒞 d₀ d') S) (u : (WittVector p S)ˣ)
    (hu : x (den true) = u) (E : mvPolynomialInProof_47 𝒞 d₀ d') (hE : aevalToRingHom_10 E = E) :
    aeval x (mvPolynomialInProof_59 E) =
      (u : WittVector p S) ^ (E.support.sup (sumInProof_6 (inlInr_7 true))) *
        mvPolynomialWittVector_5 x E := by
  have hvImpl := supportMembership_2 hE
  unfold mvPolynomialInProof_59
  rw [eIdentity_15 inrInl_4 inrInl_3 E fun m hm i hi => notSimpAll (hvImpl m hm i hi),
    eIdentity_15 (inlInr_7 false) (den false) E
      fun m hm i hi => notSimpAll_2 (hvImpl m hm i hi),
    aevalEqSupport_5 (inlInr_7 true) (den true) E x (wittVector_21 x) u hu]
  · congr 1
  · intro m hm i hi
    have hi' := hvImpl m hm i hi
    simp [wittVector_21, hi', hu]

end BGtPrimePrimeSetoidData

private theorem isUnitInProof_8 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
    [CharP S p] (w : WittVector p S) (h : IsUnit (w.coeff 0)) : IsUnit w := by
  obtain ⟨a, ha⟩ := h
  exact ⟨WittVector.mkUnit ha.symm, WittVector.coe_mkUnit ha.symm⟩

private theorem aevalEqZero_140 (𝒞 : Cone) {R : Type} [CommRing R]
    (y : 𝒞.θ ⊕ 𝒞.η → R) (h : ∀ G ∈ 𝒞.mvPolynomialInProof_167, aeval y G = 0) : ∀ G ∈ 𝒞.I, aeval y G = 0 := by
  intro G hG
  have hspanImpl : Submodule.span _ (𝒞.mvPolynomialInProof_167 : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) = 𝒞.I :=
    Classical.choose_spec (IsNoetherian.noetherian 𝒞.I)
  rw [← hspanImpl] at hG
  have hle : Ideal.span (𝒞.mvPolynomialInProof_167 : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) ≤
      RingHom.ker (aeval y).toRingHom :=
    Ideal.span_le.2 fun G hG => by simpa using h G hG
  simpa using hle hG

theorem subsingletonOrNontrivial_5 : ConePrimeCondition_2 := by
  intro 𝒞 d₀ d' g α p _ S _ _ x ρ hEqImpl hden hΔ hρ
  rcases subsingleton_or_nontrivial S with _ | _
  · have : Subsingleton (WittVector p S) :=
      ⟨fun a b => WittVector.ext fun _ => Subsingleton.elim _ _⟩
    exact ⟨fun G _ => Subsingleton.elim _ _, α, isUnit_of_subsingleton _⟩
  have : CharP S p :=
    charP_of_injective_algebraMap (algebraMap (ResidueGeometry.PrimeFieldClosure p) S).injective p
  have : Nontrivial (WittVector p S) :=
    ⟨⟨0, 1, fun h => by simpa using congrArg (fun w : WittVector p S => w.coeff 0) h⟩⟩
  obtain ⟨u, hu⟩ := isUnitInProof_8 _ hden
  have hc := monicNatDegree_3 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true
  have hAddBound_29 : ((polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (mvPolynomialWittVector_5 x)).Monic :=
    hc.1.map _
  have hDifferentiableAtEqDifferentiable_2 : ((polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (mvPolynomialWittVector_5 x)).natDegree = d' := by
    rw [hc.1.natDegree_map, hc.2]
  refine ⟨aevalEqZero_140 𝒞 _ fun G hG => ?_, α, ?_⟩
  · have h0 : ∀ k : Fin d', coeffInProof_2 ((polynomialMvPolynomial_9 true).map (mvPolynomialWittVector_5 x)) d'
        ((aeval (frameInProof_15 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true) G).map (mvPolynomialWittVector_5 x)) k = 0 := by
      intro k
      have h1 := hEqImpl (Sum.inr (Sum.inl (⟨G, hG⟩, k)))
      have h2 : mvPolynomialInProof_98 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g true
          (Sum.inr (Sum.inl (⟨G, hG⟩, k))) =
          coeffInProof_2 (polynomialMvPolynomial_9 true) d' (aeval (frameInProof_15 true) G) k := rfl
      rw [h2, aevalEqWittVector x u hu.symm _ (coeffInProof_51 G k)] at h1
      rw [coeffIdentity_331 _ hc.1]
      exact ((u ^ _).isUnit.mul_right_eq_zero).1 (by simpa using h1)
    rw [aevalIdentity_441]
    exact evalEqZero_165 hAddBound_29 hDifferentiableAtEqDifferentiable_2 hρ _ h0
  · have hW := isUnitInProof_8 _ hΔ
    rw [aevalEqWittVector x u hu.symm _ (matrixDet_28 _)] at hW
    have hN := isUnit_of_mul_isUnit_right hW
    rw [← matrixDetIdentity_3 _ hc.1] at hN
    have h4 := isUnitEval_2 hAddBound_29 hDifferentiableAtEqDifferentiable_2 hρ _ hN
    rw [aevalIdentity_441]
    exact h4.map (WittVector.constantCoeff (p := p) (R := S))

end Arithmetic.AbelianHeights
