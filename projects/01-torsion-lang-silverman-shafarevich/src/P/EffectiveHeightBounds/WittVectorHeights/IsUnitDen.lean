module
public import P.EffectiveHeightBounds.WittVectorHeights.Polynomial2
public import P.EffectiveHeightBounds.WittVectorHeights.VerschiebungWittVector

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials depthInProof

variable {𝒞 : Cone} {d₀ d' : ℕ}

section Product

variable {p : ℕ} [hp : Fact p.Prime]

private theorem mvPolynomialNeZero_7 (σ : Type) : (p : MvPolynomial σ ℤ) ≠ 0 := by
  rw [← map_natCast (C : ℤ →+* MvPolynomial σ ℤ) p]
  exact (map_ne_zero_iff _ (C_injective σ ℤ)).mpr (by exact_mod_cast hp.out.ne_zero)

private theorem mvPolynomialIdentity_68 :
    (p : MvPolynomial (Fin 2 × ℕ) ℤ) * WittVector.wittMul p 1 =
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * ((X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (1, 1) +
        (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (0, 1) +
        (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1)) := by
  have h := wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 1
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right, rename_X,
    map_natCast] at h
  have h0 : wittStructureInt p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 0 = X (0, 0) * X (1, 0) :=
    WittVector.wittMul_zero (p := p)
  change (p : MvPolynomial (Fin 2 × ℕ) ℤ) * wittStructureInt p (X 0 * X 1) 1 = _
  rw [h0] at h
  linear_combination h

private theorem coeffIdentity_174 {R : Type} [CommRing R] [CharP R p] (x y : WittVector p R) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 := by
  have hm : WittVector.wittMul p 1 = (X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (1, 1) +
      (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (0, 1) +
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1) :=
    mul_left_cancel₀ (mvPolynomialNeZero_7 _) mvPolynomialIdentity_68
  rw [WittVector.mul_coeff, hm]
  simp [WittVector.peval, Function.uncurry]

private theorem inverseEqCoeff {S : Type} [Field S] [CharP S p] (n : WittVector p S)
    (hu : IsUnit (n.coeff 0)) :
    (Ring.inverse n).coeff 0 = (n.coeff 0)⁻¹ ∧
      (Ring.inverse n).coeff 1 = -(n.coeff 1 * ((n.coeff 0)⁻¹) ^ (2 * p)) := by
  have hn : IsUnit n := WittVector.isUnit_of_coeff_zero_ne_zero n hu.ne_zero
  have h := Ring.mul_inverse_cancel n hn
  have h0 : n.coeff 0 * (Ring.inverse n).coeff 0 = 1 := by
    rw [← WittVector.mul_coeff_zero, h, WittVector.one_coeff_zero]
  have h1 : n.coeff 0 ^ p * (Ring.inverse n).coeff 1 + (Ring.inverse n).coeff 0 ^ p * n.coeff 1 =
      0 := by
    rw [← coeffIdentity_174, h, WittVector.one_coeff_eq_of_pos _ _ _ one_pos]
  have hNeInProof : n.coeff 0 ≠ 0 := hu.ne_zero
  have hv0Impl : (Ring.inverse n).coeff 0 = (n.coeff 0)⁻¹ := eq_inv_of_mul_eq_one_right h0
  refine ⟨hv0Impl, ?_⟩
  rw [hv0Impl] at h1
  have e : (Ring.inverse n).coeff 1 =
      (n.coeff 0)⁻¹ ^ p * (n.coeff 0 ^ p * (Ring.inverse n).coeff 1) := by
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hNeInProof, one_pow, one_mul]
  rw [e, show n.coeff 0 ^ p * (Ring.inverse n).coeff 1 = -((n.coeff 0)⁻¹ ^ p * n.coeff 1) by
    linear_combination h1]
  ring

end Product

section RationalValues

variable {p : ℕ} [Fact p.Prime]

private theorem inverseIdentity_8 {S : Type} [CommRing S] (x : Pt p (depthInProof 𝒞 d₀ d') S)
    {c : Bool} {t : depthInProof 𝒞 d₀ d'} (h : inlInr_7 c t) :
    wittVector_21 x t = x t * Ring.inverse (x (den c)) := by
  rcases t with ⟨c', _ | u⟩ | u
  · simp [inlInr_7] at h
  · simp only [inlInr_7] at h
    subst h
    cases c' <;> simp [wittVector_21, inlInr_7, den]
  · simp [inlInr_7] at h

private theorem coeffIdentity_399 {S : Type} [Field S] [CharP S p] (x : Pt p (depthInProof 𝒞 d₀ d') S)
    {c : Bool} {t : depthInProof 𝒞 d₀ d'} (h : inlInr_7 c t)
    (hu : IsUnit ((x (den c)).coeff 0)) :
    (wittVector_21 x t).coeff 0 = (x t).coeff 0 * ((x (den c)).coeff 0)⁻¹ ∧
      (wittVector_21 x t).coeff 1 = (x t).coeff 1 * ((x (den c)).coeff 0)⁻¹ ^ p -
        (x t).coeff 0 ^ p * (x (den c)).coeff 1 * ((x (den c)).coeff 0)⁻¹ ^ (2 * p) := by
  obtain ⟨h0, h1⟩ := inverseEqCoeff (x (den c)) hu
  rw [inverseIdentity_8 x h]
  refine ⟨by rw [WittVector.mul_coeff_zero, h0], ?_⟩
  rw [coeffIdentity_174, h0, h1]
  ring

end RationalValues

section PrimeCharPCondition_18

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

private theorem powerSeriesIdentity (h : Polynomial (WittVector p R)) (w : WittVector p R) :
    (h.eval w).coeff 0 =
      (h.map (WittVector.constantCoeff (p := p) (R := R))).eval (w.coeff 0) := by
  show WittVector.constantCoeff (h.eval w) =
    (h.map WittVector.constantCoeff).eval (WittVector.constantCoeff w)
  rw [Polynomial.eval_map, Polynomial.eval₂_hom]

end PrimeCharPCondition_18

section CardRootsMapEqNatDegreeOfInjectiveTheory

variable {p : ℕ} [Fact p.Prime]

private theorem qExpansionIdentity {R : Type*} [CommRing R] (d : ℕ) (f : Fin d → R) (i : ℕ) :
    (∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).coeff i =
      if h : i < d then f ⟨i, h⟩ else 0 := by
  classical
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases h : i < d
  · rw [dite_eq_left h, Finset.sum_eq_single ⟨i, h⟩]
    · simp
    · intro k _ hk
      rw [ite_eq_right]
      intro hik
      exact hk (Fin.ext hik.symm)
    · simp
  · rw [dite_eq_right h, Finset.sum_eq_zero]
    intro k _
    rw [ite_eq_right]
    intro hk
    exact h (hk ▸ k.2)

private theorem polynomialIdentity_17 {R : Type*} [CommRing R] (d : ℕ) (f : Fin d → R)
    (i : ℕ) :
    (Polynomial.X ^ d + ∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).coeff i =
      if h : i < d then f ⟨i, h⟩ else if i = d then 1 else 0 := by
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, qExpansionIdentity]
  split_ifs <;> first | omega | simp

private theorem monicPolynomial (c : Bool) :
    (polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic :=
  Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

private theorem polynomialMemLiftsEq {R T : Type*} [CommRing R] [CommRing T]
    {f₁ f₂ : R →+* T} {h : Polynomial R}
    (hh : h ∈ Polynomial.lifts (RingHom.eqLocus f₁ f₂).subtype) : h.map f₁ = h.map f₂ := by
  obtain ⟨q, rfl⟩ := (Polynomial.mem_lifts _).1 hh
  rw [Polynomial.map_map, Polynomial.map_map]
  congr 1
  ext a
  exact a.2

private theorem polynomialMembership_10 {R T : Type*} [CommRing R] [CommRing T]
    (f : R →+* T) {h : Polynomial T} (hh : h ∈ Polynomial.lifts f) :
    Polynomial.derivative h ∈ Polynomial.lifts f := by
  obtain ⟨q, rfl⟩ := (Polynomial.mem_lifts _).1 hh
  exact (Polynomial.mem_lifts _).2 ⟨Polynomial.derivative q, (Polynomial.derivative_map q f).symm⟩

private theorem polynomialMembership_14 {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T)
    {n : ℕ} (v : Fin n → T) (hvImpl : ∀ k, v k ∈ Set.range f) :
    ∑ k : Fin n, Polynomial.C (v k) * Polynomial.X ^ (k : ℕ) ∈ Polynomial.lifts f := by
  refine Subsemiring.sum_mem _ fun k _ => Subsemiring.mul_mem _ ?_ (Polynomial.X_pow_mem_lifts f _)
  obtain ⟨a, ha⟩ := hvImpl k
  exact ha ▸ Polynomial.C_mem_lifts f a

variable {S : Type} [Field S] [CharP S p] [Algebra (ResidueGeometry.PrimeFieldClosure p) S]

private def subringInProof_390 (c : Bool) (x : Pt p (depthInProof 𝒞 d₀ d') S) (r : S) :
    Subring (mvPolynomialInProof_47 𝒞 d₀ d') :=
  RingHom.eqLocus ((aevalElim_11 (ResidueGeometry.PrimeFieldClosure p) c x r).toRingHom.comp
    (evalCastRingHom_2 (ResidueGeometry.PrimeFieldClosure p) c))
    ((WittVector.constantCoeff (p := p) (R := S)).comp (mvPolynomialWittVector_5 x))

private theorem subringMembership_74 {c : Bool} {x : Pt p (depthInProof 𝒞 d₀ d') S} (r : S)
    (hu : IsUnit ((x (den c)).coeff 0)) {t : depthInProof 𝒞 d₀ d'} (ht : inlInr_7 c t) :
    X t ∈ subringInProof_390 c x r := by
  change (aevalElim_11 (ResidueGeometry.PrimeFieldClosure p) c x r) (evalCastRingHom_2 (ResidueGeometry.PrimeFieldClosure p) c (X t)) =
    WittVector.constantCoeff (mvPolynomialWittVector_5 x (X t))
  rw [evalCastRingHom_2, eval₂Hom_X', ite_eq_left ht, inlInr_60, inlInProof_27, inrInProof_8, map_mul, aevalElim_11,
    aeval_X, aeval_X, mvPolynomialWittVector_5, eval₂Hom_X', WittVector.constantCoeff_apply,
    (coeffIdentity_399 x ht hu).1]
  rfl

end CardRootsMapEqNatDegreeOfInjectiveTheory

section inverseInProof_6

variable {p : ℕ} [Fact p.Prime] {S : Type} [Field S] [CharP S p] [Algebra (ResidueGeometry.PrimeFieldClosure p) S]

omit [CharP S p] in
private theorem subfieldEqWittVector_5 {c : Bool} {x : Pt p (depthInProof 𝒞 d₀ d') S} {r : S}
    {h : Polynomial (mvPolynomialInProof_47 𝒞 d₀ d')}
    (hh : h ∈ Polynomial.lifts (subringInProof_390 c x r).subtype)
    (w : MvPolynomialElimInrCarrier 𝒞 d₀ d' (ResidueGeometry.PrimeFieldClosure p))
    (s : S) (hw : aevalElim_11 (ResidueGeometry.PrimeFieldClosure p) c x r w = s) :
    aevalElim_11 (ResidueGeometry.PrimeFieldClosure p) c x r ((h.map (evalCastRingHom_2 (ResidueGeometry.PrimeFieldClosure p) c)).eval w) =
      ((h.map (mvPolynomialWittVector_5 x)).map (WittVector.constantCoeff (p := p) (R := S))).eval s := by
  have e := polynomialMemLiftsEq hh
  have h1 : aevalElim_11 (ResidueGeometry.PrimeFieldClosure p) c x r ((h.map (evalCastRingHom_2 (ResidueGeometry.PrimeFieldClosure p) c)).eval w) =
      ((h.map (evalCastRingHom_2 (ResidueGeometry.PrimeFieldClosure p) c)).map
        (aevalElim_11 (ResidueGeometry.PrimeFieldClosure p) c x r).toRingHom).eval s := by
    have e2 := Polynomial.eval₂_hom (p := h.map (evalCastRingHom_2 (ResidueGeometry.PrimeFieldClosure p) c))
      (aevalElim_11 (ResidueGeometry.PrimeFieldClosure p) c x r).toRingHom w
    rw [← Polynomial.eval_map] at e2
    rw [← hw]
    exact e2.symm
  rw [h1, Polynomial.map_map, e, ← Polynomial.map_map]

private theorem polynomialMembership_11 {c : Bool} {x : Pt p (depthInProof 𝒞 d₀ d') S} {r : S}
    (hu : IsUnit ((x (den c)).coeff 0)) {n : ℕ} (t : Fin n → depthInProof 𝒞 d₀ d')
    (ht : ∀ k, inlInr_7 c (t k)) :
    ∑ k : Fin n, Polynomial.C (X (t k) : mvPolynomialInProof_47 𝒞 d₀ d') * Polynomial.X ^ (k : ℕ) ∈
      Polynomial.lifts (subringInProof_390 c x r).subtype :=
  polynomialMembership_14 _ _ fun k => ⟨⟨X (t k), subringMembership_74 r hu (ht k)⟩, rfl⟩

end inverseInProof_6

section inverseInProof_7

variable {p : ℕ} [Fact p.Prime]

private theorem evalEqMvPolynomial_17 {A B σ : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (g : σ → A) (F : MvPolynomial σ ℤ) :
    φ (eval₂Hom (Int.castRingHom A) g F) = MvPolynomial.aeval (fun i => φ (g i)) F := by
  induction F using MvPolynomial.induction_on with
  | C n => simp
  | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | mul_X f i hf => simp only [map_mul, hf, eval₂Hom_X', aeval_X]

private theorem polynomialEqD {R : Type*} [CommRing R] [Nontrivial R] (d : ℕ)
    (f : Fin d → R) :
    (Polynomial.X ^ d + ∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).natDegree =
      d := by
  rw [Polynomial.natDegree_add_eq_left_of_degree_lt (by
    rw [Polynomial.degree_X_pow]; exact Polynomial.degree_sum_fin_lt _), Polynomial.natDegree_X_pow]

private theorem polynomialLeD_4 {R : Type*} [CommRing R] (d : ℕ) (f : Fin d → R) :
    (∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).natDegree ≤ d :=
  Polynomial.natDegree_le_of_degree_le (le_of_lt (Polynomial.degree_sum_fin_lt _))

variable {S : Type} [Field S] [CharP S p] [Algebra (ResidueGeometry.PrimeFieldClosure p) S]

private theorem subfieldEqCoeff_3 {c : Bool} (x : Pt p (depthInProof 𝒞 d₀ d') S) (r : S)
    (hu : IsUnit ((x (den c)).coeff 0)) {t : depthInProof 𝒞 d₀ d'} (ht : inlInr_7 c t) :
    aevalElim_11 (ResidueGeometry.PrimeFieldClosure p) c x r (inlInr_60 (ResidueGeometry.PrimeFieldClosure p) t) = (wittVector_21 x t).coeff 0 := by
  rw [(coeffIdentity_399 x ht hu).1, inlInr_60, inlInProof_27, inrInProof_8, map_mul, aevalElim_11, aeval_X, aeval_X]
  rfl

private theorem subfieldEqCoeff_6 {c : Bool} (x : Pt p (depthInProof 𝒞 d₀ d') S) (r : S)
    (hu : IsUnit ((x (den c)).coeff 0)) {t : depthInProof 𝒞 d₀ d'} (ht : inlInr_7 c t) :
    aevalElim_11 (ResidueGeometry.PrimeFieldClosure p) c x r (inlInr_62 (ResidueGeometry.PrimeFieldClosure p) p c t) = (wittVector_21 x t).coeff 1 := by
  rw [(coeffIdentity_399 x ht hu).2, inlInr_62, inlInProof_27, inlInProof_27, inlInProof_27, inrInProof_8]
  simp only [map_sub, map_mul, map_pow, aevalElim_11, aeval_X]
  rfl

private theorem subfieldInProof_109 {c : Bool} (x : Pt p (depthInProof 𝒞 d₀ d') S) (r : S)
    (hu : IsUnit ((x (den c)).coeff 0)) (k : Fin (d₀ + 1)) :
    aevalElim_11 (ResidueGeometry.PrimeFieldClosure p) c x r (inlInrMinpolyInl (𝒞 := 𝒞) (d' := d') (ResidueGeometry.PrimeFieldClosure p) c k) =
      (((polynomialMvPolynomial_18 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (mvPolynomialWittVector_5 x)).coeff k).coeff 0 ∧
    aevalElim_11 (ResidueGeometry.PrimeFieldClosure p) c x r (inlInrMinpolyInl_2 (𝒞 := 𝒞) (d' := d') (ResidueGeometry.PrimeFieldClosure p) p c k) =
      (((polynomialMvPolynomial_18 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (mvPolynomialWittVector_5 x)).coeff k).coeff 1 := by
  rw [Polynomial.coeff_map, polynomialMvPolynomial_18, polynomialIdentity_17, inlInrMinpolyInl, inlInrMinpolyInl_2]
  by_cases h : (k : ℕ) < d₀
  · simp only [dite_eq_left h]
    rw [mvPolynomialWittVector_5, eval₂Hom_X']
    exact ⟨subfieldEqCoeff_3 x r hu rfl, subfieldEqCoeff_6 x r hu rfl⟩
  · have hk : (k : ℕ) = d₀ := by omega
    simp [dite_eq_right h, ite_eq_left hk, WittVector.one_coeff_eq_of_pos]

private theorem subfieldInProof_111 {c : Bool} (x : Pt p (depthInProof 𝒞 d₀ d') S) (r : S)
    (hu : IsUnit ((x (den c)).coeff 0)) (a : 𝒞.θ) (k : Fin (d₀ + 1)) :
    aevalElim_11 (ResidueGeometry.PrimeFieldClosure p) c x r (inlInr_53 (d' := d') (ResidueGeometry.PrimeFieldClosure p) c a k) =
      (((polynomialInProof_26 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a).map (mvPolynomialWittVector_5 x)).coeff k).coeff 0 ∧
    aevalElim_11 (ResidueGeometry.PrimeFieldClosure p) c x r (inlInr_56 (d' := d') (ResidueGeometry.PrimeFieldClosure p) p c a k) =
      (((polynomialInProof_26 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a).map (mvPolynomialWittVector_5 x)).coeff k).coeff 1 := by
  rw [Polynomial.coeff_map, polynomialInProof_26, qExpansionIdentity, inlInr_53, inlInr_56]
  by_cases h : (k : ℕ) < d₀
  · simp only [dite_eq_left h]
    rw [mvPolynomialWittVector_5, eval₂Hom_X']
    exact ⟨subfieldEqCoeff_3 x r hu rfl, subfieldEqCoeff_6 x r hu rfl⟩
  · simp [dite_eq_right h]

end inverseInProof_7

section Homogenize

private theorem aevalIdentity_767 {K S ι : Type} [CommRing K] [CommRing S]
    [Algebra K S] {dep : ι → ℕ} (g : ℕ) (P : idealMvPowerSeries K dep)
    (hP : ∀ m ∈ P.support, sumInProof_11 m ≤ g) (B : S) (z : elimInr dep → S) :
    aeval (Sum.elim (fun v => B ^ v.1.2 * z v) fun _ => B) (mvPolynomialElimInr_6 K g P) =
      B ^ g * aeval z P := by
  classical
  conv_rhs => rw [P.as_sum]
  rw [mvPolynomialElimInr_6, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _)
    (fun _ _ _ => pow_add _ _ _), Finsupp.prod_mapDomain_index_inj Sum.inl_injective]
  simp only [Finsupp.prod_single_index, pow_zero]
  have key : (m.prod fun v k => (Sum.elim (fun v => B ^ v.1.2 * z v) (fun _ => B)
      (Sum.inl v : elimInr dep ⊕ Unit)) ^ k) = B ^ sumInProof_11 m * m.prod fun v k => z v ^ k := by
    simp only [Sum.elim_inl, mul_pow, ← pow_mul]
    rw [Finsupp.prod_mul]
    congr 1
    rw [Finsupp.prod, sumInProof_11, Finsupp.sum, Finset.prod_pow_eq_pow_sum]
  rw [key]
  simp only [Sum.elim_inr]
  have hB : B ^ g = B ^ sumInProof_11 m * B ^ (g - sumInProof_11 m) := by
    rw [← pow_add, Nat.add_sub_cancel' (hP m hm)]
  rw [hB]
  ring

end Homogenize

theorem isUnitDen {p : ℕ} [Fact p.Prime] {g e a b : ℕ} {a₀ : 𝒞.θ} {c : Bool}
    {P : 𝒞.Φ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) 𝒞.depth} (hP : 𝒞.IsWeightedHomogeneousExpBound p g e b P)
    {S : Type} [Field S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S] (x : Pt p (depthInProof 𝒞 d₀ d') S)
    (ρ : WittVector p S)
    (logHeightLeNum : ∀ i, mvPolynomialWittVector_5 x (mvPolynomialInProof_98 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i) = 0)
    (hu : IsUnit ((x (den c)).coeff 0))
    (hρ : ((polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (mvPolynomialWittVector_5 x)).eval ρ = 0) :
    aevalElim_11 (ResidueGeometry.PrimeFieldClosure p) c x (ρ.coeff 0) (mvPolynomialInProof_67 (ResidueGeometry.PrimeFieldClosure p) p g a b a₀ c P) =
      arithmeticAbelianHeights_14 g a b a₀ c P x ρ := by
  have : CharP S p :=
    charP_of_injective_algebraMap (algebraMap (ResidueGeometry.PrimeFieldClosure p) S).injective p
  set φ := aevalElim_11 (ResidueGeometry.PrimeFieldClosure p) c x (ρ.coeff 0) with hφ
  have oneLeExpExp : φ (mvPolynomialInProof_235 (ResidueGeometry.PrimeFieldClosure p)) = ρ.coeff 0 := by
    rw [hφ, aevalElim_11, mvPolynomialInProof_235, aeval_X]
    rfl
  set polynomialMvPolynomial := ((polynomialMvPolynomial_15 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (mvPolynomialWittVector_5 x)).eval ρ with evalInProof_37
  have hprim : polynomialMvPolynomial_15 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c ∈
      Polynomial.lifts (subringInProof_390 c x (ρ.coeff 0)).subtype :=
    polynomialMembership_11 hu _ fun _ => rfl
  have hValueNonneg_62 : φ (evalMvPolynomial_4 (ResidueGeometry.PrimeFieldClosure p) c) = polynomialMvPolynomial.coeff 0 := by
    rw [evalMvPolynomial_4, subfieldEqWittVector_5 hprim _ _ oneLeExpExp, powerSeriesIdentity]
  have hInverse : polynomialMvPolynomial_18 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c ∈
      Polynomial.lifts (subringInProof_390 c x (ρ.coeff 0)).subtype :=
    Subsemiring.add_mem _ (Polynomial.X_pow_mem_lifts _ _) (polynomialMembership_11 hu _ fun _ => rfl)
  have hA : φ (polynomialDerivative_3 (ResidueGeometry.PrimeFieldClosure p) c) =
      ((Polynomial.derivative ((polynomialMvPolynomial_18 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (mvPolynomialWittVector_5 x))).eval
        polynomialMvPolynomial).coeff 0 := by
    rw [polynomialDerivative_3, subfieldEqWittVector_5 (polynomialMembership_10 _ hInverse) _ _ hValueNonneg_62,
      powerSeriesIdentity (Polynomial.derivative ((polynomialMvPolynomial_18 c).map (mvPolynomialWittVector_5 x))) polynomialMvPolynomial,
      Polynomial.derivative_map]
  have hCthickeningIdentity : ((polynomialMvPolynomial_18 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (mvPolynomialWittVector_5 x)).eval polynomialMvPolynomial = 0 := by
    set M := (polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (mvPolynomialWittVector_5 x) with hM
    set Q := ((polynomialMvPolynomial_18 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).comp (polynomialMvPolynomial_15 c)).map (mvPolynomialWittVector_5 x)
      with hQ
    have monicInProof_38 : M.Monic := (monicPolynomial c).map _
    have hMdImpl : M.natDegree = d' := by
      rw [hM, (monicPolynomial c).natDegree_map, polynomialMvPolynomial_9, polynomialEqD]
    have hR : Q %ₘ M = 0 := by
      refine Polynomial.ext fun k => ?_
      rw [Polynomial.coeff_zero]
      by_cases hk : k < d'
      · have := logHeightLeNum (Sum.inl ⟨k, hk⟩)
        rw [mvPolynomialInProof_98, mvPolynomialInProof_132, coeffInProof_2, ← Polynomial.coeff_map,
          Polynomial.map_modByMonic _ (monicPolynomial c)] at this
        simpa using this
      · apply Polynomial.coeff_eq_zero_of_degree_lt
        refine lt_of_lt_of_le (Polynomial.degree_modByMonic_lt _ monicInProof_38) ?_
        rw [Polynomial.degree_eq_natDegree monicInProof_38.ne_zero, hMdImpl]
        exact_mod_cast not_lt.1 hk
    have hsplit := Polynomial.modByMonic_add_div Q M
    rw [hR, zero_add] at hsplit
    have hEvalIdentity_43 : Q.eval ρ = 0 := by
      rw [← hsplit, Polynomial.eval_mul, hρ, zero_mul]
    rwa [hQ, Polynomial.map_comp, Polynomial.eval_comp] at hEvalIdentity_43
  have hy : ∀ a, frameEval c x ρ (Sum.inl a) =
      ((polynomialInProof_26 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a).map (mvPolynomialWittVector_5 x)).eval polynomialMvPolynomial := by
    intro a
    simp only [frameEval, frameInProof_15, Sum.elim_inl, polynomialMvPolynomial_25, polynomialInProof_26, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, evalInProof_37]
  have hIsLtIdentity_3 : ∀ a, polynomialInProof_26 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a ∈
      Polynomial.lifts (subringInProof_390 c x (ρ.coeff 0)).subtype :=
    fun a => polynomialMembership_11 hu _ fun _ => rfl
  have hlow0 : ∀ a, φ (polynomialEval_2 (ResidueGeometry.PrimeFieldClosure p) c a) = (frameEval c x ρ (Sum.inl a)).coeff 0 := by
    intro a
    rw [polynomialEval_2, subfieldEqWittVector_5 (hIsLtIdentity_3 a) _ _ hValueNonneg_62, hy,
      powerSeriesIdentity ((polynomialInProof_26 c a).map (mvPolynomialWittVector_5 x)) polynomialMvPolynomial]
  have hBaseIdentity_5 : ∀ a, φ (polynomialDerivative_4 (ResidueGeometry.PrimeFieldClosure p) p c a) =
      φ (polynomialDerivative_3 (ResidueGeometry.PrimeFieldClosure p) c) ^ p * (frameEval c x ρ (Sum.inl a)).coeff 1 := by
    intro a
    obtain ⟨-, -, hvalImpl⟩ := Classical.choose_spec (mvPolynomialInProof_266 d₀ p)
    set cW := (polynomialMvPolynomial_18 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (mvPolynomialWittVector_5 x)
    set hW := (polynomialInProof_26 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a).map (mvPolynomialWittVector_5 x) with hLogHeightIdentity
    have hcd : cW.natDegree ≤ d₀ :=
      Polynomial.natDegree_map_le.trans (by rw [polynomialMvPolynomial_18, polynomialEqD])
    have hNatDegreeEqPolynomial : hW.natDegree ≤ d₀ := Polynomial.natDegree_map_le.trans (polynomialLeD_4 _ _)
    have polynomialEqMvPolynomial := hvalImpl S cW polynomialMvPolynomial hcd
    have submoduleGt_4 := hvalImpl S hW polynomialMvPolynomial hNatDegreeEqPolynomial
    rw [hCthickeningIdentity, WittVector.zero_coeff] at polynomialEqMvPolynomial
    have hD : φ (((Polynomial.derivative (polynomialInProof_26 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a)).map
        (evalCastRingHom_2 (ResidueGeometry.PrimeFieldClosure p) c)).eval (evalMvPolynomial_4 (ResidueGeometry.PrimeFieldClosure p) c)) =
        ((Polynomial.derivative hW).eval polynomialMvPolynomial).coeff 0 := by
      rw [subfieldEqWittVector_5 (polynomialMembership_10 _ (hIsLtIdentity_3 a)) _ _ hValueNonneg_62,
        powerSeriesIdentity (Polynomial.derivative hW) polynomialMvPolynomial, hLogHeightIdentity, Polynomial.derivative_map]
    have hJcImpl : φ (evalCastRingHom_5 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') (ResidueGeometry.PrimeFieldClosure p) p c) =
        MvPolynomial.aeval (Sum.elim (Sum.elim (fun k : Fin (d₀ + 1) => (cW.coeff k).coeff 0)
          (fun k : Fin (d₀ + 1) => (cW.coeff k).coeff 1)) fun _ => polynomialMvPolynomial.coeff 0)
          (Classical.choose (mvPolynomialInProof_266 d₀ p)) := by
      rw [evalCastRingHom_5, mvPolynomialInProof_310]
      refine (evalEqMvPolynomial_17 (φ : MvPolynomialElimInrCarrier 𝒞 d₀ d' (ResidueGeometry.PrimeFieldClosure p) →+* S) _ _).trans
        (congrArg (fun f => MvPolynomial.aeval f (Classical.choose (mvPolynomialInProof_266 d₀ p)))
          (funext fun w => ?_))
      rcases w with (k | k) | u
      · simp only [Sum.elim_inl, RingHom.coe_coe]
        exact (subfieldInProof_109 x (ρ.coeff 0) hu k).1
      · simp only [Sum.elim_inl, Sum.elim_inr, RingHom.coe_coe]
        exact (subfieldInProof_109 x (ρ.coeff 0) hu k).2
      · simpa using hValueNonneg_62
    have hTLeH : φ (evalCastRingHom_3 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') (ResidueGeometry.PrimeFieldClosure p) p c a) =
        MvPolynomial.aeval (Sum.elim (Sum.elim (fun k : Fin (d₀ + 1) => (hW.coeff k).coeff 0)
          (fun k : Fin (d₀ + 1) => (hW.coeff k).coeff 1)) fun _ => polynomialMvPolynomial.coeff 0)
          (Classical.choose (mvPolynomialInProof_266 d₀ p)) := by
      rw [evalCastRingHom_3, mvPolynomialInProof_310]
      refine (evalEqMvPolynomial_17 (φ : MvPolynomialElimInrCarrier 𝒞 d₀ d' (ResidueGeometry.PrimeFieldClosure p) →+* S) _ _).trans
        (congrArg (fun f => MvPolynomial.aeval f (Classical.choose (mvPolynomialInProof_266 d₀ p)))
          (funext fun w => ?_))
      rcases w with (k | k) | u
      · simp only [Sum.elim_inl, RingHom.coe_coe]
        exact (subfieldInProof_111 x (ρ.coeff 0) hu a k).1
      · simp only [Sum.elim_inl, Sum.elim_inr, RingHom.coe_coe]
        exact (subfieldInProof_111 x (ρ.coeff 0) hu a k).2
      · simpa using hValueNonneg_62
    rw [polynomialDerivative_4, map_add, map_mul, map_mul, map_pow, map_pow, map_neg, hD, hJcImpl, hTLeH, hA, hy a]
    linear_combination (-(((Polynomial.derivative cW).eval polynomialMvPolynomial).coeff 0 ^ p)) * submoduleGt_4 +
      (((Polynomial.derivative hW).eval polynomialMvPolynomial).coeff 0 ^ p) * polynomialEqMvPolynomial
  have hAddBound_17 : ∀ j,
      φ (evalMvPolynomial_3 (ResidueGeometry.PrimeFieldClosure p) c j) = (frameEval c x ρ (Sum.inr j)).coeff 0 := by
    intro j
    rw [evalMvPolynomial_3, subfieldEqWittVector_5
      (h := polynomialMvPolynomial_21 fun k => X (inlInr_29 c j k))
      (polynomialMembership_11 hu (fun k => inlInr_29 c j k) fun _ => rfl) _ _ oneLeExpExp,
      ← powerSeriesIdentity]
    rfl
  have hrootsInProof_8 : ∀ f, φ (evalMvPolynomial_5 (ResidueGeometry.PrimeFieldClosure p) c f) =
      (((polynomialMvPolynomial_20 c f).map (mvPolynomialWittVector_5 x)).eval ρ).coeff 0 := by
    intro f
    rw [evalMvPolynomial_5, subfieldEqWittVector_5
      (h := polynomialMvPolynomial_20 c f)
      (polynomialMembership_11 hu (fun k => inlInr_48 c f k) fun _ => rfl) _ _ oneLeExpExp,
      powerSeriesIdentity]
  have hhom : ∀ f,
      φ (aeval (elimInrDepth (ResidueGeometry.PrimeFieldClosure p) p c) (mvPolynomialElimInr_6 (ResidueGeometry.PrimeFieldClosure p) g (P f))) =
        φ (polynomialDerivative_3 (ResidueGeometry.PrimeFieldClosure p) c) ^ (p * g) *
          ev (ResidueGeometry.PrimeFieldClosure p) 𝒞.depth (frameEval c x ρ) (P f) := by
    intro f
    have hdegImpl : ∀ m ∈ (P f).support, sumInProof_11 m ≤ g := by
      intro m hm
      have h1 := le_weightedTotalDegree (fun v : elimInr 𝒞.depth => v.1.2) hm
      have h2 := (hP.1 f).2.2
      have h3 : sumInProof_11 m = Finsupp.weight (fun v : elimInr 𝒞.depth => v.1.2) m := by
        rw [sumInProof_11, Finsupp.weight_apply]
        exact Finsupp.sum_congr fun v _ => by simp [mul_comm]
      omega
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    have hsub : (fun i => φ (elimInrDepth (d₀ := d₀) (d' := d') (ResidueGeometry.PrimeFieldClosure p) p c i)) =
        Sum.elim (fun v => (φ (polynomialDerivative_3 (ResidueGeometry.PrimeFieldClosure p) c) ^ p) ^ v.1.2 *
          (frameEval c x ρ v.1.1).coeff v.1.2) fun _ => φ (polynomialDerivative_3 (ResidueGeometry.PrimeFieldClosure p) c) ^ p := by
      funext w
      rcases w with ⟨⟨a | j, l⟩, hl⟩ | u
      · rcases l with _ | _ | l
        · show φ (if (0 : ℕ) = 0 then polynomialEval_2 (ResidueGeometry.PrimeFieldClosure p) c a
              else polynomialDerivative_4 (ResidueGeometry.PrimeFieldClosure p) p c a) =
            (φ (polynomialDerivative_3 (ResidueGeometry.PrimeFieldClosure p) c) ^ p) ^ 0 * (frameEval c x ρ (Sum.inl a)).coeff 0
          rw [ite_eq_left rfl, hlow0, pow_zero, one_mul]
        · show φ (if (1 : ℕ) = 0 then polynomialEval_2 (ResidueGeometry.PrimeFieldClosure p) c a
              else polynomialDerivative_4 (ResidueGeometry.PrimeFieldClosure p) p c a) =
            (φ (polynomialDerivative_3 (ResidueGeometry.PrimeFieldClosure p) c) ^ p) ^ 1 * (frameEval c x ρ (Sum.inl a)).coeff 1
          rw [ite_eq_right one_ne_zero, hBaseIdentity_5, pow_one]
        · exact absurd (show l + 2 < 2 from hl) (by omega)
      · rcases l with _ | l
        · show φ (evalMvPolynomial_3 (ResidueGeometry.PrimeFieldClosure p) c j) =
            (φ (polynomialDerivative_3 (ResidueGeometry.PrimeFieldClosure p) c) ^ p) ^ 0 * (frameEval c x ρ (Sum.inr j)).coeff 0
          rw [hAddBound_17, pow_zero, one_mul]
        · exact absurd (show l + 1 < 1 from hl) (by omega)
      · show φ (polynomialDerivative_3 (ResidueGeometry.PrimeFieldClosure p) c ^ p) = φ (polynomialDerivative_3 (ResidueGeometry.PrimeFieldClosure p) c) ^ p
        rw [map_pow]
    rw [hsub, aevalIdentity_767 g (P f) hdegImpl, ← pow_mul]
    rfl
  have hA' : φ (polynomialDerivative_3 (ResidueGeometry.PrimeFieldClosure p) c) =
      (((Polynomial.derivative (polynomialMvPolynomial_18 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c)).map (mvPolynomialWittVector_5 x)).eval
        polynomialMvPolynomial).coeff 0 := by
    rw [hA, Polynomial.derivative_map]
  rw [mvPolynomialInProof_67, map_mul, map_pow, map_pow, map_sum, hlow0, arithmeticAbelianHeights_14, ← hA']
  simp only [map_mul, map_pow, hrootsInProof_8, hhom,
    mul_left_comm _ (φ (polynomialDerivative_3 (ResidueGeometry.PrimeFieldClosure p) c) ^ (p * g)), ← Finset.mul_sum, mul_pow,
    ← pow_mul]

end Arithmetic.AbelianHeights
