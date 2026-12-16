module
public import P.EffectiveHeightBounds.WittVectorHeights.ComputableCondition
public import P.EffectiveHeightBounds.WittVectorHeights.SubfieldWittVectorCondition
public import P.EffectiveHeightBounds.WittVectorHeights.IsUnitDen
public import P.EffectiveHeightBounds.WittVectorHeights.ArithmeticAbelianHeights

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials depthInProof

variable {𝒞 : Cone} {d₀ d' : ℕ}

private theorem notCSimpAll {c c' : Bool} {t : depthInProof 𝒞 d₀ d'}
    (h : inlInr_7 c t) (hc : c' ≠ c) : ¬ inlInr_7 c' t := by
  rcases t with ⟨c'', _ | _⟩ | _ <;>
    (simp_all only [ne_eq, inlInr_7]; try exact fun h' => hc h'.symm)

private def elimInr_2 (t : depthInProof 𝒞 d₀ d') : elimInr (depthInProof_3 𝒞 d₀ d') :=
  ⟨(t, 0), by simp [depthInProof_3]⟩

private def polynomialInProof_40 (K : Type) [CommRing K] (c : Bool) :
    Polynomial (idealMvPowerSeries K (depthInProof_3 𝒞 d₀ d')) :=
  Polynomial.X ^ d' + ∑ k : Fin d', Polynomial.C (X (elimInr_2 (inlInr_22 c k)) *
    X (elimInr_2 (den c)) ^ (d' - 1 - (k : ℕ))) * Polynomial.X ^ (k : ℕ)

private def polynomialInProof_34 {K : Type} [CommRing K] (c : Bool) (D : ℕ)
    (H : Polynomial (idealMvPowerSeries K (depthInProof_3 𝒞 d₀ d'))) : Polynomial (idealMvPowerSeries K (depthInProof_3 𝒞 d₀ d')) :=
  ∑ k ∈ Finset.range (D + 1),
    Polynomial.C (H.coeff k * X (elimInr_2 (den c)) ^ (D - k)) * Polynomial.X ^ k

private theorem matrixDetIdentity_3 {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R')
    {c : Polynomial R} (hc : c.Monic) (d : ℕ) (h : Polynomial R) :
    matrixDet_4 (c.map f) d (h.map f) = f (matrixDet_4 c d h) := by
  unfold matrixDet_4
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [matrixInProof_175, coeffInProof_2, Matrix.of_apply, RingHom.mapMatrix_apply,
    Matrix.map_apply]
  rw [← Polynomial.coeff_map, Polynomial.map_modByMonic f hc, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X]

private theorem matrixDetEqLeftMulMatrix {R : Type*} [CommRing R] {c : Polynomial R}
    (hc : c.Monic)
    {d : ℕ} (hd : c.natDegree = d) (h : Polynomial R) :
    matrixDet_4 c d h = (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hc).basis
      (AdjoinRoot.mk c h)).det := by
  subst hd
  have hM : matrixInProof_175 c c.natDegree h =
      Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hc).basis (AdjoinRoot.mk c h) := by
    refine Matrix.ext fun i j => ?_
    erw [Algebra.leftMulMatrix_eq_repr_mul]
    erw [AdjoinRoot.powerBasisAux'_repr_apply_to_fun]
    rw [PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen, ← AdjoinRoot.mk_X]
    beta_reduce
    rw [← map_pow, ← map_mul, AdjoinRoot.modByMonicHom_mk, mul_comm]
    rfl
  rw [matrixDet_4, hM]
  rfl

private theorem polynomialEqEval_12 {L : Type*} [Field L] [IsAlgClosed L] {n : Type*}
    [Fintype n] [DecidableEq n] {d : ℕ} (hn : Fintype.card n = d) (A : Matrix n n L)
    (r : Fin d → L)
    (hA : A.charpoly = ∏ σ, (Polynomial.X - Polynomial.C (r σ))) (h : Polynomial L) :
    (Polynomial.aeval A h).det = ∏ σ, h.eval (r σ) := by
  have hsplit : Polynomial.C h.leadingCoeff *
      (h.roots.map fun β => Polynomial.X - Polynomial.C β).prod = h :=
    Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree)
  obtain ⟨a, s, rfl⟩ : ∃ (a : L) (s : Multiset L), h = Polynomial.C a *
      (s.map fun β => Polynomial.X - Polynomial.C β).prod := ⟨_, _, hsplit.symm⟩
  have hβ : ∀ β : L, (A - Polynomial.aeval A (Polynomial.C β)).det =
      ∏ σ, (r σ - β) := by
    intro β
    have h1 := Matrix.eval_charpoly A β
    rw [hA, Polynomial.eval_prod] at h1
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h1
    rw [Polynomial.aeval_C, show algebraMap L (Matrix n n L) β = Matrix.scalar n β from rfl,
      show A - Matrix.scalar n β = -(Matrix.scalar n β - A) by abel, Matrix.det_neg, ← h1, hn,
      show (fun σ => r σ - β) = fun σ => -(β - r σ) by funext σ; ring, Finset.prod_neg,
      Finset.card_univ, Fintype.card_fin]
  clear hsplit
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, mul_one, Polynomial.aeval_C,
      Polynomial.eval_C, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [show algebraMap L (Matrix n n L) a = Matrix.scalar n a from rfl, Matrix.scalar_apply,
      Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, hn]
  | cons β s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm, map_mul, Matrix.det_mul, ih,
      map_sub, Polynomial.aeval_X, hβ, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun σ _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

private theorem matrixDetEqEval {K : Type*} [Field K] {d : ℕ} (r : Fin d → K)
    (h : Polynomial K) :
    matrixDet_4 (∏ σ, (Polynomial.X - Polynomial.C (r σ))) d h = ∏ σ, h.eval (r σ) := by
  apply (algebraMap K (AlgebraicClosure K)).injective
  have hmonImpl : (∏ σ, (Polynomial.X - Polynomial.C (r σ))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun σ _ => Polynomial.monic_X_sub_C (r σ)
  rw [← matrixDetIdentity_3 _ hmonImpl, map_prod]
  simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  set c' := ∏ σ, (Polynomial.X - Polynomial.C (algebraMap K (AlgebraicClosure K) (r σ)))
  have hc' : c'.Monic := Polynomial.monic_prod_of_monic _ _ fun σ _ => Polynomial.monic_X_sub_C _
  have hd : c'.natDegree = d := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun σ _ => Polynomial.monic_X_sub_C _]
    simp
  rw [matrixDetEqLeftMulMatrix hc' hd, ← AdjoinRoot.aeval_eq,
    ← Polynomial.aeval_algHom_apply,
    polynomialEqEval_12 (by simp [hd]) _ (fun σ => algebraMap K (AlgebraicClosure K) (r σ))]
  · simp only [Polynomial.eval_map, Polynomial.eval₂_hom]
  · rw [← AdjoinRoot.powerBasis'_gen hc', charpoly_leftMulMatrix,
      AdjoinRoot.powerBasis'_gen, AdjoinRoot.minpoly_root hc'.ne_zero, hc'.leadingCoeff, inv_one,
      map_one, mul_one]

private theorem depthLeCoeff (𝒞 : Cone) (d₀ d' g e b a : ℕ) (a₀ : 𝒞.θ) (p : ℕ)
    [Fact p.Prime] (P : 𝒞.Φ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) 𝒞.depth) (hP : 𝒞.IsWeightedHomogeneousExpBound p g e b P)
    (c : Bool) : ∃ H : Polynomial (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (depthInProof_3 𝒞 d₀ d')),
      H.natDegree ≤ p * arithmeticAbelianHeights_40 d₀ d' g e a ∧
      (∀ k, ∀ v ∈ (H.coeff k).vars, inlInProof_9 c v.1.1) ∧
      ∀ (S : Type) [Field S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S] (x : Pt p (depthInProof 𝒞 d₀ d') S)
        (ρ : WittVector p S),
        (∀ i, mvPolynomialWittVector_5 x
          (mvPolynomialInProof_98 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i) = 0) →
        IsUnit ((x (den c)).coeff 0) →
        ((polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (mvPolynomialWittVector_5 x)).eval ρ = 0 →
        (x (den c)).coeff 0 ^ (p * arithmeticAbelianHeights_40 d₀ d' g e a) * arithmeticAbelianHeights_14 g a b a₀ c P x ρ =
          (H.map (ev (ResidueGeometry.PrimeFieldClosure p) _ x).toRingHom).eval (ρ.coeff 0) := by
  obtain ⟨H, hdegImpl, hvImpl, hH⟩ := natDegreeNeToRingHom c (p * arithmeticAbelianHeights_40 d₀ d' g e a)
    (mvPolynomialInProof_67 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') (ResidueGeometry.PrimeFieldClosure p) p g a b a₀ c P)
    (fun u => degreeOfInr 𝒞 d₀ d' g e b a p a₀ c P hP u) mvPolynomialMembership_20
  refine ⟨H, hdegImpl, hvImpl, fun S _ _ x ρ logHeightLeNum hu hρ => ?_⟩
  rw [hH x (ρ.coeff 0) hu.ne_zero, isUnitDen hP x ρ logHeightLeNum hu hρ]

private theorem polynomialIdentity_17 {R : Type*} [CommRing R] (d : ℕ) (f : Fin d → R) (i : ℕ) :
    (Polynomial.X ^ d + ∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).coeff i =
      if h : i < d then f ⟨i, h⟩ else if i = d then 1 else 0 := by
  classical
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases h : i < d
  · rw [dite_eq_left h, ite_eq_right (Nat.ne_of_lt h), zero_add, Finset.sum_eq_single ⟨i, h⟩]
    · simp
    · intro k _ hk
      rw [ite_eq_right]
      intro hik
      exact hk (Fin.ext hik.symm)
    · simp
  · rw [dite_eq_right h, Finset.sum_eq_zero]
    · simp only [add_zero]
    · intro k _
      rw [ite_eq_right]
      intro hk
      exact h (hk ▸ k.2)

private theorem polynomialInProof_36 (K : Type) [CommRing K] (c : Bool) :
    (polynomialInProof_40 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K c).Monic := by
  unfold polynomialInProof_40
  exact Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

private theorem inverseIdentity {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
    (x : Pt p (depthInProof 𝒞 d₀ d') S) {c : Bool} {t : depthInProof 𝒞 d₀ d'}
    (h : inlInr_7 c t) : wittVector_21 x t = x t * Ring.inverse (x (den c)) := by
  unfold wittVector_21
  cases c
  · rw [ite_eq_right (notCSimpAll h (by decide)), ite_eq_left h]
  · rw [ite_eq_left h]

private theorem polynomialIdentity_49 {p : ℕ} [Fact p.Prime] {S : Type} [Field S]
    [Algebra (ResidueGeometry.PrimeFieldClosure p) S] (c : Bool) (x : Pt p (depthInProof 𝒞 d₀ d') S)
    (ρ : Fin d' → WittVector p S) (hu : IsUnit ((x (den c)).coeff 0))
    (hs : (polynomialMvPolynomial_9 c).map (mvPolynomialWittVector_5 x) = ∏ σ, (Polynomial.X - Polynomial.C (ρ σ))) :
    (polynomialInProof_40 (ResidueGeometry.PrimeFieldClosure p) c).map
        (ev (ResidueGeometry.PrimeFieldClosure p) (depthInProof_3 𝒞 d₀ d') x).toRingHom =
      ∏ σ, (Polynomial.X - Polynomial.C ((ρ σ).coeff 0 * (x (den c)).coeff 0)) := by
  have : CharP S p :=
    charP_of_injective_algebraMap (algebraMap (ResidueGeometry.PrimeFieldClosure p) S).injective p
  have hn0Impl : (x (den c)).coeff 0 ≠ 0 := hu.ne_zero
  have hw : IsUnit (x (den c)) := WittVector.isUnit_of_coeff_zero_ne_zero _ hn0Impl
  have hinv : (Ring.inverse (x (den c))).coeff 0 = ((x (den c)).coeff 0)⁻¹ := by
    have h1 : (Ring.inverse (x (den c))).coeff 0 * (x (den c)).coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, Ring.inverse_mul_cancel _ hw, WittVector.one_coeff_zero]
    exact eq_inv_of_mul_eq_one_left h1
  have hφ : ∀ t,
      (ev (ResidueGeometry.PrimeFieldClosure p) (depthInProof_3 𝒞 d₀ d') x).toRingHom (X (elimInr_2 t)) =
        (x t).coeff 0 := by
    intro t
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ev, MvPolynomial.aeval_X]
    rfl
  set q := ((polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (mvPolynomialWittVector_5 x)).map
    (WittVector.constantCoeff (p := p) (R := S)) with hq
  have hQEqPolynomial : q = ∏ σ, (Polynomial.X - Polynomial.C ((ρ σ).coeff 0)) := by
    rw [hq, hs, Polynomial.map_prod]
    simp [Polynomial.map_sub, WittVector.constantCoeff_apply]
  have hPolynomialIntegral : q.natDegree = d' := by
    rw [hQEqPolynomial, Polynomial.natDegree_prod_of_monic _ _ (fun σ _ => Polynomial.monic_X_sub_C _)]
    simp
  have evalEqNatDegree : ∀ s : Finset (Fin d'),
      (∏ σ ∈ s, (Polynomial.X - Polynomial.C ((ρ σ).coeff 0))).scaleRoots
          ((x (den c)).coeff 0) =
        ∏ σ ∈ s, (Polynomial.X - Polynomial.C ((ρ σ).coeff 0 * (x (den c)).coeff 0)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [Polynomial.one_scaleRoots]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Polynomial.mul_scaleRoots_of_noZeroDivisors, ih, Polynomial.X_sub_C_scaleRoots]
  rw [← evalEqNatDegree Finset.univ, ← hQEqPolynomial]
  ext i
  rw [Polynomial.coeff_map, Polynomial.coeff_scaleRoots, hPolynomialIntegral, hq, Polynomial.coeff_map,
    Polynomial.coeff_map]
  unfold polynomialInProof_40 polynomialMvPolynomial_9
  rw [polynomialIdentity_17, polynomialIdentity_17]
  by_cases h : i < d'
  · rw [dite_eq_left h, dite_eq_left h]
    simp only [map_mul, map_pow, hφ]
    rw [mvPolynomialWittVector_5, MvPolynomial.eval₂Hom_X',
      inverseIdentity x (c := c) (t := inlInr_22 c ⟨i, h⟩) rfl,
      WittVector.constantCoeff_apply, WittVector.mul_coeff_zero, hinv]
    have he : d' - i = (d' - 1 - i) + 1 := by omega
    rw [he, pow_succ]
    field_simp
  · rw [dite_eq_right h, dite_eq_right h]
    split_ifs with h2
    · subst h2
      simp
    · simp

private theorem polynomialEqElimInr {K S : Type} [CommRing K] [CommRing S]
    (φ : idealMvPowerSeries K (depthInProof_3 𝒞 d₀ d') →+* S)
    (c : Bool) {D : ℕ} {H : Polynomial (idealMvPowerSeries K (depthInProof_3 𝒞 d₀ d'))} (hD : H.natDegree ≤ D)
    (r : S) :
    ((polynomialInProof_34 c D H).map φ).eval (r * φ (X (elimInr_2 (den c)))) =
      φ (X (elimInr_2 (den c))) ^ D * (H.map φ).eval r := by
  unfold polynomialInProof_34
  rw [Polynomial.map_sum, Polynomial.eval_finsetSum,
    Polynomial.eval_eq_sum_range' (n := D + 1)
      (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_of_le hD)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, map_mul,
    map_pow, Polynomial.coeff_map]
  have hp : φ (X (elimInr_2 (den c))) ^ D =
      φ (X (elimInr_2 (den c))) ^ (D - k) * φ (X (elimInr_2 (den c))) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk']
  rw [hp, mul_pow]
  ring

private theorem matrixDetPolynomial {K : Type} [CommRing K] (c : Bool) (D : ℕ)
    (H : Polynomial (idealMvPowerSeries K (depthInProof_3 𝒞 d₀ d')))
    (hH : ∀ k, ∀ v ∈ (H.coeff k).vars, inlInProof_9 c v.1.1) :
    ∀ v ∈ (matrixDet_4 (polynomialInProof_40 K c) d' (polynomialInProof_34 c D H)).vars, inlInProof_9 c v.1.1 := by
  set A := MvPolynomial.supported K {v : elimInr (depthInProof_3 𝒞 d₀ d') | inlInProof_9 c v.1.1} with hA
  set ι : A →+* idealMvPowerSeries K (depthInProof_3 𝒞 d₀ d') := A.val.toRingHom with hι
  have hX : ∀ t : depthInProof 𝒞 d₀ d', inlInProof_9 c t → (X (elimInr_2 t) : idealMvPowerSeries K _) ∈ A :=
    fun t ht => by
      rcases subsingleton_or_nontrivial K with hK | hK
      · rw [Subsingleton.elim (X (elimInr_2 t) : idealMvPowerSeries K (depthInProof_3 𝒞 d₀ d')) 0]
        exact A.zero_mem
      · exact MvPolynomial.X_mem_supported.2 ht
  have hC : ∀ a ∈ A, Polynomial.C a ∈ Polynomial.lifts ι :=
    fun a ha => Polynomial.C_mem_lifts ι ⟨a, ha⟩
  have hm : polynomialInProof_40 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K c ∈ Polynomial.lifts ι := by
    unfold polynomialInProof_40
    refine Subsemiring.add_mem _ (Polynomial.X_pow_mem_lifts ι _)
      (Subsemiring.sum_mem _ fun k _ => Subsemiring.mul_mem _ (hC _ (A.mul_mem
        (hX (inlInr_22 c k) rfl) (A.pow_mem (hX (den c) rfl) _))) (Polynomial.X_pow_mem_lifts ι _))
  have hh : polynomialInProof_34 c D H ∈ Polynomial.lifts ι := by
    unfold polynomialInProof_34
    refine Subsemiring.sum_mem _ fun k _ => Subsemiring.mul_mem _
      (hC _ (A.mul_mem ?_ (A.pow_mem (hX (den c) rfl) _))) (Polynomial.X_pow_mem_lifts ι _)
    exact MvPolynomial.mem_supported.2 fun v hvImpl => hH k v hvImpl
  obtain ⟨q', hq', -, hmonImpl⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic hm (polynomialInProof_36 K c)
  obtain ⟨h', hh'⟩ := (Polynomial.mem_lifts _).1 hh
  have key : matrixDet_4 (polynomialInProof_40 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K c) d'
      (polynomialInProof_34 c D H) ∈ A := by
    rw [← hq', ← hh', matrixDetIdentity_3 ι hmonImpl]
    exact (matrixDet_4 q' d' h').2
  intro v hvImpl
  exact MvPolynomial.mem_supported.1 key hvImpl

private theorem existsPrimeDepth (𝒞 : Cone) (d₀ d' g e b a k : ℕ) (a₀ : 𝒞.θ) (p : ℕ)
    [Fact p.Prime] (P : 𝒞.Φ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) 𝒞.depth) (hP : 𝒞.IsWeightedHomogeneousExpBound p g e b P)
    (c : Bool) : ∃ R : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (depthInProof_3 𝒞 d₀ d'),
      SubfieldWittVectorCondition_3 (d₀ := d₀) (d' := d') p g a b
        (2 * arithmeticAbelianHeights_40 d₀ d' g e a * d' + k) a₀ c P R ∧
        ∀ v ∈ R.vars, inlInProof_9 c v.1.1 := by
  set a₁ := arithmeticAbelianHeights_40 d₀ d' g e a with ha₁
  obtain ⟨H, hdegImpl, hHEqSpan, hH⟩ := depthLeCoeff 𝒞 d₀ d' g e b a a₀ p P hP c
  rw [← ha₁] at hdegImpl hH
  refine ⟨matrixDet_4 (polynomialInProof_40 (ResidueGeometry.PrimeFieldClosure p) c) d' (polynomialInProof_34 c (p * a₁) H) *
    X (elimInr_2 (den c)) ^ (p * k), ?_, ?_⟩
  · intro S _ _ x ρ logHeightLeNum hu hs
    set φ := (ev (ResidueGeometry.PrimeFieldClosure p) (depthInProof_3 𝒞 d₀ d') x).toRingHom with hφ
    have hn : φ (X (elimInr_2 (den c))) = (x (den c)).coeff 0 := by
      rw [hφ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ev, MvPolynomial.aeval_X]
      rfl
    have oneLeExpExp : ∀ σ,
        ((polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (mvPolynomialWittVector_5 x)).eval (ρ σ) = 0 := by
      intro σ
      rw [hs, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ σ) (by simp)
    have h1 : (ev (ResidueGeometry.PrimeFieldClosure p) (depthInProof_3 𝒞 d₀ d') x)
        (matrixDet_4 (polynomialInProof_40 (ResidueGeometry.PrimeFieldClosure p) c) d' (polynomialInProof_34 c (p * a₁) H) *
          X (elimInr_2 (den c)) ^ (p * k)) =
        φ (matrixDet_4 (polynomialInProof_40 (ResidueGeometry.PrimeFieldClosure p) c) d' (polynomialInProof_34 c (p * a₁) H)) *
          φ (X (elimInr_2 (den c))) ^ (p * k) := by
      rw [← map_pow, ← map_mul]
      rfl
    rw [h1, hn, ← matrixDetIdentity_3 φ (polynomialInProof_36 _ c), polynomialIdentity_49 c x ρ hu hs,
      matrixDetEqEval]
    have h2 : ∀ σ,
        ((polynomialInProof_34 c (p * a₁) H).map φ).eval ((ρ σ).coeff 0 * (x (den c)).coeff 0) =
        (x (den c)).coeff 0 ^ (p * a₁) * ((x (den c)).coeff 0 ^ (p * a₁) *
          arithmeticAbelianHeights_14 g a b a₀ c P x (ρ σ)) := by
      intro σ
      rw [← hn, polynomialEqElimInr φ c hdegImpl, hn, hH S x (ρ σ) logHeightLeNum hu (oneLeExpExp σ)]
    simp_rw [h2]
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  · classical
    intro v hvImpl
    rcases Finset.mem_union.1 (MvPolynomial.vars_mul _ _ hvImpl) with h | h
    · exact matrixDetPolynomial c _ H hHEqSpan v h
    · have h' := MvPolynomial.vars_pow _ _ h
      rw [MvPolynomial.vars_X, Finset.mem_singleton] at h'
      subst h'
      rfl

private theorem primrecGtMul_2 :
    Primrec₂ fun N a : ℕ => 2 * arithmeticAbelianHeights_40 N N N N a * N := by
  have haddImpl : ∀ {f h : ℕ × ℕ → ℕ}, Primrec f → Primrec h → Primrec fun x => f x + h x :=
    fun hf hh => Primrec.nat_add.comp hf hh
  have hmul : ∀ {f h : ℕ × ℕ → ℕ}, Primrec f → Primrec h → Primrec fun x => f x * h x :=
    fun hf hh => Primrec.nat_mul.comp hf hh
  change Primrec fun x : ℕ × ℕ => 2 * arithmeticAbelianHeights_40 x.1 x.1 x.1 x.1 x.2 * x.1
  unfold arithmeticAbelianHeights_40
  repeat (first | exact Primrec.fst | exact Primrec.snd | exact Primrec.const _ |
    refine haddImpl ?_ ?_ | refine hmul ?_ ?_)

theorem computableCondition_52 : ComputableCondition_115 := by
  refine ⟨fun N a => 2 * arithmeticAbelianHeights_40 N N N N a * N, fun _ _ => 0,
    primrecGtMul_2.to_comp, (Primrec₂.const 0).to_comp, ?_⟩
  intro 𝒞 N d₀ d' g e b a a₀ h₀ h' hg he _ p _ _ _ P hP c
  have hle : 2 * arithmeticAbelianHeights_40 d₀ d' g e a * d' ≤ 2 * arithmeticAbelianHeights_40 N N N N a * N :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2
      (unfoldGcongrLe_2 h₀ h' hg he le_rfl)) h'
  obtain ⟨R, hR, hvImpl⟩ := existsPrimeDepth 𝒞 d₀ d' g e b a
    (2 * arithmeticAbelianHeights_40 N N N N a * N - 2 * arithmeticAbelianHeights_40 d₀ d' g e a * d') a₀ p P hP c
  rw [Nat.add_sub_cancel' hle] at hR
  exact existsOutPrime_3 hR hvImpl

end Arithmetic.AbelianHeights
