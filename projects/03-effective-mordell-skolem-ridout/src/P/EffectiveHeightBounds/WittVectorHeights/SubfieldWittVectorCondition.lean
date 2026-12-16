module
public import P.EffectiveHeightBounds.WittMinpolySplitting.DepthSplitting

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials depthInProof

variable {𝒞 : Cone} {d₀ d' : ℕ}

section liftsIffLiftsRing

variable {ι : Type} (T : ι → Prop) [DecidablePred T]

private theorem valueEqZero_864 (m : ι →₀ ℕ) (h : ∀ i ∈ m.support, ¬ T i) :
    sumInProof_6 T m = 0 := by
  unfold sumInProof_6
  rw [Finsupp.sum]
  exact Finset.sum_eq_zero fun i hi => by simp [h i hi]

private theorem eIdentity_15 (n : ι) (E : MvPolynomial ι ℤ) (h : ∀ t ∈ E.vars, ¬ T t) :
    mvPolynomialInProof_109 T n E = E := by
  have hz : ∀ m ∈ E.support, sumInProof_6 T m = 0 := fun m hm =>
    valueEqZero_864 T m fun i hi => h i ((mem_vars_iff_mem_support i).2 ⟨m, hm, hi⟩)
  have hD : E.support.sup (sumInProof_6 T) = 0 :=
    Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => (hz m hm).le)
  unfold mvPolynomialInProof_109
  conv_rhs => rw [E.as_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [hD, hz m hm]
  simp

private theorem varsEqN (n : ι) (E : MvPolynomial ι ℤ) :
    ∀ t ∈ (mvPolynomialInProof_109 T n E).vars, t ∈ E.vars ∨ t = n := by
  classical
  intro t ht
  unfold mvPolynomialInProof_109 at ht
  obtain ⟨m, hm, ht'⟩ := Finset.mem_biUnion.1 (vars_sum_subset _ _ ht)
  rw [vars_monomial (mem_support_iff.1 hm)] at ht'
  rcases Finset.mem_union.1 (Finsupp.support_add ht') with h1 | h1
  · exact Or.inl ((mem_vars_iff_mem_support t).2 ⟨m, hm, h1⟩)
  · exact Or.inr (Finset.mem_singleton.1 (Finsupp.support_single_subset h1))

private theorem aevalEqSupport_5 {R : Type} [CommRing R] (n : ι) (E : MvPolynomial ι ℤ) (x y : ι → R)
    (hT : ∀ t ∈ E.vars, T t) (hxy : ∀ t, T t → x t = y t * x n) :
    aeval x (mvPolynomialInProof_109 T n E) =
      x n ^ (E.support.sup (sumInProof_6 T)) * eval₂ (Int.castRingHom R) y E := by
  unfold mvPolynomialInProof_109
  rw [map_sum, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : sumInProof_6 T m ≤ E.support.sup (sumInProof_6 T) := Finset.le_sup hm
  have hsupp : ∀ i ∈ m.support, T i := fun i hi => hT i ((mem_vars_iff_mem_support i).2 ⟨m, hm, hi⟩)
  have hprodImpl : m.prod (fun i k => x i ^ k) =
      (∏ i ∈ m.support, y i ^ m i) * x n ^ sumInProof_6 T m := by
    rw [Finsupp.prod, sumInProof_6, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    simp only [hsupp i hi, ite_true]
    rw [hxy i (hsupp i hi), mul_pow]
  rw [aeval_monomial, Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]),
    Finsupp.prod_single_index (by simp), hprodImpl]
  have hpowImpl : x n ^ (E.support.sup (sumInProof_6 T)) = x n ^ sumInProof_6 T m *
      x n ^ (E.support.sup (sumInProof_6 T) - sumInProof_6 T m) := by
    rw [← pow_add, Nat.add_sub_cancel' hle]
  rw [hpowImpl]
  simp only [algebraMap_int_eq, eq_intCast]
  ring

end liftsIffLiftsRing

section liftsIffLiftsRing_2

open Polynomial in
private def mvPolynomialSupported (c : Bool) :
    MvPolynomial.supported ℤ {t : depthInProof 𝒞 d₀ d' | inlInr_7 c t} →+* mvPolynomialInProof_47 𝒞 d₀ d' :=
  (MvPolynomial.supported ℤ {t : depthInProof 𝒞 d₀ d' | inlInr_7 c t}).val.toRingHom

private def subringPolynomial_5 (c : Bool) : Subring (Polynomial (mvPolynomialInProof_47 𝒞 d₀ d')) :=
  Polynomial.liftsRing (mvPolynomialSupported c)

private theorem polynomialMemSubringPolynomial_3 {c : Bool} {t : depthInProof 𝒞 d₀ d'} (h : inlInr_7 c t) :
    Polynomial.C (X t) ∈ subringPolynomial_5 c := by
  rw [subringPolynomial_5, ← Polynomial.lifts_iff_liftsRing]
  exact Polynomial.C_mem_lifts (mvPolynomialSupported c) ⟨X t, MvPolynomial.X_mem_supported.2 h⟩

private theorem polynomialMemSubringPolynomial_2 (c : Bool) :
    (Polynomial.X : Polynomial (mvPolynomialInProof_47 𝒞 d₀ d')) ∈ subringPolynomial_5 c := by
  rw [subringPolynomial_5, ← Polynomial.lifts_iff_liftsRing]
  exact Polynomial.X_mem_lifts _

private theorem subringPolynomialMembership_2 {c : Bool} {t : Fin d' → depthInProof 𝒞 d₀ d'}
    (h : ∀ k, inlInr_7 c (t k)) : polynomialMvPolynomial_21 (fun k => X (t k)) ∈ subringPolynomial_5 c :=
  Subring.sum_mem _ fun k _ =>
    Subring.mul_mem _ (polynomialMemSubringPolynomial_3 (h k)) (Subring.pow_mem _ (polynomialMemSubringPolynomial_2 c) _)

private theorem subringPolynomial_2 (c : Bool) :
    polynomialMvPolynomial_15 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c ∈ subringPolynomial_5 c :=
  subringPolynomialMembership_2 fun _ => rfl

private theorem subringPolynomialMembership_3 {c : Bool} {t : Fin d₀ → depthInProof 𝒞 d₀ d'}
    (h : ∀ k, inlInr_7 c (t k)) : polynomialMvPolynomial_25 c (fun k => X (t k)) ∈ subringPolynomial_5 c :=
  Subring.sum_mem _ fun k _ => Subring.mul_mem _ (polynomialMemSubringPolynomial_3 (h k))
    (Subring.pow_mem _ (subringPolynomial_2 c) _)

private theorem subringPolynomialSubring_2 (c : Bool) :
    polynomialMvPolynomial_18 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c ∈ subringPolynomial_5 c :=
  Subring.add_mem _ (Subring.pow_mem _ (polynomialMemSubringPolynomial_2 c) _) (Subring.sum_mem _ fun _ _ =>
    Subring.mul_mem _ (polynomialMemSubringPolynomial_3 rfl) (Subring.pow_mem _ (polynomialMemSubringPolynomial_2 c) _))

private theorem subringPolynomialSubring (c : Bool) :
    polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c ∈ subringPolynomial_5 c :=
  Subring.add_mem _ (Subring.pow_mem _ (polynomialMemSubringPolynomial_2 c) _) (Subring.sum_mem _ fun _ _ =>
    Subring.mul_mem _ (polynomialMemSubringPolynomial_3 rfl) (Subring.pow_mem _ (polynomialMemSubringPolynomial_2 c) _))

private theorem monicPolynomial (c : Bool) : (polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic :=
  Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

private theorem frameInProof_96 (c : Bool) (v : 𝒞.θ ⊕ 𝒞.η) :
    frameInProof_15 (d₀ := d₀) (d' := d') c v ∈ subringPolynomial_5 c := by
  rcases v with a | j
  · exact subringPolynomialMembership_3 fun _ => rfl
  · exact subringPolynomialMembership_2 fun _ => rfl

private theorem aevalFrame_2 (c : Bool) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    aeval (frameInProof_15 (d₀ := d₀) (d' := d') c) G ∈ subringPolynomial_5 c :=
  MvPolynomial.eval₂_mem (fun _ _ => by rw [eq_intCast]; exact intCast_mem _ _)
    (frameInProof_96 c)

private theorem subringPolynomialMembership {c : Bool} {q r : Polynomial (mvPolynomialInProof_47 𝒞 d₀ d')}
    (hq : q ∈ subringPolynomial_5 c) (hr : r ∈ subringPolynomial_5 c) : q.comp r ∈ subringPolynomial_5 c := by
  rw [subringPolynomial_5, ← Polynomial.lifts_iff_liftsRing, Polynomial.mem_lifts] at hq hr ⊢
  obtain ⟨q', rfl⟩ := hq
  obtain ⟨r', rfl⟩ := hr
  exact ⟨q'.comp r', Polynomial.map_comp _ _ _⟩

private theorem mvPolynomialMembership_62 {c : Bool} {h : Polynomial (mvPolynomialInProof_47 𝒞 d₀ d')}
    (hh : h ∈ subringPolynomial_5 c) (k : Fin d') :
    mvPolynomialInProof_132 c h k ∈ MvPolynomial.supported ℤ {t : depthInProof 𝒞 d₀ d' | inlInr_7 c t} := by
  have hm := subringPolynomialSubring (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c
  rw [subringPolynomial_5, ← Polynomial.lifts_iff_liftsRing] at hh hm
  obtain ⟨q', hq', -, hmonImpl⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hm (monicPolynomial c)
  obtain ⟨h', rfl⟩ := (Polynomial.mem_lifts _).1 hh
  unfold mvPolynomialInProof_132 coeffInProof_2
  rw [← hq', ← Polynomial.map_modByMonic _ hmonImpl, Polynomial.coeff_map]
  exact ((h' %ₘ q').coeff k).2

private theorem varsKeyMem (g : ℕ) (c : Bool) (i : mvPolynomialInProof_369 𝒞 d') :
    ∀ t ∈ (mvPolynomialInProof_98 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i).vars, inlInr_7 c t := by
  have key : mvPolynomialInProof_98 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i ∈
      MvPolynomial.supported ℤ {t : depthInProof 𝒞 d₀ d' | inlInr_7 c t} := by
    rcases i with k | ⟨G, k⟩ | k
    · exact mvPolynomialMembership_62 (subringPolynomialMembership (subringPolynomialSubring_2 c)
        (subringPolynomial_2 c)) k
    · exact mvPolynomialMembership_62 (aevalFrame_2 c _) k
    · refine mvPolynomialMembership_62 (Subring.sub_mem _ (Subring.sum_mem _ fun f _ =>
        Subring.mul_mem _
          (subringPolynomialMembership_2 (t := fun k => inlInr_48 c f k) fun _ => rfl)
          (Subring.pow_mem _ (aevalFrame_2 c _) _))
        (Subring.pow_mem _
          (subringPolynomialMembership_2 (t := fun k => inlInr_27 c k) fun _ => rfl) _)) k
  intro t ht
  exact (MvPolynomial.mem_supported.1 key) ht

private theorem notInrInl {c : Bool} {t : depthInProof 𝒞 d₀ d'}
    (h : inlInr_7 c t) : ¬ inrInl_4 t := by
  rcases t with ⟨c', _ | _⟩ | _ <;> simp_all [inlInr_7, inrInl_4]

private theorem notCSimpAll {c c' : Bool} {t : depthInProof 𝒞 d₀ d'}
    (h : inlInr_7 c t) (hc : c' ≠ c) : ¬ inlInr_7 c' t := by
  rcases t with ⟨c'', _ | _⟩ | _ <;> (simp_all [inlInr_7]; try exact fun h' => hc h'.symm)

private theorem notDen (c c' : Bool) :
    ¬ inlInr_7 c' (den c : depthInProof 𝒞 d₀ d') := by
  simp [inlInr_7, den]

private theorem mvPolynomialIdentity_602 {c : Bool} (E : mvPolynomialInProof_47 𝒞 d₀ d')
    (hE : ∀ t ∈ E.vars, inlInr_7 c t) :
    mvPolynomialInProof_59 E = mvPolynomialInProof_109 (inlInr_7 c) (den c) E := by
  unfold mvPolynomialInProof_59
  rw [eIdentity_15 _ _ E fun t ht => notInrInl (hE t ht)]
  cases c
  · refine eIdentity_15 _ _ _ fun t ht => ?_
    rcases varsEqN _ _ E t ht with h | rfl
    · exact notCSimpAll (hE t h) (by decide)
    · exact notDen _ _
  · rw [eIdentity_15 (inlInr_7 false) _ E fun t ht =>
      notCSimpAll (hE t ht) (by decide)]

end liftsIffLiftsRing_2

def SubfieldWittVectorCondition_3 (p : ℕ) [Fact p.Prime] (g a b a' : ℕ) (a₀ : 𝒞.θ) (c : Bool)
    (P : 𝒞.Φ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) 𝒞.depth) (R : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (depthInProof_3 𝒞 d₀ d')) :
    Prop :=
  ∀ (S : Type) [Field S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S] (x : Pt p (depthInProof 𝒞 d₀ d') S)
    (ρ : Fin d' → WittVector p S),
    (∀ i, mvPolynomialWittVector_5 x (mvPolynomialInProof_98 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i) = 0) →
    IsUnit ((x (den c)).coeff 0) →
    (polynomialMvPolynomial_9 c).map (mvPolynomialWittVector_5 x) = ∏ σ, (Polynomial.X - Polynomial.C (ρ σ)) →
    ev (ResidueGeometry.PrimeFieldClosure p) _ x R =
      ((x (den c)).coeff 0) ^ (p * a') * ∏ σ, arithmeticAbelianHeights_14 g a b a₀ c P x (ρ σ)

section Shape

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

private theorem powerSeriesIdentity_3 {R : Type} [CommRing R] [CharP R p] (x y : WittVector p R) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 := by
  have hm : WittVector.wittMul p 1 = (X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (1, 1) +
      (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (0, 1) +
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1) :=
    mul_left_cancel₀ (mvPolynomialNeZero_7 _) mvPolynomialIdentity_68
  rw [WittVector.mul_coeff, hm]
  simp [WittVector.peval, Function.uncurry]

private def wittVectorTeichmuller_11 {S : Type} [CommRing S] (c : Bool) (l : S)
    (x : Pt p (depthInProof 𝒞 d₀ d') S) :
    Pt p (depthInProof 𝒞 d₀ d') S :=
  fun t => if inlInProof_9 c t then WittVector.teichmuller p l * x t else x t

private theorem inverseIdentity_3 {W : Type} [CommRing W] {u : W} (hu : IsUnit u) (a n : W) :
    u * a * Ring.inverse (u * n) = a * Ring.inverse n := by
  rw [Ring.mul_inverse_rev]
  have h := Ring.mul_inverse_cancel u hu
  linear_combination (a * Ring.inverse n) * h

private theorem isUnitWittVectorEq {S : Type} [CommRing S] (c : Bool) {l : S} (hl : IsUnit l)
    (x : Pt p (depthInProof 𝒞 d₀ d') S) (t : depthInProof 𝒞 d₀ d') (ht : t ≠ den c) :
    wittVector_21 (wittVectorTeichmuller_11 c l x) t = wittVector_21 x t := by
  have hT : IsUnit (WittVector.teichmuller p l) := hl.map _
  rcases t with ⟨c', _ | u⟩ | u
  · have hc : c' ≠ c := fun h => ht (by subst h; rfl)
    cases c <;> cases c' <;> simp_all [wittVector_21, wittVectorTeichmuller_11, inlInr_7, inlInProof_9, inrInl_4]
  · by_cases hc : c' = c
    · subst hc
      cases c' <;> simp [wittVector_21, wittVectorTeichmuller_11, inlInr_7, inlInProof_9, den,
        inverseIdentity_3 hT]
    · cases c <;> cases c' <;> simp_all [wittVector_21, wittVectorTeichmuller_11, inlInr_7, inlInProof_9, den]
  · cases c <;> simp [wittVector_21, wittVectorTeichmuller_11, inlInr_7, inlInProof_9, inrInl_4, inrInl_3]

end Shape

section Blocks

variable {W : Type} [CommRing W] (f₁ f₂ : mvPolynomialInProof_47 𝒞 d₀ d' →+* W) (c : Bool)
  (hX : ∀ t, t ≠ den c → f₁ (X t) = f₂ (X t))
include hX

private theorem polynomialMapSumGt_4 {v : Fin d' → depthInProof 𝒞 d₀ d'} (hvImpl : ∀ k, v k ≠ den c) :
    (polynomialMvPolynomial_21 fun k => X (v k)).map f₁ = (polynomialMvPolynomial_21 fun k => X (v k)).map f₂ := by
  simp only [polynomialMvPolynomial_21, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, hX _ (hvImpl _)]

private theorem denEq : (polynomialMvPolynomial_15 c).map f₁ = (polynomialMvPolynomial_15 c).map f₂ :=
  polynomialMapSumGt_4 f₁ f₂ c hX fun k => by simp [inlInr_36, den]

private theorem polynomialMapSumGt_3 {v : Fin d₀ → depthInProof 𝒞 d₀ d'} (hvImpl : ∀ k, v k ≠ den c) :
    (polynomialMvPolynomial_25 c fun k => X (v k)).map f₁ = (polynomialMvPolynomial_25 c fun k => X (v k)).map f₂ := by
  simp only [polynomialMvPolynomial_25, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, denEq f₁ f₂ c hX, hX _ (hvImpl _)]

private theorem polynomialMapAddEq_2 : (polynomialMvPolynomial_18 c).map f₁ = (polynomialMvPolynomial_18 c).map f₂ := by
  simp only [polynomialMvPolynomial_18, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    fun k => hX (minpolyInl c k) (by simp [minpolyInl, den])]

private theorem polynomialMapAddEq_4 : (polynomialMvPolynomial_9 c).map f₁ = (polynomialMvPolynomial_9 c).map f₂ := by
  simp only [polynomialMvPolynomial_9, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    fun k => hX (inlInr_22 c k) (by simp [inlInr_22, den])]

private theorem polynomialIdentity_155 :
    (Polynomial.derivative (polynomialMvPolynomial_18 c)).map f₁ = (Polynomial.derivative (polynomialMvPolynomial_18 c)).map f₂ := by
  rw [← Polynomial.derivative_map, ← Polynomial.derivative_map, polynomialMapAddEq_2 f₁ f₂ c hX]

private theorem denEq_2 (f : 𝒞.Φ) :
    (polynomialMvPolynomial_20 c f).map f₁ = (polynomialMvPolynomial_20 c f).map f₂ :=
  polynomialMapSumGt_4 f₁ f₂ c hX fun k => by simp [inlInr_48, den]

private theorem frameIdentity_15 (v : 𝒞.θ ⊕ 𝒞.η) :
    (frameInProof_15 c v).map f₁ = (frameInProof_15 c v).map f₂ := by
  rcases v with a | j
  · exact polynomialMapSumGt_3 f₁ f₂ c hX fun k => by simp [inlInr_35, den]
  · exact polynomialMapSumGt_4 f₁ f₂ c hX fun k => by simp [inlInr_29, den]

end Blocks

section metricSpaceDist

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem evalHomXEq (c : Bool) {l : S} (hl : IsUnit l)
    (x : Pt p (depthInProof 𝒞 d₀ d') S)
    (t : depthInProof 𝒞 d₀ d') (ht : t ≠ den c) :
    mvPolynomialWittVector_5 (wittVectorTeichmuller_11 c l x) (X t) = mvPolynomialWittVector_5 x (X t) := by
  simp only [mvPolynomialWittVector_5, eval₂Hom_X']
  exact isUnitWittVectorEq c hl x t ht

private theorem frameIdentityEq (c : Bool) {l : S} (hl : IsUnit l)
    (x : Pt p (depthInProof 𝒞 d₀ d') S) (ρ : WittVector p S) :
    frameEval c (wittVectorTeichmuller_11 c l x) ρ = frameEval c x ρ := by
  funext v
  simp only [frameEval]
  rw [frameIdentity_15 _ _ c (evalHomXEq c hl x)]

private theorem polynomialIdentityDenEqEq [Algebra (ResidueGeometry.PrimeFieldClosure p) S] (g a b : ℕ) (a₀ : 𝒞.θ) (c : Bool)
    (P : 𝒞.Φ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) 𝒞.depth) {l : S} (hl : IsUnit l)
    (x : Pt p (depthInProof 𝒞 d₀ d') S) (ρ : WittVector p S) :
    arithmeticAbelianHeights_14 g a b a₀ c P (wittVectorTeichmuller_11 c l x) ρ = arithmeticAbelianHeights_14 g a b a₀ c P x ρ := by
  have hX := evalHomXEq c hl x
  simp only [arithmeticAbelianHeights_14, frameIdentityEq c hl x ρ, polynomialIdentity_155 _ _ c hX,
    denEq _ _ c hX, denEq_2 _ _ c hX]

end metricSpaceDist

section Homogeneous

variable {p : ℕ} [hp : Fact p.Prime]

private def elimInProof_12 (𝒞 : Cone) (d₀ d' p : ℕ) : elimInr (depthInProof_3 𝒞 d₀ d') → ℕ := fun v => p ^ v.1.2

private theorem tNeDen {c : Bool} {t : depthInProof 𝒞 d₀ d'} (ht : inlInr_7 c t) :
    t ≠ den c := by
  rintro rfl
  cases c <;> simp [inlInr_7, den] at ht

private theorem coeffEqElim {S : Type} [CommRing S] [CharP S p] (c : Bool) (l : S)
    (x : Pt p (depthInProof 𝒞 d₀ d') S) (v : elimInr (depthInProof_3 𝒞 d₀ d')) (hvImpl : inlInProof_9 c v.1.1) :
    (wittVectorTeichmuller_11 c l x v.1.1).coeff v.1.2 = l ^ elimInProof_12 𝒞 d₀ d' p v * (x v.1.1).coeff v.1.2 := by
  obtain ⟨⟨t, j⟩, hj⟩ := v
  have hj' : j = 0 ∨ j = 1 := by simp [depthInProof_3] at hj; omega
  simp only [wittVectorTeichmuller_11, hvImpl, ↓reduceIte, elimInProof_12]
  rcases hj' with rfl | rfl
  · simp [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
  · rw [powerSeriesIdentity_3, WittVector.teichmuller_coeff_zero,
      WittVector.teichmuller_coeff_pos p l 1 one_pos]
    simp

private def polynomialInProof_95 {S : Type} [CommRing S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S]
    (x : Pt p (depthInProof 𝒞 d₀ d') S)
    (R : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (depthInProof_3 𝒞 d₀ d')) : Polynomial S :=
  ∑ m ∈ R.support, Polynomial.C (ev (ResidueGeometry.PrimeFieldClosure p) _ x (monomial m (R.coeff m))) *
    Polynomial.X ^ Finsupp.weight (elimInProof_12 𝒞 d₀ d' p) m

private theorem subfieldEqPolynomial_2 {S : Type} [CommRing S] [CharP S p]
    [Algebra (ResidueGeometry.PrimeFieldClosure p) S]
    (c : Bool) (x : Pt p (depthInProof 𝒞 d₀ d') S) (R : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (depthInProof_3 𝒞 d₀ d'))
    (hvImpl : ∀ v ∈ R.vars, inlInProof_9 c v.1.1) (l : S) :
    ev (ResidueGeometry.PrimeFieldClosure p) _ (wittVectorTeichmuller_11 c l x) R = (polynomialInProof_95 x R).eval l := by
  conv_lhs => rw [R.as_sum]
  simp only [polynomialInProof_95, map_sum, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [ev, aeval_monomial]
  have hm' : ∀ v ∈ m.support, inlInProof_9 c v.1.1 := fun v hvm =>
    hvImpl v ((mem_vars_iff_mem_support v).2 ⟨m, hm, hvm⟩)
  rw [Finsupp.prod_congr (g2 := fun v e => (l ^ elimInProof_12 𝒞 d₀ d' p v * (x v.1.1).coeff v.1.2) ^ e)
    (fun v hvm => by rw [coeffEqElim c l x v (hm' v hvm)])]
  simp only [mul_pow, Finsupp.prod_mul]
  have hl : (m.prod fun v e => (l ^ elimInProof_12 𝒞 d₀ d' p v) ^ e) =
      l ^ Finsupp.weight (elimInProof_12 𝒞 d₀ d' p) m := by
    rw [Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [← pow_mul, smul_eq_mul, mul_comm]
  rw [hl]
  ring

private theorem polynomialEqSubfield {S : Type} [CommRing S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S]
    (x : Pt p (depthInProof 𝒞 d₀ d') S) (R : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (depthInProof_3 𝒞 d₀ d')) (n : ℕ) :
    (polynomialInProof_95 x R).coeff n =
      ev (ResidueGeometry.PrimeFieldClosure p) _ x (weightedHomogeneousComponent (elimInProof_12 𝒞 d₀ d' p) n R) := by
  classical
  rw [weightedHomogeneousComponent_apply, map_sum, polynomialInProof_95, Polynomial.finsetSum_coeff,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  by_cases h : Finsupp.weight (elimInProof_12 𝒞 d₀ d' p) m = n
  · simp [h]
  · simp [h, Ne.symm h]

private theorem finsuppIdentity_114 (m : ProjectiveVarietiesCondition (depthInProof_3 𝒞 d₀ d')) :
    asIdealEqP p (1 : depthInProof 𝒞 d₀ d' → ℝ) m = (Finsupp.weight (elimInProof_12 𝒞 d₀ d' p) m : ℝ) / p := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, natDegreeBound, elimInProof_12, depthInProof_3, Pi.one_apply,
    one_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

end Homogeneous

private theorem isUnitDen_3 {p : ℕ} [Fact p.Prime] {S : Type} [Field S]
    [Algebra (ResidueGeometry.PrimeFieldClosure p) S] (g : ℕ) (c : Bool) (x : Pt p (depthInProof 𝒞 d₀ d') S)
    (h : ∀ i, aeval x (mvPolynomialInProof_59 (mvPolynomialInProof_98 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i)) = 0)
    (hu : IsUnit ((x (den c)).coeff 0)) :
    ∀ i, mvPolynomialWittVector_5 x (mvPolynomialInProof_98 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i) = 0 := by
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (ResidueGeometry.PrimeFieldClosure p) S).injective p
  have hunit : IsUnit (x (den c)) := WittVector.isUnit_of_coeff_zero_ne_zero _ hu.ne_zero
  intro i
  have hvImpl := varsKeyMem (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i
  have hxy : ∀ t, inlInr_7 c t → x t = wittVector_21 x t * x (den c) := by
    intro t ht
    have hvalImpl : wittVector_21 x t = x t * Ring.inverse (x (den c)) := by
      cases c
      · have h1 : ¬ inlInr_7 true t := notCSimpAll ht (by decide)
        simp [wittVector_21, h1, ht]
      · simp [wittVector_21, ht]
    rw [hvalImpl, mul_assoc, Ring.inverse_mul_cancel _ hunit, mul_one]
  have h1 := h i
  rw [mvPolynomialIdentity_602 _ hvImpl, aevalEqSupport_5 _ _ _ x (wittVector_21 x) hvImpl hxy] at h1
  exact (hunit.pow _).mul_right_eq_zero.1 h1

theorem existsOutPrime_3 {p : ℕ} [Fact p.Prime] {g a b a' : ℕ} {a₀ : 𝒞.θ} {c : Bool}
    {P : 𝒞.Φ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) 𝒞.depth} {R : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (depthInProof_3 𝒞 d₀ d')}
    (hR : SubfieldWittVectorCondition_3 p g a b a' a₀ c P R) (hvImpl : ∀ v ∈ R.vars, inlInProof_9 c v.1.1) :
    ∃ R', SubmoduleDepVarsCondition (d₀ := d₀) (d' := d') p g a b a' a₀ c P R' := by
  classical
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine ⟨weightedHomogeneousComponent (elimInProof_12 𝒞 d₀ d' p) (p * a') R, ?_, ?_, ?_⟩
  · rw [submoduleDep, mem_restrictSupport_iff]
    intro m hm
    have hw : Finsupp.weight (elimInProof_12 𝒞 d₀ d' p) m = p * a' := by
      by_contra h
      exact (mem_support_iff.1 hm) (by simp [coeff_weightedHomogeneousComponent, h])
    simp only [Set.mem_ofPred_eq, finsuppIdentity_114, hw]
    push_cast
    rw [mul_div_cancel_left₀ _ hp0]
  · intro v hv'
    apply hvImpl
    obtain ⟨m, hm, hvm⟩ := (mem_vars_iff_mem_support v).1 hv'
    refine (mem_vars_iff_mem_support v).2 ⟨m, ?_, hvm⟩
    rw [mem_support_iff, coeff_weightedHomogeneousComponent] at hm
    rw [mem_support_iff]
    split_ifs at hm
    · exact hm
    · exact absurd rfl hm
  · intro S _ _ x ρ hclImpl hu hsplit
    have : CharP S p :=
      charP_of_injective_algebraMap (algebraMap (ResidueGeometry.PrimeFieldClosure p) S).injective p
    have : Infinite S := Infinite.of_injective _ (algebraMap (ResidueGeometry.PrimeFieldClosure p) S).injective
    have logHeightLeNum := isUnitDen_3 g c x hclImpl hu
    set T := ((x (den c)).coeff 0) ^ (p * a') * ∏ σ, arithmeticAbelianHeights_14 g a b a₀ c P x (ρ σ) with hT
    have hvalImpl : ∀ l : S, l ≠ 0 → (polynomialInProof_95 x R).eval l = l ^ (p * a') * T := by
      intro l hl
      have hlu : IsUnit l := hl.isUnit
      have hX := evalHomXEq c hlu x
      have hden : (wittVectorTeichmuller_11 c l x (den c)).coeff 0 = l * (x (den c)).coeff 0 := by
        have : inlInProof_9 c (den c : depthInProof 𝒞 d₀ d') := by cases c <;> simp [inlInProof_9, den]
        simp [wittVectorTeichmuller_11, this, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
      rw [← subfieldEqPolynomial_2 c x R hvImpl l, hR S (wittVectorTeichmuller_11 c l x) ρ ?_ ?_ ?_]
      · simp only [polynomialIdentityDenEqEq g a b a₀ c P hlu x, hT, hden]
        ring
      · intro i
        rw [← logHeightLeNum i]
        simp only [mvPolynomialWittVector_5]
        exact eval₂Hom_congr' rfl (fun t ht _ => isUnitWittVectorEq c hlu x t
          (tNeDen (varsKeyMem g c i t ht))) rfl
      · rw [hden]
        exact hlu.mul hu
      · rw [polynomialMapAddEq_4 _ _ c hX, hsplit]
    have hQ : polynomialInProof_95 x R - Polynomial.C T * Polynomial.X ^ (p * a') = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      refine Set.Infinite.mono ?_ (Set.finite_singleton (0 : S)).infinite_compl
      intro l hl
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hl
      change Polynomial.IsRoot _ l
      rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, hvalImpl l hl, mul_comm, sub_self]
    have hc := congrArg (fun q => Polynomial.coeff q (p * a')) hQ
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
      sub_eq_zero] at hc
    rw [← polynomialEqSubfield, hc]
    simp

end Arithmetic.AbelianHeights
