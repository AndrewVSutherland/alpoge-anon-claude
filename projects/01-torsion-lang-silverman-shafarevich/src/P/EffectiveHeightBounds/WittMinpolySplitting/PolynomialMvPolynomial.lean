module
public import P.EffectiveHeightBounds.WittMinpolySplitting.DepthSplitting

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.CoeffTruncateFunNthMulCoeffTheory

open MvPolynomial ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials depthInProof

section General

theorem aevalIdentity_454 {σ R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    {ω : σ → ℕ} {m : ℕ} {Q : MvPolynomial σ R} (hQ : Q.IsWeightedHomogeneous ω m) (c : A)
    (z : σ → A) : aeval (fun v => c ^ ω v * z v) Q = c ^ m * aeval z Q := by
  classical
  conv_lhs => rw [Q.as_sum]
  conv_rhs => rw [Q.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight ω d = m := hQ (mem_support_iff.mp hd)
  rw [aeval_monomial, aeval_monomial, ← hw, Finsupp.weight_apply]
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, smul_eq_mul]
  rw [show (∑ i ∈ d.support, ω i * d i) = ∑ i ∈ d.support, d i * ω i from
    Finset.sum_congr rfl fun i _ => Nat.mul_comm _ _]
  ring

theorem wittVectorEqCoeff_44 {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k]
    [CharP k p] (a : k) (y : WittVector p k) :
    (WittVector.teichmuller p a * y).coeff 1 = a ^ p * y.coeff 1 := by
  obtain ⟨F, hF⟩ := WittVector.nth_mul_coeff p k 0
  have key : ∀ z : WittVector p k, (WittVector.teichmuller p a * z).coeff 1 =
      z.coeff 1 * a ^ p + F (WittVector.truncateFun 1 (WittVector.teichmuller p a))
        (WittVector.truncateFun 1 z) := by
    intro z
    have := hF (WittVector.teichmuller p a) z
    simp only [zero_add, pow_one, WittVector.teichmuller_coeff_zero,
      WittVector.teichmuller_coeff_pos p a 1 one_pos, zero_mul] at this
    exact this
  have htrImpl : WittVector.truncateFun 1 y =
      WittVector.truncateFun 1 (WittVector.teichmuller p (y.coeff 0)) := by
    ext i
    fin_cases i
    simp [WittVector.coeff_truncateFun, WittVector.teichmuller_coeff_zero]
  have h0 := key (WittVector.teichmuller p (y.coeff 0))
  rw [← map_mul, WittVector.teichmuller_coeff_pos p _ 1 one_pos,
    WittVector.teichmuller_coeff_pos p _ 1 one_pos, zero_mul, zero_add] at h0
  rw [key y, htrImpl, ← h0, add_zero, mul_comm]

theorem matrixDetIdentity {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R')
    {c : Polynomial R} (hc : c.Monic) (d : ℕ) (h : Polynomial R) :
    f (matrixDet_4 c d h) = matrixDet_4 (c.map f) d (h.map f) := by
  unfold matrixDet_4 matrixInProof_175 coeffInProof_2
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  rw [← Polynomial.coeff_map, Polynomial.map_modByMonic f hc]
  simp

theorem multisetIdentity_2 {R : Type*} [CommRing R] [IsDomain R] {d : ℕ}
    (a b : Fin d → R) (hb : Function.Injective b)
    (oneLeExpExp : ∀ σ, (∏ τ, (Polynomial.X - Polynomial.C (a τ))).eval (b σ) = 0) :
    Multiset.map a Finset.univ.val = Multiset.map b Finset.univ.val := by
  classical
  have hq : (∏ τ, (Polynomial.X - Polynomial.C (a τ))) =
      ((Finset.univ.val.map a).map fun r => Polynomial.X - Polynomial.C r).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
  have hroots : (∏ τ, (Polynomial.X - Polynomial.C (a τ))).roots = Finset.univ.val.map a := by
    rw [hq, Polynomial.roots_multiset_prod_X_sub_C]
  have hNeInProof : (∏ τ, (Polynomial.X - Polynomial.C (a τ))) ≠ 0 :=
    (Polynomial.monic_prod_of_monic _ _ fun τ _ => Polynomial.monic_X_sub_C (a τ)).ne_zero
  have hle : Finset.univ.val.map b ≤ Finset.univ.val.map a := by
    rw [← hroots]
    refine (Multiset.le_iff_subset (Multiset.Nodup.map hb Finset.univ.nodup)).2 ?_
    intro r hr
    obtain ⟨σ, -, rfl⟩ := Multiset.mem_map.1 hr
    exact (Polynomial.mem_roots hNeInProof).2 (oneLeExpExp σ)
  exact (Multiset.eq_of_le_of_card_le hle (by simp)).symm

end General

section mulInverseCancel

variable {ι : Type} (T : ι → Prop) [DecidablePred T]

theorem sumIdentity_528 (a b : ι →₀ ℕ) :
    sumInProof_6 T (a + b) = sumInProof_6 T a + sumInProof_6 T b := by
  unfold sumInProof_6
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun i _ _ => by split_ifs <;> simp)

theorem sumEqZero_30 {n : ι} (hn : ¬ T n) (k : ℕ) :
    sumInProof_6 T (Finsupp.single n k) = 0 := by
  unfold sumInProof_6
  rw [Finsupp.sum_single_index (by simp)]
  simp [hn]

theorem sumIdentity_496 (T' : ι → Prop) [DecidablePred T'] {n : ι}
    (hn : ¬ T' n) (D : ℕ) (E : MvPolynomial ι ℤ) {m' : ι →₀ ℕ}
    (hm' : m' ∈ (mvPolynomialInProof_294 T n D E).support) :
    ∃ m ∈ E.support, sumInProof_6 T' m' = sumInProof_6 T' m := by
  classical
  unfold mvPolynomialInProof_294 at hm'
  obtain ⟨m, hm, hHmIdentity⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hm')
  have h := MvPolynomial.support_monomial_subset hHmIdentity
  rw [Finset.mem_singleton] at h
  exact ⟨m, hm, by rw [h, sumIdentity_528, sumEqZero_30 T' hn, add_zero]⟩

theorem aevalIdentity_829 (n : ι) {A : Type*} [CommRing A] (x : ι → A)
    (hx : IsUnit (x n)) (D : ℕ) (E : MvPolynomial ι ℤ)
    (hD : ∀ m ∈ E.support, sumInProof_6 T m ≤ D) :
    aeval x (mvPolynomialInProof_294 T n D E) =
      x n ^ D * aeval (fun i => if T i then x i * Ring.inverse (x n) else x i) E := by
  classical
  set v := Ring.inverse (x n)
  have hvImpl : x n * v = 1 := Ring.mul_inverse_cancel _ hx
  have hy : (fun i => if T i then x i * v else x i) = fun i => x i * (if T i then v else 1) := by
    funext i; split_ifs <;> simp
  rw [hy]
  conv_rhs => rw [E.as_sum]
  simp only [mvPolynomialInProof_294, map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hpd := hD m hm
  rw [Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (by simp)]
  have hprodImpl : (m.prod fun i k => (x i * (if T i then v else 1)) ^ k) =
      (m.prod fun i k => x i ^ k) * v ^ sumInProof_6 T m := by
    simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, sumInProof_6, Finsupp.sum]
    congr 1
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp
  rw [hprodImpl]
  have hD' : x n ^ D * v ^ sumInProof_6 T m = x n ^ (D - sumInProof_6 T m) := by
    conv_lhs => rw [← Nat.sub_add_cancel hpd, pow_add]
    rw [mul_assoc, ← mul_pow, hvImpl, one_pow, mul_one]
  rw [← hD']
  ring

end mulInverseCancel

section BGtPrimePrimeSetoidData

variable {𝒞 : Cone} {d₀ d' : ℕ} {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem inlInr_125 :
    (¬ inlInr_7 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true (den false)) ∧
    (¬ inlInr_7 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true (den true)) ∧
    (¬ inlInr_7 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true inrInl_3) ∧
    (¬ inlInr_7 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false (den false)) ∧
    (¬ inlInr_7 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false (den true)) ∧
    (¬ inlInr_7 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false inrInl_3) ∧
    (¬ inrInl_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') (den false)) ∧
    (¬ inrInl_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') (den true)) ∧
    (¬ inrInl_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') inrInl_3) := by
  simp [inlInr_7, inrInl_4, den, inrInl_3]

theorem inlInrInrInl (t : depthInProof 𝒞 d₀ d') :
    (inlInr_7 true t → ¬ inlInr_7 false t) ∧ (inlInr_7 true t → ¬ inrInl_4 t) ∧
    (inlInr_7 false t → ¬ inrInl_4 t) := by
  rcases t with ⟨c, _ | _⟩ | ((_ | _) | _) <;> simp [inlInr_7, inrInl_4]

theorem inrInlEqWittVector (x : Pt p (depthInProof 𝒞 d₀ d') S) (t : depthInProof 𝒞 d₀ d') :
    ((if inrInl_4 t then
        (if inlInr_7 false t then
          (if inlInr_7 true t then x t * Ring.inverse (x (den true)) else x t) *
            Ring.inverse (x (den false))
          else (if inlInr_7 true t then x t * Ring.inverse (x (den true)) else x t)) *
            Ring.inverse (x inrInl_3)
      else
        (if inlInr_7 false t then
          (if inlInr_7 true t then x t * Ring.inverse (x (den true)) else x t) *
            Ring.inverse (x (den false))
          else (if inlInr_7 true t then x t * Ring.inverse (x (den true)) else x t))) =
      wittVector_21 x t) ∧
    ((if inlInr_7 true t then
        (if inlInr_7 false t then
          (if inrInl_4 t then x t * Ring.inverse (x inrInl_3) else x t) *
            Ring.inverse (x (den false))
          else (if inrInl_4 t then x t * Ring.inverse (x inrInl_3) else x t)) *
            Ring.inverse (x (den true))
      else
        (if inlInr_7 false t then
          (if inrInl_4 t then x t * Ring.inverse (x inrInl_3) else x t) *
            Ring.inverse (x (den false))
          else (if inrInl_4 t then x t * Ring.inverse (x inrInl_3) else x t))) =
      wittVector_21 x t) := by
  obtain ⟨h12, h13, h23⟩ := inlInrInrInl t
  unfold wittVector_21
  by_cases h1 : inlInr_7 true t
  · simp [h1, h12 h1, h13 h1]
  · by_cases h2 : inlInr_7 false t
    · simp [h1, h2, h23 h2]
    · by_cases h3 : inrInl_4 t <;> simp [h1, h2, h3]

theorem aevalIdentity_884 (x : Pt p (depthInProof 𝒞 d₀ d') S) (E : mvPolynomialInProof_47 𝒞 d₀ d') :
    mvPolynomialWittVector_5 x E = aeval (wittVector_21 x) E := by
  simp [mvPolynomialWittVector_5, aeval_def, algebraMap_int_eq]

theorem aevalEqWittVector (x : Pt p (depthInProof 𝒞 d₀ d') S) (h₁ : IsUnit (x (den true)))
    (h₂ : IsUnit (x (den false))) (h₃ : IsUnit (x inrInl_3)) (E : mvPolynomialInProof_47 𝒞 d₀ d') :
    ∃ u : WittVector p S, IsUnit u ∧ aeval x (mvPolynomialInProof_59 E) = u * mvPolynomialWittVector_5 x E := by
  obtain ⟨k1Impl, -, k3, -, -, k6, -, -, -⟩ := inlInr_125 (𝒞 := 𝒞) (d₀ := d₀) (d' := d')
  have hI : ∀ {T : depthInProof 𝒞 d₀ d' → Prop} [DecidablePred T] (n : depthInProof 𝒞 d₀ d')
      (F : mvPolynomialInProof_47 𝒞 d₀ d'), mvPolynomialInProof_109 T n F = mvPolynomialInProof_294 T n (F.support.sup (sumInProof_6 T)) F :=
    fun _ _ => rfl
  unfold mvPolynomialInProof_59
  rw [hI, aevalIdentity_829 _ _ _ h₁ _ _ (fun m hm => Finset.le_sup hm), hI,
    aevalIdentity_829 _ _ _ (by simpa [k1Impl] using h₂) _ _ (fun m hm => Finset.le_sup hm), hI,
    aevalIdentity_829 _ _ _ (by simpa [k3, k6] using h₃) _ _ (fun m hm => Finset.le_sup hm)]
  simp only [k1Impl, k3, k6, ↓reduceIte]
  rw [← mul_assoc, ← mul_assoc, aevalIdentity_884]
  refine ⟨_, ((h₁.pow _).mul (h₂.pow _)).mul (h₃.pow _), congrArg (fun w => _ * w)
    (congrArg (fun f => aeval f E) (funext fun t => ?_))⟩
  simpa [k1Impl, k3, k6] using (inrInlEqWittVector x t).1

theorem isUnitEqAeval (x : Pt p (depthInProof 𝒞 d₀ d') S) (h₁ : IsUnit (x (den true)))
    (h₂ : IsUnit (x (den false))) (h₃ : IsUnit (x inrInl_3)) (E E' : mvPolynomialInProof_47 𝒞 d₀ d') :
    ∃ u : WittVector p S, IsUnit u ∧ aeval x (mvPolynomialInProof_337 E E') = u * mvPolynomialWittVector_5 x E ∧
      aeval x (mvPolynomialInProof_337 E' E) = u * mvPolynomialWittVector_5 x E' := by
  obtain ⟨-, -, -, -, k5, -, frameInProof_6, frameInProof_7, -⟩ := inlInr_125 (𝒞 := 𝒞) (d₀ := d₀) (d' := d')
  have key : ∀ (F F' : mvPolynomialInProof_47 𝒞 d₀ d'), aeval x (mvPolynomialInProof_337 F F') =
      x inrInl_3 ^ max (supportSup_5 inrInl_4 F) (supportSup_5 inrInl_4 F') *
      (x (den false) ^ max (supportSup_5 (inlInr_7 false) F)
          (supportSup_5 (inlInr_7 false) F') *
        (x (den true) ^ max (supportSup_5 (inlInr_7 true) F)
          (supportSup_5 (inlInr_7 true) F') * mvPolynomialWittVector_5 x F)) := by
    intro F F'
    unfold mvPolynomialInProof_337
    have h1 : ∀ m ∈ F.support, sumInProof_6 (inlInr_7 true) m ≤
        max (supportSup_5 (inlInr_7 true) F) (supportSup_5 (inlInr_7 true) F') :=
      fun m hm => le_max_of_le_left (Finset.le_sup hm)
    have h2 : ∀ m ∈ (mvPolynomialInProof_294 (inlInr_7 true) (den true)
        (max (supportSup_5 (inlInr_7 true) F) (supportSup_5 (inlInr_7 true) F'))
          F).support, sumInProof_6 (inlInr_7 false) m ≤
        max (supportSup_5 (inlInr_7 false) F)
          (supportSup_5 (inlInr_7 false) F') := by
      intro m hm
      obtain ⟨m₀, hm₀, he⟩ := sumIdentity_496 _ _ k5 _ _ hm
      rw [he]
      exact le_max_of_le_left (Finset.le_sup hm₀)
    have h3 : ∀ m ∈ (mvPolynomialInProof_294 (inlInr_7 false) (den false)
        (max (supportSup_5 (inlInr_7 false) F) (supportSup_5 (inlInr_7 false) F'))
        (mvPolynomialInProof_294 (inlInr_7 true) (den true)
          (max (supportSup_5 (inlInr_7 true) F) (supportSup_5 (inlInr_7 true) F'))
            F)).support, sumInProof_6 inrInl_4 m ≤
        max (supportSup_5 inrInl_4 F) (supportSup_5 inrInl_4 F') := by
      intro m hm
      obtain ⟨m₁, hm₁, he⟩ := sumIdentity_496 _ _ frameInProof_6 _ _ hm
      obtain ⟨m₀, hm₀, heImpl⟩ := sumIdentity_496 _ _ frameInProof_7 _ _ hm₁
      rw [he, heImpl]
      exact le_max_of_le_left (Finset.le_sup hm₀)
    rw [aevalIdentity_829 _ _ _ h₃ _ _ h3, aevalIdentity_829 _ _ _ (by simpa [frameInProof_6] using h₂) _ _ h2,
      aevalIdentity_829 _ _ _ (by simpa [frameInProof_7, k5] using h₁) _ _ h1, aevalIdentity_884]
    simp only [k5, frameInProof_6, frameInProof_7, ↓reduceIte]
    exact congrArg (fun w => _ * (_ * (_ * w)))
      (congrArg (fun f => aeval f F) (funext fun t => by
        simpa [k5, frameInProof_6, frameInProof_7] using (inrInlEqWittVector x t).2))
  refine ⟨x inrInl_3 ^ max (supportSup_5 inrInl_4 E) (supportSup_5 inrInl_4 E') *
      (x (den false) ^ max (supportSup_5 (inlInr_7 false) E)
        (supportSup_5 (inlInr_7 false) E') *
      x (den true) ^ max (supportSup_5 (inlInr_7 true) E)
        (supportSup_5 (inlInr_7 true) E')),
    (h₃.pow _).mul ((h₂.pow _).mul (h₁.pow _)), ?_, ?_⟩
  · rw [key]; ring
  · rw [key, max_comm (supportSup_5 inrInl_4 E'),
      max_comm (supportSup_5 (inlInr_7 false) E'),
      max_comm (supportSup_5 (inlInr_7 true) E')]
    ring

theorem monicPolynomial (c : Bool) : (polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic := by
  unfold polynomialMvPolynomial_9
  exact Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

def polynomialMvPolynomial_30 (x : Pt p (depthInProof 𝒞 d₀ d') S) (ρ : WittVector p S) :
    Polynomial (mvPolynomialInProof_47 𝒞 d₀ d') →+* WittVector p S :=
  (Polynomial.evalRingHom ρ).comp (Polynomial.mapRingHom (mvPolynomialWittVector_5 x))

theorem valueEqZero_337 (x : Pt p (depthInProof 𝒞 d₀ d') S) (c : Bool)
    (h : Polynomial (mvPolynomialInProof_47 𝒞 d₀ d')) (ρ : WittVector p S)
    (hh : ∀ k, mvPolynomialWittVector_5 x (mvPolynomialInProof_132 c h k) = 0)
    (hρ : ((polynomialMvPolynomial_9 c).map (mvPolynomialWittVector_5 x)).eval ρ = 0) : polynomialMvPolynomial_30 x ρ h = 0 := by
  have hm := monicPolynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c
  have hdegImpl : (polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).degree = d' := by
    unfold polynomialMvPolynomial_9
    rw [Polynomial.degree_add_eq_left_of_degree_lt, Polynomial.degree_X_pow]
    rw [Polynomial.degree_X_pow]
    exact Polynomial.degree_sum_fin_lt _
  have hzeroImpl : (h %ₘ polynomialMvPolynomial_9 c).map (mvPolynomialWittVector_5 x) = 0 := by
    refine Polynomial.ext fun i => ?_
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    by_cases hi : i < d'
    · exact hh ⟨i, hi⟩
    · rw [Polynomial.coeff_eq_zero_of_degree_lt, map_zero]
      calc _ < _ := Polynomial.degree_modByMonic_lt h hm
        _ = d' := hdegImpl
        _ ≤ i := by exact_mod_cast not_lt.1 hi
  have hsplit := Polynomial.modByMonic_add_div h (polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c)
  simp only [polynomialMvPolynomial_30, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.coe_evalRingHom]
  rw [← hsplit, Polynomial.map_add, Polynomial.map_mul, hzeroImpl, Polynomial.eval_add,
    Polynomial.eval_mul, hρ]
  simp

end BGtPrimePrimeSetoidData

section Sections

variable {𝒞 : Cone} {p : ℕ} [Fact p.Prime] {g e b : ℕ} {P : 𝒞.Φ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) 𝒞.depth}

theorem aevalIdentity_637 {A : Type*} [CommRing A] (μ : A) (y : 𝒞.θ ⊕ 𝒞.η → A) (f : 𝒞.Φ) :
    aeval (fun l => μ ^ 𝒞.expBound l * y l) (𝒞.W f) = μ ^ 𝒞.k₁ * aeval y (𝒞.W f) :=
  aevalIdentity_454 (𝒞.hIsWeightedHomogeneousGt f) μ y

theorem subfieldIdentity_45 (hP : 𝒞.IsWeightedHomogeneousExpBound p g e b P) (f : 𝒞.Φ) {S : Type}
    [CommRing S] [CharP S p] [Algebra (ResidueGeometry.PrimeFieldClosure p) S] (u : S) (z : Pt p (𝒞.θ ⊕ 𝒞.η) S) :
    ev (ResidueGeometry.PrimeFieldClosure p) 𝒞.depth (fun l => WittVector.teichmuller p u ^ 𝒞.expBound l * z l) (P f) =
      u ^ (p * e + b) * ev (ResidueGeometry.PrimeFieldClosure p) 𝒞.depth z (P f) := by
  have hcoeff : ∀ v : ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.elimInr 𝒞.depth,
      (WittVector.teichmuller p u ^ 𝒞.expBound v.1.1 * z v.1.1).coeff v.1.2 =
        u ^ (𝒞.expBound v.1.1 * p ^ v.1.2) * (z v.1.1).coeff v.1.2 := by
    rintro ⟨⟨l, j⟩, hj⟩
    have hj2 : j < 2 := lt_of_lt_of_le hj (by rcases l with l | l <;> simp [Cone.depth])
    simp only
    interval_cases j
    · rw [WittVector.mul_coeff_zero, ← map_pow, WittVector.teichmuller_coeff_zero]
      simp
    · rw [← map_pow, wittVectorEqCoeff_44, ← pow_mul]
      simp
  have h := aevalIdentity_454 (hP.1 f).1 u
    (fun v : ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.elimInr 𝒞.depth => (z v.1.1).coeff v.1.2)
  rwa [← funext hcoeff] at h

theorem subfieldEqCoeff_4 (hP : 𝒞.IsWeightedHomogeneousExpBound p g e b P) (f : 𝒞.Φ) {S : Type} [Field S]
    [CharP S p] [Algebra (ResidueGeometry.PrimeFieldClosure p) S] (y : Pt p (𝒞.θ ⊕ 𝒞.η) S) (hy : 𝒞.IsPointInProof y)
    (μ : WittVector p S) (hμ : μ.coeff 0 ≠ 0) :
    ev (ResidueGeometry.PrimeFieldClosure p) 𝒞.depth (fun l => μ ^ 𝒞.expBound l * y l) (P f) =
      μ.coeff 0 ^ (p * e + b) * ev (ResidueGeometry.PrimeFieldClosure p) 𝒞.depth y (P f) := by
  have ht : (μ * WittVector.teichmuller p (μ.coeff 0)⁻¹).coeff 0 = 1 := by
    rw [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero, mul_inv_cancel₀ hμ]
  have hμt : μ = WittVector.teichmuller p (μ.coeff 0) *
      (μ * WittVector.teichmuller p (μ.coeff 0)⁻¹) := by
    rw [mul_left_comm, ← map_mul, mul_inv_cancel₀ hμ, map_one, mul_one]
  have hptImpl : (fun l => μ ^ 𝒞.expBound l * y l) = fun l =>
      WittVector.teichmuller p (μ.coeff 0) ^ 𝒞.expBound l *
        ((μ * WittVector.teichmuller p (μ.coeff 0)⁻¹) ^ 𝒞.expBound l * y l) := by
    funext l
    conv_lhs => rw [hμt]
    rw [mul_pow, mul_assoc]
  rw [hptImpl, subfieldIdentity_45 hP f, (hP.2 S y hy).2 f _ ht]

theorem coeffIdentity_110 (hP : 𝒞.IsWeightedHomogeneousExpBound p g e b P) {S : Type} [Field S]
    [CharP S p] [Algebra (ResidueGeometry.PrimeFieldClosure p) S] (y : Pt p (𝒞.θ ⊕ 𝒞.η) S) (hy : 𝒞.IsPointInProof y)
    (μ : WittVector p S) (hμ : μ.coeff 0 ≠ 0) (A A' : 𝒞.Φ → WittVector p S)
    (G G' : WittVector p S) (hG : G.coeff 0 ≠ 0)
    (hA : ∑ f, A f * aeval y (𝒞.W f) ^ g = G ^ g)
    (hA' : ∑ f, A' f * aeval (fun l => μ ^ 𝒞.expBound l * y l) (𝒞.W f) ^ g = G' ^ g) :
    (∑ f, (A' f).coeff 0 ^ p * ev (ResidueGeometry.PrimeFieldClosure p) 𝒞.depth (fun l => μ ^ 𝒞.expBound l * y l) (P f)) *
        G.coeff 0 ^ (p * g) * μ.coeff 0 ^ (p * g * 𝒞.k₁) =
      (∑ f, (A f).coeff 0 ^ p * ev (ResidueGeometry.PrimeFieldClosure p) 𝒞.depth y (P f)) * G'.coeff 0 ^ (p * g) *
        μ.coeff 0 ^ (p * e + b) := by
  classical
  have hT : ∀ f f', (aeval y (𝒞.W f')).coeff 0 ^ (p * g) * ev (ResidueGeometry.PrimeFieldClosure p) 𝒞.depth y (P f) =
      (aeval y (𝒞.W f)).coeff 0 ^ (p * g) * ev (ResidueGeometry.PrimeFieldClosure p) 𝒞.depth y (P f') :=
    (hP.2 S y hy).1
  have hE : ∀ f, ev (ResidueGeometry.PrimeFieldClosure p) 𝒞.depth (fun l => μ ^ 𝒞.expBound l * y l) (P f) =
      μ.coeff 0 ^ (p * e + b) * ev (ResidueGeometry.PrimeFieldClosure p) 𝒞.depth y (P f) :=
    fun f => subfieldEqCoeff_4 hP f y hy μ hμ
  have h0 : ∑ f, (A f).coeff 0 * (aeval y (𝒞.W f)).coeff 0 ^ g = G.coeff 0 ^ g := by
    have := congrArg WittVector.constantCoeff hA
    simpa only [map_sum, map_mul, map_pow, WittVector.constantCoeff_apply] using this
  have h0Impl : ∑ f, (A' f).coeff 0 * (μ.coeff 0 ^ 𝒞.k₁ * (aeval y (𝒞.W f)).coeff 0) ^ g =
      G'.coeff 0 ^ g := by
    have := congrArg WittVector.constantCoeff hA'
    simp only [aevalIdentity_637] at this
    simpa only [map_sum, map_mul, map_pow, WittVector.constantCoeff_apply] using this
  have hp0 : ∑ f, (A f).coeff 0 ^ p * (aeval y (𝒞.W f)).coeff 0 ^ (p * g) =
      G.coeff 0 ^ (p * g) := by
    calc ∑ f, (A f).coeff 0 ^ p * (aeval y (𝒞.W f)).coeff 0 ^ (p * g)
        = ∑ f, ((A f).coeff 0 * (aeval y (𝒞.W f)).coeff 0 ^ g) ^ p :=
          Finset.sum_congr rfl fun f _ => by ring
      _ = (∑ f, (A f).coeff 0 * (aeval y (𝒞.W f)).coeff 0 ^ g) ^ p := (sum_pow_char _ _ _).symm
      _ = G.coeff 0 ^ (p * g) := by rw [h0, ← pow_mul']
  have hConstantCoeffEqZero_3 : μ.coeff 0 ^ (p * g * 𝒞.k₁) *
      ∑ f, (A' f).coeff 0 ^ p * (aeval y (𝒞.W f)).coeff 0 ^ (p * g) = G'.coeff 0 ^ (p * g) := by
    calc μ.coeff 0 ^ (p * g * 𝒞.k₁) *
          ∑ f, (A' f).coeff 0 ^ p * (aeval y (𝒞.W f)).coeff 0 ^ (p * g)
        = ∑ f, ((A' f).coeff 0 * (μ.coeff 0 ^ 𝒞.k₁ * (aeval y (𝒞.W f)).coeff 0) ^ g) ^ p := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ => by ring
      _ = (∑ f, (A' f).coeff 0 * (μ.coeff 0 ^ 𝒞.k₁ * (aeval y (𝒞.W f)).coeff 0) ^ g) ^ p :=
          (sum_pow_char _ _ _).symm
      _ = G'.coeff 0 ^ (p * g) := by rw [h0Impl, ← pow_mul']
  obtain ⟨f₀, -, hf₀⟩ : ∃ f₀ ∈ (Finset.univ : Finset 𝒞.Φ),
      (aeval y (𝒞.W f₀)).coeff 0 ^ (p * g) ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_and, ne_eq, not_not] at hcon
    apply pow_ne_zero (p * g) hG
    rw [← hp0]
    exact Finset.sum_eq_zero fun f hf => by rw [hcon f hf, mul_zero]
  have key1Impl : (aeval y (𝒞.W f₀)).coeff 0 ^ (p * g) *
      ∑ f, (A f).coeff 0 ^ p * ev (ResidueGeometry.PrimeFieldClosure p) 𝒞.depth y (P f) =
      G.coeff 0 ^ (p * g) * ev (ResidueGeometry.PrimeFieldClosure p) 𝒞.depth y (P f₀) := by
    rw [← hp0, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by linear_combination (A f).coeff 0 ^ p * hT f f₀
  have key2Impl : (aeval y (𝒞.W f₀)).coeff 0 ^ (p * g) *
      (∑ f, (A' f).coeff 0 ^ p * (μ.coeff 0 ^ (p * e + b) *
        ev (ResidueGeometry.PrimeFieldClosure p) 𝒞.depth y (P f))) * μ.coeff 0 ^ (p * g * 𝒞.k₁) =
      μ.coeff 0 ^ (p * e + b) * G'.coeff 0 ^ (p * g) * ev (ResidueGeometry.PrimeFieldClosure p) 𝒞.depth y (P f₀) := by
    rw [← hConstantCoeffEqZero_3]
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by
      linear_combination (A' f).coeff 0 ^ p * μ.coeff 0 ^ (p * e + b) *
        μ.coeff 0 ^ (p * g * 𝒞.k₁) * hT f f₀
  apply mul_left_cancel₀ hf₀
  simp only [hE]
  linear_combination G.coeff 0 ^ (p * g) * key2Impl -
    G'.coeff 0 ^ (p * g) * μ.coeff 0 ^ (p * e + b) * key1Impl

end Sections

end Arithmetic.AbelianHeights.CoeffTruncateFunNthMulCoeffTheory
