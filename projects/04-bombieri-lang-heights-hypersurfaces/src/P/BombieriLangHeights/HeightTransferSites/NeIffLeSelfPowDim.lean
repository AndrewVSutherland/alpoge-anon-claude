import P.BombieriLangHeights.HeightTransferSites.LiftCondition

noncomputable section

namespace Arithmetic.Brody

open MvPolynomial NumberField Module Height V V.EffectiveForm HeightTransfer Hyperbolic MilnorWood.Cone MilnorWood.TupleHeightInequality

namespace neIffLeSelfPow

def expLeY {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem addBound_173 {σ : Type} (p q : MvPolynomial σ ℤ) : expLeY (p + q) ≤ expLeY p + expLeY q := by
  classical
  unfold expLeY
  calc ∑ d ∈ (p + q).support, ((p + q).coeff d).natAbs
      ≤ ∑ d ∈ p.support ∪ q.support, ((p + q).coeff d).natAbs :=
        Finset.sum_le_sum_of_subset support_add
    _ ≤ ∑ d ∈ p.support ∪ q.support, ((p.coeff d).natAbs + (q.coeff d).natAbs) := by
        gcongr with d; simpa using Int.natAbs_add_le (p.coeff d) (q.coeff d)
    _ = _ := by
        rw [Finset.sum_add_distrib]
        congr 1
        · symm; refine Finset.sum_subset Finset.subset_union_left ?_
          intro d _ hd; simp [notMem_support_iff.mp hd]
        · symm; refine Finset.sum_subset Finset.subset_union_right ?_
          intro d _ hd; simp [notMem_support_iff.mp hd]

theorem monomialLeNatAbs {σ : Type} (d : σ →₀ ℕ) (a : ℤ) : expLeY (monomial d a) ≤ a.natAbs := by
  classical
  unfold expLeY
  rw [support_monomial]
  split_ifs with h <;> simp [h]

theorem monomialLeNatAbs_2 {σ α : Type} (s : Finset α) (f : α → σ →₀ ℕ) (a : α → ℤ) :
    expLeY (∑ x ∈ s, monomial (f x) (a x)) ≤ ∑ x ∈ s, (a x).natAbs := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [expLeY]
  · intro x s hx ih
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (addBound_173 _ _).trans (Nat.add_le_add (monomialLeNatAbs _ _) ih)

theorem renameBound_2 {σ τ : Type} (f : σ → τ) (P : MvPolynomial σ ℤ) : expLeY (rename f P) ≤ expLeY P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  simp only [rename_monomial]
  exact monomialLeNatAbs_2 _ _ _

def dim (M g : ℕ) : ℕ := (M + 1) * (g + 2) - 1

theorem dimEqAdd (M g : ℕ) : dim M g + 1 = (M + 1) * (g + 2) := by
  unfold dim
  have : 0 < (M + 1) * (g + 2) := by positivity
  omega

def comapDistinct (M g : ℕ) (b : Fin (M + 1)) : Fin (M + 1) × Fin (g + 2) ≃ Fin (dim M g + 1) :=
  (Equiv.swap (b, 0) (0, 0)).trans (finProdFinEquiv.trans (finCongr (dimEqAdd M g).symm))

theorem comapDistinctEqZero_2 (M g : ℕ) (b : Fin (M + 1)) : comapDistinct M g b (b, 0) = 0 := by
  ext; simp [comapDistinct]

def mono (M g : ℕ) (b c : Fin (M + 1)) (m : Option (Fin (M + 1)) →₀ ℕ) : Fin (dim M g + 1) →₀ ℕ :=
  Finsupp.single (comapDistinct M g b (c, ⟨min (m none) (g + 1), by omega⟩)) 1 +
    ∑ i, Finsupp.single (comapDistinct M g b (i, 0)) (m (some i))

def algebraicIndependentEqZero (M g : ℕ) (b c : Fin (M + 1)) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) :
    MvPolynomial (Fin (dim M g + 1)) ℤ :=
  ∑ m ∈ P.support, monomial (mono M g b c m) (P.coeff m)

theorem someApplyLe (M g : ℕ) (b c : Fin (M + 1)) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) :
    expLeY (algebraicIndependentEqZero M g b c P) ≤ expLeY P :=
  monomialLeNatAbs_2 _ _ _

theorem sumLeTotalDegree_3 {M : ℕ} (P : MvPolynomial (Option (Fin (M + 1))) ℤ) {m} (hm : m ∈ P.support) :
    m none + ∑ i, m (some i) ≤ P.totalDegree := by
  refine le_trans (le_of_eq ?_) (le_totalDegree hm)
  rw [Finsupp.sum_option_index _ _ (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp [Finsupp.some_apply]

theorem monoEqSum (M g : ℕ) (b c : Fin (M + 1)) (m : Option (Fin (M + 1)) →₀ ℕ) :
    (mono M g b c m).degree = 1 + ∑ i, m (some i) := by
  simp [mono, map_sum]

theorem totalDegreeBound_35 (M g : ℕ) (b c : Fin (M + 1)) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) :
    (algebraicIndependentEqZero M g b c P).totalDegree ≤ P.totalDegree + 1 := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  refine (totalDegree_monomial_le _ _).trans ?_
  have h1 := sumLeTotalDegree_3 P hm
  have h2 : ((mono M g b c m).sum fun _ => id) = (mono M g b c m).degree := rfl
  rw [h2, monoEqSum]
  omega

theorem isHomogeneousInProof_50 (M g : ℕ) (b c : Fin (M + 1)) (P : MvPolynomial (Option (Fin (M + 1))) ℤ)
    {e : ℕ} (hP : P.IsWeightedHomogeneous (fun o => o.elim 0 fun _ => 1) e) :
    (algebraicIndependentEqZero M g b c P).IsHomogeneous (e + 1) := by
  refine IsHomogeneous.sum _ _ _ fun m hm => isHomogeneous_monomial _ ?_
  rw [monoEqSum]
  have := hP (mem_support_iff.mp hm)
  rw [Finsupp.weight_apply, Finsupp.sum_option_index_smul,
    Finsupp.sum_fintype _ _ (fun _ => by simp)] at this
  simp [Finsupp.some_apply] at this
  omega

theorem aevalEqValue_3 {R : Type} [CommRing R] (M g : ℕ) (b c : Fin (M + 1))
    (P : MvPolynomial (Option (Fin (M + 1))) ℤ) (hP : P.totalDegree ≤ g + 1)
    (z : Fin (dim M g + 1) → R) (t : R) (w : Fin (M + 1) → R)
    (hz : ∀ i l, z (comapDistinct M g b (i, l)) = t ^ (l : ℕ) * w i) :
    aeval z (algebraicIndependentEqZero M g b c P) = w c * value t w P := by
  classical
  rw [algebraicIndependentEqZero, map_sum, value]
  conv_rhs => rw [P.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hl : m none ≤ g + 1 := by have := sumLeTotalDegree_3 P hm; omega
  have hL : ((mono M g b c m).prod fun k n => z k ^ n) =
      t ^ m none * w c * ∏ i, w i ^ m (some i) := by
    rw [mono, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      ← Finsupp.prod_finsetSum_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    simp [Finsupp.prod_single_index, hz, min_eq_left hl]
    try ring
  have hR : (m.prod fun o n => (o.elim t w) ^ n) = t ^ m none * ∏ i, w i ^ m (some i) := by
    rw [Finsupp.prod_option_index _ _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [Finsupp.some_apply]
  rw [aeval_monomial, aeval_monomial, hL, hR]
  ring

theorem subLeAdd_16 {σ : Type} (p q : MvPolynomial σ ℤ) : expLeY (p - q) ≤ expLeY p + expLeY q := by
  rw [sub_eq_add_neg]
  refine (addBound_173 _ _).trans (le_of_eq ?_)
  simp [expLeY, support_neg]

theorem mvPolynomialLeOne_30 {σ : Type} (a c : σ) (k l : ℕ) :
    expLeY (X a ^ k * X c ^ l : MvPolynomial σ ℤ) ≤ 1 := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial]
  simpa using monomialLeNatAbs (Finsupp.single a k + Finsupp.single c l) (1 * 1)

def lift {F : Type} [Field F] (M g : ℕ) (b : Fin (M + 1)) (θ : F) (y : Fin (M + 1) → F) :
    Fin (dim M g + 1) → F :=
  fun k => θ ^ ((comapDistinct M g b).symm k).2.val * ((y b)⁻¹ • y) ((comapDistinct M g b).symm k).1

theorem liftEqPow {F : Type} [Field F] (M g : ℕ) (b : Fin (M + 1)) (θ : F) (y : Fin (M + 1) → F)
    (i l) :
    lift M g b θ y (comapDistinct M g b (i, l)) = θ ^ (l : ℕ) * ((y b)⁻¹ • y) i := by
  simp [lift]

theorem logHeightBound_56 {F : Type} [Field F] [NumberField F] (M g : ℕ) (b : Fin (M + 1)) (θ : F)
    (y : Fin (M + 1) → F) (hb : y b ≠ 0) : logHeight y ≤ logHeight (lift M g b θ y) := by
  have h1 : ((y b)⁻¹ • y) = lift M g b θ y ∘ fun i => comapDistinct M g b (i, 0) := by
    funext i; simp [liftEqPow]
  calc logHeight y = logHeight ((y b)⁻¹ • y) :=
        (logHeight_smul_eq_logHeight _ (inv_ne_zero hb)).symm
    _ = logHeight (lift M g b θ y ∘ fun i => comapDistinct M g b (i, 0)) := by rw [h1]
    _ ≤ _ := logHeight_comp_le _ _

theorem valueIdentity_3 {R : Type} [CommRing R] {M : ℕ} (P : MvPolynomial (Option (Fin (M + 1))) ℤ)
    {e : ℕ} (hP : P.IsWeightedHomogeneous (fun o => o.elim 0 fun _ => 1) e) (t c : R)
    (w : Fin (M + 1) → R) :
    value t (c • w) P = c ^ e * value t w P := by
  classical
  simp only [value]
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw := hP (mem_support_iff.mp hm)
  rw [Finsupp.weight_apply, Finsupp.sum_option_index_smul,
    Finsupp.sum_fintype _ _ (fun _ => by simp)] at hw
  simp [Finsupp.some_apply] at hw
  rw [aeval_monomial, aeval_monomial,
    Finsupp.prod_option_index _ _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_option_index _ _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [Option.elim, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finsupp.some_apply, ← hw]
  ring

def rel (M g : ℕ) (b i : Fin (M + 1)) (l : Fin (g + 2)) : MvPolynomial (Fin (dim M g + 1)) ℤ :=
  X (comapDistinct M g b (i, l)) ^ 1 * X (comapDistinct M g b (b, 0)) ^ (l : ℕ) -
    X (comapDistinct M g b (b, 1)) ^ (l : ℕ) * X (comapDistinct M g b (i, 0)) ^ 1

theorem boundedDegreeRel (M g : ℕ) (b i : Fin (M + 1)) (l : Fin (g + 2)) :
    Bounded (g + 2) (rel M g b i l) := by
  have hl := l.isLt
  constructor
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_) <;>
      refine (totalDegree_mul _ _).trans ?_ <;> simp only [totalDegree_X_pow] <;> omega
  · refine (subLeAdd_16 _ _).trans ?_
    have h1 := mvPolynomialLeOne_30 (comapDistinct M g b (i, l)) (comapDistinct M g b (b, 0)) 1 l
    have h2 := mvPolynomialLeOne_30 (comapDistinct M g b (b, 1)) (comapDistinct M g b (i, 0)) l 1
    have h3 : 2 ≤ 2 ^ (g + 2) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (g + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact le_trans (by unfold expLeY at h1 h2 ⊢; omega) h3

theorem sqrtLeExp (G G' : ℕ → ℕ) (h : Lift G G') (g d : ℕ) (hd : 1 ≤ d) :
    G ((g + 2) ^ (g + 3) + d) ≤ G' (g + d) := by
  obtain ⟨⟨hmono, hgood⟩, hitImpl⟩ := h
  have hidImpl : ∀ x, x ≤ G x := fun x =>
    le_trans (le_trans (by omega) (Nat.le_self_pow (by omega) (x + 2))) (hgood x)
  have h1 : (g + 2) ^ (g + 3) + d ≤ G (g + d) := by
    refine le_trans ?_ (hgood (g + d))
    have e1 : (g + 2) ^ (g + 3) + d ^ (g + 3) ≤ (g + 2 + d) ^ (g + 3) :=
      pow_add_pow_le (by positivity) (by positivity) (by omega)
    have e2 : d ≤ d ^ (g + 3) := Nat.le_self_pow (by omega) d
    have e3Impl : (g + 2 + d) ^ (g + 3) ≤ (g + d + 2) ^ (g + d + 2) := by
      rw [show g + 2 + d = g + d + 2 by omega]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hmonImpl := hmono.monotone_iterate_of_le_map (hidImpl (g + d))
  calc G ((g + 2) ^ (g + 3) + d) ≤ G (G (g + d)) := hmono h1
    _ = G^[2] (g + d) := rfl
    _ ≤ G^[99] (g + d) := hmonImpl (by norm_num)
    _ ≤ G' (g + d) := hitImpl _

theorem aevalEqValue_4 {F : Type} [Field F] (M g : ℕ) (b c : Fin (M + 1)) (θ : F)
    (y : Fin (M + 1) → F)
    (P : MvPolynomial (Option (Fin (M + 1))) ℤ) {e : ℕ} (hP : IsForm g e P) :
    aeval (lift M g b θ y) (algebraicIndependentEqZero M g b c P) = (y b)⁻¹ * y c * ((y b)⁻¹ ^ e * value θ y P) := by
  rw [aevalEqValue_3 M g b c P (by have := hP.2.1; omega) _ θ ((y b)⁻¹ • y)
    (fun i l => liftEqPow M g b θ y i l), valueIdentity_3 P hP.1]
  simp

theorem sumBound_102 {α : Type} (P Q : α → Prop) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a)
    (hQ : {a | Q a}.Finite) (h : ∀ a, P a → Q a) :
    ∑ᶠ (a) (_ : P a), f a ≤ ∑ᶠ (a) (_ : Q a), f a := by
  have hP : {a | P a}.Finite := hQ.subset (fun a ha => h a ha)
  have e1 := finsum_mem_eq_finite_toFinset_sum f hP
  have e2 := finsum_mem_eq_finite_toFinset_sum f hQ
  simp only [Set.mem_ofPred_eq] at e1 e2
  rw [e1, e2]
  exact Finset.sum_le_sum_of_subset_of_nonneg (by intro a; simpa using h a) (fun a _ _ => hf a)

theorem finsuppLeCard {F : Type} [Field F] [NumberField F] {M r : ℕ} (g : ℕ) (θ : 𝓞 F)
    (B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ) (e : Fin r → ℕ)
    (hB : ∀ j, IsForm g (e j) (B j)) (y : Fin (M + 1) → F) (b : Fin (M + 1)) (hb : y b ≠ 0)
    (hj : ∃ j, value (θ : F) y (B j) ≠ 0) :
    count (fun j : Fin (r * (M + 1)) =>
        algebraicIndependentEqZero M g b (finProdFinEquiv.symm j).2 (B (finProdFinEquiv.symm j).1))
      (fun j => e (finProdFinEquiv.symm j).1 + 1) (lift M g b (θ : F) y) ≤
        boundary (θ : F) B e y := by
  classical
  obtain ⟨j0Impl, hj0⟩ := hj
  unfold count boundary
  refine sumBound_102 _ _ _ (fun v => Real.log_natCast_nonneg _) ?_ ?_
  · refine ((IsDedekindDomain.HeightOneSpectrum.Support.finite (𝓞 F)
      (value (θ : F) y (B j0Impl))⁻¹).union (Set.finite_iUnion fun b' =>
        IsDedekindDomain.HeightOneSpectrum.Support.finite (𝓞 F) (y b'))).subset ?_
    intro v hvImpl
    obtain ⟨b', hb'⟩ := hvImpl j0Impl
    by_contra hc
    simp only [Set.mem_union, Set.mem_iUnion, IsDedekindDomain.HeightOneSpectrum.Support,
      Set.mem_ofPred_eq, not_or, not_exists, not_lt] at hc
    have h1 : 1 ≤ v.valuation F (value (θ : F) y (B j0Impl)) := by
      by_contra h; push Not at h
      have := ((v.valuation F).one_lt_val_iff (inv_ne_zero hj0)).mpr (by rwa [inv_inv])
      exact absurd hc.1 (not_le.mpr this)
    have h2 : v.valuation F (y b') ^ e j0Impl ≤ 1 := pow_le_one' (hc.2 b') _
    exact absurd (lt_of_lt_of_le hb' h2) (not_lt.mpr h1)
  · intro v hvImpl j
    set ν := v.valuation F with hν
    obtain ⟨c, -, hc⟩ := Finset.exists_max_image Finset.univ (fun c => ν (y c)) Finset.univ_nonempty
    obtain ⟨k, hk⟩ := hvImpl (finProdFinEquiv (j, c))
    simp only [Equiv.symm_apply_apply] at hk
    rw [aevalEqValue_4 M g b c (θ : F) y (B j) (hB j)] at hk
    refine ⟨c, ?_⟩
    have hOneLeExp : ν (θ : F) ≤ 1 := v.valuation_le_one θ
    have hyk : ν (lift M g b (θ : F) y k) ≤ ν ((y b)⁻¹ * y c) := by
      obtain ⟨⟨i, l⟩, rfl⟩ := (comapDistinct M g b).surjective k
      rw [liftEqPow]
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_pow]
      calc ν (θ : F) ^ (l : ℕ) * (ν (y b)⁻¹ * ν (y i)) ≤ 1 * (ν (y b)⁻¹ * ν (y c)) :=
            mul_le_mul' (pow_le_one' hOneLeExp _) (mul_le_mul' le_rfl (hc i (Finset.mem_univ _)))
        _ = _ := one_mul _
    have hvb : ν (y b) ≠ 0 := (Valuation.ne_zero_iff _).mpr hb
    have h1 : ν ((y b)⁻¹ * y c) * ν ((y b)⁻¹ ^ e j * value (θ : F) y (B j)) <
        ν ((y b)⁻¹ * y c) * ν ((y b)⁻¹ * y c) ^ e j := by
      rw [← map_mul, ← pow_succ']
      exact lt_of_lt_of_le hk (pow_le_pow_left' hyk _)
    have hZImpl : ν ((y b)⁻¹ * y c) ≠ 0 := by
      intro h0; rw [h0] at h1; simp at h1
    have h2 := (mul_lt_mul_iff_right₀ (zero_lt_iff.mpr hZImpl)).mp h1
    have hV : ν (value (θ : F) y (B j)) =
        ν (y b) ^ e j * ν ((y b)⁻¹ ^ e j * value (θ : F) y (B j)) := by
      rw [← map_pow, ← map_mul, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hb, one_pow, one_mul]
    have hyc : ν (y c) = ν (y b) * ν ((y b)⁻¹ * y c) := by
      rw [← map_mul, ← mul_assoc, mul_inv_cancel₀ hb, one_mul]
    rw [hV, hyc, mul_pow]
    exact (mul_lt_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero _ hvb))).mpr h2

def supIdentity (M g : ℕ) (b : Fin (M + 1)) (t : ℂ) : Space (M + 1) →L[ℂ] Space (dim M g + 1) :=
  ContinuousLinearMap.pi fun k =>
    (t ^ ((comapDistinct M g b).symm k).2.val) • ContinuousLinearMap.proj ((comapDistinct M g b).symm k).1

theorem supIdentityEqAlgebraMap (M g : ℕ) (b : Fin (M + 1)) (t : ℂ) (w : Space (M + 1)) (k) :
    supIdentity M g b t w k = t ^ ((comapDistinct M g b).symm k).2.val * w ((comapDistinct M g b).symm k).1 := by
  simp [supIdentity]

def cardEqAlgebraMap (g : ℕ) (t : ℂ) : ℝ := ∑ l : Fin (g + 2), (‖t‖ ^ (l : ℕ)) ^ 2

theorem valuePos_185 (g : ℕ) (t : ℂ) : 0 < cardEqAlgebraMap g t := by
  unfold cardEqAlgebraMap
  refine lt_of_lt_of_le one_pos (le_trans (le_of_eq ?_)
    (Finset.single_le_sum (f := fun l : Fin (g + 2) => (‖t‖ ^ (l : ℕ)) ^ 2) (fun l _ => sq_nonneg _)
      (Finset.mem_univ (0 : Fin (g + 2)))))
  simp

theorem detIdentityIdentity_28 (M g : ℕ) (b : Fin (M + 1)) (t : ℂ) (w : Space (M + 1)) :
    detIdentity (supIdentity M g b t w) = cardEqAlgebraMap g t * detIdentity w := by
  unfold detIdentity cardEqAlgebraMap
  rw [← (comapDistinct M g b).sum_comp, Finset.sum_mul_sum, Finset.sum_comm]
  simp only [supIdentityEqAlgebraMap, Equiv.symm_apply_apply, Fintype.sum_prod_type, norm_mul, norm_pow, mul_pow]

theorem starIdentity_67 (M g : ℕ) (b : Fin (M + 1)) (t : ℂ) (u V : Space (M + 1)) :
    star (supIdentity M g b t u) ⬝ᵥ supIdentity M g b t V = (cardEqAlgebraMap g t : ℂ) * (star u ⬝ᵥ V) := by
  unfold cardEqAlgebraMap dotProduct
  rw [← (comapDistinct M g b).sum_comp, Complex.ofReal_sum, Finset.sum_mul_sum, Finset.sum_comm]
  simp only [supIdentityEqAlgebraMap, Equiv.symm_apply_apply, Fintype.sum_prod_type, Pi.star_apply, star_mul',
    star_pow]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  have h : (star t) ^ (l : ℕ) * t ^ (l : ℕ) = ((‖t‖ ^ (l : ℕ)) ^ 2 : ℝ) := by
    rw [← mul_pow, Complex.star_def, Complex.conj_mul']; push_cast; ring
  calc (star t) ^ (l : ℕ) * star (u i) * (t ^ (l : ℕ) * V i)
      = ((star t) ^ (l : ℕ) * t ^ (l : ℕ)) * (star (u i) * V i) := by ring
    _ = _ := by rw [h]

theorem supIdentityIdentity_29 (M g : ℕ) (b : Fin (M + 1)) (t : ℂ) (u V : Space (M + 1)) :
    measurableEqCons (supIdentity M g b t u) (supIdentity M g b t V) = measurableEqCons u V := by
  unfold measurableEqCons
  rw [detIdentityIdentity_28, detIdentityIdentity_28, starIdentity_67, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (valuePos_185 g t)]
  have h := (valuePos_185 g t).ne'
  rw [show cardEqAlgebraMap g t * detIdentity u * (cardEqAlgebraMap g t * detIdentity V) - (cardEqAlgebraMap g t * ‖star u ⬝ᵥ V‖) ^ 2 =
      cardEqAlgebraMap g t ^ 2 * (detIdentity u * detIdentity V - ‖star u ⬝ᵥ V‖ ^ 2) by ring,
    show (cardEqAlgebraMap g t * detIdentity u) ^ 2 = cardEqAlgebraMap g t ^ 2 * detIdentity u ^ 2 by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 h)]

theorem derivEqSupIdentity (M g : ℕ) (b : Fin (M + 1)) (t : ℂ) (f : ℂ → Space (dim M g + 1))
    (f₀ : ℂ → Space (M + 1)) (hf₀ : DifferentiableOn ℂ f₀ (Metric.ball 0 1))
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = supIdentity M g b t (f₀ z)) :
    deriv f 0 = supIdentity M g b t (deriv f₀ 0) := by
  have h0 : Metric.ball (0 : ℂ) 1 ∈ nhds (0 : ℂ) := Metric.ball_mem_nhds 0 one_pos
  have hd : HasDerivAt f₀ (deriv f₀ 0) 0 :=
    ((hf₀ 0 (Metric.mem_ball_self one_pos)).differentiableAt h0).hasDerivAt
  have h2 : HasDerivAt (fun z => supIdentity M g b t (f₀ z)) (supIdentity M g b t (deriv f₀ 0)) 0 :=
    (supIdentity M g b t).hasFDerivAt.comp_hasDerivAt 0 hd
  exact (h2.congr_of_eventuallyEq (Filter.eventually_of_mem h0 h)).deriv

theorem isIntegralInProof_63 {K : Type} [Field K] [CharZero K] (t : K) (H : MvPolynomial (Fin 1) ℤ)
    (hH : H ≠ 0) (h : aeval (fun _ => t) H = 0) : IsIntegral ℚ t := by
  by_contra hni
  have htrImpl : Transcendental ℤ t := fun halg =>
    hni (halg.extendScalars (algebraMap ℤ ℚ).injective_int).isIntegral
  have hind : AlgebraicIndependent ℤ (fun _ : Fin 1 => t) :=
    algebraicIndependent_unique_type_iff.mpr htrImpl
  exact hH (hind (by rw [map_zero]; exact h))

theorem minpolyMembership_3 {K F : Type} [Field K] [CharZero K] [Field F] [CharZero F] (t : K) (θ : F)
    (σ : F →+* ℂ) (hint : IsIntegral ℚ t)
    (h : ∀ P : Polynomial ℤ, Polynomial.aeval t P = 0 → Polynomial.aeval θ P = 0) :
    σ θ ∈ (minpoly ℚ t).aroots ℂ := by
  obtain ⟨c, hc, hmapImpl⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (minpoly ℚ t)
  have h1 := h _ (IsLocalization.integerNormalization_aeval_eq_zero (nonZeroDivisors ℤ)
    (minpoly ℚ t) (minpoly.aeval ℚ t))
  have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
  have h3 : Polynomial.aeval θ (minpoly ℚ t) = 0 := by
    have h2 : Polynomial.aeval θ (c • minpoly ℚ t) = 0 := by
      rw [← hmapImpl, Polynomial.aeval_map_algebraMap]; exact h1
    rw [map_zsmul, zsmul_eq_mul] at h2
    exact (mul_eq_zero.mp h2).resolve_left (Int.cast_ne_zero.mpr hc0)
  refine Polynomial.mem_aroots.mpr ⟨minpoly.ne_zero hint, ?_⟩
  have := Polynomial.aeval_algHom_apply σ.toRatAlgHom θ (minpoly ℚ t)
  rw [h3, map_zero] at this
  exact this

theorem addGtFinProdFinEquiv {F : Type} [Field F] [NumberField F] {M r s : ℕ} (g g' : ℕ) (hg' : g + 2 ≤ g')
    (E : Fin s → MvPolynomial (Option (Fin (M + 1))) ℤ) (a : Fin s → ℕ)
    (B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ) (e : Fin r → ℕ)
    (hE : ∀ i, IsForm g (a i) (E i)) (hB : ∀ j, IsForm g (e j) (B j))
    (σ : F →+* ℂ) (θ : F) (hθ : Exceptional g ![θ]) (toNatInProof_17 : CharZeroCondition (cone (σ θ) E B) g)
    (y : Fin (M + 1) → F) (isAlgebraicInProof_148 : ∀ i, value θ y (E i) = 0) (b : Fin (M + 1)) (hb : y b ≠ 0)
    (X : Site (dim M g)) (hspImpl : Specialises X.x (lift M g b θ y))
    (hrel : ∀ ρ, Bounded g' ρ → aeval (lift M g b θ y) ρ = 0 → aeval X.x ρ = 0) :
    IntermediateFieldIsAlgebraic_3 X (fun j : Fin (r * (M + 1)) => algebraicIndependentEqZero M g b (finProdFinEquiv.symm j).2
      (B (finProdFinEquiv.symm j).1)) g' := by
  classical
  have hbdImpl : ∀ {h : ℕ} {ρ : MvPolynomial (Fin (dim M g + 1)) ℤ}, h ≤ g' → Bounded h ρ →
      Bounded g' ρ :=
    fun hh hρ => ⟨hρ.1.trans hh, hρ.2.trans (Nat.pow_le_pow_right (by norm_num) hh)⟩
  have hw : ∀ i l, lift M g b θ y (comapDistinct M g b (i, l)) = θ ^ (l : ℕ) * ((y b)⁻¹ • y) i :=
    liftEqPow M g b θ y
  have hwb : ((y b)⁻¹ • y) b = 1 := by simp [hb]
  set t' := X.x (comapDistinct M g b (b, 1)) with ht'
  have hx0 : X.x (comapDistinct M g b (b, 0)) = 1 := by rw [comapDistinctEqZero_2]; exact X.one
  have hx : ∀ i l, X.x (comapDistinct M g b (i, l)) = t' ^ (l : ℕ) * X.x (comapDistinct M g b (i, 0)) := by
    intro i l
    have h := hrel (rel M g b i l) (hbdImpl hg' (boundedDegreeRel M g b i l)) (by
      simp only [rel, map_sub, map_mul, map_pow, aeval_X, hw, hwb]
      simp)
    simp only [rel, map_sub, map_mul, map_pow, aeval_X, hx0] at h
    simp only [pow_one, one_pow, mul_one] at h
    rw [sub_eq_zero] at h
    rw [h]
  obtain ⟨H, hH0, boundedDegree_138, hUniqueAlgEquiv_4⟩ := hθ
  have hint : IsIntegral ℚ t' := by
    have h := hrel (rename (fun _ => comapDistinct M g b (b, 1)) H)
      (hbdImpl (by omega) ⟨(totalDegree_rename_le _ _).trans boundedDegree_138.1, (renameBound_2 _ _).trans boundedDegree_138.2⟩) (by
        have hc : (lift M g b θ y ∘ fun _ => comapDistinct M g b (b, 1)) = ![θ] := by
          funext o
          fin_cases o
          simp [hw, hwb]
        rw [aeval_rename, hc]
        exact hUniqueAlgEquiv_4)
    rw [aeval_rename] at h
    exact isIntegralInProof_63 t' H hH0 h
  have oneLeExpExp : σ θ ∈ (minpoly ℚ t').aroots ℂ := by
    refine minpolyMembership_3 t' θ σ hint fun P hP => ?_
    have e1 := Polynomial.aeval_algHom_apply (MvPolynomial.aeval X.x)
      (MvPolynomial.X (comapDistinct M g b (b, 1)) : MvPolynomial (Fin (dim M g + 1)) ℤ) P
    have e2 := Polynomial.aeval_algHom_apply (MvPolynomial.aeval (lift M g b θ y))
      (MvPolynomial.X (comapDistinct M g b (b, 1)) : MvPolynomial (Fin (dim M g + 1)) ℤ) P
    rw [aeval_X] at e1 e2
    have h := hspImpl _ (by rw [← e1]; exact hP)
    rw [← e2, hw, hwb] at h
    simpa using h
  let σ' : (IntermediateField.adjoin ℚ {t'}) →ₐ[ℚ] ℂ :=
    (IntermediateField.algHomAdjoinIntegralEquiv ℚ hint).symm ⟨σ θ, oneLeExpExp⟩
  have hσ' : σ' (IntermediateField.AdjoinSimple.gen ℚ t') = σ θ :=
    IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hint _
  refine ⟨IntermediateField.adjoin ℚ {t'}, σ'.toRingHom,
    IntermediateField.isAlgebraic_adjoin_simple hint, ?_⟩
  intro f hf hS
  have hcomp :
      (σ'.toRingHom).comp (algebraMap ℤ (IntermediateField.adjoin ℚ {t'})) = algebraMap ℤ ℂ :=
    RingHom.ext_int _ _
  have hptImpl : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      f z = supIdentity M g b (σ θ) (fun i => f z (comapDistinct M g b (i, 0))) ∧
        (fun i => f z (comapDistinct M g b (i, 0))) ∈ cone (σ θ) E B := by
    intro z hz
    obtain ⟨hz0Impl, hStarRingEnd, ⟨j', hj'⟩⟩ := hS z hz
    have hcoord : ∀ i l, f z (comapDistinct M g b (i, l)) = (σ θ) ^ (l : ℕ) * f z (comapDistinct M g b (i, 0)) := by
      intro i l
      have h := hStarRingEnd (MvPolynomial.X (comapDistinct M g b (i, l)) -
          MvPolynomial.C (IntermediateField.AdjoinSimple.gen ℚ t' ^ (l : ℕ)) *
            MvPolynomial.X (comapDistinct M g b (i, 0))) 1
        ((isHomogeneous_X _ _).sub ((isHomogeneous_X _ _).C_mul _)) (by
          simp only [map_sub, map_mul, aeval_X, aeval_C, map_pow,
            IntermediateField.AdjoinSimple.algebraMap_gen]
          rw [hx i l, sub_self])
      simp only [eval₂_sub, eval₂_mul, eval₂_X, eval₂_pow, eval₂_C, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, map_pow, hσ'] at h
      exact sub_eq_zero.mp h
    have hembImpl : f z = supIdentity M g b (σ θ) (fun i => f z (comapDistinct M g b (i, 0))) := by
      funext k
      obtain ⟨⟨i, l⟩, rfl⟩ := (comapDistinct M g b).surjective k
      rw [supIdentityEqAlgebraMap, Equiv.symm_apply_apply, hcoord]
    have hvalImpl : ∀ c (P : MvPolynomial (Option (Fin (M + 1))) ℤ), P.totalDegree ≤ g + 1 →
        aeval (f z) (algebraicIndependentEqZero M g b c P) =
          f z (comapDistinct M g b (c, 0)) * value (σ θ) (fun i => f z (comapDistinct M g b (i, 0))) P :=
      fun c P hP => aevalEqValue_3 M g b c P hP (f z) (σ θ) _ hcoord
    have hNeInProof : (fun i => f z (comapDistinct M g b (i, 0))) ≠ 0 := by
      intro h0; apply hz0Impl; rw [hembImpl, h0, map_zero]
    refine ⟨hembImpl, hNeInProof, ?_, ?_⟩
    · intro i
      have hdegImpl : (E i).totalDegree ≤ g + 1 := by have := (hE i).2.1; omega
      have hX : value t' (fun i => X.x (comapDistinct M g b (i, 0))) (E i) = 0 := by
        have h := hrel (algebraicIndependentEqZero M g b b (E i))
          (hbdImpl (h := g + 1) (by omega)
            ⟨(totalDegreeBound_35 M g b b (E i)).trans (by have := (hE i).2.1; omega),
              (someApplyLe M g b b (E i)).trans
                ((hE i).2.2.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))⟩)
          (by rw [aevalEqValue_4 M g b b θ y (E i) (hE i), isAlgebraicInProof_148 i]; simp)
        rw [aevalEqValue_3 M g b b (E i) hdegImpl X.x t' _ hx, hx0, one_mul] at h
        exact h
      obtain ⟨c, hc⟩ := Function.ne_iff.mp hNeInProof
      have h := hStarRingEnd (MvPolynomial.map (algebraMap ℤ (IntermediateField.adjoin ℚ {t'}))
          (algebraicIndependentEqZero M g b c (E i))) (a i + 1) ((isHomogeneousInProof_50 M g b c (E i) (hE i).1).map _) (by
        rw [aeval_map_algebraMap, aevalEqValue_3 M g b c (E i) hdegImpl X.x t' _ hx, hX, mul_zero])
      rw [eval₂_map, hcomp, ← aeval_def, hvalImpl c _ hdegImpl] at h
      exact (mul_eq_zero.mp h).resolve_left hc
    · refine ⟨(finProdFinEquiv.symm j').1, ?_⟩
      rw [hvalImpl _ _ (by have := (hB (finProdFinEquiv.symm j').1).2.1; omega)] at hj'
      exact right_ne_zero_of_mul hj'
  have h0 := hptImpl 0 (Metric.mem_ball_self one_pos)
  have rEqZero : DifferentiableOn ℂ (fun z => fun i => f z (comapDistinct M g b (i, 0))) (Metric.ball 0 1) :=
    differentiableOn_pi.mpr fun i => differentiableOn_pi.mp hf _
  have hSomeApply := toNatInProof_17 _ rEqZero fun z hz => (hptImpl z hz).2
  rw [derivEqSupIdentity M g b (σ θ) f _ rEqZero fun z hz => (hptImpl z hz).1, h0.1, supIdentityIdentity_29]
  exact hSomeApply.trans (by exact_mod_cast (by omega : g ≤ g'))

theorem cardLePow (g M r : ℕ) (h : M + r ≤ g) : dim M g + r * (M + 1) + 0 ≤ (g + 2) ^ (g + 3) := by
  have h1 : dim M g ≤ (M + 1) * (g + 2) := Nat.sub_le _ _
  have h2 : (g + 2) ^ 3 ≤ (g + 2) ^ (g + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : (M + 1) * (g + 2) ≤ (g + 2) * (g + 2) := Nat.mul_le_mul_right _ (by omega)
  have h4 : r * (M + 1) ≤ (g + 2) * (g + 2) := Nat.mul_le_mul (by omega) (by omega)
  have h5 : (g + 2) * (g + 2) + (g + 2) * (g + 2) ≤ (g + 2) ^ 3 := by
    have : 2 ≤ g + 2 := by omega
    calc (g + 2) * (g + 2) + (g + 2) * (g + 2) = 2 * ((g + 2) * (g + 2)) := by ring
      _ ≤ (g + 2) * ((g + 2) * (g + 2)) := Nat.mul_le_mul_right _ this
      _ = (g + 2) ^ 3 := by ring
  calc dim M g + r * (M + 1) + 0 ≤ (g + 2) * (g + 2) + (g + 2) * (g + 2) := by
        rw [add_zero]; exact Nat.add_le_add (h1.trans h3) h4
    _ ≤ _ := h5.trans h2

end neIffLeSelfPow
theorem neIffLeSelfPow : LiftCondition_230 := by
  intro _ G G' liftInProof_39 isIntegralInProof_181 g M r s E a B e hMr hE hB F _ _ σ θ hθ toNatInProof_17 y hy
  obtain ⟨hy0, isAlgebraicInProof_148, hyBImpl⟩ := hy
  obtain ⟨b, hb0Impl⟩ := Function.ne_iff.mp hy0
  have hb : y b ≠ 0 := hb0Impl
  have hg2 : g + 2 ≤ (g + 2) ^ (g + 3) := Nat.le_self_pow (by omega) _
  have dataLam : Data ((g + 2) ^ (g + 3))
      (fun j : Fin (r * (M + 1)) => neIffLeSelfPow.algebraicIndependentEqZero M g b (finProdFinEquiv.symm j).2
        (B (finProdFinEquiv.symm j).1)) (fun j => e (finProdFinEquiv.symm j).1 + 1) ![] := by
    refine ⟨neIffLeSelfPow.cardLePow g M r hMr, fun j => ⟨neIffLeSelfPow.isHomogeneousInProof_50 _ _ _ _ _
      (hB _).1, ?_, ?_⟩, fun i => Fin.elim0 i⟩
    · exact (neIffLeSelfPow.totalDegreeBound_35 _ _ _ _ _).trans
        (by have := (hB (finProdFinEquiv.symm j).1).2.1; omega)
    · exact (neIffLeSelfPow.someApplyLe _ _ _ _ _).trans ((hB _).2.2.trans
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have hValuationDistinct : neIffLeSelfPow.lift M g b (θ : F) y 0 = 1 := by
    rw [← neIffLeSelfPow.comapDistinctEqZero_2 M g b, neIffLeSelfPow.liftEqPow]; simp [hb]
  have hAevalLift : ∃ j, aeval (neIffLeSelfPow.lift M g b (θ : F) y)
      (neIffLeSelfPow.algebraicIndependentEqZero M g b (finProdFinEquiv.symm j).2 (B (finProdFinEquiv.symm j).1)) ≠ 0 := by
    obtain ⟨j0Impl, hj0⟩ := hyBImpl
    refine ⟨finProdFinEquiv (j0Impl, b), ?_⟩
    simp only [Equiv.symm_apply_apply]
    rw [neIffLeSelfPow.aevalEqValue_4 M g b b (θ : F) y (B j0Impl) (hB j0Impl)]
    simp [hb, hj0]
  have key := isIntegralInProof_181 ((g + 2) ^ (g + 3)) (neIffLeSelfPow.dim M g) (r * (M + 1)) _ _ dataLam F
    (neIffLeSelfPow.lift M g b (θ : F) y) hValuationDistinct hAevalLift fun X _ hspImpl hrel =>
      neIffLeSelfPow.addGtFinProdFinEquiv g _ hg2 E a B e hE hB σ (θ : F) hθ toNatInProof_17 y isAlgebraicInProof_148 b hb X hspImpl hrel
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hG := neIffLeSelfPow.sqrtLeExp G G' liftInProof_39 g (finrank ℚ F) hd
  have hc := neIffLeSelfPow.finsuppLeCard g θ B e hB y b hb hyBImpl
  have hCountNonneg : 0 ≤ count (fun j : Fin (r * (M + 1)) => neIffLeSelfPow.algebraicIndependentEqZero M g b
      (finProdFinEquiv.symm j).2 (B (finProdFinEquiv.symm j).1))
      (fun j => e (finProdFinEquiv.symm j).1 + 1) (neIffLeSelfPow.lift M g b (θ : F) y) :=
    finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have hdisc : 0 ≤ Real.log |(discr F : ℝ)| := by
    refine Real.log_nonneg ?_
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
  calc logHeight y ≤ logHeight (neIffLeSelfPow.lift M g b (θ : F) y) :=
        neIffLeSelfPow.logHeightBound_56 M g b (θ : F) y hb
    _ ≤ _ := key
    _ ≤ _ := mul_le_mul (by exact_mod_cast hG) (by linarith) (by linarith) (by positivity)

end Arithmetic.Brody
