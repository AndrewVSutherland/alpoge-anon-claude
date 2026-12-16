module
public import P.ThetaNullHeights.PDerivationLifts.ConeRootMvPolynomialLabelData

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaNullHeight

open MvPolynomial PDerivationLifts

namespace ConeCondition_6

private theorem polynomialAeval {σ R M : Type} [CommSemiring R] [AddCommMonoid M]
    {w : σ → M} {φ : MvPolynomial σ R} (hφ : φ.IsWeightedHomogeneous w 0) (F : Polynomial R) :
    (Polynomial.aeval φ F).IsWeightedHomogeneous w 0 := by
  rw [Polynomial.aeval_eq_sum_range]
  refine IsWeightedHomogeneous.sum _ _ _ fun i _ => ?_
  rw [smul_eq_C_mul]
  simpa using (isWeightedHomogeneous_C w (F.coeff i)).mul (hφ.pow i)

private theorem polynomialEqZero_8 {k A : Type} [Field k] [DecidableEq k] [CommRing A]
    [Algebra k A] {s : Finset k} {ω : k} (hω : ω ∈ s) {r : A}
    (hr : Polynomial.aeval r (Lagrange.nodal s id) = 0) :
    Polynomial.aeval r (Lagrange.basis s id ω) * (r - algebraMap k A ω) = 0 := by
  have h : Lagrange.basis s id ω * (Polynomial.X - Polynomial.C ω) =
      Polynomial.C (Lagrange.nodalWeight s id ω) * Lagrange.nodal s id := by
    rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hω, ← Lagrange.nodal_erase_eq_nodal_div hω,
      Lagrange.nodal_eq_mul_nodal_erase hω, id]
    ring
  simpa [hr] using congrArg (Polynomial.aeval r) h

private theorem idealEqAeval_2 {σ S : Type} [CommRing S] (I : Ideal S) (x : σ → S)
    (G : MvPolynomial σ ℤ) :
    Ideal.Quotient.mk I (aeval x G) = aeval (fun l => Ideal.Quotient.mk I (x l)) G := by
  induction G using MvPolynomial.induction_on <;> simp_all

private theorem idealEqAeval_7 {σ k S : Type} [Field k] [CommRing S] [Algebra k S] (I : Ideal S)
    (x : σ → S) (G : MvPolynomial σ k) :
    Ideal.Quotient.mk I (aeval x G) = aeval (fun l => Ideal.Quotient.mk I (x l)) G := by
  induction G using MvPolynomial.induction_on <;> simp_all

variable {𝒞 : Cone} {g : ℕ} {𝓗 : ConeFintypeDecEqLabelData 𝒞 g} {k : Type} [Field k]

private theorem idealGt_4 {p : ℕ} {S : Type} [CommRing S] (I : Ideal S) {x : 𝒞.θ ⊕ 𝒞.η → S}
    {δ : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ → S} (hδ : AevalMvPolynomialCondition p 𝒞.I x δ) :
    AevalMvPolynomialCondition p 𝒞.I (fun l => Ideal.Quotient.mk I (x l)) fun G => Ideal.Quotient.mk I (δ G) := by
  refine ⟨⟨fun a b => ?_, fun a b => ?_⟩, fun G hG => by dsimp only; rw [hδ.2 G hG, map_zero]⟩
  · try dsimp only
    rw [hδ.1.map_add, map_sub, map_add, map_mul, map_one, depIdentity_10]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, idealEqAeval_2]
    try rfl
  · try dsimp only
    rw [hδ.1.map_mul, map_add, map_mul, map_mul, map_pow, map_pow]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, idealEqAeval_2]
    try rfl

private theorem idealGt_3 {S : Type} [CommRing S] (I : Ideal S) {x v : 𝒞.θ ⊕ 𝒞.η → S}
    (hvImpl : ConeFintypeDecEqLabelData.EqnCondition 𝒞 x v) :
    ConeFintypeDecEqLabelData.EqnCondition 𝒞 (fun l => Ideal.Quotient.mk I (x l)) fun l => Ideal.Quotient.mk I (v l) :=
  fun G hG => by
    have := congrArg (Ideal.Quotient.mk I) (hvImpl G hG)
    simp only [map_sum, map_mul, idealEqAeval_2, map_zero] at this
    exact this

private def labelConst_2 {ι : Type} (E : ι → MvPolynomial (𝒞.θ ⊕ 𝒞.η) k) (P : ι → 𝓗.LabelConstMvPolynomialData k) :
    𝓗.LabelConstMvPolynomialData k where
  Label := Σ ω, (P ω).Label
  const l f e := E l.1 * (P l.1).const l.2 f e
  lin l f e c := E l.1 * (P l.1).lin l.2 f e c

private theorem labelConstEqAeval {ι : Type} (E : ι → MvPolynomial (𝒞.θ ⊕ 𝒞.η) k)
    (P : ι → 𝓗.LabelConstMvPolynomialData k) {S : Type} [CommRing S] [Algebra k S] (x : 𝒞.θ ⊕ 𝒞.η → S)
    (ξ : 𝒞.θ → S) (l : (labelConst_2 E P).Label) (f : 𝒞.Φ) (e : 𝓗.E) :
    (labelConst_2 E P).valueImpl x ξ l f e = aeval x (E l.1) * (P l.1).valueImpl x ξ l.2 f e := by
  simp only [ConeFintypeDecEqLabelData.LabelConstMvPolynomialData.valueImpl, labelConst_2, map_mul, mul_add, Finset.mul_sum, mul_assoc]

private theorem linearIndependentGtValue (𝓗 : ConeFintypeDecEqLabelData 𝒞 g) (p : ℕ) [IsAlgClosed k] [DecidableEq k]
    {root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ} {q : Polynomial ℤ} (b : ℕ)
    (oneLeExpExp : root.IsWeightedHomogeneous 𝒞.expBound 0) (hq : q.Monic)
    (evalRenameInProof : Polynomial.aeval root q ∈ 𝒞.I) (hsep : (q.map (Int.castRingHom k)).Separable)
    (nonnegativeLeMax : ∀ ω : k, Polynomial.aeval ω q = 0 → ∃ P : 𝓗.LabelConstMvPolynomialData k, ConeRootMvPolynomialLabelData 𝓗 root p b ω P) :
    ∃ P : 𝓗.LabelConstMvPolynomialData k,
      (∀ l f e, (P.const l f e).IsWeightedHomogeneous 𝒞.expBound (p * (𝒞.k₁ + 1) + b) ∧
        ∀ c, (P.lin l f e c).IsWeightedHomogeneous 𝒞.expBound (p * 𝒞.k₁ + b)) ∧
      (∀ (S : Type) [CommRing S] [Algebra k S] (x : 𝒞.θ ⊕ 𝒞.η → S), 𝓗.AevalIsUnitCondition x → P.EulerAevalLinLabelData p x) ∧
      ∀ x : 𝒞.θ ⊕ 𝒞.η → k, 𝓗.AevalIsUnitCondition x → ∀ f E₀, aeval x (𝒞.W f * 𝓗.D E₀) ≠ 0 → ∀ ξ,
        LinearIndependent k fun j l => P.valueImpl x ξ l f (E₀ j) := by
  have hEquivIdentity_2 : q.map (Int.castRingHom k) ≠ 0 := (hq.map _).ne_zero
  set s := (q.map (Int.castRingHom k)).roots.toFinset with hs
  have primeCondition_26 : Lagrange.nodal s id = q.map (Int.castRingHom k) := by
    rw [Lagrange.nodal_eq, Finset.prod_eq_multiset_prod, hs, Multiset.toFinset_val,
      (Polynomial.nodup_roots hsep).dedup]
    exact Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hq.map _)
      IsAlgClosed.card_roots_eq_natDegree
  have hmem : ∀ z : k, z ∈ s ↔ Polynomial.aeval z q = 0 := by
    intro z
    rw [hs, Multiset.mem_toFinset, Polynomial.mem_roots hEquivIdentity_2, Polynomial.IsRoot.def,
      ← algebraMap_int_eq, Polynomial.eval_map_algebraMap]
  choose P hP using fun ω : s => nonnegativeLeMax ω ((hmem ω).mp ω.2)
  set E : s → MvPolynomial (𝒞.θ ⊕ 𝒞.η) k := fun ω =>
    Polynomial.aeval (map (Int.castRingHom k) root) (Lagrange.basis s id ω) with polynomialAeval_29
  have hE : ∀ {S : Type} [CommRing S] [Algebra k S] (x : 𝒞.θ ⊕ 𝒞.η → S) (ω : s),
      aeval x (E ω) = Polynomial.aeval (aeval x root) (Lagrange.basis s id ω) := by
    intro S _ _ x ω
    rw [polynomialAeval_29, ← Polynomial.aeval_algHom_apply, ← algebraMap_int_eq, aeval_map_algebraMap]
  have padicValNatInProof_3 : ∀ ω, (E ω).IsWeightedHomogeneous 𝒞.expBound 0 := fun ω =>
    polynomialAeval (fun d hd => oneLeExpExp fun h => hd (by rw [coeff_map, h, map_zero])) _
  have hAevalIdentity_154 : ∀ {S : Type} [CommRing S] (x : 𝒞.θ ⊕ 𝒞.η → S), (∀ G ∈ 𝒞.I, aeval x G = 0) →
      Polynomial.aeval (aeval x root) q = 0 := fun x hx => by
    rw [Polynomial.aeval_algHom_apply]; exact hx _ evalRenameInProof
  refine ⟨labelConst_2 E P, fun l f e => ?_, fun S _ _ x hx => ?_, fun x hx f E₀ hNeInProof ξ => ?_⟩
  · obtain ⟨h1, h2⟩ := (hP l.1).weight l.2 f e
    refine ⟨?_, fun c => ?_⟩ <;> dsimp only [labelConst_2]
    · simpa only [zero_add] using (padicValNatInProof_3 l.1).mul h1
    · simpa only [zero_add] using (padicValNatInProof_3 l.1).mul (h2 c)
  · have hr : Polynomial.aeval (aeval x root) (Lagrange.nodal s id) = 0 := by
      rw [primeCondition_26, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]; exact hAevalIdentity_154 x hx.1
    have hkill : ∀ (ω : s) (a : S),
        Ideal.Quotient.mk (Ideal.span {aeval x root - algebraMap k S ω}) a = 0 →
        aeval x (E ω) * a = 0 := by
      intro ω a ha
      obtain ⟨c', rfl⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp ha)
      rw [hE, mul_left_comm, polynomialEqZero_8 ω.2 hr, mul_zero]
    have hL : ∀ ω : s, (P ω).EulerAevalLinLabelData p
        fun l => Ideal.Quotient.mk (Ideal.span {aeval x root - algebraMap k S ω}) (x l) := by
      intro ω
      refine (hP ω).bGt _ _ ⟨fun G hG => ?_, ?_⟩ ?_
      · exact (idealEqAeval_2 _ x G).symm.trans (by rw [hx.1 G hG, map_zero])
      · obtain ⟨α, hα⟩ := hx.2
        exact ⟨α, (idealEqAeval_2 _ x _) ▸ hα.map _⟩
      · exact (idealEqAeval_2 _ x root).symm.trans ((Ideal.Quotient.eq.mpr
          (Ideal.mem_span_singleton_self _)).trans (Ideal.Quotient.mk_algebraMap _ _ _))
    have hvalImpl : ∀ (ω : s) (ξ : 𝒞.θ → S) l f e,
        Ideal.Quotient.mk (Ideal.span {aeval x root - algebraMap k S ω}) ((P ω).valueImpl x ξ l f e) =
          (P ω).valueImpl (fun l => Ideal.Quotient.mk _ (x l)) (fun c => Ideal.Quotient.mk _ (ξ c))
            l f e := by
      intro ω ξ l f e
      simp only [ConeFintypeDecEqLabelData.LabelConstMvPolynomialData.valueImpl, map_add, map_sum, map_mul, idealEqAeval_7]
    refine ⟨fun l f e => ?_, fun δ hδ l f f' e => ?_, fun ξ l f e E₀ => ?_,
      fun v hvImpl a f E₀ hu zzImpl hzzImpl l => ?_⟩
    · have key : ∑ c, aeval x ((labelConst_2 E P).lin l f e c) * x (.inl c) ^ p =
          aeval x (E l.1) * ∑ c, aeval x ((P l.1).lin l.2 f e c) * x (.inl c) ^ p := by
        simp only [labelConst_2, map_mul, Finset.mul_sum, mul_assoc]
      rw [key]
      refine hkill l.1 _ ?_
      simp only [map_sum, map_mul, map_pow, idealEqAeval_7]
      exact (hL l.1).euler l.2 f e
    · have h := (hL l.1).cross _ (idealGt_4 _ hδ) l.2 f f' e
      rw [labelConstEqAeval, labelConstEqAeval]
      have h' : Ideal.Quotient.mk (Ideal.span {aeval x root - algebraMap k S l.1})
          (aeval x (𝒞.W f') ^ p * (P l.1).valueImpl x (fun c => δ (X (.inl c))) l.2 f e -
            aeval x (𝒞.W f) ^ p * (P l.1).valueImpl x (fun c => δ (X (.inl c))) l.2 f' e) = 0 := by
        rw [map_sub, map_mul, map_mul, map_pow, map_pow, idealEqAeval_2, idealEqAeval_2, hvalImpl, hvalImpl,
          sub_eq_zero]
        exact h
      linear_combination hkill l.1 _ h'
    · have h := (hL l.1).cramer (fun c => Ideal.Quotient.mk _ (ξ c)) l.2 f e E₀
      simp only [labelConstEqAeval]
      have h' : Ideal.Quotient.mk (Ideal.span {aeval x root - algebraMap k S l.1})
          (aeval x (𝓗.D E₀) ^ p * (P l.1).valueImpl x ξ l.2 f e -
            ∑ j, 𝓗.isOfFinOrderEqValuationIdentity x E₀ e j ^ p * (P l.1).valueImpl x ξ l.2 f (E₀ j)) = 0 := by
        simp only [map_sub, map_mul, map_pow, map_sum, idealEqAeval_2, hvalImpl, ConeFintypeDecEqLabelData.isOfFinOrderEqValuationIdentity]
        rw [sub_eq_zero]
        simp only [ConeFintypeDecEqLabelData.isOfFinOrderEqValuationIdentity] at h
        exact h
      rw [show ∑ j, 𝓗.isOfFinOrderEqValuationIdentity x E₀ e j ^ p * (aeval x (E l.1) * (P l.1).valueImpl x ξ l.2 f (E₀ j)) =
          aeval x (E l.1) * ∑ j, 𝓗.isOfFinOrderEqValuationIdentity x E₀ e j ^ p * (P l.1).valueImpl x ξ l.2 f (E₀ j) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
      linear_combination hkill l.1 _ h'
    · have h := (hL l.1).flat _ (idealGt_3 _ hvImpl) a f E₀ (by
          have := hu.map (Ideal.Quotient.mk (Ideal.span {aeval x root - algebraMap k S l.1}))
          simp only [map_mul, idealEqAeval_2] at this ⊢
          exact this) (fun e => Ideal.Quotient.mk _ (zzImpl e)) (fun e' => by
          have := congrArg (Ideal.Quotient.mk (Ideal.span {aeval x root - algebraMap k S l.1}))
            (hzzImpl e')
          simp only [ConeFintypeDecEqLabelData.conjIdentity, map_sum, map_mul, idealEqAeval_2, map_zero] at this ⊢
          exact this) l.2
      have key : ∑ e, ∑ c, zzImpl e ^ p * aeval x ((labelConst_2 E P).lin l f e c) * v (.inl c) ^ p =
          aeval x (E l.1) *
            ∑ e, ∑ c, zzImpl e ^ p * aeval x ((P l.1).lin l.2 f e c) * v (.inl c) ^ p := by
        simp only [labelConst_2, map_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [key]
      refine hkill l.1 _ ?_
      simp only [map_sum, map_mul, map_pow, idealEqAeval_7]
      exact h
  · have hj : aeval x root ∈ s := (hmem _).mpr (hAevalIdentity_154 x hx.1)
    have RelativeInequalityAtEquivCondition := (hP ⟨_, hj⟩).rank x hx rfl f E₀ hNeInProof ξ
    have h1 : Polynomial.aeval (aeval x root) (Lagrange.basis s id ((⟨_, hj⟩ : s) : k)) = 1 := by
      rw [Polynomial.coe_aeval_eq_eval]; exact Lagrange.eval_basis_self (Set.injOn_id _) hj
    have hvImpl : ∀ j l, (labelConst_2 E P).valueImpl x ξ ⟨⟨_, hj⟩, l⟩ f (E₀ j) =
        (P ⟨_, hj⟩).valueImpl x ξ l f (E₀ j) := fun j l => by
      refine (labelConstEqAeval E P x ξ ⟨⟨_, hj⟩, l⟩ f (E₀ j)).trans ?_
      show aeval x (E ⟨_, hj⟩) * (P ⟨_, hj⟩).valueImpl x ξ l f (E₀ j) = _
      rw [hE, h1, one_mul]
    refine LinearIndependent.of_comp (LinearMap.funLeft k k
      (Sigma.mk (β := fun ω : s => (P ω).Label) ⟨_, hj⟩ :
        (P ⟨_, hj⟩).Label → (labelConst_2 E P).Label)) ?_
    convert RelativeInequalityAtEquivCondition using 1
    funext j l
    exact hvImpl j l

end ConeCondition_6

public theorem hrootsRoot : ConeCondition_6 := by
  classical
  intro 𝒞 g 𝓗 b p₀ hroots p _ hp
  obtain ⟨root, q, oneLeExpExp, hq, evalRenameInProof, hallImpl⟩ := hroots
  obtain ⟨hΔ, hsep, hSecondIdentity⟩ := hallImpl p hp
  exact ConeCondition_6.linearIndependentGtValue 𝓗 p b oneLeExpExp hq evalRenameInProof hsep fun ω hω => by
    obtain ⟨𝒮, 𝒜, π, h, ℒ, P₀, P, hk, hcol⟩ := hSecondIdentity ω hω
    exact ConeCondition_6.existsRoot 𝓗 π h P₀ P hΔ hk hcol

end Arithmetic.AbelianHeights.ThetaNullHeight
