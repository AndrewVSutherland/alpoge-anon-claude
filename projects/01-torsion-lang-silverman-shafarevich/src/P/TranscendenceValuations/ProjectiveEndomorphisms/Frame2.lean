import P.TranscendenceValuations.ProjectiveEndomorphisms.ToMultisetToSyn
import P.TranscendenceValuations.UltraproductPlaces.OfPrimeLocalSubring
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuationHeightToolkit
open MvPolynomial FunctionFieldHeights IntermediateField
noncomputable section
variable {k K ι : Type} [Field k] [CharZero k] [Field K] [Algebra k K] {τ t : ℕ}

def DifferentiableOnIccCondition (v : PlaceImpl k K) (D : ι → Derivation k K K) : Prop := ∀ a g, v.WithTopCondition g 0 → v.WithTopCondition (D a g) 0
theorem DifferentiableOnIccCondition.idealMembership {v : PlaceImpl k K} {D : ι → Derivation k K K} (h : DifferentiableOnIccCondition v D) {g : K} (hg : v.WithTopCondition g 0) : ToMultisetCondition v D 0 0 g := by
  intro l
  have hl : v.WithTopCondition (aevalEqPolynomial D l g) 0 := by
    induction l with
    | nil => simpa [aevalEqPolynomial] using hg
    | cons a l ih => exact h a _ ih
  rcases v.valuationIdentityIff_4.1 hl with h0 | h0
  · exact Or.inl h0
  · right
    have h1 : (0 : ℝ) ≤ (v.valuationIdentity (aevalEqPolynomial D l g) : ℝ) := by exact_mod_cast h0
    simpa using h1
structure frameInProof (v : PlaceImpl k K) (u : K) (p : Fin t → K) (D : Fin (t + 1) → Derivation k K K) : Prop where
  ord : v.valuationIdentity u = 1
  ge : ∀ a, v.WithTopCondition (p a) 0
  ind : AlgebraicIndependent k fun a => polynomialIdentity v (p a)
  dual : ∀ a b, D a ((Fin.cons u p : Fin (t + 1) → K) b) = if a = b then 1 else 0
theorem polynomialIdentityEqIsLocalRing_15 (v : PlaceImpl k K) (x : K) (hx : x ∈ valuationSubringInProof_12 v) : polynomialIdentity v x = IsLocalRing.residue _ ⟨x, hx⟩ := by
  unfold polynomialIdentity
  split_ifs
  rfl

theorem polynomialIdentityIdentity_41 (v : PlaceImpl k K) (x y : K) (hx : x ∈ valuationSubringInProof_12 v) (hy : y ∈ valuationSubringInProof_12 v) :
    polynomialIdentity v (x + y) = polynomialIdentity v x + polynomialIdentity v y := by
  rw [polynomialIdentityEqIsLocalRing_15 v x hx, polynomialIdentityEqIsLocalRing_15 v y hy, polynomialIdentityEqIsLocalRing_15 v _ (add_mem hx hy), ← map_add]
  rfl

theorem polynomialIdentityIdentity_91 (v : PlaceImpl k K) (x y : K) (hx : x ∈ valuationSubringInProof_12 v) (hy : y ∈ valuationSubringInProof_12 v) :
    polynomialIdentity v (x * y) = polynomialIdentity v x * polynomialIdentity v y := by
  rw [polynomialIdentityEqIsLocalRing_15 v x hx, polynomialIdentityEqIsLocalRing_15 v y hy, polynomialIdentityEqIsLocalRing_15 v _ (mul_mem hx hy), ← map_mul]
  rfl

theorem xNeValuationIdentity (v : PlaceImpl k K) (x : K) (hx : v.WithTopCondition x 0) (h : polynomialIdentity v x ≠ 0) : x ≠ 0 ∧ v.valuationIdentity x = 0 := by
  have hm : x ∈ valuationSubringInProof_12 v := (v.valuationIff_10).1 hx
  rw [polynomialIdentityEqIsLocalRing_15 v x hm] at h
  have hu : IsUnit (⟨x, hm⟩ : valuationSubringInProof_12 v) := by
    by_contra hn
    exact h ((IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 hn))
  obtain ⟨w, hw⟩ := hu
  have hwx : ((w : valuationSubringInProof_12 v) : K) = x := by rw [hw]
  have h1 : x * (((w⁻¹ : (valuationSubringInProof_12 v)ˣ) : valuationSubringInProof_12 v) : K) = 1 := by
    rw [← hwx]; exact congrArg Subtype.val w.mul_inv
  have hy : v.val (((w⁻¹ : (valuationSubringInProof_12 v)ˣ) : valuationSubringInProof_12 v) : K) ≤ 1 := (((w⁻¹ : (valuationSubringInProof_12 v)ˣ) : valuationSubringInProof_12 v)).2
  have hx1 : v.val x ≤ 1 := hm
  have hvalImpl : v.val x * v.val (((w⁻¹ : (valuationSubringInProof_12 v)ˣ) : valuationSubringInProof_12 v) : K) = 1 := by rw [← map_mul, h1, map_one]
  have hv1 : v.val x = 1 := by
    apply le_antisymm hx1
    calc (1 : _) = v.val x * v.val (((w⁻¹ : (valuationSubringInProof_12 v)ˣ) : valuationSubringInProof_12 v) : K) := hvalImpl.symm
      _ ≤ v.val x * 1 := by gcongr
      _ = v.val x := mul_one _
  refine ⟨fun e => by rw [e, map_zero] at hv1; exact zero_ne_one hv1, ?_⟩
  simp [PlaceImpl.valuationIdentity, hv1]

theorem aevalIdentity_451 (v : PlaceImpl k K) (p : Fin t → K) (hp : ∀ a, v.WithTopCondition (p a) 0) (F : MvPolynomial (Fin t) k) :
    aeval p F ∈ valuationSubringInProof_12 v ∧ polynomialIdentity v (aeval p F) = aeval (fun a => polynomialIdentity v (p a)) F := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    refine ⟨by simpa using algebraMapMembership v c, ?_⟩
    rw [aeval_C, aeval_C, polynomialIdentityEqIsLocalRing_15 v _ (algebraMapMembership v c)]; rfl
  | add f g hf hg =>
    simp only [map_add]
    exact ⟨add_mem hf.1 hg.1, by rw [polynomialIdentityIdentity_41 v _ _ hf.1 hg.1, hf.2, hg.2]⟩
  | mul_X f a hf =>
    have hpa : p a ∈ valuationSubringInProof_12 v := (v.valuationIff_10).1 (hp a)
    simp only [map_mul, aeval_X]
    exact ⟨mul_mem hf.1 hpa, by rw [polynomialIdentityIdentity_91 v _ _ hf.1 hpa, hf.2]⟩

theorem polynomialIdentity_112 (u : K) (p : Fin t → K) (F : MvPolynomial (Fin (t + 1)) k) :
    aeval (Fin.cons u p : Fin (t + 1) → K) F = Polynomial.eval₂ (aeval p).toRingHom u (finSuccEquiv k t F) := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, ← MvPolynomial.algebraMap_eq, (finSuccEquiv k t).commutes, Polynomial.algebraMap_apply,
      Polynomial.eval₂_C]
    simp
  | add f g hf hg => simp only [map_add, Polynomial.eval₂_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, map_mul, Polynomial.eval₂_mul, hf, aeval_X]
    congr 1
    induction i using Fin.cases with
    | zero => rw [finSuccEquiv_X_zero, Polynomial.eval₂_X]; rfl
    | succ j => rw [finSuccEquiv_X_succ, Polynomial.eval₂_C]; simp

theorem sumNeZero_14 (v : PlaceImpl k K) (u : K) (hu : v.valuationIdentity u ≠ 0) (s : Finset ℕ) (hs : s.Nonempty) (a : ℕ → K)
    (ha : ∀ j ∈ s, a j ≠ 0 ∧ v.valuationIdentity (a j) = 0) : ∑ j ∈ s, a j * u ^ j ≠ 0 := by
  have hu0 : u ≠ 0 := fun e => hu (by rw [e]; simp)
  have hvalImpl : ∀ j ∈ s, v.val (a j * u ^ j) = WithZero.exp (-((j : ℤ) * v.valuationIdentity u)) := by
    intro j hj
    rw [v.aevalEqC (mul_ne_zero (ha j hj).1 (pow_ne_zero _ hu0)), v.orderIdentity_2 (ha j hj).1 (pow_ne_zero _ hu0),
      (ha j hj).2, PlaceImpl.orderIdentity_3, zero_add]
  obtain ⟨m, hm, hminImpl⟩ := Finset.exists_min_image s (fun j : ℕ => (j : ℤ) * v.valuationIdentity u) hs
  have hlt : ∀ j ∈ s.erase m, v.val (a j * u ^ j) < v.val (a m * u ^ m) := by
    intro j hj
    obtain ⟨hjm, hjs⟩ := Finset.mem_erase.1 hj
    rw [hvalImpl j hjs, hvalImpl m hm, WithZero.exp_lt_exp]
    have h1 := hminImpl j hjs
    have h2 : (m : ℤ) * v.valuationIdentity u ≠ (j : ℤ) * v.valuationIdentity u := by
      intro e
      exact hjm (by exact_mod_cast (mul_right_cancel₀ hu e).symm)
    omega
  have hNeInProof : v.val (a m * u ^ m) ≠ 0 := by rw [hvalImpl m hm]; exact WithZero.exp_ne_zero
  rw [← Finset.add_sum_erase s _ hm]
  intro e
  have := Valuation.map_add_eq_of_lt_left v.val (Valuation.map_sum_lt v.val hNeInProof hlt)
  rw [e, map_zero] at this
  exact hNeInProof this.symm

theorem isTranscendenceBasisCons (ht : Algebra.trdeg k K = (t + 1 : ℕ)) {v : PlaceImpl k K} {u : K} {p : Fin t → K} (hu : v.valuationIdentity u ≠ 0)
    (hp : ∀ a, v.WithTopCondition (p a) 0) (hi : AlgebraicIndependent k fun a => polynomialIdentity v (p a)) :
    IsTranscendenceBasis k (Fin.cons u p : Fin (t + 1) → K) := by
  have hind : AlgebraicIndependent k (Fin.cons u p : Fin (t + 1) → K) := by
    rw [algebraicIndependent_iff]
    intro F hF
    by_contra hNeInProof
    have hG : finSuccEquiv k t F ≠ 0 := by
      intro e; exact hNeInProof ((finSuccEquiv k t).injective (by rw [e, map_zero]))
    rw [polynomialIdentity_112 u p F, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at hF
    refine sumNeZero_14 v u hu _ (Polynomial.support_nonempty.2 hG) _ (fun j hj => ?_) hF
    have hc : (finSuccEquiv k t F).coeff j ≠ 0 := Polynomial.mem_support_iff.1 hj
    obtain ⟨hm, hr⟩ := aevalIdentity_451 v p hp ((finSuccEquiv k t F).coeff j)
    refine xNeValuationIdentity v _ ((v.valuationIff_10).2 hm) ?_
    show polynomialIdentity v (aeval p ((finSuccEquiv k t F).coeff j)) ≠ 0
    rw [hr]
    intro e
    exact hc ((algebraicIndependent_iff.1 hi) _ e)
  refine hind.isTranscendenceBasis_of_trdeg_le (by rw [ht]; exact Cardinal.natCast_lt_aleph0) ?_
  rw [ht]; simp
theorem evalEqSum_19 (D : Derivation k K K) (f : Polynomial K) (x : K) :
    D (f.eval x) = (f.sum fun i a => x ^ i * D a) + f.derivative.eval x * D x := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [Polynomial.eval_add, map_add, hf, hg, Polynomial.sum_add_index _ _ _ (fun i => by simp)
      (fun i a b => by rw [map_add, mul_add]), Polynomial.derivative_add, Polynomial.eval_add]
    ring
  | monomial n a =>
    rw [Polynomial.eval_monomial, Polynomial.sum_monomial_index _ _ (by simp), Polynomial.derivative_monomial,
      Polynomial.eval_monomial, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]
    ring

theorem adjoinInductionMem_2 (v : PlaceImpl k K) (u : K) (p : Fin t → K) (D : Fin (t + 1) → Derivation k K K)
    (h : frameInProof v u p D) (x : K) (hx : x ∈ Algebra.adjoin k (Set.range (Fin.cons u p : Fin (t + 1) → K))) :
    v.WithTopCondition x 0 ∧ ∀ a, v.WithTopCondition (D a x) 0 := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    refine ⟨?_, fun a => ?_⟩
    · cases b using Fin.cases with
      | zero => exact v.valuationIdentityIff_4.2 (Or.inr (by rw [Fin.cons_zero, h.ord]; norm_num))
      | succ i => rw [Fin.cons_succ]; exact h.ge i
    · rw [h.dual a b]
      split_ifs
      · exact v.nonunitsIff
      · exact v.genInProof_2 0
  | algebraMap r => exact ⟨v.algebraMapInProof_4 r, fun a => by rw [Derivation.map_algebraMap]; exact v.genInProof_2 0⟩
  | add x y _ _ hx hy => exact ⟨hx.1.add hy.1, fun a => by rw [map_add]; exact (hx.2 a).add (hy.2 a)⟩
  | mul x y _ _ hx hy =>
    refine ⟨by simpa using hx.1.mul hy.1, fun a => ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact (by simpa using hx.1.mul (hy.2 a) : v.WithTopCondition (x * D a y) 0).add (by simpa using hy.1.mul (hx.2 a))

theorem isLocalRingIff_7 (v : PlaceImpl k K) (y : K) (hy : y ∈ valuationSubringInProof_12 v) :
    IsLocalRing.residue (valuationSubringInProof_12 v) ⟨y, hy⟩ = 0 ↔ v.val y < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  exact ((Valuation.isEquiv_valuation_valuationSubring v.val).lt_one_iff_lt_one).symm

theorem yMemValuationSubring (v : PlaceImpl k K) (y : K) (hy : v.WithTopCondition y 0) : y ∈ valuationSubringInProof_12 v :=
  (Valuation.mem_valuationSubring_iff _ _).2 (v.valuationIff_10.1 hy)

theorem polynomialIdentityIdentity_103 (v : PlaceImpl k K) (a b : K) (ha : v.WithTopCondition a 0) (hb : v.WithTopCondition b 0) :
    polynomialIdentity v (a + b) = polynomialIdentity v a + polynomialIdentity v b := by
  have ha' := yMemValuationSubring v a ha
  have hb' := yMemValuationSubring v b hb
  simp only [polynomialIdentity, ha', hb', add_mem ha' hb', ↓reduceDIte]
  rw [← map_add]; rfl

theorem polynomialIdentityIdentity_90 (v : PlaceImpl k K) (a b : K) (ha : v.WithTopCondition a 0) (hb : v.WithTopCondition b 0) :
    polynomialIdentity v (a * b) = polynomialIdentity v a * polynomialIdentity v b := by
  have ha' := yMemValuationSubring v a ha
  have hb' := yMemValuationSubring v b hb
  simp only [polynomialIdentity, ha', hb', mul_mem ha' hb', ↓reduceDIte]
  rw [← map_mul]; rfl

theorem polynomialIdentityEqAlgebraMap_6 (v : PlaceImpl k K) (c : k) : polynomialIdentity v (algebraMap k K c) = algebraMap k (MeasureSubgroupEquivCondition v) c := by
  simp only [polynomialIdentity, algebraMapMembership v c, ↓reduceDIte]; rfl

theorem mvPolynomialIdentity_620 (v : PlaceImpl k K) (p : Fin t → K) (hp : ∀ a, v.WithTopCondition (p a) 0)
    (c : MvPolynomial (Fin t) k) :
    v.WithTopCondition (MvPolynomial.aeval p c) 0 ∧ polynomialIdentity v (MvPolynomial.aeval p c) = MvPolynomial.aeval (fun a => polynomialIdentity v (p a)) c := by
  induction c using MvPolynomial.induction_on with
  | C a => exact ⟨by simpa using v.algebraMapInProof_4 a, by simpa using polynomialIdentityEqAlgebraMap_6 v a⟩
  | add f g hf hg =>
    refine ⟨by simpa using hf.1.add hg.1, ?_⟩
    simp only [map_add]
    rw [polynomialIdentityIdentity_103 v _ _ hf.1 hg.1, hf.2, hg.2]
  | mul_X f i hf =>
    refine ⟨by simpa using hf.1.mul (hp i), ?_⟩
    simp only [map_mul, MvPolynomial.aeval_X]
    rw [polynomialIdentityIdentity_90 v _ _ hf.1 (hp i), hf.2]

theorem polynomialIdentityIff_8 (v : PlaceImpl k K) (y : K) (hy : v.WithTopCondition y 0) : v.WithTopCondition y 1 ↔ polynomialIdentity v y = 0 := by
  have hy' := yMemValuationSubring v y hy
  rw [v.algebraMapIff_3]
  simp only [polynomialIdentity, hy', ↓reduceDIte]
  rw [isLocalRingIff_7]

theorem mvPolynomialEqEval_39 (v : PlaceImpl k K) (p : Fin t → K) (hp : ∀ a, v.WithTopCondition (p a) 0)
    (G : Polynomial (MvPolynomial (Fin t) k)) (x : K) (hx : v.WithTopCondition x 0) :
    v.WithTopCondition ((G.map (MvPolynomial.aeval p).toRingHom).eval x) 0 ∧
      polynomialIdentity v ((G.map (MvPolynomial.aeval p).toRingHom).eval x) =
        G.eval₂ (MvPolynomial.aeval fun a => polynomialIdentity v (p a)).toRingHom (polynomialIdentity v x) := by
  induction G using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [Polynomial.map_add, Polynomial.eval_add, Polynomial.eval₂_add]
    refine ⟨hf.1.add hg.1, ?_⟩
    rw [polynomialIdentityIdentity_103 v _ _ hf.1 hg.1, hf.2, hg.2]
  | monomial n c =>
    have hc := mvPolynomialIdentity_620 v p hp c
    simp only [Polynomial.map_monomial, Polynomial.eval_monomial, Polynomial.eval₂_monomial]
    have hxn : v.WithTopCondition (x ^ n) 0 := by simpa using hx.pow n
    refine ⟨by simpa using hc.1.mul hxn, ?_⟩
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [polynomialIdentityIdentity_90 v _ _ hc.1 hxn]
    rw [hc.2]
    congr 1
    induction n with
    | zero => simpa using (polynomialIdentityEqAlgebraMap_6 v 1)
    | succ m ih =>
      have hm : v.WithTopCondition (x ^ m) 0 := by simpa using hx.pow m
      rw [pow_succ, polynomialIdentityIdentity_90 v _ _ hm hx, ih hm, pow_succ]

theorem evalEqDerivative_8 {A L : Type} [CommRing A] [IsDomain A] [CharZero A] [Field L] (ψ : A →+* L)
    (hψ : Function.Injective ψ) (y : L) (G : Polynomial A) (hG : G ≠ 0) (h0 : G.eval₂ ψ y = 0) :
    ∃ G' : Polynomial A, G'.eval₂ ψ y = 0 ∧ G'.derivative.eval₂ ψ y ≠ 0 := by
  classical
  have hex : ∃ n, ∃ F : Polynomial A, F ≠ 0 ∧ F.eval₂ ψ y = 0 ∧ F.natDegree = n := ⟨_, G, hG, h0, rfl⟩
  obtain ⟨F, hF0, hMvPolynomialEqZero_3, hFn⟩ := Nat.find_spec hex
  refine ⟨F, hMvPolynomialEqZero_3, fun hd => ?_⟩
  by_cases hn : F.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hn, Polynomial.eval₂_C] at hMvPolynomialEqZero_3
    apply hF0
    rw [Polynomial.eq_C_of_natDegree_eq_zero hn, hψ (hMvPolynomialEqZero_3.trans (map_zero ψ).symm), map_zero]
  · have hd0Impl : Polynomial.derivative F ≠ 0 := fun e => hn (Polynomial.derivative_eq_zero.1 e)
    have hlt := Polynomial.natDegree_derivative_lt hn
    have := Nat.find_min' hex ⟨_, hd0Impl, hd, rfl⟩
    omega

theorem trdegEqT {L : Type} [Field L] [Algebra k L] (y : Fin t → L) (hy : AlgebraicIndependent k y) :
    Algebra.trdeg k (adjoin k (Set.range y)) = t := by
  rw [← hy.aevalEquivField.trdeg_eq]
  rw [← trdeg_add_eq k (MvPolynomial (Fin t) k) (A := FractionRing (MvPolynomial (Fin t) k))]
  have : Algebra.IsAlgebraic (MvPolynomial (Fin t) k) (FractionRing (MvPolynomial (Fin t) k)) :=
    IsLocalization.isAlgebraic (S := FractionRing (MvPolynomial (Fin t) k)) (nonZeroDivisors _)
  rw [trdeg_eq_zero (R := MvPolynomial (Fin t) k) (A := FractionRing (MvPolynomial (Fin t) k))]
  simp

theorem finiteDimensionalAdjoin_5 [Fintype ι] [Algebra.EssFiniteType k K] (x : ι → K) (hx : IsTranscendenceBasis k x) :
    FiniteDimensional (adjoin k (Set.range x)) K := by
  set E := adjoin k (Set.range x)
  have halg : Algebra.IsAlgebraic E K := hx.isAlgebraic_field
  obtain ⟨S, hS⟩ := IntermediateField.fg_top k K
  have hfin : FiniteDimensional E (IntermediateField.adjoin E (S : Set K)) :=
    IntermediateField.finiteDimensional_adjoin fun y _ => (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  have htop : IntermediateField.adjoin E (S : Set K) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : y ∈ (⊤ : IntermediateField k K) := trivial
    rw [← hS] at hy
    have hle : IntermediateField.adjoin k (S : Set K) ≤
        (IntermediateField.adjoin E (S : Set K)).restrictScalars k := by
      rw [IntermediateField.adjoin_le_iff]
      intro z hz
      exact IntermediateField.subset_adjoin E _ hz
    exact hle hy
  have h2 : FiniteDimensional E (⊤ : IntermediateField E K) := htop ▸ hfin
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

theorem consInProof_30 (ht : Algebra.trdeg k K = (t + 1 : ℕ)) (v : PlaceImpl k K) (u : K) (p : Fin t → K)
    (D : Fin (t + 1) → Derivation k K K) (h : frameInProof v u p D) : RangePolynomialIdentityCondition (Fin.cons u p : Fin (t + 1) → K) v := by
  have hu0 : v.WithTopCondition u 0 := v.valuationIdentityIff_4.2 (Or.inr (by rw [h.ord]; norm_num))
  have hu1 : v.WithTopCondition u 1 := v.valuationIdentityIff_4.2 (Or.inr (by rw [h.ord]))
  have hred : polynomialIdentity v u = 0 := (polynomialIdentityIff_8 v u hu0).1 hu1
  refine ⟨?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun a => ?_) i
    · simpa using hu0
    · simpa using h.ge a
  · have hrange : Set.range (fun i => polynomialIdentity v ((Fin.cons u p : Fin (t + 1) → K) i)) =
        insert 0 (Set.range fun a => polynomialIdentity v (p a)) := by
      ext z
      simp [Fin.exists_fin_succ, hred, eq_comm]
    have hadj : adjoin k (insert (0 : MeasureSubgroupEquivCondition v) (Set.range fun a => polynomialIdentity v (p a))) =
        adjoin k (Set.range fun a => polynomialIdentity v (p a)) := by
      apply le_antisymm
      · rw [adjoin_le_iff]
        intro z hz
        rcases hz with rfl | hz
        · exact zero_mem _
        · exact subset_adjoin _ _ hz
      · exact adjoin.mono _ _ _ (Set.subset_insert _ _)
    unfold algebraicIndependentEqZero
    rw [hrange, hadj, trdegEqT _ h.ind, ht]
    norm_cast

theorem existsOrdOneNeZero [Algebra.EssFiniteType k K] (ht : Algebra.trdeg k K = (t + 1 : ℕ)) (v : PlaceImpl k K)
    (u : K) (p : Fin t → K) (D : Fin (t + 1) → Derivation k K K) (h : frameInProof v u p D) :
    ∃ c : ℕ, ∀ a g, v.WithTopCondition g 0 → v.WithTopCondition (D a g) (-(c : ℤ)) := by
  have hb := isTranscendenceBasisCons ht (v := v) (by rw [h.ord]; exact one_ne_zero) h.ge h.ind
  have := finiteDimensionalAdjoin_5 (Fin.cons u p : Fin (t + 1) → K) hb
  have hH := consInProof_30 ht v u p D h
  obtain ⟨Z, hZImpl⟩ := isIntegralIffSubmodule (k := k) (Fin.cons u p : Fin (t + 1) → K)
  set c : ℕ := Z.sup fun z => (v.valuationIdentity z).natAbs + Finset.univ.sup fun a => (v.valuationIdentity (D a z)).natAbs with hCEqAdd
  have hz : ∀ z ∈ Z, v.WithTopCondition z (-(c : ℤ)) ∧ ∀ a, v.WithTopCondition (D a z) (-(c : ℤ)) := by
    intro z hzZ
    have h1 : (v.valuationIdentity z).natAbs + (Finset.univ.sup fun a => (v.valuationIdentity (D a z)).natAbs) ≤ c :=
      Finset.le_sup (f := fun z => (v.valuationIdentity z).natAbs + Finset.univ.sup fun a => (v.valuationIdentity (D a z)).natAbs) hzZ
    refine ⟨(v.valuationIdentity_16 z).mono ?_, fun a => (v.valuationIdentity_16 (D a z)).mono ?_⟩
    · have := @Int.le_natAbs (-(v.valuationIdentity z)); rw [Int.natAbs_neg] at this
      omega
    · have h2 : (v.valuationIdentity (D a z)).natAbs ≤ Finset.univ.sup fun a => (v.valuationIdentity (D a z)).natAbs :=
        Finset.le_sup (f := fun a => (v.valuationIdentity (D a z)).natAbs) (Finset.mem_univ a)
      have := @Int.le_natAbs (-(v.valuationIdentity (D a z))); rw [Int.natAbs_neg] at this
      omega
  have hint : ∀ g, IsIntegral (Algebra.adjoin k (Set.range (Fin.cons u p : Fin (t + 1) → K))) g →
      ∀ a, v.WithTopCondition (D a g) (-(c : ℤ)) := by
    intro g hg a
    obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 ((hZImpl g).1 hg)
    rw [← hf, map_sum]
    refine PlaceImpl.WithTopCondition.mprInProof fun z hzZ => ?_
    have hr := adjoinInductionMem_2 v u p D h (f z : K) (f z).2
    rw [Subalgebra.smul_def, smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have e1 := hr.1.mul ((hz z hzZ).2 a)
    have e2 := (hz z hzZ).1.mul (hr.2 a)
    simp only [zero_add, add_zero] at e1 e2
    exact e1.add e2
  refine ⟨c, fun a g hg => ?_⟩
  obtain ⟨s, hs1, hsi, hDescFactorial_5⟩ := isIntegralIdentity (Fin.cons u p : Fin (t + 1) → K) hH hg
  have hs0 : s ≠ 0 := by
    intro e; rw [e, map_zero] at hs1; exact zero_ne_one hs1
  have hsg := hint _ hDescFactorial_5 a
  have boundedDegree_140 := hint _ hsi a
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hsg
  have e3Impl : v.WithTopCondition (s * D a g) (0 + -(c : ℤ)) := by
    have : s * D a g = (s * D a g + g * D a s) - g * D a s := by ring
    rw [this, zero_add]
    have e4 := hg.mul boundedDegree_140
    rw [zero_add] at e4
    exact hsg.intermediateFieldGt e4
  refine PlaceImpl.WithTopCondition.aInProof e3Impl ?_
  rw [zero_add, v.algebraMapIff_3, hs1]
  exact lt_irrefl 1

theorem xMemValuationSubring (v : PlaceImpl k K) (x : K) (hx : v.WithTopCondition x 0) : x ∈ valuationSubringInProof_12 v := by
  rw [PlaceImpl.valuationIff_10] at hx
  exact (Valuation.mem_valuationSubring_iff _ _).2 hx

theorem polynomialIdentityEqIsLocalRing_18 (v : PlaceImpl k K) (x : K) (hx : x ∈ valuationSubringInProof_12 v) :
    polynomialIdentity v x = IsLocalRing.residue (valuationSubringInProof_12 v) ⟨x, hx⟩ := by
  simp [polynomialIdentity, hx]

theorem gNeEval [Algebra.EssFiniteType k K] (ht : Algebra.trdeg k K = (t + 1 : ℕ)) (v : PlaceImpl k K)
    (u : K) (p : Fin t → K) (D : Fin (t + 1) → Derivation k K K) (h : frameInProof v u p D) (x : K) (hx : v.WithTopCondition x 0) :
    ∃ G : Polynomial (MvPolynomial (Fin t) k), G ≠ 0 ∧
      G.eval₂ (MvPolynomial.aeval fun a => polynomialIdentity v (p a)).toRingHom (polynomialIdentity v x) = 0 := by
  set T : Fin (t + 1) → K := Fin.cons u p with hT
  have hu1 : v.WithTopCondition u 1 := (v.valuationIdentityIff_4.2 (Or.inr (by rw [h.ord])))
  have hb : IsTranscendenceBasis k T := isTranscendenceBasisCons ht (by rw [h.ord]; exact one_ne_zero) h.ge h.ind
  have := finiteDimensionalAdjoin_5 T hb
  have hH := consInProof_30 ht v u p D h
  set ψ : MvPolynomial (Fin t) k →ₐ[k] MeasureSubgroupEquivCondition v := MvPolynomial.aeval fun a => polynomialIdentity v (p a) with hψ
  have hinj : Function.Injective ψ := (algebraicIndependent_iff_injective_aeval).1 h.ind
  set A := Algebra.adjoin k (Set.range T) with hA
  have hPowEqLeCeil_7 : ∀ a ∈ A, v.WithTopCondition a 0 := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [hT] using hu1.mono (by norm_num)
      · simpa [hT] using h.ge j
    | algebraMap c => exact v.algebraMapInProof_4 c
    | add a b _ _ ha hb => exact ha.add hb
    | mul a b _ _ ha hb => simpa using ha.mul hb

  have hmem : ∀ a : A, (a : K) ∈ valuationSubringInProof_12 v := fun a => xMemValuationSubring v a (hPowEqLeCeil_7 a a.2)
  let f : A →+* valuationSubringInProof_12 v := (A.val.toRingHom).codRestrict (valuationSubringInProof_12 v) hmem
  let ρ : A →+* MeasureSubgroupEquivCondition v := (IsLocalRing.residue (valuationSubringInProof_12 v)).comp f
  have hρ : ∀ a : A, ρ a = polynomialIdentity v a := fun a => (polynomialIdentityEqIsLocalRing_18 v a (hmem a)).symm
  have hrange : ∀ a : A, ρ a ∈ ψ.range := by
    rintro ⟨a, ha⟩
    rw [hρ]
    induction ha using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      refine Fin.cases ?_ (fun j => ?_) i
      · have : polynomialIdentity v u = 0 := (polynomialIdentityIff_8 v u (hu1.mono (by norm_num))).1 hu1
        simp [hT, this]
      · exact ⟨MvPolynomial.X j, by simp [hψ, hT]⟩
    | algebraMap c =>
      refine ⟨MvPolynomial.C c, ?_⟩
      rw [polynomialIdentityEqIsLocalRing_18 v _ (algebraMapMembership v c)]
      simp [hψ]
      rfl
    | add a b ha' hb' ha hb =>
      have e : polynomialIdentity v (a + b) = polynomialIdentity v a + polynomialIdentity v b := by
        rw [polynomialIdentityEqIsLocalRing_18 v _ (xMemValuationSubring v _ (hPowEqLeCeil_7 _ (A.add_mem ha' hb'))),
          polynomialIdentityEqIsLocalRing_18 v a (xMemValuationSubring v _ (hPowEqLeCeil_7 _ ha')),
          polynomialIdentityEqIsLocalRing_18 v b (xMemValuationSubring v _ (hPowEqLeCeil_7 _ hb')), ← map_add]
        rfl
      rw [e]; exact ψ.range.add_mem ha hb
    | mul a b ha' hb' ha hb =>
      have e : polynomialIdentity v (a * b) = polynomialIdentity v a * polynomialIdentity v b := by
        rw [polynomialIdentityEqIsLocalRing_18 v _ (xMemValuationSubring v _ (hPowEqLeCeil_7 _ (A.mul_mem ha' hb'))),
          polynomialIdentityEqIsLocalRing_18 v a (xMemValuationSubring v _ (hPowEqLeCeil_7 _ ha')),
          polynomialIdentityEqIsLocalRing_18 v b (xMemValuationSubring v _ (hPowEqLeCeil_7 _ hb')), ← map_mul]
        rfl
      rw [e]; exact ψ.range.mul_mem ha hb

  let ρ' : A →+* ψ.range := ρ.codRestrict ψ.range hrange
  have hint : ∀ z, v.WithTopCondition z 0 → IsIntegral A z → IsIntegral ψ.range (polynomialIdentity v z) := by
    intro z hz ⟨P, hSubringGtMvPolynomial, hP⟩
    have hzmImpl := xMemValuationSubring v z hz
    refine ⟨P.map ρ', hSubringGtMvPolynomial.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have e1 : (algebraMap ψ.range (MeasureSubgroupEquivCondition v)).comp ρ' = (IsLocalRing.residue (valuationSubringInProof_12 v)).comp f := by
      ext a; rfl
    have e2 : P.eval₂ f ⟨z, hzmImpl⟩ = 0 := by
      apply Subtype.ext
      have := Polynomial.hom_eval₂ P f (SubringClass.subtype (valuationSubringInProof_12 v)) ⟨z, hzmImpl⟩
      simp only [SubringClass.coe_subtype] at this
      have e3Impl : (SubringClass.subtype (valuationSubringInProof_12 v)).comp f = algebraMap A K := by ext a; rfl
      rw [this, e3Impl, hP]
      rfl
    rw [e1, polynomialIdentityEqIsLocalRing_18 v z hzmImpl, ← Polynomial.hom_eval₂, e2, map_zero]
  obtain ⟨s, hs1, hsi, hAlgOfSizeIdentity_9⟩ := isIntegralIdentity T hH hx
  have hs0 : v.WithTopCondition s 0 := v.valuationIff_10.2 (le_of_eq hs1)
  have hSqrtEqSqrtPos_2 : v.WithTopCondition (s * x) 0 := by simpa using hs0.mul hx
  have hrs : polynomialIdentity v s ≠ 0 := by
    intro e
    have h1 := (polynomialIdentityIff_8 v s hs0).2 e
    rw [v.algebraMapIff_3, hs1] at h1
    exact lt_irrefl _ h1
  have hmul : polynomialIdentity v (s * x) = polynomialIdentity v s * polynomialIdentity v x := by
    rw [polynomialIdentityEqIsLocalRing_18 v _ (xMemValuationSubring v _ hSqrtEqSqrtPos_2), polynomialIdentityEqIsLocalRing_18 v s (xMemValuationSubring v _ hs0),
      polynomialIdentityEqIsLocalRing_18 v x (xMemValuationSubring v _ hx), ← map_mul]
    rfl
  have halg : IsAlgebraic ψ.range (polynomialIdentity v x) :=
    IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hrs) (hint s hs0 hsi).isAlgebraic
      (hmul ▸ (hint _ hSqrtEqSqrtPos_2 hAlgOfSizeIdentity_9).isAlgebraic)
  obtain ⟨G, hG0Impl, logSc⟩ := halg
  let e := AlgEquiv.ofInjective ψ hinj
  refine ⟨G.map e.symm.toAlgHom.toRingHom, (Polynomial.map_ne_zero_iff e.symm.injective).2 hG0Impl, ?_⟩
  rw [Polynomial.eval₂_map]
  have e4 : ψ.toRingHom.comp e.symm.toAlgHom.toRingHom = algebraMap ψ.range (MeasureSubgroupEquivCondition v) := by
    ext w
    show ψ (e.symm w) = (w : MeasureSubgroupEquivCondition v)
    rw [← AlgEquiv.ofInjective_apply ψ hinj, AlgEquiv.apply_symm_apply]
  rw [e4, ← Polynomial.aeval_def, logSc]

theorem coeffMemAdjoin [Algebra.EssFiniteType k K] (ht : Algebra.trdeg k K = (t + 1 : ℕ)) (v : PlaceImpl k K)
    (u : K) (p : Fin t → K) (D : Fin (t + 1) → Derivation k K K) (h : frameInProof v u p D) (x : K) (hx : v.WithTopCondition x 0) :
    ∃ f : Polynomial K, (∀ i, f.coeff i ∈ Algebra.adjoin k (Set.range p)) ∧ v.WithTopCondition (f.eval x) 1 ∧
      ¬ v.WithTopCondition (f.derivative.eval x) 1 := by
  obtain ⟨G, hG, hG0Impl⟩ := gNeEval ht v u p D h x hx
  have hinj : Function.Injective (MvPolynomial.aeval fun a => polynomialIdentity v (p a) : MvPolynomial (Fin t) k →ₐ[k] MeasureSubgroupEquivCondition v) :=
    algebraicIndependent_iff_injective_aeval.1 h.ind
  obtain ⟨G', h1, h2⟩ := evalEqDerivative_8 (MvPolynomial.aeval fun a => polynomialIdentity v (p a)).toRingHom hinj _ G hG hG0Impl
  refine ⟨G'.map (MvPolynomial.aeval p).toRingHom, fun i => ?_, ?_, ?_⟩
  · rw [Polynomial.coeff_map, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨_, rfl⟩
  · obtain ⟨e1, e2⟩ := mvPolynomialEqEval_39 v p h.ge G' x hx
    exact (polynomialIdentityIff_8 v _ e1).2 (e2.trans h1)
  · rw [Polynomial.derivative_map]
    obtain ⟨e1, e2⟩ := mvPolynomialEqEval_39 v p h.ge (Polynomial.derivative G') x hx
    rw [polynomialIdentityIff_8 v _ e1, e2]
    exact h2

theorem hcoefOrdMap (v : PlaceImpl k K) (u : K) (p : Fin t → K) (D : Fin (t + 1) → Derivation k K K)
    (h : frameInProof v u p D) (hres : ∀ x, v.WithTopCondition x 0 → ∃ f : Polynomial K, (∀ i, f.coeff i ∈ Algebra.adjoin k (Set.range p)) ∧
      v.WithTopCondition (f.eval x) 1 ∧ ¬ v.WithTopCondition (f.derivative.eval x) 1) (c : ℕ)
    (hc : ∀ a g, v.WithTopCondition g 0 → v.WithTopCondition (D a g) (-((c + 1 : ℕ) : ℤ))) : ∀ a g, v.WithTopCondition g 0 → v.WithTopCondition (D a g) (-(c : ℤ)) := by
  intro a x hx
  obtain ⟨f, hcoefImpl, h1, h2⟩ := hres x hx
  have hu0 : u ≠ 0 := fun e => by have := h.ord; rw [e, v.valuationEqWithZero] at this; exact zero_ne_one this
  have hPointSubmoduleEqBy : ∀ i, v.WithTopCondition (D a (f.coeff i)) 0 := fun i =>
    (adjoinInductionMem_2 v u p D h _ (Algebra.adjoin_mono (by
      rintro _ ⟨j, rfl⟩; exact ⟨j.succ, Fin.cons_succ _ _ _⟩) (hcoefImpl i))).2 a
  set y := f.eval x / u with hy
  have hfy : f.eval x = u * y := by rw [hy, mul_div_cancel₀ _ hu0]
  have hy0 : v.WithTopCondition y 0 := by
    refine PlaceImpl.WithTopCondition.aInProof (m := 1) (n := 0) (by rw [← hfy]; simpa using h1) ?_
    rw [v.valuationIff_3 hu0, h.ord]; norm_num
  have hS : v.WithTopCondition (f.sum fun i b => x ^ i * D a b) 0 := by
    refine PlaceImpl.WithTopCondition.mprInProof fun i _ => ?_
    simpa using (by simpa using hx.pow i : v.WithTopCondition (x ^ i) 0).mul (hPointSubmoduleEqBy i)
  have hValuationEqOne : v.WithTopCondition (D a u) 0 := by
    have := h.dual a 0
    rw [Fin.cons_zero] at this
    rw [this]; split_ifs
    · exact v.nonunitsIff
    · exact v.genInProof_2 0
  have hDf : v.WithTopCondition (D a (f.eval x)) (-(c : ℤ)) := by
    rw [hfy, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    refine PlaceImpl.WithTopCondition.add ?_ ((by simpa using hy0.mul hValuationEqOne : v.WithTopCondition (y * D a u) 0).mono (by omega))
    have := (v.valuationIdentity_16 u).mul (hc a y hy0)
    rw [h.ord] at this
    exact this.mono (by push_cast; omega)
  have hprodImpl : v.WithTopCondition (f.derivative.eval x * D a x) (0 + -(c : ℤ)) := by
    have e : f.derivative.eval x * D a x = D a (f.eval x) - f.sum fun i b => x ^ i * D a b := by
      rw [evalEqSum_19]; ring
    rw [e, zero_add]
    exact hDf.intermediateFieldGt (hS.mono (by omega))
  exact PlaceImpl.WithTopCondition.aInProof hprodImpl (by simpa using h2)

theorem frameInProof.comapBound [Algebra.EssFiniteType k K] (ht : Algebra.trdeg k K = (t + 1 : ℕ)) {v : PlaceImpl k K} {u : K}
    {p : Fin t → K} {D} (h : frameInProof v u p D) : DifferentiableOnIccCondition v D := by
  obtain ⟨c, hc⟩ := existsOrdOneNeZero ht v u p D h
  have hres := coeffMemAdjoin ht v u p D h
  have key : ∀ n : ℕ, (∀ a g, v.WithTopCondition g 0 → v.WithTopCondition (D a g) (-(n : ℤ))) → DifferentiableOnIccCondition v D := by
    intro n
    induction n with
    | zero => intro hn a g hg; simpa using hn a g hg
    | succ n ih => intro hn; exact ih (hcoefOrdMap v u p D h hres n hn)
  exact key c hc
theorem powIdentity_807 (V : Derivation k K K) (u : K) (hu : u ≠ 0) (hOneIdentity_15 : V u = 1) (n : ℤ) :
    V (u ^ n) = (n : K) * u ^ (n - 1) := by
  cases n with
  | ofNat m =>
    cases m with
    | zero => simp
    | succ m =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, Derivation.leibniz_pow, hOneIdentity_15]
      have : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℕ) := by omega
      rw [this, zpow_natCast]
      simp [nsmul_eq_mul]
  | negSucc m =>
    have : Int.negSucc m - 1 = Int.negSucc (m + 1) := by omega
    rw [this, zpow_negSucc, zpow_negSucc, Derivation.leibniz_inv, Derivation.leibniz_pow, hOneIdentity_15]
    simp only [smul_eq_mul, nsmul_eq_mul, mul_one, Int.cast_negSucc]
    have hm : u ^ (m + 1) ≠ 0 := pow_ne_zero _ hu
    field_simp
    push_cast
    ring

theorem addNeValuationIdentity_4 (v : PlaceImpl k K) (a b : K) (ha : a ≠ 0) (ha0 : v.valuationIdentity a = 0) (hb : v.WithTopCondition b 1) :
    a + b ≠ 0 ∧ v.valuationIdentity (a + b) = 0 := by
  have h1 : ¬ v.WithTopCondition (a + b) 1 := by
    intro h
    have := h.intermediateFieldGt hb
    rw [add_sub_cancel_right, v.valuationIff_3 ha] at this
    omega
  have hNeInProof : a + b ≠ 0 := fun e => h1 (by rw [e]; exact v.genInProof_2 1)
  have h0 : v.WithTopCondition (a + b) 0 := ((v.valuationIff_3 ha).2 (by omega)).add (hb.mono (by omega))
  refine ⟨hNeInProof, ?_⟩
  rw [v.valuationIff_3 hNeInProof] at h0 h1
  omega
theorem valuationIdentityDistinct_10 {v : PlaceImpl k K} {V : Derivation k K K} (hV : ∀ g, v.WithTopCondition g 0 → v.WithTopCondition (V g) 0) {u g : K} (hu : v.valuationIdentity u = 1)
    (hOneIdentity_15 : V u = 1) (hg : v.valuationIdentity g ≠ 0) : V g ≠ 0 ∧ v.valuationIdentity (V g) = v.valuationIdentity g - 1 := by
  have : CharZero K := (RingHom.charZero_iff (algebraMap k K).injective).1 inferInstance
  have hu0 : u ≠ 0 := fun e => by rw [e, v.valuationEqWithZero] at hu; exact absurd hu (by norm_num)
  have hg0 : g ≠ 0 := fun e => hg (by rw [e, v.valuationEqWithZero])
  set n := v.valuationIdentity g with hn
  have hunImpl : u ^ n ≠ 0 := zpow_ne_zero _ hu0
  set w := g / u ^ n with hw
  have hw0 : w ≠ 0 := div_ne_zero hg0 hunImpl
  have hwo : v.valuationIdentity w = 0 := by
    rw [hw, v.valuationIdentityIdentity_2 hg0 hunImpl, v.valuationIdentityIdentity, hu]; ring
  have hEvalEqZero : g = u ^ n * w := by rw [hw]; field_simp
  have hVg : V g = u ^ (n - 1) * (n * w + u * V w) := by
    rw [hEvalEqZero, Derivation.leibniz, powIdentity_807 V u hu0 hOneIdentity_15 n, smul_eq_mul, smul_eq_mul]
    have : u ^ n = u ^ (n - 1) * u := by
      rw [← zpow_add_one₀ hu0]; ring_nf
    rw [this]; ring
  have hNatDegreeNeCastNeZero : (n : K) ≠ 0 := Int.cast_ne_zero.2 hg
  have hMulNeMulNeZero_6 : (n : K) * w ≠ 0 := mul_ne_zero hNatDegreeNeCastNeZero hw0
  have hLe_49 : v.valuationIdentity ((n : K) * w) = 0 := by
    rw [v.orderIdentity_2 hNatDegreeNeCastNeZero hw0, hwo]
    have : (n : K) = algebraMap k K (n : k) := by simp
    rw [this, v.algebraMapEqZero]; simp
  have hb : v.WithTopCondition (u * V w) 1 := by
    have h1 : v.WithTopCondition u 1 := by have := v.valuationIdentity_16 u; rwa [hu] at this
    have h2 : v.WithTopCondition (V w) 0 := hV w ((v.valuationIff_3 hw0).2 (by omega))
    simpa using h1.mul h2
  obtain ⟨hc0, hcoImpl⟩ := addNeValuationIdentity_4 v _ _ hMulNeMulNeZero_6 hLe_49 hb
  have hp : u ^ (n - 1) ≠ 0 := zpow_ne_zero _ hu0
  refine ⟨by rw [hVg]; exact mul_ne_zero hp hc0, ?_⟩
  rw [hVg, v.orderIdentity_2 hp hc0, hcoImpl, v.valuationIdentityIdentity, hu]; ring
theorem mulIdentity_1251 {D D' : Fin τ → Derivation k K K} {s : Fin τ → K} (h : ∀ a x, D a x = ∑ b, D a (s b) * D' b x)
    (y : Fin τ → K) : arithmeticEqMvPolynomial D y = arithmeticEqMvPolynomial D s * arithmeticEqMvPolynomial D' y := by
  unfold arithmeticEqMvPolynomial
  rw [← Matrix.det_mul]
  congr 1
  ext a b
  simp only [Matrix.of_apply, Matrix.mul_apply, h a (y b)]
open Polynomial in
theorem aevalIdentity_435 (A : Subalgebra k K) (E : Derivation k K K) (hE : ∀ a : A, E (a : K) = 0) (x : K)
    (p : A[X]) : E (aeval x p) = aeval x (derivative p) * E x := by
  induction p using Polynomial.induction_on with
  | C a => simp [hE]
  | add p q hp hq => simp [hp, hq, add_mul]
  | monomial n a h =>
    have e1 : aeval x (Polynomial.C a * Polynomial.X ^ (n + 1)) = (a : K) * x ^ (n + 1) := by simp
    rw [e1, Derivation.leibniz, Derivation.leibniz_pow, hE]
    simp [derivative_C_mul_X_pow]
    ring

open Polynomial in
theorem valueEqZero_1111 (A : Subalgebra k K) (E : Derivation k K K) (hE : ∀ a : A, E (a : K) = 0) {x : K}
    (hx : IsAlgebraic A x) : E x = 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨p, hp0, hpx⟩ := hx
  suffices H : ∀ n, ∀ q : A[X], q.natDegree = n → q ≠ 0 → aeval x q = 0 → E x = 0 from H _ p rfl hp0 hpx
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro q hqnImpl hq0Impl evalDerivative_2
    by_cases hd : aeval x (derivative q) = 0
    · by_cases hq' : derivative q = 0
      · exfalso
        have h0 : q.natDegree = 0 := Polynomial.derivative_eq_zero.mp hq'
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at evalDerivative_2 hq0Impl
        simp only [Polynomial.aeval_C] at evalDerivative_2
        apply hq0Impl
        have hc : q.coeff 0 = 0 := (FaithfulSMul.algebraMap_injective A K) (by rw [evalDerivative_2, map_zero])
        rw [hc, Polynomial.C_0]
      · have hlt : (derivative q).natDegree < n := by
          rw [← hqnImpl]
          apply natDegree_derivative_lt
          intro h0
          exact hq' (derivative_of_natDegree_zero h0)
        exact ih _ hlt _ rfl hq' hd
    · have := aevalIdentity_435 A E hE x q
      rw [evalDerivative_2, map_zero] at this
      exact (mul_eq_zero.mp this.symm).resolve_left hd
theorem matrixNeZero_11 {D : Fin τ → Derivation k K K} {s s' : Fin τ → K} (h : ∀ a b, D a (s b) = if a = b then 1 else 0)
    (hs' : IsTranscendenceBasis k s') : arithmeticEqMvPolynomial D s' ≠ 0 := by
  classical
  intro h0
  unfold arithmeticEqMvPolynomial at h0
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  have hE : ∀ x, (∑ a, c a • D a) x = ∑ a, c a * D a x := by
    intro x
    have key : ∀ S : Finset (Fin τ), (∑ a ∈ S, c a • D a) x = ∑ a ∈ S, c a * D a x := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert i S hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi, Derivation.add_apply, Derivation.smul_apply, ih, smul_eq_mul]
    exact key Finset.univ
  have hSumIdentity_39 : ∀ b, (∑ a, c a • D a) (s' b) = 0 := by
    intro b
    rw [hE]
    have := congrFun hc b
    simpa [Matrix.vecMul, dotProduct] using this
  have hA : ∀ a : Algebra.adjoin k (Set.range s'), (∑ a, c a • D a) (a : K) = 0 := by
    intro a
    have := Derivation.eqOn_adjoin (D1 := ∑ a, c a • D a) (D2 := 0) (s := Set.range s')
      (by rintro _ ⟨b, rfl⟩; simp only [Derivation.zero_apply]; exact hSumIdentity_39 b) a.2
    simpa using this
  have halg := hs'.isAlgebraic
  apply hc0
  funext b
  have := valueEqZero_1111 _ _ hA (halg.isAlgebraic (s b))
  rw [hE] at this
  simpa [h] using this
theorem frameInProof.consIdentity_16 {v : PlaceImpl k K} {u : K} {p : Fin t → K} {D} (h : frameInProof v u p D) (x : K) :
    arithmeticEqMvPolynomial D (Fin.cons x p) = D 0 x := by
  have h0 : ∀ j : Fin t, D 0 (p j) = 0 := by
    intro j
    have hd := h.dual 0 j.succ
    simpa [(Fin.succ_ne_zero j).symm] using hd
  have hidImpl : (Matrix.of fun a b => D a ((Fin.cons x p : Fin (t + 1) → K) b)).submatrix Fin.succ
      (Fin.succAbove 0) = 1 := by
    ext a b
    have hd := h.dual a.succ b.succ
    simp only [Fin.cons_succ, Fin.succ_inj] at hd
    simp [Matrix.one_apply, hd]
  unfold arithmeticEqMvPolynomial
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, hidImpl]
  simp [h0]
theorem detInProof_13 {v : PlaceImpl k K} {n : ℕ} (M : Matrix (Fin n) (Fin n) K)
    (hM : ∀ a b, v.WithTopCondition (M a b) 0) : v.WithTopCondition M.det 0 := by
  let M' : Matrix (Fin n) (Fin n) (valuationSubringInProof_12 v) := fun a b =>
    ⟨M a b, (Valuation.mem_valuationSubring_iff _ _).2 (v.valuationIff_10.1 (hM a b))⟩
  have h1 : ((valuationSubringInProof_12 v).subtype).mapMatrix M' = M := by
    ext a b; rfl
  have h2 := RingHom.map_det (valuationSubringInProof_12 v).subtype M'
  rw [h1] at h2
  rw [v.valuationIff_10, ← h2]
  exact (Valuation.mem_valuationSubring_iff _ _).1 (M'.det).2
theorem frameInProof.consNeValuationIdentity [Algebra.EssFiniteType k K] (ht : Algebra.trdeg k K = (t + 1 : ℕ)) {v : PlaceImpl k K} {u u' : K}
    {p p' : Fin t → K} {D} (h : frameInProof v u p D) (hu : v.valuationIdentity u' ≠ 0) (hp : ∀ a, v.WithTopCondition (p' a) 0)
    (hi : AlgebraicIndependent k fun a => polynomialIdentity v (p' a)) :
    arithmeticEqMvPolynomial D (Fin.cons u' p') ≠ 0 ∧ v.valuationIdentity (arithmeticEqMvPolynomial D (Fin.cons u' p')) = v.valuationIdentity u' - 1 := by
  classical
  have hu1 : v.valuationIdentity u ≠ 0 := by rw [h.ord]; norm_num
  have hs' : IsTranscendenceBasis k (Fin.cons u p' : Fin (t + 1) → K) := isTranscendenceBasisCons ht hu1 hp hi
  have hs : IsTranscendenceBasis k (Fin.cons u p : Fin (t + 1) → K) := isTranscendenceBasisCons ht hu1 h.ge h.ind
  obtain ⟨D', hD'⟩ := isIntegralDistinct_2 hs'
  have h' : frameInProof v u p' D' := ⟨h.ord, hp, hi, hD'⟩
  have hK : DifferentiableOnIccCondition v D := frameInProof.comapBound ht h
  have hK' : DifferentiableOnIccCondition v D' := frameInProof.comapBound ht h'
  have e1 : arithmeticEqMvPolynomial D (Fin.cons u' p') = arithmeticEqMvPolynomial D (Fin.cons u p') * D' 0 u' := by
    rw [← frameInProof.consIdentity_16 h' u']
    exact mulIdentity_1251 (fun a x => (derivationEqSum_3 hs' hD').2 (D a) x) _
  have e2 : arithmeticEqMvPolynomial D' (Fin.cons u p') = arithmeticEqMvPolynomial D' (Fin.cons u p) * arithmeticEqMvPolynomial D (Fin.cons u p') :=
    mulIdentity_1251 (fun a x => (derivationEqSum_3 hs h.dual).2 (D' a) x) _
  have e3Impl : arithmeticEqMvPolynomial D' (Fin.cons u p') = 1 := by
    rw [frameInProof.consIdentity_16 h' u]; simpa using hD' 0 0
  have hu0 : v.WithTopCondition u 0 := v.valuationIdentityIff_4.2 (Or.inr (by rw [h.ord]; norm_num))
  have hy : ∀ b, v.WithTopCondition ((Fin.cons u p' : Fin (t + 1) → K) b) 0 := fun b => by
    refine Fin.cases ?_ ?_ b <;> simp [hu0, hp]
  have hy2 : ∀ b, v.WithTopCondition ((Fin.cons u p : Fin (t + 1) → K) b) 0 := fun b => by
    refine Fin.cases ?_ ?_ b <;> simp [hu0, h.ge]
  have g1 : v.WithTopCondition (arithmeticEqMvPolynomial D (Fin.cons u p')) 0 := by
    unfold arithmeticEqMvPolynomial
    exact detInProof_13 _ fun a b => by simpa using hK a _ (hy b)
  have g2 : v.WithTopCondition (arithmeticEqMvPolynomial D' (Fin.cons u p)) 0 := by
    unfold arithmeticEqMvPolynomial
    exact detInProof_13 _ fun a b => by simpa using hK' a _ (hy2 b)
  have e4 : arithmeticEqMvPolynomial D' (Fin.cons u p) * arithmeticEqMvPolynomial D (Fin.cons u p') = 1 := e2.symm.trans e3Impl
  have hm0 : arithmeticEqMvPolynomial D (Fin.cons u p') ≠ 0 := right_ne_zero_of_mul_eq_one e4
  have hCastNeZeroDistinct : arithmeticEqMvPolynomial D' (Fin.cons u p) ≠ 0 := left_ne_zero_of_mul_eq_one e4
  have oneMemPow := congrArg v.valuationIdentity e4
  rw [v.orderIdentity_2 hCastNeZeroDistinct hm0, v.valuationIdentityIffExp] at oneMemPow
  have powBoundInProof := (v.valuationIff_3 hm0).1 g1
  have oneBound := (v.valuationIff_3 hCastNeZeroDistinct).1 g2
  have hm : v.valuationIdentity (arithmeticEqMvPolynomial D (Fin.cons u p')) = 0 := by omega
  have hd := valuationIdentityDistinct_10 (V := D' 0) (fun g hg => hK' 0 g hg) h.ord (by simpa using hD' 0 0) hu
  refine ⟨?_, ?_⟩
  · rw [e1]; exact mul_ne_zero hm0 hd.1
  · rw [e1, v.orderIdentity_2 hm0 hd.1, hm, hd.2]; ring
theorem yMembership_28 (E : IntermediateField k K) (s : Set K) (hs : s ⊆ E)
    (V : Derivation k K K) (hV : ∀ x ∈ s, V x ∈ E) (y : K) (hy : y ∈ adjoin k s) :
    y ∈ E ∧ V y ∈ E := by
  induction hy using IntermediateField.adjoin_induction with
  | mem x hx => exact ⟨hs hx, hV x hx⟩
  | algebraMap c => exact ⟨E.algebraMap_mem c, by rw [V.map_algebraMap]; exact zero_mem _⟩
  | add x y _ _ h1 h2 => exact ⟨add_mem h1.1 h2.1, by rw [map_add]; exact add_mem h1.2 h2.2⟩
  | inv x _ h1 =>
    refine ⟨inv_mem h1.1, ?_⟩
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem h1.1) 2)) h1.2
  | mul x y _ _ h1 h2 =>
    refine ⟨mul_mem h1.1 h2.1, ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem h1.1 h2.2) (mul_mem h2.1 h1.2)

theorem polynomialMembership_12 (E : IntermediateField k K) (s : Set K) (hs : s ⊆ E)
    (V : Derivation k K K) (hV : ∀ x ∈ s, V x ∈ E) (x : K) (hx : x ∈ E)
    (q : Polynomial (adjoin k s)) :
    Polynomial.aeval x q ∈ E ∧
      V (Polynomial.aeval x q) - Polynomial.aeval x (Polynomial.derivative q) * V x ∈ E := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    refine ⟨by rw [map_add]; exact add_mem hp.1 hq.1, ?_⟩
    have : V (Polynomial.aeval x (p + q)) - Polynomial.aeval x (Polynomial.derivative (p + q)) * V x
        = (V (Polynomial.aeval x p) - Polynomial.aeval x (Polynomial.derivative p) * V x)
          + (V (Polynomial.aeval x q) - Polynomial.aeval x (Polynomial.derivative q) * V x) := by
      simp only [map_add]; ring
    rw [this]; exact add_mem hp.2 hq.2
  | monomial n a =>
    have ha := yMembership_28 E s hs V hV (a : K) a.2
    have e1 : Polynomial.aeval x (Polynomial.monomial n a) = (a : K) * x ^ n := by
      rw [Polynomial.aeval_monomial]; rfl
    have e2 : Polynomial.aeval x (Polynomial.derivative (Polynomial.monomial n a))
        = (a : K) * (n : K) * x ^ (n - 1) := by
      rw [Polynomial.derivative_monomial, Polynomial.aeval_monomial, map_mul, map_natCast]; rfl
    refine ⟨by rw [e1]; exact mul_mem ha.1 (pow_mem hx n), ?_⟩
    have e3Impl : V (Polynomial.aeval x (Polynomial.monomial n a))
        - Polynomial.aeval x (Polynomial.derivative (Polynomial.monomial n a)) * V x
        = x ^ n * V (a : K) := by
      rw [e1, e2, Derivation.leibniz, Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul]; ring
    rw [e3Impl]; exact mul_mem (pow_mem hx n) ha.2

theorem eMembership_15 (E : IntermediateField k K) (s : Set K) (hs : s ⊆ E)
    (hE : ∀ x ∈ E, IsAlgebraic (adjoin k s) x)
    (V : Derivation k K K) (hV : ∀ x ∈ s, V x ∈ E) (x : K) (hx : x ∈ E) : V x ∈ E := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : CharZero (adjoin k s) := charZero_of_injective_algebraMap (algebraMap k (adjoin k s)).injective
  have hint : IsIntegral (adjoin k s) x := (hE x hx).isIntegral
  set p := minpoly (adjoin k s) x
  have hsep : p.Separable := (minpoly.irreducible hint).separable
  have h0 : Polynomial.aeval x p = 0 := minpoly.aeval _ _
  have hd := hsep.aeval_derivative_ne_zero h0
  have hP := polynomialMembership_12 E s hs V hV x hx p
  have hQ := (polynomialMembership_12 E s hs V hV x hx (Polynomial.derivative p)).1
  rw [h0, V.map_zero, zero_sub] at hP
  have : V x = -(-(Polynomial.aeval x (Polynomial.derivative p) * V x)) / Polynomial.aeval x (Polynomial.derivative p) := by
    field_simp
  rw [this]
  exact div_mem (neg_mem hP.2) hQ

theorem powerSeriesIdentity_2 (E : IntermediateField k K) (s : Set K) (hs : s ⊆ E) (hE : ∀ x ∈ E, IsAlgebraic (adjoin k s) x)
    (V : Derivation k K K) (hV : ∀ x ∈ s, V x ∈ E) : ∃ V' : Derivation k E E, ∀ x, (V' x : K) = V x := by
  have key : ∀ x : E, V x ∈ E := fun x => eMembership_15 E s hs hE V hV x x.2
  refine ⟨{
      toFun := fun x => ⟨V x, key x⟩
      map_add' := fun x y => by ext; simp
      map_smul' := fun c x => by ext; simp
      map_one_eq_zero' := by ext; simp
      leibniz' := fun a b => by ext; simp [Derivation.leibniz] }, fun x => rfl⟩
theorem valueEqZero_1017 (s : Set K) (V : Derivation k K K) (hV : ∀ x ∈ s, V x = 0) {y : K}
    (hy : y ∈ adjoin k s) : V y = 0 := by
  induction hy using IntermediateField.adjoin_induction with
  | mem x hx => exact hV x hx
  | algebraMap x => exact V.map_algebraMap x
  | add x y _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
  | inv x _ h => rw [Derivation.leibniz_inv, h, smul_zero]
  | mul x y _ _ h1 h2 => rw [Derivation.leibniz, h1, h2, smul_zero, smul_zero, add_zero]

theorem polynomialIdentity_151 (F : IntermediateField k K) (V : Derivation k K K) (hF : ∀ y ∈ F, V y = 0)
    (x : K) (q : Polynomial F) :
    V (Polynomial.aeval x q) = Polynomial.aeval x (Polynomial.derivative q) * V x := by
  induction q using Polynomial.induction_on' with
  | add p q h1 h2 => simp only [map_add, h1, h2, add_mul]
  | monomial n a =>
    have ha : V (algebraMap F K a) = 0 := hF _ a.2
    rw [Polynomial.derivative_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
      Derivation.leibniz, Derivation.leibniz_pow, ha, smul_zero, add_zero]
    simp only [IntermediateField.algebraMap_apply, smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring

theorem valueEqZero_1314 (s : Set K) (V : Derivation k K K) (hV : ∀ x ∈ s, V x = 0) {x : K} (hx : IsAlgebraic (adjoin k s) x) :
    V x = 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  set F := adjoin k s
  have hF : ∀ y ∈ F, V y = 0 := fun y hy => valueEqZero_1017 s V hV hy
  have hint : IsIntegral F x := hx.isIntegral
  have hsep : (minpoly F x).Separable := (minpoly.irreducible hint).separable
  have h0 : Polynomial.aeval x (minpoly F x) = 0 := minpoly.aeval F x
  have hd := hsep.aeval_derivative_ne_zero h0
  have := polynomialIdentity_151 F V hF x (minpoly F x)
  rw [h0, map_zero] at this
  exact (mul_eq_zero.mp this.symm).resolve_left hd
theorem powIdentity_472 (D : Derivation k K K) (Δ x : K) (m : ℕ) :
    Δ ^ (m + 2) * D x = Δ * (Δ * D (Δ ^ m * x)) - (m : K) * (Δ * D Δ) * (Δ ^ m * x) := by
  rw [Derivation.leibniz, Derivation.leibniz_pow]
  rcases m with _ | m
  · simp
    ring
  · simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    push_cast
    ring

theorem powMemB (B : Subalgebra k K) (D : ι → Derivation k K K) {Δ : K} (hΔ : Δ ∈ B) (h : ∀ a, ∀ g ∈ B, Δ * D a g ∈ B)
    (l : List ι) {g : K} (hg : g ∈ B) : Δ ^ (2 * l.length) * aevalEqPolynomial D l g ∈ B := by
  induction l with
  | nil => simpa [aevalEqPolynomial] using hg
  | cons a l ih =>
    have e : aevalEqPolynomial D (a :: l) g = D a (aevalEqPolynomial D l g) := rfl
    rw [e, List.length_cons, show 2 * (l.length + 1) = 2 * l.length + 2 by ring, powIdentity_472]
    exact B.sub_mem (B.mul_mem hΔ (h a _ ih)) (B.mul_mem (B.mul_mem (Subalgebra.natCast_mem B _) (h a Δ hΔ)) ih)
theorem submoduleEqTop_46 {i : ℕ} (D : Fin t → Derivation k K K) (V : Set K) (h : ∀ a : (Fin t →₀ ℕ) →₀ K,
    (∀ α ∈ a.support, α.degree ≤ i) → (∀ g ∈ V, (a.sum fun α r => r * aevalEqPolynomial D α.toMultiset.toList g) = 0) → a = 0) :
    Submodule.span K ((fun g : K => fun α : submoduleSubmoduleZMod t i => aevalEqPolynomial D α.1.toMultiset.toList g) '' V) = ⊤ := by
  classical
  set Φ : K → submoduleSubmoduleZMod t i → K := fun g α => aevalEqPolynomial D α.1.toMultiset.toList g with hΦ
  by_contra hNeInProof
  obtain ⟨x, hx⟩ : ∃ x : submoduleSubmoduleZMod t i → K, x ∉ Submodule.span K (Φ '' V) := by
    by_contra hc
    push Not at hc
    exact hNeInProof (Submodule.eq_top_iff'.2 hc)
  obtain ⟨f, hfx, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  set c : submoduleSubmoduleZMod t i → K := fun α => f (Pi.single α 1) with hc
  have hfc : ∀ y : submoduleSubmoduleZMod t i → K, f y = ∑ α, c α * y α := by
    intro y
    rw [LinearMap.pi_apply_eq_sum_univ f y]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [smul_eq_mul, mul_comm, hc]
    congr 2
    ext β
    simp [Pi.single_apply, eq_comm]
  let e : submoduleSubmoduleZMod t i → (Fin t →₀ ℕ) := fun α => α.1
  have he : Function.Injective e := fun α β hαβ => Subtype.ext hαβ
  let c' : submoduleSubmoduleZMod t i →₀ K := Finsupp.equivFunOnFinite.symm c
  have hc' : ∀ α, c' α = c α := fun α => rfl
  set a : (Fin t →₀ ℕ) →₀ K := Finsupp.mapDomain e c' with ha
  have hsum : ∀ g, (a.sum fun α r => r * aevalEqPolynomial D α.toMultiset.toList g) = f (Φ g) := by
    intro g
    rw [ha, Finsupp.sum_mapDomain_index_inj he, Finsupp.sum_fintype _ _ (by simp), hfc]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [hc']
  have hsupp : ∀ α ∈ a.support, α.degree ≤ i := by
    intro α hα
    have := Finsupp.mapDomain_support hα
    simp only [Finset.mem_image] at this
    obtain ⟨β, -, rfl⟩ := this
    exact β.2
  have hV : ∀ g ∈ V, (a.sum fun α r => r * aevalEqPolynomial D α.toMultiset.toList g) = 0 := by
    intro g hg
    rw [hsum]
    have : f (Φ g) ∈ Submodule.map f (Submodule.span K (Φ '' V)) :=
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨g, hg, rfl⟩)
    rw [hf] at this
    exact (Submodule.mem_bot K).1 this
  have h0 := h a hsupp hV
  have hc0 : c = 0 := by
    have h1 : c' = 0 := by
      apply Finsupp.mapDomain_injective he
      rw [← ha, h0, Finsupp.mapDomain_zero]
    funext α
    rw [← hc', h1]
    rfl
  apply hfx
  rw [hfc]
  simp [hc0]

theorem valueNeZero_364 {i : ℕ} (D : Fin t → Derivation k K K) (V : Set K) (h : ∀ a : (Fin t →₀ ℕ) →₀ K,
    (∀ α ∈ a.support, α.degree ≤ i) → (∀ g ∈ V, (a.sum fun α r => r * aevalEqPolynomial D α.toMultiset.toList g) = 0) → a = 0) :
    ∃ g : submoduleSubmoduleZMod t i → K, (∀ β, g β ∈ V) ∧ subInProof_6 D g ≠ 0 := by
  classical
  have hspanImpl := submoduleEqTop_46 D V h
  set Φ : K → submoduleSubmoduleZMod t i → K := fun g α => aevalEqPolynomial D α.1.toMultiset.toList g with hΦ
  obtain ⟨b, hbs, hbspanImpl, hli⟩ := exists_linearIndependent K (Φ '' V)
  have htop : ⊤ ≤ Submodule.span K (Set.range ((↑) : b → submoduleSubmoduleZMod t i → K)) := by
    rw [Subtype.range_coe, hbspanImpl, hspanImpl]
  let B := Module.Basis.mk hli htop
  let e : b ≃ submoduleSubmoduleZMod t i := B.indexEquiv (Pi.basisFun K (submoduleSubmoduleZMod t i))
  have hmem : ∀ β : submoduleSubmoduleZMod t i, ∃ g ∈ V, Φ g = (e.symm β).1 := fun β => hbs (e.symm β).2
  choose g hgV hSubtypeDistinct_6 using hmem
  refine ⟨g, hgV, ?_⟩
  have hcols : LinearIndependent K fun β => Φ (g β) := by
    have : (fun β => Φ (g β)) = (fun w : b => (w : submoduleSubmoduleZMod t i → K)) ∘ e.symm := by
      funext β
      exact hSubtypeDistinct_6 β
    rw [this]
    exact hli.comp _ e.symm.injective
  unfold subInProof_6
  have hu : IsUnit (Matrix.of fun α β : submoduleSubmoduleZMod t i => aevalEqPolynomial D α.1.toMultiset.toList (g β)) := by
    rw [← Matrix.linearIndependent_cols_iff_isUnit]
    convert hcols using 1
    funext β α
    rfl
  exact ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero

end
end ValuationHeightToolkit
