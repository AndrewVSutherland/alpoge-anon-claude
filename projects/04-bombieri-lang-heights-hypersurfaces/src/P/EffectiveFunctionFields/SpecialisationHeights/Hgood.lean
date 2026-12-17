import P.EffectiveFunctionFields.SpecialisationHeights.ValuationConditionCondition
import P.EffectiveFunctionFields.SpecialisationHeights.Height

noncomputable section

namespace Arithmetic.MilnorWood.Cone
open MvPolynomial NumberField Height Module Real Arithmetic.V.EffectiveForm TupleHeightInequality CoversAndRothBounds

private lemma boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded g P) :
    Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private lemma algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, boundedDegree h hb, he⟩

private lemma famInProof_5 {n r : ℕ} {X : submoduleInProof_4 n} {e : Fin r → X.K} {s s' : ℕ} (h : s ≤ s') (he : X.FamImpl s e) :
    X.FamImpl s' e :=
  ⟨he.1.trans h, fun i => algOfSize h (he.2 i)⟩

private lemma huInProof_2 {K : Type} [Field K] [CharZero K] {n : ℕ} {z : Fin n → K} {g g' : ℕ} (h : g ≤ g')
    (hz : IndexMatrixCondition g z) : IndexMatrixCondition g' z := by
  obtain ⟨hi, hn, k, hk, w, hw, hg⟩ := hz
  exact ⟨hi, hn.trans h, k, hk.trans h, w, fun l => algOfSize h (hw l), hg⟩

private lemma sizeBound_2 {Q : System} {s s' : ℕ} (h : s ≤ s') (hQ : Q.CardNatAbsCondition s) : Q.CardNatAbsCondition s' :=
  ⟨hQ.1.trans h, fun i => ⟨boundedDegree h (hQ.2 i).1,
    fun S => ⟨boundedDegree h ((hQ.2 i).2 S).1, boundedDegree h ((hQ.2 i).2 S).2⟩⟩⟩

private lemma sizeDim {Q : System} {n : ℕ} {X : submoduleInProof_4 n} {x : Fin Q.N → X.K} {s s' : ℕ} (h : s ≤ s')
    (hx : Q.IntermediateFieldValMaskMaskData X s x) : Q.IntermediateFieldValMaskMaskData X s' x := by
  obtain ⟨hQ, hspImpl, ⟨h1, h2, h3, h4, h5⟩, hz⟩ := hx
  refine ⟨sizeBound_2 h hQ, huInProof_2 h hspImpl, ⟨h1, h2, h3.trans (by exact_mod_cast h), h4, h5⟩, fun w hw => ?_⟩
  obtain ⟨hf, hd⟩ := hz w hw
  exact ⟨famInProof_5 h hf, fun p hp => (hd p hp).imp fun a ha => ⟨algOfSize h ha.1, ha.2⟩⟩

private lemma famInProof_44 {Q : System} {n : ℕ} {X : submoduleInProof_4 n} {x : Fin Q.N → X.K} {s s' m j L : ℕ} {f : X.K}
    (h : s' ≤ s) (hf : Q.WittVectorMvPolynomialCondition X x s m j L f) : Q.WittVectorMvPolynomialCondition X x s' m j L f := by
  intro p a ha hp hasImpl
  obtain ⟨h1, h2⟩ := hf p a ha hp (algOfSize h hasImpl)
  exact ⟨fun r t ht hb => h1 r t (famInProof_5 h ht) hb, h2⟩

private lemma filterCondition_10 {n : ℕ} {X : submoduleInProof_4 n} {E : Type} [Field E] {z : FieldPointAbsoluteValueStrictData X.K E} {e e' : ℕ} (h : e' ≤ e)
    (hz : X.FilterCondition z e) : X.FilterCondition z e' :=
  fun f hf => hz f (algOfSize h hf)

private lemma overMonomial {n : ℕ} {X : submoduleInProof_4 n} {F E : Type} [Field F] [Field E] [Algebra F E] {z : FieldPointAbsoluteValueStrictData X.K E}
    {s s' : ℕ} (h : s ≤ s') (hz : X.Over z F s) : X.Over z F s' := by
  obtain ⟨hn, hvImpl, r, w, hw, hg, ha⟩ := hz
  exact ⟨hn.trans h, hvImpl, r, w, famInProof_5 h hw, hg, ha⟩

private lemma addBound_616 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : 3 * b + 1 ≤ G b := by
  have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have := hG.2 b
  nlinarith

private lemma factorialBound_2 {G G' : ℕ → ℕ} (hG : Lift G G') {s s₁ k : ℕ} (hs₁ : s₁ ≤ G s) (hk : k ≤ G (s₁ + 1)) :
    G (s₁ + k + G (s₁ + 1)) ≤ G (G (s₁ + k + G (s₁ + 1))) ∧ G (G (s₁ + k + G (s₁ + 1))) ≤ G' s := by
  have hmono := hG.1.1
  have hle := addBound_616 hG.1
  refine ⟨by have := hle (G (s₁ + k + G (s₁ + 1))); omega, ?_⟩
  have h1 : s₁ + 1 ≤ G (G s) := by have := hle (G s); omega
  have h2 : G (s₁ + 1) ≤ G (G (G s)) := hmono h1
  have h3 : G s ≤ G (G (G s)) := by have := hle (G s); have := hle (G (G s)); omega
  have h4 : s₁ + k + G (s₁ + 1) ≤ G (G (G (G s))) := by have := hle (G (G (G s))); omega
  have h5 : G (G (s₁ + k + G (s₁ + 1))) ≤ G (G (G (G (G (G s))))) := hmono (hmono h4)
  have h6Impl : G^[6] s ≤ G^[99] s := by
    have hidImpl : id ≤ G := fun b => by have := hle b; simp only [id]; omega
    have := Function.id_le_iterate_of_id_le hidImpl 93 (G^[6] s)
    rw [id, ← Function.iterate_add_apply] at this
    exact this
  exact h5.trans (h6Impl.trans (hG.2 s))


private lemma FieldPointAbsoluteValueStrictData.pointEq {K F : Type} [Field K] [Field F] {z : FieldPointAbsoluteValueStrictData K F} {y : K} (h : y ∈ z.A) :
    z.val y = z.φ ⟨y, h⟩ := by
  simp [FieldPointAbsoluteValueStrictData.val, h]

private lemma FieldPointAbsoluteValueStrictData.algebraMapInProof_2 {K F : Type} [Field K] [Field F] {z : FieldPointAbsoluteValueStrictData K F} {y y' : K} (h : y ∈ z.A)
    (h' : y' ∈ z.A) : z.val (y * y') = z.val y * z.val y' := by
  rw [FieldPointAbsoluteValueStrictData.pointEq (z.A.mul_mem h h'), FieldPointAbsoluteValueStrictData.pointEq h, FieldPointAbsoluteValueStrictData.pointEq h', ← map_mul]
  rfl

private lemma FieldPointAbsoluteValueStrictData.valuationEqUnder {K F : Type} [Field K] [Field F] {z : FieldPointAbsoluteValueStrictData K F} {y : K} (h : y ∈ z.A) (k : ℕ) :
    z.val (y ^ k) = z.val y ^ k := by
  rw [FieldPointAbsoluteValueStrictData.pointEq (z.A.pow_mem h k), FieldPointAbsoluteValueStrictData.pointEq h, ← map_pow]
  rfl

private lemma FieldPointAbsoluteValueStrictData.valuationEqOne {K F : Type} [Field K] [Field F] (z : FieldPointAbsoluteValueStrictData K F) : z.val 1 = 1 := by
  rw [FieldPointAbsoluteValueStrictData.pointEq z.A.one_mem, ← map_one z.φ]
  rfl

private lemma FieldPointAbsoluteValueStrictData.valueEqZero_2 {K F : Type} [Field K] [Field F] (z : FieldPointAbsoluteValueStrictData K F) : z.val 0 = 0 := by
  rw [FieldPointAbsoluteValueStrictData.pointEq z.A.zero_mem, ← map_zero z.φ]
  rfl

private lemma System.comapLinearMap {Q : System} {K F : Type} [Field K] [Field F] {z : FieldPointAbsoluteValueStrictData K F} {x : Fin Q.N → K}
    {p : Fin Q.N} (h : x p ∈ z.A) : Q.pow x p ∈ z.A := by
  unfold System.pow
  split_ifs
  · exact z.A.pow_mem h _
  · exact z.A.zero_mem

private lemma System.valuationEqUnder {Q : System} {K F : Type} [Field K] [Field F] {z : FieldPointAbsoluteValueStrictData K F} {x : Fin Q.N → K}
    {p : Fin Q.N} (h : x p ∈ z.A) : z.val (Q.pow x p) = Q.pow (z.val ∘ x) p := by
  unfold System.pow
  split_ifs
  · exact FieldPointAbsoluteValueStrictData.valuationEqUnder h _
  · exact FieldPointAbsoluteValueStrictData.valueEqZero_2 z

private lemma Place.normEqOfFn (hPL : NumberFieldPlaceCondition) {E : Type} [Field E] [NumberField E] (w : Place E) (y : E) (k : ℕ) :
    w.norm (y ^ k) = w.norm y ^ k := by
  induction k with
  | zero =>
    have h₁ : w.norm 1 = w.norm 1 * w.norm 1 := by simpa using ((hPL E).1 w 1 1).1
    have h₂ : w.norm 1 ≠ 0 := fun h => one_ne_zero ((((hPL E).1 w 1 1).2.2.2.1).1 h)
    rw [pow_zero, pow_zero]
    exact mul_left_cancel₀ h₂ (by rw [mul_one, ← h₁])
  | succ k ih => rw [pow_succ, ((hPL E).1 w _ _).1, ih, pow_succ]

private lemma oneIdentity_105 (hPL : NumberFieldPlaceCondition) {E : Type} [Field E] [NumberField E] (v : FinitePlace E)
    {W N : ℕ} (hW : 0 < W) (hWDvdN : W ∣ N) (hN : v (N : E) = 1) : v (W : E) = 1 := by
  obtain ⟨c, rfl⟩ := hWDvdN
  have hzeroImpl : ∀ y : E, v y = 0 ↔ y = 0 := fun y => ((hPL E).1 (Sum.inr v) y 0).2.2.2.1
  have hc : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · subst h
      rw [mul_zero, Nat.cast_zero, (hzeroImpl 0).2 rfl] at hN
      exact absurd hN zero_ne_one
    · exact h
  have hframesInProof := (hPL E).2.1 (Sum.inr v) ⟨W, hW⟩ ⟨c, hc⟩
  have hc1 := ((hPL E).2.1 (Sum.inr v) ⟨c, hc⟩ ⟨c, hc⟩).1
  have hb : Place.bound (Sum.inr v : Place E) (⟨W, hW⟩ * ⟨c, hc⟩) = 1 := by
    have he : (((⟨W, hW⟩ * ⟨c, hc⟩ : ℕ+) : ℕ) : E) = ((W * c : ℕ) : E) := rfl
    simp only [Place.bound, Place.norm]
    rw [he, hN, inv_one, max_self]
  rw [hframesInProof.2.1] at hb
  have hW1Impl : Place.bound (Sum.inr v : Place E) ⟨W, hW⟩ = 1 := by nlinarith [hframesInProof.1]
  simp only [Place.bound, Place.norm, PNat.mk_coe] at hW1Impl
  have hpos : 0 < v (W : E) := lt_of_le_of_ne (((hPL E).1 (Sum.inr v) (W : E) 0).2.2.1)
    (fun h => (Nat.cast_ne_zero.2 hW.ne') ((hzeroImpl _).1 h.symm))
  have h₁ : v (W : E) ≤ 1 := (le_max_left _ _).trans hW1Impl.le
  have h₂ : (v (W : E))⁻¹ ≤ 1 := (le_max_right _ _).trans hW1Impl.le
  exact le_antisymm h₁ ((inv_le_one₀ hpos).1 h₂)

private lemma infinitePlaceLeC (hPL : NumberFieldPlaceCondition) {E : Type} [Field E] [NumberField E] {k : ℕ} (P A : Place E → E) (φ : E)
    (h : Fin (k + 1) → E) (T : Set (Place E)) (L j : ℕ) (c : ℝ) (hT : T.Finite) (hP : ∀ w, P w ≠ 0)
    (hA : ∀ w, A w ≠ 0) (hφ : φ ≠ 0) (hh : h 0 = 1) (hle : ∀ (w : Place E) i, w.norm (h i) ≤ w.norm (P w))
    (hout : ∀ w ∉ T, w.norm (P w) = 1 ∧ w.norm (A w) = 1) (hL : 1 ≤ L)
    (hV : ∑ᶠ w : Place E, log (w.norm (P w ^ L * A w ^ j * φ)) ≤ c + logHeight h) :
    j * (∑ v : InfinitePlace E, v.mult * log (v (A (.inl v))) + ∑ᶠ v : FinitePlace E, log (v (A (.inr v)))) ≤ c := by
  have hSystem_3 := hPL E
  have hmul : ∀ (w : Place E) (x y : E), w.norm (x * y) = w.norm x * w.norm y := fun w x y => (hSystem_3.1 w x y).1
  have hpos : ∀ (w : Place E) (x : E), x ≠ 0 → 0 < w.norm x := fun w x hx =>
    lt_of_le_of_ne (hSystem_3.1 w x x).2.2.1 (fun h' => hx ((hSystem_3.1 w x x).2.2.2.1.1 h'.symm))
  have honeImpl : ∀ w : Place E, w.norm 1 = 1 := by
    intro w
    have h₁ := (hSystem_3.1 w 1 1).1
    rw [one_mul] at h₁
    exact (mul_left_cancel₀ (hpos w 1 one_ne_zero).ne' (by rw [mul_one]; exact h₁)).symm
  have hsplit : ∀ w : Place E, log (w.norm (P w ^ L * A w ^ j * φ)) =
      L * log (w.norm (P w)) + j * log (w.norm (A w)) + log (w.norm φ) := by
    intro w
    have h₁ := hpos w _ (hP w)
    have h₂ := hpos w _ (hA w)
    have h₃ := hpos w _ hφ
    rw [hmul, hmul, Place.normEqOfFn hPL, Place.normEqOfFn hPL, Real.log_mul (by positivity) h₃.ne',
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have hgT : (Function.support fun w : Place E => log (w.norm (P w))) ⊆ T := by
    intro w hw
    by_contra hwTImpl
    exact hw (by simp [(hout w hwTImpl).1])
  have haTImpl : (Function.support fun w : Place E => log (w.norm (A w))) ⊆ T := by
    intro w hw
    by_contra hwTImpl
    exact hw (by simp [(hout w hwTImpl).2])
  have he : (Function.support fun w : Place E => log (w.norm φ)).Finite := by
    refine ((hSystem_3.2.2.1 φ hφ).1).subset fun w hw => ?_
    intro h₁
    exact hw (by simp [h₁])
  have hg : (Function.support fun w : Place E => log (w.norm (P w))).Finite := hT.subset hgT
  have ha : (Function.support fun w : Place E => log (w.norm (A w))).Finite := hT.subset haTImpl
  have h0 : h ≠ 0 := fun h₀ => by
    have := congrFun h₀ 0
    rw [hh] at this
    exact one_ne_zero this
  have hH : logHeight h = ∑ᶠ w : Place E, log (⨆ i, w.norm (h i)) := hSystem_3.2.2.2.2 (Fin (k + 1)) h h0
  have hbdd : ∀ w : Place E, BddAbove (Set.range fun i => w.norm (h i)) := fun w => (Set.finite_range _).bddAbove
  have hFinitePlaceIdentity_3 : ∀ w : Place E, 1 ≤ ⨆ i, w.norm (h i) := fun w => by
    have := le_ciSup (hbdd w) 0
    rwa [hh, honeImpl] at this
  have carrierInProof_20 : ∀ w : Place E, log (⨆ i, w.norm (h i)) ≤ log (w.norm (P w)) := fun w =>
    Real.log_le_log (by linarith [hFinitePlaceIdentity_3 w]) (ciSup_le fun i => hle w i)
  have hH0 : ∀ w : Place E, 0 ≤ log (⨆ i, w.norm (h i)) := fun w => Real.log_nonneg (hFinitePlaceIdentity_3 w)
  have hg0 : ∀ w : Place E, 0 ≤ log (w.norm (P w)) := fun w => (hH0 w).trans (carrierInProof_20 w)
  have hHs : (Function.support fun w : Place E => log (⨆ i, w.norm (h i))).Finite := by
    refine hg.subset fun w hw => ?_
    intro h₁
    exact hw (le_antisymm ((carrierInProof_20 w).trans_eq h₁) (hH0 w))
  have hLogIdentity_54 : ∑ᶠ w : Place E, log (⨆ i, w.norm (h i)) ≤ ∑ᶠ w : Place E, log (w.norm (P w)) :=
    finsum_le_finsum hHs hg carrierInProof_20
  have hPlaceEqFinsumNonneg : 0 ≤ ∑ᶠ w : Place E, log (w.norm (P w)) := finsum_nonneg hg0
  have he0 : ∑ᶠ w : Place E, log (w.norm φ) = 0 := (hSystem_3.2.2.1 φ hφ).2
  have hsmImpl : ∀ (r : ℝ) (u : Place E → ℝ), u.support.Finite → (Function.support fun w => r * u w).Finite :=
    fun r u hu => hu.subset (Function.support_mul_subset_right (fun _ => r) u)
  simp_rw [hsplit] at hV
  rw [finsum_add_distrib (((hsmImpl _ _ hg).union (hsmImpl _ _ ha)).subset (Function.support_add _ _)) he,
    finsum_add_distrib (hsmImpl _ _ hg) (hsmImpl _ _ ha),
    ← mul_finsum, ← mul_finsum, he0, hH] at hV
  have hAddLeL : ∑ᶠ w : Place E, log (w.norm (P w)) ≤ L * ∑ᶠ w : Place E, log (w.norm (P w)) := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast hL
    nlinarith
  have hsum : ∑ᶠ w : Place E, log (w.norm (A w)) =
      ∑ v : InfinitePlace E, v.mult * log (v (A (.inl v))) + ∑ᶠ v : FinitePlace E, log (v (A (.inr v))) := by
    rw [← finsum_mem_univ, ← Set.range_inl_union_range_inr,
      finsum_mem_union' Set.isCompl_range_inl_range_inr.disjoint (ha.subset Set.inter_subset_right)
        (ha.subset Set.inter_subset_right), finsum_mem_range Sum.inl_injective, finsum_mem_range Sum.inr_injective,
      finsum_eq_sum_of_fintype]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    show log (v (A (.inl v)) ^ v.mult) = _
    rw [Real.log_pow]
  rw [← hsum]
  linarith

private lemma addBound_682 {s t m j : ℕ} {d K C C' σ : ℝ} (htsImpl : s + 1 ≤ t) (hmjImpl : t * m ≤ (t + 1) * j) (hj : 0 < j)
    (hd : 1 ≤ d) (hK : 0 ≤ K) (hC : C ≤ C') (hC' : 0 ≤ C') (h : j * σ ≤ m * (d * K) + C) :
    σ ≤ d * ((1 + 1 / (s + 1)) * K + C') := by
  have hnatImpl : (s + 1) * m ≤ (s + 2) * j := by
    by_contra hc
    push Not at hc
    have h1 : (s + 1) * (t * m) ≤ (s + 1) * ((t + 1) * j) := Nat.mul_le_mul_left _ hmjImpl
    nlinarith
  have hs : (0 : ℝ) < s + 1 := by positivity
  have hJNeR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hm : (m : ℝ) ≤ j * (1 + 1 / (s + 1)) := by
    have : ((s : ℝ) + 1) * m ≤ (s + 2) * j := by exact_mod_cast hnatImpl
    have e : (j : ℝ) * (1 + 1 / (s + 1)) = j * (s + 2) / (s + 1) := by field_simp; ring
    rw [e, le_div_iff₀ hs]
    linarith
  have hFinrankLeFactorial : 0 ≤ d * K := mul_nonneg (by linarith) hK
  have h2 : (j : ℝ) * σ ≤ j * ((1 + 1 / (s + 1)) * (d * K) + C') := by
    have := mul_le_mul_of_nonneg_right hm hFinrankLeFactorial
    nlinarith
  have h3 : σ ≤ (1 + 1 / (s + 1)) * (d * K) + C' := le_of_mul_le_mul_left h2 (by linarith)
  nlinarith

theorem hgood_2 : LiftValuationConditionCondition_2 := by
  classical
  intro hPL errInProof_14 G G' liftInProof_39 systemInProof_18 systemInProof_10 hVMemL midInProof_2 hLoc hSV s n Q X F E _ _ _ _ _ _ z x S hQ hQF hR hFieldIdentity hdegImpl
    leMaxRight hS idealSpan_48 hgood
  have hR₀ := hR
  obtain ⟨hQs, hspImpl, ⟨hptImpl, -, -, ⟨p₀, hSystem_9, hAlgebraMapNeMapNeZero_7⟩, hτ⟩, hfm⟩ := hR
  obtain ⟨s₁, hss₁, hSystem_20, locInProof_62⟩ := hLoc s
  obtain ⟨m, j, L, f, hm, hj, hL, hSystem_17, hsmj, rEqZero, hAlgOfSizeIdentity_11, hsecImpl⟩ :=
    midInProof_2 (s₁ + 1) n Q X x hQ hQF (sizeDim (by omega) hR₀)
  have hFamIdentity_24 : Q.WittVectorMvPolynomialCondition X x s₁ m j L f := famInProof_44 (by omega) hsecImpl
  obtain ⟨s₂, hs₂⟩ : ∃ s₂, s₂ = s₁ + (j + L) + G (s₁ + 1) := ⟨_, rfl⟩
  obtain ⟨hDep, subMembership_52⟩ := factorialBound_2 liftInProof_39 hSystem_20 (k := j + L) (by omega)
  rw [← hs₂] at hDep subMembership_52
  have hAddBoundIdentity_6 : s₂ ≤ G s₂ := by have := addBound_616 liftInProof_39.1 s₂; omega
  have hFilterConditionIdentity_5 : X.FilterCondition z (G s₂) := filterCondition_10 (hDep.trans subMembership_52) leMaxRight
  have hFilterConditionIdentity_2 : X.FilterCondition z (G (G s₂)) := filterCondition_10 subMembership_52 leMaxRight
  have hInvZpow_3 : s ≤ s₂ := by omega
  have hn : n ≤ s := hspImpl.2.1
  have hW : Q.W ≤ s := by have := hQs.1; omega
  have hPolynomialGtAlgebraMap : 0 < Q.W := hQ.weights.1
  have hbase : (Q.base, x) ∈ Q.formsImpl x := (hQ.point X.K x hptImpl).1
  have hxs : ∀ p, AlgOfSize s X.τ (x p) := fun p => (hfm _ hbase).1.2 p
  have hfs₂ : AlgOfSize s₂ X.τ f := algOfSize (by omega) hAlgOfSizeIdentity_11
  have hAevalEqBy : ∀ y, AlgOfSize s₂ X.τ y → y ∈ z.A := fun y hy => hFilterConditionIdentity_5 y (algOfSize hAddBoundIdentity_6 hy)
  have hxA : ∀ p, x p ∈ z.A := fun p => hAevalEqBy _ (algOfSize hInvZpow_3 (hxs p))
  have hDetDistinct : ∀ y, y ≠ 0 → AlgOfSize s₂ X.τ y → z.val y ≠ 0 :=
    fun y hy hysImpl => ((hVMemL s₂ n X E z (by omega) hFilterConditionIdentity_5).2.1 y hy hysImpl).1
  have hRangeEqOneLePow : Q.pow x p₀ = 1 := by simp [System.pow, hSystem_9, hAlgebraMapNeMapNeZero_7]
  have hSystem_4 : ∀ p, Q.pow x p ≠ 0 → z.val (Q.pow x p) ≠ 0 := by
    intro p hp
    rw [System.valuationEqUnder (hxA p)]
    unfold System.pow at hp ⊢
    split_ifs at hp ⊢
    · rcases eq_or_ne (x p) 0 with h0 | h0
      · rw [h0] at hp
        rw [Function.comp_apply, h0, FieldPointAbsoluteValueStrictData.valueEqZero_2]
        have hk : Q.W / (Q.wt p).toNat = 0 := by
          by_contra hk
          exact hp (zero_pow hk)
        rw [hk, pow_zero]
        exact one_ne_zero
      · exact pow_ne_zero _ (hDetDistinct _ h0 (algOfSize hInvZpow_3 (hxs p)))
    · exact absurd rfl hp
  have hIdealIdentity_5 : ∀ w : Place E, w.norm 0 = 0 := fun w => ((hPL E).1 w 0 0).2.2.2.1.2 rfl
  have hMonomialIdentity : ∀ w : Place E, ∃ p, Q.pow x p ≠ 0 ∧
      ∀ p', w.norm (z.val (Q.pow x p')) ≤ w.norm (z.val (Q.pow x p)) := by
    intro w
    obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun p => Q.pow x p ≠ 0)
      (fun p => w.norm (z.val (Q.pow x p))) ⟨p₀, by simp [hRangeEqOneLePow]⟩
    refine ⟨p, (Finset.mem_filter.1 hp).2, fun p' => ?_⟩
    by_cases hp' : Q.pow x p' = 0
    · rw [hp', FieldPointAbsoluteValueStrictData.valueEqZero_2, hIdealIdentity_5]
      exact ((hPL E).1 w _ 0).2.2.1
    · exact hmax p' (by simp [hp'])
  choose p hp0 hIsMaximalEqIdeal using hMonomialIdentity
  obtain ⟨N, hNormalCoreEqBy, hSystem_12⟩ := hSV (G s₂)
  have hWDvdN : Q.W ∣ N := (Nat.dvd_factorial hPolynomialGtAlgebraMap (hW.trans (hInvZpow_3.trans hAddBoundIdentity_6))).trans hNormalCoreEqBy
  have hSystem := fun q (hq : Q.pow x q ≠ 0) => locInProof_62 s₂ n m j L Q X F E z x f q hQ hR₀ hFamIdentity_24 (by omega) rEqZero hfs₂
    hFilterConditionIdentity_5 idealSpan_48 hq
  have hinf : ∀ v : InfinitePlace E, ∃ a, AlgOfSize s X.τ a ∧ Q.HermiteCondition (z.val ∘ x) v.1 (z.val a) ∧
      X.HasPlaceIntegralWitness X.ValuationSubringAlgebraMapCondition_2 z.val (.inl v) (G s₂) m (Q.pow x (p (.inl v)) ^ L * a ^ j * f) :=
    fun v => (hSystem (p (.inl v)) (hp0 _)).1 v
  have hfin : ∀ v : FinitePlace E, ∃ a, AlgOfSize s X.τ a ∧ Q.HermiteCondition (z.val ∘ x) v.1 (z.val a) ∧
      ((v ∈ aevalEqZero_3 E S ∨ v (N : E) ≠ 1) →
        X.HasPlaceIntegralWitness X.ValuationSubringAlgebraMapCondition_2 z.val (.inr v) (G s₂) m (Q.pow x (p (.inr v)) ^ L * a ^ j * f)) ∧
      (v ∉ aevalEqZero_3 E S → v (N : E) = 1 → X.ElimIntDegreeCondition z F v (G s₂) m (Q.pow x (p (.inr v)) ^ L * a ^ j * f)) := by
    intro v
    obtain ⟨differentiableOnEqExp, hreg⟩ := (hSystem (p (.inr v)) (hp0 _)).2 v
    by_cases hvImpl : v ∉ aevalEqZero_3 E S ∧ v (N : E) = 1
    · obtain ⟨a, ha, hab, completionEqZero⟩ := hreg (hgood v hvImpl.1 (oneIdentity_105 hPL v hPolynomialGtAlgebraMap hWDvdN hvImpl.2))
      exact ⟨a, ha, hab, fun h => h.elim (fun h' => absurd h' hvImpl.1) (fun h' => absurd hvImpl.2 h'),
        fun _ _ => completionEqZero⟩
    · obtain ⟨a, ha, hab, halImpl⟩ := differentiableOnEqExp
      exact ⟨a, ha, hab, fun _ => halImpl, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ hvImpl⟩
  choose algebraicIndependentElim systemInProof_17 systemInProof_19 systemInProof_14 using hinf
  choose afImpl systemInProof_13 systemInProof_15 systemInProof_16 systemInProof_11 using hfin
  let a : Place E → X.K := Sum.elim algebraicIndependentElim afImpl
  have haS : ∀ w, AlgOfSize s X.τ (a w) := fun w => by cases w <;> simp [a, systemInProof_17, systemInProof_13]
  have ha0 : ∀ w, z.val (a w) ≠ 0 := fun w => by
    cases w with
    | inl v => exact (systemInProof_19 v).1
    | inr v => exact (systemInProof_15 v).1
  have haAImpl : ∀ w, a w ∈ z.A := fun w => hAevalEqBy _ (algOfSize hInvZpow_3 (haS w))
  let C : Set X.K := {y | y ≠ 0 ∧ AlgOfSize s₂ X.τ y}
  let B : FieldCharZeroCharZeroQuotData := { K := X.K, τ := Fin n, y := X.τ, indep := X.basis.1 }
  have hC : C.Finite := ((systemInProof_10 B s₂ (by simp [B]; omega)).1).subset fun y hy => hy.2
  let T : Set (Place E) := ⋃ y ∈ C, {w : Place E | w.norm (z.val y) ≠ 1}
  have hT : T.Finite := hC.biUnion fun y hy => ((hPL E).2.2.1 (z.val y) (hDetDistinct y hy.1 hy.2)).1
  have hunit : ∀ w ∉ T, ∀ y, y ≠ 0 → AlgOfSize s₂ X.τ y → w.norm (z.val y) = 1 := by
    intro w hw y hy hysImpl
    by_contra h
    exact hw (Set.mem_biUnion (x := y) ⟨hy, hysImpl⟩ h)
  have hout : ∀ w ∉ T, w.norm (z.val (Q.pow x (p w))) = 1 ∧ w.norm (z.val (a w)) = 1 := by
    intro w hw
    refine ⟨?_, hunit w hw _ (fun h => ha0 w (by rw [h, FieldPointAbsoluteValueStrictData.valueEqZero_2])) (algOfSize hInvZpow_3 (haS w))⟩
    have hq := hp0 w
    rw [System.valuationEqUnder (hxA _)]
    unfold System.pow at hq ⊢
    split_ifs at hq ⊢
    · rw [Place.normEqOfFn hPL]
      rcases eq_or_ne (x (p w)) 0 with h0 | h0
      · rw [h0] at hq
        rw [Function.comp_apply, h0, FieldPointAbsoluteValueStrictData.valueEqZero_2]
        have hk : Q.W / (Q.wt (p w)).toNat = 0 := by
          by_contra hk
          exact hq (zero_pow hk)
        rw [hk, pow_zero]
      · rw [Function.comp_apply, hunit w hw _ h0 (algOfSize hInvZpow_3 (hxs _)), one_pow]
    · exact absurd rfl hq
  have hfA : f ∈ z.A := hAevalEqBy f hfs₂
  let b : Place E → X.K := fun w => Q.pow x (p w) ^ L * a w ^ j * f
  have hb : ∀ w, z.val (b w) = z.val (Q.pow x (p w)) ^ L * z.val (a w) ^ j * z.val f := by
    intro w
    have h₁ := z.A.pow_mem (System.comapLinearMap (hxA (p w))) L
    have h₂ := z.A.pow_mem (haAImpl w) j
    rw [FieldPointAbsoluteValueStrictData.algebraMapInProof_2 (z.A.mul_mem h₁ h₂) hfA, FieldPointAbsoluteValueStrictData.algebraMapInProof_2 h₁ h₂, FieldPointAbsoluteValueStrictData.valuationEqUnder (System.comapLinearMap (hxA (p w))),
      FieldPointAbsoluteValueStrictData.valuationEqUnder (haAImpl w)]
  have hbfin : {w : Place E | w.norm (z.val (b w)) ≠ 1}.Finite := by
    refine hT.subset fun w hw => ?_
    by_contra hwTImpl
    apply hw
    rw [hb w, ((hPL E).1 w _ _).1, ((hPL E).1 w _ _).1, Place.normEqOfFn hPL, Place.normEqOfFn hPL,
      (hout w hwTImpl).1, (hout w hwTImpl).2, hunit w hwTImpl f rEqZero hfs₂]
    simp
  have hV := hSystem_12 n m X F E z S b (overMonomial (by omega) hFieldIdentity) hm (by omega) (by omega) hFilterConditionIdentity_2 hS hbfin
    (fun v => systemInProof_14 v) (fun v => ⟨systemInProof_16 v, systemInProof_11 v⟩)
  simp_rw [hb] at hV
  unfold submoduleInProof_4.heightImpl at hV
  have polynomialPadicAlgCl_2 := infinitePlaceLeC hPL (fun w => z.val (Q.pow x (p w))) (fun w => z.val (a w)) (z.val f)
    (Fin.cons 1 (z.val ∘ X.τ)) T L j
    (m * (finrank F E * (primeSum S + log |(discr F : ℝ)|)) + G (G s₂)) hT (fun w => hSystem_4 _ (hp0 w)) ha0
    (hDetDistinct f rEqZero hfs₂) rfl (fun w i => by
      refine Fin.cases ?_ (fun l => ?_) i
      · rw [Fin.cons_zero, ← FieldPointAbsoluteValueStrictData.valuationEqOne z, ← hRangeEqOneLePow]
        exact hIsMaximalEqIdeal w p₀
      · obtain ⟨q, hq⟩ := hτ l
        rw [Fin.cons_succ, Function.comp_apply, ← hq]
        exact hIsMaximalEqIdeal w q) hout hL (by linarith)
  refine ⟨fun v => z.val (algebraicIndependentElim v), fun v => z.val (afImpl v), systemInProof_19, systemInProof_15, ?_, ?_⟩
  · refine (hT.preimage Sum.inr_injective.injOn).subset fun v hvImpl => ?_
    by_contra h
    exact hvImpl (hout (.inr v) h).2
  · have hd : (1 : ℝ) ≤ finrank F E := by exact_mod_cast Module.finrank_pos
    have hK : 0 ≤ primeSum S + log |(discr  F : ℝ)| := by
      refine add_nonneg (errInProof_14.1 F S S).1 (Real.log_nonneg ?_)
      exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
    exact addBound_682 (t := s₁ + 1) (by omega) hsmj hj hd hK (by exact_mod_cast subMembership_52) (Nat.cast_nonneg _) polynomialPadicAlgCl_2

end Arithmetic.MilnorWood.Cone
