module
public import P.NumberFieldHouses.PlaneModels.Approx

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace AlgebraicFunctionFields.V.OfSubmoduleQuotientExpEqOneTheory

variable {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] [submoduleInProof_4 K F] {t : F}
set_option linter.unusedSectionVars false

structure submonoidEnd (K : Type) {F : Type} [Field K] [Field F] [Algebra K F] (t : F) : Prop where
  tr : Transcendental K t

def ValuationSubringWithZeroCondition_2 (f : F) (D : Dv K F) : Prop := ∀ v : valuationSubringInProof K F, v.1 f = WithZero.exp (-D v)

def ValuationSubringWithZeroCondition (t : F) (H : Dv K F) : Prop := ∀ v : valuationSubringInProof K F, WithZero.exp (H v) = max 1 (v.1 t)

theorem submonoidEnd.fin (h : submonoidEnd K t) : FiniteDimensional K⟮t⟯ F := finiteDimensionalInProof h.tr

theorem submonoidEnd.submonoidEnd_18 (_ : submonoidEnd K t) {u : F} (hu : Transcendental K u) : submonoidEnd K u := ⟨hu⟩

theorem submonoidEnd.fderivIdentity (h : submonoidEnd K t) : submonoidEnd K t⁻¹ := ⟨fun c => h.tr (IsAlgebraic.inv_iff.1 c)⟩

theorem submonoidEnd.existsHeightOneSpectrumAsIdeal (h : submonoidEnd K t) (a : K) : ∃ P : valuationSubringInProof K F, P.1 (t - algebraMap K F a) < 1 :=
  V.existsHeightOneSpectrumAsIdeal h.tr a

theorem submonoidEnd.lead (_ : submonoidEnd K t) (D : Dv K F) (P : valuationSubringInProof K F) : ∃ l : pImpl D →ₗ[K] K,
    (∀ f : pImpl D, l f = P.ev (f * P.u ^ (D P))) ∧
      ∀ f : pImpl D, l f = 0 ↔ (f : F) ∈ pImpl (D - mvPolynomialEqAeval P) := V.lead D P

theorem submonoidEnd.specMapIdentity (_ : submonoidEnd K t) (P : valuationSubringInProof K F) {f : F} (hf : P.1 f ≤ 1) :
    P.1 (f - algebraMap K F (P.ev f)) < 1 := P.specMapIdentity hf

open WithZero Polynomial

theorem degreeNonneg {X : Type} {D : X →₀ ℤ} (h : 0 ≤ D) : 0 ≤ D.degree :=
  Finset.sum_nonneg fun x _ => h x

theorem adjoinEqTop {X : Type} {p : (X →₀ ℤ) → Prop} (h₀ : p 0)
    (h₁ : ∀ E x, 0 ≤ E → p E → p (E + Finsupp.single x 1)) {D : X →₀ ℤ} (hD : 0 ≤ D) : p D := by
  classical
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le (degreeNonneg hD)
  induction N generalizing D with
  | zero =>
    rwa [show D = 0 from Finsupp.ext fun x => by_contra fun e =>
      e ((Finset.sum_eq_zero_iff_of_nonneg fun x _ => hD x).1 hN x (Finsupp.mem_support_iff.2 e))]
  | succ N ih =>
    obtain ⟨x, hx⟩ : ∃ x, D x ≠ 0 := by
      by_contra! e
      rw [show D = 0 from Finsupp.ext e, map_zero] at hN
      omega
    have k : 0 ≤ D - Finsupp.single x 1 := fun y => by
      have : 0 ≤ D y := hD y
      by_cases e : y = x
      · subst e
        simp
        omega
      · simpa [e] using this
    rw [← sub_add_cancel D (Finsupp.single x 1)]
    exact h₁ _ _ k (ih k (by rw [map_sub, hN, Finsupp.degree_single]; omega))

theorem algebraMapBound (P : valuationSubringInProof K F) (a : K) : P.1 (algebraMap K F a) ≤ 1 := by
  by_cases h : a = 0
  · simp [h]
  · exact (P.2.2 a h).le

theorem algebraMapIdentity_378 (K : Type) {F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (f : F) :
    (∃ a, f = algebraMap K F a) ∨ Transcendental K f := by
  refine (em (IsAlgebraic K f)).imp (fun h => ?_) id
  obtain ⟨a, ha⟩ := minpoly.mem_range_of_degree_eq_one K f
    (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible h.isIntegral))
  exact ⟨a, ha.symm⟩

theorem mvPolynomialLePow_4 (P : valuationSubringInProof K F) {x : F} (h : P.1 x ≤ 1) (q : K[X]) : P.1 (aeval x q) ≤ 1 := by
  rw [aeval_eq_sum_range]
  refine P.1.map_sum_le fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (algebraMapBound P _) (pow_le_one' h _)

theorem totalDegreeEqAeval_2 (S : Finset (valuationSubringInProof K F)) {P Q : valuationSubringInProof K F} (hQ : P ≠ Q) :
    ∃ b, P.1 b = 1 ∧ Q.1 b < 1 ∧ ∀ R ∈ S, R.1 b ≤ 1 := by
  classical
  obtain ⟨a, a1, a2⟩ : ∃ a, P.1 a ≤ 1 ∧ 1 < Q.1 a := by
    by_contra! e
    exact hQ (valuationSubringInProof.pEqQ_6 e)
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ((insert P S).image fun R => R.ev a)
  have k1Impl : ∀ R : valuationSubringInProof K F, 1 < R.1 a → 1 < R.1 (a - algebraMap K F c) := fun R e => by
    rwa [R.1.map_sub_eq_of_lt_left ((algebraMapBound R c).trans_lt e)]
  have k2Impl : ∀ R ∈ insert P S, R.1 a ≤ 1 → R.1 (a - algebraMap K F c) = 1 := fun R hR e =>
    le_antisymm (R.1.map_sub_le e (algebraMapBound R c)) (not_lt.1 fun e' =>
      hc (Finset.mem_image.2 ⟨R, hR, R.optionEquivLeftEqAeval e'⟩))
  refine ⟨(a - algebraMap K F c)⁻¹, by rw [map_inv₀, k2Impl P (by simp) a1, inv_one],
    by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ (k1Impl Q a2), fun R hR => ?_⟩
  rw [map_inv₀]
  refine inv_le_one_of_one_le₀ ?_
  rcases le_or_gt (R.1 a) 1 with e | e
  · exact (k2Impl R (by simp [hR]) e).ge
  · exact (k1Impl R e).le

theorem valuationLtOne_8 {x : ℤᵐ⁰} : x < 1 ↔ x ≤ exp (-1) := by
  by_cases h : x = 0
  · simp [h]
  · rw [← exp_log h, ← exp_zero, exp_lt_exp, exp_le_exp]
    omega

theorem approx (S : Finset (valuationSubringInProof K F)) (P : valuationSubringInProof K F) (n : valuationSubringInProof K F → ℤ) :
    ∃ z, P.1 z = exp (n P) ∧ ∀ Q ∈ S, Q.1 z ≤ exp (n Q) := by
  classical
  have u0 : P.u ^ (-n P) ≠ 0 := zpow_ne_zero _ fun e => by simpa [e] using P.withZeroIdentity.1.symm
  have k : ∀ Q : valuationSubringInProof K F, ∃ b, P.1 b = 1 ∧ Q.1 (P.u ^ (-n P) * b) ≤ exp (n Q) ∧ ∀ R ∈ S, R.1 b ≤ 1 := by
    intro Q
    by_cases e : P = Q
    · refine ⟨1, map_one _, ?_, fun R _ => (map_one _).le⟩
      rw [← e, mul_one, map_zpow₀, P.withZeroIdentity.1, ← exp_zsmul]
      simp
    obtain ⟨b, b1Impl, b2Impl, b3Impl⟩ := totalDegreeEqAeval_2 S e
    refine ⟨b ^ (log (Q.1 (P.u ^ (-n P))) - n Q).toNat, by rw [map_pow, b1Impl, one_pow], ?_,
      fun R hR => by rw [map_pow]; exact pow_le_one' (b3Impl R hR) _⟩
    rw [map_mul, map_pow, ← exp_log ((map_ne_zero Q.1).2 u0), log_exp]
    refine (mul_le_mul_right (pow_le_pow_left' (valuationLtOne_8.1 b2Impl) _) _).trans ?_
    rw [← exp_nsmul, ← exp_add, exp_le_exp]
    simp only [smul_neg, nsmul_eq_mul, mul_one]
    omega
  choose b b1Impl b2Impl b3Impl using k
  refine ⟨P.u ^ (-n P) * ∏ Q ∈ S, b Q, ?_, fun Q hQ => ?_⟩
  · rw [map_mul, map_prod, Finset.prod_eq_one fun Q _ => b1Impl Q, map_zpow₀, P.withZeroIdentity.1, ← exp_zsmul]
    simp
  · rw [← Finset.mul_prod_erase _ _ hQ, ← mul_assoc, map_mul, map_prod]
    exact (mul_le_of_le_one_right' (Finset.prod_le_one' fun R _ => b3Impl R Q hQ)).trans (b2Impl Q)

theorem finsuppMembership (S : Finset (valuationSubringInProof K F)) {E : Dv K F} (hE : 0 ≤ E) : E.support ⊆ S →
    ∃ (N : ℕ) (z : Fin N → F), E.degree = N ∧ (∀ i, ∀ Q ∈ S, Q.1 (z i) ≤ 1) ∧
      ∀ c : Fin N → K, (∀ Q ∈ S, Q.1 (∑ i, c i • z i) ≤ exp (-E Q)) → c = 0 := by
  refine adjoinEqTop (p := fun E : Dv K F => E.support ⊆ S →
    ∃ (N : ℕ) (z : Fin N → F), E.degree = N ∧ (∀ i, ∀ Q ∈ S, Q.1 (z i) ≤ 1) ∧
      ∀ c : Fin N → K, (∀ Q ∈ S, Q.1 (∑ i, c i • z i) ≤ exp (-E Q)) → c = 0)
    (fun _ => ⟨0, 0, rfl, fun i => i.elim0, fun c _ => Subsingleton.elim _ _⟩)
    (fun E P hE ih hS => ?_) hE
  have le : ∀ Q, E Q ≤ (E + mvPolynomialEqAeval P) Q := fun Q => by
    simpa using (Finsupp.single_nonneg (a := 1) (i := P)).2 zero_le_one Q
  have subalgebraInProof_4 : ∀ Q, 0 ≤ E Q := hE
  have hP : P ∈ S := hS (Finsupp.mem_support_iff.2 (by have := subalgebraInProof_4 P; simp; omega))
  obtain ⟨N, z, e, z1Impl, z2Impl⟩ := ih fun Q hQ => hS (Finsupp.mem_support_iff.2 
    (((subalgebraInProof_4 Q).lt_of_ne' (Finsupp.mem_support_iff.1 hQ)).trans_le (le Q)).ne')
  obtain ⟨w, w1Impl, w2Impl⟩ := approx S P fun Q => -E Q
  refine ⟨N + 1, Fin.cons w z, by simp [e], fun i Q hQ => ?_, fun c hc => ?_⟩
  · refine Fin.cases ((w2Impl Q hQ).trans ?_) (fun i => z1Impl i Q hQ) i
    rw [← exp_zero, exp_le_exp]
    simpa using subalgebraInProof_4 Q
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at hc
  have k := z2Impl (fun i => c i.succ) fun Q hQ => by
    rw [← add_sub_cancel_left (c 0 • w) (∑ i : Fin N, c i.succ • z i)]
    refine Q.1.map_sub_le ((hc Q hQ).trans (exp_le_exp.2 (neg_le_neg (le Q)))) ?_
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' (algebraMapBound Q _)).trans (w2Impl Q hQ)
  have k' : ∀ i : Fin N, c i.succ = 0 := congrFun k
  funext i
  refine Fin.cases (by_contra fun c0 => ?_) k' i
  have := hc P hP
  simp only [k', zero_smul, Finset.sum_const_zero, add_zero] at this
  rw [Algebra.smul_def, map_mul, P.2.2 _ c0, one_mul, w1Impl, exp_le_exp] at this
  simp at this

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem degreeLeFinrank {x : F} (h : submonoidEnd K x) {E : Dv K F} (hE : 0 ≤ E)
    (hx : ∀ P ∈ E.support, P.1 x ≤ exp (-E P)) : E.degree ≤ finrank K⟮x⟯ F := by
  obtain ⟨N, z, e, z1Impl, z2Impl⟩ := finsuppMembership E.support hE le_rfl
  have x0 : x ≠ 0 := fun e => h.tr (e ▸ isAlgebraic_zero)
  have k : ∀ (n : ℕ) (q : Fin N → K[X]), (∀ i, (q i).natDegree ≤ n) →
      ∑ i, aeval x (q i) * z i = 0 → (∀ i, (q i).coeff 0 = 0) ∧
        ∑ i, aeval x (q i).divX * z i = 0 := fun n q _ hq => by
    have e1 : ∑ i, (q i).coeff 0 • z i + x * ∑ i, aeval x (q i).divX * z i = 0 := by
      rw [← hq, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_rhs => rw [← divX_mul_X_add (q i)]
      simp only [map_add, map_mul, aeval_X, aeval_C, Algebra.smul_def]
      ring
    have e2 := congrFun (z2Impl (fun i => (q i).coeff 0) fun Q hQ => by
      rw [eq_neg_of_add_eq_zero_left e1, Valuation.map_neg, map_mul]
      refine (mul_le_of_le_one_right' (Q.1.map_sum_le fun i _ => ?_)).trans (hx Q hQ)
      rw [map_mul]
      refine mul_le_one' (mvPolynomialLePow_4 Q ((hx Q hQ).trans ?_) _) (z1Impl i Q hQ)
      rw [← exp_zero, exp_le_exp]
      simpa using hE Q)
    simp only [Pi.zero_apply] at e2
    simp only [e2, zero_smul, Finset.sum_const_zero, zero_add] at e1
    exact ⟨e2, (mul_eq_zero.1 e1).resolve_left x0⟩
  have k' : ∀ (n : ℕ) (q : Fin N → K[X]), (∀ i, (q i).natDegree ≤ n) →
      ∑ i, aeval x (q i) * z i = 0 → ∀ i, q i = 0 := fun n => by
    induction n with
    | zero => exact fun q h1 h2 i => by rw [eq_C_of_natDegree_le_zero (h1 i), (k 0 q h1 h2).1, C_0]
    | succ n ih =>
      intro q h1 h2 i
      obtain ⟨a, b⟩ := k _ q h1 h2
      rw [← divX_mul_X_add (q i), a, ih (fun i => (q i).divX) (fun i => by
        have := h1 i
        rw [natDegree_divX_eq_natDegree_tsub_one]
        omega) b i]
      simp
  have := h.fin
  have li : LinearIndependent (Algebra.adjoin K {x}) z := Fintype.linearIndependent_iff.2
    fun g hg i => by
      choose q hq using fun i => Algebra.adjoin_mem_exists_aeval K x (g i).2
      obtain ⟨n, hn⟩ := Finite.exists_le fun i => (q i).natDegree
      exact Subtype.ext (by rw [← hq, k' n q hn (by simp only [hq]; exact hg) i, map_zero]; rfl)
  rw [e, Nat.cast_le]
  simpa using ((LinearIndependent.iff_fractionRing (Algebra.adjoin K {x}) K⟮x⟯).1
    li).fintype_card_le_finrank

theorem derivWeierstrassPIdentity {x : F} (h : submonoidEnd K x) : {P : valuationSubringInProof K F | P.1 x < 1}.Finite := by
  classical
  by_contra i
  obtain ⟨S, hS, c⟩ := Set.Infinite.exists_subset_card_eq i (finrank K⟮x⟯ F + 1)
  have e : ∀ P, (∑ Q ∈ S, mvPolynomialEqAeval Q) P = if P ∈ S then 1 else 0 := fun P => by
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  have := degreeLeFinrank h (E := ∑ Q ∈ S, mvPolynomialEqAeval Q) (fun P => by rw [e]; split_ifs <;> simp) fun P hP => by
    rw [Finsupp.mem_support_iff, e] at hP
    rw [e]
    split_ifs at hP ⊢ with k
    · exact valuationLtOne_8.1 (hS k)
    · exact (hP rfl).elim
  simp [c] at this

theorem expZeroFinsupp {f : F} {D : Dv K F} (h : ValuationSubringWithZeroCondition_2 f D) : ValuationSubringWithZeroCondition f ((-D) ⊔ 0) := fun v => by
  rw [h v, ← exp_zero, Finsupp.sup_apply, max_comm]
  exact (Monotone.map_max fun _ _ => exp_le_exp.2)

theorem mapInvInProof {f : F} {D : Dv K F} (h : ValuationSubringWithZeroCondition_2 f D) : ValuationSubringWithZeroCondition_2 f⁻¹ (-D) := fun v => by
  rw [map_inv₀, h v]
  simp

theorem gNotMem (h : submonoidEnd K t) {f : F} {D : Dv K F} (hD : ValuationSubringWithZeroCondition_2 f D) : f ≠ 0 := by
  rintro rfl
  obtain ⟨P, -⟩ := h.existsHeightOneSpectrumAsIdeal 0
  simpa using (hD P).symm

theorem countableLeIntermediateField {x y : F} (h₁ : x ∈ K⟮y⟯) (h₂ : y ∈ K⟮x⟯) : finrank K⟮x⟯ F = finrank K⟮y⟯ F :=
  congrArg (fun K : IntermediateField K F => finrank K F)
    (le_antisymm (adjoin_simple_le_iff.2 h₁) (adjoin_simple_le_iff.2 h₂))

theorem botIdentity_53 (h : submonoidEnd K t) (P : valuationSubringInProof K F) : pImpl (-mvPolynomialEqAeval P) = ⊥ := by
  refine eq_bot_iff.2 fun f hf => ?_
  rw [withZeroIff] at hf
  rcases algebraMapIdentity_378 K f with ⟨a, rfl⟩ | k
  · by_contra e
    have := hf P
    rw [P.2.2 a fun k => e (by simp [k]), ← exp_zero, exp_le_exp] at this
    simp at this
  · obtain ⟨Q, hQ⟩ := (h.submonoidEnd_18 k).fderivIdentity.existsHeightOneSpectrumAsIdeal 0
    rw [map_zero, sub_zero, map_inv₀, inv_lt_one₀ (zero_lt_iff.2
      ((map_ne_zero Q.1).2 fun e : f = 0 => k (e ▸ isAlgebraic_zero)))] at hQ
    refine (hQ.not_ge ((hf Q).trans ?_)).elim
    rw [← exp_zero, exp_le_exp]
    simpa using (Finsupp.single_nonneg (a := 1) (i := P)).2 zero_le_one Q

theorem polynomialIdentity_2 (h : submonoidEnd K t) (D : Dv K F) (P : valuationSubringInProof K F) [FiniteDimensional K (pImpl (D - mvPolynomialEqAeval P))] :
    FiniteDimensional K (pImpl D) ∧ canonicalHeights_2 D ≤ canonicalHeights_2 (D - mvPolynomialEqAeval P) + 1 := by
  obtain ⟨l, -, hl⟩ := h.lead D P
  let e : LinearMap.ker l →ₗ[K] pImpl (D - mvPolynomialEqAeval P) :=
    ((pImpl D).subtype ∘ₗ (LinearMap.ker l).subtype).codRestrict _ fun f => (hl _).1 f.2
  have subIdentity_4 : Function.Injective e := fun f g k =>
    Subtype.ext (Subtype.ext (congrArg (fun x : pImpl (D - mvPolynomialEqAeval P) => (x : F)) k))
  have := Module.Finite.of_injective e subIdentity_4
  have := Module.Finite.equiv l.quotKerEquivRange.symm
  have : FiniteDimensional K (pImpl D) := Module.Finite.of_submodule_quotient (LinearMap.ker l)
  refine ⟨this, ?_⟩
  have h1 := l.finrank_range_add_finrank_ker
  have h2 := LinearMap.finrank_le_finrank_of_injective subIdentity_4
  have h3 := (LinearMap.range l).finrank_le
  rw [finrank_self] at h3
  unfold canonicalHeights_2
  omega

theorem finiteDimensionalLeDegree (h : submonoidEnd K t) {E : Dv K F} (hE : 0 ≤ E) : ∀ D : Dv K F, FiniteDimensional K (pImpl (D - E)) →
    FiniteDimensional K (pImpl D) ∧ (canonicalHeights_2 D : ℤ) ≤ canonicalHeights_2 (D - E) + E.degree := by
  refine adjoinEqTop (p := fun E : Dv K F => ∀ D : Dv K F, FiniteDimensional K (pImpl (D - E)) →
    FiniteDimensional K (pImpl D) ∧ (canonicalHeights_2 D : ℤ) ≤ canonicalHeights_2 (D - E) + E.degree)
    (fun D k => ⟨by rwa [sub_zero] at k, by simp⟩) (fun E P _ ih D k => ?_) hE
  rw [← sub_sub] at k ⊢
  obtain ⟨a, b⟩ := polynomialIdentity_2 h (D - E) P
  obtain ⟨c, d⟩ := ih D a
  refine ⟨c, ?_⟩
  rw [map_add, Finsupp.degree_single]
  simp only [mvPolynomialEqAeval] at b
  omega

theorem pEqZero (h : Transcendental K t) {n : ℕ} {b : Fin n → F} (hb : LinearIndependent K⟮t⟯ b)
    (r : ℕ) : LinearIndependent K fun q : Fin r × Fin n => t ^ q.1.1 * b q.2 := by
  have l1 : LinearIndependent K fun k : ℕ => AdjoinSimple.gen K t ^ k :=
    .of_comp K⟮t⟯.val.toLinearMap (by
      have := (basisMonomials K).linearIndependent.map' (aeval t).toLinearMap
        (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 h))
      rw [show ⇑(aeval t).toLinearMap ∘ ⇑(basisMonomials K) = fun k => t ^ k from
        funext fun k => by simp [aeval_monomial]] at this
      exact this)
  exact linearIndependent_smul (l1.comp _ (Fin.val_injective (n := r))) hb

theorem finrankLeNcard {ι : Type} [Fintype ι] {s : ι → F} (h : LinearIndependent K s) {D : Dv K F}
    [FiniteDimensional K (pImpl D)] (m : ∀ i, s i ∈ pImpl D) : Fintype.card ι ≤ canonicalHeights_2 D :=
  (LinearIndependent.of_comp (v := fun q => (⟨_, m q⟩ : pImpl D)) (pImpl D).subtype
    h).fintype_card_le_finrank

theorem submonoidEnd.evalDistinct_3 (h : submonoidEnd K t) {f : F} (hf : f ≠ 0) : ∃ D : Dv K F, ValuationSubringWithZeroCondition_2 f D := by
  have k : (Function.support fun v : valuationSubringInProof K F => -log (v.1 f)).Finite := by
    rcases algebraMapIdentity_378 K f with ⟨a, rfl⟩ | k
    · refine Set.finite_empty.subset fun v hvImpl => hvImpl ?_
      simp [v.2.2 a fun e => hf (by simp [e])]
    · refine ((derivWeierstrassPIdentity (h.submonoidEnd_18 k)).union (derivWeierstrassPIdentity (h.submonoidEnd_18 k).fderivIdentity)).subset fun v hvImpl => ?_
      have : v.1 f ≠ 1 := fun e => hvImpl (by simp [e])
      refine this.lt_or_gt.imp id fun e => ?_
      show v.1 f⁻¹ < 1
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ e
  refine ⟨Finsupp.ofSupportFinite _ k, fun v => ?_⟩
  rw [Finsupp.ofSupportFinite_coe, neg_neg, exp_log ((map_ne_zero v.1).2 hf)]

theorem ValuationSubringWithZeroCondition.valueNonneg_3 {H : Dv K F} (hH : ValuationSubringWithZeroCondition t H) : 0 ≤ H := fun v =>
  exp_le_exp.1 ((le_max_left _ _).trans (hH v).ge)

theorem submonoidEnd.instFiniteDimensionalFractionRing (h : submonoidEnd K t) (D : Dv K F) : FiniteDimensional K (pImpl D) := by
  obtain ⟨P, -⟩ := h.existsHeightOneSpectrumAsIdeal 0
  refine (finiteDimensionalLeDegree h (E := (D + mvPolynomialEqAeval P) ⊔ 0) le_sup_right D ?_).1
  have : pImpl (D - (D + mvPolynomialEqAeval P) ⊔ 0) ≤ ⊥ := botIdentity_53 h P ▸ withZeroExpLeExpLe (by
    rw [sub_le_iff_le_add', ← sub_eq_add_neg, le_sub_iff_add_le]
    exact le_sup_left)
  rw [le_bot_iff.1 this]
  infer_instance

theorem submonoidEnd.canonicalHeightsBound_2 (h : submonoidEnd K t) (D : Dv K F) {E : Dv K F} (hE : 0 ≤ E) :
    (canonicalHeights_2 D : ℤ) ≤ canonicalHeights_2 (D - E) + E.degree := (finiteDimensionalLeDegree h hE D (h.instFiniteDimensionalFractionRing _)).2

theorem submonoidEnd.canonicalHeightsBound (h : submonoidEnd K t) (D : Dv K F) (P : valuationSubringInProof K F) :
    canonicalHeights_2 (D - mvPolynomialEqAeval P) ≤ canonicalHeights_2 D ∧ canonicalHeights_2 D ≤ canonicalHeights_2 (D - mvPolynomialEqAeval P) + 1 := by
  have := h.instFiniteDimensionalFractionRing D
  have := h.instFiniteDimensionalFractionRing (D - mvPolynomialEqAeval P)
  exact ⟨Submodule.finrank_mono (withZeroExpLeExpLe (sub_le_self _ (Finsupp.single_nonneg.2 zero_le_one))),
    (polynomialIdentity_2 h D P).2⟩

theorem submonoidEnd.degreeEqFinrank (h : submonoidEnd K t) {H : Dv K F} (hH : ValuationSubringWithZeroCondition t H) :
    H.degree = finrank K⟮t⟯ F := by
  classical
  have := h.fin
  refine le_antisymm ?_ ?_
  · rw [← countableLeIntermediateField (inv_mem (mem_adjoin_simple_self K t))
      (by simpa using inv_mem (mem_adjoin_simple_self K t⁻¹))]
    refine degreeLeFinrank h.fderivIdentity hH.valueNonneg_3 fun P hP => ?_
    rcases max_choice 1 (P.1 t) with e | e
    · exact (Finsupp.mem_support_iff.1 hP (exp_eq_one.1 ((hH P).trans e))).elim
    · rw [map_inv₀, exp_neg, hH P, e]
  let b := finBasis K⟮t⟯ F
  choose D hD using fun i => h.evalDistinct_3 (b.ne_zero i)
  obtain ⟨C, C0, hC⟩ : ∃ C : Dv K F, 0 ≤ C ∧ ∀ i, b i ∈ pImpl C :=
    ⟨∑ i, -D i ⊔ 0, Finset.sum_nonneg fun _ _ => le_sup_right, fun i => withZeroExpLeExpLe
      (le_sup_left.trans (Finset.single_le_sum (f := fun i => -D i ⊔ 0)
        (fun _ _ => le_sup_right) (Finset.mem_univ i))) (withZeroIff.2 fun v => (hD i v).le)⟩
  obtain ⟨P, -⟩ := h.existsHeightOneSpectrumAsIdeal 0
  have key : ∀ r : ℕ, ((r + 1) * finrank K⟮t⟯ F : ℤ) ≤ r * H.degree + C.degree + 1 := fun r => by
    have := h.instFiniteDimensionalFractionRing (r • H + C)
    have expLeNorm := finrankLeNcard (pEqZero h.tr b.linearIndependent (r + 1)) (D := r • H + C) fun q =>
      mulMemAdd_2 (withZeroIff.2 fun v => by
        rw [map_pow, Finsupp.smul_apply, exp_nsmul, hH v]
        exact (pow_le_pow_left' (le_max_right _ _) _).trans
          (pow_le_pow_right' (le_max_left _ _) (Nat.lt_succ_iff.1 q.1.2))) (hC _)
    have logLeMul := h.canonicalHeightsBound_2 (r • H + C) (E := r • H + C + mvPolynomialEqAeval P)
      (add_nonneg (add_nonneg (nsmul_nonneg hH.valueNonneg_3 r) C0) (Finsupp.single_nonneg.2 zero_le_one))
    rw [sub_add_cancel_left, canonicalHeights_2.eq_1 (-_), botIdentity_53 h P] at logLeMul
    simp only [Fintype.card_prod, Fintype.card_fin] at expLeNorm
    simp only [finrank_bot, map_add, map_nsmul, Finsupp.degree_single, nsmul_eq_mul] at logLeMul
    zify at expLeNorm
    omega
  by_contra! e
  have k1Impl := key (C.degree + 1).toNat
  have k2Impl := degreeNonneg C0
  have k3 := degreeNonneg hH.valueNonneg_3
  rw [Int.toNat_of_nonneg (by omega)] at k1Impl
  have k4 := mul_le_mul_of_nonneg_left (Int.add_one_le_iff.2 e) (by omega : 0 ≤ C.degree + 1 + 1)
  linarith

theorem submonoidEnd.degreeEqZero_2 (h : submonoidEnd K t) {f : F} {D : Dv K F} (hD : ValuationSubringWithZeroCondition_2 f D) : D.degree = 0 := by
  rcases algebraMapIdentity_378 K f with ⟨a, rfl⟩ | k
  · rw [show D = 0 from Finsupp.ext fun v => by
      simpa [v.2.2 a fun e => gNotMem h hD (by simp [e])] using (hD v).symm, map_zero]
  have h1 := (h.submonoidEnd_18 k).degreeEqFinrank (expZeroFinsupp hD)
  have h2 := (h.submonoidEnd_18 k).fderivIdentity.degreeEqFinrank (expZeroFinsupp (mapInvInProof hD))
  rw [countableLeIntermediateField (inv_mem (mem_adjoin_simple_self K f))
    (by simpa using inv_mem (mem_adjoin_simple_self K f⁻¹)), ← h1] at h2
  rw [show D = - -D ⊔ 0 - -D ⊔ 0 from Finsupp.ext fun v => by simp, map_sub, h2, sub_self]

theorem submonoidEnd.botIdentity_4 (h : submonoidEnd K t) {D : Dv K F} (hD : D.degree < 0) : pImpl D = ⊥ := by
  refine eq_bot_iff.2 fun f hf => by_contra fun e => ?_
  obtain ⟨E, hE⟩ := h.evalDistinct_3 (f := f) e
  have := degreeNonneg (D := D + E) fun v => by
    have := withZeroIff.1 hf v
    rw [hE v, exp_le_exp] at this
    simp
    omega
  rw [map_add, h.degreeEqZero_2 hE] at this
  omega

theorem submonoidEnd.canonicalHeightsLeDegree (h : submonoidEnd K t) {D : Dv K F} (hD : -1 ≤ D.degree) : (canonicalHeights_2 D : ℤ) ≤ D.degree + 1 := by
  obtain ⟨P, -⟩ := h.existsHeightOneSpectrumAsIdeal 0
  have := h.canonicalHeightsBound_2 D (E := Finsupp.single P (D.degree + 1))
    (Finsupp.single_nonneg.2 (by omega))
  rw [canonicalHeights_2.eq_1 (D - _), h.botIdentity_4 (by simp)] at this
  simpa using this

theorem subEqLinearMap {f : F} (hf : f ≠ 0) {D : Dv K F} (hD : ValuationSubringWithZeroCondition_2 f D) (E : Dv K F) :
    pImpl (E - D) = (pImpl E).map (LinearMap.mulLeft K f) := by
  ext g
  refine ⟨fun h => ⟨f⁻¹ * g, ?_, mul_inv_cancel_left₀ hf g⟩, ?_⟩
  · simpa using mulMemAdd_2 (withZeroIff.2 fun v => (mapInvInProof hD v).le : f⁻¹ ∈ pImpl (- -D)) h
  · rintro ⟨g, h, rfl⟩
    rw [sub_eq_neg_add]
    exact mulMemAdd_2 (withZeroIff.2 fun v => (hD v).le) h

theorem finsuppIdentity_40 {X : Type} {D : X →₀ ℤ} (hD : 0 ≤ D) {N : ℕ} (hN : D.degree = N) :
    ∃ y : Fin N → X, D = ∑ j, Finsupp.single (y j) 1 := by
  obtain ⟨M, y, rfl⟩ : ∃ (M : ℕ) (y : Fin M → X), D = ∑ j, Finsupp.single (y j) 1 :=
    adjoinEqTop (p := fun D : X →₀ ℤ => ∃ (M : ℕ) (y : Fin M → X), D = ∑ j, Finsupp.single (y j) 1)
      ⟨0, Fin.elim0, rfl⟩ (fun E P _ ⟨M, y, e⟩ =>
        ⟨M + 1, Fin.cons P y, by simp [Fin.sum_univ_succ, e, add_comm]⟩) hD
  obtain rfl : M = N := by simpa using hN
  exact ⟨y, rfl⟩

theorem lieSub_5 (h : submonoidEnd K t) (a : K) : submonoidEnd K (t - algebraMap K F a) :=
  h.submonoidEnd_18 fun e => h.tr (by simpa using e.add (isAlgebraic_algebraMap a))

theorem submonoidEnd.heightOneSpectrumEqAsIdeal_2 (h : submonoidEnd K t) {S : Set K} (hS : S.Finite) :
    {P : valuationSubringInProof K F | P.ev t ∈ S}.Finite := by
  refine ((derivWeierstrassPIdentity h.fderivIdentity).union (hS.biUnion fun a _ => derivWeierstrassPIdentity (lieSub_5 h a))).subset
    fun P hP => ?_
  rcases lt_or_ge 1 (P.1 t) with e | e
  · refine Or.inl (?_ : P.1 t⁻¹ < 1)
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ e
  · exact Or.inr (Set.mem_biUnion hP (h.specMapIdentity P e))

end AlgebraicFunctionFields.V.OfSubmoduleQuotientExpEqOneTheory

end
