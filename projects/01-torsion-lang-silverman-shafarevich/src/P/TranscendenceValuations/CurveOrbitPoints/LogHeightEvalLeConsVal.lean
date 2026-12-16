import P.TranscendenceValuations.CurveOrbitPoints.TransitionMap3
import P.TranscendenceValuations.CurveOrbitPoints.Split

namespace FunctionFieldHeights.subringInProof_7
open MvPolynomial NumberField Height Filter
noncomputable section
variable {U : Ultrafilter ℕ} {Φ : Type} [Field Φ] [Algebra AlgebraicClosureCarrier Φ] (σ : SequenceOfBlowups_2 U Φ) (t : Φ)

def subringInProof_10 (P : ∀ (K : Subfield AlgebraicClosureCarrier) [NumberField K], ℕ → FinitePlace K → Prop) : Prop :=
  ∃ G' : Finset Φ, ∀ (K : Subfield AlgebraicClosureCarrier) [NumberField K], (∀ g ∈ G', g ∈ σ.subfieldInProof_21 K) →
    ∃ T₁ : Finset (FinitePlace K), ∀ᶠ n in U, ∀ w ∉ T₁, w (σ.polynomialInProof K n t) ≤ 1 → P K n w

variable {σ t} {P Q : ∀ (K : Subfield AlgebraicClosureCarrier) [NumberField K], ℕ → FinitePlace K → Prop}

theorem subringInProof_10.mono (h : subringInProof_10 σ t P) (hPQ : ∀ (K : Subfield AlgebraicClosureCarrier) [NumberField K] n w, P K n w → Q K n w) : subringInProof_10 σ t Q :=
  h.imp fun _ h K _ hK => (h K hK).imp fun _ h => h.mono fun n h w hw hi => hPQ K n w (h w hw hi)

theorem subringGt_8 {ι : Type} [Finite ι] {P : ι → ∀ (K : Subfield AlgebraicClosureCarrier) [NumberField K], ℕ → FinitePlace K → Prop}
    (h : ∀ i, subringInProof_10 σ t (P i)) : subringInProof_10 σ t fun K _ n w => ∀ i, P i K n w := by
  classical
  have := Fintype.ofFinite ι
  choose G hG using h
  refine ⟨Finset.univ.biUnion G, fun K _ hK => ?_⟩
  choose T hT using fun i => hG i K fun g hg => hK g (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hg⟩)
  exact ⟨Finset.univ.biUnion T, (eventually_all.2 hT).mono fun n h w hw hi i =>
    h i w (fun h' => hw (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, h'⟩)) hi⟩

theorem subringInProof_10.depGt (h : subringInProof_10 σ t P) (h' : subringInProof_10 σ t Q) : subringInProof_10 σ t fun K _ n w => P K n w ∧ Q K n w := by
  classical
  obtain ⟨G, hG⟩ := h
  obtain ⟨G', hG'⟩ := h'
  refine ⟨G ∪ G', fun K _ hK => ?_⟩
  obtain ⟨T, hT⟩ := hG K fun g hg => hK g (Finset.mem_union_left _ hg)
  obtain ⟨T', hT'⟩ := hG' K fun g hg => hK g (Finset.mem_union_right _ hg)
  exact ⟨T ∪ T', (hT.and hT').mono fun n h w hw hi => ⟨h.1 w (fun e => hw (Finset.mem_union_left _ e)) hi,
    h.2 w (fun e => hw (Finset.mem_union_right _ e)) hi⟩⟩

theorem mvPolynomialEqZero_30 {ι : Type} [Fintype ι] (y : ι → Φ) (A B : MvPolynomial ι ℤ) (h : aeval y A = aeval y B) :
    subringInProof_10 σ t fun K _ n _ => aeval (fun i => σ.polynomialInProof K n (y i)) A = aeval (fun i => σ.polynomialInProof K n (y i)) B := by
  classical
  refine ⟨Finset.univ.image y, fun K _ hK => ⟨∅, ?_⟩⟩
  have hy := fun i => hK _ (Finset.mem_image_of_mem y (Finset.mem_univ i))
  exact ((σ.aevalIdentity_172 y hy A).and (σ.aevalIdentity_172 y hy B)).mono fun n hn _ _ _ =>
    hn.1.symm.trans ((congrArg (σ.polynomialInProof K n) h).trans hn.2)

theorem polynomialEqTransitionMap (σ : SequenceOfBlowups_2 U Φ) (K : Subfield AlgebraicClosureCarrier) (c : AlgebraicClosureCarrier) :
    ∀ᶠ n in U, σ.polynomialInProof K n (algebraMap AlgebraicClosureCarrier Φ c) = transitionMapImpl K c := (σ.const c).mono fun _ h => congrArg (transitionMapImpl K) h

theorem oneBound_209 {K : Type} [Field K] [NumberField K] (c : K) :
    ∃ T : Finset (FinitePlace K), ∀ w ∉ T, w c ≤ 1 := by
  by_cases h : c = 0
  · exact ⟨∅, fun w _ => by rw [h, map_zero]; exact zero_le_one⟩
  · exact ⟨(heightOneSpectrumDistinct_2 h).toFinset, fun w hw => (not_not.1 ((heightOneSpectrumDistinct_2 h).mem_toFinset.not.1 hw)).le⟩

theorem subringGtPolynomial {g : Φ} (hg : g ∈ Algebra.adjoin AlgebraicClosureCarrier {t}) : subringInProof_10 σ t fun K _ n w => w (σ.polynomialInProof K n g) ≤ 1 := by
  induction hg using Algebra.adjoin_induction with
  | mem x hx => exact ⟨∅, fun K _ _ => ⟨∅, .of_forall fun n w _ h => Set.mem_singleton_iff.1 hx ▸ h⟩⟩
  | algebraMap c =>
    refine ⟨∅, fun K _ _ => (oneBound_209 (transitionMapImpl K c)).imp fun T hT => (polynomialEqTransitionMap σ K c).mono fun n h w hw _ => ?_⟩
    beta_reduce
    rw [h]
    exact hT w hw
  | add x y _ _ hx hy =>
    refine ((hx.depGt hy).depGt (mvPolynomialEqZero_30 ![x, y, x + y] (X 2) (X 0 + X 1) (by simp))).mono fun K _ n w h => ?_
    have e : σ.polynomialInProof K n (x + y) = σ.polynomialInProof K n x + σ.polynomialInProof K n y := by simpa using h.2
    rw [e]
    exact (w.add_le _ _).trans (max_le h.1.1 h.1.2)
  | mul x y _ _ hx hy =>
    refine ((hx.depGt hy).depGt (mvPolynomialEqZero_30 ![x, y, x * y] (X 2) (X 0 * X 1) (by simp))).mono fun K _ n w h => ?_
    have e : σ.polynomialInProof K n (x * y) = σ.polynomialInProof K n x * σ.polynomialInProof K n y := by simpa using h.2
    rw [e, map_mul]
    exact mul_le_one₀ h.1.1 (apply_nonneg _ _) h.1.2

theorem sumEqRange_2 {K ι : Type} [Field K] [NumberField K] (w : FinitePlace K) (s : Finset ι) (f : ι → K) {c : ℝ}
    (hc : 0 < c) (h : ∀ i ∈ s, w (f i) < c) : w (∑ i ∈ s, f i) < c :=
  Finset.sum_induction f (fun x => w x < c) (fun a b ha hb => (w.add_le a b).trans_lt (max_lt ha hb))
    (by rwa [map_zero]) h

theorem isIntegralInProof_65 {g : Φ} (hg : IsIntegral (Algebra.adjoin AlgebraicClosureCarrier {t}) g) :
    subringInProof_10 σ t fun K _ n w => w (σ.polynomialInProof K n g) ≤ 1 := by
  obtain ⟨p, hp, h0⟩ := hg
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, map_one, one_mul,
    Finset.sum_range] at h0
  refine ((subringGt_8 fun i : Fin p.natDegree => subringGtPolynomial (σ := σ) (p.coeff i).2).depGt
    (mvPolynomialEqZero_30 (fun o : Option (Fin p.natDegree) => o.elim g fun i => (p.coeff i : Φ)) (-X none ^ p.natDegree)
      (∑ i : Fin p.natDegree, X (some i) * X none ^ (i : ℕ)) ?_)).mono fun K _ n w h => not_lt.1 fun hlt => ?_
  · simp only [map_neg, map_pow, map_sum, map_mul, aeval_X, Option.elim_none, Option.elim_some]
    exact neg_eq_of_add_eq_zero_left h0
  · have e := h.2
    simp only [map_neg, map_pow, map_sum, map_mul, aeval_X, Option.elim_none, Option.elim_some] at e
    have := sumEqRange_2 w Finset.univ (fun i : Fin p.natDegree => σ.polynomialInProof K n (p.coeff i) * σ.polynomialInProof K n g ^ (i : ℕ))
      (pow_pos (zero_lt_one.trans hlt) p.natDegree) fun i _ => by
        rw [map_mul, map_pow]
        exact (mul_le_of_le_one_left (by positivity) (h.1 i)).trans_lt (pow_lt_pow_right₀ hlt i.2)
    rw [← e, map_neg_eq_map, map_pow] at this
    exact lt_irrefl _ this

variable [IrreducibleSubmoduleCondition AlgebraicClosureCarrier Φ] (ht : Transcendental AlgebraicClosureCarrier t)
include ht

theorem depEqConstantCoeff {f : Φ} (hf : f ≠ 0) (Z : Finset (PlaceImpl AlgebraicClosureCarrier Φ)) (hZImpl : ∀ v : PlaceImpl AlgebraicClosureCarrier Φ, v.WithTopCondition f 1 → v ∈ Z)
    {κ : Type} [Finite κ] (γ : Z → κ → Φ) (h0 : ∀ z k, ∀ v : PlaceImpl AlgebraicClosureCarrier Φ, v.WithTopCondition t 0 → v.WithTopCondition (γ z k) 0)
    (h1 : ∀ (z : Z) k, z.1.WithTopCondition (γ z k) 1) :
    subringInProof_10 σ t fun K _ n w => w (σ.polynomialInProof K n f) < 1 → ∃ z, ∀ k, w (σ.polynomialInProof K n (γ z k)) < 1 := by
  classical
  obtain ⟨N, hN⟩ := Finite.exists_le fun z : Z => (z.1.valuationIdentity f).toNat
  have key : ∀ ch : Z → κ, subringInProof_10 σ t fun K _ n w => w (σ.polynomialInProof K n f) < 1 → ∃ z, w (σ.polynomialInProof K n (γ z (ch z))) < 1 := fun ch => by
    have hb : IsIntegral (Algebra.adjoin AlgebraicClosureCarrier {t}) ((∏ z, γ z (ch z)) ^ N * f⁻¹) := (isIntegralIffMonic ht _).2 fun v hvImpl => by
      have h2 := v.valuationIdentity_16 f⁻¹
      rw [PlaceImpl.orderIdentity] at h2
      by_cases valueInProof_5 : v ∈ Z
      · have h3 := PlaceImpl.WithTopCondition.inlMemInr (v := v) (s := Finset.univ) (u := fun z => γ z (ch z))
          (n := fun z : Z => if z = ⟨v, valueInProof_5⟩ then 1 else 0) fun z _ => by
            beta_reduce
            split_ifs with e
            · subst e
              exact h1 ⟨v, valueInProof_5⟩ _
            · exact h0 _ _ v hvImpl
        rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)] at h3
        have h4 : (v.valuationIdentity f).toNat ≤ N := hN ⟨v, valueInProof_5⟩
        exact ((h3.pow N).mul h2).mono (by omega)
      · have h3 := PlaceImpl.WithTopCondition.inlMemInr (v := v) (s := Finset.univ) (u := fun z => γ z (ch z)) (n := fun _ => 0)
          fun z _ => h0 _ _ v hvImpl
        have h4 := mt (v.valuationIff_3 hf).2 (mt (hZImpl v) valueInProof_5)
        rw [Finset.sum_const_zero] at h3
        exact ((h3.pow N).mul h2).mono (by omega)
    refine ((isIntegralInProof_65 hb).depGt (mvPolynomialEqZero_30 (Sum.elim (fun z => γ z (ch z)) ![f, (∏ z, γ z (ch z)) ^ N * f⁻¹])
      ((∏ z : Z, X (.inl z)) ^ N) (X (.inr 1) * X (.inr 0)) (by simp [hf]))).mono fun K _ n w h hlt => ?_
    have e := congrArg w h.2
    simp only [map_pow, map_prod, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val] at e
    by_contra hno
    refine (mul_lt_one_of_nonneg_of_lt_one_right h.1 (apply_nonneg _ _) hlt).not_ge (e ▸ one_le_pow₀ ?_)
    exact Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl
      fun z _ => not_lt.1 fun h => hno ⟨z, h⟩
  refine (subringGt_8 key).mono fun K _ n w h hlt => by_contra fun hno => ?_
  push Not at hno
  choose ch hch using hno
  obtain ⟨z, hz⟩ := h ch hlt
  exact hz.not_ge (hch z)

theorem polynomialLePow_3 {f : Φ} (hf : f ≠ 0) (Z : Finset (PlaceImpl AlgebraicClosureCarrier Φ)) (hZImpl : ∀ v : PlaceImpl AlgebraicClosureCarrier Φ, v.WithTopCondition f 1 → v ∈ Z)
    (hMem_26 : ∀ v ∈ Z, v.WithTopCondition t 0) (G : Finset Φ) (hG : ∀ g ∈ G, ∀ v : PlaceImpl AlgebraicClosureCarrier Φ, v.WithTopCondition t 0 → v.WithTopCondition g 0) :
    subringInProof_10 σ t fun K _ n w => w (σ.polynomialInProof K n f) < 1 →
      ∃ v ∈ Z, ∀ g ∈ G, ∀ M : ℕ, v.WithTopCondition g M → w (σ.polynomialInProof K n g) ≤ (idealEqLog w)⁻¹ ^ M := by
  have hτ : ∀ z : Z, ∃ τ, IsIntegral (Algebra.adjoin AlgebraicClosureCarrier {t}) τ ∧ z.1.WithTopCondition τ 1 ∧ ¬ z.1.WithTopCondition τ 2 := fun z => by
    have h1 : z.1.WithTopCondition z.1.valuationIdentity_2 1 := (z.1.valuationIff_3 z.1.valuationIdentityNeZero_2).2 z.1.valuationIdentityEqOne.ge
    obtain ⟨b, s, hb, hs, hs1, e⟩ := z.1.isHomogeneousNeAeval ht (hMem_26 _ z.2) (h1.mono zero_le_one)
    refine ⟨b, hb, e ▸ h1.mul ((isIntegralIffMonic ht s).1 hs _ (hMem_26 _ z.2)), fun h => ?_⟩
    have h2 := h.intermediateFieldGt (h1.mul hs1)
    rw [← e, ← mul_sub, sub_sub_cancel, mul_one, z.1.valuationIff_3 z.1.valuationIdentityNeZero_2, z.1.valuationIdentityEqOne] at h2
    omega
  choose τ inlInProof_57 hτ1 hτ2 using hτ
  have hfr : ∀ (z : Z) (g : G), ∃ b s, IsIntegral (Algebra.adjoin AlgebraicClosureCarrier {t}) b ∧ IsIntegral (Algebra.adjoin AlgebraicClosureCarrier {t}) s ∧
      z.1.WithTopCondition (s - 1) 1 ∧ g * s = b * τ z ^ (z.1.valuationIdentity g).toNat := fun z g => by
    have h0 : τ z ≠ 0 := fun e => hτ2 z (e ▸ z.1.genInProof_2 _)
    have h1 : z.1.WithTopCondition (τ z)⁻¹ (-1) := (z.1.valuationIff_3 (inv_ne_zero h0)).2 (by
      have := mt (z.1.valuationIff_3 h0).2 (hτ2 z)
      rw [PlaceImpl.orderIdentity]
      omega)
    have h2 : z.1.WithTopCondition g (z.1.valuationIdentity g).toNat := z.1.valuationIdentityIff_4.2 ((z.1.valuationIdentityIff_4.1 (hG g g.2 _ (hMem_26 _ z.2))).imp_right fun h => by
      omega)
    obtain ⟨b, s, hb, hs, hs1, e⟩ := z.1.isHomogeneousNeAeval ht (hMem_26 _ z.2) ((h2.mul (h1.pow (z.1.valuationIdentity g).toNat)).mono (by omega))
    refine ⟨b, s, hb, hs, hs1, ?_⟩
    rw [← e, mul_right_comm, mul_assoc g.1, ← mul_pow, inv_mul_cancel₀ h0, one_pow, mul_one]
  choose b s hb hs hs1 e using hfr
  refine (((depEqConstantCoeff (σ := σ) ht hf Z hZImpl (fun z (o : Option G) => o.elim (τ z) fun g => s z g - 1) ?_ ?_).depGt
    (mvPolynomialEqZero_30 ![(0 : Φ)] (X 0) 0 (by simp))).depGt ((subringGt_8 fun z => subringGt_8 fun g => isIntegralInProof_65 (hb z g)).depGt
    (subringGt_8 fun z => subringGt_8 fun g : G => mvPolynomialEqZero_30 ![g.1, s z g - 1, b z g, τ z] (X 0 * (X 1 + 1))
      (X 2 * X 3 ^ (z.1.valuationIdentity g).toNat) (by simpa using e z g)))).mono fun K _ n w h hlt => ?_
  · rintro z (_ | g) v hvImpl
    exacts [(isIntegralIffMonic ht _).1 (inlInProof_57 z) v hvImpl, ((isIntegralIffMonic ht _).1 (hs z g) v hvImpl).intermediateFieldGt v.nonunitsIff]
  · rintro z (_ | g)
    exacts [hτ1 z, hs1 z g]
  obtain ⟨z, hz⟩ := h.1.1 hlt
  have hN := oneStrictBound_17 w
  refine ⟨z, z.2, fun g hg M hM => ?_⟩
  rcases z.1.valuationIdentityIff_4.1 hM with rfl | hM
  · have : σ.polynomialInProof K n 0 = 0 := by simpa using h.1.2
    rw [this, map_zero]
    positivity
  have e1 := congrArg w (h.2.2 z ⟨g, hg⟩)
  simp only [map_pow, map_mul, map_add, map_one, aeval_X, Matrix.cons_val] at e1
  have e2 : 1 ≤ w (σ.polynomialInProof K n (s z ⟨g, hg⟩ - 1) + 1) := by
    have := w.add_le (σ.polynomialInProof K n (s z ⟨g, hg⟩ - 1) + 1) (-σ.polynomialInProof K n (s z ⟨g, hg⟩ - 1))
    rw [add_neg_cancel_comm, map_one, map_neg_eq_map] at this
    exact (le_max_iff.1 this).resolve_right (hz (some ⟨g, hg⟩)).not_ge
  calc w (σ.polynomialInProof K n g) ≤ _ := le_mul_of_one_le_right (apply_nonneg _ _) e2
    _ = _ := e1
    _ ≤ w (σ.polynomialInProof K n (τ z)) ^ (z.1.valuationIdentity g).toNat := mul_le_of_le_one_left (by positivity) (h.2.1 z ⟨g, hg⟩)
    _ ≤ (idealEqLog w)⁻¹ ^ (z.1.valuationIdentity g).toNat := pow_le_pow_left₀ (apply_nonneg _ _) (eqOrNeMapZeroLe w (hz none)) _
    _ ≤ _ := pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hN.le) (by omega)

omit [IrreducibleSubmoduleCondition AlgebraicClosureCarrier Φ] ht in
theorem logHeightBound_90 {K κ : Type} [Field K] [NumberField K] [Fintype κ] (a : ℕ) (c : Fin (a + 1) × κ → K) :
    ∃ C : ℝ, ∀ (x : K) (ω : κ → K),
      logHeight₁ (∑ p, c p * (x ^ (p.1 : ℕ) * ω p.2)) ≤ a * logHeight₁ x + ∑ j, logHeight₁ (ω j) + C := by
  obtain ⟨C₁, h1⟩ := logHeight_eval_le' (K := K) (N := a)
    (p := fun i : Fin (a + 1) => (X 0 ^ (i : ℕ) * X 1 ^ (a - i) : MvPolynomial (Fin 2) K)) fun i => by
      have := (isHomogeneous_X_pow (R := K) (0 : Fin 2) i).mul (isHomogeneous_X_pow (R := K) (1 : Fin 2) (a - i))
      rwa [Nat.add_sub_cancel' (Nat.lt_succ_iff.1 i.2)] at this
  obtain ⟨C₂, h2⟩ := logHeight_eval_le' (K := K) (N := 1)
    (p := ![∑ p, C (c p) * X (p.1, some p.2), (X (0, none) : MvPolynomial (Fin (a + 1) × Option κ) K)])
    (Fin.forall_fin_two.2 ⟨IsHomogeneous.sum _ _ _ fun p _ => isHomogeneous_C_mul_X _ _, isHomogeneous_X _ _⟩)
  refine ⟨C₁ + C₂, fun x ω => ?_⟩
  have e1 := h1 ![x, 1]
  have e2 := h2 fun p => x ^ (p.1 : ℕ) * p.2.elim 1 ω
  have e3Impl := logHeightBound_19 (fun o : Option κ => o.elim 1 ω) (j := none) one_ne_zero
  have e4 : (fun j => eval (fun p : Fin (a + 1) × Option κ => x ^ (p.1 : ℕ) * p.2.elim 1 ω)
      (![∑ p, C (c p) * X (p.1, some p.2), X (0, none)] j)) = ![∑ p, c p * (x ^ (p.1 : ℕ) * ω p.2), 1] := by
    funext j
    fin_cases j <;> simp
  rw [e4, ← logHeight₁_eq_logHeight, logHeight_fun_mul_eq (x := fun i : Fin (a + 1) => x ^ (i : ℕ))
    (fun h => by simpa using congrFun h 0) (y := fun o : Option κ => o.elim 1 ω) fun h => by simpa using congrFun h none]
    at e2
  simp only [map_mul, map_pow, eval_X, Matrix.cons_val, one_pow, mul_one, ← logHeight₁_eq_logHeight] at e1
  simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, div_one, logHeight₁_one, zero_add] at e3Impl
  push_cast at e2
  linarith

theorem existsPrimeCharP : ∃ c : ℝ, ∀ (S : Finset (PlaceImpl AlgebraicClosureCarrier Φ)) (M : ℕ), (∀ v ∈ S, v.WithTopCondition t 0) → ∃ (A : Φ) (G' : Finset Φ),
    (∀ v : PlaceImpl AlgebraicClosureCarrier Φ, v.WithTopCondition t 0 → v.WithTopCondition A 0) ∧ (∀ v ∈ S, v.WithTopCondition A M) ∧
    ∀ (K : Subfield AlgebraicClosureCarrier) [NumberField K], (∀ g ∈ G', g ∈ σ.subfieldInProof_21 K) → ∃ C : ℝ, ∀ᶠ n in U, σ.polynomialInProof K n A ≠ 0 ∧
      logHeight₁ (σ.polynomialInProof K n A) ≤ (M * (S.card / asIdealEqP AlgebraicClosureCarrier t) + c) * logHeight₁ (σ.polynomialInProof K n t) + C := by
  classical
  obtain ⟨ω, hω, hli⟩ := linearIndependentIffSubmodule ht
  choose c G hc using fun j => σ.exceptionalLeLogHeight ht (ω j)
  refine ⟨∑ j, c j, fun S M hS => ?_⟩
  have hδ := finrankBound_5 ht
  have hm : ∀ v : PlaceImpl AlgebraicClosureCarrier Φ, v.WithTopCondition t 0 → ∀ p : Fin (M * S.card / asIdealEqP AlgebraicClosureCarrier t + 1) × Fin (asIdealEqP AlgebraicClosureCarrier t),
      v.WithTopCondition (t ^ (p.1 : ℕ) * ω p.2) 0 := fun v hvImpl p => by
    simpa using (hvImpl.pow p.1).mul ((isIntegralIffMonic ht _).1 (hω p.2) v hvImpl)
  obtain ⟨e, he0, he⟩ := sumDistinct_5 _ S M (fun v hvImpl => hm v (hS v hvImpl)) (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm _ (asIdealEqP AlgebraicClosureCarrier t)]
    exact Nat.lt_mul_div_succ _ hδ)
  have ha : ((M * S.card / asIdealEqP AlgebraicClosureCarrier t : ℕ) : ℝ) ≤ M * (S.card / asIdealEqP AlgebraicClosureCarrier t) := by
    rw [← mul_div_assoc, ← Nat.cast_mul]
    exact Nat.cast_div_le
  generalize M * S.card / asIdealEqP AlgebraicClosureCarrier t = a at hm e he0 he ha
  have hA0Impl : ∑ p : Fin (a + 1) × Fin (asIdealEqP AlgebraicClosureCarrier t), e p • (t ^ (p.1 : ℕ) * ω p.2) ≠ 0 := fun h =>
    he0 (funext (Fintype.linearIndependent_iff.1 (hli.comp (Prod.map Fin.val id)
      (Fin.val_injective.prodMap Function.injective_id)) e h))
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ p : Fin (a + 1) × Fin (asIdealEqP AlgebraicClosureCarrier t), e p • (t ^ (p.1 : ℕ) * ω p.2) := ⟨_, rfl⟩
  let y : (Fin (a + 1) × Fin (asIdealEqP AlgebraicClosureCarrier t)) ⊕ Option (Fin (asIdealEqP AlgebraicClosureCarrier t)) → Φ :=
    Sum.elim (fun p => algebraMap AlgebraicClosureCarrier Φ (e p)) fun o => o.elim t ω
  refine ⟨A, insert A (Finset.univ.image y ∪ Finset.univ.biUnion G),
    fun v hvImpl => hA ▸ PlaceImpl.WithTopCondition.mprInProof fun p _ => (hm v hvImpl p).smul _, hA ▸ he, fun K _ hK => ?_⟩
  obtain ⟨C, hC⟩ := logHeightBound_90 a fun p => transitionMapImpl K (e p)
  have h1 := σ.aevalIdentity_172 y (fun i => hK _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
    (Finset.mem_image_of_mem y (Finset.mem_univ i)))))
    (∑ p, X (.inl p) * (X (.inr none) ^ (p.1 : ℕ) * X (.inr (some p.2))))
  have h2 := eventually_all.2 fun j => hc j K fun g hg => hK g (Finset.mem_insert_of_mem (Finset.mem_union_right _
    (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, hg⟩)))
  have h3 : ∀ᶠ n in U, σ.val n A ∈ K := hK A (Finset.mem_insert_self _ _)
  simp only [map_sum, map_mul, map_pow, aeval_X, y, Sum.elim_inl, Sum.elim_inr, Option.elim_none, Option.elim_some,
    ← Algebra.smul_def, ← hA] at h1
  refine ⟨C, ?_⟩
  filter_upwards [h1, h2, h3, σ.valuationNeZero (hA ▸ hA0Impl : A ≠ 0), eventually_all.2 fun p => polynomialEqTransitionMap σ K (e p)]
    with n e1 e2 e3Impl e4 e5
  refine ⟨fun h => e4 ((transitionMapEqC e3Impl).symm.trans (congrArg Subtype.val h)), ?_⟩
  have e6 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => e2 j
  have e7Impl := mul_le_mul_of_nonneg_right ha (zero_le_logHeight₁ (σ.polynomialInProof K n t))
  have e8 := hC (σ.polynomialInProof K n t) fun j => σ.polynomialInProof K n (ω j)
  rw [← Finset.sum_mul] at e6
  simp only [e5] at e1
  rw [e1]
  linarith

end
end FunctionFieldHeights.subringInProof_7
