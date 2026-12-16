module
public import P.DiophantineApplications.OrbitPrimitiveDivisors.FinrankConditionCondition

@[expose] public section

noncomputable section

namespace Corollaries

open MvPolynomial FormMvPolynomialHomogeneousFormData IsFixedPtIsPeriodicPtTheory

section SubgroupCoreConditionCondition
variable {F K : Type} [Field F] [Field K] [Algebra F K]

private def mvPolynomialZMod (G : MvPolynomial (Fin 2) F) (u v : Fin 2 → K) : Polynomial K :=
  aeval (fun e => Polynomial.C (u e) + Polynomial.X * Polynomial.C (v e)) G

private theorem evalEqAeval_43 (G : MvPolynomial (Fin 2) F) (u v : Fin 2 → K) (t : K) :
    (mvPolynomialZMod G u v).eval t = aeval (u + t • v) G := by
  have h := congrArg (fun φ => φ G) (MvPolynomial.comp_aeval
    (fun e => Polynomial.C (u e) + Polynomial.X * Polynomial.C (v e))
    ((Polynomial.aeval t).restrictScalars F))
  have hf : (fun e => (Polynomial.aeval t).restrictScalars F
      (Polynomial.C (u e) + Polynomial.X * Polynomial.C (v e))) = u + t • v := by
    funext e
    change Polynomial.aeval t _ = _
    rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply,
      RingHom.id_apply, mul_comm]
  simp only [AlgHom.coe_comp, Function.comp_apply] at h
  rw [hf] at h
  rw [mvPolynomialZMod, ← Polynomial.coe_aeval_eq_eval, ← h]
  rfl

private theorem natDegreeEqAeval_3 {G : MvPolynomial (Fin 2) F} {n : ℕ}
    (hG : G.IsHomogeneous n) (u v : Fin 2 → K) :
    (mvPolynomialZMod G u v).natDegree ≤ n ∧ (mvPolynomialZMod G u v).coeff n = aeval v G := by
  have hl : ∀ e, (Polynomial.C (u e) + Polynomial.X * Polynomial.C (v e)).natDegree ≤ 1 := by
    intro e; compute_degree
  have hc : ∀ e, (Polynomial.C (u e) + Polynomial.X * Polynomial.C (v e)).coeff 1 = v e := by
    intro e; simp
  have key : ∀ m ∈ G.support, (aeval (fun e => Polynomial.C (u e) + Polynomial.X *
      Polynomial.C (v e)) (monomial m (G.coeff m))).natDegree ≤ n ∧
      (aeval (fun e => Polynomial.C (u e) + Polynomial.X * Polynomial.C (v e))
        (monomial m (G.coeff m))).coeff n = aeval v (monomial m (G.coeff m)) := by
    intro m hm
    have hn := hG.degree_eq_sum_deg_support hm
    rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simpa using hi),
      Fin.sum_univ_two] at hn
    simp only [MvPolynomial.aeval_monomial, Finsupp.prod_pow, Fin.prod_univ_two,
      Polynomial.algebraMap_apply]
    have hp0 := Polynomial.natDegree_pow_le_of_le (m 0) (hl 0)
    have hp1 := Polynomial.natDegree_pow_le_of_le (m 1) (hl 1)
    refine ⟨?_, ?_⟩
    · rw [hn]
      refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_mul_le.trans ?_)
      simpa using Nat.add_le_add hp0 hp1
    · rw [hn, Polynomial.coeff_C_mul, Polynomial.coeff_mul_add_eq_of_natDegree_le
        (by simpa using hp0) (by simpa using hp1)]
      have e0 := Polynomial.coeff_pow_of_natDegree_le (m := m 0) (hl 0)
      have e1 := Polynomial.coeff_pow_of_natDegree_le (m := m 1) (hl 1)
      simp only [mul_one, hc] at e0 e1
      rw [e0, e1]
  have hsum : mvPolynomialZMod G u v = ∑ m ∈ G.support, aeval (fun e => Polynomial.C (u e) +
      Polynomial.X * Polynomial.C (v e)) (monomial m (G.coeff m)) := by
    rw [mvPolynomialZMod]
    conv_lhs => rw [G.as_sum]
    rw [map_sum]
  refine ⟨?_, ?_⟩
  · rw [hsum]
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => (key m hm).1
  · rw [hsum, Polynomial.finsetSum_coeff]
    conv_rhs => rw [G.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m hm => (key m hm).2

end SubgroupCoreConditionCondition

section Points
variable {K : Type} [Field K]

open Classical in
private def commonInProof (x : Fin 2 → K) : Option K := if x 1 = 0 then none else some (x 0 / x 1)

private def algebraicClosureInProof_15 : Option K → Fin 2 → K
  | none => ![1, 0]
  | some t => ![t, 1]

private theorem algebraicClosureNeZero_2 (p : Option K) : algebraicClosureInProof_15 p ≠ 0 := by
  intro h
  cases p
  · simpa [algebraicClosureInProof_15] using congrFun h 0
  · simpa [algebraicClosureInProof_15] using congrFun h 1

private theorem commonEqP (p : Option K) : commonInProof (algebraicClosureInProof_15 p) = p := by
  cases p <;> simp [commonInProof, algebraicClosureInProof_15]

private theorem mulDivMulLeftEq_5 {c : K} (hc : c ≠ 0) (x : Fin 2 → K) :
    commonInProof (c • x) = commonInProof x := by
  by_cases h : x 1 = 0 <;> simp [commonInProof, h, hc, mul_div_mul_left]

private theorem cDistinct_17 {x : Fin 2 → K} (hx : x ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ x = c • algebraicClosureInProof_15 (commonInProof x) := by
  by_cases h1 : x 1 = 0
  · have h0 : x 0 ≠ 0 := fun h0 => hx (funext fun e => by fin_cases e <;> assumption)
    refine ⟨x 0, h0, funext fun e => ?_⟩
    fin_cases e <;> simp [commonInProof, algebraicClosureInProof_15, h1]
  · refine ⟨x 1, h1, funext fun e => ?_⟩
    fin_cases e
    · simp [commonInProof, algebraicClosureInProof_15, h1, mul_div_cancel₀ _ h1]
    · simp [commonInProof, algebraicClosureInProof_15, h1]

private theorem iffSubEqZero (p q : Option K) :
    formInProof_5 (algebraicClosureInProof_15 p) (algebraicClosureInProof_15 q) = 0 ↔ p = q := by
  cases p <;> cases q <;> simp [formInProof_5, algebraicClosureInProof_15, sub_eq_zero]

private theorem iffCDistinctConvLhs {x y : Fin 2 → K} (hx : x ≠ 0) (hy : y ≠ 0) :
    commonInProof x = commonInProof y ↔ formInProof_5 x y = 0 := by
  obtain ⟨a, ha, hxa⟩ := cDistinct_17 hx
  obtain ⟨b, hb, hyb⟩ := cDistinct_17 hy
  have : formInProof_5 x y = a * b * formInProof_5 (algebraicClosureInProof_15 (commonInProof x))
      (algebraicClosureInProof_15 (commonInProof y)) := by
    conv_lhs => rw [hxa, hyb]
    simp only [formInProof_5, Pi.smul_apply, smul_eq_mul]
    ring
  rw [this, mul_eq_zero, mul_eq_zero, iffSubEqZero]
  simp [ha, hb]

private theorem mulIff_67 {x : Fin 2 → K} (hx : x ≠ 0) (b : K) :
    commonInProof x = some b ↔ x 0 = b * x 1 := by
  have h := iffCDistinctConvLhs hx (algebraicClosureNeZero_2 (some b))
  rw [commonEqP] at h
  rw [h, formInProof_5, sub_eq_zero]
  simp [algebraicClosureInProof_15, mul_comm]

end Points

namespace FormMvPolynomialHomogeneousFormData
variable {F : Type} [Field F] {d : ℕ} (f : FormMvPolynomialHomogeneousFormData F d)

private theorem algebraicClosureNeZero_3 {x : Fin 2 → AlgebraicClosure F} (hx : x ≠ 0) : f.algebraicClosureInProof_5 x ≠ 0 :=
  fun h => hx (f.hXEqZero x fun e => congrFun h e)

private theorem powIdentity_545 (c : AlgebraicClosure F) (x : Fin 2 → AlgebraicClosure F) :
    f.algebraicClosureInProof_5 (c • x) = c ^ d • f.algebraicClosureInProof_5 x := by
  funext e
  exact IsHomogeneousSquarefreeCondition.aevalEqAlgebraMap_2 (f.homogeneous e) c x

private def toAffinePoint_16 (p : Option (AlgebraicClosure F)) : Option (AlgebraicClosure F) :=
  commonInProof (f.algebraicClosureInProof_5 (algebraicClosureInProof_15 p))

private theorem cDistinctConvLhsEq {x : Fin 2 → AlgebraicClosure F} (hx : x ≠ 0) :
    commonInProof (f.algebraicClosureInProof_5 x) = f.toAffinePoint_16 (commonInProof x) := by
  obtain ⟨c, hc, hxc⟩ := cDistinct_17 hx
  conv_lhs => rw [hxc, powIdentity_545, mulDivMulLeftEq_5 (pow_ne_zero d hc)]
  rfl

private theorem powIdentity_649 {x : Fin 2 → AlgebraicClosure F} (hx : x ≠ 0) (i : ℕ) :
    commonInProof (f.algebraicClosureInProof_5^[i] x) = f.toAffinePoint_16^[i] (commonInProof x) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      f.cDistinctConvLhsEq (powNeZero_5 f i hx), ih]

private theorem commonIffAlgebraicClosure {x : Fin 2 → AlgebraicClosure F} (hx : x ≠ 0)
    (y : Option (AlgebraicClosure F)) :
    f.toAffinePoint_16 (commonInProof x) = y ↔ formInProof_5 (f.algebraicClosureInProof_5 x) (algebraicClosureInProof_15 y) = 0 := by
  rw [← f.cDistinctConvLhsEq hx, ← iffCDistinctConvLhs (f.algebraicClosureNeZero_3 hx)
    (algebraicClosureNeZero_2 y), commonEqP]

private def polynomialAlgebraicClosure (w u v : Fin 2 → AlgebraicClosure F) : Polynomial (AlgebraicClosure F) :=
  Polynomial.C (w 1) * mvPolynomialZMod (f.form 0) u v - Polynomial.C (w 0) * mvPolynomialZMod (f.form 1) u v

private theorem evalEqAeval_18 (w u v : Fin 2 → AlgebraicClosure F) (t : AlgebraicClosure F) :
    (f.polynomialAlgebraicClosure w u v).eval t = formInProof_5 (f.algebraicClosureInProof_5 (u + t • v)) w := by
  simp only [polynomialAlgebraicClosure, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    evalEqAeval_43, formInProof_5, algebraicClosureInProof_5]
  ring

private theorem coeffEqForm (w u v : Fin 2 → AlgebraicClosure F) (k : ℕ) :
    (f.polynomialAlgebraicClosure w u v).coeff k =
      w 1 * (mvPolynomialZMod (f.form 0) u v).coeff k - w 0 * (mvPolynomialZMod (f.form 1) u v).coeff k := by
  simp [polynomialAlgebraicClosure]

private theorem eqnIdentity {w u v : Fin 2 → AlgebraicClosure F}
    (h : formInProof_5 (f.algebraicClosureInProof_5 v) w ≠ 0) : (f.polynomialAlgebraicClosure w u v).natDegree = d := by
  have h0 := natDegreeEqAeval_3 (f.homogeneous 0) u v
  have h1 := natDegreeEqAeval_3 (f.homogeneous 1) u v
  refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero ?_)
  · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans h0.1
    · exact (Polynomial.natDegree_C_mul_le _ _).trans h1.1
  · rw [coeffEqForm, h0.2, h1.2]
    convert h using 1
    simp only [formInProof_5, algebraicClosureInProof_5]
    ring

private theorem surjectiveInProof_29 (hd : d ≠ 0) : Function.Surjective f.toAffinePoint_16 := by
  intro y
  have hw := algebraicClosureNeZero_2 y
  have hn := algebraicClosureNeZero_2 (none : Option (AlgebraicClosure F))
  by_cases h : formInProof_5 (f.algebraicClosureInProof_5 (algebraicClosureInProof_15 none)) (algebraicClosureInProof_15 y) = 0
  · refine ⟨none, ?_⟩
    rw [← commonEqP (none : Option (AlgebraicClosure F))]
    exact (f.commonIffAlgebraicClosure hn y).2 h
  · have hdegImpl := f.eqnIdentity (u := algebraicClosureInProof_15 (some 0)) h
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root
      (f.polynomialAlgebraicClosure (algebraicClosureInProof_15 y) (algebraicClosureInProof_15 (some 0)) (algebraicClosureInProof_15 none)) (by
        intro h0
        exact hd (hdegImpl.symm.trans (Polynomial.natDegree_eq_of_degree_eq_some h0)))
    refine ⟨some t, ?_⟩
    have hvImpl : algebraicClosureInProof_15 (some 0) + t • algebraicClosureInProof_15 none = algebraicClosureInProof_15 (some t) := by
      funext e; fin_cases e <;> simp [algebraicClosureInProof_15]
    rw [Polynomial.IsRoot, evalEqAeval_18, hvImpl] at ht
    rw [← commonEqP (some t)]
    exact (f.commonIffAlgebraicClosure (algebraicClosureNeZero_2 _) y).2 ht

end FormMvPolynomialHomogeneousFormData

namespace FormMvPolynomialHomogeneousFormData
variable {F : Type} [Field F] {d : ℕ} (f : FormMvPolynomialHomogeneousFormData F d)

private theorem qEqPolynomial {K : Type} [Field K] [IsAlgClosed K] {q : Polynomial K} {r : K}
    (h : ∀ t, q.eval t = 0 → t = r) :
    q = Polynomial.C q.leadingCoeff * (Polynomial.X - Polynomial.C r) ^ q.natDegree := by
  by_cases hq : q = 0
  · simp [hq]
  have hroots : q.roots = Multiset.replicate q.natDegree r := by
    rw [Multiset.eq_replicate]
    exact ⟨IsAlgClosed.card_roots_eq_natDegree, fun b hb => h b ((Polynomial.mem_roots hq).1 hb)⟩
  conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (p := q)
    IsAlgClosed.card_roots_eq_natDegree, hroots]
  simp [Multiset.map_replicate, Multiset.prod_replicate]

private theorem charZeroAlgebraicClosure_2 [CharZero F] (hd : 2 ≤ d)
    {y₁ y₂ y₃ : Option (AlgebraicClosure F)} (h₁ : CorollariesCondition_58 f.toAffinePoint_16 y₁)
    (h₂ : CorollariesCondition_58 f.toAffinePoint_16 y₂) (h₃ : CorollariesCondition_58 f.toAffinePoint_16 y₃)
    (h12 : y₁ ≠ y₂) (h13 : y₁ ≠ y₃) (h23 : y₂ ≠ y₃) : False := by
  have : CharZero (AlgebraicClosure F) :=
    charZero_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective
  obtain ⟨x₁, hx₁⟩ := f.surjectiveInProof_29 (by omega) y₁
  obtain ⟨x₂, hx₂⟩ := f.surjectiveInProof_29 (by omega) y₂
  set u := algebraicClosureInProof_15 x₁
  set v := algebraicClosureInProof_15 x₂
  have huv : formInProof_5 u v ≠ 0 := by
    rw [Ne, iffSubEqZero]
    rintro rfl
    exact h12 (hx₁.symm.trans hx₂)
  have hdetImpl : ∀ t s : AlgebraicClosure F,
      formInProof_5 (u + t • v) (u + s • v) = (s - t) * formInProof_5 u v :=
    fun t s => by simp only [formInProof_5, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hLogBound_36 : ∀ t : AlgebraicClosure F, u + t • v ≠ 0 := by
    intro t h
    apply huv
    have := hdetImpl t (t + 1)
    rw [h] at this
    simpa [formInProof_5] using this.symm
  have oneLeExpExp : ∀ (y : Option (AlgebraicClosure F)) (t : AlgebraicClosure F),
      (f.polynomialAlgebraicClosure (algebraicClosureInProof_15 y) u v).eval t = 0 ↔ f.toAffinePoint_16 (commonInProof (u + t • v)) = y := by
    intro y t
    rw [evalEqAeval_18, f.commonIffAlgebraicClosure (hLogBound_36 t)]
  have honeImpl : ∀ y, CorollariesCondition_58 f.toAffinePoint_16 y → ∀ t s : AlgebraicClosure F,
      (f.polynomialAlgebraicClosure (algebraicClosureInProof_15 y) u v).eval t = 0 → (f.polynomialAlgebraicClosure (algebraicClosureInProof_15 y) u v).eval s = 0 →
        s = t := by
    intro y hy t s ht hs
    have := (iffCDistinctConvLhs (hLogBound_36 t) (hLogBound_36 s)).1
      (hy _ _ ((oneLeExpExp y t).1 ht) ((oneLeExpExp y s).1 hs))
    rw [hdetImpl] at this
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right huv)
  have hlead : ∀ y, f.toAffinePoint_16 x₂ ≠ y → formInProof_5 (f.algebraicClosureInProof_5 v) (algebraicClosureInProof_15 y) ≠ 0 := by
    intro y hy h
    apply hy
    rw [← commonEqP x₂]
    exact (f.commonIffAlgebraicClosure (algebraicClosureNeZero_2 x₂) y).2 h
  have hu : ∀ y, (f.polynomialAlgebraicClosure (algebraicClosureInProof_15 y) u v).eval 0 = 0 ↔ f.toAffinePoint_16 x₁ = y := by
    intro y
    rw [oneLeExpExp, zero_smul, add_zero, commonEqP]
  have c₁ : (f.polynomialAlgebraicClosure (algebraicClosureInProof_15 y₁) u v).coeff 1 = 0 := by
    have hq := qEqPolynomial (fun t ht => honeImpl y₁ h₁ 0 t ((hu y₁).2 hx₁) ht)
    rw [f.eqnIdentity (hlead y₁ (hx₂.trans_ne (Ne.symm h12))), map_zero, sub_zero] at hq
    rw [hq, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp [show (1 : ℕ) ≠ d by omega]
  have c₂ : (f.polynomialAlgebraicClosure (algebraicClosureInProof_15 y₂) u v).coeff 1 = 0 := by
    by_contra hc
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (f.polynomialAlgebraicClosure (algebraicClosureInProof_15 y₂) u v) fun h0 => hc (by
      rw [Polynomial.eq_C_of_degree_eq_zero h0, Polynomial.coeff_C]; simp)
    have h2 := h₂ _ _ ((oneLeExpExp y₂ t).1 ht) hx₂
    rw [← commonEqP x₂, iffCDistinctConvLhs (hLogBound_36 t) (algebraicClosureNeZero_2 x₂)] at h2
    apply huv
    rw [← h2]
    simp only [formInProof_5, Pi.add_apply, Pi.smul_apply, smul_eq_mul, u, v]
    ring
  have hEqnIdentityIdentity := f.eqnIdentity (u := u) (hlead y₃ (hx₂.trans_ne h23))
  have hValueNonneg_42 : f.polynomialAlgebraicClosure (algebraicClosureInProof_15 y₃) u v ≠ 0 := fun h => by
    simp [h] at hEqnIdentityIdentity; omega
  obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_root (f.polynomialAlgebraicClosure (algebraicClosureInProof_15 y₃) u v) fun h0 => by
    exact (by omega : d ≠ 0) (hEqnIdentityIdentity.symm.trans (Polynomial.natDegree_eq_of_degree_eq_some h0))
  have inlInProof_57 : τ ≠ 0 := by
    rintro rfl
    exact h13 (hx₁.symm.trans ((hu y₃).1 hτ))
  have c₃ : (f.polynomialAlgebraicClosure (algebraicClosureInProof_15 y₃) u v).coeff 1 =
      (f.polynomialAlgebraicClosure (algebraicClosureInProof_15 y₃) u v).leadingCoeff * ((-τ) ^ (d - 1) * d) := by
    have hq := qEqPolynomial (fun t ht => honeImpl y₃ h₃ τ t hτ ht)
    rw [hEqnIdentityIdentity, sub_eq_add_neg, ← map_neg] at hq
    conv_lhs => rw [hq]
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow, Nat.choose_one_right]
  have c₃' : (f.polynomialAlgebraicClosure (algebraicClosureInProof_15 y₃) u v).coeff 1 ≠ 0 := by
    rw [c₃]
    refine mul_ne_zero (Polynomial.leadingCoeff_ne_zero.2 hValueNonneg_42)
      (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 inlInProof_57)) (Nat.cast_ne_zero.2 (by omega)))
  have hrel :
      formInProof_5 (algebraicClosureInProof_15 y₂) (algebraicClosureInProof_15 y₃) * (f.polynomialAlgebraicClosure (algebraicClosureInProof_15 y₁) u v).coeff 1 +
      formInProof_5 (algebraicClosureInProof_15 y₃) (algebraicClosureInProof_15 y₁) * (f.polynomialAlgebraicClosure (algebraicClosureInProof_15 y₂) u v).coeff 1 +
      formInProof_5 (algebraicClosureInProof_15 y₁) (algebraicClosureInProof_15 y₂) * (f.polynomialAlgebraicClosure (algebraicClosureInProof_15 y₃) u v).coeff 1 =
        0 := by
    simp only [coeffEqForm, formInProof_5]
    ring
  rw [c₁, c₂, mul_zero, mul_zero, zero_add, zero_add] at hrel
  exact mul_ne_zero (by rw [Ne, iffSubEqZero]; exact h12) c₃' hrel

end FormMvPolynomialHomogeneousFormData

namespace FormMvPolynomialHomogeneousFormData
variable {F : Type} [Field F] {d : ℕ} (f : FormMvPolynomialHomogeneousFormData F d)

private theorem polynomialIffAlgebraMap (β : F) (s : ℕ) (t : AlgebraicClosure F) :
    Polynomial.aeval t (pNeTotalDegree (f.mvPolynomialInProof_110 β s)) = 0 ↔
      f.toAffinePoint_16^[s] (some t) = some (algebraMap F _ β) := by
  have hvImpl : algebraicClosureInProof_15 (some t) ≠ 0 := algebraicClosureNeZero_2 _
  rw [aevalIdentity_70, ← commonEqP (some t), ← f.powIdentity_649 hvImpl,
    mulIff_67 (powNeZero_5 f s hvImpl), ← aevalEqPow_2 f]
  simp [mvPolynomialInProof_110, algebraicClosureInProof_15, sub_eq_zero]

end FormMvPolynomialHomogeneousFormData

private theorem isCoprimeMinpoly {F K : Type} [Field F] [Field K] [Algebra F K] {t t' : K}
    (ht : IsIntegral F t) (ht' : IsIntegral F t') (h : minpoly F t ≠ minpoly F t') :
    IsCoprime (minpoly F t) (minpoly F t') :=
  (Irreducible.coprime_iff_not_dvd (minpoly.irreducible ht)).2 fun hd =>
    h (Polynomial.eq_of_monic_of_associated (minpoly.monic ht) (minpoly.monic ht')
      ((minpoly.irreducible ht).associated_of_dvd (minpoly.irreducible ht') hd))

namespace EffectiveNumberFieldBounds

theorem hlevelAlgebraMap : CorollariesCondition_473 := by
  intro hlevel F _ _ d f β hd hfarImpl
  classical
  have hAlgebraMapIdentity_15 : ∃ γ, f.toAffinePoint_16^[2] γ = some (algebraMap F _ β) ∧
      γ ≠ some (algebraMap F _ β) := by
    obtain ⟨γ, hValueNonneg_24, hγ, hNeInProof⟩ := hfarImpl
    refine ⟨commonInProof γ, ?_, ?_⟩
    · rw [← f.powIdentity_649 hValueNonneg_24,
        mulIff_67 (powNeZero_5 f 2 hValueNonneg_24)]
      exact hγ
    · rwa [Ne, mulIff_67 hValueNonneg_24]
  obtain ⟨i, hi, S, hS, hcard⟩ := hlevel _ f.toAffinePoint_16 _ (f.surjectiveInProof_29 (by omega))
    (fun _ _ _ => f.charZeroAlgebraicClosure_2 hd) hAlgebraMapIdentity_15 6
  set T := S.preimage some (Option.some_injective _).injOn
  have hT : ∀ t ∈ T, CorollariesCondition_79 f.toAffinePoint_16 (some (algebraMap F _ β)) i (some t) :=
    fun t ht => hS _ (Finset.mem_preimage.1 ht)
  have hTcard : 5 ≤ T.card := by
    have hsub : S ⊆ insert none (T.image some) := by
      intro p hp
      cases p with
      | none => simp
      | some t => simp [T, hp]
    have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    rw [Finset.card_image_of_injective _ (Option.some_injective _)] at this
    omega
  have hint : ∀ t : AlgebraicClosure F, IsIntegral F t := fun t => Algebra.IsIntegral.isIntegral t
  have oneLeExpExp : ∀ t ∈ T, Polynomial.aeval t (pNeTotalDegree (f.mvPolynomialInProof_110 β i)) = 0 :=
    fun t ht => (f.polynomialIffAlgebraMap β i t).2 (hT t ht).1
  have hmonic : ∀ q ∈ T.image (minpoly F), q.Monic := by
    intro q hq
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hq
    exact minpoly.monic (hint t)
  have hcop : (↑(T.image (minpoly F)) : Set (Polynomial F)).Pairwise
      (Function.onFun IsCoprime id) := by
    intro q hq q' hq' hNeInProof
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨t', -, rfl⟩ := Finset.mem_image.1 hq'
    exact isCoprimeMinpoly (hint t) (hint t') hNeInProof
  have hg : (∏ q ∈ T.image (minpoly F), q).Monic := Polynomial.monic_prod_of_monic _ _ hmonic
  refine ⟨i, by omega, ∏ q ∈ T.image (minpoly F), q, ?_, hg, ?_, ?_, ?_⟩
  · refine hTcard.trans ?_
    have hsub : T ⊆ (Polynomial.map (algebraMap F (AlgebraicClosure F))
        (∏ q ∈ T.image (minpoly F), q)).roots.toFinset := by
      intro t ht
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (hg.map _).ne_zero, Polynomial.IsRoot,
        Polynomial.eval_map_algebraMap, map_prod]
      exact Finset.prod_eq_zero (Finset.mem_image_of_mem _ ht) (minpoly.aeval F t)
    refine (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans ?_)
    exact (Polynomial.card_roots' _).trans (Polynomial.natDegree_map _).le
  · refine Polynomial.separable_prod' (fun q hq q' hq' hNeInProof => hcop hq hq' hNeInProof) fun q hq => ?_
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hq
    exact (minpoly.irreducible (hint t)).separable
  · refine Finset.prod_dvd_of_coprime hcop fun q hq => ?_
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hq
    exact minpoly.dvd F t (oneLeExpExp t ht)
  · intro s hs
    refine IsCoprime.prod_left fun q hq => ?_
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hq
    refine (Irreducible.coprime_iff_not_dvd (minpoly.irreducible (hint t))).2 fun hdvd => ?_
    exact (hT t ht).2.1 s hs ((f.polynomialIffAlgebraMap β s t).1
      (Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (minpoly.aeval F t)))

end EffectiveNumberFieldBounds

end Corollaries
