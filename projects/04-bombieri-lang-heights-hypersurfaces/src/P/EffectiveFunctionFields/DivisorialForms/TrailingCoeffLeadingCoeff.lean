import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
import P.EffectiveFunctionFields.DivisorialForms.DegreeOfLeE
import P.EffectiveFunctionFields.DivisorialForms.TraceMemAdjoin
import P.EffectiveFunctionFields.DivisorialForms.IntermediateFieldIdentity
import P.EffectiveFunctionFields.DivisorialForms.CutOutInWeight

noncomputable section

namespace Arithmetic.MilnorWood.TupleHeightInequality

open MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm
open MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm

namespace liftCondition_180

variable {K : Type} [Field K] [CharZero K]

theorem aevalMemAdjoin {σ : Type} (A : Subalgebra ℚ K) (w : σ → K) (hw : ∀ i, w i ∈ A)
    (q : MvPolynomial σ ℤ) : aeval w q ∈ A := by
  induction q using MvPolynomial.induction_on with
  | C a => rw [aeval_C, eq_intCast]; exact intCast_mem A a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hw i)

def subalgebraInProof_179 (O : ValuationSubring K) (hq : ∀ q : ℚ, (q : K) ∈ O) : Subalgebra ℚ K :=
  { O.toSubring with algebraMap_mem' := fun q => by rw [eq_ratCast]; exact hq q }

def subalgebraInProof_226 (O : ValuationSubring K) (hq : ∀ q : ℚ, (q : K) ∈ O) (D : Derivation ℚ K K) :
    Subalgebra ℚ K where
  carrier := {a | a ∈ O ∧ D a ∈ O}
  mul_mem' {a b} ha hb := ⟨mul_mem ha.1 hb.1, by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem ha.1 hb.2) (mul_mem hb.1 ha.2)⟩
  one_mem' := ⟨one_mem O, by rw [Derivation.map_one_eq_zero]; exact zero_mem O⟩
  add_mem' {a b} ha hb := ⟨add_mem ha.1 hb.1, by rw [map_add]; exact add_mem ha.2 hb.2⟩
  zero_mem' := ⟨zero_mem O, by rw [map_zero]; exact zero_mem O⟩
  algebraMap_mem' q := ⟨by rw [eq_ratCast]; exact hq q,
    by rw [Derivation.map_algebraMap]; exact zero_mem O⟩

theorem subalgebraIff_10 {O : ValuationSubring K} {hq : ∀ q : ℚ, (q : K) ∈ O} {D : Derivation ℚ K K}
    {x : K} : x ∈ subalgebraInProof_226 O hq D ↔ x ∈ O ∧ D x ∈ O := Iff.rfl

theorem xMembership_42 {O : ValuationSubring K} {x : K} (h : O.valuation x = 1) :
    x ∈ O ∧ x⁻¹ ∈ O := by
  refine ⟨(O.valuation_le_one_iff x).1 h.le, (O.valuation_le_one_iff _).1 ?_⟩
  rw [map_inv₀, h, inv_one]

theorem valuationEqOne_196 {O : ValuationSubring K} {x : K} (hx : x ≠ 0) (h1 : x ∈ O)
    (h2 : x⁻¹ ∈ O) : O.valuation x = 1 := by
  apply le_antisymm ((O.valuation_le_one_iff x).2 h1)
  have := (O.valuation_le_one_iff _).2 h2
  rwa [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 hx)] at this

theorem valuationEqOne_118 {O : ValuationSubring K} {a b : K} (ha : a ∈ O) (hb : b ∈ O)
    (h : O.valuation (a * b) = 1) : O.valuation a = 1 := by
  obtain ⟨-, hi⟩ := xMembership_42 h
  have hab : a * b ≠ 0 := by intro h0; rw [h0, map_zero] at h; exact zero_ne_one h
  have ha0 : a ≠ 0 := left_ne_zero_of_mul hab
  have hb0Impl : b ≠ 0 := right_ne_zero_of_mul hab
  refine valuationEqOne_196 ha0 ha ?_
  have : a⁻¹ = b * (a * b)⁻¹ := by field_simp
  rw [this]; exact mul_mem hb hi

theorem valuationEqOne_157 {O : ValuationSubring K} {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → K)
    (hf : ∀ i, f i ∈ O) (h : O.valuation (∏ i, f i) = 1) (i : ι) : O.valuation (f i) = 1 := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)] at h
  exact valuationEqOne_118 (hf i) (prod_mem fun j _ => hf j) h

theorem oMembership_5 {O : ValuationSubring K} (p : Polynomial K) (hc : ∀ k, p.coeff k ∈ O)
    (hl : O.valuation p.leadingCoeff = 1) {x : K} (hx : p.eval x = 0) : x ∈ O := by
  by_contra hxO
  have hvImpl : 1 < O.valuation x := by
    rw [← not_le, O.valuation_le_one_iff]; exact hxO
  have htop : O.valuation (p.coeff p.natDegree * x ^ p.natDegree) =
      O.valuation x ^ p.natDegree := by
    rw [map_mul, map_pow, Polynomial.coeff_natDegree, hl, one_mul]
  have hNeInProof : O.valuation x ^ p.natDegree ≠ 0 :=
    pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hvImpl))
  have hlowImpl : O.valuation (∑ i ∈ Finset.range p.natDegree, p.coeff i * x ^ i) <
      O.valuation x ^ p.natDegree := by
    apply Valuation.map_sum_lt _ hNeInProof
    intro i hi
    rw [map_mul, map_pow]
    calc O.valuation (p.coeff i) * O.valuation x ^ i ≤ 1 * O.valuation x ^ i :=
          mul_le_mul_left ((O.valuation_le_one_iff _).2 (hc i)) _
      _ = O.valuation x ^ i := one_mul _
      _ < O.valuation x ^ p.natDegree := pow_lt_pow_right₀ hvImpl (Finset.mem_range.1 hi)
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ] at hx
  have := Valuation.map_add_eq_of_lt_right O.valuation (hlowImpl.trans_eq htop.symm)
  rw [hx, htop, map_zero] at this
  exact hNeInProof this.symm

theorem xMemO_19 {n : ℕ} {O : ValuationSubring K} {τ : Fin n → K} (hO : ArithmeticCondition_2 O τ)
    (Q : Polynomial (MvPolynomial (Fin n) ℤ)) {x : K}
    (hx : Q.eval₂ (aeval τ).toRingHom x = 0)
    (hl : O.valuation (aeval τ Q.leadingCoeff) = 1) : x ∈ O := by
  have hA : ∀ q : MvPolynomial (Fin n) ℤ, aeval τ q ∈ O :=
    fun q => aevalMemAdjoin (subalgebraInProof_179 O hO.1) τ (fun i => hO.2 i) q
  have hAlgebraMapNeZero : (aeval τ).toRingHom Q.leadingCoeff ≠ 0 := by
    intro h0; change aeval τ Q.leadingCoeff = 0 at h0
    rw [h0, map_zero] at hl; exact zero_ne_one hl
  refine oMembership_5 (Q.map (aeval τ).toRingHom) (fun k => ?_) ?_ (by rwa [Polynomial.eval_map])
  · rw [Polynomial.coeff_map]; exact hA _
  · rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hAlgebraMapNeZero]; exact hl

theorem oMembership_49 {n : ℕ} {O : ValuationSubring K} {τ : Fin n → K} (hO : ArithmeticCondition_2 O τ)
    (Q : Polynomial (MvPolynomial (Fin n) ℤ)) {x : K} (hx0 : x ≠ 0)
    (hx : Q.eval₂ (aeval τ).toRingHom x = 0)
    (ht : O.valuation (aeval τ Q.trailingCoeff) = 1) : x⁻¹ ∈ O := by
  letI := invertibleOfNonzero hx0
  refine xMemO_19 hO Q.reverse ?_ (by rwa [Polynomial.reverse_leadingCoeff])
  rw [← invOf_eq_inv]; exact (Polynomial.eval₂_reverse_eq_zero_iff _ _ _).2 hx

theorem uMemO {n : ℕ} {O : ValuationSubring K} {τ : Fin n → K} (hO : ArithmeticCondition_2 O τ)
    {x : K} (hx : IsIntegral (ring τ) x) : x ∈ O := by
  obtain ⟨p, hm, hp⟩ := hx
  have hle : ring τ ≤ subalgebraInProof_179 O hO.1 :=
    Algebra.adjoin_le (Set.range_subset_iff.2 fun i => hO.2 i)
  refine oMembership_5 (p.map (algebraMap (ring τ) K)) (fun k => ?_) ?_
    (by rwa [Polynomial.eval_map])
  · rw [Polynomial.coeff_map]; exact hle (p.coeff k).2
  · rw [(hm.map _).leadingCoeff, map_one]

theorem aevalEqPolynomial_6 {n : ℕ} (τ : Fin n → K) (x : K) (R : MvPolynomial (Option (Fin n)) ℤ) :
    aeval (fun o : Option (Fin n) => o.elim x τ) R =
      (optionEquivLeft ℤ (Fin n) R).eval₂ (aeval τ).toRingHom x := by
  induction R using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, optionEquivLeft_C, Polynomial.eval₂_C]
    simp
  | add p q hp hq => simp [hp, hq, Polynomial.eval₂_add]
  | mul_X p i hp =>
    cases i <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some, Polynomial.eval₂_mul]

theorem evalMemO {n : ℕ} {O : ValuationSubring K} (D : Derivation ℚ K K) {τ : Fin n → K}
    (hA : ∀ q : MvPolynomial (Fin n) ℤ, D (aeval τ q) ∈ O) {θ : K} (hθ : θ ∈ O)
    (p : Polynomial (MvPolynomial (Fin n) ℤ)) :
    D (p.eval₂ (aeval τ).toRingHom θ) -
      (Polynomial.derivative p).eval₂ (aeval τ).toRingHom θ * D θ ∈ O := by
  refine Polynomial.induction_on' p (fun p q hp hq => ?_) (fun k a => ?_)
  · rw [Polynomial.eval₂_add, map_add, Polynomial.derivative_add, Polynomial.eval₂_add]
    convert add_mem hp hq using 1; ring
  · rw [Polynomial.eval₂_monomial, Polynomial.derivative_monomial, Polynomial.eval₂_monomial,
      Derivation.leibniz, Derivation.leibniz_pow]
    convert mul_mem (pow_mem hθ k) (hA a) using 1
    simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    ring

theorem algOfSize {σ : Type} {g g' : ℕ} (h : g ≤ g') {y : σ → K} {x : K}
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, h0, hb, hz⟩ := hx
  exact ⟨H, h0, (boundedDegree_2 (Option σ) (Option σ) g g' H H).1 h hb, hz⟩

theorem rel {n g : ℕ} {τ : Fin n → K} {x : K} (hx : AlgOfSize g τ x) :
    ∃ Q : Polynomial (MvPolynomial (Fin n) ℤ), Q ≠ 0 ∧ Q.eval₂ (aeval τ).toRingHom x = 0 ∧
      Bounded g Q.leadingCoeff ∧ Bounded g Q.trailingCoeff := by
  obtain ⟨P, hP0, hPb, hPz⟩ := hx
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hopt, -⟩ :=
    boundedDegree_2 (Fin n) (Fin n) g g (0 : MvPolynomial (Fin n) ℤ) 0
  have hQ := hopt P hPb
  refine ⟨optionEquivLeft ℤ (Fin n) P, ?_, ?_, hQ.2 _, hQ.2 _⟩
  · intro h; exact hP0 ((optionEquivLeft ℤ (Fin n)).injective (h.trans (map_zero _).symm))
  · rw [← aevalEqPolynomial_6]; exact hPz

theorem boundedDegreeOptionEquivLeft_6 {n b : ℕ} {W : Polynomial (MvPolynomial (Fin n) ℤ)}
    (hW : NatDegreeBoundedDegreeCondition b W) :
    Bounded (2 * (2 * b) + 1) ((optionEquivLeft ℤ (Fin n)).symm (Polynomial.derivative W)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hbpImpl⟩ :=
    boundedDegree_2 (Fin n) (Fin n) (2 * b) (2 * b) (0 : MvPolynomial (Fin n) ℤ) 0
  apply hbpImpl
  rw [AlgEquiv.apply_symm_apply]
  refine ⟨(Polynomial.natDegree_derivative_le W).trans (le_trans (Nat.sub_le _ _) hW.1 |>.trans
    (by omega)), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases hk : W.coeff (k + 1) = 0
  · rw [hk, zero_mul]; exact (boundedDegree_2 (Fin n) (Fin n) (2 * b) b 0 0).2.1
  have factorialInProof_2 : k + 1 ≤ b := (Polynomial.le_natDegree_of_ne_zero hk).trans hW.1
  have hc : ((k : MvPolynomial (Fin n) ℤ) + 1) = C ((k : ℤ) + 1) := by simp
  obtain ⟨-, -, -, hC, -, -, hmul, -⟩ :=
    boundedDegree_2 (Fin n) (Fin n) b b (W.coeff (k + 1)) (C ((k : ℤ) + 1))
  rw [hc, two_mul]
  refine hmul (hW.2 _) (hC _ ?_)
  have : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [this, Int.natAbs_natCast]
  exact factorialInProof_2.trans Nat.lt_two_pow_self.le

end liftCondition_180

theorem liftCondition_180 : LiftCondition_204 := by
  classical
  intro hC G G' hL hS leMaxRight g d X hy
  obtain ⟨phiInProof_4, toSInProof, -⟩ := hS
  have hG := hL.1
  have hind : AlgebraicIndependent ℚ X.τ := X.basis.1
  have hn : X.n ≤ d + 2 := by
    have := Fintype.card_le_of_injective X.T (Function.Injective.of_comp (f := X.y) hind.injective)
    simpa using this
  have hspanImpl : IndexMatrixCondition g X.τ := ⟨hind, hn.trans hy.1, d + 2, hy.1, X.y, hy.2, X.top⟩
  obtain ⟨θ, W, hgen, hsizeInProof_2, hθ⟩ := leMaxRight g X.K X.n X.τ hspanImpl
  let E : FieldCharZeroCharZeroQuotData := { K := X.K, τ := Fin X.n, y := X.τ, indep := hind }
  have hδ : ∀ a b, AlgOfSize (G^[5] g) X.τ (X.y a - X.y b) := by
    intro a b
    have h1 := phiInProof_4 E g (X.y b) (X.y a) (hy.2 b) (hy.2 a)
    have h2 := phiInProof_4 E (G g) (X.y a) (-X.y b) (liftCondition_180.algOfSize
      (hG.bLePow 1 g) (hy.2 a)) h1.2.2.1
    rw [sub_eq_add_neg]
    exact liftCondition_180.algOfSize (hG.powLeSize (i := 2) (by norm_num) le_rfl) h2.1
  set c := subalgebraMetric X.τ θ W.derivative with hCEqAdd
  set P : MvPolynomial (Option (Fin X.n)) ℤ :=
    (optionEquivLeft ℤ (Fin X.n)).symm (Polynomial.derivative W) with hPdef
  have hPc : aeval (fun o : Option (Fin X.n) => o.elim θ X.τ) P = c := by
    rw [liftCondition_180.aevalEqPolynomial_6, hPdef, AlgEquiv.apply_symm_apply]; rfl
  have hPowEqLeTrans_52 : 2 ≤ G^[1] g := le_trans (by omega) (hG.addBound_4 g)
  have h4 : 2 * (2 * G g) + 1 ≤ G^[4] g := by
    have a1 : 2 * G g ≤ G^[2] g := hG.mulLeMax hPowEqLeTrans_52 le_rfl
    have a2 : 2 * (2 * G g) ≤ G^[3] g := hG.mulLeMax (hG.up hPowEqLeTrans_52 (by norm_num)) a1
    exact hG.add_memInProof a2 (hG.up (le_trans (by norm_num) hPowEqLeTrans_52) (by norm_num))
  have hPb : Bounded (G^[4] g) P :=
    (boundedDegree_2 (Option (Fin X.n)) (Option (Fin X.n)) _ _ P P).1 h4
      (liftCondition_180.boundedDegreeOptionEquivLeft_6 hsizeInProof_2)
  have hw : ∀ l, AlgOfSize (G^[4] g) E.y ((fun o : Option (Fin X.n) => o.elim θ X.τ) l) := by
    intro l
    cases l with
    | none =>
      exact liftCondition_180.algOfSize (hG.powLeSize (i := 1) (by norm_num) le_rfl) hθ
    | some i =>
      exact liftCondition_180.algOfSize (hG.powLeSize (i := 2) (by norm_num) le_rfl)
        ((phiInProof_4 E (G g) θ θ hθ hθ).2.2.2.2.1 i)
  have hcs : AlgOfSize (G^[5] g) X.τ c := by
    have h1 : Bounded (G^[4] g) (1 : MvPolynomial (Option (Fin X.n)) ℤ) := by
      have := (boundedDegree_2 (Option (Fin X.n)) (Option (Fin X.n)) (G^[4] g) 0 P P).2.2.2.1 1
        (by simpa using Nat.one_le_two_pow)
      simpa using this
    have := (toSInProof E (G^[4] g) (Option (Fin X.n))).1 _ c hw
      ⟨P, 1, hPb, h1, by simp, by rw [map_one, one_mul, hPc]⟩
    exact liftCondition_180.algOfSize (le_of_eq (Function.iterate_succ_apply' G 4 g).symm) this
  let e : Option (Fin (d + 2) × Fin (d + 2)) → X.K :=
    fun o => o.elim c fun differentiableOnIdentity => X.y differentiableOnIdentity.1 - X.y differentiableOnIdentity.2
  have he : ∀ o, AlgOfSize (G^[5] g) X.τ (e o) := by
    rintro (_ | ⟨a, b⟩)
    exacts [hcs, hδ a b]
  choose Q hAevalGtElim hQe hQl elimInProof_170 using fun o => liftCondition_180.rel (he o)
  refine ⟨∏ o, ((Q o).leadingCoeff * (Q o).trailingCoeff), ?_, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.2 fun o _ => mul_ne_zero
      (Polynomial.leadingCoeff_ne_zero.2 (hAevalGtElim o))
      (Polynomial.trailingCoeff_nonzero_iff_nonzero.2 (hAevalGtElim o))
  · have hf : ∀ o ∈ (Finset.univ : Finset (Option (Fin (d + 2) × Fin (d + 2)))),
        Bounded (G^[5] g + G^[5] g) ((Q o).leadingCoeff * (Q o).trailingCoeff) := fun o _ =>
      (boundedDegree_2 (Fin X.n) (Fin X.n) (G^[5] g) (G^[5] g) _ _).2.2.2.2.2.2.1 (hQl o) (elimInProof_170 o)
    have hp := ((boundedDegree_2 (Fin X.n) (Option (Fin (d + 2) × Fin (d + 2))) (G^[5] g + G^[5] g) 0
      (0 : MvPolynomial (Fin X.n) ℤ) 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ
      (fun o => (Q o).leadingCoeff * (Q o).trailingCoeff) hf).2
    refine (boundedDegree_2 (Fin X.n) (Fin X.n) _ _ _ (0 : MvPolynomial (Fin X.n) ℤ)).1 ?_ hp
    simp only [Finset.card_univ, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    have pointSubmoduleLePow : d + 2 ≤ G^[5] g := hy.1.trans (hG.bLePow 5 g)
    have phiInProof : (d + 2) * (d + 2) ≤ G^[6] g := hG.mulLeMax pointSubmoduleLePow pointSubmoduleLePow
    have phiInProof_2 : (d + 2) * (d + 2) + 1 ≤ G^[7] g :=
      hG.add_memInProof phiInProof (hG.up (le_trans (by norm_num) hPowEqLeTrans_52) (by norm_num))
    have dvdRflMk : G^[5] g + G^[5] g ≤ G^[7] g := hG.up (hG.add_memInProof le_rfl le_rfl) (by norm_num)
    exact hL.le (hG.mulLeMax phiInProof_2 dvdRflMk) (by norm_num)
  intro O hO hH
  have hA : ∀ q : MvPolynomial (Fin X.n) ℤ, aeval X.τ q ∈ O :=
    fun q => liftCondition_180.aevalMemAdjoin (liftCondition_180.subalgebraInProof_179 O hO.1) X.τ (fun i => hO.2 i) q
  rw [map_prod] at hH
  have hu := liftCondition_180.valuationEqOne_157 _ (fun o => hA _) hH
  have hunit : ∀ o, O.valuation (aeval X.τ (Q o).leadingCoeff) = 1 ∧
      O.valuation (aeval X.τ (Q o).trailingCoeff) = 1 := by
    intro o
    have h := hu o
    rw [map_mul] at h
    exact ⟨liftCondition_180.valuationEqOne_118 (hA _) (hA _) h,
      liftCondition_180.valuationEqOne_118 (hA _) (hA _) (by rwa [mul_comm] at h)⟩
  have hmem : ∀ o, e o ∈ O := fun o =>
    liftCondition_180.xMemO_19 hO (Q o) (hQe o) (hunit o).1
  have hinv : ∀ o, e o ≠ 0 → (e o)⁻¹ ∈ O := fun o h0 =>
    liftCondition_180.oMembership_49 hO (Q o) h0 (hQe o) (hunit o).2
  have hyO : ∀ a, X.y a ∈ O := by
    intro a
    have := hmem (some (a, 0))
    simpa [e, X.zero] using this
  refine ⟨⟨⟨hO.1, hyO⟩, fun a b hab => ?_⟩, ?_⟩
  · have h0 : X.y a - X.y b ≠ 0 := sub_ne_zero.2 (X.injective.ne hab)
    exact liftCondition_180.valuationEqOne_196 h0 (hmem (some (a, b))) (hinv (some (a, b)) h0)
  have hc0 : c ≠ 0 := hgen.2.2.1
  have hOneBound_27 : c ∈ O := hmem none
  have hci : c⁻¹ ∈ O := hinv none hc0
  intro x hx j
  let A := liftCondition_180.subalgebraInProof_226 O hO.1 (X.D j)
  have hMulEqMapMul : ∀ i, X.τ i ∈ A := by
    intro i
    refine liftCondition_180.subalgebraIff_10.2 ⟨hO.2 i, ?_⟩
    have h := X.dual j i
    split_ifs at h
    · erw [h]; exact one_mem O
    · erw [h]; exact zero_mem O
  have hALeAdd : ∀ q : MvPolynomial (Fin X.n) ℤ, aeval X.τ q ∈ A :=
    fun q => liftCondition_180.aevalMemAdjoin A X.τ hMulEqMapMul q
  have hAlgebraMapEqMemInsertSelf : θ ∈ O := liftCondition_180.xMemO_19 hO W hgen.2.1 (by
    rw [hgen.1.leadingCoeff, map_one, map_one])
  have hderImpl := liftCondition_180.evalMemO (X.D j) (fun q => (hALeAdd q).2) hAlgebraMapEqMemInsertSelf W
  have hPolynomialGtAlgebraMap : W.eval₂ (aeval X.τ).toRingHom θ = 0 := hgen.2.1
  rw [hPolynomialGtAlgebraMap, map_zero, zero_sub, neg_mem_iff] at hderImpl
  have hLamMembership_3 : θ ∈ A := by
    refine liftCondition_180.subalgebraIff_10.2 ⟨hAlgebraMapEqMemInsertSelf, ?_⟩
    have hToLocalInverseIdentity : c * X.D j θ ∈ O := hderImpl
    have := mul_mem hci hToLocalInverseIdentity
    rwa [← mul_assoc, inv_mul_cancel₀ hc0, one_mul] at this
  have hadj : Algebra.adjoin ℚ (insert θ (Set.range X.τ)) ≤ A :=
    Algebra.adjoin_le (Set.insert_subset hLamMembership_3 (Set.range_subset_iff.2 hMulEqMapMul))
  have hcx := liftCondition_180.subalgebraIff_10.1 (hadj (hC X.K X.n X.τ θ W hind hgen x hx))
  have hCNotMemAdjoin : c ∈ A := by
    rw [← hPc]
    refine liftCondition_180.aevalMemAdjoin A _ ?_ P
    rintro (_ | i)
    exacts [hLamMembership_3, hMulEqMapMul i]
  have hxO : x ∈ O := liftCondition_180.uMemO hO hx
  have h2 := hcx.2
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h2
  have h3 : c * X.D j x ∈ O := by
    have := sub_mem h2 (mul_mem hxO (liftCondition_180.subalgebraIff_10.1 hCNotMemAdjoin).2)
    rwa [add_sub_cancel_right] at this
  have := mul_mem hci h3
  rwa [← mul_assoc, inv_mul_cancel₀ hc0, one_mul] at this

end Arithmetic.MilnorWood.TupleHeightInequality
