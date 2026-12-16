import P.SmallPlaneModels.PlaneModelReduction.PolynomialNatDegree

noncomputable section
namespace ExplicitBounds.PlaneModelReduction
open Arithmetic Arithmetic.PlaneModel
open NumberField Polynomial IntermediateField Module Arithmetic.D
open scoped WithZero

section Helpers

variable {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]

private lemma algebraMapLeOne_4 (v : Place Ω) (c : AlgebraicNumbers) : v.1 (algebraMap AlgebraicNumbers Ω c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (v.2.2 c hc).le

private lemma valuationLeOne_5 (v : Place Ω) {z : Ω} (hz : v.1 z ≤ 1) (q : AlgebraicNumbers[X]) :
    v.1 (aeval z q) ≤ 1 := by
  refine Polynomial.induction_on q (fun a => ?_) (fun p q hp hq => ?_) (fun n a h => ?_)
  · simpa using algebraMapLeOne_4 v a
  · rw [map_add]; exact v.1.map_add_le hp hq
  · rw [pow_succ, ← mul_assoc, map_mul, map_mul, aeval_X]
    exact mul_le_one' h hz

private lemma aevalEqAlgebraMap_18 (q : AlgebraicNumbers[X]) (e : AlgebraicNumbers) (z : Ω) :
    ∃ q' : AlgebraicNumbers[X], aeval z q - algebraMap AlgebraicNumbers Ω (q.eval e) =
        (z - algebraMap AlgebraicNumbers Ω e) * aeval z q' := by
  refine ⟨(q - C (q.eval e)) /ₘ (X - C e), ?_⟩
  have h := congrArg (aeval z) (mul_divByMonic_eq_iff_isRoot.mpr
      (show IsRoot (q - C (q.eval e)) e by simp))
  simp only [map_mul, map_sub, aeval_X, aeval_C] at h
  exact h.symm

private lemma mvPolynomialEqEval_18 (F : MvPolynomial (Fin 2) AlgebraicNumbers) (x y : Ω) :
    MvPolynomial.aeval ![x, y] F = (polynomialInProof_6 F).eval₂ (aeval x).toRingHom y := by
  rw [polynomialInProof_6, ← Polynomial.coe_eval₂RingHom, MvPolynomial.eval₂_comp_left, MvPolynomial.aeval_def]
  congr 1
  · ext c; simp
  · funext i; fin_cases i <;> simp

private lemma aevalEqAlgebraMap_24 (p : AlgebraicNumbers[X]) (z : Ω) :
    aeval z p = algebraMap AlgebraicNumbers Ω p.leadingCoeff * (p.roots.map fun r =>
        z - algebraMap AlgebraicNumbers Ω r).prod := by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
      (p := p) IsAlgClosed.card_roots_eq_natDegree]
  simp [map_multiset_prod, Multiset.map_map]

private lemma evalEqAlgebraMap_7 (P : AlgebraicNumbers[X][X]) (e : AlgebraicNumbers) (x y : Ω) :
    ∃ h ∈ Algebra.adjoin AlgebraicNumbers ({x, y} : Set Ω), P.eval₂ (aeval x).toRingHom y -
      aeval y (P.map (evalRingHom e)) = (x - algebraMap AlgebraicNumbers Ω e) * h := by
  choose q hq using fun j => aevalEqAlgebraMap_18 (P.coeff j) e x
  have hx : x ∈ Algebra.adjoin AlgebraicNumbers ({x, y} : Set Ω) := Algebra.subset_adjoin (by simp)
  have hy : y ∈ Algebra.adjoin AlgebraicNumbers ({x, y} : Set Ω) := Algebra.subset_adjoin (by simp)
  refine ⟨∑ j ∈ Finset.range (P.natDegree + 1), aeval x (q j) * y ^ j,
    Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ hy _), ?_⟩
  · rw [← Polynomial.aeval_subalgebra_coe (q j) _ ⟨x, hx⟩]; exact Subtype.property _
  · rw [aeval_def, eval₂_map, eval₂_eq_sum_range, eval₂_eq_sum_range' _ (Nat.lt_succ_self _),
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.coe_comp, Function.comp_apply,
        coe_evalRingHom]
    rw [← sub_mul, hq j, mul_assoc]

private lemma tEqWithZero {t : ℤᵐ⁰} (ht : t ≠ 0) (h1 : t ≤ 1) : ∃ n : ℕ, t =
    WithZero.exp (-(n : ℤ)) := by
  have hl : WithZero.log t ≤ 0 := by
    rw [← WithZero.exp_le_exp, WithZero.exp_log ht]; simpa using h1
  exact ⟨(-WithZero.log t).toNat, by
      rw [Int.toNat_of_nonneg (by omega), neg_neg, WithZero.exp_log ht]⟩

end Helpers

theorem algebraMapEqWithZero {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]
    (F : MvPolynomial (Fin 2) AlgebraicNumbers) (x y : Ω)
    (e : AlgebraicNumbers) (hgen : AlgebraicNumbers⟮x, y⟯ = ⊤) (hF : MvPolynomial.aeval ![x, y] F = 0)
    (hlead : (polynomialInProof_6 F).leadingCoeff.eval e ≠ 0) (hsep : ((polynomialInProof_6 F).map (evalRingHom e)).Separable)
    (v : Place Ω) (hvImpl : v.1 (x - algebraMap AlgebraicNumbers Ω e) < 1) :
    v.1 (x - algebraMap AlgebraicNumbers Ω e) = WithZero.exp (-1 : ℤ) := by
  classical
  set u := x - algebraMap AlgebraicNumbers Ω e with starProjectionInProof
  set A := Algebra.adjoin AlgebraicNumbers ({x, y} : Set Ω) with toFinsetInProof_2
  have hxA : x ∈ A := Algebra.subset_adjoin (by simp)
  have hyA : y ∈ A := Algebra.subset_adjoin (by simp)
  have hCNotMemAdjoin : ∀ c : AlgebraicNumbers, algebraMap AlgebraicNumbers Ω c ∈ A := fun c => Subalgebra.algebraMap_mem A c
  have hvc : ∀ c : AlgebraicNumbers, c ≠ 0 → v.1 (algebraMap AlgebraicNumbers Ω c) = 1 := v.2.2
  have hAlgebraMapIdentity_91 : ∀ c : AlgebraicNumbers, v.1 (algebraMap AlgebraicNumbers Ω c) ≤ 1 := algebraMapLeOne_4 v
  have hvx : v.1 x ≤ 1 := by
    have : x = algebraMap AlgebraicNumbers Ω e + u := by rw [starProjectionInProof]; ring
    rw [this]; exact v.1.map_add_le (hAlgebraMapIdentity_91 e) hvImpl.le
  set P := polynomialInProof_6 F with hP
  have hstalk : P.eval₂ (aeval x).toRingHom y = 0 := by rw [← mvPolynomialEqEval_18]; exact hF
  have hcoefImpl : ∀ j, v.1 (aeval x (P.coeff j)) ≤ 1 := fun j => valuationLeOne_5 v hvx _
  have hCoeffNeHlead : (P.coeff P.natDegree).eval e ≠ 0 := hlead
  have hlc : v.1 (aeval x (P.coeff P.natDegree)) = 1 := by
    obtain ⟨q, hq⟩ := aevalEqAlgebraMap_18 (P.coeff P.natDegree) e x
    have h1 : aeval x (P.coeff P.natDegree) =
        algebraMap AlgebraicNumbers Ω ((P.coeff P.natDegree).eval e) + u * aeval x q := by
      rw [← hq]; ring
    rw [h1, Valuation.map_add_eq_of_lt_left, hvc _ hCoeffNeHlead]
    rw [hvc _ hCoeffNeHlead, v.1.map_mul]
    exact (mul_le_of_le_one_right' (valuationLeOne_5 v hvx q)).trans_lt hvImpl
  have hvy : v.1 y ≤ 1 := by
    by_contra hy
    push Not at hy
    have hs := hstalk
    rw [eval₂_eq_sum_range, Finset.sum_range_succ, add_eq_zero_iff_eq_neg] at hs
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hs
    have hlt : v.1 (∑ j ∈ Finset.range P.natDegree, aeval x (P.coeff j) * y ^ j) < v.1
        y ^ P.natDegree := by
      refine v.1.map_sum_lt (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hy))) fun j hj => ?_
      rw [v.1.map_mul, v.1.map_pow]
      exact (mul_le_of_le_one_left' (hcoefImpl j)).trans_lt
          (pow_lt_pow_right₀ hy (Finset.mem_range.mp hj))
    rw [hs, Valuation.map_neg, v.1.map_mul, v.1.map_pow, hlc, one_mul] at hlt
    exact lt_irrefl _ hlt
  have hAO : ∀ z ∈ A, v.1 z ≤ 1 := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      rcases (by simpa using hz : z = x ∨ z = y) with h | h
      · rw [h]; exact hvx
      · rw [h]; exact hvy
    | algebraMap c => exact hAlgebraMapIdentity_91 c
    | add a b _ _ ha hb => exact v.1.map_add_le ha hb
    | mul a b _ _ ha hb => rw [v.1.map_mul]; exact mul_le_one' ha hb

  set derivationAlgebraicClosure_2 := P.map (evalRingHom e) with evalRingHomInProof_7
  have hLeadingCoeffNeLeadingCoeffNeZero : derivationAlgebraicClosure_2.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hsep.ne_zero
  obtain ⟨h, submoduleSubfield_5, hh⟩ := evalEqAlgebraMap_7 P e x y
  rw [hstalk, zero_sub] at hh
  have hAevalEqNegNeg : aeval y derivationAlgebraicClosure_2 = -(u * h) := by rw [← hh, neg_neg]
  have hAevalEqBy_10 : v.1 (aeval y derivationAlgebraicClosure_2) < 1 := by
    rw [hAevalEqNegNeg, Valuation.map_neg, v.1.map_mul]
    exact (mul_le_of_le_one_right' (hAO h submoduleSubfield_5)).trans_lt hvImpl
  have hAlgebraMapIdentity_147 : ∀ r : AlgebraicNumbers, v.1 (y - algebraMap AlgebraicNumbers Ω r) ≤ 1 := fun r => by
    rw [sub_eq_add_neg, ← map_neg]; exact v.1.map_add_le hvy (hAlgebraMapIdentity_91 _)
  obtain ⟨y₀, hy₀, hvw⟩ : ∃ y₀ ∈ derivationAlgebraicClosure_2.roots, v.1 (y - algebraMap AlgebraicNumbers Ω y₀) < 1 := by
    by_contra hno
    push Not at hno
    have hp : (derivationAlgebraicClosure_2.roots.map fun r => v.1 (y - algebraMap AlgebraicNumbers Ω r)).prod = 1 :=
      Multiset.prod_eq_one fun a ha => by
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp ha
        exact le_antisymm (hAlgebraMapIdentity_147 r) (hno r hr)
    rw [aevalEqAlgebraMap_24, v.1.map_mul, hvc _ hLeadingCoeffNeLeadingCoeffNeZero, one_mul, map_multiset_prod, Multiset.map_map]
        at hAevalEqBy_10
    simp only [Function.comp_def] at hAevalEqBy_10
    rw [hp] at hAevalEqBy_10
    exact lt_irrefl _ hAevalEqBy_10
  set w := y - algebraMap AlgebraicNumbers Ω y₀ with algebraMapInProof_188
  set RangeIsAlgClosedCondition := algebraMap AlgebraicNumbers Ω derivationAlgebraicClosure_2.leadingCoeff * ((derivationAlgebraicClosure_2.roots.erase y₀).map fun r =>
      y - algebraMap AlgebraicNumbers Ω r).prod
    with hNatDegreeLeN
  have hAevalEqMul : aeval y derivationAlgebraicClosure_2 = w * RangeIsAlgClosedCondition := by
    rw [aevalEqAlgebraMap_24, ← Multiset.cons_erase hy₀, Multiset.map_cons, Multiset.prod_cons,
        hNatDegreeLeN, algebraMapInProof_188]
    ring
  have hByIdentity_181 : RangeIsAlgClosedCondition ∈ A := by
    refine A.mul_mem (hCNotMemAdjoin _) (Subalgebra.multiset_prod_mem _ fun a ha => ?_)
    obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp ha
    exact A.sub_mem hyA (hCNotMemAdjoin r)
  have hHvs : v.1 RangeIsAlgClosedCondition = 1 := by
    rw [hNatDegreeLeN, v.1.map_mul, hvc _ hLeadingCoeffNeLeadingCoeffNeZero, one_mul, map_multiset_prod, Multiset.map_map]
    refine Multiset.prod_eq_one fun a ha => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp ha
    have hNeInProof : r ≠ y₀ := ((nodup_roots hsep).mem_erase_iff.mp hr).1
    have hyr : y - algebraMap AlgebraicNumbers Ω r = algebraMap AlgebraicNumbers Ω (y₀ - r) + w := by rw [algebraMapInProof_188, map_sub]; ring
    simp only [Function.comp_apply]
    rw [hyr, Valuation.map_add_eq_of_lt_left, hvc _ (sub_ne_zero.mpr hNeInProof.symm)]
    rwa [hvc _ (sub_ne_zero.mpr hNeInProof.symm)]
  have hMapZeroDistinct_5 : RangeIsAlgClosedCondition ≠ 0 := by intro h0; rw [h0, map_zero] at hHvs; exact zero_ne_one hHvs
  have hMulIdentity_143 : w * RangeIsAlgClosedCondition = -(u * h) := hAevalEqMul.symm.trans hAevalEqNegNeg

  have hdec : ∀ z ∈ A, ∃ c : AlgebraicNumbers, ∃ a ∈ A, ∃ b ∈ A, z = algebraMap AlgebraicNumbers Ω c + u * a + w * b := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      rcases (by simpa using hz : z = x ∨ z = y) with h | h
      · exact ⟨e, 1, A.one_mem, 0, A.zero_mem, by rw [h, starProjectionInProof]; ring⟩
      · exact ⟨y₀, 0, A.zero_mem, 1, A.one_mem, by rw [h, algebraMapInProof_188]; ring⟩
    | algebraMap c => exact ⟨c, 0, A.zero_mem, 0, A.zero_mem, by ring⟩
    | add z z' _ _ ih ih' =>
      obtain ⟨c, a, ha, b, hb, rfl⟩ := ih
      obtain ⟨c', a', ha', b', hb', rfl⟩ := ih'
      exact ⟨c + c', a + a', A.add_mem ha ha', b + b', A.add_mem hb hb', by rw [map_add]; ring⟩
    | mul z z' _ hz' ih ih' =>
      obtain ⟨c, a, ha, b, hb, rfl⟩ := ih
      obtain ⟨c', a', ha', b', hb', hHaHb⟩ := ih'
      refine ⟨c * c', algebraMap AlgebraicNumbers Ω c * a' + a * z',
          A.add_mem (A.mul_mem (hCNotMemAdjoin c) ha') (A.mul_mem ha hz'),
        algebraMap AlgebraicNumbers Ω c * b' + b * z', A.add_mem (A.mul_mem (hCNotMemAdjoin c) hb') (A.mul_mem hb hz'), ?_⟩
      rw [hHaHb, map_mul]; ring
  have hstepImpl : ∀ a ∈ A, ∀ s ∈ A, v.1 s = 1 → ∃ c : AlgebraicNumbers, ∃ a' ∈ A, ∃ s' ∈ A, v.1 s' = 1 ∧
      a / s = algebraMap AlgebraicNumbers Ω c + u * (a' / s') := by
    intro a ha s hs hvs
    obtain ⟨c, a₁, ha₁, b₁, hb₁, hAEqAeval⟩ := hdec a ha
    obtain ⟨d, a₂, ha₂, b₂, hb₂, hseq⟩ := hdec s hs
    have hα : a * RangeIsAlgClosedCondition = algebraMap AlgebraicNumbers Ω c * RangeIsAlgClosedCondition + u * (a₁ * RangeIsAlgClosedCondition - h * b₁) := by
      rw [hAEqAeval]; linear_combination b₁ * hMulIdentity_143
    have hσ : s * RangeIsAlgClosedCondition = algebraMap AlgebraicNumbers Ω d * RangeIsAlgClosedCondition + u * (a₂ * RangeIsAlgClosedCondition - h * b₂) := by
      rw [hseq]; linear_combination b₂ * hMulIdentity_143
    have hMulEqSubMem : a₂ * RangeIsAlgClosedCondition - h * b₂ ∈ A := A.sub_mem (A.mul_mem ha₂ hByIdentity_181) (A.mul_mem submoduleSubfield_5 hb₂)
    have hMulEqSubMem_2 : a₁ * RangeIsAlgClosedCondition - h * b₁ ∈ A := A.sub_mem (A.mul_mem ha₁ hByIdentity_181) (A.mul_mem submoduleSubfield_5 hb₁)
    have hs0 : s ≠ 0 := by intro h0; rw [h0, map_zero] at hvs; exact zero_ne_one hvs
    have hd : d ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_mul, zero_add] at hσ
      have := congrArg v.1 hσ
      rw [Valuation.map_mul v.1 s RangeIsAlgClosedCondition, hvs, hHvs, one_mul, Valuation.map_mul] at this
      exact absurd this (ne_of_gt ((mul_le_of_le_one_right' (hAO _ hMulEqSubMem)).trans_lt hvImpl))
    have hD0 : algebraMap AlgebraicNumbers Ω d ≠ 0 := (_root_.map_ne_zero _).mpr hd
    refine ⟨c / d, algebraMap AlgebraicNumbers Ω d * (a₁ * RangeIsAlgClosedCondition - h * b₁) - algebraMap AlgebraicNumbers Ω c * (a₂ * RangeIsAlgClosedCondition - h * b₂),
      A.sub_mem (A.mul_mem (hCNotMemAdjoin d) hMulEqSubMem_2) (A.mul_mem (hCNotMemAdjoin c) hMulEqSubMem), algebraMap AlgebraicNumbers Ω d * RangeIsAlgClosedCondition * s,
      A.mul_mem (A.mul_mem (hCNotMemAdjoin d) hByIdentity_181) hs, by
        rw [v.1.map_mul, v.1.map_mul, hvc d hd, hHvs, hvs, one_mul, one_mul], ?_⟩
    rw [map_div₀]
    field_simp
    linear_combination (algebraMap AlgebraicNumbers Ω d) * hα - (algebraMap AlgebraicNumbers Ω c) * hσ

  have hpowImpl : ∀ n : ℕ, ∀ a ∈ A, ∀ s ∈ A, v.1 s = 1 → a / s ≠ 0 → v.1 (a / s) =
      WithZero.exp (-(n : ℤ)) →
      ∃ k : ℕ, v.1 (a / s) = v.1 u ^ k := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro a ha s hs hvs hz hValuationEqOne_3
    obtain ⟨c, a', ha', s', hs', hvs', heq⟩ := hstepImpl a ha s hs hvs
    by_cases hc : c = 0
    · rw [hc, map_zero, zero_add] at heq
      have hu0 : u ≠ 0 := by rintro h0; rw [h0, zero_mul] at heq; exact hz heq
      have hz' : a' / s' ≠ 0 := by rintro h0; rw [h0, mul_zero] at heq; exact hz heq
      have hle : v.1 (a' / s') ≤ 1 := by rw [v.1.map_div, hvs', div_one]; exact hAO a' ha'
      obtain ⟨m, hm⟩ := tEqWithZero ((Valuation.ne_zero_iff _).mpr hz') hle
      obtain ⟨mu, hmuImpl⟩ := tEqWithZero ((Valuation.ne_zero_iff _).mpr hu0) hvImpl.le
      have hMuNeZero : mu ≠ 0 := by rintro rfl; rw [hmuImpl] at hvImpl; simp at hvImpl
      have hn : (n : ℤ) = mu + m := by
        rw [heq, v.1.map_mul, hmuImpl, hm, ← WithZero.exp_add, WithZero.exp_inj] at hValuationEqOne_3
        omega
      obtain ⟨k, hk⟩ := ih m (by omega) a' ha' s' hs' hvs' hz' hm
      exact ⟨k + 1, by rw [heq, v.1.map_mul, hk, pow_succ, mul_comm]⟩
    · refine ⟨0, ?_⟩
      rw [heq, pow_zero, Valuation.map_add_eq_of_lt_left, hvc c hc]
      rw [hvc c hc, v.1.map_mul, v.1.map_div, hvs', div_one]
      exact (mul_le_of_le_one_right' (hAO a' ha')).trans_lt hvImpl
  have hPrimeFactorsIdentity : ∀ g ∈ A, g ≠ 0 → ∃ k : ℕ, v.1 g = v.1 u ^ k := by
    intro g hg hg0
    obtain ⟨n, hn⟩ := tEqWithZero ((Valuation.ne_zero_iff _).mpr hg0) (hAO g hg)
    simpa using hpowImpl n g hg 1 A.one_mem (by simp) (by simpa using hg0) (by simpa using hn)
  obtain ⟨π, hπ⟩ := v.2.1 (WithZero.exp (-1 : ℤ))
  have hAlgebraicNumbersEqIntermediate : π ∈ AlgebraicNumbers⟮x, y⟯ := hgen ▸ IntermediateField.mem_top
  obtain ⟨g, hg, t, ht, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hAlgebraicNumbersEqIntermediate
  have hg0 : g ≠ 0 := by
    rintro rfl; rw [zero_div, map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  have ht0Impl : t ≠ 0 := by
    rintro rfl; rw [div_zero, map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  obtain ⟨i, hi⟩ := hPrimeFactorsIdentity g hg hg0
  obtain ⟨j, hj⟩ := hPrimeFactorsIdentity t ht ht0Impl
  rw [v.1.map_div, hi, hj] at hπ
  by_cases hu0 : u = 0
  · rw [hu0, map_zero] at hi hj hπ
    rcases i with _ | i
    · rcases j with _ | j
      · simp only [pow_zero, div_one] at hπ
        exact absurd (WithZero.exp_eq_one.mp hπ.symm) (by norm_num)
      · simp at hj; exact absurd hj ht0Impl
    · simp at hi; exact absurd hi hg0
  · obtain ⟨mu, hmuImpl⟩ := tEqWithZero ((Valuation.ne_zero_iff _).mpr hu0) hvImpl.le
    rw [hmuImpl, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_sub, WithZero.exp_inj] at hπ
    simp only [nsmul_eq_mul] at hπ
    have h1 : (mu : ℤ) * ((i : ℤ) - j) = 1 := by linear_combination -hπ
    rw [hmuImpl, Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg mu) h1]

end ExplicitBounds.PlaneModelReduction
