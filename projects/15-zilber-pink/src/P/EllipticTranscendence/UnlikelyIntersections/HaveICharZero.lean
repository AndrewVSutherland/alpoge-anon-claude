import Mathlib
import P.EllipticTranscendence.UnlikelyIntersections.Std

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UnlikelyIntersections.S.NeOfBeqFalseERkUnionLeERkAddERkTheory

open UnlikelyIntersections.S

noncomputable section

theorem noIndexEqZero {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (D : Derivation R A A)
    (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n : A)) = 0 := by
  rw [← Nat.cast_ofNat (R := A) (n := n)]
  exact D.map_natCast _

theorem uniformPointsSucc {C K : Type} [Field C] [Field K] [CharZero K] [Algebra C K] (d : Derivation C K K)
    (l : K) (h0 : l ≠ 0) (h1 : l ≠ 1) :
    d (IsogenyEstimates.a l) = -(2 * l - 1) / (2 * l ^ 2 * (l - 1) ^ 2) * d l := by
  have h1Impl : l - 1 ≠ 0 := sub_ne_zero.2 h1
  simp only [IsogenyEstimates.a, Derivation.leibniz_div, Derivation.map_one_eq_zero, Derivation.leibniz,
    map_sub, noIndexEqZero, smul_eq_mul]
  field_simp
  ring

theorem valueEqZero_1293 {C K : Type} [Field C] [Field K] [Algebra C K] (d : Derivation C K K) :
    d (1 / 2 : K) = 0 := by
  rw [Derivation.leibniz_div, Derivation.map_one_eq_zero, noIndexEqZero]
  simp

theorem mapAddMapSub : UnlikelyIntersections.S.CharZeroDerivationCondition_32 := by
  intro C F _ _ _ _ D t P Q R e hQR hP hQ hR he
  have hd := congrArg D he
  simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, noIndexEqZero, map_zero,
    smul_eq_mul, nsmul_eq_mul, hQ, hR] at hd
  have hNeInProof : e ^ 2 - Q ≠ 0 := by
    intro h0
    apply hQR
    linear_combination (-(Q ^ 2 + Q * e ^ 2 + e ^ 4)) * h0 - (R + e ^ 3) * (he - 3 * e * h0) / 2
  have key : (e ^ 2 - Q) * (D e - D t * (2 * P * e + 2 * e ^ 2 - 4 * Q)) = 0 := by
    linear_combination hd / 3 - D t * (2 * P + 2 * e) * he
  rcases mul_eq_zero.1 key with h | h
  · exact absurd h hNeInProof
  · exact sub_eq_zero.1 h

theorem finCasesZeroEta : UnlikelyIntersections.S.CharZeroDerivationCondition_18 := by
  intro C K _ _ _ _ t l s r δ hs ht hss hr
  ext j
  fin_cases j <;> simp only [omega, ht, hss, hr, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Pi.zero_apply] <;> field_simp <;> ring

theorem matrixDetFinThree_2 : UnlikelyIntersections.S.CharZeroMatrixCondition_6 := by
  intro K _ _ t s r hs
  simp [matrixInProof_454, Matrix.det_fin_three]
  field_simp
  ring

theorem finCasesMatrix : UnlikelyIntersections.S.CharZeroCondition_10 := by
  intro K _ _ t s r hs
  ext j
  fin_cases j <;> simp [matrixMulVec_4, matrixInProof_454, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    field_simp <;> ring

theorem finCasesInProof_5 : UnlikelyIntersections.S.CharZeroDerivationCondition_23 := by
  intro C K _ _ _ _ t l s r f δ δ'
  ext j
  fin_cases j <;> simp [omega] <;> ring

theorem lamIdentity_113 {C F : Type} [Field C] [Field F] [Algebra C F] (D : Derivation C F F)
    (L : IntermediateField C F) (lam : F →ₗ[L] L) (f : L) : derivationInProof_50 D L lam f = lam (D (f : F)) :=
  rfl

theorem lamDual : UnlikelyIntersections.S.DerivationAlgebraMapCondition_4 := by
  intro C F _ _ _ D hkerImpl L ⟨f, hFLNePolynomial, hf⟩
  constructor
  · obtain ⟨lam, hlam⟩ : ∃ lam : Module.Dual L F, lam (D f) ≠ 0 := by
      by_contra h
      push_neg at h
      exact hf ((Module.forall_dual_apply_eq_zero_iff L (D f)).1 h)
    refine ⟨lam, fun h0 => hlam ?_⟩
    have h1 := congrArg (fun d : Derivation C L L => d ⟨f, hFLNePolynomial⟩) h0
    simpa [lamIdentity_113] using h1
  · intro g hg
    have hCastSuccIdentity : D (g : F) = 0 := by
      apply (Module.forall_dual_apply_eq_zero_iff L (D (g : F))).1
      intro lam
      have h1 := hg lam
      rwa [lamIdentity_113] at h1
    obtain ⟨c, hc⟩ := hkerImpl g hCastSuccIdentity
    exact ⟨c, Subtype.ext hc⟩

theorem mulIdentity_1197 {R : Type} [CommRing R] (p : Fin 3 → R) :
    matrixInProof_491 p = !![-p 1, p 0, 0; -2 * p 2, 0, 2 * p 0; 0, -p 2, p 1] := by
  ext j m
  fin_cases j <;> fin_cases m <;> simp [matrixInProof_491, colIdentity, Pi.single_apply]

theorem subNeZeroHa : UnlikelyIntersections.S.CharZeroDerivationCondition_17 := by
  intro C K _ _ _ _ t l s r δ δ' hs hAlgebraMapNeZero hl1Impl
  have hLogEqLogNonneg_7 : l - 1 ≠ 0 := sub_ne_zero.2 hl1Impl
  have ha := uniformPointsSucc δ l hAlgebraMapNeZero hl1Impl
  have ha' := uniformPointsSucc δ' l hAlgebraMapNeZero hl1Impl
  ext j
  fin_cases j <;> simp [omega, colIdentity, Derivation.commutator_apply] <;>
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_div,
      Derivation.leibniz_inv, Derivation.leibniz_pow, Derivation.map_one_eq_zero, noIndexEqZero, valueEqZero_1293,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, ha, ha'] <;>
    simp only [IsogenyEstimates.a] <;> field_simp <;> ring

theorem subNeZeroMulIdentity : UnlikelyIntersections.S.CharZeroDerivationCondition_21 := by
  intro C K _ _ _ _ t l s r δ hs hAlgebraMapNeZero hl1Impl
  have hLogEqLogNonneg_7 : l - 1 ≠ 0 := sub_ne_zero.2 hl1Impl
  rw [mulIdentity_1197]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrixInProof_454, IsogenyEstimates.M.matrixInProof_135, IsogenyEstimates.M.matrixInProof_162, omega, Matrix.mul_apply, Fin.sum_univ_three] <;>
    (try simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_div,
      Derivation.leibniz_inv, Derivation.leibniz_pow, Derivation.map_one_eq_zero, noIndexEqZero, valueEqZero_1293,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]) <;>
    (try simp only [IsogenyEstimates.a]) <;> (try field_simp) <;> ring

theorem subNeZero_8 : UnlikelyIntersections.S.CharZeroDerivationCondition_31 := by
  intro C F _ _ _ _ D t P Q R e0 e1 e2 hQR hP hQ hR h0 h1 h2 h01Impl hAddSubgroupBound h12
  have hERk := mapAddMapSub C F D t P Q R e0 hQR hP hQ hR h0
  have hERk_3 := mapAddMapSub C F D t P Q R e1 hQR hP hQ hR h1
  have hERk_6 := mapAddMapSub C F D t P Q R e2 hQR hP hQ hR h2
  have u0 : e1 - e0 ≠ 0 := sub_ne_zero.2 (Ne.symm h01Impl)
  have v0 : e2 - e0 ≠ 0 := sub_ne_zero.2 (Ne.symm hAddSubgroupBound)
  have finsuppStrictBound : e2 - e1 ≠ 0 := sub_ne_zero.2 (Ne.symm h12)
  have hSubNeSubNeZero : e0 ^ 2 + e0 * e1 + e1 ^ 2 = 3 * Q := by
    have h3 : (e0 - e1) * (e0 ^ 2 + e0 * e1 + e1 ^ 2 - 3 * Q) = 0 := by
      linear_combination h0 - h1
    have h4 := (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 h01Impl)
    linear_combination h4
  have hSmallIdentity_3 : e0 ^ 2 + e0 * e2 + e2 ^ 2 = 3 * Q := by
    have h3 : (e0 - e2) * (e0 ^ 2 + e0 * e2 + e2 ^ 2 - 3 * Q) = 0 := by
      linear_combination h0 - h2
    have h4 := (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hAddSubgroupBound)
    linear_combination h4
  have hsum : e2 = -e0 - e1 := by
    have h3 : (e1 - e2) * (e0 + e1 + e2) = 0 := by linear_combination hSubNeSubNeZero - hSmallIdentity_3
    have h4 := (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 h12)
    linear_combination h4
  have hQe : Q = (e0 ^ 2 + e0 * e1 + e1 ^ 2) / 3 := by linear_combination -hSubNeSubNeZero / 3
  have hEvalGt : R = (3 * Q * e0 - e0 ^ 3) / 2 := by linear_combination h0 / 2
  have hl : stdInProof_4 e0 e1 e2 = (e2 - e0) / (e1 - e0) := by unfold stdInProof_4 stdInProof; ring
  have hl1Impl : stdInProof_4 e0 e1 e2 - 1 = (e2 - e1) / (e1 - e0) := by
    rw [hl]; field_simp; ring
  have ha : IsogenyEstimates.a (stdInProof_4 e0 e1 e2) = (e1 - e0) ^ 2 / (2 * (e2 - e0) * (e2 - e1)) := by
    unfold IsogenyEstimates.a; rw [hl1Impl, hl]; field_simp
  have hr : stdInProof_2 P e0 e1 e2 = P / (e1 - e0) - (2 * ((e2 - e0) / (e1 - e0)) - 1) / 3 := by
    unfold stdInProof_2 stdInProof; rw [hl]; ring
  have hs : stdInProof e0 e1 = 1 / (e1 - e0) := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs]; exact one_div_ne_zero u0
  · rw [hl]; exact div_ne_zero v0 u0
  · intro h
    have h3 := hl1Impl
    rw [h, sub_self] at h3
    exact div_ne_zero finsuppStrictBound u0 h3.symm
  · rw [ha, hl, hs]
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_div,
      Derivation.leibniz_inv, Derivation.leibniz_pow, Derivation.map_one_eq_zero, noIndexEqZero, valueEqZero_1293,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, hERk, hERk_3, hERk_6, hP]
    field_simp
    subst hsum
    subst hEvalGt
    subst hQe
    ring
  · rw [ha, hr, hl, hs]
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_div,
      Derivation.leibniz_inv, Derivation.leibniz_pow, Derivation.map_one_eq_zero, noIndexEqZero, valueEqZero_1293,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, hERk, hERk_3, hERk_6, hP]
    field_simp
    subst hsum
    subst hEvalGt
    subst hQe
    ring
  · rw [ha, hr, hl]
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_div,
      Derivation.leibniz_inv, Derivation.leibniz_pow, Derivation.map_one_eq_zero, noIndexEqZero, valueEqZero_1293,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, hERk, hERk_3, hERk_6, hP]
    field_simp
    subst hsum
    subst hEvalGt
    subst hQe
    ring
  · have hd : Q ^ 3 - R ^ 2 ≠ 0 := sub_ne_zero.2 hQR
    unfold symInProof
    rw [hl1Impl, hl]
    field_simp
    subst hsum
    subst hEvalGt
    subst hQe
    ring

theorem unfoldAlgebraicIndependentLe {C E : Type} [Field C] [Field E] [Algebra C E] (A B : Set E)
    (h : ∀ a ∈ A, IsAlgebraic (Algebra.adjoin C B) a) : setTrdeg C A ≤ setTrdeg C B := by
  unfold setTrdeg
  calc (AlgebraicIndependent.matroid C E).eRk A
      ≤ (AlgebraicIndependent.matroid C E).eRk ((AlgebraicIndependent.matroid C E).closure B) := by
        apply Matroid.eRk_mono
        intro a ha
        rw [AlgebraicIndependent.matroid_closure_eq]
        exact h a ha
    _ = (AlgebraicIndependent.matroid C E).eRk B := Matroid.eRk_closure_eq _ _

theorem isAlgebraicInProof_77 {C E : Type} [Field C] [Field E] [CharZero E] [Algebra C E] {l : E}
    (hAlgebraMapNeZero : l ≠ 0) (hl1Impl : l ≠ 1) (S : Subalgebra C E) (hx : symInProof l ∈ S) : IsAlgebraic S l := by
  have hLogEqLogNonneg_7 : l - 1 ≠ 0 := sub_ne_zero.2 hl1Impl
  let RowSubmoduleCondition : S := ⟨symInProof l, hx⟩
  refine ⟨256 * (Polynomial.X ^ 2 - Polynomial.X + 1) ^ 3 -
    Polynomial.C RowSubmoduleCondition * Polynomial.X ^ 2 * (Polynomial.X - 1) ^ 2, ?_, ?_⟩
  · intro h
    have h1 := congrArg (Polynomial.eval 0) h
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_zero,
      Polynomial.eval_ofNat] at h1
    have h2 := congrArg (fun z : S => (z : E)) h1
    norm_num at h2
  · simp only [map_sub, map_mul, map_pow, map_add, Polynomial.aeval_X, Polynomial.aeval_C,
      map_one, map_ofNat]
    show 256 * (l ^ 2 - l + 1) ^ 3 - symInProof l * l ^ 2 * (l - 1) ^ 2 = 0
    unfold symInProof
    field_simp
    ring

theorem rangeLeCard_7 {ι F : Type} [Fintype ι] (s : ι → F) :
    (Set.range s).encard ≤ (Fintype.card ι : ℕ∞) := by
  rw [← Set.image_univ]
  refine (Set.encard_image_le _ _).trans ?_
  rw [Set.encard_univ, ENat.card_eq_coe_fintype_card]

theorem rangeIsAlgebraic : UnlikelyIntersections.S.CharZeroSymCondition := by
  intro C F _ _ _ _ ι _ t l s r x hAlgebraMapNeZero hl1Impl hx
  have hLogLeLx : setTrdeg C (Set.range l) ≤ setTrdeg C (Set.range x) := by
    apply unfoldAlgebraicIndependentLe
    rintro _ ⟨i, rfl⟩
    exact isAlgebraicInProof_77 (hAlgebraMapNeZero i) (hl1Impl i) _ (by rw [← hx i]; exact Algebra.subset_adjoin ⟨i, rfl⟩)
  have hs : setTrdeg C (Set.range s) ≤ Fintype.card ι :=
    (Matroid.eRk_le_encard _ _).trans (rangeLeCard_7 s)
  have hr : setTrdeg C (Set.range r) ≤ Fintype.card ι :=
    (Matroid.eRk_le_encard _ _).trans (rangeLeCard_7 r)
  unfold setTrdeg at *
  set M := AlgebraicIndependent.matroid C F
  calc M.eRk (Set.range t ∪ Set.range l ∪ Set.range s ∪ Set.range r)
      ≤ M.eRk (Set.range t ∪ Set.range l ∪ Set.range s) + M.eRk (Set.range r) :=
        Matroid.eRk_union_le_eRk_add_eRk _ _ _
    _ ≤ M.eRk (Set.range t ∪ Set.range l) + M.eRk (Set.range s) + M.eRk (Set.range r) := by
        gcongr; exact Matroid.eRk_union_le_eRk_add_eRk _ _ _
    _ ≤ M.eRk (Set.range t) + M.eRk (Set.range l) + M.eRk (Set.range s) + M.eRk (Set.range r) := by
        gcongr; exact Matroid.eRk_union_le_eRk_add_eRk _ _ _
    _ ≤ M.eRk (Set.range t) + M.eRk (Set.range x) + Fintype.card ι + Fintype.card ι := by
        gcongr
    _ = M.eRk (Set.range t) + M.eRk (Set.range x) + 2 * (Fintype.card ι : ℕ∞) := by ring

theorem powIdentity_826 {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (Q R : Ω)
    (hQR : Q ^ 3 ≠ R ^ 2) :
    ∃ e0 e1 : Ω, e0 ^ 3 - 3 * Q * e0 + 2 * R = 0 ∧ e1 ^ 3 - 3 * Q * e1 + 2 * R = 0 ∧
      (-e0 - e1) ^ 3 - 3 * Q * (-e0 - e1) + 2 * R = 0 ∧ e0 ≠ e1 ∧ e0 ≠ -e0 - e1 ∧
      e1 ≠ -e0 - e1 := by
  have hD3EqAdd : (Polynomial.X ^ 3 - Polynomial.C (3 * Q) * Polynomial.X + Polynomial.C (2 * R) :
      Polynomial Ω).degree = 3 := by compute_degree!
  obtain ⟨e0, he0⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ 3 - Polynomial.C (3 * Q) * Polynomial.X + Polynomial.C (2 * R))
    (by rw [hD3EqAdd]; exact ne_of_beq_false rfl)
  have h0 : e0 ^ 3 - 3 * Q * e0 + 2 * R = 0 := by
    have h := he0
    simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at h
    linear_combination h
  have hd2Impl : (Polynomial.X ^ 2 + Polynomial.C e0 * Polynomial.X + Polynomial.C (e0 ^ 2 - 3 * Q) :
      Polynomial Ω).degree = 2 := by compute_degree!
  obtain ⟨e1, he1⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ 2 + Polynomial.C e0 * Polynomial.X + Polynomial.C (e0 ^ 2 - 3 * Q))
    (by rw [hd2Impl]; exact ne_of_beq_false rfl)
  have hq : e1 ^ 2 + e0 * e1 + (e0 ^ 2 - 3 * Q) = 0 := by
    have h := he1
    simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at h
    linear_combination h
  have key : Q ^ 3 - R ^ 2 = (e0 - e1) ^ 2 * (e0 + 2 * e1) ^ 2 * (2 * e0 + e1) ^ 2 / 108 := by
    have hQ : Q = (e0 ^ 2 + e0 * e1 + e1 ^ 2) / 3 := by linear_combination -hq / 3
    have hR : R = (3 * Q * e0 - e0 ^ 3) / 2 := by linear_combination h0 / 2
    rw [hR, hQ]
    ring
  refine ⟨e0, e1, h0, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (e1 - e0) * hq + h0
  · linear_combination (-e0 - e1 - e0) * hq + h0
  · intro h
    apply hQR
    rw [h] at key
    linear_combination key
  · intro h
    have h' : e1 = -2 * e0 := by linear_combination h
    subst h'
    apply hQR
    linear_combination key
  · intro h
    have h' : e0 = -2 * e1 := by linear_combination h
    subst h'
    apply hQR
    linear_combination key

theorem algebraMapEqX_10 {C E : Type} [Field C] [IsAlgClosed C] [Field E] [Algebra C E] (x : E)
    (h : IsAlgebraic C x) : ∃ c : C, algebraMap C E c = x :=
  RingHom.mem_range.1 (minpoly.mem_range_of_degree_eq_one C x
    (IsAlgClosed.degree_eq_one_of_irreducible C (minpoly.irreducible h.isIntegral)))

theorem finrankIdentity_11 (lamInProof_79 : UnlikelyIntersections.S.MvPolynomialAevalCondition_26) {C A B : Type} [Field C] [Field A] [Field B] [Algebra C A]
    [Algebra C B] (φ : A →ₐ[C] B) (S : Set A) : setTrdeg C (φ '' S) = setTrdeg C S := by
  have h := lamInProof_79 C A B A id (fun a => φ a) (fun p => by
    have e : φ (MvPolynomial.aeval id p) = MvPolynomial.aeval (fun i => φ (id i)) p := by
      rw [← MvPolynomial.comp_aeval]; rfl
    rw [show MvPolynomial.aeval (fun a => φ a) p = MvPolynomial.aeval (fun i => φ (id i)) p from rfl,
      ← e, map_eq_zero_iff φ φ.toRingHom.injective]) S
  simpa [Set.image_id] using h.symm

theorem isAlgebraicAdjoin_11 {C E : Type} [Field C] [Field E] [Algebra C E] (G : Set E) (y : E)
    (hy : y ∈ IntermediateField.adjoin C G) : IsAlgebraic (Algebra.adjoin C G) y := by
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hy
  by_cases h0 : s = 0
  · rw [h0, div_zero]; exact isAlgebraic_zero
  · let modularFormEta : Algebra.adjoin C G := ⟨s, hs⟩
    let dualInProof_5 : Algebra.adjoin C G := ⟨r, hr⟩
    refine ⟨Polynomial.C modularFormEta * Polynomial.X - Polynomial.C dualInProof_5, ?_, ?_⟩
    · intro h
      have hc : (Polynomial.C modularFormEta * Polynomial.X - Polynomial.C dualInProof_5).coeff 1 = modularFormEta := by simp
      rw [h, Polynomial.coeff_zero] at hc
      have h2 := congrArg (fun z : Algebra.adjoin C G => (z : E)) hc
      exact h0 (by simpa [modularFormEta] using h2.symm)
    · simp only [map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
      show s * (r / s) - r = 0
      field_simp
      ring

theorem lamIdentity_84 {C E : Type} [Field C] [Field E] [Algebra C E] (K : IntermediateField C E)
    (lam : E →ₗ[K] K) (k : K) (y : E) : lam ((k : E) * y) = k * lam y := by
  rw [← smul_eq_mul k (lam y), ← map_smul]
  rfl

theorem mapDivMapMulEq_3 {C E : Type} [Field C] [Field E] [CharZero E] [Algebra C E]
    (K : IntermediateField C E) [CharZero K] (x : K) : ((IsogenyEstimates.a x : K) : E) = IsogenyEstimates.a (x : E) := by
  show K.val (IsogenyEstimates.a x) = IsogenyEstimates.a (K.val x)
  simp only [IsogenyEstimates.a, map_div₀, map_mul, map_sub, map_one, map_ofNat]

theorem kMembership_22 {C E : Type} [Field C] [Field E] [Algebra C E] (K : IntermediateField C E)
    (y : E) (hy : y ∈ K) : symInProof y ∈ K := by
  have hEqInProof_54 : (256 : E) ∈ K := by
    have h := IntermediateField.natCast_mem K 256
    simpa using h
  unfold symInProof
  exact div_mem (mul_mem hEqInProof_54 (pow_mem (add_mem (sub_mem (pow_mem hy 2) hy) (one_mem _)) 3))
    (mul_mem (pow_mem hy 2) (pow_mem (sub_mem hy (one_mem _)) 2))

theorem intermediateFieldAdjoin_45 {C E : Type} [Field C] [Field E] [Algebra C E] (G : Set E)
    (hG : G.Finite) : (⊤ : IntermediateField C (IntermediateField.adjoin C G)).FG := by
  have hT : IntermediateField.adjoin C
      ((IntermediateField.adjoin C G).val ⁻¹' G) = ⊤ := by
    apply le_antisymm le_top
    intro y _
    have h1 : (y : E) ∈ (IntermediateField.adjoin C
        ((IntermediateField.adjoin C G).val ⁻¹' G)).map (IntermediateField.adjoin C G).val := by
      rw [IntermediateField.adjoin_map]
      have h2 : (IntermediateField.adjoin C G).val '' ((IntermediateField.adjoin C G).val ⁻¹' G)
          = G := Set.image_preimage_eq_of_subset (by
            intro g hg; exact ⟨⟨g, IntermediateField.subset_adjoin C G hg⟩, rfl⟩)
      rw [h2]
      exact y.2
    obtain ⟨z, hz, hzy⟩ := h1
    have h3 : z = y := Subtype.ext hzy
    rw [← h3]
    exact hz
  rw [← hT]
  exact IntermediateField.fg_adjoin_of_finite (hG.preimage (fun a _ b _ h => Subtype.ext h))

theorem haveICharZero_10 (lamInProof_83 : UnlikelyIntersections.S.IsAlgClosedCharZeroCondition_17) (lamInProof_79 : UnlikelyIntersections.S.MvPolynomialAevalCondition_26) : UnlikelyIntersections.S.IsAlgClosedCharZeroCondition_20 := by
  intro C F _ _ _ _ _ D hkerImpl ι _ _ t P Q R hDt hQR isDedekindDomainHeightOneSpectrum_8
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap C F).injective
  have hroots : ∀ i, ∃ e0 e1 : AlgebraicClosure F,
      e0 ^ 3 - 3 * algebraMap F (AlgebraicClosure F) (Q i) * e0 +
        2 * algebraMap F (AlgebraicClosure F) (R i) = 0 ∧
      e1 ^ 3 - 3 * algebraMap F (AlgebraicClosure F) (Q i) * e1 +
        2 * algebraMap F (AlgebraicClosure F) (R i) = 0 ∧
      (-e0 - e1) ^ 3 - 3 * algebraMap F (AlgebraicClosure F) (Q i) * (-e0 - e1) +
        2 * algebraMap F (AlgebraicClosure F) (R i) = 0 ∧
      e0 ≠ e1 ∧ e0 ≠ -e0 - e1 ∧ e1 ≠ -e0 - e1 := fun i =>
    powIdentity_826 _ _ (fun h => hQR i ((algebraMap F (AlgebraicClosure F)).injective
      (by simpa only [map_pow] using h)))
  choose e0 e1 he using hroots
  let E : IntermediateField F (AlgebraicClosure F) :=
    IntermediateField.adjoin F (Set.range e0 ∪ Set.range e1)
  haveI : FiniteDimensional F E :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap C E).injective
  obtain ⟨D', hERk_7, hStrictTransformEqBy⟩ := lamInProof_83 C F E D hkerImpl
  let φ : F →ₐ[C] E := IsScalarTower.toAlgHom C F E
  have hφ : ∀ f : F, φ f = algebraMap F E f := fun f => rfl
  let finrankEqLinearMap : ι → E := fun i => algebraMap F E (t i)
  let MulIdentityMvPolynomialCondition : ι → E := fun i => algebraMap F E (P i)
  let MvPolynomialIsAlgClosedCondition : ι → E := fun i => algebraMap F E (Q i)
  let RE : ι → E := fun i => algebraMap F E (R i)
  let pairIdentity : ι → E := fun i => ⟨e0 i, IntermediateField.subset_adjoin F _ (Or.inl ⟨i, rfl⟩)⟩
  let f1 : ι → E := fun i => ⟨e1 i, IntermediateField.subset_adjoin F _ (Or.inr ⟨i, rfl⟩)⟩
  let f2 : ι → E := fun i => -pairIdentity i - f1 i
  have hA : ∀ f : F, algebraMap E (AlgebraicClosure F) (algebraMap F E f) =
      algebraMap F (AlgebraicClosure F) f := fun f => (IsScalarTower.algebraMap_apply F E _ f).symm
  have rEqZero : ∀ i, algebraMap E (AlgebraicClosure F) (pairIdentity i) = e0 i := fun i => rfl
  have hf1 : ∀ i, algebraMap E (AlgebraicClosure F) (f1 i) = e1 i := fun i => rfl
  have hc0 : ∀ i, pairIdentity i ^ 3 - 3 * MvPolynomialIsAlgClosedCondition i * pairIdentity i + 2 * RE i = 0 := fun i => by
    apply (algebraMap E (AlgebraicClosure F)).injective
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, MvPolynomialIsAlgClosedCondition, RE, hA, rEqZero]
    exact (he i).1
  have hc1 : ∀ i, f1 i ^ 3 - 3 * MvPolynomialIsAlgClosedCondition i * f1 i + 2 * RE i = 0 := fun i => by
    apply (algebraMap E (AlgebraicClosure F)).injective
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, MvPolynomialIsAlgClosedCondition, RE, hA, hf1]
    exact (he i).2.1
  have hc2Impl : ∀ i, f2 i ^ 3 - 3 * MvPolynomialIsAlgClosedCondition i * f2 i + 2 * RE i = 0 := fun i => by
    apply (algebraMap E (AlgebraicClosure F)).injective
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, map_neg, MvPolynomialIsAlgClosedCondition, RE, hA,
      rEqZero, hf1, f2]
    exact (he i).2.2.1
  have symbolInProof_5 : ∀ i, pairIdentity i ≠ f1 i := fun i h => (he i).2.2.2.1 (by
    have h2 := congrArg (algebraMap E (AlgebraicClosure F)) h
    rwa [rEqZero, hf1] at h2)
  have hPairIdentityDistinct : ∀ i, pairIdentity i ≠ f2 i := fun i h => (he i).2.2.2.2.1 (by
    have h2 := congrArg (algebraMap E (AlgebraicClosure F)) h
    simp only [f2, map_sub, map_neg, rEqZero, hf1] at h2
    exact h2)
  have hPowEqDivLeDivOfNonnegLeft : ∀ i, f1 i ≠ f2 i := fun i h => (he i).2.2.2.2.2 (by
    have h2 := congrArg (algebraMap E (AlgebraicClosure F)) h
    simp only [f2, map_sub, map_neg, rEqZero, hf1] at h2
    exact h2)
  have hPowDistinct_12 : ∀ i, MvPolynomialIsAlgClosedCondition i ^ 3 ≠ RE i ^ 2 := fun i h =>
    hQR i ((algebraMap F E).injective (by simpa only [map_pow] using h))
  have hPowIdentity_324 : ∀ i, D' (MulIdentityMvPolynomialCondition i) = D' (finrankEqLinearMap i) * (MulIdentityMvPolynomialCondition i ^ 2 - MvPolynomialIsAlgClosedCondition i) ∧
      D' (MvPolynomialIsAlgClosedCondition i) = D' (finrankEqLinearMap i) * (4 * (MulIdentityMvPolynomialCondition i * MvPolynomialIsAlgClosedCondition i - RE i)) ∧
      D' (RE i) = D' (finrankEqLinearMap i) * (6 * (MulIdentityMvPolynomialCondition i * RE i - MvPolynomialIsAlgClosedCondition i ^ 2)) := by
    intro i
    simp only [MulIdentityMvPolynomialCondition, MvPolynomialIsAlgClosedCondition, RE, finrankEqLinearMap, hERk_7, (isDedekindDomainHeightOneSpectrum_8 i).1, (isDedekindDomainHeightOneSpectrum_8 i).2.1, (isDedekindDomainHeightOneSpectrum_8 i).2.2, map_mul, map_sub,
      map_pow, map_ofNat]
    exact ⟨trivial, trivial, trivial⟩
  have hAlgebraMapDistinct_19 : ∀ i, D' (finrankEqLinearMap i) ≠ 0 := fun i h => hDt i ((algebraMap F E).injective (by
    rw [map_zero, ← hERk_7]; exact h))
  let s : ι → E := fun i => stdInProof (pairIdentity i) (f1 i)
  let l : ι → E := fun i => stdInProof_4 (pairIdentity i) (f1 i) (f2 i)
  let r : ι → E := fun i => stdInProof_2 (MulIdentityMvPolynomialCondition i) (pairIdentity i) (f1 i) (f2 i)
  have hb := fun i => subNeZero_8 C E D' (finrankEqLinearMap i) (MulIdentityMvPolynomialCondition i) (MvPolynomialIsAlgClosedCondition i) (RE i) (pairIdentity i) (f1 i) (f2 i) (hPowDistinct_12 i)
    (hPowIdentity_324 i).1 (hPowIdentity_324 i).2.1 (hPowIdentity_324 i).2.2 (hc0 i) (hc1 i) (hc2Impl i) (symbolInProof_5 i) (hPairIdentityDistinct i) (hPowEqDivLeDivOfNonnegLeft i)

  let G : Set E := Set.range finrankEqLinearMap ∪ Set.range l ∪ Set.range s ∪ Set.range r
  let K : IntermediateField C E := IntermediateField.adjoin C G
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap C K).injective
  have hERk_5 : ∀ i, finrankEqLinearMap i ∈ K := fun i =>
    IntermediateField.subset_adjoin C G (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))
  have hERk_2 : ∀ i, l i ∈ K := fun i =>
    IntermediateField.subset_adjoin C G (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
  have eventuallyAllMemMem : ∀ i, s i ∈ K := fun i =>
    IntermediateField.subset_adjoin C G (Or.inl (Or.inr ⟨i, rfl⟩))
  have hIntermediateFieldIdentity_25 : ∀ i, r i ∈ K := fun i => IntermediateField.subset_adjoin C G (Or.inr ⟨i, rfl⟩)
  let arithmeticSchemeSetting : ι → K := fun i => ⟨finrankEqLinearMap i, hERk_5 i⟩
  let hXIdentity_3 : ι → K := fun i => ⟨l i, hERk_2 i⟩
  let submoduleMatrix_6 : ι → K := fun i => ⟨s i, eventuallyAllMemMem i⟩
  let hGt_21 : ι → K := fun i => ⟨r i, hIntermediateFieldIdentity_25 i⟩
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have h2InProof_3 := lamDual C E D' hStrictTransformEqBy K ⟨finrankEqLinearMap i0, hERk_5 i0, hAlgebraMapDistinct_19 i0⟩
  have hIsAlgebraicIdentity_18 : ∀ y : E, D' y ≠ 0 → ¬ IsAlgebraic C y := fun y hy halg => by
    obtain ⟨c, rfl⟩ := algebraMapEqX_10 y halg
    exact hy (D'.map_algebraMap c)
  have hDl : ∀ i, D' (l i) ≠ 0 := fun i h => hAlgebraMapDistinct_19 i (by rw [(hb i).2.2.2.1, h, mul_zero])
  have hERk_4 : ∀ i, ((IsogenyEstimates.a (hXIdentity_3 i) : K) : E) = IsogenyEstimates.a (l i) := fun i => mapDivMapMulEq_3 K (hXIdentity_3 i)
  have hxE : ∀ i, φ (jInvariant Q R i) = symInProof (l i) := fun i => by
    rw [hφ]
    simp only [jInvariant, map_div₀, map_mul, map_sub, map_pow, map_ofNat]
    exact (hb i).2.2.2.2.2.2
  refine ⟨K, inferInstance, inferInstance, inferInstance, arithmeticSchemeSetting, hXIdentity_3, submoduleMatrix_6, hGt_21,
    Set.range (fun lam : E →ₗ[K] K => derivationInProof_50 D' K lam), ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i h
      exact (hb i).1 (congrArg Subtype.val h)
    · intro i h
      exact (hb i).2.1 (congrArg Subtype.val h)
    · intro i h
      exact (hb i).2.2.1 (congrArg Subtype.val h)
    · intro i halg
      exact hIsAlgebraicIdentity_18 (finrankEqLinearMap i) (hAlgebraMapDistinct_19 i) (halg.algHom K.val)
    · intro i halg
      exact hIsAlgebraicIdentity_18 (l i) (hDl i) (halg.algHom K.val)
    · exact intermediateFieldAdjoin_45 G ((((Set.finite_range finrankEqLinearMap).union (Set.finite_range l)).union
        (Set.finite_range s)).union (Set.finite_range r))
    · rintro _ ⟨lam, rfl⟩ i
      refine ⟨?_, ?_, ?_⟩
      · have e1 : D' (finrankEqLinearMap i) = ((IsogenyEstimates.a (hXIdentity_3 i) * submoduleMatrix_6 i : K) : E) * D' (l i) := by
          push_cast [hERk_4]
          exact (hb i).2.2.2.1
        calc derivationInProof_50 D' K lam (arithmeticSchemeSetting i) = lam (D' (finrankEqLinearMap i)) := rfl
          _ = lam (((IsogenyEstimates.a (hXIdentity_3 i) * submoduleMatrix_6 i : K) : E) * D' (l i)) := by rw [e1]
          _ = IsogenyEstimates.a (hXIdentity_3 i) * submoduleMatrix_6 i * derivationInProof_50 D' K lam (hXIdentity_3 i) := lamIdentity_84 K lam _ _
      · have e1 : D' (s i) = ((-2 * IsogenyEstimates.a (hXIdentity_3 i) * hGt_21 i * submoduleMatrix_6 i : K) : E) * D' (l i) := by
          push_cast [hERk_4]
          exact (hb i).2.2.2.2.1
        calc derivationInProof_50 D' K lam (submoduleMatrix_6 i) = lam (D' (s i)) := rfl
          _ = lam (((-2 * IsogenyEstimates.a (hXIdentity_3 i) * hGt_21 i * submoduleMatrix_6 i : K) : E) * D' (l i)) := by rw [e1]
          _ = -2 * IsogenyEstimates.a (hXIdentity_3 i) * hGt_21 i * submoduleMatrix_6 i * derivationInProof_50 D' K lam (hXIdentity_3 i) := lamIdentity_84 K lam _ _
      · have e1 : D' (r i) = ((-(1 / 2 + IsogenyEstimates.a (hXIdentity_3 i) * hGt_21 i ^ 2) : K) : E) * D' (l i) := by
          push_cast [hERk_4]
          exact (hb i).2.2.2.2.2.1
        calc derivationInProof_50 D' K lam (hGt_21 i) = lam (D' (r i)) := rfl
          _ = lam (((-(1 / 2 + IsogenyEstimates.a (hXIdentity_3 i) * hGt_21 i ^ 2) : K) : E) * D' (l i)) := by rw [e1]
          _ = -(1 / 2 + IsogenyEstimates.a (hXIdentity_3 i) * hGt_21 i ^ 2) * derivationInProof_50 D' K lam (hXIdentity_3 i) := lamIdentity_84 K lam _ _
    · obtain ⟨lam, hlam⟩ := h2InProof_3.1
      exact ⟨_, ⟨lam, rfl⟩, hlam⟩
    · intro f hf
      exact h2InProof_3.2 f (fun lam => hf _ ⟨lam, rfl⟩)
  · have hAppendIdentity_5 := rangeIsAlgebraic C E ι finrankEqLinearMap l s r (fun i => φ (jInvariant Q R i)) (fun i => (hb i).2.1)
      (fun i => (hb i).2.2.1) hxE
    have h1 : setTrdeg C (Set.univ : Set K) = setTrdeg C (K : Set E) := by
      rw [← finrankIdentity_11 lamInProof_79 K.val Set.univ, Set.image_univ]
      congr 1
      ext y
      simp
    have h2 : setTrdeg C (K : Set E) ≤ setTrdeg C G :=
      unfoldAlgebraicIndependentLe _ _ (fun y hy => isAlgebraicAdjoin_11 G y hy)
    have h3 : Set.range finrankEqLinearMap = φ '' Set.range t := by rw [← Set.range_comp]; rfl
    have h4 : Set.range (fun i => φ (jInvariant Q R i)) = φ '' Set.range (jInvariant Q R) := by
      rw [← Set.range_comp]; rfl
    rw [h1]
    calc setTrdeg C (K : Set E) ≤ setTrdeg C G := h2
      _ ≤ setTrdeg C (Set.range finrankEqLinearMap) + setTrdeg C (Set.range (fun i => φ (jInvariant Q R i))) +
          2 * (Fintype.card ι : ℕ∞) := hAppendIdentity_5
      _ = _ := by rw [h3, h4, finrankIdentity_11 lamInProof_79, finrankIdentity_11 lamInProof_79]
  · intro i k
    calc setTrdeg C ({arithmeticSchemeSetting i, arithmeticSchemeSetting k} : Set K) = setTrdeg C (K.val '' {arithmeticSchemeSetting i, arithmeticSchemeSetting k}) := (finrankIdentity_11 lamInProof_79 K.val _).symm
      _ = setTrdeg C (φ '' {t i, t k}) := by rw [Set.image_pair, Set.image_pair]; rfl
      _ = setTrdeg C ({t i, t k} : Set F) := finrankIdentity_11 lamInProof_79 φ _
  · intro i k
    calc setTrdeg C ({jInvariant Q R i, jInvariant Q R k} : Set F)
        = setTrdeg C (φ '' {jInvariant Q R i, jInvariant Q R k}) := (finrankIdentity_11 lamInProof_79 φ _).symm
      _ = setTrdeg C ({symInProof (l i), symInProof (l k)} : Set E) := by rw [Set.image_pair, hxE, hxE]
      _ ≤ setTrdeg C ({l i, l k} : Set E) := by
          apply unfoldAlgebraicIndependentLe
          intro a ha
          apply isAlgebraicAdjoin_11
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
          rcases ha with rfl | rfl
          · exact kMembership_22 _ _ (IntermediateField.subset_adjoin C _ (Set.mem_insert _ _))
          · exact kMembership_22 _ _ (IntermediateField.subset_adjoin C _
              (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      _ = setTrdeg C (K.val '' {hXIdentity_3 i, hXIdentity_3 k}) := by rw [Set.image_pair]; rfl
      _ = setTrdeg C ({hXIdentity_3 i, hXIdentity_3 k} : Set K) := finrankIdentity_11 lamInProof_79 K.val _

end

end UnlikelyIntersections.S.NeOfBeqFalseERkUnionLeERkAddERkTheory
