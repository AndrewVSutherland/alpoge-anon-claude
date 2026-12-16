module
public import P.DiophantineApplications.CurveDerivativeSizes.ArithmeticConditionCondition
public import P.DiophantineApplications.CurveFunctionFields.HprimResultant

@[expose] public section

noncomputable section
namespace Arithmetic.CurveFunctionFields
open Polynomial IntermediateField Corollaries.Curves Arithmetic.V

namespace ArithmeticCondition_424

section Val
variable {K F : Type} [Field K] [Field F] (z : PointImpl K F)

theorem valInProof {g : K} (h : g ∈ z.A) : z.val g = z.φ ⟨g, h⟩ := by
  simp only [PointImpl.val, h, ↓reduceDIte]

theorem valueEqZero_2 : z.val 0 = 0 := by
  rw [valInProof z (zero_mem _)]
  exact map_zero z.φ

theorem valuationEqOne : z.val 1 = 1 := by
  rw [valInProof z (one_mem _)]
  exact map_one z.φ

theorem padicValNatIdentity (n : ℕ) : z.val (n : K) = n := by
  rw [valInProof z (natCast_mem _ n)]
  exact map_natCast z.φ n

theorem addNePadicValRat {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  rw [valInProof z (add_mem ha hb), valInProof z ha, valInProof z hb]
  exact map_add z.φ ⟨a, ha⟩ ⟨b, hb⟩

theorem algebraMapInProof_2 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [valInProof z (mul_mem ha hb), valInProof z ha, valInProof z hb]
  exact map_mul z.φ ⟨a, ha⟩ ⟨b, hb⟩

theorem valuationEqUnder {a : K} (ha : a ∈ z.A) (n : ℕ) : z.val (a ^ n) = z.val a ^ n := by
  rw [valInProof z (pow_mem ha n), valInProof z ha]
  exact map_pow z.φ ⟨a, ha⟩ n

theorem valuationNeZero {g : K} (hg : g ∈ z.A) (hi : g⁻¹ ∈ z.A) (h0 : g ≠ 0) : z.val g ≠ 0 := by
  intro h
  have := algebraMapInProof_2 z hg hi
  rw [mul_inv_cancel₀ h0, valuationEqOne, h, zero_mul] at this
  exact one_ne_zero this

theorem evalBoundInProof_2 {S : Subsemiring K} {x : K} (hx : x ∈ S) (p : K[X]) (hp : ∀ i, p.coeff i ∈ S) : p.eval x ∈ S := by
  rw [eval_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (hp i) (pow_mem hx i)

end Val

section NumberFieldFinrankCondition_16
variable {k K F : Type} [Field k] [Field K] [Algebra k K] [Field F] (D : Derivation k K K)
  (D' : Derivation ℤ F F) (z : PointImpl K F) (s : F)

def polynomialMvPolynomial_2 (g : K) : F := D' (z.val g) - z.val (D g) * s

def subsemiringInProof : Subsemiring K where
  carrier := {g | g ∈ z.A ∧ D g ∈ z.A}
  zero_mem' := ⟨zero_mem _, by rw [map_zero]; exact zero_mem _⟩
  one_mem' := ⟨one_mem _, by rw [Derivation.map_one_eq_zero]; exact zero_mem _⟩
  add_mem' := fun ha hb => ⟨add_mem ha.1 hb.1, by rw [map_add]; exact add_mem ha.2 hb.2⟩
  mul_mem' := fun ha hb => ⟨mul_mem ha.1 hb.1, by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem ha.1 hb.2) (mul_mem hb.1 ha.2)⟩

variable {D D' z s}

theorem mulBoundInProof_66 : polynomialMvPolynomial_2 D D' z s 0 = 0 := by
  simp only [polynomialMvPolynomial_2, map_zero, valueEqZero_2, zero_mul, sub_zero]

theorem parMatrixIdentityEq : polynomialMvPolynomial_2 D D' z s 1 = 0 := by
  simp only [polynomialMvPolynomial_2, Derivation.map_one_eq_zero, valuationEqOne, valueEqZero_2, zero_mul, sub_zero]

theorem addIdentity_232 {a b : K} (ha : a ∈ subsemiringInProof D z) (hb : b ∈ subsemiringInProof D z) :
    polynomialMvPolynomial_2 D D' z s (a + b) = polynomialMvPolynomial_2 D D' z s a + polynomialMvPolynomial_2 D D' z s b := by
  simp only [polynomialMvPolynomial_2]
  rw [addNePadicValRat z ha.1 hb.1, map_add, map_add, addNePadicValRat z ha.2 hb.2]
  ring

theorem valuationLtOne_35 {a b : K} (ha : a ∈ subsemiringInProof D z) (hb : b ∈ subsemiringInProof D z) :
    polynomialMvPolynomial_2 D D' z s (a * b) = z.val a * polynomialMvPolynomial_2 D D' z s b + z.val b * polynomialMvPolynomial_2 D D' z s a := by
  simp only [polynomialMvPolynomial_2]
  rw [algebraMapInProof_2 z ha.1 hb.1]
  simp only [Derivation.leibniz, smul_eq_mul]
  rw [addNePadicValRat z (mul_mem ha.1 hb.2) (mul_mem hb.1 ha.2), algebraMapInProof_2 z ha.1 hb.2, algebraMapInProof_2 z hb.1 ha.2]
  ring

variable (D D' z s) in
def flat : Subsemiring K where
  carrier := {g | g ∈ subsemiringInProof D z ∧ polynomialMvPolynomial_2 D D' z s g = 0}
  zero_mem' := ⟨zero_mem _, mulBoundInProof_66⟩
  one_mem' := ⟨one_mem _, parMatrixIdentityEq⟩
  add_mem' := fun ha hb => ⟨add_mem ha.1 hb.1, by rw [addIdentity_232 ha.1 hb.1, ha.2, hb.2, add_zero]⟩
  mul_mem' := fun ha hb => ⟨mul_mem ha.1 hb.1, by
    rw [valuationLtOne_35 ha.1 hb.1, ha.2, hb.2, mul_zero, mul_zero, add_zero]⟩

theorem valuationLtOne_82 {y : K} (hy : y ∈ subsemiringInProof D z) (n : ℕ) :
    polynomialMvPolynomial_2 D D' z s (y ^ (n + 1)) = (n + 1) * z.val y ^ n * polynomialMvPolynomial_2 D D' z s y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, valuationLtOne_35 (pow_mem hy _) hy, ih, valuationEqUnder z hy.1]
    push_cast
    ring

theorem evalEqDerivative_10 {y : K} (hy : y ∈ subsemiringInProof D z) (p : K[X]) (hp : ∀ i, p.coeff i ∈ flat D D' z s) :
    p.eval y ∈ subsemiringInProof D z ∧ (derivative p).eval y ∈ z.A ∧
      polynomialMvPolynomial_2 D D' z s (p.eval y) = z.val ((derivative p).eval y) * polynomialMvPolynomial_2 D D' z s y := by
  rw [p.as_sum_support_C_mul_X_pow]
  refine Finset.sum_induction _ (fun q : K[X] => q.eval y ∈ subsemiringInProof D z ∧ (derivative q).eval y ∈ z.A ∧
      polynomialMvPolynomial_2 D D' z s (q.eval y) = z.val ((derivative q).eval y) * polynomialMvPolynomial_2 D D' z s y) ?_ ?_ ?_
  · rintro q r ⟨hq, hq', hNatDegreeStrictBound⟩ ⟨hr, hr', hrd⟩
    simp only [eval_add, derivative_add]
    refine ⟨add_mem hq hr, add_mem hq' hr', ?_⟩
    rw [addIdentity_232 hq hr, hNatDegreeStrictBound, hrd, addNePadicValRat z hq' hr', add_mul]
  · refine ⟨by rw [eval_zero]; exact zero_mem _, by rw [derivative_zero, eval_zero]; exact zero_mem _, ?_⟩
    rw [eval_zero, derivative_zero, eval_zero, mulBoundInProof_66, valueEqZero_2, zero_mul]
  · intro i _
    have ha := hp i
    simp only [eval_mul, eval_C, eval_pow, eval_X, derivative_C_mul_X_pow]
    refine ⟨mul_mem ha.1 (pow_mem hy i), mul_mem (mul_mem ha.1.1 (natCast_mem _ i)) (pow_mem hy.1 _), ?_⟩
    rw [valuationLtOne_35 ha.1 (pow_mem hy i), ha.2, mul_zero, add_zero]
    cases i with
    | zero => simp [parMatrixIdentityEq, valueEqZero_2]
    | succ m =>
      rw [valuationLtOne_82 hy m, algebraMapInProof_2 z (mul_mem ha.1.1 (natCast_mem _ _)) (pow_mem hy.1 _),
        algebraMapInProof_2 z ha.1.1 (natCast_mem _ _), padicValNatIdentity, valuationEqUnder z hy.1, Nat.add_sub_cancel]
      push_cast
      ring

end NumberFieldFinrankCondition_16

section Model
variable {k K : Type} [Field k] [Field K] [Algebra k K]

def derivationInProof_2 (t y : K) : k[X][X] →+* K := eval₂RingHom (aeval t).toRingHom y

theorem algebraMapEqAeval_4 (t y : K) (P : k[X][X]) : derivationInProof_2 t y P = (P.map (aeval t).toRingHom).eval y := by
  rw [eval_map]
  rfl

theorem derivationNeZero_4 [CharZero k] {G : k[X][X]} {t y : K} (hM : Corollaries.Curves.IsModel G t y) :
    derivationInProof_2 t y (derivative G) ≠ 0 := by
  have key : ∀ P : k[X][X], aeval y (P.map (aeval (AdjoinSimple.gen k t)).toRingHom) = derivationInProof_2 t y P := by
    intro P
    rw [aeval_def, eval₂_map]
    exact congrArg (fun f => P.eval₂ f y) (RingHom.ext fun p => CharZeroCorollariesCondition_3.algebraMapEqAeval_5 t p)
  have h := (CharZeroCorollariesCondition_3.aevalAdjoinSimple_4 hM).aeval_derivative_ne_zero (x := y) (by rw [key]; exact hM.root)
  rwa [derivative_map, key] at h

def intermediateFieldInProof_23 (t y : K) : IntermediateField k K where
  carrier := {g | ∃ P Q : k[X][X], derivationInProof_2 t y Q ≠ 0 ∧ g = derivationInProof_2 t y P / derivationInProof_2 t y Q}
  mul_mem' := by
    rintro _ _ ⟨P, Q, hQ, rfl⟩ ⟨P', Q', hQ', rfl⟩
    exact ⟨P * P', Q * Q', by rw [map_mul]; exact mul_ne_zero hQ hQ', by rw [map_mul, map_mul, div_mul_div_comm]⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨P, Q, hQ, rfl⟩ ⟨P', Q', hQ', rfl⟩
    refine ⟨P * Q' + Q * P', Q * Q', by rw [map_mul]; exact mul_ne_zero hQ hQ', ?_⟩
    rw [div_add_div _ _ hQ hQ', map_add, map_mul, map_mul, map_mul]
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  algebraMap_mem' c := ⟨C (C c), 1, by simp, by simp [derivationInProof_2]⟩
  inv_mem' := by
    rintro _ ⟨P, Q, hQ, rfl⟩
    by_cases hP : derivationInProof_2 t y P = 0
    · exact ⟨0, 1, by simp, by simp [hP]⟩
    · exact ⟨Q, P, hP, inv_div _ _⟩

theorem evalDistinct_4 {G : k[X][X]} {t y : K} (hM : Corollaries.Curves.IsModel G t y) (g : K) :
    ∃ P Q : k[X][X], derivationInProof_2 t y Q ≠ 0 ∧ g = derivationInProof_2 t y P / derivationInProof_2 t y Q := by
  have hle : k⟮t, y⟯ ≤ intermediateFieldInProof_23 t y := by
    rw [adjoin_le_iff]
    rintro x (rfl | rfl)
    · exact ⟨C X, 1, by simp, by simp [derivationInProof_2]⟩
    · exact ⟨X, 1, by simp, by simp [derivationInProof_2]⟩
  have hg : g ∈ k⟮t, y⟯ := by
    rw [hM.adjoin_eq]
    trivial
  exact hle hg

open Classical in
def biUnionSupport (P : k[X][X]) : Finset k := P.support.biUnion fun i => (P.coeff i).coeffs

open Classical in
theorem coeffMembership_20 (P : k[X][X]) (i j : ℕ) (h : (P.coeff i).coeff j ≠ 0) :
    (P.coeff i).coeff j ∈ biUnionSupport P := by
  refine Finset.mem_biUnion.mpr ⟨i, ?_, coeff_mem_coeffs h⟩
  rw [mem_support_iff]
  rintro h0
  rw [h0, coeff_zero] at h
  exact h rfl

end Model

end ArithmeticCondition_424

open ArithmeticCondition_424 in
theorem evalDistinctDerivation : ArithmeticCondition_424 := by
  intro hP k K _ _ _ _ G t y D hM Γ
  classical
  choose P Q hQ hPQ using evalDistinct_4 hM
  obtain ⟨Γ', hLe_67⟩ : ∃ Γ' : Finset K, Γ' = ({t, y, D y, (derivationInProof_2 t y (derivative G))⁻¹} : Finset K) ∪ Γ ∪
      Γ.image (fun g => (derivationInProof_2 t y (Q g))⁻¹) ∪ Γ.image (fun g => D (derivationInProof_2 t y (Q g))⁻¹) := ⟨_, rfl⟩
  obtain ⟨finiteSet_4, hQuotientEqCircleMap⟩ : ∃ finiteSet_4 : Finset k, finiteSet_4 = biUnionSupport G ∪ Γ.biUnion (fun g => biUnionSupport (P g) ∪ biUnionSupport (Q g)) :=
    ⟨_, rfl⟩
  obtain ⟨Γ₀, B, hsub, hB, hBc, hstepImpl⟩ := hP k K G t y hM Γ' finiteSet_4
  refine ⟨Γ₀, B, hB, hBc, fun F _ z₀ hz₀ t' y' hG hBt => ?_⟩
  obtain ⟨z, hz, hoverImpl, ht, hy⟩ := hstepImpl F z₀ hz₀ t' y' hG hBt
  have hA : ∀ x ∈ Γ', x ∈ z.A := hz.1
  have hOneBound_24 : ∀ x ∈ ({t, y, D y, (derivationInProof_2 t y (derivative G))⁻¹} : Finset K), x ∈ z.A := fun x hx =>
    hA x (by rw [hLe_67]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx)))
  have hCardEqCardLeCard : ∀ g ∈ Γ, g ∈ z.A := fun g hg =>
    hA g (by rw [hLe_67]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hg)))
  refine ⟨z, ⟨hCardEqCardLeCard, hz.2⟩, hoverImpl, ht, hy, fun D' hDt hD' g hg => ?_⟩
  have hconst : ∀ c ∈ finiteSet_4, algebraMap k K c ∈ flat D D' z (D' t') := by
    intro c hc
    obtain ⟨hCNotMemAdjoin, hcvImpl⟩ := hoverImpl c (hz₀.1 c (hsub hc))
    refine ⟨⟨hCNotMemAdjoin, by rw [Derivation.map_algebraMap]; exact zero_mem _⟩, ?_⟩
    simp only [polynomialMvPolynomial_2, Derivation.map_algebraMap, valueEqZero_2, zero_mul, sub_zero, hcvImpl, hD']
  have hcoeff : ∀ R : k[X][X], biUnionSupport R ⊆ finiteSet_4 → ∀ i j,
      algebraMap k K ((R.coeff i).coeff j) ∈ flat D D' z (D' t') := by
    intro R hR i j
    by_cases h0 : (R.coeff i).coeff j = 0
    · rw [h0, map_zero]
      exact zero_mem _
    · exact hconst _ (hR (coeffMembership_20 R i j h0))
  have htf : t ∈ flat D D' z (D' t') := by
    refine ⟨⟨hOneBound_24 t (by simp), by rw [hDt]; exact one_mem _⟩, ?_⟩
    simp only [polynomialMvPolynomial_2, hDt, valuationEqOne, one_mul, ht, sub_self]
  have hcf : ∀ R : k[X][X], biUnionSupport R ⊆ finiteSet_4 → ∀ i, aeval t (R.coeff i) ∈ flat D D' z (D' t') := by
    intro R hR i
    rw [aeval_def, ← eval_map]
    exact evalBoundInProof_2 htf _ fun j => by rw [coeff_map]; exact hcoeff R hR i j
  have hCoeffMemSubring : biUnionSupport G ⊆ finiteSet_4 := by
    rw [hQuotientEqCircleMap]
    exact Finset.subset_union_left
  have hyw : y ∈ subsemiringInProof D z := ⟨hOneBound_24 y (by simp), hOneBound_24 (D y) (by simp)⟩
  obtain ⟨-, differentiableAtInProof_33, hdefImpl⟩ := evalEqDerivative_10 hyw (G.map (aeval t).toRingHom)
    (fun i => by rw [coeff_map]; exact hcf G hCoeffMemSubring i)
  rw [derivative_map, ← algebraMapEqAeval_4] at differentiableAtInProof_33 hdefImpl
  rw [← algebraMapEqAeval_4, show derivationInProof_2 t y G = 0 from hM.root, mulBoundInProof_66] at hdefImpl
  have hNeInProof := valuationNeZero z differentiableAtInProof_33 (hOneBound_24 _ (by simp)) (derivationNeZero_4 hM)
  have hyf : y ∈ flat D D' z (D' t') := ⟨hyw, (mul_eq_zero.mp hdefImpl.symm).resolve_left hNeInProof⟩
  have hvalImpl : ∀ R : k[X][X], biUnionSupport R ⊆ finiteSet_4 → derivationInProof_2 t y R ∈ flat D D' z (D' t') := by
    intro R hR
    rw [algebraMapEqAeval_4]
    exact evalBoundInProof_2 hyf _ fun i => by rw [coeff_map]; exact hcf R hR i
  have hPc : biUnionSupport (P g) ⊆ finiteSet_4 := fun c hc => by
    rw [hQuotientEqCircleMap]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨g, hg, Finset.mem_union_left _ hc⟩)
  have hQc : biUnionSupport (Q g) ⊆ finiteSet_4 := fun c hc => by
    rw [hQuotientEqCircleMap]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨g, hg, Finset.mem_union_right _ hc⟩)
  have hQf := hvalImpl _ hQc
  have hinv : (derivationInProof_2 t y (Q g))⁻¹ ∈ subsemiringInProof D z := by
    refine ⟨hA _ ?_, hA _ ?_⟩ <;> rw [hLe_67]
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg)
  have hDenIdentity_4 := valuationLtOne_35 (D' := D') (s := D' t') hQf.1 hinv
  rw [mul_inv_cancel₀ (hQ g), parMatrixIdentityEq, hQf.2, mul_zero, add_zero] at hDenIdentity_4
  have toAddEquivInProof_2 : (derivationInProof_2 t y (Q g))⁻¹ ∈ flat D D' z (D' t') :=
    ⟨hinv, (mul_eq_zero.mp hDenIdentity_4.symm).resolve_left (valuationNeZero z hQf.1.1 hinv.1 (hQ g))⟩
  have hgf : g ∈ flat D D' z (D' t') := by
    rw [hPQ g, div_eq_mul_inv]
    exact mul_mem (hvalImpl _ hPc) toAddEquivInProof_2
  exact sub_eq_zero.mp hgf.2

end Arithmetic.CurveFunctionFields
