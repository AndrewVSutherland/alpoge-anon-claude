module
public import P.VarietiesOverNumberFields.LogWronskianCovers.Model

@[expose] public section

noncomputable section
namespace Arithmetic.V.PairForm.PosMatrixSubData
open AbcStatement MvPolynomial

section Value
variable {K F : Type} [Field K] [Field F] (z : PointImpl K F)

theorem aevalEqC {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := dif_pos h

theorem valueEqZero_2 : z.val 0 = 0 := by rw [aevalEqC z (zero_mem _)]; exact map_zero z.φ

theorem valuationEqOne : z.val 1 = 1 := by rw [aevalEqC z (one_mem _)]; exact map_one z.φ

theorem addNePadicValRat {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  rw [aevalEqC z ha, aevalEqC z hb, aevalEqC z (add_mem ha hb), ← map_add]; rfl

theorem algebraMapInProof_2 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [aevalEqC z ha, aevalEqC z hb, aevalEqC z (mul_mem ha hb), ← map_mul]; rfl

theorem valuationEqUnder {a : K} (ha : a ∈ z.A) (n : ℕ) : z.val (a ^ n) = z.val a ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, valuationEqOne]
  | succ n ih => rw [pow_succ, pow_succ, algebraMapInProof_2 z (pow_mem ha n) ha, ih]

theorem padicValNatIdentity (n : ℕ) : z.val (n : K) = n := by
  induction n with
  | zero => rw [Nat.cast_zero, Nat.cast_zero, valueEqZero_2]
  | succ n ih => rw [Nat.cast_succ, Nat.cast_succ, addNePadicValRat z (natCast_mem _ n) (one_mem _), ih, valuationEqOne]

theorem algebraMapEqSum {ι : Type} (s : Finset ι) (g : ι → K) (h : ∀ i, g i ∈ z.A) :
    z.val (∑ i ∈ s, g i) = ∑ i ∈ s, z.val (g i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sum_empty, Finset.sum_empty, valueEqZero_2]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, addNePadicValRat z (h a) (sum_mem fun i _ => h i), ih]

theorem prodIdentity_4 {ι : Type} (s : Finset ι) (g : ι → K) (h : ∀ i, g i ∈ z.A) :
    z.val (∏ i ∈ s, g i) = ∏ i ∈ s, z.val (g i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.prod_empty, Finset.prod_empty, valuationEqOne]
  · intro a s ha ih
    rw [Finset.prod_insert ha, Finset.prod_insert ha, algebraMapInProof_2 z (h a) (prod_mem fun i _ => h i), ih]

theorem eqOrNeInvZeroEq {a : K} (ha : a ∈ z.A) (ha' : a⁻¹ ∈ z.A) (h0 : a ≠ 0) :
    z.val a⁻¹ = (z.val a)⁻¹ ∧ z.val a ≠ 0 := by
  have h : z.val a * z.val a⁻¹ = 1 := by rw [← algebraMapInProof_2 z ha ha', mul_inv_cancel₀ h0, valuationEqOne]
  exact ⟨(inv_eq_of_mul_eq_one_right h).symm, left_ne_zero_of_mul_eq_one h⟩

theorem mvPolynomialIdentity_3 {σ : Type} (ξ : σ → K) (hξ : ∀ i, ξ i ∈ z.A) (p : MvPolynomial σ ℤ) :
    aeval ξ p ∈ z.A ∧ z.val (aeval ξ p) = aeval (fun i => z.val (ξ i)) p := by
  let subsetAdjoinMemRangeSelf_2 : σ → z.A := fun i => ⟨ξ i, hξ i⟩
  have h1 : aeval ξ p = z.A.subtype (aeval subsetAdjoinMemRangeSelf_2 p) := by
    simp only [aeval_def]
    rw [eval₂_comp_left, RingHom.ext_int (z.A.subtype.comp (algebraMap ℤ z.A)) (algebraMap ℤ K)]
    rfl
  have hmem : aeval ξ p ∈ z.A := by rw [h1]; exact (aeval subsetAdjoinMemRangeSelf_2 p).2
  refine ⟨hmem, ?_⟩
  have h2 : (⟨aeval ξ p, hmem⟩ : z.A) = aeval subsetAdjoinMemRangeSelf_2 p := Subtype.ext h1
  have h3 : (⇑z.φ ∘ subsetAdjoinMemRangeSelf_2) = fun i => z.val (ξ i) := funext fun i => (aevalEqC z (hξ i)).symm
  rw [aevalEqC z hmem, h2]
  simp only [aeval_def]
  rw [eval₂_comp_left, RingHom.ext_int (z.φ.comp (algebraMap ℤ z.A)) (algebraMap ℤ F), h3]

end Value

section Cover
variable (P : Pair) {F : Type} [Field F] (z : PointImpl P.K F)

theorem specIdentityEqAeval_2 (hx : ∀ b, P.x b ∈ z.A) (hxi : ∀ b, (P.x b)⁻¹ ∈ z.A) (b : Fin (P.M + 1))
    (p : MvPolynomial (Fin (P.M + 1)) ℤ) :
    specIdentity_3 P b p ∈ z.A ∧ z.val (specIdentity_3 P b p) = aeval (fun i => z.val (P.x i) / z.val (P.x b)) p := by
  have hξ : ∀ i, P.x i / P.x b ∈ z.A := fun i => by rw [div_eq_mul_inv]; exact mul_mem (hx i) (hxi b)
  obtain ⟨h1, h2⟩ := mvPolynomialIdentity_3 z _ hξ p
  refine ⟨h1, ?_⟩
  have h3 : (fun i => z.val (P.x i / P.x b)) = fun i => z.val (P.x i) / z.val (P.x b) := by
    funext i
    rw [div_eq_mul_inv (P.x i), algebraMapInProof_2 z (hx i) (hxi b), (eqOrNeInvZeroEq z (hx b) (hxi b) (P.x_ne b)).1,
      div_eq_mul_inv (z.val (P.x i))]
  rw [specIdentity_3, h2, h3]

theorem chartEqAeval {m k N : ℕ} {f : Fin N → P.K} (C : UniformlyEncardCondition P m k f) (hx : ∀ b, P.x b ∈ z.A)
    (hxi : ∀ b, (P.x b)⁻¹ ∈ z.A) (b : Fin (P.M + 1)) :
    ∑ t with C.chartImpl t = b, aeval (fun i => z.val (P.x i) / z.val (P.x b)) (C.r t * C.s t) = (C.den : F) := by
  rw [← padicValNatIdentity z C.den, ← C.partition b,
    algebraMapEqSum z _ (fun t => specIdentity_3 P b (C.r t * C.s t)) fun t => (specIdentityEqAeval_2 P z hx hxi b _).1]
  exact Finset.sum_congr rfl fun t _ => ((specIdentityEqAeval_2 P z hx hxi b _).2).symm

theorem aevalIdentity_406 {m k N : ℕ} {f : Fin N → P.K} (C : UniformlyEncardCondition P m k f) (hx : ∀ b, P.x b ∈ z.A)
    (hxi : ∀ b, (P.x b)⁻¹ ∈ z.A) (hf : ∀ i, f i ∈ z.A) (hJImpl : ∀ t a l, P.matrixDet (C.u t a l) ∈ z.A)
    (t : Fin C.measurableSetLeVolume) (i : Fin N) :
    aeval (fun j => z.val (P.x j) / z.val (P.x (C.chartImpl t))) (C.s t) *
        (z.val (f i) / z.val (P.x (C.chartImpl t)) ^ k) =
      ∑ a, aeval (fun j => z.val (P.x j) / z.val (P.x (C.chartImpl t))) (C.c t i a) *
        ∏ l, z.val (P.matrixDet (C.u t a l)) := by
  have he : f i / P.x (C.chartImpl t) ^ k = f i * (P.x (C.chartImpl t))⁻¹ ^ k := by rw [inv_pow, div_eq_mul_inv]
  have hm : f i / P.x (C.chartImpl t) ^ k ∈ z.A := by rw [he]; exact mul_mem (hf i) (pow_mem (hxi _) k)
  have hL : z.val (specIdentity_3 P (C.chartImpl t) (C.s t) * (f i / P.x (C.chartImpl t) ^ k)) =
      aeval (fun j => z.val (P.x j) / z.val (P.x (C.chartImpl t))) (C.s t) *
        (z.val (f i) / z.val (P.x (C.chartImpl t)) ^ k) := by
    rw [algebraMapInProof_2 z (specIdentityEqAeval_2 P z hx hxi _ _).1 hm, (specIdentityEqAeval_2 P z hx hxi _ _).2, he,
      algebraMapInProof_2 z (hf i) (pow_mem (hxi _) k), valuationEqUnder z (hxi _), (eqOrNeInvZeroEq z (hx _) (hxi _) (P.x_ne _)).1,
      div_eq_mul_inv (z.val (f i)), inv_pow]
  have hR : z.val (∑ a, specIdentity_3 P (C.chartImpl t) (C.c t i a) * ∏ l, P.matrixDet (C.u t a l)) =
      ∑ a, aeval (fun j => z.val (P.x j) / z.val (P.x (C.chartImpl t))) (C.c t i a) *
        ∏ l, z.val (P.matrixDet (C.u t a l)) := by
    rw [algebraMapEqSum z _ (fun a => specIdentity_3 P (C.chartImpl t) (C.c t i a) * ∏ l, P.matrixDet (C.u t a l))
      fun a => mul_mem (specIdentityEqAeval_2 P z hx hxi _ _).1 (prod_mem fun l _ => hJImpl t a l)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [algebraMapInProof_2 z (specIdentityEqAeval_2 P z hx hxi _ _).1 (prod_mem fun l _ => hJImpl t a l), (specIdentityEqAeval_2 P z hx hxi _ _).2,
      prodIdentity_4 z _ _ fun l => hJImpl t a l]
  rw [← hL, ← hR, C.expand t i]

theorem mvPolynomialDistinct_14 {m k N : ℕ} {f : Fin N → P.K} (C : UniformlyEncardCondition P m k f) (hx : ∀ b, P.x b ∈ z.A)
    (hxi : ∀ b, (P.x b)⁻¹ ∈ z.A) (hu : ∀ t a l i, C.u t a l i ∈ z.A) (hui : ∀ t a l i, (C.u t a l i)⁻¹ ∈ z.A)
    (t : Fin C.measurableSetLeVolume) (a : Fin C.algebraMapIff) (l : Fin m) (i : Fin P.n) (j : Fin P.r) :
    z.val (C.u t a l i) ≠ 0 ∧ ∃ (n : ℕ) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ),
      aeval (fun j => z.val (P.x j) / z.val (P.x (C.chartImpl t))) (C.s t) *
          aeval (fun j => z.val (P.x j) / z.val (P.x (C.chartImpl t))) (P.g j) ^ n * z.val (C.u t a l i) =
        aeval (fun j => z.val (P.x j) / z.val (P.x (C.chartImpl t))) p ∧
      aeval (fun j => z.val (P.x j) / z.val (P.x (C.chartImpl t))) (C.s t) *
          aeval (fun j => z.val (P.x j) / z.val (P.x (C.chartImpl t))) (P.g j) ^ n * (z.val (C.u t a l i))⁻¹ =
        aeval (fun j => z.val (P.x j) / z.val (P.x (C.chartImpl t))) p' := by
  obtain ⟨hu0, hj⟩ := C.unit t a l i
  obtain ⟨n, p, p', e1, e2⟩ := hj j
  have hvImpl := eqOrNeInvZeroEq z (hu t a l i) (hui t a l i) hu0
  refine ⟨hvImpl.2, n, p, p', ?_, ?_⟩
  · have h := congrArg z.val e1
    rw [algebraMapInProof_2 z (specIdentityEqAeval_2 P z hx hxi _ _).1 (hu t a l i), (specIdentityEqAeval_2 P z hx hxi _ _).2,
      (specIdentityEqAeval_2 P z hx hxi _ _).2, map_mul, map_pow] at h
    exact h
  · have h := congrArg z.val e2
    rw [algebraMapInProof_2 z (specIdentityEqAeval_2 P z hx hxi _ _).1 (hui t a l i), (specIdentityEqAeval_2 P z hx hxi _ _).2,
      (specIdentityEqAeval_2 P z hx hxi _ _).2, map_mul, map_pow, hvImpl.1] at h
    exact h

end Cover

end Arithmetic.V.PairForm.PosMatrixSubData
