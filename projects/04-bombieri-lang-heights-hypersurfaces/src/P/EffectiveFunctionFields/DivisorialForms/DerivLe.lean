import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
import P.EffectiveFunctionFields.DivisorialForms.DegreeOfLeE
import P.EffectiveFunctionFields.DivisorialForms.TraceMemAdjoin
import P.EffectiveFunctionFields.DivisorialForms.IntermediateFieldIdentity
import P.EffectiveFunctionFields.DivisorialForms.SystemValuation

noncomputable section

namespace Arithmetic.MilnorWood.Cone

open MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm TupleHeightInequality
open MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm TupleHeightInequality

namespace uniformPointsPolynomial

section
variable {K Ω : Type} [Field K] [Field Ω]

theorem valuationEqOne {O : ValuationSubring Ω} {x : Ω} (hx : x ≠ 0) (h1 : x ∈ O) (h2 : x⁻¹ ∈ O) :
    O.valuation x = 1 := by
  have a := (O.valuation_le_one_iff x).2 h1
  have b := (O.valuation_le_one_iff _).2 h2
  refine le_antisymm a ?_
  calc (1 : O.ValueGroup) = O.valuation (x * x⁻¹) := by rw [mul_inv_cancel₀ hx, map_one]
    _ = O.valuation x * O.valuation x⁻¹ := map_mul _ _ _
    _ ≤ O.valuation x * 1 := mul_le_mul_right b _
    _ = O.valuation x := mul_one _

theorem xDistinct_11 {O : ValuationSubring Ω} {x : Ω} (h : O.valuation x = 1) :
    x ≠ 0 ∧ x ∈ O ∧ x⁻¹ ∈ O := by
  refine ⟨?_, (O.valuation_le_one_iff x).1 h.le, (O.valuation_le_one_iff _).1 ?_⟩
  · rintro rfl
    simp at h
  · rw [map_inv₀, h, inv_one]

theorem mulIdentity_82 [CharZero Ω] {ι : Type} (s : Finset ι) (D : ι → Derivation ℚ Ω Ω) (x : Ω) :
    (∑ k ∈ s, D k) x = ∑ k ∈ s, D k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, Derivation.add_apply, ih]

theorem evalLeRange_2 (O : ValuationSubring Ω) (f : K →+* Ω) {w : Ω} (hw : O.valuation w = 1)
    (P : Polynomial K) {M : O.ValueGroup} (hM : ∀ i, O.valuation (f (P.coeff i)) ≤ M) :
    O.valuation (P.eval₂ f w) ≤ M := by
  simp only [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, map_pow, hw, one_pow, mul_one]
  exact hM i

theorem deriv_le [CharZero Ω] (O : ValuationSubring Ω) (f : K →+* Ω) {w : Ω}
    (hw : O.valuation w = 1)
    (D : Derivation ℚ Ω Ω) {c : Ω} (hc : O.valuation c ≤ 1) (hD : D w = c * w)
    (P : Polynomial K) {M : O.ValueGroup} (hM : ∀ i, O.valuation (f (P.coeff i)) ≤ M)
    (hM' : ∀ i, O.valuation (D (f (P.coeff i))) ≤ M) :
    O.valuation (D (P.eval₂ f w)) ≤ M := by
  simp only [Polynomial.eval₂_eq_sum, Polynomial.sum_def, map_sum]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow, hD]
  refine Valuation.map_add_le _ ?_ ?_
  · have hi : O.valuation (i : Ω) ≤ 1 := (O.valuation_le_one_iff _).2 (natCast_mem O i)
    have h1 : O.valuation (i • w ^ (i - 1) • (c * w)) ≤ 1 := by
      rw [nsmul_eq_mul, smul_eq_mul, map_mul, map_mul, map_mul, map_pow, hw, one_pow, one_mul,
        mul_one]
      exact mul_le_one' hi hc
    rw [smul_eq_mul, map_mul]
    calc _ ≤ O.valuation (f (P.coeff i)) * 1 := mul_le_mul_right h1 _
      _ ≤ M := by rw [mul_one]; exact hM i
  · rw [smul_eq_mul, map_mul, map_pow, hw, one_pow, one_mul]
    exact hM' i

theorem equivEqZero {O : ValuationSubring Ω} {z : Ω} (hz : z ≠ 0) {A B : O.ValueGroup}
    (h : O.valuation z * A ≤ O.valuation z * B) : A ≤ B := by
  have hvImpl : O.valuation z ≠ 0 := (Valuation.ne_zero_iff _).2 hz
  have := mul_le_mul_right h (O.valuation z)⁻¹
  rwa [inv_mul_cancel_left₀ hvImpl, inv_mul_cancel_left₀ hvImpl] at this

theorem mulIdentity_907 [CharZero Ω] (D : Derivation ℚ Ω Ω) {y z : Ω} (hz : z ≠ 0) :
    z * D (y / z) = D y - y / z * D z := by
  obtain ⟨q, rfl⟩ : ∃ q, y = q * z := ⟨y / z, by rw [div_mul_cancel₀ _ hz]⟩
  rw [mul_div_assoc, div_self hz, mul_one, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

theorem valuationBound_37 [CharZero Ω] (O : ValuationSubring Ω) (D : Derivation ℚ Ω Ω) {y z : Ω} (hz : z ≠ 0)
    (hy : O.valuation (D y) ≤ O.valuation y) (hz' : O.valuation (D z) ≤ O.valuation z) :
    O.valuation (D (y / z)) ≤ O.valuation (y / z) := by
  have hAevalIdentity_60 : O.valuation y = O.valuation (y / z) * O.valuation z := by
    rw [← map_mul, div_mul_cancel₀ _ hz]
  refine equivEqZero hz ?_
  rw [← map_mul, mulIdentity_907 D hz, mul_comm (O.valuation z), ← hAevalIdentity_60]
  refine Valuation.map_sub_le _ hy ?_
  rw [map_mul, hAevalIdentity_60]
  exact mul_le_mul_right hz' _

theorem valuationLeOne_56 [CharZero Ω] (O : ValuationSubring Ω) (D : Derivation ℚ Ω Ω) {y z : Ω}
    (hz : z ≠ 0)
    (hValuationEqOne_3 : O.valuation z = 1) (hyz : O.valuation (y / z) ≤ 1)
    (hy : O.valuation (D y) ≤ 1) (hz' : O.valuation (D z) ≤ 1) :
    O.valuation (D (y / z)) ≤ 1 := by
  have : O.valuation (z * D (y / z)) ≤ 1 := by
    rw [mulIdentity_907 D hz]
    refine Valuation.map_sub_le _ hy ?_
    rw [map_mul]
    exact mul_le_one' hyz hz'
  rwa [map_mul, hValuationEqOne_3, one_mul] at this

theorem evalIdentity_423 (f : K →+* Ω) (w : Ω) {ξ : Ω}
    (h : ξ ∈ Subfield.closure (insert w (Set.range f))) :
    ∃ P Q : Polynomial K, ξ = P.eval₂ f w / Q.eval₂ f w := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 h
  have hle : Subring.closure (insert w (Set.range f)) ≤ (Polynomial.eval₂RingHom f w).range := by
    rw [Subring.closure_le]
    rintro x (rfl | ⟨c, rfl⟩)
    · exact ⟨Polynomial.X, by simp⟩
    · exact ⟨Polynomial.C c, by simp⟩
  obtain ⟨P, rfl⟩ := hle hy
  obtain ⟨Q, rfl⟩ := hle hz
  exact ⟨P, Q, rfl⟩

theorem valuationBound_19 (O : ValuationSubring Ω) {m : ℕ} (M : Matrix (Fin m) (Fin m) Ω)
    (h : ∀ i j, O.valuation (M i j) ≤ 1) : O.valuation M.det ≤ 1 := by
  rw [O.valuation_le_one_iff]
  let M' : Matrix (Fin m) (Fin m) O := fun i j => ⟨M i j, (O.valuation_le_one_iff _).1 (h i j)⟩
  have hM : M = O.subtype.mapMatrix M' := by ext i j; rfl
  rw [hM, ← RingHom.map_det]
  exact (M'.det).2

theorem logBound_7 [CharZero Ω] (O : ValuationSubring Ω) (f : K →+* Ω) {w : Ω}
    (hw : O.valuation w = 1)
    (hg : ∀ (P : Polynomial K) i, O.valuation (f (P.coeff i)) ≤ O.valuation (P.eval₂ f w))
    (D : Derivation ℚ Ω Ω) {c : Ω} (hc : O.valuation c ≤ 1) (hD : D w = c * w)
    (hf : ∀ y, O.valuation (D (f y)) ≤ O.valuation (f y))
    {ξ : Ω} (hξ : ξ ∈ Subfield.closure (insert w (Set.range f))) :
    O.valuation (D ξ / ξ) ≤ 1 := by
  obtain ⟨P, Q, rfl⟩ := evalIdentity_423 f w hξ
  have aevalEqEvalEval : ∀ P : Polynomial K, O.valuation (D (P.eval₂ f w)) ≤ O.valuation (P.eval₂ f w) :=
    fun P => deriv_le O f hw D hc hD P (hg P) fun i => (hf _).trans (hg P i)
  by_cases hQ : Q.eval₂ f w = 0
  · simp [hQ]
  have := valuationBound_37 O D hQ (aevalEqEvalEval P) (aevalEqEvalEval Q)
  set ξ := P.eval₂ f w / Q.eval₂ f w
  rw [map_div₀]
  by_cases h0 : O.valuation ξ = 0
  · rw [h0, div_zero]
    exact zero_le
  · calc O.valuation (D ξ) / O.valuation ξ ≤ O.valuation ξ / O.valuation ξ := by
          simp only [div_eq_mul_inv]
          exact mul_le_mul_left this _
      _ = 1 := div_self h0

theorem valuationLeOne_27 [CharZero Ω] (O : ValuationSubring Ω) (f : K →+* Ω) {w : Ω}
    (hw : O.valuation w = 1)
    (hg : ∀ (P : Polynomial K) i, O.valuation (f (P.coeff i)) ≤ O.valuation (P.eval₂ f w))
    (D : Derivation ℚ Ω Ω) {c : Ω} (hc : O.valuation c ≤ 1) (hD : D w = c * w)
    (hf : ∀ y, O.valuation (f y) ≤ 1 → O.valuation (D (f y)) ≤ 1)
    {ξ : Ω} (hξ : ξ ∈ Subfield.closure (insert w (Set.range f))) (h1 : O.valuation ξ = 1) :
    O.valuation (D ξ / ξ) ≤ 1 := by
  obtain ⟨P, Q, rfl⟩ := evalIdentity_423 f w hξ
  have hQ : Q.eval₂ f w ≠ 0 := by
    intro h
    rw [h, div_zero, map_zero] at h1
    exact zero_ne_one h1
  have hAevalGtElim : Q ≠ 0 := by
    rintro rfl
    exact hQ (Polynomial.eval₂_zero _ _)
  obtain ⟨k, hk, hmax⟩ := Q.support.exists_max_image (fun i => O.valuation (f (Q.coeff i)))
    (Polynomial.nonempty_support_iff.2 hAevalGtElim)
  have hd : Q.coeff k ≠ 0 := Polynomial.mem_support_iff.1 hk
  have hfd : f (Q.coeff k) ≠ 0 := (map_ne_zero f).2 hd
  have hValuationPolynomial : O.valuation (f (Q.coeff k)) ≠ 0 := (Valuation.ne_zero_iff _).2 hfd
  have logHeightLeFinrank : ∀ S : Polynomial K, (Polynomial.C (Q.coeff k)⁻¹ * S).eval₂ f w =
      (f (Q.coeff k))⁻¹ * S.eval₂ f w := by
    intro S
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, map_inv₀]
  have hAevalIffEval : P.eval₂ f w / Q.eval₂ f w = (Polynomial.C (Q.coeff k)⁻¹ * P).eval₂ f w /
      (Polynomial.C (Q.coeff k)⁻¹ * Q).eval₂ f w := by
    rw [logHeightLeFinrank, logHeightLeFinrank, mul_div_mul_left _ _ (inv_ne_zero hfd)]
  rw [hAevalIffEval] at h1 ⊢
  have hQc : ∀ i, O.valuation (f ((Polynomial.C (Q.coeff k)⁻¹ * Q).coeff i)) ≤ 1 := by
    intro i
    rw [Polynomial.coeff_C_mul, map_mul, map_mul, map_inv₀, map_inv₀]
    by_cases hi : i ∈ Q.support
    · calc _ ≤ (O.valuation (f (Q.coeff k)))⁻¹ * O.valuation (f (Q.coeff k)) :=
            mul_le_mul_right (hmax i hi) _
        _ = 1 := inv_mul_cancel₀ hValuationPolynomial
    · rw [Polynomial.notMem_support_iff.1 hi, map_zero, map_zero, mul_zero]
      exact zero_le
  have hQ1Impl : O.valuation ((Polynomial.C (Q.coeff k)⁻¹ * Q).eval₂ f w) = 1 := by
    refine le_antisymm (evalLeRange_2 O f hw _ hQc) ?_
    have := hg (Polynomial.C (Q.coeff k)⁻¹ * Q) k
    rwa [Polynomial.coeff_C_mul, inv_mul_cancel₀ hd, map_one, map_one] at this
  have hMvPolynomialIdentity_37 : (Polynomial.C (Q.coeff k)⁻¹ * Q).eval₂ f w ≠ 0 := by
    intro h
    rw [h, map_zero] at hQ1Impl
    exact zero_ne_one hQ1Impl
  have hP1 : O.valuation ((Polynomial.C (Q.coeff k)⁻¹ * P).eval₂ f w) = 1 := by
    rw [← div_mul_cancel₀ ((Polynomial.C (Q.coeff k)⁻¹ * P).eval₂ f w) hMvPolynomialIdentity_37, map_mul, h1, hQ1Impl,
      one_mul]
  have hPc : ∀ i, O.valuation (f ((Polynomial.C (Q.coeff k)⁻¹ * P).coeff i)) ≤ 1 :=
    fun i => hP1 ▸ hg _ i
  have polynomialInProof_117 := deriv_le O f hw D hc hD _ hPc fun i => hf _ (hPc i)
  have hQMembership_2 := deriv_le O f hw D hc hD _ hQc fun i => hf _ (hQc i)
  rw [map_div₀, h1, div_one]
  exact valuationLeOne_56 O D hMvPolynomialIdentity_37 hQ1Impl h1.le polynomialInProof_117 hQMembership_2

end

section
variable {n : ℕ} {X Y : submoduleInProof_4 n} (ι : Y.K →+* X.K) (R : SubmoduleMatrixCondition_3 X) (a : X.K)

abbrev supIdentity : Y.K →+* R.Ω := (algebraMap X.K R.Ω).comp ι

def rangeWittVector (k : Fin n) : R.Ω := algebraMap X.K R.Ω (X.D k a / a)

def fieldIdentity (c : Matrix (Fin n) (Fin n) Y.K) : Fin (n + 1) → Derivation ℚ R.Ω R.Ω :=
  Fin.cons (α := fun _ => Derivation ℚ R.Ω R.Ω) (R.D 0) fun j =>
    ∑ k, supIdentity ι R (c j k) • (R.D k.succ - rangeWittVector R a k • R.D 0)

def change (c : Matrix (Fin n) (Fin n) Y.K) : Matrix (Fin (n + 1)) (Fin (n + 1)) R.Ω :=
  Matrix.of (Fin.cons (α := fun _ => Fin (n + 1) → R.Ω) (Fin.cons (α := fun _ => R.Ω) 1 0)
    fun j => Fin.cons (α := fun _ => R.Ω) (-∑ k, supIdentity ι R (c j k) * rangeWittVector R a k)
      fun k => supIdentity ι R (c j k))

theorem fieldIdentityEqSupIdentity (c : Matrix (Fin n) (Fin n) Y.K) (j : Fin n) (x : R.Ω) :
    fieldIdentity ι R a c j.succ x = ∑ k, supIdentity ι R (c j k) * (R.D k.succ x - rangeWittVector R a k * R.D 0 x) := by
  simp only [fieldIdentity, Fin.cons_succ, mulIdentity_82, Derivation.smul_apply, Derivation.sub_apply,
    smul_eq_mul]

theorem detEqSupIdentity (c : Matrix (Fin n) (Fin n) Y.K) : (change ι R a c).det = supIdentity ι R c.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, RingHom.map_det]
  simp [change, Matrix.submatrix, RingHom.mapMatrix_apply, Matrix.map]

theorem matrixIdentity_1271 (c : Matrix (Fin n) (Fin n) Y.K) (ξ : Fin (n + 1) → R.Ω) :
    (Matrix.of fun i l => fieldIdentity ι R a c i (ξ l) / ξ l) =
      change ι R a c * Matrix.of fun i l => R.D i (ξ l) / ξ l := by
  ext i l
  induction i using Fin.cases with
  | zero => simp [Matrix.mul_apply, Fin.sum_univ_succ, change, fieldIdentity]
  | succ j =>
    rw [Matrix.of_apply, fieldIdentityEqSupIdentity, Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [change, Matrix.of_apply, Fin.cons_succ, Fin.cons_zero]
    rw [Finset.sum_div, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

theorem eNNRealEqSupIdentity (c : Matrix (Fin n) (Fin n) Y.K) (ξ : Fin (n + 1) → R.Ω) :
    eNNReal_2 (fieldIdentity ι R a c) ξ = supIdentity ι R c.det * eNNReal_2 R.D ξ := by
  unfold eNNReal_2
  rw [matrixIdentity_1271, Matrix.det_mul, detEqSupIdentity]

theorem powerSeriesExpand (F : Derivation ℚ Y.K Y.K) (y : Y.K) : F y = ∑ k, Y.D.repr F k * Y.D k y := by
  conv_lhs => rw [← Y.D.sum_repr F]
  rw [mulIdentity_82]
  simp [Derivation.smul_apply]

def matrixInProof_74 (E : Fin n → Derivation ℚ Y.K Y.K) : Matrix (Fin n) (Fin n) Y.K :=
  Matrix.of fun j k => Y.D.repr (E j) k

theorem eNNRealEqMatrix_4 (E : Fin n → Derivation ℚ Y.K Y.K) (v : Fin n → Y.K) :
    eNNReal_2 E v = (matrixInProof_74 E).det * eNNReal_2 Y.D v := by
  unfold eNNReal_2
  rw [← Matrix.det_mul]
  congr 1
  ext j i
  simp [Matrix.mul_apply, matrixInProof_74, powerSeriesExpand (E j), Finset.sum_div, mul_div_assoc]

end

end uniformPointsPolynomial

theorem uniformPointsPolynomial : SubmoduleConditionConeCondition := by
  intro hML uniformPoints_4 n X Y ι R a O hτ ha hG hdivImpl
  have hD : ∀ k y, ι (Y.D k y) = X.D k (ι y) := ((hML n X).1 Y ι hτ).1
  obtain ⟨hw1, mvPolynomialInProof_1021⟩ := hG
  have algebraicIndependentIdentity : ∀ (P : Polynomial Y.K) i, O.valuation (uniformPointsPolynomial.supIdentity ι R (P.coeff i)) ≤
      O.valuation (P.eval₂ (uniformPointsPolynomial.supIdentity ι R) (R.u * algebraMap X.K R.Ω a)) := by
    intro P i
    have := mvPolynomialInProof_1021 (P.map ι) i
    rwa [Polynomial.coeff_map, Polynomial.aeval_def, Polynomial.eval₂_map] at this
  have e0 : ∀ x : X.K, R.D 0 (algebraMap X.K R.Ω x) = 0 := R.euler.2
  have e1 : ∀ (k : Fin n) (x : X.K),
      R.D k.succ (algebraMap X.K R.Ω x) = algebraMap X.K R.Ω (X.D k x) :=
    fun k => (R.extend k).2
  have hw0 : R.D 0 (R.u * algebraMap X.K R.Ω a) = 1 * (R.u * algebraMap X.K R.Ω a) := by
    rw [Derivation.leibniz, e0, R.euler.1, smul_eq_mul, smul_eq_mul]
    ring
  have hws : ∀ (c : Matrix (Fin n) (Fin n) Y.K) (j : Fin n),
      uniformPointsPolynomial.fieldIdentity ι R a c j.succ (R.u * algebraMap X.K R.Ω a) =
        0 * (R.u * algebraMap X.K R.Ω a) := by
    intro c j
    rw [uniformPointsPolynomial.fieldIdentityEqSupIdentity, zero_mul]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk : uniformPointsPolynomial.rangeWittVector R a k * algebraMap X.K R.Ω a =
        algebraMap X.K R.Ω (X.D k a) := by
      rw [uniformPointsPolynomial.rangeWittVector, ← map_mul, div_mul_cancel₀ _ ha]
    rw [Derivation.leibniz, Derivation.leibniz, e0, e1, (R.extend k).1, R.euler.1, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    linear_combination (-(uniformPointsPolynomial.supIdentity ι R (c j k) * R.u)) * hk
  have rEqZero : ∀ y, R.D 0 (uniformPointsPolynomial.supIdentity ι R y) = 0 := fun y => e0 (ι y)
  have hfsImpl : ∀ (c : Matrix (Fin n) (Fin n) Y.K) (j : Fin n) (y : Y.K),
      uniformPointsPolynomial.fieldIdentity ι R a c j.succ (uniformPointsPolynomial.supIdentity ι R y) =
        uniformPointsPolynomial.supIdentity ι R (∑ k, c j k * Y.D k y) := by
    intro c j y
    rw [uniformPointsPolynomial.fieldIdentityEqSupIdentity, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [rEqZero, mul_zero, sub_zero, map_mul]
    simp only [uniformPointsPolynomial.supIdentity, RingHom.comp_apply, e1, hD]
  obtain ⟨⟨E, u, squarefreeInProof_10, hE⟩, ⟨E', u', hScIdentity_7, hu', hEImpl⟩⟩ := uniformPoints_4 n Y _ hdivImpl
  have hEcImpl : ∀ (F : Fin n → Derivation ℚ Y.K Y.K) (j : Fin n) (y : Y.K),
      ∑ k, uniformPointsPolynomial.matrixInProof_74 F j k * Y.D k y = F j y := by
    intro F j y
    rw [uniformPointsPolynomial.powerSeriesExpand (F j) y]
    rfl
  have key : ∀ (c : Matrix (Fin n) (Fin n) Y.K) (v : Fin n → Y.K) (ξ : Fin (n + 1) → R.Ω),
      c.det * eNNReal_2 Y.D v = 1 →
      (∀ i l, O.valuation (uniformPointsPolynomial.fieldIdentity ι R a c i (ξ l) / ξ l) ≤ 1) →
      O.valuation (eNNReal_2 R.D ξ) ≤
        O.valuation (algebraMap X.K R.Ω (ι (eNNReal_2 Y.D v))) := by
    intro c v ξ hc hNormLeX
    have h1 := uniformPointsPolynomial.eNNRealEqSupIdentity ι R a c ξ
    have h2 : eNNReal_2 R.D ξ = uniformPointsPolynomial.supIdentity ι R (eNNReal_2 Y.D v) *
        eNNReal_2 (uniformPointsPolynomial.fieldIdentity ι R a c) ξ := by
      rw [h1, ← mul_assoc, ← map_mul, mul_comm (eNNReal_2 Y.D v), hc, map_one, one_mul]
    have h3 : O.valuation (eNNReal_2 (uniformPointsPolynomial.fieldIdentity ι R a c) ξ) ≤ 1 := by
      unfold eNNReal_2
      exact uniformPointsPolynomial.valuationBound_19 O _ fun i l => hNormLeX i l
    rw [h2, map_mul]
    calc _ ≤ O.valuation (uniformPointsPolynomial.supIdentity ι R (eNNReal_2 Y.D v)) * 1 :=
          mul_le_mul_right h3 _
      _ = _ := mul_one _
  refine ⟨u, u', fun i => ?_, fun ξ hξ => ⟨?_, fun h1 => ?_⟩⟩
  · obtain ⟨h0, hm, hinv⟩ := uniformPointsPolynomial.xDistinct_11 (hu' i)
    refine uniformPointsPolynomial.valuationEqOne ((map_ne_zero (uniformPointsPolynomial.supIdentity ι R)).2 h0)
      (ValuationSubring.mem_comap.1 hm) ?_
    have := ValuationSubring.mem_comap.1 hinv
    rwa [map_inv₀] at this
  · refine key (uniformPointsPolynomial.matrixInProof_74 E) u ξ ?_ fun i l => ?_
    · rw [← uniformPointsPolynomial.eNNRealEqMatrix_4, squarefreeInProof_10]
    induction i using Fin.cases with
    | zero =>
      refine uniformPointsPolynomial.logBound_7 O _ hw1 algebraicIndependentIdentity (R.D 0) (c := 1) (by simp) hw0 (fun y => ?_)
        (hξ l)
      rw [rEqZero, map_zero]
      exact zero_le
    | succ j =>
      refine uniformPointsPolynomial.logBound_7 O _ hw1 algebraicIndependentIdentity _ (c := 0) (by simp) (hws _ j) (fun y => ?_)
        (hξ l)
      rw [hfsImpl, hEcImpl]
      by_cases hy : y = 0
      · simp [hy]
      have h := (O.valuation_le_one_iff _).2 (ValuationSubring.mem_comap.1 (hE j y))
      rw [map_div₀, map_div₀] at h
      have hvImpl : O.valuation (uniformPointsPolynomial.supIdentity ι R y) ≠ 0 :=
        (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hy)
      calc _ = O.valuation (uniformPointsPolynomial.supIdentity ι R (E j y)) /
              O.valuation (uniformPointsPolynomial.supIdentity ι R y) * O.valuation (uniformPointsPolynomial.supIdentity ι R y) :=
            (div_mul_cancel₀ _ hvImpl).symm
        _ ≤ 1 * O.valuation (uniformPointsPolynomial.supIdentity ι R y) := mul_le_mul_left h _
        _ = _ := one_mul _
  · refine key (uniformPointsPolynomial.matrixInProof_74 E') u' ξ ?_ fun i l => ?_
    · rw [← uniformPointsPolynomial.eNNRealEqMatrix_4, hScIdentity_7]
    induction i using Fin.cases with
    | zero =>
      refine uniformPointsPolynomial.valuationLeOne_27 O _ hw1 algebraicIndependentIdentity (R.D 0) (c := 1) (by simp) hw0
        (fun y _ => ?_) (hξ l) (h1 l)
      rw [rEqZero, map_zero]
      exact zero_le
    | succ j =>
      refine uniformPointsPolynomial.valuationLeOne_27 O _ hw1 algebraicIndependentIdentity _ (c := 0) (by simp) (hws _ j)
        (fun y hy => ?_) (hξ l) (h1 l)
      rw [hfsImpl, hEcImpl]
      have hm : y ∈ O.comap (uniformPointsPolynomial.supIdentity ι R) :=
        ValuationSubring.mem_comap.2 ((O.valuation_le_one_iff _).1 hy)
      exact (O.valuation_le_one_iff _).2 (ValuationSubring.mem_comap.1 (hEImpl j y hm))

end Arithmetic.MilnorWood.Cone
