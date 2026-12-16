import Mathlib
import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.ToRToBlocks

set_option autoImplicit false

namespace PureShimura.InvariantKernel
open Matrix

section heeInProof_2
variable {m : ℕ}

def HeeCondition (q : ℕ) (a : ℚ) : Prop := ∃ z : ℤ, (q : ℚ) * a = z

theorem numDen_7 {q : ℕ} {a : ℚ} (h : a.den ∣ q) : HeeCondition q a := by
  obtain ⟨k, hk⟩ := h
  refine ⟨(k : ℤ) * a.num, ?_⟩
  have h1 : a * (a.den : ℚ) = a.num := Rat.mul_den_eq_num a
  rw [hk]; push_cast
  calc ((a.den : ℚ) * k) * a = k * (a * a.den) := by ring
    _ = k * a.num := by rw [h1]

theorem denDvdQ_3 {q : ℕ} {a : ℚ} (hq : 0 < q) (h : HeeCondition q a) : a.den ∣ q := by
  obtain ⟨z, hz⟩ := h
  have hq' : (q : ℚ) ≠ 0 := by positivity
  have ha : a = (z : ℚ) / (q : ℚ) := by
    rw [eq_div_iff hq', mul_comm]; exact hz
  have h2 := Rat.den_dvd z (q : ℤ)
  rw [Rat.divInt_eq_div] at h2
  push_cast at h2
  rw [← ha] at h2
  exact_mod_cast h2

theorem mulAdd {q : ℕ} {a b : ℚ} (ha : HeeCondition q a) (hb : HeeCondition q b) : HeeCondition q (a + b) := by
  obtain ⟨x, hx⟩ := ha; obtain ⟨y, hy⟩ := hb
  exact ⟨x + y, by push_cast; rw [mul_add, hx, hy]⟩

theorem mulSub {q : ℕ} {a b : ℚ} (ha : HeeCondition q a) (hb : HeeCondition q b) : HeeCondition q (a - b) := by
  obtain ⟨x, hx⟩ := ha; obtain ⟨y, hy⟩ := hb
  exact ⟨x - y, by push_cast; rw [mul_sub, hx, hy]⟩

theorem mulNeg {q : ℕ} {a : ℚ} (ha : HeeCondition q a) : HeeCondition q (-a) := by
  obtain ⟨x, hx⟩ := ha
  exact ⟨-x, by push_cast; rw [mul_neg, hx]⟩

theorem heeCondition_2 {p r : ℕ} {a b : ℚ} (ha : HeeCondition p a) (hb : HeeCondition r b) : HeeCondition (p * r) (a * b) := by
  obtain ⟨x, hx⟩ := ha; obtain ⟨y, hy⟩ := hb
  exact ⟨x * y, by push_cast; rw [← hx, ← hy]; ring⟩

theorem heeCondition {p r : ℕ} {a : ℚ} (h : p ∣ r) (ha : HeeCondition p a) : HeeCondition r a := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨x, hx⟩ := ha
  exact ⟨(k : ℤ) * x, by push_cast; rw [← hx]; ring⟩

theorem sumInductionMulAdd {q : ℕ} (f : Fin m → ℚ) (h : ∀ i, HeeCondition q (f i)) : HeeCondition q (∑ i, f i) :=
  Finset.sum_induction f (HeeCondition q) (fun _ _ => mulAdd) ⟨0, by simp⟩ (fun i _ => h i)

theorem matrixMulVec_5 {p r : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (v : Fin m → ℚ)
    (hA : ∀ i j, HeeCondition p (A i j)) (hvImpl : ∀ i, HeeCondition r (v i)) (i : Fin m) : HeeCondition (p * r) ((A *ᵥ v) i) := by
  simp only [Matrix.mulVec, dotProduct]
  exact sumInductionMulAdd _ fun j => heeCondition_2 (hA i j) (hvImpl j)

theorem matrixVecMul {p r : ℕ} (v : Fin m → ℚ) (A : Matrix (Fin m) (Fin m) ℚ)
    (hvImpl : ∀ i, HeeCondition r (v i)) (hA : ∀ i j, HeeCondition p (A i j)) (j : Fin m) : HeeCondition (r * p) ((v ᵥ* A) j) := by
  simp only [Matrix.vecMul, dotProduct]
  exact sumInductionMulAdd _ fun i => heeCondition_2 (hvImpl i) (hA i j)

def heeInProof (ψ : Matrix (Fin m) (Fin m) ℚ) (u v : Fin m → ℚ) : ℚ := u ⬝ᵥ (ψ *ᵥ v)

theorem subIdentity_172 {ψ : Matrix (Fin m) (Fin m) ℚ} (hψ : ψᵀ = -ψ) (u v : Fin m → ℚ) :
    heeInProof ψ u v = - heeInProof ψ v u := by
  unfold heeInProof
  rw [dotProduct_mulVec u, dotProduct_comm, ← mulVec_transpose, hψ, neg_mulVec, dotProduct_neg]

theorem valueEqZero_1036 {ψ : Matrix (Fin m) (Fin m) ℚ} (hψ : ψᵀ = -ψ) (u : Fin m → ℚ) : heeInProof ψ u u = 0 := by
  have := subIdentity_172 hψ u u; linarith

theorem unfoldDotProductMulVecEq {ψ e : Matrix (Fin m) (Fin m) ℚ} (h : eᵀ * ψ = ψ * e) (u v : Fin m → ℚ) :
    heeInProof ψ (e *ᵥ u) v = heeInProof ψ u (e *ᵥ v) := by
  unfold heeInProof
  have h1 : (e *ᵥ u) ⬝ᵥ (ψ *ᵥ v) = u ⬝ᵥ (eᵀ *ᵥ (ψ *ᵥ v)) := by rw [dotProduct_mulVec u, vecMul_transpose]
  rw [h1, mulVec_mulVec, h, ← mulVec_mulVec]

theorem subEqMul_18 (ψ : Matrix (Fin m) (Fin m) ℚ) (u v w : Fin m → ℚ) (a b : ℚ) :
    heeInProof ψ u (a • v - b • w) = a * heeInProof ψ u v - b * heeInProof ψ u w := by
  simp [heeInProof, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]

theorem valueEqZero_1367 (ψ : Matrix (Fin m) (Fin m) ℚ) (v : Fin m → ℚ) : heeInProof ψ 0 v = 0 := by
  simp [heeInProof]

theorem sumIdentity_414 (ψ : Matrix (Fin m) (Fin m) ℚ) (u v : Fin m → ℚ) : ∑ i, (u ᵥ* ψ) i * v i = heeInProof ψ u v := by
  unfold heeInProof; rw [dotProduct_mulVec]; rfl

def matrixInProof_526 (ψ : Matrix (Fin m) (Fin m) ℚ) (x y : Fin m → ℚ) : Matrix (Fin m) (Fin m) ℚ :=
  vecMulVec y (x ᵥ* ψ) - vecMulVec x (y ᵥ* ψ)

theorem vecMulVecIdentity (u w v : Fin m → ℚ) : vecMulVec u w *ᵥ v = (w ⬝ᵥ v) • u := by
  funext i
  simp only [Matrix.mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem vecMulVecIdentity_3 (w u t : Fin m → ℚ) : w ᵥ* vecMulVec u t = (w ⬝ᵥ u) • t := by
  funext j
  simp only [Matrix.vecMul, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem matrixEqSub_7 (ψ : Matrix (Fin m) (Fin m) ℚ) (x y v : Fin m → ℚ) :
    matrixInProof_526 ψ x y *ᵥ v = heeInProof ψ x v • y - heeInProof ψ y v • x := by
  unfold matrixInProof_526 heeInProof
  rw [sub_mulVec, vecMulVecIdentity, vecMulVecIdentity, ← dotProduct_mulVec, ← dotProduct_mulVec]

theorem aEqB_108 {A B : Matrix (Fin m) (Fin m) ℚ} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this

theorem rankStrictBound (A B : Matrix (Fin m) (Fin m) ℚ) (hBA : ∀ v, ∃ w, B *ᵥ v = A *ᵥ w) (x : Fin m → ℚ)
    (hx : ∃ w, x = A *ᵥ w) (hxB : ∀ w, x ≠ B *ᵥ w) : B.rank < A.rank := by
  unfold Matrix.rank
  apply Submodule.finrank_lt_finrank_of_lt
  rw [SetLike.lt_iff_le_and_exists]
  refine ⟨?_, x, ?_, ?_⟩
  · intro z hz
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.1 hz
    obtain ⟨w, hw⟩ := hBA v
    exact LinearMap.mem_range.2 ⟨w, by rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, hw]⟩
  · obtain ⟨w, rfl⟩ := hx
    exact LinearMap.mem_range.2 ⟨w, Matrix.mulVecLin_apply _ _⟩
  · intro hz
    obtain ⟨w, hw⟩ := LinearMap.mem_range.1 hz
    exact hxB w (by rw [← hw, Matrix.mulVecLin_apply])

theorem sumDistinct_18 (v : Fin m → ℤ) (i0 : Fin m) (h0 : v i0 ≠ 0) :
    ∃ d : ℤ, ∃ a : Fin m → ℤ, d ≠ 0 ∧ (∀ i, d ∣ v i) ∧ ∑ i, a i * v i = d := by
  haveI := IsPrincipalIdealRing.principal (Ideal.span (Set.range v))
  obtain ⟨d, hd⟩ := Submodule.IsPrincipal.principal (Ideal.span (Set.range v))
  have hmem : d ∈ Ideal.span (Set.range v) := by rw [hd]; exact Submodule.mem_span_singleton_self d
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hmem
  have hRangeNotMem : ∀ i, d ∣ v i := fun i => by
    have h3 : v i ∈ Ideal.span (Set.range v) := Ideal.subset_span ⟨i, rfl⟩
    rw [hd] at h3
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h3
    exact ⟨a, by rw [← ha, smul_eq_mul, mul_comm]⟩
  refine ⟨d, c, fun h => h0 ?_, hRangeNotMem, by simpa [smul_eq_mul] using hc⟩
  have h4 := hRangeNotMem i0
  rw [h] at h4
  exact zero_dvd_iff.1 h4

theorem mulEqMatrix_7 (ψ : Matrix (Fin m) (Fin m) ℚ) (q1Impl q2Impl : ℕ) (hψ : ψᵀ = -ψ) (hd : ψ.det ≠ 0)
    (h1 : ∀ i j, HeeCondition q1Impl (ψ i j)) (h2 : ∀ i j, HeeCondition q2Impl (ψ⁻¹ i j))
    (e : Matrix (Fin m) (Fin m) ℚ) (ofRealIdentity_5 : ℕ) (hqe : 0 < ofRealIdentity_5) (he2Impl : e * e = e) (heψ : eᵀ * ψ = ψ * e)
    (he : ∀ i j, HeeCondition ofRealIdentity_5 (e i j)) (he0 : e ≠ 0) :
    ∃ x y : Fin m → ℚ, (∀ i, HeeCondition 1 (x i)) ∧ (∀ i, HeeCondition (ofRealIdentity_5 * q2Impl) (y i)) ∧ heeInProof ψ x y = 1 ∧
      e *ᵥ x = x ∧ e *ᵥ y = y ∧
      (e - matrixInProof_526 ψ x y) * (e - matrixInProof_526 ψ x y) = e - matrixInProof_526 ψ x y ∧
      (e - matrixInProof_526 ψ x y)ᵀ * ψ = ψ * (e - matrixInProof_526 ψ x y) ∧
      (∀ i j, HeeCondition (ofRealIdentity_5 * q1Impl * q2Impl) ((e - matrixInProof_526 ψ x y) i j)) ∧
      (e - matrixInProof_526 ψ x y).rank < e.rank ∧ (e - matrixInProof_526 ψ x y) *ᵥ x = 0 ∧ (e - matrixInProof_526 ψ x y) *ᵥ y = 0 ∧
      e * (e - matrixInProof_526 ψ x y) = e - matrixInProof_526 ψ x y := by
  classical
  obtain ⟨i0, j0Impl, hij⟩ : ∃ i j, e i j ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact he0 (Matrix.ext fun i j => by simpa using hc i j)
  choose nn hnn using fun i => he i j0Impl
  have hq : (ofRealIdentity_5 : ℚ) ≠ 0 := by positivity
  have hn0Impl : nn i0 ≠ 0 := by
    intro h
    have h5 := hnn i0
    rw [h] at h5
    push_cast at h5
    exact hij ((mul_eq_zero.1 h5).resolve_left hq)
  obtain ⟨d, a, hd0Impl, hRangeNotMem, hsum⟩ := sumDistinct_18 nn i0 hn0Impl
  have hDLtQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd0Impl
  obtain ⟨x, hxd⟩ : ∃ x : Fin m → ℚ, ∀ i, x i = ((nn i / d : ℤ) : ℚ) := ⟨_, fun i => rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a' : Fin m → ℚ, ∀ i, a' i = (a i : ℚ) := ⟨_, fun i => rfl⟩
  obtain ⟨y, distInProof_13⟩ : ∃ y : Fin m → ℚ, y = e *ᵥ (ψ⁻¹ *ᵥ a') := ⟨_, rfl⟩
  have hxc : ∀ i, x i = (ofRealIdentity_5 : ℚ) / d * e i j0Impl := by
    intro i; rw [hxd, Int.cast_div (hRangeNotMem i) hDLtQ, ← hnn]; ring
  have hcol : ∀ i, ∑ k, e i k * e k j0Impl = e i j0Impl := fun i => by
    have h6Impl := congrFun (congrFun he2Impl i) j0Impl
    rwa [Matrix.mul_apply] at h6Impl
  have hex : e *ᵥ x = x := by
    funext i
    simp only [Matrix.mulVec, dotProduct, hxc]
    rw [← hcol i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hZImpl : (∑ i, nn i / d * a i) = 1 := by
    have h3 : (∑ i, nn i / d * a i) * d = ∑ i, a i * nn i := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by
        rw [mul_comm (a i), mul_right_comm, Int.ediv_mul_cancel (hRangeNotMem i)]
    exact mul_right_cancel₀ hd0Impl (by rw [h3, hsum, one_mul])
  have hxa : x ⬝ᵥ a' = 1 := by
    have e1 : ((∑ i, nn i / d * a i : ℤ) : ℚ) = 1 := by rw [hZImpl]; simp
    rw [← e1]; push_cast
    simp only [dotProduct, hxd, ha']
  have isIntegralInProof_186 : ∀ i, HeeCondition 1 (x i) := fun i => ⟨nn i / d, by rw [hxd]; simp⟩
  have hIsIntegralEqIsIntegralAlgebraMap_2 : ∀ i, HeeCondition 1 (a' i) := fun i => ⟨a i, by rw [ha']; simp⟩
  have hIsIntegralIdentity_2 : ∀ i, HeeCondition (ofRealIdentity_5 * q2Impl) (y i) := fun i => by
    have h7 := matrixMulVec_5 e _ he (matrixMulVec_5 ψ⁻¹ a' h2 hIsIntegralEqIsIntegralAlgebraMap_2) i
    rw [mul_one] at h7
    rw [distInProof_13]; exact h7
  have hIsUnitEqMatrix : IsUnit ψ.det := isUnit_iff_ne_zero.2 hd
  have hMulEqMatrix_15 : ψ * ψ⁻¹ = 1 := Matrix.mul_nonsing_inv ψ hIsUnitEqMatrix
  have hMulVecMulVecIdentity_4 : ∀ v, e *ᵥ (e *ᵥ v) = e *ᵥ v := fun v => by rw [mulVec_mulVec, he2Impl]
  have hValueNonneg_46 : e *ᵥ y = y := by rw [distInProof_13, hMulVecMulVecIdentity_4]
  have hxy : heeInProof ψ x y = 1 := by
    rw [distInProof_13, ← unfoldDotProductMulVecEq heψ, hex]
    unfold heeInProof
    rw [mulVec_mulVec, hMulEqMatrix_15, one_mulVec, hxa]
  have hyx : heeInProof ψ y x = -1 := by rw [subIdentity_172 hψ, hxy]
  have hxx : heeInProof ψ x x = 0 := valueEqZero_1036 hψ x
  have hyyImpl : heeInProof ψ y y = 0 := valueEqZero_1036 hψ y
  obtain ⟨P, hP⟩ : ∃ P, P = matrixInProof_526 ψ x y := ⟨_, rfl⟩
  have hPv : ∀ v, P *ᵥ v = heeInProof ψ x v • y - heeInProof ψ y v • x := fun v => by rw [hP, matrixEqSub_7]
  have hPx : P *ᵥ x = x := by rw [hPv, hxx, hyx]; simp
  have hAlgebraicNumbersDivisibility : P *ᵥ y = y := by rw [hPv, hxy, hyyImpl]; simp
  have hHee : ∀ v, e *ᵥ (P *ᵥ v) = P *ᵥ v := fun v => by
    rw [hPv, mulVec_sub, mulVec_smul, mulVec_smul, hex, hValueNonneg_46]
  have hTailInProof_2 : ∀ v, P *ᵥ (e *ᵥ v) = P *ᵥ v := fun v => by
    rw [hPv, hPv, ← unfoldDotProductMulVecEq heψ x v, ← unfoldDotProductMulVecEq heψ y v, hex, hValueNonneg_46]
  have hHee_4 : ∀ v, P *ᵥ (P *ᵥ v) = P *ᵥ v := fun v => by
    rw [hPv v, hPv, subEqMul_18, subEqMul_18, hxy, hxx, hyyImpl, hyx]
    simp
  have hMulEqSub_3 : (e - P) * (e - P) = e - P := aEqB_108 fun v => by
    rw [← mulVec_mulVec]
    simp only [sub_mulVec, mulVec_sub, hMulVecMulVecIdentity_4, hHee, hTailInProof_2, hHee_4]
    abel
  have hXRepEqHahnSeries : ∀ u : Fin m → ℚ, u ᵥ* ψ = -(ψ *ᵥ u) := fun u => by
    rw [← mulVec_transpose, hψ, neg_mulVec]
  have hEvalGtElim : Pᵀ * ψ = ψ * P := aEqB_108 fun v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose, hPv v, hP]
    unfold matrixInProof_526
    rw [vecMul_sub, vecMulVecIdentity_3, vecMulVecIdentity_3, hXRepEqHahnSeries, hXRepEqHahnSeries, mulVec_sub, mulVec_smul, mulVec_smul]
    unfold heeInProof
    rw [dotProduct_comm (ψ *ᵥ v) y, dotProduct_comm (ψ *ᵥ v) x]
    simp only [smul_neg, sub_neg_eq_add]
    abel
  have hMulIdentity_460 : (e - P)ᵀ * ψ = ψ * (e - P) := by
    rw [transpose_sub, sub_mul, mul_sub, heψ, hEvalGtElim]
  have hHeeConditionIdentity : ∀ i j, HeeCondition (ofRealIdentity_5 * q1Impl * q2Impl) ((e - P) i j) := fun i j => by
    rw [Matrix.sub_apply, hP]
    unfold matrixInProof_526
    rw [Matrix.sub_apply, vecMulVec_apply, vecMulVec_apply]
    refine mulSub (heeCondition ⟨q1Impl * q2Impl, by ring⟩ (he i j)) (mulSub ?_ ?_)
    · exact heeCondition ⟨1, by ring⟩ (heeCondition_2 (hIsIntegralIdentity_2 i) (matrixVecMul x ψ isIntegralInProof_186 h1 j))
    · exact heeCondition ⟨1, by ring⟩ (heeCondition_2 (isIntegralInProof_186 i) (matrixVecMul y ψ hIsIntegralIdentity_2 h1 j))
  have hSubEqSubMulVec : (e - P) *ᵥ x = 0 := by rw [sub_mulVec, hex, hPx, sub_self]
  have hSubEqSubMulVec_2 : (e - P) *ᵥ y = 0 := by rw [sub_mulVec, hValueNonneg_46, hAlgebraicNumbersDivisibility, sub_self]
  have hSubIdentity_60 : ∀ v, e *ᵥ ((e - P) *ᵥ v) = (e - P) *ᵥ v := fun v => by
    rw [sub_mulVec, mulVec_sub, hMulVecMulVecIdentity_4, hHee]
  have hee' : e * (e - P) = e - P := aEqB_108 fun v => by rw [← mulVec_mulVec, hSubIdentity_60]
  have hlt : (e - P).rank < e.rank := by
    refine rankStrictBound e (e - P) (fun v => ⟨(e - P) *ᵥ v, (hSubIdentity_60 v).symm⟩) x ⟨x, hex.symm⟩ ?_
    intro w hw
    have h8Impl : (e - P) *ᵥ x = x := by rw [hw, mulVec_mulVec, hMulEqSub_3]
    rw [hSubEqSubMulVec] at h8Impl
    rw [← h8Impl] at hxa
    simp at hxa
  subst hP
  exact ⟨x, y, isIntegralInProof_186, hIsIntegralIdentity_2, hxy, hex, hValueNonneg_46, hMulEqSub_3, hMulIdentity_460, hHeeConditionIdentity, hlt, hSubEqSubMulVec, hSubEqSubMulVec_2, hee'⟩


theorem powEqMatrix_9 (ψ : Matrix (Fin m) (Fin m) ℚ) (q1Impl q2Impl : ℕ) (hq1Impl : 0 < q1Impl) (hq2Impl : 0 < q2Impl) (hψ : ψᵀ = -ψ)
    (hd : ψ.det ≠ 0) (h1 : ∀ i j, HeeCondition q1Impl (ψ i j)) (h2 : ∀ i j, HeeCondition q2Impl (ψ⁻¹ i j)) :
    ∀ n (e : Matrix (Fin m) (Fin m) ℚ) (ofRealIdentity_5 : ℕ), 0 < ofRealIdentity_5 → e.rank ≤ n → e * e = e → eᵀ * ψ = ψ * e →
      (∀ i j, HeeCondition ofRealIdentity_5 (e i j)) →
      ∃ k, ∃ x y : Fin k → Fin m → ℚ, (∀ l i, HeeCondition 1 (x l i)) ∧
        (∀ l i, HeeCondition (ofRealIdentity_5 * (q1Impl * q2Impl) ^ n * q2Impl) (y l i)) ∧
        (∀ l l', heeInProof ψ (x l) (x l') = 0) ∧ (∀ l l', heeInProof ψ (y l) (y l') = 0) ∧
        (∀ l l', heeInProof ψ (x l) (y l') = if l = l' then 1 else 0) ∧
        (∀ l, e *ᵥ x l = x l) ∧ (∀ l, e *ᵥ y l = y l) ∧ e = ∑ l, matrixInProof_526 ψ (x l) (y l) := by
  intro n
  induction n with
  | zero =>
    intro e ofRealIdentity_5 hqe hr he2Impl heψ he
    by_cases he0 : e = 0
    · exact ⟨0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0,
        fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, by simp [he0]⟩
    · obtain ⟨x, y, -, -, -, -, -, -, -, -, hlt, -⟩ := mulEqMatrix_7 ψ q1Impl q2Impl hψ hd h1 h2 e ofRealIdentity_5 hqe he2Impl heψ he he0
      omega
  | succ n ih =>
    intro e ofRealIdentity_5 hqe hr he2Impl heψ he
    by_cases he0 : e = 0
    · exact ⟨0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0,
        fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, by simp [he0]⟩
    obtain ⟨x, y, isIntegralInProof_186, hIsIntegralIdentity_2, hxy, hex, hValueNonneg_46, hMulEqSub_3, hMulIdentity_460, hHeeConditionIdentity, hlt, hSubEqSubMulVec, hSubEqSubMulVec_2, hee'⟩ :=
      mulEqMatrix_7 ψ q1Impl q2Impl hψ hd h1 h2 e ofRealIdentity_5 hqe he2Impl heψ he he0
    obtain ⟨k, X, Y, singleInProof_50, hBallMembership_6, ecInProof_2, ecInProof_3, hXY, heX, hIdealIdentity_6, hsum⟩ :=
      ih (e - matrixInProof_526 ψ x y) (ofRealIdentity_5 * q1Impl * q2Impl) (by positivity) (by omega) hMulEqSub_3 hMulIdentity_460 hHeeConditionIdentity
    have hMonoIdentity_5 : ∀ u v, (e - matrixInProof_526 ψ x y) *ᵥ u = 0 → (e - matrixInProof_526 ψ x y) *ᵥ v = v → heeInProof ψ u v = 0 :=
      fun u v hu hvImpl => by rw [← hvImpl, ← unfoldDotProductMulVecEq hMulIdentity_460, hu, valueEqZero_1367]
    have hMatrix_12 : ∀ u v, (e - matrixInProof_526 ψ x y) *ᵥ u = 0 → (e - matrixInProof_526 ψ x y) *ᵥ v = v → heeInProof ψ v u = 0 :=
      fun u v hu hvImpl => by rw [subIdentity_172 hψ, hMonoIdentity_5 u v hu hvImpl, neg_zero]
    refine ⟨k + 1, Fin.cons x X, Fin.cons y Y, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro l
      refine Fin.cases ?_ (fun l => ?_) l
      · simpa using isIntegralInProof_186
      · simpa using singleInProof_50 l
    · intro l
      refine Fin.cases ?_ (fun l => ?_) l
      · intro i
        simpa using heeCondition ⟨(q1Impl * q2Impl) ^ (n + 1), by ring⟩ (hIsIntegralIdentity_2 i)
      · intro i
        simpa using heeCondition ⟨1, by ring⟩ (hBallMembership_6 l i)
    · intro l l'
      refine Fin.cases ?_ (fun l => ?_) l <;> refine Fin.cases ?_ (fun l' => ?_) l'
      · simpa using valueEqZero_1036 hψ x
      · simpa using hMonoIdentity_5 x (X l') hSubEqSubMulVec (heX l')
      · simpa using hMatrix_12 x (X l) hSubEqSubMulVec (heX l)
      · simpa using ecInProof_2 l l'
    · intro l l'
      refine Fin.cases ?_ (fun l => ?_) l <;> refine Fin.cases ?_ (fun l' => ?_) l'
      · simpa using valueEqZero_1036 hψ y
      · simpa using hMonoIdentity_5 y (Y l') hSubEqSubMulVec_2 (hIdealIdentity_6 l')
      · simpa using hMatrix_12 y (Y l) hSubEqSubMulVec_2 (hIdealIdentity_6 l)
      · simpa using ecInProof_3 l l'
    · intro l l'
      refine Fin.cases ?_ (fun l => ?_) l <;> refine Fin.cases ?_ (fun l' => ?_) l'
      · simpa using hxy
      · rw [if_neg (Fin.succ_ne_zero l').symm]
        simpa using hMonoIdentity_5 x (Y l') hSubEqSubMulVec (hIdealIdentity_6 l')
      · rw [if_neg (Fin.succ_ne_zero l)]
        simpa using hMatrix_12 y (X l) hSubEqSubMulVec_2 (heX l)
      · simpa [Fin.succ_inj] using hXY l l'
    · intro l
      refine Fin.cases ?_ (fun l => ?_) l
      · simpa using hex
      · simp only [Fin.cons_succ]
        rw [← heX l, mulVec_mulVec, hee']
    · intro l
      refine Fin.cases ?_ (fun l => ?_) l
      · simpa using hValueNonneg_46
      · simp only [Fin.cons_succ]
        rw [← hIdealIdentity_6 l, mulVec_mulVec, hee']
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← hsum]
      abel

theorem mulIdentity_770 {κ : Type} [Fintype κ] (ψ : Matrix (Fin m) (Fin m) ℚ) (M : Matrix (Fin m) κ ℚ) (a b : κ) :
    (Mᵀ * ψ * M) a b = heeInProof ψ (fun i => M i a) (fun i => M i b) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, heeInProof, dotProduct, Matrix.mulVec, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end heeInProof_2

theorem numDen_8 : SubmoduleMvPolynomialCondition_2 := by
  intro m
  refine ⟨2 * m + 3, ?_⟩
  intro ψ e g B hψ hd hAlgebraMapIdentity_18 heeInProof_3 heB he2Impl heψ hr
  obtain ⟨q1Impl, hq1Impl, hHee_5, hCardBoundTable⟩ := hAlgebraMapIdentity_18
  obtain ⟨q2Impl, hq2Impl, hPowEqMulNonneg_8, hNatDegreeEqNatDegreeCMul⟩ := heeInProof_3
  obtain ⟨ofRealIdentity_5, hqe, hHee_7, hHee_6⟩ := heB
  have h1 : ∀ i j, HeeCondition q1Impl (ψ i j) := fun i j => numDen_7 (hCardBoundTable i j)
  have h2 : ∀ i j, HeeCondition q2Impl (ψ⁻¹ i j) := fun i j => numDen_7 (hNatDegreeEqNatDegreeCMul i j)
  have he : ∀ i j, HeeCondition ofRealIdentity_5 (e i j) := fun i j => numDen_7 (hHee_6 i j)
  have hrm : e.rank ≤ m := by simpa using Matrix.rank_le_card_width e
  obtain ⟨k, x, y, hxi, hyi, hxx, hyyImpl, hxy, hex, hValueNonneg_46, hsum⟩ :=
    powEqMatrix_9 ψ q1Impl q2Impl hq1Impl hq2Impl hψ hd h1 h2 m e ofRealIdentity_5 hqe hrm he2Impl heψ he
  obtain ⟨σ', hσ'⟩ : ∃ σ' : Matrix (Fin m) (Fin k ⊕ Fin k) ℚ,
      σ' = Matrix.of fun i a => Sum.elim (fun l => y l i) (fun l => x l i) a := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : Matrix (Fin k ⊕ Fin k) (Fin m) ℚ,
      σ = Matrix.of fun a j => Sum.elim (fun l => (x l ᵥ* ψ) j) (fun l => -(y l ᵥ* ψ) j) a := ⟨_, rfl⟩
  have h11Impl : σ * σ' = 1 := by
    ext a b
    rcases a with l | l <;> rcases b with l' | l' <;>
      simp only [hσ, hσ', Matrix.mul_apply, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, neg_mul,
        Finset.sum_neg_distrib, sumIdentity_414, Matrix.one_apply]
    · simp [hxy]
    · simp [hxx]
    · simp [hyyImpl]
    · rw [subIdentity_172 hψ, neg_neg, hxy]; simp [eq_comm]
  have memComplSingletonIff_2 : σ' * σ = e := by
    ext i j
    conv_rhs => rw [hsum]
    simp only [hσ, hσ', Matrix.mul_apply, Fintype.sum_sum_type, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.sum_apply, matrixInProof_526, Matrix.sub_apply, vecMulVec_apply, mul_neg, Finset.sum_neg_distrib,
      Finset.sum_sub_distrib]
    ring
  have famCondition_2 : σ'ᵀ * ψ * σ' = J (Fin k) ℚ := by
    have hJImpl : J (Fin k) ℚ = Matrix.fromBlocks 0 (-1) 1 0 := rfl
    rw [hJImpl]
    ext a b
    rw [mulIdentity_770]
    rcases a with l | l <;> rcases b with l' | l' <;>
      simp only [hσ', Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
    · simpa using hyyImpl l l'
    · rw [subIdentity_172 hψ, hxy]; simp [Matrix.one_apply, eq_comm]
    · rw [hxy]; simp [Matrix.one_apply]
    · simpa using hxx l l'
  have hk : k = g := by
    have r1 : (σ * σ').rank = k + k := by rw [h11Impl, Matrix.rank_one]; simp
    have r2 : (σ * σ').rank ≤ e.rank := by
      calc (σ * σ').rank = (σ * σ' * (σ * σ')).rank := by rw [h11Impl, Matrix.one_mul]
        _ = (σ * e * σ').rank := by rw [← memComplSingletonIff_2]; simp only [Matrix.mul_assoc]
        _ ≤ (σ * e).rank := Matrix.rank_mul_le_left _ _
        _ ≤ e.rank := Matrix.rank_mul_le_right _ _
    have addBound : e.rank ≤ k + k := by
      calc e.rank = (σ' * σ).rank := by rw [memComplSingletonIff_2]
        _ ≤ σ'.rank := Matrix.rank_mul_le_left _ _
        _ ≤ Fintype.card (Fin k ⊕ Fin k) := Matrix.rank_le_card_width _
        _ = k + k := by simp
    omega
  subst hk
  have hCastPosIdentity : 0 < ofRealIdentity_5 * (q1Impl * q2Impl) ^ m * q2Impl * q1Impl := by positivity
  have coeffInProof_55 : ofRealIdentity_5 * (q1Impl * q2Impl) ^ m * q2Impl * q1Impl ≤ (B + 2) ^ (2 * m + 3) := by
    calc ofRealIdentity_5 * (q1Impl * q2Impl) ^ m * q2Impl * q1Impl ≤ B * (B * B) ^ m * B * B := by gcongr
      _ = B ^ (2 * m + 3) := by ring
      _ ≤ (B + 2) ^ (2 * m + 3) := Nat.pow_le_pow_left (by omega) _
  refine ⟨σ, σ', h11Impl, memComplSingletonIff_2, famCondition_2, ⟨_, hCastPosIdentity, coeffInProof_55, fun a j => ?_⟩, ⟨_, hCastPosIdentity, coeffInProof_55, fun i a => ?_⟩⟩
  · apply denDvdQ_3 hCastPosIdentity
    rcases a with l | l <;> simp only [hσ, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    · exact heeCondition ⟨ofRealIdentity_5 * (q1Impl * q2Impl) ^ m * q2Impl, by ring⟩ (matrixVecMul (x l) ψ (hxi l) h1 j)
    · exact mulNeg (matrixVecMul (y l) ψ (hyi l) h1 j)
  · apply denDvdQ_3 hCastPosIdentity
    rcases a with l | l <;> simp only [hσ', Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    · exact heeCondition ⟨q1Impl, rfl⟩ (hyi l i)
    · exact heeCondition (one_dvd _) (hxi l i)

end PureShimura.InvariantKernel
