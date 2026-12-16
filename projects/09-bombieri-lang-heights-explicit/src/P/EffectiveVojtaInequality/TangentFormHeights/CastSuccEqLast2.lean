import P.EffectiveVojtaInequality.TangentFormHeights.OrderOneCentersIsolated

namespace Arithmetic.TangentFormHeights

open MvPolynomial IsWeightedHomogeneousLogHeightTheory

namespace MvPolynomialDualCondition

variable {τ F : Type} [Fintype τ] [DecidableEq τ] [Field F]

def castSuccEqLast (D : Finset τ) (u : D → F) (l : τ) : F := if h : l ∈ D then u ⟨l, h⟩ else 0

theorem matrixEqAeval_6 (x : τ → F) (D : Finset τ) (P : τ → MvPolynomial τ ℤ) (u : D → F) (i : D) :
    (Matrix.mulVec (Matrix.of fun i j : D => aeval x (pderiv j.1 (P i.1))) u) i =
      ∑ l, aeval x (pderiv l (P i.1)) * castSuccEqLast D u l := by
  rw [← Finset.sum_subset (Finset.subset_univ D) (fun l _ hl => by simp [castSuccEqLast, hl]),
    ← Finset.sum_coe_sort D]
  simp [Matrix.mulVec, dotProduct, castSuccEqLast]

theorem matrixNeZero_73 (x : τ → F) (D : Finset τ) (P : τ → MvPolynomial τ ℤ)
    (h : ∀ w : τ → F, (∀ l ∉ D, w l = 0) → (∀ i ∈ D, ∑ l, aeval x (pderiv l (P i)) * w l = 0) → w = 0) :
    (Matrix.of fun i j : D => aeval x (pderiv j.1 (P i.1))).det ≠ 0 := by
  intro hdetImpl
  obtain ⟨u, hu, boundedDegree_139⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetImpl
  apply hu
  have hw := h (castSuccEqLast D u) (fun l hl => by simp [castSuccEqLast, hl]) (fun i hi => by
    rw [← matrixEqAeval_6 x D P u ⟨i, hi⟩, boundedDegree_139]; rfl)
  funext j
  simpa [castSuccEqLast] using congrFun hw j.1

theorem rEqZero_7 (x : τ → F) (D : Finset τ) (P : τ → MvPolynomial τ ℤ)
    (hdetImpl : (Matrix.of fun i j : D => aeval x (pderiv j.1 (P i.1))).det ≠ 0) (w : τ → F)
    (hw0 : ∀ l ∉ D, w l = 0) (mulLeAdd : ∀ i ∈ D, ∑ l, aeval x (pderiv l (P i)) * w l = 0) : w = 0 := by
  have fIdentity : castSuccEqLast D (fun j => w j.1) = w := by
    funext l
    by_cases hl : l ∈ D <;> simp [castSuccEqLast, hl, hw0]
  have hM : Matrix.mulVec (Matrix.of fun i j : D => aeval x (pderiv j.1 (P i.1))) (fun j : D => w j.1) = 0 := by
    funext i
    rw [matrixEqAeval_6, fIdentity]
    exact mulLeAdd i.1 i.2
  by_contra hNeInProof
  apply hdetImpl
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun j => w j.1, fun h0 => hNeInProof ?_, hM⟩
  rw [← fIdentity, h0]
  funext l
  simp [castSuccEqLast]

omit [Fintype τ] [DecidableEq τ] in
theorem sizeInProof_2 {β : τ → Bool} {n n' : ℕ} {G : MvPolynomial τ ℤ} (h : MatrixDerivationCondition β n G) (hn : n ≤ n') :
    MatrixDerivationCondition β n' G :=
  ⟨h.1, h.2.1.trans hn, fun α => (h.2.2 α).trans hn⟩

end MvPolynomialDualCondition

open MvPolynomialDualCondition in
theorem hderivHbase : MvPolynomialDualCondition := by
  intro τ F _ _ _ β x n n' S v H s hvImpl hn hH hx hs hderiv hbase
  have hvs := hvImpl s hs
  have hNeInProof : ∀ l ∈ S.D, l ≠ s := fun l hl h => hs (h ▸ hl)
  refine ⟨⟨insert s S.D, Function.update S.R s H, ?_, ?_, ?_, ?_⟩, rfl⟩
  · intro l hl
    rcases Finset.mem_insert.mp hl with rfl | hl
    · simpa using hH
    · rw [Function.update_of_ne (hNeInProof l hl)]
      exact sizeInProof_2 (S.small l hl) hn
  · intro l hl
    rcases Finset.mem_insert.mp hl with rfl | hl
    · simpa using hx
    · rw [Function.update_of_ne (hNeInProof l hl)]
      exact S.zero l hl
  · apply matrixNeZero_73
    intro w hw0 mulLeAdd
    have hw' : (fun l => w l - w s * v s l) = 0 := by
      refine rEqZero_7 x S.D S.R S.jacobian _ (fun l hl => ?_) (fun i hi => ?_)
      · by_cases hls : l = s
        · subst hls
          simp [hvs.1 l hs]
        · have hl' : l ∉ insert s S.D := by simp [hls, hl]
          simp [hw0 l hl', hvs.1 l hl, Ne.symm hls]
      · have h1 := mulLeAdd i (Finset.mem_insert_of_mem hi)
        rw [Function.update_of_ne (hNeInProof i hi)] at h1
        have h2 := hvs.2 i hi
        simp only [mul_sub, Finset.sum_sub_distrib, h1, zero_sub, neg_eq_zero]
        rw [show ∑ l, aeval x (pderiv l (S.R i)) * (w s * v s l) =
            w s * ∑ l, v s l * aeval x (pderiv l (S.R i)) by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring, h2, mul_zero]
    have hw : ∀ l, w l = w s * v s l := fun l => sub_eq_zero.mp (congrFun hw' l)
    have hs0 : w s = 0 := by
      have h1 := mulLeAdd s (Finset.mem_insert_self s S.D)
      simp only [Function.update_self] at h1
      have h2 : w s * ∑ l, v s l * aeval x (pderiv l H) = 0 := by
        rw [← h1, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by rw [hw l]; ring
      exact (mul_eq_zero.mp h2).resolve_right hderiv
    funext l
    rw [hw l, hs0, zero_mul]
    rfl
  · intro l hl hβ l' hl'
    rcases Finset.mem_insert.mp hl with rfl | hl
    · simp only [Function.update_self] at hl'
      exact hbase hβ l' hl'
    · rw [Function.update_of_ne (hNeInProof l hl)] at hl'
      exact S.base l hl hβ l' hl'

end Arithmetic.TangentFormHeights
