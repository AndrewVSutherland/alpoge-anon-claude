module
public import P.ThetaIntegralModels.UniformCechExactness.ArithmeticAbelianHeightsCondition

@[expose] public section

universe u

namespace Arithmetic.AbelianHeights.UniformCechExactness

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

variable {ι B : Type*} [CommRing B]

private lemma homogeneousComponentIdentity_23 {φ ψ : MvPolynomial ι B} {n m : ℕ}
    (hφ : φ.IsHomogeneous n) (h : n ≤ m) :
    homogeneousComponent m (φ * ψ) = φ * homogeneousComponent (m - n) ψ := by
  rw [← decomposition.decompose'_apply, ← decomposition.decompose'_apply]
  exact DirectSum.coe_decompose_mul_of_left_mem_of_le (homogeneousSubmodule ι B) hφ h

private lemma homogeneousComponentEqZero_2 {φ ψ : MvPolynomial ι B} {n m : ℕ}
    (hφ : φ.IsHomogeneous n) (h : m < n) : homogeneousComponent m (φ * ψ) = 0 := by
  rw [← decomposition.decompose'_apply]
  exact DirectSum.coe_decompose_mul_of_left_mem_of_not_le (homogeneousSubmodule ι B) hφ
    (not_le.2 h)

private noncomputable def submoduleMvPolynomial_17 (e : ℤ) : Submodule B (MvPolynomial ι B) :=
  if 0 ≤ e then homogeneousSubmodule ι B e.toNat else ⊥

private lemma degreeEqTwist (C : RankTwistDiffVertexData ι B) {j : ℕ} {d : ℤ}
    {v : Fin (C.rank j) → MvPolynomial ι B} :
    v ∈ C.iteratedPreimage j d ↔ ∀ l, v l ∈ submoduleMvPolynomial_17 (d - C.twist j l) := by
  simp [RankTwistDiffVertexData.iteratedPreimage, submoduleMvPolynomial_17, Submodule.mem_pi]

private lemma isHomogeneousToNat {e : ℤ} {p : MvPolynomial ι B}
    (hp : p ∈ submoduleMvPolynomial_17 e) (he : 0 ≤ e) : p.IsHomogeneous e.toNat := by
  simpa [submoduleMvPolynomial_17, he] using hp

private lemma pEqZero_42 {e : ℤ} {p : MvPolynomial ι B}
    (hp : p ∈ submoduleMvPolynomial_17 e) (he : e < 0) : p = 0 := by
  simpa [submoduleMvPolynomial_17, not_le.2 he] using hp

private lemma mulMemSub {a p : MvPolynomial ι B} {s t d : ℤ}
    (ha : a ≠ 0 → ∃ n : ℕ, (n : ℤ) = s - t ∧ a.IsHomogeneous n)
    (hp : p ∈ submoduleMvPolynomial_17 (d - s)) : a * p ∈ submoduleMvPolynomial_17 (d - t) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  obtain ⟨n, hn, hna⟩ := ha ha0
  rcases lt_or_ge (d - s) 0 with hs | hs
  · simp [pEqZero_42 hp hs]
  have hpe := isHomogeneousToNat hp hs
  have ht : 0 ≤ d - t := by omega
  simp only [submoduleMvPolynomial_17, ht, ↓reduceIte, mem_homogeneousSubmodule]
  convert hna.mul hpe using 1
  omega

private lemma diffMemIteratedPreimage (C : RankTwistDiffVertexData ι B) (j : ℕ) {d : ℤ}
    {v : Fin (C.rank (j + 1)) → MvPolynomial ι B} (hvImpl : v ∈ C.iteratedPreimage (j + 1) d) :
    (C.diff j).mulVec v ∈ C.iteratedPreimage j d := by
  rw [degreeEqTwist] at hvImpl ⊢
  intro k
  rw [Matrix.mulVec, dotProduct]
  exact Submodule.sum_mem _ fun l _ ↦ mulMemSub (C.homogeneous j k l) (hvImpl l)

private lemma diffEqV (C : RankTwistDiffVertexData ι B) (j : ℕ) {d : ℤ}
    {v : Fin (C.rank (j + 1)) → MvPolynomial ι B} (hvImpl : v ∈ C.iteratedPreimage (j + 1) d)
    {u : Fin (C.rank (j + 2)) → MvPolynomial ι B} (hu : (C.diff (j + 1)).mulVec u = v) :
    ∃ u' ∈ C.iteratedPreimage (j + 2) d, (C.diff (j + 1)).mulVec u' = v := by
  classical
  set u' : Fin (C.rank (j + 2)) → MvPolynomial ι B := fun l ↦
    if 0 ≤ d - C.twist (j + 2) l then homogeneousComponent (d - C.twist (j + 2) l).toNat (u l)
    else 0
  have hmem : u' ∈ C.iteratedPreimage (j + 2) d := by
    rw [degreeEqTwist]
    intro l
    by_cases hl : 0 ≤ d - C.twist (j + 2) l
    · simp only [u', hl, ↓reduceIte, submoduleMvPolynomial_17, mem_homogeneousSubmodule]
      exact homogeneousComponent_isHomogeneous _ _
    · simp only [u', hl, ↓reduceIte]
      exact zero_mem _
  refine ⟨u', hmem, funext fun k ↦ ?_⟩
  have zMod_270 := (degreeEqTwist C).1 hvImpl k
  have hwk := (degreeEqTwist C).1 (diffMemIteratedPreimage C (j + 1) hmem) k
  rcases lt_or_ge (d - C.twist (j + 1) k) 0 with hk | hk
  · rw [pEqZero_42 hwk hk, pEqZero_42 zMod_270 hk]
  rw [← homogeneousComponent_eq_self (isHomogeneousToNat zMod_270 hk), ← hu]
  simp only [Matrix.mulVec, dotProduct, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rcases eq_or_ne (C.diff (j + 1) k l) 0 with h0 | h0
  · simp [h0]
  obtain ⟨n, hn, existsDenCast⟩ := C.homogeneous (j + 1) k l h0
  replace hn : (n : ℤ) = C.twist (j + 2) l - C.twist (j + 1) k := hn
  rcases lt_or_ge (d - C.twist (j + 1) k).toNat n with hlt | hle
  · have hl : ¬0 ≤ d - C.twist (j + 2) l := by omega
    rw [homogeneousComponentEqZero_2 existsDenCast hlt]
    simp only [u', hl, ↓reduceIte, mul_zero]
  · have hl : 0 ≤ d - C.twist (j + 2) l := by omega
    rw [homogeneousComponentIdentity_23 existsDenCast hle]
    simp only [u', hl, ↓reduceIte]
    congr 3
    omega

theorem arithmeticAbelianHeights_214 : IteratedPreimageDiffCondition_2.{u} := by
  intro ι B _ _ C j
  refine ⟨fun d v hvImpl ↦ diffMemIteratedPreimage C j hvImpl, fun d₀ ↦ ⟨fun h d hd v hvImpl hv0Impl ↦ ?_, ?_⟩⟩
  · obtain ⟨u, hu⟩ := h d hd v hvImpl hv0Impl
    exact diffEqV C j hvImpl hu
  · intro h d hd v hvImpl hv0Impl
    obtain ⟨u, -, hu⟩ := h d hd v hvImpl hv0Impl
    exact ⟨u, hu⟩

end Arithmetic.AbelianHeights.UniformCechExactness
