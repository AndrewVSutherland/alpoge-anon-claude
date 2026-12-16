module
public import P.EffectiveFunctionFields.EffectiveCommutativeAlgebra.Matrix2
public import P.EffectiveFunctionFields.EffectiveCommutativeAlgebra.MvPolynomial3

@[expose] public section

noncomputable section

namespace Arithmetic.EffectiveAlgebra

open MvPolynomial Matrix Polynomial Fintype

variable {k : Type} [Field k] {n : ℕ} {ι : Type}

def mvPolynomialInProof_30 (D : ℕ) (z : ι × Fin D → MvPolynomial (Fin n) k) : ι → MvPolynomial (Fin (n + 1)) k :=
  fun i => (finSuccEquiv k n).symm (monomialInProof_8 D z i)

theorem finSuccEquivIdentity_4 (D : ℕ) (z : ι × Fin D → MvPolynomial (Fin n) k) (i : ι) :
    finSuccEquiv k n (mvPolynomialInProof_30 D z i) = monomialInProof_8 D z i := by
  simp [mvPolynomialInProof_30]

theorem mvPolynomialEqZero_78 (D : ℕ) : mvPolynomialInProof_30 D (0 : ι × Fin D → MvPolynomial (Fin n) k) = 0 := by
  funext i
  simp [mvPolynomialInProof_30, valueEqZero_756]

theorem mvPolynomialIdentity_463 (D : ℕ) (z w : ι × Fin D → MvPolynomial (Fin n) k) :
    mvPolynomialInProof_30 D (z + w) = mvPolynomialInProof_30 D z + mvPolynomialInProof_30 D w := by
  funext i
  simp [mvPolynomialInProof_30, monomialIdentity_40]

theorem mvPolynomialEqFinSuccEquiv (D : ℕ) (ρ : MvPolynomial (Fin n) k) (z : ι × Fin D → MvPolynomial (Fin n) k) :
    mvPolynomialInProof_30 D (ρ • z) = (finSuccEquiv k n).symm (Polynomial.C ρ) • mvPolynomialInProof_30 D z := by
  funext i
  simp [mvPolynomialInProof_30, monomialIdentity_30]

theorem mvPolynomialLeAdd_14 {D B : ℕ} {z : ι × Fin D → MvPolynomial (Fin n) k}
    (hz : ∀ p, (z p).totalDegree ≤ B) (i : ι) : (mvPolynomialInProof_30 D z i).totalDegree ≤ D + B := by
  refine (finSuccEquivLeNatDegree _ B fun s => ?_).trans
    (Nat.add_le_add_right (Polynomial.natDegree_le_of_degree_le (monomialLtD D z i).le) B)
  rw [monomialIdentity_29]
  split_ifs
  · exact hz _
  · simp

theorem mvPolynomialEqY_2 {D : ℕ} {y : ι → MvPolynomial (Fin (n + 1)) k}
    (hy : ∀ i, (finSuccEquiv k n (y i)).degree < D) :
    mvPolynomialInProof_30 D (supportInProof D fun i => finSuccEquiv k n (y i)) = y := by
  funext i
  simp only [mvPolynomialInProof_30]
  rw [monomialEqY hy]
  simp

variable [Fintype ι]

theorem finSuccEquivIdentity_5 {μ : Type} (c : Matrix μ ι (MvPolynomial (Fin (n + 1)) k))
    (u : ι → MvPolynomial (Fin (n + 1)) k) (m : μ) :
    finSuccEquiv k n ((c *ᵥ u) m) = (c.map (finSuccEquiv k n) *ᵥ fun i => finSuccEquiv k n (u i)) m := by
  simp [Matrix.mulVec, dotProduct, map_sum, map_mul]

omit [Fintype ι] in
theorem finSuccEquivLeE_3 {μ : Type} {c : Matrix μ ι (MvPolynomial (Fin (n + 1)) k)} {E : ℕ}
    (hc : ∀ m i, (c m i).totalDegree ≤ E) (m : μ) (i : ι) : (c.map (finSuccEquiv k n) m i).natDegree ≤ E := by
  rw [Matrix.map_apply, natDegree_finSuccEquiv]
  exact (degreeOf_le_totalDegree _ _).trans (hc m i)

theorem mvPolynomialIdentity_584 {μ : Type} {c : Matrix μ ι (MvPolynomial (Fin (n + 1)) k)} {D E : ℕ}
    (hc : ∀ m i, (c m i).totalDegree ≤ E) (z : ι × Fin D → MvPolynomial (Fin n) k) :
    c *ᵥ mvPolynomialInProof_30 D z = mvPolynomialInProof_30 (D + E) (matrixInProof_217 D E (c.map (finSuccEquiv k n)) *ᵥ z) := by
  funext m
  apply (finSuccEquiv k n).injective
  rw [finSuccEquivIdentity_5, finSuccEquivIdentity_4]
  simp only [finSuccEquivIdentity_4]
  rw [monomialIdentity_26 (finSuccEquivLeE_3 hc)]

theorem finSuccEquivEqSupport {μ : Type} {c : Matrix μ ι (MvPolynomial (Fin (n + 1)) k)}
    {D E : ℕ} (hc : ∀ m i, (c m i).totalDegree ≤ E) {y : ι → MvPolynomial (Fin (n + 1)) k}
    (hy : ∀ i, (finSuccEquiv k n (y i)).degree < D) :
    matrixInProof_217 D E (c.map (finSuccEquiv k n)) *ᵥ supportInProof D (fun i => finSuccEquiv k n (y i)) =
      supportInProof (D + E) (fun m => finSuccEquiv k n ((c *ᵥ y) m)) := by
  rw [matrixEqSupport (finSuccEquivLeE_3 hc) hy]
  congr 1
  funext m
  rw [finSuccEquivIdentity_5]

omit [Fintype ι] in
theorem finSuccEquivLeE_2 {μ : Type} {c : Matrix μ ι (MvPolynomial (Fin (n + 1)) k)} {D E : ℕ}
    (hc : ∀ m i, (c m i).totalDegree ≤ E) (p : μ × Fin (D + E)) (q : ι × Fin D) :
    (matrixInProof_217 D E (c.map (finSuccEquiv k n)) p q).totalDegree ≤ E := by
  unfold matrixInProof_217
  split_ifs
  · exact (finSuccEquivLeTotalDegree_2 _ _).trans (hc _ _)
  · simp

theorem powBoundInProof_1775 {t s g : ℕ} (ht : t ≤ g) (hs : s ≤ g) :
    t * (g ^ 2 + g ^ 2) + s * g ^ 2 ≤ 10 * (g + 1) ^ 3 := by
  have h1 : t * (g ^ 2 + g ^ 2) ≤ g * (g ^ 2 + g ^ 2) := Nat.mul_le_mul_right _ ht
  have h2 : s * g ^ 2 ≤ g * g ^ 2 := Nat.mul_le_mul_right _ hs
  have h3 : g ^ 3 ≤ (g + 1) ^ 3 := Nat.pow_le_pow_left (Nat.le_succ g) 3
  have h4 : g * (g ^ 2 + g ^ 2) + g * g ^ 2 = 3 * g ^ 3 := by ring
  omega

theorem powBoundInProof_1462 (g : ℕ) : g ^ 2 + g ^ 2 ≤ 10 * (g + 1) ^ 3 := by
  have h1 : g ^ 2 ≤ (g + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ g) 2
  have h2 : (g + 1) ^ 2 ≤ (g + 1) ^ 3 := Nat.pow_le_pow_right (Nat.succ_pos g) (by norm_num)
  omega

theorem powBoundHcard (hdivImpl : MvPolynomialCoeffCondition_5) {β : ℕ → ℕ} (hβ : InfiniteMatrixCondition n β) [Infinite k] {μ : Type}
    [Fintype μ] [DecidableEq ι] {g : ℕ} (A : Matrix μ ι (MvPolynomial (Fin (n + 1)) k))
    (hι : card ι ≤ g) (T : Finset ι) (Δ : MvPolynomial (Fin (n + 1)) k)
    (a : Matrix T μ (MvPolynomial (Fin (n + 1)) k))
    (hΔ : Δ.coeff (Finsupp.single 0 Δ.totalDegree) ≠ 0) (hTotalDegreeLePow_2 : Δ.totalDegree ≤ g ^ 2)
    (ha : ∀ i m, (a i m).totalDegree ≤ g ^ 2) (hc : ∀ i j, ((a * A) i j).totalDegree ≤ g ^ 2)
    (hdiag : ∀ i j : T, (a * A) i j = if i = j then Δ else 0)
    (hkerImpl : ∀ x, (a * A) *ᵥ x = 0 → A *ᵥ x = 0) :
    SubmoduleSpanCondition_22 A (β (10 * (g + 1) ^ 3) + 10 * (g + 1) ^ 3) := by
  classical
  have hG := powBoundInProof_1462 g
  have hcard : card (T × Fin (g ^ 2 + g ^ 2)) + card (ι × Fin (g ^ 2)) ≤ 10 * (g + 1) ^ 3 := by
    simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
    exact powBoundInProof_1775 ((Finset.card_le_univ T).trans hι) hι
  have aevalElim_16 := hβ (10 * (g + 1) ^ 3) k (T × Fin (g ^ 2 + g ^ 2)) (ι × Fin (g ^ 2))
    (matrixInProof_217 (g ^ 2) (g ^ 2) ((a * A).map (finSuccEquiv k n))) hcard
    (fun p q => (finSuccEquivLeE_2 hc p q).trans (by omega))
  constructor
  · intro x hx
    have hcx : (a * A) *ᵥ x = 0 := by rw [← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
    obtain ⟨y, hy, hHspanHdiag, hspanImpl⟩ := qEqNatDegree hdivImpl hΔ hdiag hTotalDegreeLePow_2 hc x 0 (fun i => by simp) hcx
    have hy0 : matrixInProof_217 (g ^ 2) (g ^ 2) ((a * A).map (finSuccEquiv k n)) *ᵥ
        supportInProof (g ^ 2) (fun i => finSuccEquiv k n (y i)) = 0 := by
      rw [finSuccEquivEqSupport hc hHspanHdiag, hy]
      funext p
      simp [supportInProof]
    have hmem := aevalElim_16.1 _ hy0
    have hsub : {v | (a * A) *ᵥ v = 0 ∧ ∀ i, (v i).totalDegree ≤ g ^ 2} ⊆
        {v | A *ᵥ v = 0 ∧ ∀ i, (v i).totalDegree ≤ β (10 * (g + 1) ^ 3) + 10 * (g + 1) ^ 3} :=
      fun v hvImpl => ⟨hkerImpl v hvImpl.1, fun i => (hvImpl.2 i).trans (by omega)⟩
    rw [← sub_add_cancel x y]
    refine add_mem (Submodule.span_mono hsub hspanImpl) ?_
    rw [← mvPolynomialEqY_2 hHspanHdiag]
    generalize supportInProof (g ^ 2) (fun i => finSuccEquiv k n (y i)) = w at hmem ⊢
    induction hmem using Submodule.span_induction with
    | mem w hw =>
      refine Submodule.subset_span ⟨hkerImpl _ ?_, fun i => (mvPolynomialLeAdd_14 hw.2 i).trans (by omega)⟩
      rw [mvPolynomialIdentity_584 hc, hw.1, mvPolynomialEqZero_78]
    | zero => rw [mvPolynomialEqZero_78]; exact Submodule.zero_mem _
    | add w w' _ _ h h' => rw [mvPolynomialIdentity_463]; exact add_mem h h'
    | smul ρ w _ h => rw [mvPolynomialEqFinSuccEquiv]; exact Submodule.smul_mem _ _ h
  · intro x e hxe
    have hab : ∀ i, ((a *ᵥ (A *ᵥ x)) i).totalDegree ≤ e + g ^ 2 := by
      intro i
      show (∑ m, a i m * (A *ᵥ x) m).totalDegree ≤ e + g ^ 2
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => (totalDegree_mul _ _).trans ?_)
      have := ha i m
      have := hxe m
      omega
    have blowupInProof : ∀ i : T, ∃ q r, (a *ᵥ (A *ᵥ x)) i = Δ * q + r ∧
        q.totalDegree ≤ ((a *ᵥ (A *ᵥ x)) i).totalDegree ∧ r.totalDegree ≤ ((a *ᵥ (A *ᵥ x)) i).totalDegree ∧
        (r = 0 ∨ r.degreeOf 0 < Δ.totalDegree) := fun i => hdivImpl k n Δ _ hΔ
    choose q r hqr hq hr hr0 using blowupInProof
    set Q : ι → MvPolynomial (Fin (n + 1)) k := fun j => if h : j ∈ T then q ⟨j, h⟩ else 0 with hQ
    have hBoundedDegreeIdentity_3 : (a * A) *ᵥ Q = fun i => Δ * q i := by
      funext i
      rw [univIdentity_43 hdiag,
        Finset.sum_eq_zero fun j hj => by simp [hQ, (Finset.mem_filter.mp hj).2], add_zero]
      simp [hQ]
    have hcx : (a * A) *ᵥ x = a *ᵥ (A *ᵥ x) := (Matrix.mulVec_mulVec x a A).symm
    have hPadicNormEqHk : (a * A) *ᵥ (x - Q) = r := by
      rw [Matrix.mulVec_sub, hcx, hBoundedDegreeIdentity_3]
      funext i
      simp only [Pi.sub_apply]
      rw [hqr i]
      ring
    obtain ⟨y, hy, hHspanHdiag, -⟩ := qEqNatDegree hdivImpl hΔ hdiag hTotalDegreeLePow_2 hc (x - Q) r
      (fun i => finSuccEquivLtN (hr0 i)) hPadicNormEqHk
    have hrhs : ∀ p, ((matrixInProof_217 (g ^ 2) (g ^ 2) ((a * A).map (finSuccEquiv k n)) *ᵥ
        supportInProof (g ^ 2) (fun i => finSuccEquiv k n (y i))) p).totalDegree ≤ e + g ^ 2 := by
      intro p
      rw [finSuccEquivEqSupport hc hHspanHdiag, hy]
      simp only [supportInProof]
      exact (finSuccEquivLeTotalDegree_2 _ _).trans ((hr p.1).trans (hab p.1))
    obtain ⟨z, hz, hCoeffMembership_2⟩ := aevalElim_16.2 _ (e + g ^ 2) hrhs
    have hAlgebraMapLeT : (a * A) *ᵥ mvPolynomialInProof_30 (g ^ 2) z = r := by
      rw [mvPolynomialIdentity_584 hc, hz, finSuccEquivEqSupport hc hHspanHdiag, hy]
      refine mvPolynomialEqY_2 fun i => (finSuccEquivLtN (hr0 i)).trans_le ?_
      exact_mod_cast hTotalDegreeLePow_2.trans (Nat.le_add_right _ _)
    refine ⟨Q + mvPolynomialInProof_30 (g ^ 2) z, ?_, fun i => ?_⟩
    · have h0 : (a * A) *ᵥ (Q + mvPolynomialInProof_30 (g ^ 2) z - x) = 0 := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_add, hAlgebraMapLeT, hBoundedDegreeIdentity_3, hcx]
        funext i
        simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply]
        rw [hqr i]
        ring
      have h1 := hkerImpl _ h0
      rw [Matrix.mulVec_sub, sub_eq_zero] at h1
      exact h1
    · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · simp only [hQ]
        split_ifs with h
        · exact (hq _).trans ((hab _).trans (by omega))
        · simp
      · exact (mvPolynomialLeAdd_14 hCoeffMembership_2 i).trans (by omega)

end Arithmetic.EffectiveAlgebra
