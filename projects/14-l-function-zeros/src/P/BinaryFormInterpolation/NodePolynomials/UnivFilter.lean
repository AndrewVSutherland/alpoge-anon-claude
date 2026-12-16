module
public import P.BinaryFormInterpolation.NodePolynomials.NodeSub

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation.CompEqSumLeftXPowCompTheory

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial ArtinLSeries.NodeInterpolation.NodePrimesTheory

variable {A : ArithmeticGaussianGeometry} {k : ℕ} (F : NodeInjInjectiveNodeData A k)

def univFilter_50 (b : ℕ) (m : Fin k) : ℤ[X] :=
  ∏ w ∈ (Finset.univ : Finset (Fin k)).filter (fun w => w < m), (Polynomial.X - Polynomial.C (F.node w)) ^ b

theorem univFilterLtE (b : ℕ) {e' e : ℕ} (he : e' + k * b ≤ e) (m : Fin k) (j : ℕ) (hj : j < e') :
    (univFilter_50 F b m).natDegree + j < e := by
  have h1 : (univFilter_50 F b m).natDegree ≤ k * b := by
    unfold univFilter_50
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => b) fun w _ => ?_).trans ?_
    · exact (Polynomial.natDegree_pow_le_of_le b (Polynomial.natDegree_X_sub_C_le (F.node w))).trans
        (Nat.mul_one b).le
    · rw [Finset.sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right b ((Finset.card_le_univ _).trans (Fintype.card_fin k).le)
  calc (univFilter_50 F b m).natDegree + j < k * b + e' := Nat.add_lt_add_of_le_of_lt h1 hj
    _ = e' + k * b := Nat.add_comm _ _
    _ ≤ e := he

theorem coeffEqPolynomial_7 (c : ℤ) (b N : ℕ) (f : ℤ[X]) (hf : f.natDegree < N) (a : Fin b) :
    ∑ n : Fin N, matrixInProof_304 c b N a n * f.coeff n = (f.comp (Polynomial.X + Polynomial.C c)).coeff a := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_over_range' _ (fun n => by simp) N hf,
    Polynomial.finset_sum_coeff, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow]
  simp only [matrixInProof_304, Matrix.of_apply]
  ring

theorem matrixEqPolynomial_4 (q : ℤ[X]) (b : ℕ) {e' e : ℕ}
    (hq : ∀ i : Fin e', (q * Polynomial.X ^ (i : ℕ)).natDegree < e) (j : Fin b) (v : Fin k) (i : Fin e') :
    (F.matrixInProof_231 b e * polyMulMatrix q e' e) (j, v) i =
      ((q * Polynomial.X ^ (i : ℕ)).comp (Polynomial.X + Polynomial.C (F.node v))).coeff j := by
  rw [Matrix.mul_apply, ← coeffEqPolynomial_7 (F.node v) b e _ (hq i) j]
  rfl

theorem univFilterLtE_2 (b : ℕ) {e' e : ℕ} (he : e' + k * b ≤ e) (m : Fin k) (i : Fin e') :
    (univFilter_50 F b m * Polynomial.X ^ (i : ℕ)).natDegree < e := by
  have h1 := univFilterLtE F b he m i i.2
  have h2 : (univFilter_50 F b m * Polynomial.X ^ (i : ℕ)).natDegree ≤ (univFilter_50 F b m).natDegree + i := by
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_X_pow]
  omega

theorem univFilterIdentity_12 (b : ℕ) (m : Fin k) :
    (univFilter_50 F b m).comp (Polynomial.X + Polynomial.C (F.node m)) = univFilter_17 F b m := by
  unfold univFilter_50 univFilter_17
  rw [Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
    Polynomial.C_sub]
  ring

theorem polynomialEqRange_6 (c : ℤ) (D P : ℤ[X])
    (polynomialInProof_117 : D.comp (Polynomial.X + Polynomial.C c) = P) (b i j : ℕ) (hj : j < b) :
    ((D * Polynomial.X ^ i).comp (Polynomial.X + Polynomial.C c)).coeff j =
      ∑ r ∈ Finset.range b, (P * Polynomial.X ^ r).coeff j * (((i.choose r : ℕ) : ℤ) * c ^ (i - r)) := by
  rw [Polynomial.mul_comp, polynomialInProof_117, Polynomial.X_pow_comp, mul_comm P, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hsub : Finset.range (j + 1) ⊆ Finset.range b := fun x hx => by
    have := Finset.mem_range.1 hx
    exact Finset.mem_range.2 (by omega)
  rw [← Finset.sum_subset hsub ?_]
  · refine Finset.sum_congr rfl fun r hr => ?_
    have hr' := Finset.mem_range.1 hr
    rw [Polynomial.coeff_X_add_C_pow, Polynomial.coeff_mul_X_pow', if_pos (by omega)]
    ring
  · intro r _ hr
    have hr' : ¬ r < j + 1 := fun h => hr (Finset.mem_range.2 h)
    rw [Polynomial.coeff_mul_X_pow', if_neg (by omega), zero_mul]

theorem lowEqZero_5 (b : ℕ) {e' e : ℕ} (he : e' + k * b ≤ e) (m : Fin k) :
    low (Fin b) m * F.matrixInProof_231 b e * polyMulMatrix (univFilter_50 F b m) e' e = 0 := by
  rw [Matrix.mul_assoc]
  ext ⟨j, v⟩ i
  simp only [low, Matrix.diagonal_mul, Matrix.zero_apply]
  rw [matrixEqPolynomial_4 F _ b (univFilterLtE_2 F b he m) j v i]
  split_ifs with hvImpl
  · rw [one_mul]
    have hRangeNotMem : (Polynomial.X - Polynomial.C (F.node v)) ^ b ∣ univFilter_50 F b m :=
      Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hvImpl⟩)
    have hX : (Polynomial.X : ℤ[X]) ^ b ∣
        (univFilter_50 F b m * Polynomial.X ^ (i : ℕ)).comp (Polynomial.X + Polynomial.C (F.node v)) := by
      obtain ⟨s, hs⟩ := hRangeNotMem
      rw [hs, mul_assoc, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
        Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right]
      exact dvd_mul_right _ _
    exact (Polynomial.X_pow_dvd_iff.1 hX) j j.2
  · rw [zero_mul]

theorem matrixIdentity_795 (b : ℕ) {e' e : ℕ} (he : e' + k * b ≤ e) (m : Fin k) :
    matrixInProof_358 (Fin b) m * F.matrixInProof_231 b e * polyMulMatrix (univFilter_50 F b m) e' e =
      polyMulMatrix (univFilter_17 F b m) b b * matrixInProof_304 (F.node m) b e' := by
  rw [Matrix.mul_assoc]
  ext j i
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [matrixInProof_358, selImpl, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [matrixEqPolynomial_4 F _ b (univFilterLtE_2 F b he m) j m i,
    polynomialEqRange_6 (F.node m) _ _ (univFilterIdentity_12 F b m) b i j j.2, Finset.sum_range]
  rfl

end ArtinLSeries.NodeInterpolation.CompEqSumLeftXPowCompTheory
