module

public import P.SzpiroConjecture.LSeriesBounds.QualitativeNaturalAbcCondition

@[expose] public section

namespace Corollaries

open AbcStatement Real

section Pairing

variable {G : Type*} [AddCommGroup G] {h : G → ℝ}

private lemma valueEqZero_404
    (hparImpl : ∀ x y : G, h (x + y) + h (x - y) = 2 * h x + 2 * h y) : h 0 = 0 := by
  have := hparImpl 0 0
  simp only [add_zero, sub_zero] at this
  linarith

private lemma addIdentity_291
    (hparImpl : ∀ x y : G, h (x + y) + h (x - y) = 2 * h x + 2 * h y) (x y z : G) :
    h (x + y + z) = h (x + y) + h (y + z) + h (x + z) - h x - h y - h z := by
  have p2 := hparImpl (x + y) z
  have p3Impl := hparImpl (x + z) y
  have primrecGtPair := hparImpl x (y - z)
  have primrecGt := hparImpl y z
  rw [show x + z + y = x + y + z by abel, show x + z - y = x - y + z by abel] at p3Impl
  rw [show x + (y - z) = x + y - z by abel, show x - (y - z) = x - y + z by abel] at primrecGtPair
  linarith

private lemma sumIdentity_199
    (hparImpl : ∀ x y : G, h (x + y) + h (x - y) = 2 * h x + 2 * h y) {k : ℕ} (v : Fin k → ℤ)
    (P : Fin k → G) (z : G) :
    h ((∑ i, v i • P i) + z) - h (∑ i, v i • P i) - h z =
      ∑ i, (v i : ℝ) * (h (P i + z) - h (P i) - h z) := by
  let φ : G →+ ℝ := AddMonoidHom.mk' (fun x => h (x + z) - h x - h z) fun x y => by
    have := addIdentity_291 hparImpl x y z
    linarith
  have := map_sum φ (fun i => v i • P i) Finset.univ
  simp only [map_zsmul, zsmul_eq_mul] at this
  exact this

private lemma sumIdentity_201
    (hparImpl : ∀ x y : G, h (x + y) + h (x - y) = 2 * h x + 2 * h y) {k : ℕ} (v : Fin k → ℤ)
    (P : Fin k → G) :
    h (∑ i, v i • P i) =
      ∑ i, ∑ j, (h (P i + P j) - h (P i) - h (P j)) / 2 * (v i : ℝ) * (v j : ℝ) := by
  have h0 := valueEqZero_404 hparImpl
  have extInProof_4 := hparImpl (∑ i, v i • P i) (∑ i, v i • P i)
  rw [sub_self, h0] at extInProof_4
  have e1 := sumIdentity_199 hparImpl v P (∑ i, v i • P i)
  have e2 : ∀ i, h (P i + ∑ i, v i • P i) - h (P i) - h (∑ i, v i • P i) =
      ∑ j, (v j : ℝ) * (h (P j + P i) - h (P j) - h (P i)) := by
    intro i
    have := sumIdentity_199 hparImpl v P (P i)
    rw [add_comm (P i)]
    linarith
  have logbInProof_3 : 2 * h (∑ i, v i • P i) =
      ∑ i, ∑ j, (h (P i + P j) - h (P i) - h (P j)) * (v i : ℝ) * (v j : ℝ) := by
    rw [show 2 * h (∑ i, v i • P i) = h ((∑ i, v i • P i) + ∑ i, v i • P i) -
      h (∑ i, v i • P i) - h (∑ i, v i • P i) by linarith, e1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [e2 i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [add_comm (P j) (P i)]
    ring
  have hExpBound_9 : ∑ i, ∑ j, (h (P i + P j) - h (P i) - h (P j)) / 2 * (v i : ℝ) * (v j : ℝ) =
      (∑ i, ∑ j, (h (P i + P j) - h (P i) - h (P j)) * (v i : ℝ) * (v j : ℝ)) / 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hExpBound_9]
  linarith

end Pairing

private lemma powLeProd {k : ℕ} (a : Fin k → ℝ) {μ : ℝ} (hμ : 0 ≤ μ)
    (ha : ∀ l, μ ≤ a l) (l : Fin k) : a l * μ ^ (k - 1) ≤ ∏ m, a m := by
  rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ l)]
  have hcard : (Finset.univ.erase l).card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin]
  refine mul_le_mul_of_nonneg_left ?_ (hμ.trans (ha l))
  rw [← hcard, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => hμ) fun m _ => ha m

private lemma notIsOfFinAddOrder {G : Type*} [AddCommGroup G] {k : ℕ} {P : Fin k → G}
    (hP : LinearIndependent ℤ P) {v : Fin k → ℤ} (hvImpl : v ≠ 0) :
    ¬ IsOfFinAddOrder (∑ i, v i • P i) := by
  intro ht
  obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ht
  have hsum : ∑ i, ((n : ℤ) * v i) • P i = 0 := by
    simp_rw [mul_smul, ← Finset.smul_sum, natCast_zsmul]
    exact hnx
  have hzeroImpl := Fintype.linearIndependent_iff.mp hP _ hsum
  refine hvImpl (funext fun i => ?_)
  rcases mul_eq_zero.mp (hzeroImpl i) with h | h
  · exact absurd h (by exact_mod_cast hn.ne')
  · exact h

theorem logMulPos_5 : CorollariesCondition_106 := by
  intro hEqInProof_42 hparImpl primeCondition_27 hIsHermitianEqMatrix k
  obtain ⟨_, _, hBaseChangeIdentity_3⟩ := hEqInProof_42
  obtain ⟨c, hc, hl⟩ := primeCondition_27
  have hμ₀ : 0 < c * log 2 := mul_pos hc (log_pos one_lt_two)
  refine ⟨(4 / 3 : ℝ) ^ (k * (k - 1) / 2) / (c * log 2) ^ (k - 1), ?_⟩
  intro W hΔ hminImpl P hP
  obtain ⟨A₀, B₀, e, hdisc, hred, -, carrierInProof_15⟩ := hBaseChangeIdentity_3 W hΔ hminImpl
  have hBaseChange_2 : ∀ x y,
      limUnderAtTop_3 (W.baseChange ℚ) (x + y) + limUnderAtTop_3 (W.baseChange ℚ) (x - y) =
      2 * limUnderAtTop_3 (W.baseChange ℚ) x + 2 * limUnderAtTop_3 (W.baseChange ℚ) y := by
    intro x y
    simp only [carrierInProof_15, map_add, map_sub]
    exact hparImpl A₀ B₀ hdisc (e x) (e y)
  have hsize : log 2 ≤ logCurveHeight A₀ B₀ := by
    unfold logCurveHeight
    exact log_le_log two_pos (le_max_right _ _)
  have hμ : c * log 2 ≤ c * logCurveHeight A₀ B₀ := mul_le_mul_of_nonneg_left hsize hc.le
  have hBaseChange : ∀ v : Fin k → ℤ, v ≠ 0 →
      c * logCurveHeight A₀ B₀ ≤ limUnderAtTop_3 (W.baseChange ℚ) (∑ i, v i • P i) := by
    intro v hvImpl
    rw [carrierInProof_15]
    refine hl A₀ B₀ hdisc hred _ fun ht => notIsOfFinAddOrder hP hvImpl ?_
    have ht' : IsOfFinAddOrder (e (∑ i, v i • P i)) := ht
    exact (Function.Injective.isOfFinAddOrder_iff (f := e.toAddMonoidHom) e.injective).mp ht'
  let matrixInProof_20 : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j =>
    (limUnderAtTop_3 (W.baseChange ℚ) (P i + P j) - limUnderAtTop_3 (W.baseChange ℚ) (P i) -
      limUnderAtTop_3 (W.baseChange ℚ) (P j)) / 2
  have hform : ∀ v : Fin k → ℤ, ∑ i, ∑ j, matrixInProof_20 i j * (v i : ℝ) * (v j : ℝ) =
      limUnderAtTop_3 (W.baseChange ℚ) (∑ i, v i • P i) := by
    intro v
    rw [sumIdentity_201 hBaseChange_2 v P]
    rfl
  have hsymm : matrixInProof_20.IsSymm := by
    ext i j
    simp only [matrixInProof_20, Matrix.transpose_apply, Matrix.of_apply, add_comm (P i) (P j)]
    ring
  obtain ⟨U, hU⟩ := hIsHermitianEqMatrix k matrixInProof_20 (c * logCurveHeight A₀ B₀) hsymm (hμ₀.trans_le hμ)
    fun v hvImpl => (hBaseChange v hvImpl).trans_eq (hform v).symm
  let Q : Fin k → (W.baseChange ℚ).toAffine.Point := fun l =>
    ∑ i, (U : Matrix (Fin k) (Fin k) ℤ) l i • P i
  have mulLeAdd : ∀ l, (fun i => (U : Matrix (Fin k) (Fin k) ℤ) l i) ≠ 0 := by
    intro l hl
    have hz : ∀ i, (U : Matrix (Fin k) (Fin k) ℤ) l i = 0 := fun i => congrFun hl i
    have h1 : ((U : Matrix (Fin k) (Fin k) ℤ) *
        ((U⁻¹ : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ)) l l = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply_eq]
    rw [Matrix.mul_apply] at h1
    simp [hz] at h1
  have hQ : ∀ l, c * logCurveHeight A₀ B₀ ≤ limUnderAtTop_3 (W.baseChange ℚ) (Q l) :=
    fun l => hBaseChange _ (mulLeAdd l)
  have hprodImpl : ∀ l, limUnderAtTop_3 (W.baseChange ℚ) (Q l) * (c * logCurveHeight A₀ B₀) ^ (k - 1) ≤
      (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * matrixInProof_20.det := by
    intro l
    refine (powLeProd (fun m => limUnderAtTop_3 (W.baseChange ℚ) (Q m))
      (hμ₀.trans_le hμ).le hQ l).trans ?_
    exact (Finset.prod_congr rfl fun m _ => (hform _).symm).trans_le hU
  have hback : ∀ i,
      P i = ∑ l, ((U⁻¹ : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ) i l • Q l := by
    intro i
    have hinv : ∀ m, ∑ l, ((U⁻¹ : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ) i l *
        (U : Matrix (Fin k) (Fin k) ℤ) l m = if i = m then 1 else 0 := by
      intro m
      rw [← Matrix.mul_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_apply]
    simp only [Q, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, hinv, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  refine ⟨Q, le_antisymm ?_ ?_, fun l => ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [hback i]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · have hreg : canonicalHeightsPoly (W.baseChange ℚ) P = matrixInProof_20.det := rfl
    rw [hreg, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hμ₀ _)]
    calc limUnderAtTop_3 (W.baseChange ℚ) (Q l) * (c * log 2) ^ (k - 1)
        ≤ limUnderAtTop_3 (W.baseChange ℚ) (Q l) * (c * logCurveHeight A₀ B₀) ^ (k - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hμ₀.le hμ _)
            ((hμ₀.trans_le hμ).le.trans (hQ l))
      _ ≤ _ := hprodImpl l

end Corollaries
