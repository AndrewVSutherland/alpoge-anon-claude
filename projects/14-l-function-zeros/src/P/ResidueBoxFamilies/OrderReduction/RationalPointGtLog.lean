module
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxProfiles.RationalPointProperty.IsRatLeDist

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.FamilyOperations.SumMapToListFoldrConsTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ : Type} [Fintype Γ]

theorem distBound_44 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (boxSum s u) (boxSum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold boxSum
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (distBound _ _ _ _).trans (add_le_add le_rfl ih)

theorem rationalPointGtLog {S S₁ δ : ℝ} (hS : 100 ≤ S) (hS₁ : 10 ^ 9 ≤ S₁) (hSBound_8 : S₁ ≤ S) (hδ : 1 / S₁ ≤ δ)
    (hδ₁ : δ ≤ 1) (ω : TotalDegreeRegularCondition) (hΛ : S ^ 140 ≤ ω.Λ) {N : ℕ} (hN : 1 ≤ N) {y : FamImpl w Γ} {R D o : ℝ}
    (hR : N * (R + 1) ≤ S₁) (hD : N * D + N * S₁ ^ 6 * Real.log S ≤ S) (h : RationalPointInProof y R D o) :
    RationalPointInProof (FamImpl.productSubmodules fun _ : Fin N => y) (N * (R + δ)) (N * D + N * S₁ ^ 6 * Real.log S) (N * (o + δ)) := by
  have hS0 : (0 : ℝ) < S := by linarith
  have hMulNonnegIdentity : (0 : ℝ) < S₁ := by linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hValueNonneg : 0 ≤ δ := le_trans (by positivity) hδ
  have differentiableOnEqExp : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  intro X hX
  have singleInProof_50 : ∀ i : Fin N, IsUniformLocal fun o => X o i := fun i =>
    ((iffCardSubmoduleIndep (E := fun i o => X o i)).1 hX).1 i
  have h' : ∀ i : Fin N, ∃ v, IsRat w.d v R D ∧ dist v (y.Y fun o => X o i) ≤ o := fun i => h _ (singleInProof_50 i)
  choose u hu hdu using h'
  have hR0Impl : 0 ≤ R := (hu ⟨0, by omega⟩).range.sizeLePow (subEqOne w.A)
  have hcard : ((Finset.univ : Finset (Fin N)).card : ℝ) ≤ S := by
    rw [Finset.card_univ, Fintype.card_fin]; nlinarith
  have hRS : R ≤ S := by nlinarith
  have hDS : D ≤ S := by
    have h6Impl : 0 ≤ (N : ℝ) * S₁ ^ 6 * Real.log S := by positivity
    rcases le_or_gt 0 D with hD0 | hD0
    · nlinarith
    · linarith
  have hSBound_5 : 1 / S ≤ δ := le_trans (one_div_le_one_div_of_le hMulNonnegIdentity hSBound_8) hδ
  have hValueNonneg_27 : S ^ 70 ≤ ω.Λ := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hΛ
  obtain ⟨v, hvImpl, hRangeNotMem, -⟩ := isRatLeDist_2 w.bGt ω hS hSBound_5 hδ₁ Finset.univ hcard (u := u)
    (R := fun _ => R) (B := fun _ => D) (fun i _ => hu i) (fun _ _ => hRS) (fun _ _ => hDS) hValueNonneg_27
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hvImpl hRangeNotMem
  have h5 : (2 * 10 ^ 5 : ℝ) ≤ S₁ ^ 5 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hS₁ 5)
  have realInProof_33 : (N : ℝ) * R + 1 ≤ S₁ := by nlinarith
  have hFinrankIdentity : 2 * 10 ^ 5 * ((N : ℝ) * R + 1) ≤ S₁ ^ 6 := by
    calc 2 * 10 ^ 5 * ((N : ℝ) * R + 1) ≤ S₁ ^ 5 * S₁ :=
          mul_le_mul h5 realInProof_33 (by positivity) (by positivity)
      _ = S₁ ^ 6 := by ring
  refine ⟨v, hvImpl.mono ?_ ?_, ?_⟩
  · nlinarith
  · have := mul_le_mul_of_nonneg_left hFinrankIdentity (mul_nonneg (by positivity : (0 : ℝ) ≤ N) differentiableOnEqExp)
    nlinarith
  · have hsum : dist (boxSum Finset.univ u) (boxSum Finset.univ fun i : Fin N => y.Y fun o => X o i) ≤ N * o := by
      refine (distBound_44 _ _ _).trans ?_
      calc ∑ i : Fin N, dist (u i) (y.Y fun o => X o i) ≤ ∑ _i : Fin N, o :=
            Finset.sum_le_sum fun i _ => hdu i
        _ = N * o := by simp
    have htriImpl := dist_triangle v (boxSum Finset.univ u) (boxSum Finset.univ fun i : Fin N => y.Y fun o => X o i)
    show dist v (boxSum Finset.univ fun i : Fin N => y.Y fun o => X o i) ≤ N * (o + δ)
    nlinarith

end ArtinLSeries.FamilyOperations.SumMapToListFoldrConsTheory
