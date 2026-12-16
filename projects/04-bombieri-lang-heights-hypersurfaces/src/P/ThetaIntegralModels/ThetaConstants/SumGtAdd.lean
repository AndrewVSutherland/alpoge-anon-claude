module
public import P.ThetaIntegralModels.ThetaConstants.MultisetMatrix2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

private def matrixInProof_851 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 1, 1, 1; 1, 1, -1, -1; 1, -1, 1, -1; 1, -1, -1, 1]

private lemma matrixIdentity_1024 (i k : Fin 4) :
    matrixInProof_215 i k = (matrixInProof_851 i k : ℝ) / 2 := by
  fin_cases i <;> fin_cases k <;> norm_num [matrixInProof_215, matrixInProof_851]

private lemma sumEqMatrix_9 (v : Fin 4 → ℤ) (i : Fin 4) :
    ∑ k, matrixInProof_215 i k * (v k : ℝ) = ((∑ k, matrixInProof_851 i k * v k : ℤ) : ℝ) / 2 := by
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [matrixIdentity_1024]
  ring

private def toNatInProof_10 (n : Fin 4 → Fin g → ℤ) (j : Fin g) : Fin 2 :=
  ⟨((∑ k, n k j) % 2).toNat, by omega⟩

private lemma toNatEqSum (n : Fin 4 → Fin g → ℤ) (j : Fin g) :
    ((toNatInProof_10 n j : ℕ) : ℤ) = (∑ k, n k j) % 2 := by
  show (((∑ k, n k j) % 2).toNat : ℤ) = _
  omega

private def evenInProof_8 : Set (Fin 4 → Fin g → ℤ) :=
  {m | ∀ j, Even (∑ i, m i j)}

private def matrixInProof_913 (n : Fin 4 → Fin g → ℤ) : Fin 4 → Fin g → ℤ :=
  fun i j => (∑ k, matrixInProof_851 i k * n k j - (∑ k, n k j) % 2) / 2

private def matrixInProof_874 (α : Fin g → Fin 2) (m : Fin 4 → Fin g → ℤ) : Fin 4 → Fin g → ℤ :=
  fun k j => (∑ l, matrixInProof_851 k l * m l j) / 2 + if k = 0 then ((α j : ℕ) : ℤ) else 0

private lemma matrixEqAdd_29 (α : Fin g → Fin 2) (m : Fin 4 → Fin g → ℤ)
    (hm : ∀ j, Even (∑ i, m i j)) (i : Fin 4) (j : Fin g) :
    ∑ k, matrixInProof_851 i k * matrixInProof_874 α m k j = 2 * m i j + ((α j : ℕ) : ℤ) := by
  have h := Int.even_iff.mp (hm j)
  rw [Fin.sum_univ_four] at h
  fin_cases i <;> simp [matrixInProof_874, matrixInProof_851, Fin.sum_univ_four] <;> omega

private lemma toNatIdentity_8 (α : Fin g → Fin 2) (m : Fin 4 → Fin g → ℤ)
    (hm : ∀ j, Even (∑ i, m i j)) : toNatInProof_10 (matrixInProof_874 α m) = α := by
  funext j
  have h := Int.even_iff.mp (hm j)
  rw [Fin.sum_univ_four] at h
  have ha := (α j).isLt
  have hs : (∑ k, matrixInProof_874 α m k j) % 2 = ((α j : ℕ) : ℤ) := by
    simp [matrixInProof_874, matrixInProof_851, Fin.sum_univ_four]
    omega
  apply Fin.ext
  show ((∑ k, matrixInProof_874 α m k j) % 2).toNat = (α j : ℕ)
  omega

private lemma matrixIdentity_1206 (n : Fin 4 → Fin g → ℤ) (i : Fin 4) (j : Fin g) :
    2 * matrixInProof_913 n i j + (∑ k, n k j) % 2 = ∑ k, matrixInProof_851 i k * n k j := by
  fin_cases i <;> simp [matrixInProof_913, matrixInProof_851, Fin.sum_univ_four] <;> omega

private lemma evenMatrix (n : Fin 4 → Fin g → ℤ) (j : Fin g) :
    Even (∑ i, matrixInProof_913 n i j) := by
  rw [Int.even_iff]
  simp [matrixInProof_913, matrixInProof_851, Fin.sum_univ_four]
  omega

private lemma nIdentity_62 (n n' : Fin 4 → Fin g → ℤ)
    (h : ∀ i j, ∑ k, matrixInProof_851 i k * n k j = ∑ k, matrixInProof_851 i k * n' k j) : n = n' := by
  funext k j
  have h0 := h 0 j
  have h1 := h 1 j
  have h2 := h 2 j
  have h3 := h 3 j
  simp [matrixInProof_851, Fin.sum_univ_four] at h0 h1 h2 h3
  fin_cases k <;> simp <;> omega

private lemma matrixEqAdd_37 (α : Fin g → Fin 2) (m : Fin 4 → Fin g → ℤ)
    (hm : ∀ j, Even (∑ i, m i j)) (i : Fin 4) (j : Fin g) :
    ∑ k, matrixInProof_215 i k * (matrixInProof_874 α m k j : ℝ) = (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2 := by
  have h := sumEqMatrix_9 (fun k => matrixInProof_874 α m k j) i
  rw [h, matrixEqAdd_29 α m hm]
  push_cast
  ring

private lemma sumEqMatrix_7 (n : Fin 4 → Fin g → ℤ) (i : Fin 4) (j : Fin g) :
    ∑ k, matrixInProof_215 i k * (n k j : ℝ) =
      (matrixInProof_913 n i j : ℝ) + ((toNatInProof_10 n j : ℕ) : ℝ) / 2 := by
  have h := sumEqMatrix_9 (fun k => n k j) i
  rw [h, ← matrixIdentity_1206 n i j,
    show ((toNatInProof_10 n j : ℕ) : ℝ) = (((∑ k, n k j) % 2 : ℤ) : ℝ) by
      rw [← toNatEqSum]; norm_cast]
  push_cast
  ring

private lemma nIdentity_46 (n n' : Fin 4 → Fin g → ℤ)
    (h : ∀ i j, ∑ k, matrixInProof_215 i k * (n k j : ℝ) = ∑ k, matrixInProof_215 i k * (n' k j : ℝ)) :
    n = n' := by
  refine nIdentity_62 n n' fun i j => ?_
  have e := h i j
  have hn := sumEqMatrix_9 (fun k => n k j) i
  have hn' := sumEqMatrix_9 (fun k => n' k j) i
  rw [hn, hn'] at e
  exact_mod_cast (div_left_inj' two_ne_zero).mp e

private lemma sumEqEven (s : Fin g → ℤ) :
    ∑ β : Fin g → Fin 2, (-1 : ℂ) ^ (∑ j, ((β j : ℕ) : ℤ) * s j) =
      if ∀ j, Even (s j) then (2 : ℂ) ^ g else 0 := by
  have hsplit : ∀ β : Fin g → Fin 2, (-1 : ℂ) ^ (∑ j, ((β j : ℕ) : ℤ) * s j) =
      ∏ j, (-1 : ℂ) ^ (((β j : ℕ) : ℤ) * s j) := by
    intro β
    induction (Finset.univ : Finset (Fin g)) using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ (by norm_num), ih]
  have hprodImpl := Finset.prod_univ_sum (fun _ : Fin g => (Finset.univ : Finset (Fin 2)))
    (fun j b => (-1 : ℂ) ^ (((b : ℕ) : ℤ) * s j))
  rw [Fintype.piFinset_univ] at hprodImpl
  simp_rw [hsplit]
  rw [← hprodImpl]
  have htermImpl : ∀ j, ∑ b : Fin 2, (-1 : ℂ) ^ (((b : ℕ) : ℤ) * s j) =
      if Even (s j) then 2 else 0 := by
    intro j
    rw [Fin.sum_univ_two]
    rcases Int.even_or_odd (s j) with hj | hj
    · simp [hj, hj.neg_one_zpow, one_add_one_eq_two]
    · simp [hj.neg_one_zpow, Int.not_even_iff_odd.mpr hj]
  simp_rw [htermImpl]
  split_ifs with h
  · simp [h]
  · simp only [not_forall] at h
    obtain ⟨j, hj⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

private lemma addGt_146 (F : (Fin 4 → Fin g → ℝ) → ℂ) (α : Fin g → Fin 2)
    (hF : Summable fun m : Fin 4 → Fin g → ℤ => F fun i j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2) :
    ((2 : ℂ) ^ g)⁻¹ * ∑ β : Fin g → Fin 2, ∑' m : Fin 4 → Fin g → ℤ,
        (-1 : ℂ) ^ (∑ j, ((β j : ℕ) : ℤ) * ∑ i, m i j) *
          F (fun i j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2) =
      ∑' m : Fin 4 → Fin g → ℤ, evenInProof_8.indicator
        (fun m : Fin 4 → Fin g → ℤ => F fun i j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2) m := by
  classical
  have hs : ∀ β : Fin g → Fin 2, Summable fun m : Fin 4 → Fin g → ℤ =>
      (-1 : ℂ) ^ (∑ j, ((β j : ℕ) : ℤ) * ∑ i, m i j) *
        F (fun i j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2) := by
    intro β
    refine Summable.of_norm ?_
    simpa [norm_mul] using summable_norm_iff.mpr hF
  rw [← Summable.tsum_finsetSum fun β _ => hs β, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [← Finset.sum_mul, sumEqEven (fun j => ∑ i, m i j), Set.indicator_apply]
  simp only [evenInProof_8, Set.mem_ofPred_eq]
  by_cases hm : ∀ j, Even (∑ i, m i j)
  · simp only [hm, implies_true, ↓reduceIte]
    rw [inv_mul_cancel_left₀ (pow_ne_zero _ two_ne_zero)]
  · simp [hm]

private lemma addGt_163 (F : (Fin 4 → Fin g → ℝ) → ℂ) (α : Fin g → Fin 2)
    (hF : Summable fun m : Fin 4 → Fin g → ℤ => F fun i j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2) :
    HasSum (fun n : Fin 4 → Fin g → ℤ => if toNatInProof_10 n = α then
        F (fun i j => ∑ k, matrixInProof_215 i k * (n k j : ℝ)) else 0)
      (∑' m : Fin 4 → Fin g → ℤ, evenInProof_8.indicator
        (fun m : Fin 4 → Fin g → ℤ => F fun i j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2) m) := by
  have h1 := (hF.indicator evenInProof_8).hasSum
  rw [← hasSum_subtype_iff_indicator] at h1
  have hinj : Function.Injective fun m : evenInProof_8 => matrixInProof_874 α m.1 := by
    intro m m' h
    apply Subtype.ext
    funext i j
    have e := matrixEqAdd_37 α m.1 m.2 i j
    rw [show matrixInProof_874 α m.1 = matrixInProof_874 α m'.1 from h,
      matrixEqAdd_37 α m'.1 m'.2 i j] at e
    exact_mod_cast (add_right_cancel e).symm
  refine (hinj.hasSum_iff ?_).mp ?_
  · intro n hn
    rw [ite_eq_right_iff]
    rintro rfl
    refine absurd ?_ hn
    refine ⟨⟨matrixInProof_913 n, evenMatrix n⟩, ?_⟩
    refine nIdentity_46 _ _ fun i j => ?_
    rw [matrixEqAdd_37 _ _ (evenMatrix n), sumEqMatrix_7]
  · convert h1 using 1
    funext m
    simp only [Function.comp_apply]
    simp only [toNatIdentity_8 α m.1 m.2, ↓reduceIte]
    congr 1
    funext i j
    exact matrixEqAdd_37 α m.1 m.2 i j

theorem sumGtAdd (F : (Fin 4 → Fin g → ℝ) → ℂ)
    (hF : ∀ α : Fin g → Fin 2,
      Summable fun m : Fin 4 → Fin g → ℤ => F fun i j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2) :
    ∑' n : Fin 4 → Fin g → ℤ, F (fun i j => ∑ k, matrixInProof_215 i k * n k j) =
      ((2 : ℂ) ^ g)⁻¹ * ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2, ∑' m : Fin 4 → Fin g → ℤ,
        (-1 : ℂ) ^ (∑ j, ((β j : ℕ) : ℤ) * ∑ i, m i j) * F fun i j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2 := by
  classical
  have hL := hasSum_sum fun α (_ : α ∈ Finset.univ) => addGt_163 F α (hF α)
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hL
  rw [hL.tsum_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ => (addGt_146 F α (hF α)).symm

end Arithmetic.AbelianHeights
