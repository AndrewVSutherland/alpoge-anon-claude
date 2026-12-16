import P.FixedDegreeWittMethod.InfinitePlaceShapes.ArithmeticFixedDegreeCondition2
import P.ArithmeticVariants.ExplicitTowerBounds.ExistsEtaleChart

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Arithmetic.RelativeForm Arithmetic.RelativeForm.NumberFieldMatrixCondition_4

namespace NumberFieldInfinitePlaceCondition_6
variable {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι]

def matrixInProof_286 (i₀ : ι) (e : ι → ℤ) (u : F) : Matrix ι ι F :=
  Matrix.updateCol 1 i₀ fun l => if l = i₀ then u / e i₀ else -(e l : F) / e i₀

theorem matrixEqAdd_14 (i₀ : ι) (a t : ι → F) (l : ι) :
    (Matrix.updateCol (1 : Matrix ι ι F) i₀ a).mulVec t l = (if l = i₀ then 0 else t l) + a l * t i₀ := by
  simp only [Matrix.mulVec, dotProduct, Matrix.updateCol_apply, Matrix.one_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    Finset.sum_congr rfl (g := fun k => if l = k then t k else 0) fun k hk => by
      simp [Finset.ne_of_mem_erase hk], Finset.sum_ite_eq]
  by_cases h : l = i₀ <;> simp [h, add_comm]

theorem matrixEqOne_25 {i₀ : ι} {e : ι → ℤ} {u : F} (he : (e i₀ : F) ≠ 0) (hu : u ≠ 0) :
    Matrix.updateCol (1 : Matrix ι ι F) i₀ (fun l => (e l : F) / u) * matrixInProof_286 i₀ e u = 1 := by
  ext i j
  change (Matrix.updateCol (1 : Matrix ι ι F) i₀ _).mulVec (fun k => matrixInProof_286 i₀ e u k j) i = _
  rw [matrixEqAdd_14]
  by_cases hj : j = i₀
  · subst hj
    by_cases hi : i = j
    · subst hi
      simp [matrixInProof_286]
      field_simp
    · simp [matrixInProof_286, hi]
      field_simp
      ring
  · have hj' : i₀ ≠ j := Ne.symm hj
    by_cases hi : i = i₀ <;> simp [matrixInProof_286, hi, hj, hj', Matrix.one_apply]

variable [NumberField F]

theorem orderEqK {w : FinitePlace F} {y u : F} {k : ℤ} (hy : y ≠ 0) (hu : u ≠ 0)
    (onePosFinrank : order w u = 1) (h₁ : w (y * u ^ (-k)) ≤ 1) (h₂ : w (u ^ k / y) ≤ 1) : order w y = k := by
  have hL := logIdealPos w
  have pyImpl : 0 < w y := FinitePlace.pos_iff.2 hy
  have pu : 0 < w u := FinitePlace.pos_iff.2 hu
  rw [map_mul, map_zpow₀] at h₁
  rw [map_div₀, map_zpow₀] at h₂
  have a₁ := Real.log_nonpos (by positivity) h₁
  have a₂ := Real.log_nonpos (by positivity) h₂
  rw [Real.log_mul pyImpl.ne' (by positivity), Real.log_zpow, logEqVAdd w hy, logEqVAdd w hu, onePosFinrank] at a₁
  rw [Real.log_div (by positivity) pyImpl.ne', Real.log_zpow, logEqVAdd w hy, logEqVAdd w hu, onePosFinrank] at a₂
  push_cast at a₁ a₂
  have b₁ : (k : ℝ) ≤ order w y := le_of_mul_le_mul_right (by linarith) hL
  have b₂ : (order w y : ℝ) ≤ k := le_of_mul_le_mul_right (by linarith) hL
  exact_mod_cast le_antisymm b₂ b₁

theorem idealIdentity_62 {w : FinitePlace F} {u : F} (hu : u ≠ 0) (onePosFinrank : order w u = 1) :
    w u = ((Ideal.absNorm w.maximalIdeal.asIdeal : ℕ) : ℝ)⁻¹ := by
  have pu : 0 < w u := FinitePlace.pos_iff.2 hu
  have filterIdentity : (0 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℕ) :=
    Nat.cast_pos.2 (lt_trans one_pos (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal))
  have h := logEqVAdd w hu
  rw [onePosFinrank, Int.cast_one, one_mul, logIdeal_10, ← Real.log_inv] at h
  exact Real.log_injOn_pos pu (inv_pos.2 filterIdentity) h

end NumberFieldInfinitePlaceCondition_6
open NumberFieldInfinitePlaceCondition_6

theorem infinitePlaceKind : NumberFieldInfinitePlaceCondition_6 := by
  intro F ι _ _ _ _ K D W x J u infinitePlaceInProof κ₁ S hx hK w
  obtain ⟨hu, -, h₁, -⟩ := hK
  obtain ⟨⟨-, -, hValueNeZero_21⟩, -, hS, huw, hexpImpl, honeImpl⟩ := h₁ w
  have minimalPeriodInProof := (hu false).1
  by_cases hk : (κ₁ w).kind = 1
  · have he : ((κ₁ w).e (κ₁ w).i₀ : F) ≠ 0 := Int.cast_ne_zero.2 (hValueNeZero_21 hk)
    obtain ⟨onePosFinrank, hwe⟩ := honeImpl hk
    have hM := matrixEqOne_25 he minimalPeriodInProof
    show (matrixInProof_138 (κ₁ w) (u false)).det ≠ 0 ∧ _
    simp only [matrixInProof_138, hk, ↓reduceIte, Matrix.inv_eq_right_inv hM]
    refine ⟨?_, fun i l => ?_, fun hw => absurd (hS hw) (by simp [hk]), fun v hvImpl => ?_⟩
    · exact right_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hM, Matrix.det_one])
    · simp only [matrixInProof_286, Matrix.updateCol_apply]
      split_ifs with hl hi
      · rw [map_div₀, hwe, div_one]
        exact huw
      · rw [show -((κ₁ w).e i : F) = ((-(κ₁ w).e i : ℤ) : F) by push_cast; rfl, map_div₀, hwe, div_one]
        exact oneBound_27 w _
      · rw [Matrix.one_apply]
        split_ifs <;> simp
    · set y : ι → F := fun l => v l / x l
      set t := (matrixInProof_286 (κ₁ w).i₀ (κ₁ w).e (u false)).mulVec y
      have hy : ∀ l, y l = (if l = (κ₁ w).i₀ then 0 else t l) + (κ₁ w).e l / u false * t (κ₁ w).i₀ := by
        intro l
        rw [← matrixEqAdd_14 (κ₁ w).i₀ (fun l => ((κ₁ w).e l : F) / u false) t l]
        simp only [t, Matrix.mulVec_mulVec, hM, Matrix.one_mulVec]
      refine ⟨t (κ₁ w).i₀ / u false, ?_, fun l => ?_⟩
      · rw [map_div₀, idealIdentity_62 minimalPeriodInProof onePosFinrank, div_inv_eq_mul]
        exact le_trans (mul_le_mul_of_nonneg_right (hvImpl _) (Nat.cast_nonneg _)) (one_mul _).le
      · have ho : order w (x l) = (κ₁ w).e l :=
          orderEqK (hx l) minimalPeriodInProof onePosFinrank (hexpImpl l).1 (by simpa [hk] using (hexpImpl l).2)
        rw [ho]
        change w (y l - _) ≤ 1
        rw [hy l, show ∀ a b c d : F, a + b / c * d - d / c * b = a by intros; ring]
        split_ifs
        · simp
        · exact hvImpl l
  · have h1 : matrixInProof_138 (κ₁ w) (u false) = 1 := by simp [matrixInProof_138, hk]
    simp only [h1]
    refine ⟨by simp, fun i l => ?_, fun _ => trivial, fun v hvImpl => ⟨0, by simp, fun l => by simpa using hvImpl l⟩⟩
    rw [Matrix.one_apply]
    split_ifs <;> simp

end Arithmetic.FixedDegree
