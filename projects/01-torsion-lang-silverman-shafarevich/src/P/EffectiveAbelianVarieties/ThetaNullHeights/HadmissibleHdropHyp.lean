import P.EffectiveAbelianVarieties.ThetaNullHeights.LiftConditionLiftCondition
import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
import P.EffectiveAbelianVarieties.ThetaNullHeights.ArithmeticCondition

noncomputable section
namespace Arithmetic.AbelianHeights.ThetaNullHeight
open MvPolynomial Arithmetic.V.EffectiveForm NumberField Height Module Fintype ExplicitAbelianVarieties QExpansionSystems
open scoped Nat

namespace LiftConditionLiftCondition_8

variable {G : ℕ → ℕ}

theorem liftInProof_30 (h : ValuationCondition G) {a : ℕ} (ha : 0 < a) : Lift G^[a] G^[a * 99] :=
  ⟨h.iterate ha, fun b => by rw [Function.iterate_mul]⟩

theorem powBoundInProof_38 {G' : ℕ → ℕ} (hJImpl : ClosedConditionDimCondition 1 G G') {m : ℕ} (hm : m ≤ 10 ^ 9) (b : ℕ) :
    G^[m] b ≤ G' b :=
  (hJImpl.1.powLeJump_2 (hJImpl.1.up (hm.trans (hJImpl.1.powBoundInProof_54 b)) (by norm_num))).trans (hJImpl.2 b)

theorem xLePow_4 (h : ValuationCondition G) {x b : ℕ} (hx : x ≤ b) (i : ℕ) : x ≤ G^[i] b :=
  hx.trans (h.bLePow i b)

theorem subgroupIffMatrix {M₁ : ℕ → ℕ → ℕ} {N : ℕ → ℕ} {g n M : ℕ} (h₁ : 0 < M₁ g n) (hM : 0 < M)
    (hd : factorialInProof_114 M₁ N g n ∣ M) : M₁ g n ∣ M ∧ 4 ∣ M ∧ factorialInProof g ≤ M ∧
      4 * (128 * 4 ^ g * (n + 1) * (g + 1)! * N g) ≤ M := by
  have hle := Nat.le_of_dvd hM hd
  unfold factorialInProof_114 at hd hle
  refine ⟨(dvd_mul_right _ _).trans hd, ((dvd_mul_right 4 _).trans (dvd_mul_left _ _)).trans hd, ?_⟩
  have := Nat.le_mul_of_pos_left (4 * (factorialInProof g + 128 * 4 ^ g * (n + 1) * (g + 1)! * N g)) h₁
  generalize 128 * 4 ^ g * (n + 1) * (g + 1)! * N g = T at this hle ⊢
  generalize M₁ g n * (4 * (factorialInProof g + T)) = Z at this hle
  omega

end LiftConditionLiftCondition_8

open LiftConditionLiftCondition_8 in
theorem hadmissibleHdropHyp : LiftConditionLiftCondition_8 := by
  intro logHeightInProof_9 hFUImpl hSubmoduleLeM hVC hadmissible M₁ N hdropHyp logMax_19
  refine ⟨fun g n hg => ⟨Nat.mul_pos (hdropHyp g n hg).1 (by unfold factorialInProof; positivity),
    fun M hM hd => (hdropHyp g n hg).2 M hM ((dvd_mul_right _ _).trans hd)⟩, fun G G' hJImpl => ?_⟩
  have h := hJImpl.1
  have L₀ : Lift G G^[99] := ⟨h, fun _ => le_rfl⟩
  have L₁ : Lift G^[99] G^[99 * 99] := liftInProof_30 h (by norm_num)
  have hF := logHeightInProof_9 G G^[99] L₀
  have hS := hadmissible G G^[99] L₀
  refine ⟨fun g n hg => ⟨Nat.mul_pos (hdropHyp g n hg).1 (by unfold factorialInProof; positivity), ?_⟩,
    fun g n hg => ⟨Nat.mul_pos (hdropHyp g n hg).1 (by unfold factorialInProof; positivity), ?_⟩⟩
  · intro M hM hd τ hτ L _ _ i y hy s D boundedDegree_140
    obtain ⟨-, h₄, hslImpl, -⟩ := subgroupIffMatrix (hdropHyp g n hg).1 hM hd
    rcases Nat.eq_zero_or_pos (D * (g + 1) + 2 * s) with hk | hk
    · have hs : s = 0 := by omega
      have hD : D = 0 := by
        have : D * (g + 1) = 0 := by omega
        simpa using this
      subst hs hD
      refine ⟨L, inferInstance, inferInstance, Algebra.id L, i, 1, RingHom.ext fun _ => rfl,
        ⟨1, funext fun q => by simp [evalCexpMvPolynomial]⟩, ?_⟩
      unfold logHeightFinrank_3
      simp only [logHeight_one, Module.finrank_self, Nat.cast_one, div_one]
      exact add_nonneg (mul_nonneg (by positivity) (logHeight_nonneg y)) (by positivity)
    · obtain ⟨L', _, _, _, i', w, hi, hw, hh⟩ := hFUImpl G^[99] G^[99 * 99] L₁ hF g M (D * (g + 1) + 2 * s)
        (M ^ (g * D)) (G^[99] (g + M + s + D)) _ _ hslImpl h₄ hk ((hVC g M hM h₄).2 s D) ((hS g M hM).2 s D)
        τ hτ L i y hy
      refine ⟨L', _, _, _, i', w, hi, hw, hh.trans (add_le_add (le_of_eq (by push_cast; ring))
        (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)))⟩
      have k₁ : D * (g + 1) + 2 * s ≤ G^[99] (g + n + M) :=
        h.up (h.add_memInProof (h.mulLeMax (xLePow_4 h (by omega) 3)
          (h.add_memInProof (xLePow_4 h (by omega) 2) (Arithmetic.AckermannBounds.PairFilterLogUpdateCommData.xLePow_5 h (by norm_num) (by norm_num))))
          (h.mulLeMax (Arithmetic.AckermannBounds.PairFilterLogUpdateCommData.xLePow_5 h (by norm_num) (by norm_num)) (xLePow_4 h (by omega) 3)))
          (by norm_num)
      have k₂ : G^[99] (g + M + s + D) ≤ G^[99] (g + n + M) := h.powLeSize le_rfl (by omega)
      have k₃ : g + M + (D * (g + 1) + 2 * s) + G^[99] (g + M + s + D) ≤ G^[101] (g + n + M) :=
        h.add_memInProof (h.up (h.add_memInProof (xLePow_4 h (by omega) 99) k₁) (by norm_num)) (h.up k₂ (by norm_num))
      exact_mod_cast (h.powBoundInProof_32 (99 * 99) k₃).trans (powBoundInProof_38 hJImpl (by norm_num) _)
  · intro M hM hd τ hτ L _ _ i y hy
    obtain ⟨-, h₄, hslImpl, hN⟩ := subgroupIffMatrix (hdropHyp g n hg).1 hM hd
    have expInProof_151 := logMax_19 g M (by
      have : N g ≤ 128 * 4 ^ g * (n + 1) * (g + 1)! * N g :=
        Nat.le_mul_of_pos_left _ (by positivity)
      omega) h₄
    have hTendstoGtLog : 4 ^ g * (n + 1 : ℝ) * (4 * (N g / M ^ 2 : ℝ)) < Real.pi / (32 * ((g + 1)! : ℝ)) := by
      have hM' : (0 : ℝ) < M := by exact_mod_cast hM
      have hf : (0 : ℝ) < ((g + 1)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
      have hQ : ((128 * 4 ^ g * (n + 1) * (g + 1)! * N g : ℕ) : ℝ) ≤ (M : ℝ) ^ 2 := by
        exact_mod_cast (by omega : 128 * 4 ^ g * (n + 1) * (g + 1)! * N g ≤ M).trans
          (Nat.le_self_pow two_ne_zero M)
      push_cast at hQ
      rw [lt_div_iff₀ (by positivity)]
      have e₁ : 4 ^ g * (n + 1 : ℝ) * (4 * (N g / M ^ 2 : ℝ)) * (32 * ((g + 1)! : ℝ)) =
          128 * 4 ^ g * (n + 1 : ℝ) * ((g + 1)! : ℝ) * N g / M ^ 2 := by
        field_simp
        ring
      rw [e₁]
      calc _ ≤ (1 : ℝ) := (div_le_one (by positivity)).2 hQ
        _ < Real.pi := by linarith [Real.pi_gt_three]
    obtain ⟨hNeInProof, hlowImpl⟩ := hSubmoduleLeM G^[99] G^[99 * 99] L₁ hF g M (g + 2) (M ^ g) (G^[99] (g + M)) _
      (matrixDetSubtype M) hslImpl h₄ (by omega) (hVC g M hM h₄).1 (hS g M hM).1 n _ expInProof_151 hTendstoGtLog τ hτ
    intro D
    refine ⟨hNeInProof, fun w hw => ?_⟩
    refine (le_of_eq (by push_cast; ring)).trans ((hlowImpl L i y w hy hw).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))))
    have k₁ : g + 2 ≤ G^[99] (g + n + M) :=
      h.up (i := 1) ((by omega : g + 2 ≤ g + n + M + 2).trans (h.addBound_4 _)) (by norm_num)
    have k₂ : G^[99] (g + M) ≤ G^[99] (g + n + M) := h.powLeSize le_rfl (by omega)
    have k₃ : g + M + (g + 2) + G^[99] (g + M) + n ≤ G^[102] (g + n + M) :=
      h.add_memInProof (h.add_memInProof (h.add_memInProof (xLePow_4 h (by omega) 99) k₁) (h.up k₂ (by norm_num)))
        (xLePow_4 h (by omega) 101)
    exact_mod_cast (h.powBoundInProof_32 (99 * 99) k₃).trans (powBoundInProof_38 hJImpl (by norm_num) _)

end Arithmetic.AbelianHeights.ThetaNullHeight
