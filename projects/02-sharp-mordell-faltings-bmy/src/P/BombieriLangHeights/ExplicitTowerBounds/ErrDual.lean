module
public import P.BombieriLangHeights.ExplicitTowerBounds.JLeFinrank
import P.BombieriLangHeights.ExplicitTowerBounds.HgHgg

@[expose] public section

noncomputable section
namespace Arithmetic.TowerFactorials
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.SchemeSetting Arithmetic.CompleteVarieties
  Arithmetic.ExplicitHeights Arithmetic.DivisorialModels
open Arithmetic.ExplicitHeights.LiftLangCondition (pairInProof_3 algOfSize boundedDegree_9 pointEq logNonneg)

namespace LiftLangCondition_2

theorem maxLeAdd {g s : ℕ} {G : ℕ → ℕ} (hG : lamInProof (g + 1) G) (hs : G^[(2 * G (G g) + 1) * G g] g ≤ s) :
    2 * G (G g) * (4 * g + 2) ≤ s := by
  have h1 := hG.add_memInProof g
  have h2 := hG.add_memInProof (G g)
  have hx : G (G g) ≤ g + 1 + G^[2] g := Nat.le_add_left _ _
  have hy : 4 * g + 2 ≤ g + 1 + G^[2] g := by
    change 4 * g + 2 ≤ g + 1 + G (G g)
    omega
  have h3 := hG.addLeMax_3 hx hy
  have h4 : G^[2 + 1] g ≤ G^[(2 * G (G g) + 1) * G g] g :=
    hG.powBoundInProof_6 ((show 2 + 1 ≤ G g by omega).trans (Nat.le_mul_of_pos_left _ (by omega))) le_rfl
  have h5 : 2 * G (G g) * (4 * g + 2) ≤ 4 * (G (G g) * (4 * g + 2) + G (G g) + (4 * g + 2) + 1) := by
    nlinarith [Nat.zero_le (G (G g) * g)]
  exact h5.trans (h3.trans (h4.trans hs))

end LiftLangCondition_2

theorem errDual : TowerFactorials.LiftLangCondition_2 := by
  intro hS s N e err hC hErrBound errInProof_16 g P T m f hB hQ hind F _ _ y hy
  obtain ⟨G, hG, errInProof_14, hHG, toBlocksInProof_2, hs⟩ := hC g
  have hK := LiftLangCondition_2.maxLeAdd hG hs
  have hmgImpl : m ≤ g := by have := hB.2.1; omega
  rcases Dual.jLeFinrank hS errInProof_16 hB hQ F y hy with hE | ⟨b, δ, z, hδ, hT, hD, hB', hF', hzy, hz⟩
  · exact Or.inl hE
  right
  subst hzy
  have hA := (errInProof_14 g (pairInProof_3 P b) T m 0 _ _ hT hB' hD).1
  have hMvPolynomialEqZero : G (G g) ≤ s g := le_trans (by nlinarith) hK
  have hDerivativeIdentity_2 : g ≤ G g := by have := hG.add_memInProof g; omega
  have linearIndependentInProof_55 : AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / δ ^ m / (f 0 / δ ^ m) := by
    simpa only [div_div_div_cancel_right₀ (pow_ne_zero m hδ)] using hind
  have optionEquivLeftInProof_7 : logHeight (z.val ∘ P.x) ≤
      G (G g) * (finrank ℚ F + logHeight (z.val ∘ fun i => f i / δ ^ m)) :=
    toBlocksInProof_2 (G g) (pairInProof_3 P b) T (fun i => f i / δ ^ m) hT (boundedDegree_9 hDerivativeIdentity_2 hB.1) hA linearIndependentInProof_55 F z
      (fun x hx => hz.specIdentity x (algOfSize hMvPolynomialEqZero hx))
  have hL0Impl := logNonneg F
  have hE0 := hErrBound g (finrank ℚ F) _ hL0Impl
  have inlInr : 0 ≤ Real.log ((N g : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hd0Impl : (0 : ℝ) < finrank ℚ F := by linarith
  have ht := PairLiftTheory.valueNonneg_40 P (z.val ∘ P.x)
  have listHeightLog : 0 ≤ logHeight (z.val ∘ P.x) / finrank ℚ F := div_nonneg (logHeight_nonneg _) hd0Impl.le
  have detFinThree_13 : 0 ≤ err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F := div_nonneg hE0 hd0Impl.le
  have k1Impl : (2 * G (G g) * m : ℝ) ≤ s g := by exact_mod_cast (show 2 * G (G g) * m ≤ s g by nlinarith)
  have k2Impl : (4 * G (G g) : ℝ) ≤ s g := by exact_mod_cast (show 4 * G (G g) ≤ s g by nlinarith)
  have k3 : (2 * G (G g) * (4 * m + 2) : ℝ) ≤ s g := by
    exact_mod_cast (show 2 * G (G g) * (4 * m + 2) ≤ s g by nlinarith)
  have hA0Impl : (0 : ℝ) ≤ G (G g) := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) ≤ s g := Nat.cast_nonneg _
  have key : logHeight (z.val ∘ P.x) / finrank ℚ F ≤ 2 * G (G g) * (1 + m * P.heightOneSpectrumValuation (z.val ∘ P.x) +
      (m * err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F + (4 * m + 2) * Real.log ((N g : ℕ) : ℝ) +
        1)) := by
    have e1 : logHeight (z.val ∘ P.x) / finrank ℚ F ≤
        G (G g) + G (G g) * (logHeight (z.val ∘ fun i => f i / δ ^ m) / finrank ℚ F) := by
      rw [div_le_iff₀ hd0Impl]
      calc logHeight (z.val ∘ P.x) ≤ _ := optionEquivLeftInProof_7
        _ = (G (G g) + G (G g) * (logHeight (z.val ∘ fun i => f i / δ ^ m) / finrank ℚ F)) * finrank ℚ F := by
          rw [add_mul, mul_assoc, div_mul_cancel₀ _ hd0Impl.ne']
          ring
    by_cases h0 : (fun i => f i / δ ^ m) = 0
    · have hv0Impl : z.val 0 = 0 := by
        rw [pointEq z z.A.zero_mem]
        exact map_zero z.φ
      have hX : (z.val ∘ fun i => f i / δ ^ m) = 0 := by
        funext i
        change z.val (f i / δ ^ m) = 0
        rw [show f i / δ ^ m = 0 from congrFun h0 i, hv0Impl]
      rw [hX, logHeight_zero, zero_div, mul_zero, add_zero] at e1
      have c1 : 0 ≤ (m : ℝ) * P.heightOneSpectrumValuation (z.val ∘ P.x) := mul_nonneg (Nat.cast_nonneg _) ht
      have c2 : 0 ≤ (m : ℝ) * err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) hE0) hd0Impl.le
      have c3Impl : 0 ≤ (4 * m + 2 : ℝ) * Real.log ((N g : ℕ) : ℝ) := mul_nonneg (by positivity) inlInr
      nlinarith
    have hH : logHeight (z.val ∘ fun i => f i / δ ^ m) / finrank ℚ F ≤ m * P.heightOneSpectrumValuation (z.val ∘ P.x) +
        (((0 : ℕ) : ℝ) + 1 / (((2 * G (G g) : ℕ) : ℝ) + 1)) * (logHeight (z.val ∘ P.x) / finrank ℚ F) +
          (m * err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F +
            (4 * m + 2) * Real.log ((N g : ℕ) : ℝ) + 1) :=
      hHG g (2 * G (G g)) (s g) (N g) _ (pairInProof_3 P b) T m 0 _ _ hT hB' hD hF' h0 hs F z hz
    push_cast at hH
    have hasCompactSupportInProof_5 : (G (G g) : ℝ) * (0 + 1 / (2 * G (G g) + 1)) ≤ 1 / 2 := by
      rw [zero_add, mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    have e2 := mul_le_mul_of_nonneg_left hH hA0Impl
    have e3Impl := mul_le_mul_of_nonneg_right hasCompactSupportInProof_5 listHeightLog
    nlinarith
  beta_reduce
  have f1 := mul_le_mul_of_nonneg_right k1Impl ht
  have f2 := mul_le_mul_of_nonneg_right k3 inlInr
  have f3Impl : (2 * G (G g) * m : ℝ) * (err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F) ≤
      s g * (err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F) := mul_le_mul_of_nonneg_right k1Impl detFinThree_13
  have f4 : (m : ℝ) * err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F =
      m * (err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F) := mul_div_assoc _ _ _
  rw [f4] at key
  nlinarith

end Arithmetic.TowerFactorials
