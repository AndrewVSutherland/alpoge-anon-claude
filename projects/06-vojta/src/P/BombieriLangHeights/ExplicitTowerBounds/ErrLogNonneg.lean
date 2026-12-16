module
public import P.BombieriLangHeights.ExplicitTowerBounds.JLeFinrank
import P.BombieriLangHeights.ExplicitTowerBounds.HgHgg

@[expose] public section

noncomputable section
namespace Arithmetic.TowerFactorials
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.SchemeSetting Arithmetic.CompleteVarieties
  Arithmetic.ExplicitHeights Arithmetic.DivisorialModels
open Arithmetic.ExplicitHeights.LiftLangCondition (pairInProof_3 algOfSize pointEq algebraMapInProof_2 mvPolynomialIdentity_16 logHeightBound_4
  logNonneg)

namespace LiftLangCondition

theorem gLeTower {g s : ℕ} {G : ℕ → ℕ} (hG : lamInProof (g + 1) G) (hs : G^[(2 * G (G g) + 1) * G g] g ≤ s) :
    G^[(g + 1) * G g] g ≤ s ∧ G (G g) ≤ s := by
  have h1 := hG.add_memInProof g
  have h2 := hG.add_memInProof (G g)
  refine ⟨(hG.powBoundInProof_6 (Nat.mul_le_mul_right _ (by omega)) le_rfl).trans hs, ?_⟩
  have h3 : G^[2] g ≤ G^[(2 * G (G g) + 1) * G g] g :=
    hG.powBoundInProof_6 ((show 2 ≤ G g by omega).trans (Nat.le_mul_of_pos_left _ (by omega))) le_rfl
  exact h3.trans hs

end LiftLangCondition

theorem errLogNonneg : TowerFactorials.LiftLangCondition := by
  intro hS s N e err hC hErrBound errInProof_16 g P T m k r f p q hB hF _ hq F _ _ y hy
  obtain ⟨G, hG, errInProof_14, hHG, -, hs⟩ := hC g
  obtain ⟨hsj, hss⟩ := LiftLangCondition.gLeTower hG hs
  have hmgImpl : m ≤ g := by have := hB.2.1; omega
  have hL0Impl := logNonneg F
  have hE0 := hErrBound g (finrank ℚ F) _ hL0Impl
  have inlInr : 0 ≤ Real.log ((N g : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have differentiableOnEqExp : (4 * m + 2 : ℝ) * Real.log ((N g : ℕ) : ℝ) ≤ (4 * g + 2 : ℝ) * Real.log ((N g : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right (by have : (m : ℝ) ≤ g := (by exact_mod_cast hmgImpl); linarith) inlInr
  have hAlgebraMapBound_7 : (0 : ℝ) ≤ m * err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) hE0) (Nat.cast_nonneg _)
  by_cases hf : f = 0
  · right
    have hzeroImpl : (fun i => aeval y (p i)) = 0 := funext fun i => hy _ (by rw [← hq i, hf, Pi.zero_apply, mul_zero])
    rw [hzeroImpl, logHeight_zero, zero_div]
    have h1 := PairLiftTheory.valueNonneg_40 P y
    have h2 : (0 : ℝ) ≤ (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) :=
      mul_nonneg (by positivity) (div_nonneg (logHeight_nonneg y) (Nat.cast_nonneg _))
    have h3 : (0 : ℝ) ≤ m * P.heightOneSpectrumValuation y := mul_nonneg (Nat.cast_nonneg _) h1
    have h4 : (0 : ℝ) ≤ (4 * g + 2 : ℝ) * Real.log ((N g : ℕ) : ℝ) := mul_nonneg (by positivity) inlInr
    beta_reduce
    linarith
  rcases Dual.jLeFinrank hS errInProof_16 hB hF F y hy with hE | ⟨b, δ, z, hδ, hT, hD, hB', hF', hzy, hz⟩
  · exact Or.inl hE
  right
  subst hzy
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hf
  have hf₀ : f i₀ / δ ^ m ≠ 0 := div_ne_zero hi₀ (pow_ne_zero _ hδ)
  have hf' : (fun i => f i / δ ^ m) ≠ 0 := fun h => hf₀ (congrFun h i₀)
  have hH : logHeight (z.val ∘ fun i => f i / δ ^ m) / finrank ℚ F ≤ m * P.heightOneSpectrumValuation (z.val ∘ P.x) +
      (k + 1 / (g + 1) : ℝ) * (logHeight (z.val ∘ P.x) / finrank ℚ F) +
        (m * err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F + (4 * m + 2) * Real.log ((N g : ℕ) : ℝ) + 1) :=
    hHG g g (s g) (N g) _ (pairInProof_3 P b) T m k r _ hT hB' hD hF' hf' hsj F z hz
  have hA := (errInProof_14 g (pairInProof_3 P b) T m k r _ hT hB' hD).1
  have hgs : g ≤ s g := le_trans (hG.bLePow 2 g) hss
  have hxA : ∀ c, P.x c ∈ z.A := fun c => hz.specIdentity _ (algOfSize hgs (hB.1.2.2.1 c))
  have hmem : ∀ i, f i / δ ^ m ∈ z.A :=
    fun i => hz.specIdentity _ (algOfSize ((hG.bLePow 1 _).trans hss) (hA i))
  have hw : (z.val ∘ fun i => f i / δ ^ m) ≠ 0 := by
    intro h0
    have h1 := hG.valuationNeZero hB.1.2.1 hss hz.specIdentity (hA i₀) hf₀
    have h2 : z.val (f i₀ / δ ^ m) = 0 := congrFun h0 i₀
    rw [h2, zero_mul] at h1
    exact zero_ne_one h1
  have hp : logHeight (fun i => aeval (z.val ∘ P.x) (p i)) ≤ logHeight (z.val ∘ fun i => f i / δ ^ m) := by
    refine logHeightBound_4 hw fun i j => ?_
    have hK : aeval P.x (p i) * (f j / δ ^ m) = aeval P.x (p j) * (f i / δ ^ m) := by
      rw [← hq i, ← hq j]
      ring
    have hi := mvPolynomialIdentity_16 z P.x hxA (p i)
    have hj := mvPolynomialIdentity_16 z P.x hxA (p j)
    simp only [Function.comp_apply]
    rw [show (fun c => z.val (P.x c)) = z.val ∘ P.x from rfl] at hi hj
    rw [← hi.2, ← hj.2, ← algebraMapInProof_2 z hi.1 (hmem j), ← algebraMapInProof_2 z hj.1 (hmem i), hK]
  have hp' := div_le_div_of_nonneg_right hp (Nat.cast_nonneg (finrank ℚ F))
  beta_reduce
  linarith

end Arithmetic.TowerFactorials
