module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.LimUnderLeMatrix
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.TendstoGtMatrix

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
namespace AntiSumRangeSuccTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem matrixEqRange_5 {z : M.F} {R : ℕ} (h : IsIntegerStepWithin z R) (S : M.Sub Unit) {n : ℕ} (hn : 2 * R ≤ n) :
    conePairing (L2Filtration.ofLatticeElement S) z + (n - R) * FiniteMassSubmoduleSystem.rank S = ∑ i ∈ Finset.range n, FiniteMassSubmoduleSystem.rank (M := M) (S ⊓ z.step (R - i)) := by
  have top : ∀ i ∈ Finset.Ico (2 * R) n, FiniteMassSubmoduleSystem.rank (M := M) (S ⊓ z.step (R - i)) = FiniteMassSubmoduleSystem.rank S := fun i hi => by
    have hi : (2 * R : ℝ) ≤ i := by exact_mod_cast (Finset.mem_Ico.1 hi).1
    have le := z.anti (show (R : ℝ) - i ≤ -R by linarith)
    rw [h.2.1] at le
    rw [top_unique le, inf_top_eq]
  rw [← Finset.sum_range_add_sum_Ico _ hn, Finset.sum_congr rfl top, Finset.sum_const, Nat.card_Ico,
    nsmul_eq_mul, ← h.matrixEqRange_2 S, Nat.cast_sub hn]
  push_cast; ring

theorem rangeIdentity_48 (a : ℕ → ℝ) (n : ℕ) :
    ∑ e ∈ Finset.range n, ∑ j ∈ Finset.range (e + 1), a j = ∑ j ∈ Finset.range n, (n - j : ℝ) * a j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Finset.sum_range_succ, Nat.cast_succ, add_sub_right_comm, add_mul, one_mul,
      Finset.sum_add_distrib]
    ring

theorem constBound (𝔟 : SaturatedFamily M) : 𝔟 ≤ SaturatedFamily.const ⊤ :=
  SaturatedFamily.iffIffConst.2 fun _ => by simp [SaturatedFamily.constEqTop]
theorem constBound_2 (𝔟 : SaturatedFamily M) : SaturatedFamily.const ⊥ ≤ 𝔟 :=
  SaturatedFamily.iffIffConst.2 fun _ => by simp [SaturatedFamily.constEqBot_2]
private theorem volumeIdentity_5 (r : ℝ) : (fun a : ℝ => if a ≤ 0 then r else 0) =ᵐ[volume] fun a => if a < 0 then r else 0 := by
  filter_upwards [show ∀ᵐ a : ℝ, a ≠ 0 by rw [ae_iff]; simp] with a ha
  simp only [le_iff_lt_or_eq, ha, or_false]

theorem integrableGtStep_4 (c : SaturatedFiltration M) (χ : SaturatedFamily M → ℝ) (h₀ : χ (SaturatedFamily.const ⊥) = 0) {r : ℝ}
    (h₁ : χ (SaturatedFamily.const ⊤) = r) : Integrable fun a => χ (c.step a) - if a < 0 then r else 0 := by
  obtain ⟨⟨lo, hlo⟩, ⟨hi, hhi⟩⟩ := And.intro c.low c.high
  have int := integrableGtSub c.anti c.fin (lo := lo) (hi := hi)
    (fun a ha => le_antisymm (constBound _) (hlo ▸ c.anti ha))
    (fun a ha => le_antisymm (hhi ▸ c.anti ha) (constBound_2 _)) χ h₀
  exact h₁ ▸ int.congr (EventuallyEq.rfl.sub (volumeIdentity_5 _))

theorem integrableEqStep {L : Type*} [CompleteRankLattice L] (x y : L2Filtration L) :
    Integrable (fun a => conePairing (L2Filtration.ofLatticeElement (x.step a)) y - if a < 0 then y.firstMoment else 0) ∧
      conePairing x y = ∫ a, (conePairing (L2Filtration.ofLatticeElement (x.step a)) y - if a < 0 then y.firstMoment else 0) := by
  have e := EventuallyEq.rfl.sub (volumeIdentity_5 y.firstMoment) (f := fun a => conePairing (L2Filtration.ofLatticeElement (x.step a)) y)
  exact ⟨(L2Filtration.integrableGtStep_2 x y).congr e, (L2Filtration.integrableEqStep x y).trans (integral_congr_ae e)⟩

theorem constEqMatrix {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ} (hz : IsIntegerStepWithin z R)
    (S : M.Sub Unit) : (SaturatedFamily.const S).matrixLimUnder g z R = conePairing (L2Filtration.ofLatticeElement S) z := by
  rw [SaturatedFamily.matrixLimUnder, SaturatedFamily.constIdentity S hg, mulEqPrime, submoduleSystemSubGt, sumIdentity_7, SaturatedFamily.constIdentity_3,
    Fin.sum_univ_eq_sum_range (fun i => FiniteMassSubmoduleSystem.rank (M := M) (S ⊓ z.step (R - i)))]
  linarith [hz.matrixEqRange_2 S]

theorem matrixIdentityEq_5 (c c' : SaturatedFiltration M) : c.limUnderCofinite c' = c'.limUnderCofinite c := by
  simp only [SaturatedFiltration.limUnderCofinite, matrixIdentity]

theorem sqrtBound_8 {x C : ℝ} (hC : 0 ≤ C) (h : x ≤ C * √x) : √x ≤ C := by
  by_contra! hlt
  nlinarith [Real.mul_self_sqrt (Real.sqrt_pos.1 (hC.trans_lt hlt)).le]

end AntiSumRangeSuccTheory
end BinaryForms
end ArithmeticProofFramework
