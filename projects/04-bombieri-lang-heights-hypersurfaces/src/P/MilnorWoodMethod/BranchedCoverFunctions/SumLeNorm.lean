import P.MilnorWoodMethod.BranchedCoverFunctions.ProdEqMvPolynomial

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis
open Hyperbolic (Space detIdentity)

namespace FinsumMemEmptyFiniteSetOfPredIsTheory

variable {X ι : Type} [TopologicalSpace X] [Fintype ι] {n : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X n} {f : ι → X → ℂ}

theorem mvPolynomialIdentity_291 {Δ : MvPolynomial (Fin n) ℂ} {ξ : Space n} (hξ : MvPolynomial.eval ξ Δ ≠ 0) (v : Space n) :
    {s : ℂ | MvPolynomial.eval (ξ + s • v) Δ = 0}.Finite := by
  let P : Polynomial ℂ := MvPolynomial.aeval (fun i => Polynomial.C (ξ i) + Polynomial.C (v i) * Polynomial.X) Δ
  have hP : ∀ s : ℂ, P.eval s = MvPolynomial.eval (ξ + s • v) Δ := fun s => by
    simp only [P]
    clear hξ P
    induction Δ using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp, mul_comm s]
  have h0 : P ≠ 0 := fun h => hξ (by simpa [h] using (hP 0).symm)
  simpa only [Polynomial.IsRoot, hP] using Polynomial.finite_setOfPred_isRoot h0

theorem analyticAtIdentity_8 (sh : FderivMvPolynomialCondition) (hU : U.MvPolynomialEvalCondition) (hf : ∀ i, U.OpensDifferentiableAtToMulData (f i)) (ξ v : Space n) {s : ℂ}
    (hs : MvPolynomial.eval (ξ + s • v) U.Δ ≠ 0) : ∃ (k : ℕ) (g : Fin k → ℂ → ℂ), (∀ i, AnalyticAt ℂ (g i) s) ∧
      ∀ᶠ z in 𝓝 s, ∑ᶠ x ∈ U.detLogIff (ξ + z • v), sNeMass f x = sNeMass g z := by
  obtain ⟨r, hr, σ, -, h1, h2⟩ := ballMembership sh hU hs
  have hl : Differentiable ℂ fun z : ℂ => ξ + z • v := by fun_prop
  have ho : IsOpen ((fun z : ℂ => ξ + z • v) ⁻¹' ball (ξ + s • v) r) := isOpen_ball.preimage hl.continuous
  have hm := ho.mem_nhds (show s ∈ _ from mem_ball_self hr)
  let e := Fintype.equivFin (Fin U.asIdealEqP × ι)
  refine ⟨_, fun j z => f (e.symm j).2 (σ (e.symm j).1 (ξ + z • v)), fun j => ?_, ?_⟩
  · exact ((hf _ _ _ (h1 _)).comp hl.differentiableOn fun _ hz => hz).analyticAt hm
  · filter_upwards [hm] with z hz
    rw [sumIdentity_210 (h2 _ hz)]
    simp only [sNeMass, Hyperbolic.detIdentity]
    rw [e.symm.sum_comp fun j => ‖f j.2 (σ j.1 (ξ + z • v))‖ ^ 2, Fintype.sum_prod_type]

theorem sumLeNorm (sh : FderivMvPolynomialCondition) (hU : U.MvPolynomialEvalCondition) {m : ℕ} (hf : ∀ i, f i ∈ U.isBoundedAtImInftyGtModularForm ((m : ℝ) • U.α))
    (ξ v : Space n) : ∃ C : ℝ, ∀ s : ℂ, ∑ᶠ x ∈ U.detLogIff (ξ + s • v), sNeMass f x ≤ C * (1 + ‖s‖ ^ 2) ^ m := by
  choose C hC using fun i => (hf i).2.2
  have hK : ∀ s : ℂ, 1 + detIdentity (ξ + s • v) ≤ (1 + 2 * detIdentity ξ + 2 * detIdentity v) * (1 + ‖s‖ ^ 2) := fun s => by
    have h := addBound_101 ξ (s • v)
    rw [normIdentity_3] at h
    nlinarith [valueNonneg_9 v, mul_nonneg (valueNonneg_9 ξ) (sq_nonneg ‖s‖), sq_nonneg ‖s‖]
  have hK₀ : 0 ≤ 1 + 2 * detIdentity ξ + 2 * detIdentity v := by linarith [valueNonneg_9 ξ, valueNonneg_9 v]
  refine ⟨U.asIdealEqP * ((∑ i, |C i|) * (1 + 2 * detIdentity ξ + 2 * detIdentity v) ^ m), fun s => ?_⟩
  by_cases hs : MvPolynomial.eval (ξ + s • v) U.Δ = 0
  · rw [emptyIdentity_3 hU hs, finsum_mem_empty]
    positivity
  obtain ⟨r, hr, σ, -, h1, h2⟩ := ballMembership sh hU hs
  have hm := mem_ball_self (x := ξ + s • v) hr
  rw [sumIdentity_210 (h2 _ hm), mul_assoc, mul_assoc, ← mul_pow, Finset.sum_mul]
  refine (Finset.sum_le_card_nsmul _ _ (∑ i, |C i| * ((1 + 2 * detIdentity ξ + 2 * detIdentity v) * (1 + ‖s‖ ^ 2)) ^ m)
    fun j _ => Finset.sum_le_sum fun i _ => ?_).trans_eq (by simp)
  have h := hC i _ ((h1 j).2.2 _ hm).1
  rw [Pi.smul_apply, smul_eq_mul, expEqDetIdentity, ((h1 j).2.2 _ hm).2] at h
  have h0 := detIdentityPos (ξ + s • v)
  exact h.trans (mul_le_mul (le_abs_self _) (pow_le_pow_left₀ h0.le (hK s) m) (by positivity) (abs_nonneg _))

end FinsumMemEmptyFiniteSetOfPredIsTheory

end Arithmetic.MilnorWood.BranchedCoverAnalysis
