import P.TranscendenceValuations.TranscendenceBasisValuations.IsLocalHomAdjoin
import P.TranscendenceValuations.SeparableDerivations.OptionEquivSumPUnitPowMemPow

set_option autoImplicit false
noncomputable section
namespace UniformBounds.RegSpanRangeEqISupTheory
open GT ValuationHeightToolkit UniformBoundedness.ReductionModP.J Submodule Set

theorem cardIdentity (coeffMembership : UniformBounds.OverRelativeInequalityAtCondition) (factorialBound : UniformBounds.NumberFieldFinrankCondition_2) : UniformBounds.GeneralTypeCardCondition := by
  classical
  intro Ω R _ _ _ _ fg κ _ _ y D isHomogeneousIdentity gt
  obtain ⟨Z₀, hZImpl⟩ := id fg
  obtain ⟨m, m0, g, g0Impl, hg⟩ := (factorialBound Ω R fg κ y D isHomogeneousIdentity Z₀ Subtype.val).1 gt
  have reg : ∀ j : Option Z₀, TwoFamGenSymData D m (fun _ => 1) (g * j.elim 1 Subtype.val) := by
    intro j O d
    obtain ⟨u, k, l⟩ := hg O d
    refine ⟨u, k, ?_⟩
    have a : O.valuation (j.elim 1 Subtype.val) ≤ ht (Subtype.val : Z₀ → R) O := by
      rcases j with _ | j
      · exact (map_one O.valuation).trans_le (le_max_left _ _)
      · exact (Finset.le_sup (f := fun i : Z₀ => O.valuation i.1) (Finset.mem_univ j)).trans (le_max_right _ _)
    have b : ht (Subtype.val : Z₀ → R) O ≠ 0 := (zero_lt_one.trans_le (le_max_left _ _)).ne'
    rw [map_mul]
    exact (mul_le_mul' l a).trans_eq ((mul_right_comm _ _ _).trans (congrArg (· * O.valuation (evalInProof D u) ^ m) (inv_mul_cancel₀ b)))
  obtain ⟨M, x, θ, e, N, h1, h2, h3, h4, h5⟩ := sMemEval (evalInProof D) (q := Fintype.card κ + 1) m0 (fun _ x => submoduleInProof_53 Ω (D ·) x) (fun M x t u t0 r => by
    choose J hJImpl using r
    exact subset_span ⟨J, (congrArg (pderivDivisibility (D ·)) (funext hJImpl)).trans (matrixEqCard_2 D t0 u)⟩) y hZImpl g0Impl fun j O o => coeffMembership Ω R fg κ y D isHomogeneousIdentity m m0 _ (reg j) O o
  exact ⟨M, x, θ, e, N, h1, h2, h3, h4, h5⟩
end UniformBounds.RegSpanRangeEqISupTheory
