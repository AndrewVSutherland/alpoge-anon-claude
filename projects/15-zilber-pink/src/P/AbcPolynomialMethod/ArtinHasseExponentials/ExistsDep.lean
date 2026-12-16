module
public import P.AbcPolynomialMethod.ArtinHasseExponentials.DepExpand
public import P.AbcPolynomialMethod.WittCoordinatePolynomials.EvalEqZero
import P.AbcPolynomialMethod.ArtinHasseExponentials.EndDep

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

open RestrictSupportMonomialMemRestrictTheory in
theorem existsDep {c : ℕ → ℕ} (hc : WittVectorRangeCoeffToZModData p c) (K : Type) [Field K] [CharP K p] [Infinite K] :
    ∃ π, DepSurjSurjectiveDepData p dep K π (depInProof_23 p dep c K) := by
  choose π hS htrImpl using fun (N : ℝ) (hN : N ≤ p) => submoduleEqDep (dep := dep) (K := K) hc hN
  have hb : ∀ N hN τ (P : ℝ → Prop),
      (restrictSupport K {a : ProjectiveVarietiesCondition dep | P (finsuppWeight p τ a)}).map (π N hN) =
        natDegreeEqPolynomial p dep K N (restrictSupport K {a : ProjectiveVarietiesCondition dep | ¬ P (asIdealEqP p τ a)}) := fun N hN τ P => by
    simpa only [depIdentity_30, depIdentity_19] using hS N hN fun w => P (depInProof_15 p dep τ w)
  have hgeImpl : ∀ N hN τ γ, (submoduleDep_9 p dep K τ γ).map (π N hN) = natDegreeEqPolynomial p dep K N (submoduleDep_6 p dep K τ γ) :=
    fun N hN τ γ => by simpa only [submoduleDep_9, submoduleDep_6, not_le] using hb N hN τ (γ ≤ ·)
  have htop : ∀ N hN, (submoduleDep_13 p dep K 1 N).map (π N hN) = ⊤ := fun N hN => by
    rw [← depEqTop]; simpa only [submoduleDep_13, submoduleDep_3, not_lt] using hb N hN 1 (· < N)
  refine ⟨fun N => if hN : N ≤ p then π N hN else 0, fun N hN => ?_, fun N hN => ?_,
    constantCoeffEqOne hc.zero, fun N hN z T θ => ?_, fun N hN τ _ γ => ?_⟩ <;>
    simp only [dif_pos hN]
  · exact LinearMap.range_eq_top.1 (top_unique ((htop N hN).symm.trans_le LinearMap.map_le_range))
  · exact linearMapEqDep _ (htop N hN) ((hgeImpl N hN 1 N).trans depEqBot)
  · exact htrImpl N hN z _ _ (by simpa only [submoduleDep_10, submoduleDep_7, not_le] using hb N hN _ (· ≤ θ))
  · exact hgeImpl N hN τ γ

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
