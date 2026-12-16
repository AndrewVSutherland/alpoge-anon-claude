import P.BombieriLangHeights.GeneralTypeModels.LogLiftCondition
import P.BombieriLangHeights.GeneralTypeModels.KerLiftAlgHomogeneousComponent

noncomputable section

namespace Arithmetic.ProjectiveHeights

open MvPolynomial Arithmetic.V.SchemeSetting Arithmetic.Hyperbolic

theorem noEntireCurve {N : ℕ} {S S' : Set (Space N)} (hS : S' ⊆ S) (h : NoEntireCurve S) :
    NoEntireCurve S' :=
  fun f hf hfSImpl => h f hf fun z => hS (hfSImpl z)

theorem posSearchHeights : SearchHeightsCondition_2 := by
  intro hHyp logHeightInProof_12 k _ N S y b hS hb hy
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by have := b.pos; omega⟩
  obtain ⟨n, s, hs⟩ := SearchHeights.HyperbolicCondition.existsHasTrdegIntermediateField k y
  have hV : HasTrdeg k (SearchHeights.HyperbolicCondition.dimKer k hb).functionFieldInProof n :=
    ⟨_, (SearchHeights.HyperbolicCondition.isomorphicImpl_2 hb).symm.isTranscendenceBasis hs⟩
  have hG : 0 < n → HasTrdegPluriFormCondition k (SearchHeights.HyperbolicCondition.dimKer k hb).functionFieldInProof n :=
    fun hn0Impl => hHyp k (SearchHeights.HyperbolicCondition.dimKer k hb) n hn0Impl hV
      (noEntireCurve (fun x hx => hy x hx.1 fun _ f hf hfy =>
        hx.2 f (SearchHeights.HyperbolicCondition.fMemRingHom k y hf hfy)) hS)
  exact logHeightInProof_12.2 _ _ (SearchHeights.HyperbolicCondition.isomorphicImpl_2 hb).toRingEquiv (logHeightInProof_12.1 k _ n hV hG)

end Arithmetic.ProjectiveHeights
