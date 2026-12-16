module
public import P.GaussianGeometryMethod.UltralimitSequences.FinUniv
import P.GaussianGeometryMethod.UltralimitSequences.InrNeInlInlNeInr

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits

namespace DistGtValuationSubringFilterDepth
variable {R : UltrafilterFilterAtTopUniformOnData} {a b c : ℕ → ℕ} (W : DistGtValuationSubringFilterDepth R a b c)
theorem infUniv (hn : 0 < R.n) {u : ℕ → ℕ} (h : (valuationSubringInProof.inf u).SubringLamCondition R) {w w' : ℕ → ℝ}
    (hw : R.FilterLogCondition w) (hw' : R.FilterLogCondition w')
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) :
    W.toConeActMulActionDepthData.MatrixTranslateIsSymmPhaseCases (.inf u) Set.univ w w' := by
  intro σ _ _ Z z α γ a hNeInProof hZImpl hPowEqAeval_2 hAlgebraMapDistinct_8 _ hI
  subst hPowEqAeval_2 hAlgebraMapDistinct_8
  change W.ν _ (W.K (Function.update Z α (Z α + (1 : uniformOnInProof) • Z γ)) a) = _
  rw [one_smul]
  let y : Fin 2 → Fin R.n → ℝ≥0 := ![fun j => a (α, j), fun j => a (γ, j)]
  refine dist_le_zero.1 (ConeActMulActionDepthData.distLeE_2 W.toConeActMulActionDepthData h _ _ 0 (Real.sqrt (∑ b, ∑ j : Fin R.n,
    ∑ j' : Fin R.n, (y b j : ℝ) * y b j' * ((min (j : ℕ) j' + 1) * W.κ))) fun m => ?_)
  obtain ⟨X, -, -, hX⟩ := UltrafilterFilterAtTopUniformOnData.elimGt_3 (τ := Fin m × Fin 2) hZImpl.1
    (w := fun k => UltrafilterLamPlaceClsData.logInProof_79 R (z γ) k.2) fun k => UltrafilterLamPlaceClsData.logInProof_73 hw hw' h2 k.2
  have hV : R.LocMeasureCondition_2 (Sum.elim Z X) _ := hX (fun δ _ x => x δ) z hZImpl
  have hV' := UltrafilterLamPlaceClsData.updateInProof_4 hV (Sum.inl_injective.ne hNeInProof) (by
    filter_upwards [h2, h.1, UltrafilterLamPlaceClsData.logNonneg_10] with i hi hu hJImpl
    have : 0 ≤ Real.log (u i) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ (valuationSubringInProof.inf u).u i))
    change z γ i + _ ≤ z α i
    linarith)
  have hF := ConeActMulActionDepthData.FamImpl.famInProof_2 hV
  have hF' := ConeActMulActionDepthData.FamImpl.famInProof_2 hV'
  refine ⟨_, inferInstance, _, _, UltrafilterLamPlaceClsData.ext m a, UltrafilterLamPlaceClsData.ext m a, UltrafilterLamPlaceClsData.mvPolynomialIffAeval_2 σ y,
    UltrafilterLamPlaceClsData.mvPolynomialIffAeval_2 σ y, hF', hF, univInProof_4 W hn h (h.2.2 u rfl) _ _ hV' fun _ => Set.mem_univ _,
    univInProof_4 W hn h (h.2.2 u rfl) _ _ hV fun _ => Set.mem_univ _, ?_,
        UltrafilterLamPlaceClsData.inlIdentity_28 W.toConeActMulActionDepthData hF a,
    fun l => UltrafilterLamPlaceClsData.updateIdentity_11 W.toConeActMulActionDepthData hF hF' y l, fun l => ?_, fun l l' hl => ?_, fun l => ?_⟩
  · rw [UltrafilterLamPlaceClsData.inlIdentity_28 W.toConeActMulActionDepthData hF' a, Function.update_comp_eq_of_injective _ Sum.inl_injective]
    rfl
  · refine (le_abs_self _).trans (Real.abs_le_sqrt (le_of_eq ?_))
    rw [MetricSpaceZeroMulActionCombClass.powEqFinrank, UltrafilterLamPlaceClsData.matrixEqMin_10 W.toConeActMulActionDepthData hF', ite_eq_left_iff]
    exact fun e => absurd rfl e
  · exact (UltrafilterLamPlaceClsData.matrixEqMin_10 W.toConeActMulActionDepthData hF' y l l').trans (ite_eq_right_iff.2 fun e => absurd e hl)
  · rw [UltrafilterLamPlaceClsData.infIdentity_4 W hn h (UltrafilterLamPlaceClsData.elimGtLog hNeInProof h1 h2 l) hV
      (by simpa [y, UltrafilterLamPlaceClsData.ext, UltrafilterLamPlaceClsData.mvPolynomialIffAeval_2] using hI) (fun j => by simp [y, UltrafilterLamPlaceClsData.ext,
          UltrafilterLamPlaceClsData.mvPolynomialIffAeval_2])
      fun j => by simp [y, UltrafilterLamPlaceClsData.ext, UltrafilterLamPlaceClsData.mvPolynomialIffAeval_2]]
    exact (dist_self _).le
theorem univInProof_8 (hn : 0 < R.n) {𝔭 : valuationSubringInProof} (h : 𝔭.SubringLamCondition R) (hd : 0 < 𝔭.depth R) {w w' : ℕ →
    ℝ} (hw : R.FilterLogCondition w)
    (hw' : R.FilterLogCondition w') (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (𝔭.u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (𝔭.u i) + 5 * Real.log (R.J i) ≤ w i) :
    W.toConeActMulActionDepthData.MatrixTranslateIsSymmPhaseCases 𝔭 Set.univ w w' := by
  cases 𝔭 with
  | fin u => exact W.finUniv hn h hd hw hw' h1 h2
  | inf u => exact W.infUniv hn h hw hw' h1 h2
end DistGtValuationSubringFilterDepth

end ArithmeticProofFramework.Ultralimits
