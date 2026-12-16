import P.SiegelModularVarieties.AnalyticZeroLoci.SubmoduleFieldHscalarCondition
import P.SiegelModularVarieties.AnalyticZeroLoci.Congr

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.Z.TotalDegreeCondition
open Matrix MvPolynomial Filter Topology PureShimura.H
open SiegelModularVarieties.F (AlgebraicNumbersImpl totalDegreeEqAeval)
open OptimalSubvarieties (OverEvalCondition)
open OptimalSubvarieties.ThetaGaloisOrbits (sInfAlg logDiscr_2)
open Module (finrank)
section
variable {κ κ' : Type} {K : Subfield ℂ} {𝒰 : Ultrafilter ℕ} {x x' : ℕ → κ → ℂ} {ξ : κ → ℂ}
theorem aevalIdentity_11 (u : κ → ℂ) (Q : MvPolynomial κ K) : eval u (MvPolynomial.map (algebraMap K ℂ) Q) = aeval u Q :=
  (eval_map _ _ _).trans (aeval_def _ _).symm
theorem isAlgebraicIffElim : OverEvalCondition K 𝒰 x ξ ↔ ∀ Q : MvPolynomial κ K, aeval ξ Q = 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), aeval (x m) Q = 0 := by
  refine ⟨fun h Q => ?_, fun h P hP => ?_⟩
  · simpa only [aevalIdentity_11] using h _ (OptimalSubvarieties.MatrixTopCondition.specIff.2 ⟨Q, rfl⟩)
  · obtain ⟨Q, rfl⟩ := OptimalSubvarieties.MatrixTopCondition.specIff.1 hP
    simpa only [aevalIdentity_11] using h Q
theorem evalIdentity_16 (u : κ → ℂ) (P Q : MvPolynomial κ K) : aeval u (P - Q) = aeval u P - aeval u Q :=
  (aeval u : MvPolynomial κ K →ₐ[K] ℂ).toRingHom.map_sub P Q
variable (h : OverEvalCondition K 𝒰 x ξ)
include h
theorem aevalRenameRenameGt (π : κ' → κ) : OverEvalCondition K 𝒰 (fun m => x m ∘ π) (ξ ∘ π) := isAlgebraicIffElim.2 fun Q => by
  simpa only [aeval_rename] using isAlgebraicIffElim.1 h (rename π Q)
theorem filterIff_4 (i j : κ) : ξ i = ξ j ↔ ∀ᶠ m in (𝒰 : Filter ℕ), x m i = x m j := by
  have e : ∀ u : κ → ℂ, aeval u (X i - X j : MvPolynomial κ K) = 0 ↔ u i = u j := fun u =>
    (Eq.congr_left ((evalIdentity_16 u _ _).trans (congrArg₂ (· - ·) (aeval_X u i) (aeval_X u j)))).trans sub_eq_zero
  exact (e ξ).symm.trans ((isAlgebraicIffElim.1 h _).trans (eventually_congr (.of_forall fun m => e (x m))))
theorem filterIff_2 (i : κ) : ξ i = 1 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), x m i = 1 := by
  have e : ∀ u : κ → ℂ, aeval u (X i - 1 : MvPolynomial κ K) = 0 ↔ u i = 1 := fun u =>
    (Eq.congr_left ((evalIdentity_16 u _ _).trans (congrArg₂ (· - ·) (aeval_X u i) (map_one _)))).trans sub_eq_zero
  exact (e ξ).symm.trans ((isAlgebraicIffElim.1 h _).trans (eventually_congr (.of_forall fun m => e (x m))))
theorem prodIffFilter (T : Finset κ') (π : κ' → κ) : ∏ i ∈ T, ξ (π i) ≠ 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), ∏ i ∈ T, x m (π i) ≠ 0 := by
  have := isAlgebraicIffElim.1 h (∏ i ∈ T, X (π i))
  simp only [map_prod, aeval_X] at this
  exact (not_congr this).trans Ultrafilter.eventually_not.symm
theorem eventuallyCongrMono (e : ∀ᶠ m in (𝒰 : Filter ℕ), x m = x' m) : OverEvalCondition K 𝒰 x' ξ := fun P hP =>
  (h P hP).trans (eventually_congr (e.mono fun m a => by rw [a]))
end

end PureShimura.Z.TotalDegreeCondition
