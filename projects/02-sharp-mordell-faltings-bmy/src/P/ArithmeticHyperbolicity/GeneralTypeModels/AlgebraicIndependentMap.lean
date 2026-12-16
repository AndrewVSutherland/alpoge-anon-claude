import P.ArithmeticHyperbolicity.GeneralTypeModels.PrimeSpectrumOneLeMul
import P.ArithmeticHyperbolicity.GeneralTypeModels.BirationalData

noncomputable section

namespace Arithmetic.GeneralTypeModels

open Arithmetic.V.SchemeSetting

namespace algebraicIndependentMap

variable {L K : Type} [Field L] [CharZero L] [Field K] [Algebra L K]

theorem existsMvPowerSeries (hD : MvPolynomialPosHomogeneousTrueData) (p m : ℕ) (τ : Fin p → K)
    (hτ : AlgebraicIndependent L τ) :
    ∃ ev : PluriForm L K p m →ₗ[K] K, ∀ f, ev (existsSubalgebraAlgebraicIndependent L m τ f) = f := by
  obtain ⟨D, hD1⟩ := (hD L K p).1 τ hτ
  obtain ⟨ev, logHeightLeFinrank⟩ := (hD L K p).2.2 m D
  refine ⟨ev, fun f => ?_⟩
  have h1 : adjugateEqPerm D τ = 1 := by
    have : (Matrix.of fun a i => D a (τ i)) = 1 := by
      ext a i
      simp [hD1, Matrix.one_apply]
    simp [adjugateEqPerm, this]
  simp [existsSubalgebraAlgebraicIndependent, map_smul, logHeightLeFinrank, h1]

theorem iffAlgebraicIndependent (hD : MvPolynomialPosHomogeneousTrueData) {p m : ℕ} {τ : Fin p → K}
    (hτ : AlgebraicIndependent L τ) {f g : K} : existsSubalgebraAlgebraicIndependent L m τ f = existsSubalgebraAlgebraicIndependent L m τ g ↔ f = g := by
  obtain ⟨ev, logHeightLeFinrank⟩ := existsMvPowerSeries hD p m τ hτ
  exact ⟨fun h => by simpa [logHeightLeFinrank] using congrArg ev h, fun h => h ▸ rfl⟩

theorem iffPluriForm (hD : MvPolynomialPosHomogeneousTrueData) {p m : ℕ} {τ : Fin p → K}
    (hτ : AlgebraicIndependent L τ) {f : K} : existsSubalgebraAlgebraicIndependent L m τ f ≠ 0 ↔ f ≠ 0 := by
  have h0 : (0 : PluriForm L K p m) = existsSubalgebraAlgebraicIndependent L m τ 0 := by simp [existsSubalgebraAlgebraicIndependent]
  rw [h0, Ne, Ne, iffAlgebraicIndependent hD hτ]

omit [CharZero L] in
theorem mulIdentity_706 {p m : ℕ} (τ : Fin p → K) (g f : K) :
    g • existsSubalgebraAlgebraicIndependent L m τ f = existsSubalgebraAlgebraicIndependent L m τ (g * f) := by
  simp [existsSubalgebraAlgebraicIndependent, smul_smul]

end algebraicIndependentMap

open algebraicIndependentMap in
theorem algebraicIndependentMap : ArithmeticCondition_464 := by
  intro hD L K _ _ _ _ E p m τ f hτ
  have hFixingSubgroupMembership : AlgebraicIndependent L fun a => (τ a : K) :=
    hτ.map' (f := E.val) Subtype.val_injective
  constructor
  · rintro ⟨h0, g, hg, hgi⟩
    have rEqZero : f 0 ≠ 0 := (iffPluriForm hD hτ).1 h0
    have hrel : ∀ i, f i.succ = g i * f 0 := fun i => by
      rw [← iffAlgebraicIndependent hD hτ (m := m), ← mulIdentity_706]; exact hgi i
    refine ⟨(iffPluriForm hD hFixingSubgroupMembership).2 (by simpa using rEqZero), fun i => (g i : K),
      hg.map' (f := E.val) Subtype.val_injective, fun i => ?_⟩
    rw [mulIdentity_706, iffAlgebraicIndependent hD hFixingSubgroupMembership, hrel i]
    simp
  · rintro ⟨h0, g, hg, hgi⟩
    have rEqZero : (f 0 : K) ≠ 0 := (iffPluriForm hD hFixingSubgroupMembership).1 h0
    have hValueEqZero_26 : f 0 ≠ 0 := fun h => rEqZero (by simp [h])
    have hrel : ∀ i, (f i.succ : K) = g i * f 0 := fun i => by
      rw [← iffAlgebraicIndependent hD hFixingSubgroupMembership (m := m), ← mulIdentity_706]; exact hgi i
    have hg' : (fun i => ((f i.succ / f 0 : E) : K)) = g := by
      funext i
      simp [hrel i, rEqZero]
    refine ⟨(iffPluriForm hD hτ).2 hValueEqZero_26, fun i => f i.succ / f 0, ?_, fun i => ?_⟩
    · apply AlgebraicIndependent.of_comp E.val
      have hc : (E.val ∘ fun i => f i.succ / f 0) = g := hg'
      rw [hc]; exact hg
    · rw [mulIdentity_706, iffAlgebraicIndependent hD hτ, div_mul_cancel₀ _ hValueEqZero_26]

end Arithmetic.GeneralTypeModels
