import P.EffectiveAbelianVarieties.EtaleCoordinates.FoundationsLemmas3
import P.EffectiveAbelianVarieties.EtaleCoordinates.ProjectiveVarietiesCondition
import P.EffectiveAbelianVarieties.AnalyticCones.MatrixAdjSymConstrData
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.AlgebraicNumbersMatrixIntermediate
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.MatrixCondition
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.Matrix

namespace subgroupInProof_3

open AlgebraicNumberSetting ComplexTori ChartsAndUniformization ThetaCharacteristics.K Matrix
set_option linter.unusedSectionVars false
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {M : snocLast} [NumberField M]
  {E : ℚ → AlgebraicNumbers} {θ : ZmultiplesCarrier n → AlgebraicNumbers} {Φ : DualCondition M →* AddMonoid.End (ZmultiplesCarrier n ⧸ ChartsAndUniformization.submoduleInProof_19 n)} {θ' : ZmultiplesCarrier n' → AlgebraicNumbers}
  {Φ' : DualCondition M →* AddMonoid.End (ZmultiplesCarrier n' ⧸ ChartsAndUniformization.submoduleInProof_19 n')} {e : AlgebraicNumbers →+* ℂ} {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ}
  {c c' : ℂ}

def CommuteCondition (Ω : Matrix n n ℂ) (y : ZmultiplesCarrier n →ₗ[ℚ] ZmultiplesCarrier n) : Prop :=
  ∀ φ : ZmultiplesCarrier n →ₗ[ℚ] ZmultiplesCarrier n, ProjectiveVarietiesCondition_3 Ω φ → Commute φ y

section
omit [DecidableEq n] [DecidableEq n']

end

variable {P : V n ≃ₗ[ℝ] (n → ℂ)} {J : V n →ₗ[ℝ] V n} {j : (ℝ →ₗ[ℚ] ℚ) → ZmultiplesCarrier n →ₗ[ℚ] ZmultiplesCarrier n}
  {P' : V n' ≃ₗ[ℝ] (n' → ℂ)} {J' : V n' →ₗ[ℝ] V n'} {j' : (ℝ →ₗ[ℚ] ℚ) → ZmultiplesCarrier n' →ₗ[ℚ] ZmultiplesCarrier n'}

theorem MatrixAdjSymConstrData.commuteInProof_4 (h : MatrixAdjSymConstrData Ω P J j) (l) : CommuteCondition Ω (j l) := fun _ k =>
  LinearMap.ext ((h.natDegreeNeEval h).1 k l)

theorem finitePlaceEqAlgebraMap (y : ZmultiplesCarrier n →ₗ[ℚ] ZmultiplesCarrier n') : ∃ N : ℕ, N ≠ 0 ∧ ∀ a ∈ ChartsAndUniformization.submoduleInProof_19 n, N • y a ∈ ChartsAndUniformization.submoduleInProof_19 n' := by
  obtain ⟨-, b, -, hb⟩ := reprEqZ (n := n)
  choose m m0 hm using fun i => PadicAlgClRingAutTheory.finitePlaceEqAlgebraMap (y (b i))
  refine ⟨∏ i, m i, Finset.prod_ne_zero_iff.2 fun i _ => m0 i, fun a ha => ?_⟩
  rw [← b.sum_repr a, map_sum, Finset.smul_sum]
  refine sum_mem fun i _ => ?_
  obtain ⟨z, hz⟩ := hb a ha i
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
  rw [hz, map_smul, Int.cast_smul_eq_zsmul, smul_comm, hc, mul_comm, mul_smul]
  exact zsmul_mem (nsmul_mem (hm i) _) _

theorem linearMapCongrFun (h : subringMvPolynomial Ω) {φ : ZmultiplesCarrier n →ₗ[ℚ] ZmultiplesCarrier n} (k : ∀ y, CommuteCondition Ω y → Commute φ y) : ProjectiveVarietiesCondition_3 Ω φ := by
  obtain ⟨P, J, j, t⟩ := existsSymDistinctInjective h
  exact (t.natDegreeNeEval t).2 fun l => LinearMap.congr_fun (k _ (t.commuteInProof_4 l)).eq

end subgroupInProof_3
