module
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ScalarColumnImage
import P.LocalDegreesAtPrimes.FinrankAndSaturationBounds.IdealInclusionBound

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace ArakelovDegree
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A)

theorem tendstoGtLam_20 {𝒰 : Filter ℕ} {u lam : ℕ → ℕ} (hlam : Tendsto lam 𝒰 atTop)
    (hu : ∃ c : ℝ, ∀ᶠ J in 𝒰, (lam J : ℝ) ^ 2 ≤ c * Real.log (u J)) :
    Tendsto (fun J => lam J * Real.log (u J)) 𝒰 atTop := by
  obtain ⟨c, hc⟩ := hu
  have pos : (0 : ℝ) < max c 1 := lt_max_of_lt_right one_pos
  refine tendsto_atTop_mono' 𝒰 ?_ ((tendsto_natCast_atTop_atTop.comp hlam).atTop_div_const pos)
  filter_upwards [hc, hlam.eventually_ge_atTop 1] with J hJImpl h1
  have one : (1 : ℝ) ≤ lam J := by exact_mod_cast h1
  have sq : (lam J : ℝ) ^ 2 ≤ max c 1 * Real.log (u J) :=
    hJImpl.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.log_natCast_nonneg _))
  rw [Function.comp_apply, div_le_iff₀ pos]
  nlinarith [mul_le_mul_of_nonneg_left sq (by positivity : (0 : ℝ) ≤ lam J)]

theorem lamInProof_34 (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (u lam : ℕ → ℕ)
    (hlam : Tendsto lam 𝒰 atTop) (hu : ∃ c : ℝ, ∀ᶠ J in (𝒰 : Filter ℕ), (lam J : ℝ) ^ 2 ≤ c * Real.log (u J)) :
    Nonempty (d.UltrafilterLamPlaceClsData 𝒰 u lam) := by
  let σ : UltrafilterFilterAtTopExpNonnegData := ⟨𝒰, h𝒰, fun J => lam J * Real.log (u J), tendstoGtLam_20 hlam hu⟩
  have hl : SubMatrixWordWordData.SignIdentityWittVectorCondition σ lam := ⟨hlam, hu.imp fun c hc => hc.mono fun J hJImpl =>
    (show (lam J : ℝ) ^ 3 ≤ c * (lam J * Real.log (u J)) by
      nlinarith [mul_le_mul_of_nonneg_left hJImpl (Nat.cast_nonneg (lam J) : (0 : ℝ) ≤ lam J)])⟩
  obtain ⟨subalgebraInProof_9⟩ := (SubMatrixWordWordData.linearIndependentEqInl d σ).localResolutionDataNeZero_2
  obtain ⟨𝔏, _, ⟨𝔘⟩⟩ : ∃ (N : Type) (_ : CompleteRankLattice N), Nonempty (CompleteRankLattice.UltrafilterSubmoduleSystemProduct σ.𝒰 (fun _ => A.M.Sub Unit) N) :=
    CompleteRankLattice.subGt σ.𝒰 _ 1 fun _ => A.mass.le
  obtain ⟨a, ha⟩ := SubMatrixWordWordData.subEqApp subalgebraInProof_9
  obtain ⟨mv, algebraMapInProof_147⟩ := a.existsToFunInvFun
  have existsMatrixFull : ∀ (g : ℕ → renamingGroup MixedAlphabetIndex) (c : ℕ) (y : ℕ → A.M.F), A.SubmoduleSubmoduleConditionCondition_2 lam c y → ∀ n,
      (SubMatrixWordWordData.surjectiveIffValuation subalgebraInProof_9 𝔘).isUnitIffEval (SubMatrixWordWordData.idealInclusion 𝔘 lam fun J => A.toGaussianGeometry.actFiltration (g J) (y J)) =
          a.shiftBoundSubtype g ((SubMatrixWordWordData.surjectiveIffValuation subalgebraInProof_9 𝔘).isUnitIffEval (SubMatrixWordWordData.idealInclusion 𝔘 lam y)) ∧
        (SubMatrixWordWordData.surjectiveIffValuation subalgebraInProof_9 𝔘).b (SubMatrixWordWordData.idealInclusion 𝔘 lam fun J => A.toGaussianGeometry.actFiltration (g J) (y J)) (a.shiftBoundSubtype g n) =
          (SubMatrixWordWordData.surjectiveIffValuation subalgebraInProof_9 𝔘).b (SubMatrixWordWordData.idealInclusion 𝔘 lam y) n := by
    intro g c y hy n
    obtain ⟨γ₀, γ, hAevalIdentity_7, hstepImpl, -, hnb⟩ := SubMatrixWordWordData.clsIdentity_4 subalgebraInProof_9 𝔘 a ha g
    have e : SubMatrixWordWordData.idealInclusion 𝔘 lam (fun J => A.toGaussianGeometry.actFiltration (g J) (y J)) = γ (SubMatrixWordWordData.idealInclusion 𝔘 lam y) := by
      ext β
      rw [SubMatrixWordWordData.idealInclusionIdentity_18 𝔘 hl hy g hAevalIdentity_7 β, hstepImpl]
    rw [e]
    exact hnb _ n
  exact ⟨{
    𝔏 := 𝔏
    v := SubMatrixWordWordData.surjectiveIffValuation subalgebraInProof_9 𝔘
    cls := SubMatrixWordWordData.idealInclusion 𝔘 lam
    mv := mv
    subsemiringDepMemOfEqOfMemMem := fun g n hn => (congrArg (· ∈ (SubMatrixWordWordData.surjectiveIffValuation subalgebraInProof_9 𝔘).B) (algebraMapInProof_147 g n)).mpr (SubMatrixWordWordData.closureMembership subalgebraInProof_9 a ha g hn)
    hIntegralIdentityIdentity := fun g n => (congrArg (SubMatrixWordWordData.surjectiveIffValuation subalgebraInProof_9 𝔘).integralIdentity (algebraMapInProof_147 g n)).trans (a.integralIdentity g n.pt.2)
    oIdentity := fun g => (algebraMapInProof_147 g _).trans (a.baseIdentityMulActionEq g)
    tendstoGtMatrix_4 := fun _ _ _ hy hz => SubMatrixWordWordData.tendstoGtMatrix_4 𝔘 hl hy hz
    tendstoGtLam_10 := fun _ _ hy => SubMatrixWordWordData.tendstoGtLam_10 𝔘 hl hy
    idealInclusionIdentity_7 := fun _ _ _ hy hz => SubMatrixWordWordData.idealInclusionIdentity_7 𝔘 hl hy hz
    tendstoGtDist_4 := fun _ _ _ ξ hy hz => SubMatrixWordWordData.tendstoGtDist_4 𝔘 hl hy hz ξ
    artinLSeriesEq := fun c y g hy => (existsMatrixFull g c y hy L2Point.o).1.trans (algebraMapInProof_147 g _).symm
    sumCongrEq := fun c y g n hy => (congrArg ((SubMatrixWordWordData.surjectiveIffValuation subalgebraInProof_9 𝔘).b _) (algebraMapInProof_147 g n)).trans (existsMatrixFull g c y hy n).2
    naturalInProof_18 := fun _ _ _ _ _ x _ h hx => by
      have hx' : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 _) :=
        hx.congr' (hl.lamNeZero.mono fun J hJImpl => (mul_div_mul_left _ _ (Nat.cast_ne_zero.2 hJImpl)).symm)
      refine (SubMatrixWordWordData.tendstoGtLam_13 subalgebraInProof_9 𝔘 hl h hx').congr fun J => ?_
      exact (show _ / (_ * (_ * _)) = _ by ring)
    lamInProof_30 := fun _ _ _ κ hy hz h n hn h0 =>
      SubMatrixWordWordData.idealInclusionBound subalgebraInProof_9 𝔘 hl hy hz (h.mono fun J hJImpl => hJImpl.trans_eq (by change _ = κ * (_ * (_ * _)); ring)) n hn h0 }⟩

end ArakelovDegree
end ArithmeticProofFramework
