import P.MixedShimuraVarieties.ThetaFormComparison.DynamicalSetting
import P.SiegelSubdomainBounds.SubdomainZilberPink.EvalIdentityDetDistinct
import P.MixedShimuraVarieties.ThetaFormComparison.NumDivDenNatAbsMul
import P.PureShimuraBounds.ZariskiClosureBounds.IsIntegralLeadingCoeffSmulCoeNnnorm
import P.MixedShimuraVarieties.MixedSiegelBounds.NumberFieldFinrankCondition
import P.MixedShimuraVarieties.MixedSiegelBounds.LeAddRightSelfLeFactorial
import P.MixedShimuraVarieties.MixedShimuraData.ToRowsPosSemidef
import P.MixedShimuraVarieties.ThetaFormComparison.ZeroMulVecToC
import P.MixedShimuraVarieties.MixedShimuraData.SubgroupZModSpanIdentityDerivation

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.commuteInProof
open Matrix Complex PureShimura PureShimura.L MixedShimura.S MvPolynomial
open MixedShimura hiding toLexInProof
open SiegelModularVarieties (Pt toLexInProof idealMvPowerSeries_2 pNeEval spanBound MatrixZModCondition univFilter_2)
open OptimalSubvarieties (co detEqUniv ssImpl rankLeMinpoly elimAddCases Ox)
open SiegelOptimalBounds (E Le ContainsSpecialLinearImpl polynomialIdentity_2 integralBoundEqMin cardLeMinpoly)
open PureShimuraBounds.B
variable {g M R : ℕ} {𝒯 : Finset (Finset (toLexInProof g M))}

theorem spanBoundLeK (l : MatrixZModCondition g M 𝒯) {U} (hU : U ∈ 𝒯) (m : ℕ) : ∃ K : ℝ, ∀ τ ∈ pNeEval g,
    (‖∏ c ∈ U, spanBound M τ c‖ * ‖spanBound M τ‖ ^ m) ^ 4 * (τ.map im).det ^ (4 ^ g + m) ≤ K := by
  choose K h using fun i => evalLeK l hU (isHomogeneous_X_pow (R := ℂ) i m)
  refine ⟨∑ i, |K i|, fun τ t => ?_⟩
  have : Nonempty (toLexInProof g M) := ⟨fun _ => ⟨0, l.1⟩⟩
  obtain ⟨i, e⟩ := Finite.exists_max fun i => ‖spanBound M τ i‖
  rw [le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 e) (norm_le_pi_norm _ i)]
  simpa only [map_mul, map_prod, map_pow, eval_X, norm_mul, norm_pow] using (h i τ t).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |K i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
theorem cardFactorial_2 (h : g ≤ R) (m : M ≤ R) : Le 20 R (8 * M ^ 2 * (Fintype.card (toLexInProof g M)).factorial) := by
  rw [show Fintype.card (toLexInProof g M) = M ^ (g + g) by simp]
  exact .mul (.mul .ackBound (.pow (.subInProof_2 m) .ackBound)) (.primrecGtFactorial (.pow (.subInProof_2 m) (.add (.subInProof_2 h) (.subInProof_2 h))))
theorem ackBoundUnfoldNe {b : ℕ} (h : g ≤ R) (m : b ≤ R) : OptimalSubvarieties.MonoidSymTheory.matrixValuationSubring g b ≠ 0 ∧ Le 30 R (OptimalSubvarieties.MonoidSymTheory.matrixValuationSubring g b) :=
  have c : ∀ {j}, Le j R b := .subInProof_2 m
  have f : Le 10 R ((1 + 2 * (b + 4 ^ g * b)) * b) := .mul (.add .ackBound (.mul .ackBound (.add c (.mul (.pow .ackBound (.subInProof_2 h)) c)))) c
  ⟨by unfold OptimalSubvarieties.MonoidSymTheory.matrixValuationSubring; positivity,
    .add f.mono (.mul .ackBound (.add (.add (.add .ackBound (.mul .ackBound (.add c c))) (.add .ackBound (.mul .ackBound c))) (.mul c (.add .ackBound f.mono))))⟩
theorem oneLeProd_2 {ι : Type} (s : Finset ι) {f : ι → ℝ} (h : ∀ i, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i :=
  Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun i _ => h i

end MixedShimuraBounds.commuteInProof
