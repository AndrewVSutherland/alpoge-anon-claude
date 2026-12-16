import P.SiegelModularVarieties.ThetaSeriesAnalysis.SymLastCases
import P.SiegelModularVarieties.ThetaSeriesAnalysis.MvPolynomialEqDet
import P.SiegelModularVarieties.ThetaSeriesAnalysis.ExpSummable

set_option autoImplicit false
noncomputable section
namespace MixedSiegelBounds.C.SubmoduleExpSymCondition
open SiegelModularVarieties Matrix Complex SiegelModularVarieties.SequenceOfBlowupsCondition.DiteEqRightMulVecTransposeTheory SiegelOptimalBounds.P.M
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 sym submoduleInProof_11)
open SiegelOptimalBounds.P (expSym ExpExpSymCondition smImpl ez)
variable {g : ℕ}

def instNoIndexOfNat (u : expSym g) : submoduleInProof_9 g × expSym g →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
  { toFun := fun p => canonicalHeights_3 u p.1 + u ⬝ᵥ p.2
    map_add' := fun e e' => by simp only [Prod.fst_add, Prod.snd_add, map_add, dotProduct_add]; ring
    map_smul' := fun c e => by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, dotProduct_smul, smul_eq_mul, RingHom.id_apply]; ring }
theorem canonicalHeightsIdentity_16 (u : expSym g) (p : submoduleInProof_9 g × expSym g) : instNoIndexOfNat u p = canonicalHeights_3 u p.1 + u ⬝ᵥ p.2 := rfl
theorem normLeCanonicalHeights (u : expSym g) : ‖instNoIndexOfNat u‖ ≤ ‖canonicalHeights_3 u‖ + g * ‖u‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => ?_
  rw [canonicalHeightsIdentity_16, add_mul]
  refine (norm_add_le _ _).trans (add_le_add (((canonicalHeights_3 u).le_opNorm _).trans (by gcongr; exact norm_fst_le p))
    ((starLeNorm _ _).trans ?_))
  rw [mul_assoc]; gcongr; exact norm_snd_le p

theorem expSymExp : SubmoduleExpSymCondition := by
  intro g Λ a b F p hΛ hF hp
  have analyticAtId : ExpExpSymCondition fun u : expSym g => ((Real.exp (g * ‖u‖) : ℝ) : ℂ) :=
    gcongrExpSym (A := 1) (B := g) zero_le_one (by positivity) fun u => by
      rw [one_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]; gcongr; exact normBoundInProof_80 u
  obtain ⟨r, hr, s⟩ := summableGtExp a b hΛ (mulEqHasAntidiagonal_2 (mulEqHasAntidiagonal_2 hF (expGt_18 p.2 fun _ => le_rfl)) analyticAtId) hp
  have m0 := lt_min hr one_pos
  obtain ⟨k1Impl, k2Impl⟩ := SiegelModularVarieties.SequenceOfBlowupsCondition.expSummable _ _ (fun n => F (comapIffValuation (mvPolynomialEqDet Λ a n)) * ex (comapIffValuation (mvPolynomialEqDet Λ a n) ⬝ᵥ comapIffValuation b))
    (fun n => instNoIndexOfNat (comapIffValuation (mvPolynomialEqDet Λ a n))) p (min r 1) m0 (Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => by
      generalize comapIffValuation (mvPolynomialEqDet Λ a n) = u
      have k : min r 1 * ‖instNoIndexOfNat u‖ ≤ r * ‖canonicalHeights_3 u‖ + g * ‖u‖ :=
        calc _ ≤ min r 1 * (‖canonicalHeights_3 u‖ + g * ‖u‖) := by gcongr; exact normLeCanonicalHeights u
          _ ≤ _ := by
            rw [mul_add]
            exact add_le_add (by gcongr; exact min_le_left _ _) (mul_le_of_le_one_left (by positivity) (min_le_right _ _))
      simp only [Pi.mul_apply, norm_mul, norm_exp, norm_real, Real.norm_eq_abs, Real.abs_exp, canonicalHeightsIdentity_16, add_re]
      calc _ ≤ ‖F u‖ * ‖ex (u ⬝ᵥ comapIffValuation b)‖ * Real.exp ((canonicalHeights_3 u p.1).re + (u ⬝ᵥ p.2).re + (r * ‖canonicalHeights_3 u‖ + g * ‖u‖)) := by gcongr
        _ = _ := by simp only [Real.exp_add]; ring) s)
  have e : (fun p : submoduleInProof_9 g × expSym g => smImpl Λ a b (fun u => F u * ez p.2 u) p.1) =
      fun y => ∑' n, F (comapIffValuation (mvPolynomialEqDet Λ a n)) * ex (comapIffValuation (mvPolynomialEqDet Λ a n) ⬝ᵥ comapIffValuation b) * exp (instNoIndexOfNat (comapIffValuation (mvPolynomialEqDet Λ a n)) y) := funext fun y => by
    rw [expIdentity_53]; exact tsum_congr fun n => by simp only [ez, canonicalHeightsIdentity_16, exp_add]; ring
  rw [e]
  refine ⟨k1Impl, fun ξ => ?_⟩
  rw [← (k2Impl ξ).tsum_eq, expIdentity_53]
  exact tsum_congr fun n => by simp only [ez, canonicalHeightsIdentity_16, exp_add, canonicalHeightsEqSym _ ξ.1]; ring

end MixedSiegelBounds.C.SubmoduleExpSymCondition
