import P.TranscendenceValuations.CurveOrbitPoints.ProjectivizationToD
import P.TranscendenceValuations.CurveOrbitPoints.POver
import P.TranscendenceValuations.CurveOrbitPoints.PderivDivisibility
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ProjectiveDynamics.CurveOrbitUltraproduct.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open FunctionFieldHeights (AlgebraicClosureCarrier addSubmonoidInProof SubfieldWittVectorCondition)
open ProjectiveDynamics.FramePlaceDimDimData (subalgebraInProof IsAlgebraicSubfieldCondition MvPolynomialAevalCondition)
open scoped Classical
open FunctionFieldHeights (asIdealEqP PlaceImpl)
abbrev Φ : Type := RatFunc AlgebraicClosureCarrier
instance : FunctionFieldHeights.IrreducibleSubmoduleCondition AlgebraicClosureCarrier Φ := FunctionFieldHeights.finiteOfFinrankEqSuccIntermediate RatFunc.transcendental_X RatFunc.adjoin_X
def sumIffAeval : Fin 2 → Φ := ![RatFunc.X, 1]
theorem valueNeZero_213 : sumIffAeval ≠ 0 := fun h => one_ne_zero (congrFun h 1)
theorem gEqZero_5 {G : addSubmonoidInProof AlgebraicClosureCarrier 1} {d : ℕ} (h : G.IsHomogeneous d) (z : aeval sumIffAeval G = 0) : G = 0 := by
  rw [← Polynomial.homogenize_eq_of_isHomogeneous h rfl, transcendental_iff.1 RatFunc.transcendental_X _
    ((comp_aeval_apply _ (Polynomial.aeval RatFunc.X) G).trans ((congrArg (aeval · G) (funext fun i => by
      fin_cases i <;> simp [sumIffAeval])).trans z)), Polynomial.homogenize_zero]
theorem aevalEqMul_3 {ι : Type} [Fintype ι] {G : ι → addSubmonoidInProof AlgebraicClosureCarrier 1} {m : ℕ} (h : ∀ i, (G i).IsHomogeneous m)
    (z : ∀ t, (∀ i, eval t (G i) = 0) → t = 0) : FunctionFieldHeights.ht AlgebraicClosureCarrier (fun i => aeval sumIffAeval (G i)) = m * FunctionFieldHeights.ht AlgebraicClosureCarrier sumIffAeval := by
  have : ∀ v : PlaceImpl AlgebraicClosureCarrier Φ, v.logUniv_3 (fun i => aeval sumIffAeval (G i)) = m * v.logUniv_3 sumIffAeval := fun v => by
    obtain ⟨x, hx⟩ := v.aevalEqMvPolynomial valueNeZero_213
    obtain ⟨i, hi⟩ := not_forall.1 fun h => hx.1 (z x h)
    exact PlaceImpl.nIdentity_10 (i := i) (fun j => ((PlaceImpl.aevalIff_9 (h j)).1 (v.placeAeval sumIffAeval _)).mono (add_zero _).ge)
      fun k => hi ((hx.aevalIff_9 (h i)).1 ((PlaceImpl.aevalIff_9 (h i)).2 k))
  simp only [FunctionFieldHeights.ht, this, ← mul_neg]
  exact ((AddMonoidHom.mulLeft (m : ℤ)).map_finsum (FunctionFieldHeights.supportGt_2 sumIffAeval)).symm
theorem algebraMapEqZero_6 (c : AlgebraicClosureCarrier) : asIdealEqP AlgebraicClosureCarrier (algebraMap AlgebraicClosureCarrier Φ c) = 0 := by
  simpa [-RatFunc.algebraMap_eq_C] using (FunctionFieldHeights.placeIdentity_2 (k := AlgebraicClosureCarrier) (algebraMap AlgebraicClosureCarrier Φ c)).symm
theorem valueEqZero_574 : asIdealEqP AlgebraicClosureCarrier (1 : Φ) = 0 := map_one (algebraMap AlgebraicClosureCarrier Φ) ▸ algebraMapEqZero_6 1
theorem placeIdentityPlaceEq (u : Φ) : asIdealEqP AlgebraicClosureCarrier u⁻¹ = asIdealEqP AlgebraicClosureCarrier u := by
  have := FunctionFieldHeights.placeIdentity_2 (k := AlgebraicClosureCarrier) u⁻¹
  simp only [PlaceImpl.orderIdentity, FunctionFieldHeights.placeIdentity] at this
  exact_mod_cast this.symm
theorem ht2Impl (u : Φ) : FunctionFieldHeights.ht AlgebraicClosureCarrier ![u, 1] = asIdealEqP AlgebraicClosureCarrier u :=
  le_antisymm (by simpa [valueEqZero_574] using FunctionFieldHeights.sumBound_54 (k := AlgebraicClosureCarrier) ![u, 1] (j := 1) one_ne_zero)
    (by simpa using FunctionFieldHeights.divNeZeroIffLe (k := AlgebraicClosureCarrier) ![u, 1] 0 1)
theorem valuePos_85 : 0 < FunctionFieldHeights.ht AlgebraicClosureCarrier sumIffAeval := (Nat.cast_pos.2 (FunctionFieldHeights.finrankBound_5 RatFunc.transcendental_X)).trans_eq (ht2Impl _).symm
theorem addBound_7 (u w : Φ) : FunctionFieldHeights.ht AlgebraicClosureCarrier ![1, u, w] ≤ asIdealEqP AlgebraicClosureCarrier u + asIdealEqP AlgebraicClosureCarrier w := by
  simpa [valueEqZero_574, Fin.sum_univ_succ] using FunctionFieldHeights.sumBound_54 (k := AlgebraicClosureCarrier) ![1, u, w] (j := 0) one_ne_zero
theorem mLeAdd (u w : Φ) : asIdealEqP AlgebraicClosureCarrier (u + w) ≤ asIdealEqP AlgebraicClosureCarrier u + asIdealEqP AlgebraicClosureCarrier w := by
  exact_mod_cast (FunctionFieldHeights.placeIdentityValueNonnegLe (k := AlgebraicClosureCarrier) (y := ![1, u, w]) (u := u + w) (j := 0) fun h => ⟨one_ne_zero, fun v _ => by
    simpa using (v.valuationIff_3 h).1 ((v.placeNegNeg ![1, u, w] 1).add (v.placeNegNeg ![1, u, w] 2))⟩).trans (addBound_7 u w)
theorem mLeAdd_3 (u w : Φ) : asIdealEqP AlgebraicClosureCarrier (u * w) ≤ asIdealEqP AlgebraicClosureCarrier u + asIdealEqP AlgebraicClosureCarrier w := by
  have := (FunctionFieldHeights.divNeZeroIffLe (k := AlgebraicClosureCarrier) ![1, u, w⁻¹] 1 2).trans (addBound_7 u w⁻¹)
  rw [placeIdentityPlaceEq, show ![1, u, w⁻¹] 1 / ![1, u, w⁻¹] 2 = u * w from div_inv_eq_mul u w] at this
  exact_mod_cast this

end ProjectiveDynamics.CurveOrbitUltraproduct.U
