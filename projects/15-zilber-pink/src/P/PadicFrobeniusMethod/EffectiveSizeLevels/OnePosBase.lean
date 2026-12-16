import P.PadicFrobeniusMethod.WeightSupportedMatrices.InvZpowMemOfMemErase
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.SubgroupZModModelCondition
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PowerSeriesExpansions.Q
open Matrix hiding inv_zpow
open PureShimura.PadicFrobenius PureShimura.PadicFrobenius.K Filter
open MvPolynomial hiding funext
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction Eqv isAlgebraicIff SubfieldWittVectorCondition dNotMemAdjoin ValuationLamCondition)
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank)
open AutomorphicForms.P (subalgebraInProof_6)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p d M k κ j : ℕ} {α β : FlipCondition D.n ℚ} {f : MatrixMvPolynomialCondition D.n ℝ → ℂ} {x : MatrixMvPolynomialCondition D.n ℝ}
theorem onePosBase (cn : AutomorphicForms.BasisAevalIdentityCondition) (sl : AdelicGaloisAction.SL) : MvPolynomialTopCondition_162 := fun finrankEqProd cs D C _ _ => ⟨1, one_pos, fun p _ e _ _ j => by
  generalize e.v = v
  obtain ⟨k, w⟩ := (C.base 3 three_pos dvd_rfl).1.full
  obtain ⟨T, t⟩ := (cs D (p ^ j) 3 three_pos).1
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 v.hp.1.one_lt
  obtain ⟨a, h⟩ := ((eventually_all_finset T).2 fun β _ => (eventually_imp_distrib_left (p := DenEqvCondition D D (p ^ j) β)).2 fun b =>
    eventually_all.2 fun i => (show ∀ᶠ a : ℕ in atTop, ∀ y ∈ D.X, v.ν (sNeMass k β (C.θ 3 · i) y) ≤ p ^ a * dNotMemAdjoin C v y by
      obtain ⟨M, m, s⟩ := (sl D _ (subsemiringDep_5 b)).1 3 three_pos
      obtain ⟨c, c0, h⟩ := ((finrankEqProd D C p v k (M * 3) w (by omega) (dvd_mul_left _ _)).1 1 (sNeMass k β (C.θ 3 · i))).2
        (by rw [mul_one]; exact subringInProof_38 (s k _ (subringGt_2 w i)) (dvd_mul_right _ _))
      refine ((tendsto_pow_atTop_atTop_of_one_lt p1).eventually_ge_atTop (v.ν c)⁻¹).mono fun a q y z => le_trans ?_
        (mul_le_mul_of_nonneg_right q (valuePos_17 v z).1.le)
      rw [le_inv_mul_iff₀ (v.ν.pos c0), ← map_mul, ← pow_one (dNotMemAdjoin C v y)]
      exact h.2.1 y z)).exists
  have u : ∀ α, DenEqvCondition D D (p ^ j) α → ∀ y ∈ D.X, dNotMemAdjoin C v (algebraicIndependentEqZero α y) ≤ p ^ a * dNotMemAdjoin C v y * v.ν (D.castGt (idealEqFinrank α) y) ^ k := fun α b y z => by
    obtain ⟨β, c, γ, g, e⟩ := t α b
    have b' : DenEqvCondition D D (p ^ j) β := by
      have := mulApplyOfRealAdd (subMembershipAddIff (inv_mem g)) b
      rwa [e, ← mul_assoc, show algebraMapIffMul γ⁻¹ * algebraMapIffMul γ = 1 from (L.idealIdentityIdentity γ).2, one_mul, one_mul] at this
    obtain ⟨-, i, q⟩ := valuePos_17 (C := C) v (x := algebraicIndependentEqZero α y) (b.2.1.2 y z)
    have := h β c b' i y z
    rwa [← mulIdentity_199 cn (subringGt_2 w i) g b' z, ← e, sNeMass, map_div₀, map_pow, div_le_iff₀ (pow_pos (v.ν.pos (castGtDistinct_2 cn b z).1) k),
      ← q] at this
  refine ⟨a + a, k, subringGt_2 w, fun α b y z y' z' => ?_⟩
  have primrecGtUnpair := u _ (addIff b) (algebraicIndependentEqZero α y') (b.2.1.2 y' z')
  have c := congrArg (v.ν · ^ k) ((castGtDistinct_2 cn b z').2 α⁻¹)
  simp only [mulEqOne_2 b, singleIdentity_4, AutomorphicForms.P.castGtEqOne cn z', map_one, one_pow, map_mul, mul_pow] at c
  rw [← mulIdentity_6, mulEqOne_2 b, adjoinIff] at primrecGtUnpair
  have n1 := (valuePos_17 (C := C) v z).1
  have n2Impl := (valuePos_17 (C := C) v z').1
  refine (mul_le_mul (u α b y z) (mul_le_mul_of_nonneg_left primrecGtUnpair (by positivity)) (by positivity) (by positivity)).trans_eq ?_
  linear_combination (-(p : ℝ) ^ (a + a) * (dNotMemAdjoin C v (algebraicIndependentEqZero α y') * (v.ν (D.castGt (idealEqFinrank α) y) ^ k * dNotMemAdjoin C v y))) * c⟩
end PureShimura.PowerSeriesExpansions.Q
