import P.PureShimuraVarieties.DerivativeEstimates.ArithmeticActionIdentity

set_option autoImplicit false
noncomputable section
namespace PureShimura.Z.submonoidCondition
open Matrix Complex Filter Topology Metric PureShimura.L
open PureShimura.N (IsUnitCondition ComapIdentitySubmoduleCondition)
open PureShimura.AutomorphicForms (StarCastGtCondition cardEqT)
open PureShimura.AutomorphicForms.Y
open PureShimura.AutomorphicForms.P (mvPolynomialEqSum)
variable {D : Dt}

theorem metricStrictBound (a : D.IsCompactIndLinearIndependentYData) {t : Fin a.m → ℝ} (t0 : ∀ j, 0 ≤ t j) {x : MatrixMvPolynomialCondition D.n ℝ} (hx : x ∈ D.X) {g g' : FlipCondition D.n ℝ} (aevalMemSubmodule : StarCastGtCondition D g)
    (ra' : StarCastGtCondition D g') (e : g' * g = 1) (ht : D.subringInProof_7 (a.subringExt fun j => I * t j) x (g *ᵥ D.y₀)) (j : Fin a.m) :
    ∀ ζ ∈ ball (0 : ℂ) (t j), ∃ p, ComapIdentitySubmoduleCondition D (D.e2 (ζ • comapIdentity (g' *ᵥ fun i => (a.N j i : ℝ)))) D.y₀ p := fun ζ hζ => by
  have auImpl := comapIdentityConnectedComponentIn
  obtain ⟨p, hp⟩ := a.pos (Pi.single j ζ + fun j => I * t j) (fun k => by
    rcases eq_or_ne k j with rfl | n
    · have := (abs_im_le_norm ζ).trans_lt (mem_ball_zero_iff.1 hζ)
      rw [Pi.add_apply, Pi.single_eq_same, add_im, I_mul_im, ofReal_re]
      linarith [neg_abs_le ζ.im]
    · rw [Pi.add_apply, Pi.single_eq_of_ne n, zero_add, I_mul_im, ofReal_re]
      exact t0 k) x hx
  have hp1 : ComapIdentitySubmoduleCondition D (D.e2 (a.subringExt (Pi.single j ζ)) * D.e2 (a.subringExt fun j => I * t j)) x p := by
    rw [← (auImpl D).2.1]; exact hp
  have hp2 := (mulIdentity_6 auImpl hx (subringExt_2 auImpl a _) ht (subringExt_2 auImpl a _)).2 hp1
  have hp3 := (mulIdentity_6 auImpl mvPolynomialEqSum (ofRealInProof aevalMemSubmodule.1) (ofRealInProof_2 aevalMemSubmodule mvPolynomialEqSum) (subringExt_2 auImpl a _)).1 hp2
  have hPowEqZeroLe := (mulIdentity_6 auImpl mvPolynomialEqSum (N.AddEqOfEqSubTransposePowTheory.mulAssocMulNonsingInvCancelLeft (subringExt_2 auImpl a _) (ofRealInProof aevalMemSubmodule.1)) hp3 (ofRealInProof ra'.1)).1 (ofRealInProof_2 ra' hp3.1)
  have z1Impl : a.subringExt (Pi.single j ζ) = ζ • comapIdentity fun i => (a.N j i : ℝ) := by
    rw [Dt.IsCompactIndLinearIndependentYData.subringExt, Finset.sum_eq_single j (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_smul])
      (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]
    exact congrArg _ (funext fun i => (ofReal_intCast _).symm)
  refine ⟨g' *ᵥ p, ?_⟩
  rw [comapIdentityEqOfReal, ← mulVec_smul, ← z1Impl, mulIdentity_309 (ofRealInProof ra'.1) (ofRealEqOne_2 e)]
  exact hPowEqZeroLe

end PureShimura.Z.submonoidCondition
