import P.PureShimuraBounds.EffectiveWitnesses.AckMonoLeftIterateSuccApply
import P.PureShimuraBounds.ZariskiClosureBounds.AffineHeight

set_option autoImplicit false
namespace PureShimuraBounds.J
open PureShimura
variable {F : Sc} {D : Dt} {R : ℕ}
def DifferentiableOnMetricCondition (F : Sc) : Prop := ∀ R, A 9 R ≤ F R
theorem valuationBoundContainsSpecialLe (g : submoduleCompletion F) : DifferentiableOnMetricCondition F := g.le
theorem addSubmonoidIff_2 : K.MvPolynomialTotalDegreeCondition_3 ℂ := K.P.mNePolynomial ℂ
theorem pairIdentityAck : K.MvPolynomialTotalDegreeCondition_3 ℝ := K.P.mNePolynomial ℝ
theorem pairIdentity (g : SubmoduleCompletionPairIdentityData F) {k : ℕ} (R : ℕ) (h : k ≤ 13 := by decide) : ack k R ≤ F R := (ack_mono_left R h).trans (g.pairIdentity R)
theorem ackBoundZeroLe (g : submoduleCompletion F) (s : mvPowerSeries_3 D R) (j : ℕ) : mvPowerSeries_3 D (F^[j] R) := dimBound_3 s (ackBound_7 g j.zero_le R)
theorem powIdentity_780 (F : Sc) (R : ℕ) : casesZero F R = F (F^[98] R) := Function.iterate_succ_apply' F 98 R
theorem powIdentity_164 (F : Sc) (R : ℕ) : casesZero F R = F (F (F^[97] R)) := (powIdentity_780 F R).trans (congrArg F (Function.iterate_succ_apply' F 97 R))
theorem powIdentity_1124 (F : Sc) (R : ℕ) : casesZero F R = F (F (F (F^[96] R))) := (powIdentity_164 F R).trans (congrArg (F <| F ·) (Function.iterate_succ_apply' F 96 R))
theorem subringInProof_30 (b : ContainsSpecialLinearImpl R) : subringInProof 3 R := ⟨by decide, dvd_rfl, le_trans (by decide) b⟩
theorem addBound_103 (g : submoduleCompletion F) (R : ℕ) : R + 2 ≤ F R :=
  (show R + 2 ≤ A 1 R from le_trans (by omega) (add_lt_ack 6 R).le).trans ((ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (by decide)).trans (g.le R))
theorem casesZero_4 (g : submoduleCompletion F) {j : ℕ} (h : j ≤ 882 := by decide) : A j (F R) ≤ casesZero F R := ValInvImpTheory.leRflSuccLe g h
end PureShimuraBounds.J
