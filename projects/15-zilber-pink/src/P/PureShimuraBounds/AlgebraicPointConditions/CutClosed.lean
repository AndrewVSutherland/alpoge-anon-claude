import P.PureShimuraBounds.AlgebraicPointConditions.AlgebraicNumbersIsAlgebraicCondition
import P.PureShimuraBounds.AlgebraicPointConditions.Restrict

set_option autoImplicit false
noncomputable section
open PureShimuraBounds.F
namespace PureShimura.SubmoduleCondition_4.M
open Matrix Complex PureShimura.Dt Metric Filter
open SiegelModularVarieties (MvPolynomialMetricCondition existsNeZeroInjective IdealIndRenameBindData)

theorem ackBound {s b C n T : ℕ} (b0Impl : 0 < b) (n0 : 0 < n) (h : (b * C * b) ^ n * T < s ^ n) :
    (b : ℝ) * (C * ((b : ℝ) * T ^ 2) ^ (1 / ((2 * n : ℕ) : ℝ))) < s := by
  refine lt_of_pow_lt_pow_left₀ (2 * n) s.cast_nonneg ?_
  rw [← mul_assoc, mul_pow, one_div, Real.rpow_inv_natCast_pow (by positivity) (by omega)]
  have : (b * C) ^ (2 * n) * (b * T ^ 2) ≤ ((b * C * b) ^ n * T) ^ 2 := by
    rw [mul_pow _ T, ← pow_mul', mul_pow _ b, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) b))
  exact_mod_cast this.trans_lt ((Nat.pow_lt_pow_left h two_ne_zero).trans_eq (pow_mul' _ _ _).symm)
theorem cutClosed (addBound_3 : F.LieSubmoduleCondition) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (dimInProof_5 : F.LieSubmoduleSubmoduleCondition_3) (al : CharZeroFamCondition) (t0 : SubMembershipIsLeastCondition) (t2 : ClosedCastCondition) : SubMembershipIsAlgebraicCondition_2 := by
  rintro D M κ _ θ 𝒯 M0 M3Impl B b C δ n ⟨b0Impl, PP, c, pb, re, h⟩ n0 V cut r T S T1 hS hp hj
  classical
  have hV : SiegelModularVarieties.F.ClosedImpl D.X (SiegelModularVarieties.F.isHomogeneousIdentity θ) V := cut.nontrivialTensorProduct subset_rfl
  replace t0 := t0 D M κ θ 𝒯 M0 M3Impl B
  have sp : ∀ p ∈ D.X, ∀ q ∈ D.X, IdealIndRenameBindData (θ p) (θ q) → subMembership_17 D M q ⊆ subMembership_17 D M p := fun p a q b e => by
    obtain ⟨u, w⟩ := (t0.2 p a).1.1
    obtain ⟨U, x, c, d⟩ := (t0.1 _).1 u
    exact (t0.2 q b).1.2 ⟨u, ackMembershipMembership (d ▸ (al D M κ θ 𝒯 M0 M3Impl B U x (submoduleSubmoduleIdentity c)).1.1) w b e⟩
  by_contra! hc
  have T2Impl : (1 : ℝ) ≤ T := Nat.one_le_cast.2 T1
  have b1Impl : (1 : ℝ) ≤ b := Nat.one_le_cast.2 b0Impl
  choose! q q1Impl q2Impl q3Impl using fun p (u : p ∈ S) => show ∃ q, IdealIndRenameBindData (θ p) (θ q) ∧ subMembership_17 D M q = subMembership_17 D M p ∧
      ∃ P ∈ PP, D.KillingFormToSubmoduleCondition P c q by
    have a := wInclusion_4 hV (hS p u).1
    obtain ⟨γ, b, P, d, e⟩ := re p a
    have f := (B.sep _ a _ e.1).2 ⟨γ, b, rfl⟩
    exact ⟨_, f, (sp _ a _ e.1 f).antisymm (sp _ e.1 _ a (invNeZeroSmulSmul f)), P, d, e⟩
  choose! v hvImpl using fun x (u : x ∈ S.image q) => show ∃ v : FlipCondition D.n ℤ, (x ∈ V ∧ D.sd x = r ∧ ∃ P ∈ PP, D.KillingFormToSubmoduleCondition P c x) ∧
      (∀ i j, |(v i j : ℝ)| ≤ b * T ^ 2) ∧ ∃ U N, D.IntegralIdentityLogCondition U x ∧ D.minpolyIdentity U x = D.sd x ∧ D.AddSubmonoidFormIsHomogeneousData U N v by
    obtain ⟨p, u', rfl⟩ := Finset.mem_image.1 u
    replace u := u'
    obtain ⟨a1, a2, N, a3, a4Impl⟩ := hS p u
    obtain ⟨P, b1Impl, b2Impl⟩ := q3Impl p u
    rw [← q2Impl p u] at a2 a4Impl
    obtain ⟨U, c1, c2, c3Impl⟩ := ((t0.2 _ b2Impl.1).2.2 N).1 a4Impl
    obtain ⟨v, d1, d2⟩ := (h P b1Impl).1 U _ N b2Impl (submoduleSubmoduleIdentity c1) c3Impl
    exact ⟨v, ⟨ackMembershipMembership hV a1 b2Impl.1 (q1Impl p u), (t0.2 _ b2Impl.1).2.1.symm.trans a2, P, b1Impl, b2Impl⟩,
      fun i j => (d1 i j).trans (by gcongr), U, N, c1, c2, c3Impl.1, d2⟩
  obtain ⟨P, hP, ha⟩ := Finset.exists_lt_of_sum_lt (s := PP) (f := fun _ => C δ (2 * n) * ((b : ℝ) * T ^ 2) ^ (1 / ((2 * n : ℕ) : ℝ)))
    (g := fun P => (((S.image q).filter (D.KillingFormToSubmoduleCondition P c)).card : ℝ)) (by
      rw [Finset.sum_const, nsmul_eq_mul]
      refine ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 pb) (by positivity)).trans_lt (ackBound b0Impl n0 hc)).trans_le ?_
      rw [← Finset.card_image_of_injOn (f := q) fun p u p' u' e => hp p u p' u' (by
        obtain ⟨s, a, b⟩ := q1Impl p u
        obtain ⟨s', a', b'⟩ := invNeZeroSmulSmul (q1Impl p' u')
        exact ⟨s' * s, mul_ne_zero a' a, by rw [b', ← e, b, smul_smul]⟩)]
      exact_mod_cast (Finset.card_le_card fun x u => Finset.mem_biUnion.2 ((hvImpl x u).1.2.2.imp fun a w =>
        ⟨w.1, Finset.mem_filter.2 ⟨u, w.2⟩⟩)).trans Finset.card_biUnion_le)
  obtain ⟨x, x1, x', x2Impl, y, w, y1Impl, y2, rfl, hRLeY, maxInProof, ofRealInv⟩ := (h P hP).2 δ (2 * n) V (by omega) cut _ _ v (by nlinarith) (fun x u => by
    obtain ⟨a1, a2, U, N, a3, -, a4Impl⟩ := hvImpl x (Finset.mem_filter.1 u).1
    exact ⟨a1.1, (Finset.mem_filter.1 u).2, ((addBound_3 D U x (submoduleSubmoduleIdentity a3)).2.2.2.2.2.2.2.2 N _ a4Impl x a3.1).2 (submoduleSubmoduleIdentity a3), a2⟩) ha
  replace x1 := (Finset.mem_filter.1 x1).1
  obtain ⟨a1, -, U, N, a3, a4Impl, ackBound_2⟩ := hvImpl x' (Finset.mem_filter.1 x2Impl).1
  have b0Impl : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have b1Impl := submoduleSubmoduleIff addBound_3 dimInProof_3 a3 (((addBound_3 D U _ (submoduleSubmoduleIdentity a3)).2.2.2.2.2.2.2.2 N _ ackBound_2 _ (y1Impl.2.1 0 b0Impl)).1 (hRLeY ▸ (ofRealInv 0 b0Impl).2))
  obtain ⟨W, j1Impl, j2Impl, hValuationSubringGtPowerSeries⟩ := t2 D M κ θ 𝒯 M0 M3Impl B V U N _ y w hV y1Impl y2 maxInProof hRLeY ackBound_2 (((dimInProof_5 D U _).1 a3).1 _ b1Impl)
    (((dimInProof_3 D U _ (submoduleSubmoduleIdentity a3)).1 _ b1Impl).2.trans (a4Impl.trans (a1.2.1.trans (hvImpl _ x1).1.2.1.symm))) ofRealInv
  obtain ⟨p, u, e⟩ := Finset.mem_image.1 x1
  rw [← e] at j2Impl hValuationSubringGtPowerSeries
  exact hj p u ⟨W, j1Impl, ackMembershipMembership j1Impl.1 j2Impl (wInclusion_4 hV (hS p u).1) (invNeZeroSmulSmul (q1Impl p u)), q2Impl p u ▸ hValuationSubringGtPowerSeries⟩

end PureShimura.SubmoduleCondition_4.M
