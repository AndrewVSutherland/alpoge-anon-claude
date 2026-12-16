import P.PureShimuraVarieties.SiegelSets.Small
import P.PureShimuraVarieties.SiegelSets.EvalLeUniv

set_option autoImplicit false
set_option linter.all false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 800000
noncomputable section
namespace PureShimuraBounds.SiegelSetBounds.LinearIndependentEvalCondition
open PureShimura PureShimura.L PureShimura.N.endInProof Matrix K Complex Filter Topology
open SiegelModularVarieties (matrixInProof_33)
variable {D : Dt} {R m : ℕ} {y : MatrixMvPolynomialCondition D.n ℝ} {G : Fin m → FlipCondition D.n ℤ}
variable (s : mvPowerSeries_3 D R)
include s
theorem addBound_34 {r : ℕ} (l : r ≤ R) (h : matrixInProof_9 D r (R, y)) : ∃ a : D.IsCompactIndLinearIndependentYData, CsImpl (A 60 R) a ∧ y ∈ a.set := by
  obtain ⟨m, G, ⟨-, w, evalEqSuccAbove, ⟨G₀, g0Impl⟩, g⟩, x, σ, t, a, b, c, d⟩ := h
  obtain ⟨π, p1, p2, p3Impl⟩ := evalLeUniv s evalEqSuccAbove ⟨fun i j => (g0Impl.1 i j).trans (Nat.cast_le.2 l), g0Impl.2⟩
  obtain ⟨x₀, m0, -, E, T⟩ := evalEqSuccAbove
  have intermediateFieldFrame : (0 : ℝ) < R := Nat.cast_pos.2 (lt_of_lt_of_le (by decide) s.1)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = R * (D.n + 1) := ⟨_, rfl⟩
  have LatticeSubmoduleCondition : 0 < Q := hQ ▸ by positivity
  choose p γ q1Impl q2Impl using fun j => normLePow (Q • σ j)
  obtain ⟨N, hN⟩ : ∃ N : Fin m × Fin D.n × Bool → MatrixMvPolynomialCondition D.n ℤ, N = fun k => G k.1 *ᵥ p k.1 k.2 := ⟨_, rfl⟩
  have n1 : ∀ k, isAdicCompleteIdeal (zeroLocusGt (N k)) = matrixInProof_33 (G k.1) *ᵥ fun i => (p k.1 k.2 i : ℝ) := fun k => funext fun i => by
    simp [hN, isAdicCompleteIdeal, zeroLocusGt, matrixInProof_33, mulVec, dotProduct]
  have n2Impl : ∀ k, isAdicCompleteIdeal (zeroLocusGt (N k)) ∈ PureShimura.N.A.ev w 2 := fun k => let ⟨_, u, v⟩ := g k.1; u ((v.2 _).2 ⟨_, (n1 k).symm⟩)
  obtain ⟨m', e, t', li, t0, z⟩ := linearIndepOnEqSum (fun k => isAdicCompleteIdeal (zeroLocusGt (N k))) _ (⇑(Fintype.equivFin _).symm)
    ((fun k => t k.1 * Q⁻¹ * γ k.1 k.2) ∘ (Fintype.equivFin _).symm) fun j => mul_nonneg (mul_nonneg (b _).1 (inv_pos.2 LatticeSubmoduleCondition).le) (q1Impl _ _).1
  have valuationLtOne : ∀ u : Fin m' → ℝ, (∀ j, 0 ≤ u j) → TwoFamGenSymData D R (∑ j, u j • isAdicCompleteIdeal (zeroLocusGt (N (e j)))) := fun u u0 => by
    classical
    refine (congrArg (TwoFamGenSymData D R) ?_).mp (d (fun k => (∑ j, if e j = k then u j else 0) * Q) (fun k => Q⁻¹ • fun i => (p k.1 k.2 i : ℝ)) fun k =>
      ⟨mul_nonneg (Finset.sum_nonneg fun j _ => ite_nonneg (u0 j) le_rfl) LatticeSubmoduleCondition.le, fun i => ?_⟩)
    · simp only [mulVec_smul, n1, smul_smul, mul_inv_cancel_right₀ LatticeSubmoduleCondition.ne', Finset.sum_smul]
      rw [Finset.sum_comm]
      simp
    · show |(R : ℝ) * (Q⁻¹ * p k.1 k.2 i - σ k.1 i)| ≤ 1
      rw [show (R : ℝ) * (Q⁻¹ * p k.1 k.2 i - σ k.1 i) = (p k.1 k.2 i - Q * σ k.1 i) / (D.n + 1) by rw [hQ]; field_simp, abs_div,
        abs_of_pos (a := (D.n + 1 : ℝ)) (by positivity)]
      exact div_le_one_of_le₀ ((q1Impl k.1 k.2).2 i) (by positivity)
  have cp : IsCompact (Bl D R) ∧ Bl D R ⊆ D.X := ⟨(isCompact_closedBall (0 : MatrixMvPolynomialCondition D.n ℝ) R).of_isClosed_subset
    ((isClosedIdentity D.mem).2.inter (isClosed_le continuous_norm continuous_const)) fun _ k => mem_closedBall_zero_iff.2 k.2, fun _ => And.left⟩
  have toNNRealSubmodule := fun j => n2Impl (e j)
  refine ⟨⟨m', fun j => N (e j), _, cp, Fintype.linearIndependent_iff.2 fun u k j => Int.cast_eq_zero.1 (Fintype.linearIndependent_iff.1 li
    (fun j => u j) (funext fun i => by simpa [isAdicCompleteIdeal, zeroLocusGt] using congrArg (Int.cast : ℤ → ℝ) (congrFun k i)) j), mulIdentity_679 denProdPos m0 T toNNRealSubmodule,
    pos' denProdPos m0 T toNNRealSubmodule valuationLtOne PureShimura.N.AddMonoidHomLeftExpContinuousTheory.isNilpotentIdentity, sumGtNorm denProdPos m0 T toNNRealSubmodule valuationLtOne comapIdentityConnectedComponentIn PureShimura.N.AddMonoidHomLeftExpContinuousTheory.summableGtExp cp⟩, ⟨fun j i => ?_, ⟨R, ValInvImpTheory.powIdentity_2 le_rfl, rfl⟩,
      π, p1, fun j => p2 _ (toNNRealSubmodule j), p3Impl⟩, t', t0, x, a, ?_⟩
  · have : Dd (sAImpl s.1) D 0 := ⟨s⟩
    have k : ∀ j i, |p (e j).1 (e j).2 i| ≤ ((R * (D.n + 1) * R + (D.n + 1) : ℕ) : ℤ) := fun j i => Int.cast_le (R := ℝ).1 (by
      have := (abs_sub_abs_le_abs_sub _ _).trans ((q1Impl (e j).1 (e j).2).2 i)
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos LatticeSubmoduleCondition] at this
      push_cast
      rw [← hQ]
      linarith [mul_le_mul_of_nonneg_left (show _ ≤ (R : ℝ) from (b (e j).1).2 i) LatticeSubmoduleCondition.le])
    refine le_trans ?_ (Nat.cast_le.2 (subgroupEquivEval (sAImpl s.1) (D.n * (R * (R * (D.n + 1) * R + (D.n + 1)))) 60))
    obtain ⟨_, -, v, -⟩ := g (e j).1
    show |N (e j) i| ≤ _
    rw [hN]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun u _ => (abs_mul _ _).trans_le
      (mul_le_mul ((v i u).trans (Nat.cast_le.2 l)) (k j u) (abs_nonneg _) (Nat.cast_nonneg _))).trans_eq (by
        rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Nat.cast_mul, ← Nat.cast_mul]))
  · show D.subringInProof_7 (∑ j, (I * t' j) • fun i => (N (e j) i : ℂ)) x y
    rw [existsEqNegOfNatSmul fun j => N (e j)]
    refine (congrArg (fun Y => D.subringInProof_7 (I • comapIdentity Y) x y) (z.symm.trans ((Equiv.sum_comp (Fintype.equivFin _).symm
      fun k : Fin m × Fin D.n × Bool => (t k.1 * Q⁻¹ * γ k.1 k.2) • isAdicCompleteIdeal (zeroLocusGt (N k))).trans ?_))).mpr c
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← inv_smul_smul₀ LatticeSubmoduleCondition.ne' (σ j), q2Impl j]
    simp only [n1, mulVec_smul, mulVec_sum, Finset.smul_sum, mul_smul]
omit s
theorem supportMonomial_31 {F : ℕ → ℕ} (g : submoduleCompletion F) : supportMonomial_19 (casesZero F) := fun D R b s l y ⟨P, p, r⟩ => by
  have := ForAllDataInProof.intermediateFieldSubalgebraGt.sAImpl s.1
  have : Dd (sAImpl s.1) D 0 := ⟨s⟩
  have : ∀ i j, mulIdentity (sAImpl s.1) (P.1 i j).natAbs 0 := fun i j => .mulIdentityNatAbs (p i j).1
  have : mulIdentity (sAImpl s.1) (A 120 (A 47 R)) 167 := ⟨ValInvImpTheory.addIdentity_4.le⟩
  have := (logDet.subringLinearMap (s := sAImpl s.1) (elimCardMatrix (castLeMatrix s (ValInvImpTheory.powIdentity_2 (j := 47) le_rfl)))).comp
  have c0 : (0 : ℝ) < 1 / R := one_div_pos.2 (Nat.cast_pos.2 (lt_of_lt_of_le (by decide) s.1))
  have hc : K.CsImpl ℝ (sAImpl s.1) (1 / R : ℝ) 9 := ⟨K.integralBound (sAImpl s.1) 9⟩
  generalize (1 / R : ℝ) = c at r c0 hc
  have d : elimCard (A 170 R) fun ρ : ℝ => ∀ y, D.KillingFormToSubmoduleCondition P c y → matrixInProof_9 D (A 47 R) (ρ, y) := by
    unfold Dt.KillingFormToSubmoduleCondition SiegelModularVarieties.submoduleInProof_3 Matrix.IsSymm
    exact aMembership_2 (sAImpl s.1) 170
  exact (addBound_34 (castLeMatrix s (ValInvImpTheory.powIdentity_2 le_rfl)) (ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (by decide)) (asIdealIdentity_2 (ValInvImpTheory.factorialBound s.1) d (valuationIdentity_6 s p c0) (b := A 171 R) ValInvImpTheory.addIdentity_4.le le_rfl y r)).imp
    fun a k => ⟨integralBoundBound_3 k.1 (ValInvImpTheory.addIdentity_4.le.trans ((powBoundInProof_22 g R (i := 0) (k := 26)).trans (powBoundInProof_31 g l))), k.2⟩

end PureShimuraBounds.SiegelSetBounds.LinearIndependentEvalCondition
