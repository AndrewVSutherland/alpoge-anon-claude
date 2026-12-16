import P.GaussianGeometryMethod.LiftsAndGenerators.ArithmeticAllDegreesFormCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction

namespace SubmoduleTopCondition

variable {p : ℕ} [Fact p.Prime]

theorem matrixTop {𝒜 σ B : Type} [Fintype σ] [DecidableEq σ] [Fintype B] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (s : WittVectorSubfieldCarrier p) {M : Matrix σ 𝒜 (WittVectorSubfieldCarrier p)} (hM : OrthonormalCondition M) :
    OrthonormalCondition (matrixInProof_83 top bot s M) := by
  have hsep : ∀ β β', bot β' ≠ top β := fun β β' h => Sum.inl_ne_inr (hinj h.symm)
  unfold OrthonormalCondition at hM ⊢
  rw [Fintype.linearIndependent_iff] at hM ⊢
  intro g hg
  set s₀ := s.coeff 0
  set g' : σ → ResidueGeometry.PrimeFieldClosure p := fun γ => g γ + ∑ β, if bot β = γ then g (top β) * s₀ else 0 with hg'
  have key : ∑ γ, g' γ • (fun l => (M γ l).coeff 0) = 0 := by
    rw [← hg]
    funext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, matrixInProof_83, hg']
    simp only [← WittVector.constantCoeff_apply, map_add, map_sum, apply_ite WittVector.constantCoeff, map_mul,
      map_zero]
    simp only [WittVector.constantCoeff_apply, add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum,
      mul_ite, ite_mul, mul_zero, zero_mul]
    congr 1
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [s₀]
    ring
  have h0 := hM g' key
  have htop : ∀ β, g (top β) = 0 := fun β => by
    have := h0 (top β)
    simpa [hg', hsep β] using this
  intro γ
  have := h0 γ
  simpa [hg', htop] using this

theorem matrixIdentity_595 {R 𝒜 σ B : Type} [CommRing R] [Fintype 𝒜] [Fintype B] [DecidableEq σ] (f : R →+* WittVectorSubfieldCarrier p)
    (top bot : B → σ) (c : R) (w : σ → 𝒜 → R) :
    (Matrix.of fun α l => f (matrixInProof_31 top bot (fun _ => c) w α l)) =
      matrixInProof_83 top bot (f c) (Matrix.of fun α l => f (w α l)) := by
  ext α l
  simp [matrixInProof_31, matrixInProof_83, map_add, map_sum, apply_ite f, map_mul]

end SubmoduleTopCondition

theorem topBot_6 : HeightTransferCondition_13 := by
  intro parInProof_21 typCondition_2 hRed A n S 𝒜 σ _ _ _ _ B _ Z w a top bot k R H N z C s e p m X T μ hinj hint hμ hsN hH hX hT hrep
  refine (parInProof_21 S).mono ((parInProof_21 S).and hrep (hRed S C s X T hsN hH hX hT)) le_rfl ?_
  rintro P hP ⟨⟨hfr, hvImpl⟩, hunitInProof_12, hunit, hred⟩
  have hMatrixIdentity_102 : OrthonormalCondition (matrixInProof_83 top bot (P.2 s) (Matrix.of fun α l => P.2 (w α l))) :=
    SubmoduleTopCondition.matrixTop hinj _ hfr
  have hFrMembership : MatrixCondition_2 P (matrixInProof_31 top bot (fun _ => s) w) := by
    unfold MatrixCondition_2
    rw [SubmoduleTopCondition.matrixIdentity_595]
    exact hMatrixIdentity_102
  refine ⟨hFrMembership, fun E hE => ?_⟩
  have hU := hE.1
  have cont := S.cont P hP
  set M : Matrix σ 𝒜 (WittVectorSubfieldCarrier P.1) := Matrix.of fun α l => P.2 (w α l) with hM
  set y : Fin k → (A.finrankBound P).M.F := fun v => S.ξ P.1 E (matrixInProof_83 top bot ((N v : ℤ) : WittVectorSubfieldCarrier P.1) M) a with cardInProof_146
  set Y := S.ξ P.1 E (matrixInProof_83 top bot (P.2 s) M) a with hKAlgebraMap
  have hy : ∀ v, S.mvPolynomialEqAeval (matrixInProof_31 top bot (fun _ => (N v : A.idealMvPowerSeries)) w) a P E = y v := fun v => by
    simp only [cardInProof_146, SubReadSurjReadData.mvPolynomialEqAeval, SubmoduleTopCondition.matrixIdentity_595, map_intCast, hM]
  have hY : S.mvPolynomialEqAeval (matrixInProof_31 top bot (fun _ => s) w) a P E = Y := by
    simp only [hKAlgebraMap, SubReadSurjReadData.mvPolynomialEqAeval, SubmoduleTopCondition.matrixIdentity_595, hM]
  have hValuationEqBy_4 : S.mvPolynomialEqAeval (matrixInProof_31 top bot (fun _ => s) w) ((k : ℝ≥0) • a) P E = (k : ℝ≥0) • Y := by
    simp only [hKAlgebraMap, SubReadSurjReadData.mvPolynomialEqAeval, SubmoduleTopCondition.matrixIdentity_595, hM]
    exact cont.matrixNeZero.smul _ _ _ _ hU hMatrixIdentity_102
  set r := valuationLtOne S a 0 with aevalCoeff_6
  have logInProof_151 : radius Y = r := hY ▸ ((typCondition_2 S P _ E hP hFrMembership hU).metric a a).2.1
  have hny : ∀ v, radius (y v) = r := fun v => hy v ▸ ((typCondition_2 S P _ E hP (hvImpl v).1 hU).metric a a).2.1
  have hn0Impl : radius (S.ξ P.1 E M a) = r := ((typCondition_2 S P w E hP hfr hU).metric a a).2.1
  have hu : ∀ v, dist (A.resInProof P (z v)) (y v) ≤ e := fun v => hy v ▸ (hvImpl v).2 E hE
  have hInjectiveEqAlgebraMap : Function.Injective fun v => onePointAlgebraicClosure (N v : ZMod P.1) := CombToNNRealTheory.injectiveGtZMod.comp hunitInProof_12
  have evalBoundInProof := (distBound_22 (A.finrankBound P).mass P.1 hInjectiveEqAlgebraMap (fun v => A.resInProof P (z v)) y (onePointSubfield_2 (P.2 s))).1
  have normLeMul := (distBound_22 (A.finrankBound P).mass P.1 hInjectiveEqAlgebraMap y y (onePointSubfield_2 (P.2 s))).2
  set h := evalIdentity_7 P.1 (fun v => onePointAlgebraicClosure (N v : ZMod P.1)) y (onePointSubfield_2 (P.2 s)) with hh
  have hPolynomialMembership := cont.aevalEqAlgebraMap E M a top bot k N y (P.2 s) hU hfr hinj hint hunitInProof_12 hunit
  have hd : ∀ v, dist (y v) (S.ξ P.1 E (matrixInProof_83 top bot (N v : WittVectorSubfieldCarrier P.1) M) a) = 0 := fun v => dist_self _
  simp only [hd, sub_zero, hn0Impl, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hPolynomialMembership
  have hip : k * r ^ 2 - μ ≤ conePairing h Y := by nlinarith
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hAddBound_20 : radius h ≤ k * r := normLeMul.trans_eq (by simp [hny])
  have hfarImpl : dist h ((k : ℝ≥0) • Y) ≤ √(2 * k * μ) := by
    apply Real.le_sqrt_of_sq_le
    rw [RadialMetricAction.integrableOnEqIoi, RadialMetricAction.valuationIdentity_3, RadialMetricAction.matrixIdentity_2, logInProof_151, NNReal.coe_natCast]
    have := pow_le_pow_left₀ (valueNonneg h) hAddBound_20 2
    nlinarith
  have hsum : ∑ v, dist (A.resInProof P (z v)) (y v) ≤ k * e :=
    (Finset.sum_le_sum fun v _ => hu v).trans_eq (by simp)
  rw [hValuationEqBy_4]
  calc dist (A.resInProof P (C.ringHomBound s)) ((k : ℝ≥0) • Y)
      ≤ dist (A.resInProof P (C.ringHomBound s)) (evalIdentity_7 P.1 (fun v => onePointAlgebraicClosure (N v : ZMod P.1)) (fun v => A.resInProof P (z v))
          (onePointSubfield_2 (P.2 s))) +
        dist (evalIdentity_7 P.1 (fun v => onePointAlgebraicClosure (N v : ZMod P.1)) (fun v => A.resInProof P (z v)) (onePointSubfield_2 (P.2 s))) h +
        dist h ((k : ℝ≥0) • Y) := dist_triangle4 _ _ _ _
    _ ≤ k * e + √(4 * (k * R) * S.η) + √(2 * k * μ) := by linarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod
