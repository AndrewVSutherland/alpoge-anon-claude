import P.GaussianGeometryMethod.AllDegreesFormSteps.ArithmeticAllDegreesFormCondition
import P.LocalDegreesAtPrimes.LipschitzStepBounds.Submonoid
import P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
import P.Framework.SubmoduleSystems.CAT0Geometry.PriorityNormedAddCommGroup
import P.GaussianGeometryMethod.LiftsAndGenerators.AffineHeight2
import P.GaussianGeometryEstimates.Ultralimits.DistLePow
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction IsCompleteCAT0

namespace PlaceMatrixCondition
theorem addIdentityNegAddRevEq {L : Type*} [CompleteRankLattice L] (u w : L2Filtration L) : (u ⊞₂ w).shiftByNegFirstMoment = u.shiftByNegFirstMoment ⊞₂ w.shiftByNegFirstMoment := by
  symm
  rw [L2Filtration.shiftByNegFirstMoment, L2Filtration.shiftByNegFirstMoment, L2Filtration.shiftByNegFirstMoment, L2Filtration.natAbsIdentity_2, RadialMetricAction.boxMidIdentityEq, L2Filtration.natAbsIdentity_2, RadialMetricAction.boxMidIdentityEq,
    L2Filtration.natAbsIdentity, L2Filtration.addIdentity, neg_add_rev]

theorem powBoundInProof_539 {s D e : ℝ} (h : s ^ 2 - e ≤ s * D) : s ^ 2 - 2 * e ≤ D ^ 2 := by
  nlinarith [sq_nonneg (D - s)]

variable {𝔏 : Type} [CompleteRankLattice 𝔏] (v : GeometryPlace 𝔏)
theorem distBound_248 {x x' : L2Filtration 𝔏} {c : ℝ} (h : v.b x' (v.isUnitIffEval x) - conePairing x.shiftByNegFirstMoment x'.shiftByNegFirstMoment ≤ c)
    (h' : v.b x (v.isUnitIffEval x') - conePairing x'.shiftByNegFirstMoment x.shiftByNegFirstMoment ≤ c) :
    dist x.shiftByNegFirstMoment x'.shiftByNegFirstMoment ^ 2 - 6 * c - 4 * (radius x.shiftByNegFirstMoment * √c) ≤ dist (v.isUnitIffEval x) (v.isUnitIffEval x') ^ 2 := by
  have short : ∀ y z, dist (v.isUnitIffEval y) (v.isUnitIffEval z) ≤ dist y.shiftByNegFirstMoment z.shiftByNegFirstMoment := fun y z => (v.integralIdentityIdentity y z).1
  have two : (x ⊞₂ (2 : ℝ≥0) • x').shiftByNegFirstMoment = x.shiftByNegFirstMoment ⊞₂ (2 : ℝ≥0) • x'.shiftByNegFirstMoment := by
    rw [addIdentityNegAddRevEq, L2Filtration.eqOrNeFieldSimpEq]
  have hMatrixEqBy_27 : conePairing x.shiftByNegFirstMoment x'.shiftByNegFirstMoment + 2 * radius x'.shiftByNegFirstMoment ^ 2 ≤ conePairing x'.shiftByNegFirstMoment (x.shiftByNegFirstMoment ⊞₂ (2 : ℝ≥0) • x'.shiftByNegFirstMoment) := by
    have := matrixBound x'.shiftByNegFirstMoment x.shiftByNegFirstMoment ((2 : ℝ≥0) • x'.shiftByNegFirstMoment)
    rwa [matrixIdentity_2, matrixEqPow, matrixIdentity, NNReal.coe_ofNat] at this
  have d₀₁ : dist (v.isUnitIffEval (x ⊞₂ x')) (v.isUnitIffEval x) ≤ radius x'.shiftByNegFirstMoment := E.ValuationSubringMvPolynomial.distBound_93 v x x'
  have d₁₂ : dist (v.isUnitIffEval (x ⊞₂ x')) (v.isUnitIffEval (x ⊞₂ (2 : ℝ≥0) • x')) ≤ radius x'.shiftByNegFirstMoment := by
    refine (short _ _).trans ?_
    have e : (2 : ℝ≥0) • x'.shiftByNegFirstMoment = x'.shiftByNegFirstMoment ⊞₂ x'.shiftByNegFirstMoment := by
      simpa only [one_smul, one_add_one_eq_two] using (addIdentity_5 1 1 x'.shiftByNegFirstMoment).symm
    rw [two, addIdentityNegAddRevEq, e]
    simpa only [dist_self, zero_add, distIdentity_4] using distBound x.shiftByNegFirstMoment x'.shiftByNegFirstMoment x.shiftByNegFirstMoment
        (x'.shiftByNegFirstMoment ⊞₂ x'.shiftByNegFirstMoment)
  have hDistEqBy_21 : radius x'.shiftByNegFirstMoment ^ 2 - 2 * (c / 2) ≤
      (dist (v.isUnitIffEval x) (v.isUnitIffEval (x ⊞₂ (2 : ℝ≥0) • x')) / 2) ^ 2 := by
    refine powBoundInProof_539 ?_
    have evalBoundInProof := (abs_le.1 (E.ValuationSubringMvPolynomial.subLeDist_10 v x' (v.isUnitIffEval x) (v.isUnitIffEval (x ⊞₂ (2 : ℝ≥0) • x')))).1
    have low := (v.matrixEqDist x' (x ⊞₂ (2 : ℝ≥0) • x')).1
    rw [two] at low
    linarith
  have isOpenMemTarget : dist (v.isUnitIffEval (x ⊞₂ x')) (mid (v.isUnitIffEval x) (v.isUnitIffEval (x ⊞₂ (2 : ℝ≥0) • x'))) ≤ √c := by
    refine Real.le_sqrt_of_sq_le ((distBound_20 _ _ _).trans ?_)
    have h₁ := pow_le_pow_left₀ dist_nonneg d₀₁ 2
    have h₂ := pow_le_pow_left₀ dist_nonneg d₁₂ 2
    linarith
  have signIdentity : radius x.shiftByNegFirstMoment ^ 2 - 2 * (c + radius x.shiftByNegFirstMoment * √c) ≤
      dist (v.isUnitIffEval x') (mid (v.isUnitIffEval x) (v.isUnitIffEval (x ⊞₂ (2 : ℝ≥0) • x'))) ^ 2 := by
    refine powBoundInProof_539 ?_
    have evalBoundInProof := (abs_le.1 (E.ValuationSubringMvPolynomial.subLeDist_10 v x (v.isUnitIffEval x') (v.isUnitIffEval (x ⊞₂ x')))).1
    have low := (v.matrixEqDist x (x ⊞₂ x')).1
    have sup := matrixBound x.shiftByNegFirstMoment x.shiftByNegFirstMoment x'.shiftByNegFirstMoment
    have triImpl := mul_le_mul_of_nonneg_left ((dist_triangle_right (v.isUnitIffEval x') (v.isUnitIffEval (x ⊞₂ x')) _).trans
      (add_le_add le_rfl isOpenMemTarget)) (valueNonneg x.shiftByNegFirstMoment)
    rw [addIdentityNegAddRevEq] at low
    rw [matrixEqPow] at sup
    rw [matrixIdentity] at h'
    linarith
  have side : dist (v.isUnitIffEval x') (v.isUnitIffEval (x ⊞₂ (2 : ℝ≥0) • x')) ^ 2 ≤
      radius x.shiftByNegFirstMoment ^ 2 + radius x'.shiftByNegFirstMoment ^ 2 + 2 * conePairing x.shiftByNegFirstMoment x'.shiftByNegFirstMoment := by
    refine (pow_le_pow_left₀ dist_nonneg (short _ _) 2).trans ?_
    rw [two, integrableOnEqIoi, powEqMatrix, valuationIdentity_3, matrixIdentity_2, NNReal.coe_ofNat]
    linarith
  have cn := distBound_20 (v.isUnitIffEval x) (v.isUnitIffEval (x ⊞₂ (2 : ℝ≥0) • x')) (v.isUnitIffEval x')
  rw [integrableOnEqIoi, dist_comm]
  linarith
end PlaceMatrixCondition

theorem leTransSubNonneg : HeightTransferCondition_18 := by
  intro 𝔏 _ v x x' T c h h'
  have c0 : 0 ≤ c := le_trans (sub_nonneg.2 (v.matrixEqDist x x').1)
      (matrixIdentity x.shiftByNegFirstMoment x'.shiftByNegFirstMoment ▸ h')
  have mean : ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x')).shiftByNegFirstMoment = mid x.shiftByNegFirstMoment x'.shiftByNegFirstMoment := by
    rw [L2Filtration.eqOrNeFieldSimpEq, PlaceMatrixCondition.addIdentityNegAddRevEq, midIdentity, one_div]
  have mulMemOfReal : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have d₁ : dist (v.isUnitIffEval ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (v.isUnitIffEval x) ≤ 1 / 2 * dist x.shiftByNegFirstMoment x'.shiftByNegFirstMoment := by
    refine (v.integralIdentityIdentity _ _).1.trans_eq ?_
    rw [mean, dist_comm, mid, distIdentity_13 _ _ mulMemOfReal]
  have d₂ : dist (v.isUnitIffEval ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (v.isUnitIffEval x') ≤ (1 - 1 / 2) * dist x.shiftByNegFirstMoment x'.shiftByNegFirstMoment := by
    refine (v.integralIdentityIdentity _ _).1.trans_eq ?_
    rw [mean, mid, distIdentity_16 _ _ mulMemOfReal]
  have isOpenMemTarget : dist (v.isUnitIffEval ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (mid (v.isUnitIffEval x) (v.isUnitIffEval x')) ≤
      √(2 * c + radius x.shiftByNegFirstMoment * √c) := by
    refine Real.le_sqrt_of_sq_le ((distBound_20 _ _ _).trans ?_)
    have h₁ := pow_le_pow_left₀ dist_nonneg d₁ 2
    have h₂ := pow_le_pow_left₀ dist_nonneg d₂ 2
    have h₃ := PlaceMatrixCondition.distBound_248 v h h'
    linarith
  have matrixInProof_170 := v.distSubZero T (v.isUnitIffEval x) (v.isUnitIffEval x') _ mulMemOfReal
  have evalBoundInProof := (abs_le.1 (E.ValuationSubringMvPolynomial.subLeDist_10 v T (v.isUnitIffEval ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x')))
      (mid (v.isUnitIffEval x) (v.isUnitIffEval x')))).1
  have := mul_le_mul_of_nonneg_left isOpenMemTarget (valueNonneg T.shiftByNegFirstMoment)
  rw [mid] at evalBoundInProof this
  linarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits modularFormCard
open Arithmetic.E (submoduleInProof_16 subalgebraMvPolynomial submoduleInProof_21)

namespace SubmoduleCondition_15

variable {R 𝒜 𝒜' σ σ' : Type} [CommRing R]

theorem arithmeticAllDegreesForm_14 {τ : Type} (Z : τ → submoduleInProof_16) : subalgebraMvPolynomial Z Z 0 := by
  simp [subalgebraMvPolynomial, ResidueGeometry.eventProbability]

theorem elimGt_14 [Fintype 𝒜] [Fintype 𝒜'] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) :
    TopBotCondition (fun v : 𝒜 ⊕ 𝒜' → ℤ => v ∘ Sum.inl) w (inlInr_4 w w' ∘ Sum.inl) := by
  refine ⟨⟨fun _ _ => rfl, fun v => ⟨Sum.elim v 0, rfl⟩⟩, fun α v => ?_⟩
  simp [natDegreeIdentity, Fintype.sum_sum_type, inlInr_4]

theorem elimGt_28 [Fintype 𝒜] [Fintype 𝒜'] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) :
    TopBotCondition (fun v : 𝒜 ⊕ 𝒜' → ℤ => v ∘ Sum.inr) w' (inlInr_4 w w' ∘ Sum.inr) := by
  refine ⟨⟨fun _ _ => rfl, fun v => ⟨Sum.elim 0 v, rfl⟩⟩, fun α v => ?_⟩
  simp [natDegreeIdentity, Fintype.sum_sum_type, inlInr_4]

theorem matrixCondition_42 {A : SubmoduleMaskElimMaskData} (P : A.PrImpl) (w : σ → 𝒜 → A.idealMvPowerSeries) (w' : σ' → 𝒜' → A.idealMvPowerSeries)
    (hw : MatrixCondition_2 P w) (hw' : MatrixCondition_2 P w') : MatrixCondition_2 P (inlInr_4 w w') := by
  unfold MatrixCondition_2 OrthonormalCondition at *
  let f := (LinearEquiv.sumArrowLequivProdArrow 𝒜 𝒜' (ResidueGeometry.PrimeFieldClosure (P.1 : ℕ))
    (ResidueGeometry.PrimeFieldClosure (P.1 : ℕ))).symm.toLinearMap
  have key := (linearIndependent_inl_union_inr' hw hw').map' f (LinearEquiv.ker _)
  convert key using 1
  funext α l
  rcases α with α | α <;> rcases l with l | l <;> simp [f, inlInr_4]

end SubmoduleCondition_15

theorem hZMatrixCondition : HeightTransferCondition_17 := by
  intro finishInProof_4 finishInProof_3 A n S P 𝒜 σ 𝒜' σ' _ _ _ _ _ _ _ _ Z Z' w w' a a' y y' e e' p t hP hZImpl hZ' h
    h' ht
  have hF := SubmoduleCondition_15.matrixCondition_42 P w w' h.1 h'.1
  have existsMatrixPts : ∀ {τ : Type} [Fintype τ] (X : τ → submoduleInProof_16), submoduleInProof_21 1 X = X :=
    fun X => funext fun _ => ResidueGeometry.ILeSqrtOfSqLeTheory.locEqZ_2 _
  have hl : S.MatrixConditionZModCondition P (Sum.elim Z Z') (inlInr_4 w w' ∘ Sum.inl) a y e p := by
    have := (finishInProof_3 S P Z w a y e p hP h).carry (Sum.elim Z Z') (fun v => v ∘ Sum.inl) _ 1 0 hZImpl
      (by rw [existsMatrixPts]; exact SubmoduleCondition_15.arithmeticAllDegreesForm_14 Z) (SubmoduleCondition_15.elimGt_14 w w')
    simpa only [one_smul, sub_zero] using this
  have hr : S.MatrixConditionZModCondition P (Sum.elim Z Z') (inlInr_4 w w' ∘ Sum.inr) a' y' e' p := by
    have := (finishInProof_3 S P Z' w' a' y' e' p hP h').carry (Sum.elim Z Z') (fun v => v ∘ Sum.inr) _ 1 0
      hZ' (by rw [existsMatrixPts]; exact SubmoduleCondition_15.arithmeticAllDegreesForm_14 Z') (SubmoduleCondition_15.elimGt_28 w w')
    simpa only [one_smul, sub_zero] using this
  have hL : S.MatrixConditionZModCondition P (Sum.elim Z Z') (inlInr_4 w w') (inlInr_5 a (0 : σ' × Fin n → ℝ≥0)) y e
      p := by
    refine ⟨hF, fun E hE => ?_⟩
    rw [((finishInProof_4 S P (inlInr_4 w w') E hP hF hE.1).sub Sum.inl _ a Sum.inl_injective
      (fun _ _ => rfl) ?_).2]
    · exact hl.2 E hE
    · rintro ⟨α | α, j⟩ hx
      · exact absurd ⟨α, rfl⟩ hx
      · rfl
  have hR : S.MatrixConditionZModCondition P (Sum.elim Z Z') (inlInr_4 w w') (inlInr_5 (0 : σ × Fin n → ℝ≥0) a') y'
      e' p := by
    refine ⟨hF, fun E hE => ?_⟩
    rw [((finishInProof_4 S P (inlInr_4 w w') E hP hF hE.1).sub Sum.inr _ a' Sum.inr_injective
      (fun _ _ => rfl) ?_).2]
    · exact hr.2 E hE
    · rintro ⟨α | α, j⟩ hx
      · rfl
      · exact absurd ⟨α, rfl⟩ hx
  have hsum := (finishInProof_3 S P _ _ _ y e p hP hL).box _ y' e' t hR ht
  have hw : inlInr_5 a (0 : σ' × Fin n → ℝ≥0) + inlInr_5 0 a' = inlInr_5 a a' := by
    funext x
    rcases x with ⟨α | α, j⟩ <;> simp [inlInr_5]
  rwa [hw] at hsum

end Arithmetic.AllDegreesForm.GaussianGeometryMethod

end

end

namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod

private theorem logBound_436 {z : ℝ} (hz : 0 ≤ z) :
    z / 2 ≤ z - Real.log (LiftData.finInf z) ∧
      z - Real.log (LiftData.finInf z) ≤ z / 2 + Real.log 2 := by
  have hm : LiftData.finInf z = ⌊Real.exp (z / 2)⌋₊ := rfl
  have hy0 : 0 < Real.exp (z / 2) := Real.exp_pos _
  have hy1 : 1 ≤ Real.exp (z / 2) := Real.one_le_exp (by positivity)
  have hm1 : (1 : ℝ) ≤ LiftData.finInf z := by
    rw [hm]
    exact_mod_cast Nat.le_floor (by simpa using hy1)
  have subringIdentity_57 : (LiftData.finInf z : ℝ) ≤ Real.exp (z / 2) := by
    rw [hm]
    exact Nat.floor_le hy0.le
  have hymImpl : Real.exp (z / 2) < LiftData.finInf z + 1 := by
    rw [hm]
    exact Nat.lt_floor_add_one _
  have differentiableOnEqExp : Real.log (Real.exp (z / 2)) = z / 2 := Real.log_exp _
  constructor
  · have := Real.log_le_log (by linarith) subringIdentity_57
    linarith
  · have h2 : Real.exp (z / 2) / 2 ≤ LiftData.finInf z := by linarith
    have := Real.log_le_log (by positivity) h2
    rw [Real.log_div hy0.ne' two_ne_zero] at this
    linarith

private theorem cardMembershipLePow (x : ℝ) :
    ∀ (p : ℕ) (z : ℝ), (LiftData.cardMembership x p z).card ≤ 2 ^ p
  | 0, z => by simp [LiftData.cardMembership]
  | p + 1, z => by
    simp only [LiftData.cardMembership]
    rw [pow_succ, mul_two]
    exact (Finset.card_union_le _ _).trans
      (add_le_add (cardMembershipLePow x p _) (cardMembershipLePow x p _))

private theorem zLePow {x : ℝ} (hx : 1 ≤ x) (p : ℕ) :
    ∀ z : ℝ, 0 ≤ z → ∀ z' ∈ LiftData.cardMembership x p z,
      z ≤ 2 ^ p * z' ∧ 2 ^ p * z' ≤ z + 6 * x * (2 ^ p - 1) := by
  induction p with
  | zero =>
    intro z _ z' hz'
    simp only [LiftData.cardMembership, Finset.mem_singleton] at hz'
    subst hz'
    simp
  | succ p ih =>
    intro z hz z' hz'
    have step : ∀ w : ℝ, z / 2 ≤ w → w ≤ z / 2 + 3 * x → z' ∈ LiftData.cardMembership x p w →
        z ≤ 2 ^ (p + 1) * z' ∧ 2 ^ (p + 1) * z' ≤ z + 6 * x * (2 ^ (p + 1) - 1) := by
      intro w hw₁ hw₂ hw
      obtain ⟨h₁, h₂⟩ := ih w (by linarith) z' hw
      rw [pow_succ', mul_assoc]
      constructor <;> linarith
    simp only [LiftData.cardMembership, Finset.mem_union] at hz'
    obtain ⟨h₁, h₂⟩ := logBound_436 hz
    rcases hz' with hz' | hz'
    · exact step _ (by linarith) le_rfl hz'
    · exact step _ h₁ (by linarith [Real.log_two_lt_d9]) hz'

theorem hzDivLeIff : HeightTransferDepConditionCondition_5 := by
  intro x p z hx hz
  refine ⟨cardMembershipLePow x p z, fun z' hz' => ?_⟩
  obtain ⟨h₁, h₂⟩ := zLePow hx p z hz z' hz'
  have hp : (0 : ℝ) < 2 ^ p := by positivity
  constructor
  · rw [div_le_iff₀ hp]
    linarith
  · calc z' = 2 ^ p * z' / 2 ^ p := by field_simp
      _ ≤ (z + 6 * x * 2 ^ p) / 2 ^ p := by gcongr; linarith
      _ = z / 2 ^ p + 6 * x := by field_simp

end Arithmetic.AllDegreesForm.GaussianGeometryMethod

section

open NumberField Module
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod

private theorem padicValIntLeLog_2 (s : Finset Nat.Primes) {D : ℤ} (hD : D ≠ 0) :
    ((∑ P ∈ s, padicValInt P D : ℕ) : ℝ) * Real.log 2 ≤ Real.log |(D : ℝ)| := by
  have hdvd : (∏ P ∈ s, ((P : ℕ) : ℤ) ^ padicValInt P D) ∣ D := by
    refine Finset.prod_dvd_of_coprime (fun P _ Q _ hPQ => ?_) fun P _ => ?_
    · refine IsCoprime.pow (Int.isCoprime_iff_gcd_eq_one.2 ?_)
      rw [Int.gcd_natCast_natCast]
      exact (Nat.coprime_primes P.2 Q.2).2 fun h => hPQ (Subtype.ext h)
    · have := Fact.mk P.2
      exact padicValInt_dvd D
  have hle : (2 : ℤ) ^ (∑ P ∈ s, padicValInt P D) ≤ |D| := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun P _ => ?_).trans
      (Int.le_of_dvd (abs_pos.2 hD) ((dvd_abs _ _).2 hdvd))
    exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast P.2.two_le) _
  have hle' : (2 : ℝ) ^ (∑ P ∈ s, padicValInt P D) ≤ |(D : ℝ)| := by exact_mod_cast hle
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) hle'

theorem bGtCont : ArithmeticAllDegreesFormCondition_35 := by
  intro finishInProof_18 A n S₀ ξ bGt hκ cont
  obtain ⟨-, hcountImpl, -⟩ := finishInProof_18 A.F
  choose s hs using hcountImpl
  have mem : ∀ P ∈ S₀.W.sigma s, P.1 ∈ S₀.W := fun P hP => (Finset.mem_sigma.1 hP).1
  refine ⟨
    { c₀ := 2000
      bGt := bGt
      W := S₀.W.sigma s
      pmin := S₀.pmin
      memOfValuationLeOne := S₀.memOfValuationLeOne
      hP := fun P hP => S₀.hP P.1 (mem P hP)
      lam := S₀.lam
      κ := S₀.κ'
      hValueNonneg_3 := hκ
      ζ := S₀.ζ'
      ξ := ξ
      cont := fun P hP => cont P.1 (mem P hP)
      ratFuncSubmodule := S₀.ratFuncSubmodule
      TrdegOverCondition := S₀.TrdegOverCondition
      η := S₀.η
      one_le := S₀.one_le
      hValuePos_2 := S₀.hValuePos_2 },
    { mem := mem
      card := ?_
      eq := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      zeta := rfl }⟩
  have hD := discr_ne_zero A.F
  have hsum : S₀.W.card * finrank ℚ A.F ≤
      (S₀.W.sigma s).card + 2 * ∑ P ∈ S₀.W, padicValInt P (discr A.F) :=
    calc S₀.W.card * finrank ℚ A.F = ∑ _P ∈ S₀.W, finrank ℚ A.F := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ P ∈ S₀.W, ((s P).card + 2 * padicValInt P (discr A.F)) :=
          Finset.sum_le_sum fun P _ => hs P
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.card_sigma]
  have hsum' : (S₀.W.card : ℝ) * finrank ℚ A.F ≤
      (S₀.W.sigma s).card + 2 * ((∑ P ∈ S₀.W, padicValInt P (discr A.F) : ℕ) : ℝ) := by
    exact_mod_cast hsum
  have hvImpl := padicValIntLeLog_2 S₀.W hD
  have hL : 0 ≤ Real.log |(discr A.F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs hD)
  have hl2Impl := Real.log_two_gt_d9
  have hd : (0 : ℝ) < finrank ℚ A.F := Nat.cast_pos.2 finrank_pos
  have hv0Impl : (0 : ℝ) ≤ ((∑ P ∈ S₀.W, padicValInt P (discr A.F) : ℕ) : ℝ) := Nat.cast_nonneg _
  simp only [SubReadSurjReadData.card, SubmoduleMaskElimMaskData.dim, cfInProof]
  rw [mul_div_assoc', sub_le_iff_le_add, ← add_div, le_div_iff₀ hd]
  nlinarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction IsCompleteCAT0

namespace ElimLogCondition
section Weights
variable {n : ℕ} (j : Fin n)
theorem subMembershipIdentity_31 (l : ℕ) : subMembership (fun i => arithmeticAllDegreesForm_4 j (false, i)) l = if l ≤ j then 1 else 0 := by
  rw [subMembership, Finset.sum_eq_single j (fun i _ h => by simp [arithmeticAllDegreesForm_4, h]) (by simp)]
  simp [arithmeticAllDegreesForm_4]
theorem sumEqSub_6 {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    ∑ i : Fin n, (if (i : ℕ) + 1 = j then f i else 0) = if 0 < (j : ℕ) then f (j - 1) else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨j - 1, by omega⟩ : Fin n)
        (fun i _ hi => if_neg fun e => hi (Fin.ext (by simp; omega))) (by simp),
      if_pos (by simp; omega)]
  · exact Finset.sum_eq_zero fun i _ => if_neg (by omega)
theorem subMembershipEqAdd_2 (l : ℕ) : subMembership (fun i => arithmeticAllDegreesForm_4 j (true, i)) l = if l + 1 ≤
    j then 1 else 0 := by
  rw [subMembership, Finset.sum_congr rfl (g := fun i : Fin n => if (i : ℕ) + 1 =
      j then (if l ≤ (i : ℕ) then 1 else 0) else 0)
    fun i _ => by simp only [arithmeticAllDegreesForm_4, if_true]; split_ifs <;> rfl, sumEqSub_6 j fun i => if l ≤
                    i then (1 : ℝ≥0) else 0]
  split_ifs <;> first | rfl | omega
theorem lamBound_6 : SubMembershipCondition (fun i => arithmeticAllDegreesForm_4 j (false, i)) fun i =>
    arithmeticAllDegreesForm_4 j (true, i) := fun l => by
  simp only [subMembershipIdentity_31, subMembershipEqAdd_2]
  refine ⟨?_, ?_, le_rfl⟩ <;> split_ifs <;> first | omega | simp
theorem subEqCard_3 (κ : ℝ) :
    Ultralimits.eNNRealLeMetric n κ (fun i => arithmeticAllDegreesForm_4 j (false, i)) - Ultralimits.eNNRealLeMetric n κ
        (fun i => arithmeticAllDegreesForm_4 j (true, i)) = κ := by
  rw [Ultralimits.eNNRealLeMetric, Ultralimits.eNNRealLeMetric, Finset.sum_eq_single j (fun i _ h => by simp [arithmeticAllDegreesForm_4, h])
      (by simp),
    Finset.sum_congr rfl (g := fun i : Fin n => if (i : ℕ) + 1 =
        j then (((i : ℕ) : ℝ) + 1) * κ else 0)
      fun i _ => by simp only [arithmeticAllDegreesForm_4, if_true]; split_ifs <;> simp, sumEqSub_6 j fun i =>
                      ((i : ℝ) + 1) * κ]
  split_ifs with h
  · rw [Nat.cast_sub h]
    simp [arithmeticAllDegreesForm_4]
    ring
  · simp [arithmeticAllDegreesForm_4, Nat.eq_zero_of_not_pos h]
theorem sumBound_41 {A : SubmoduleMaskElimMaskData} (S : SubReadSurjReadData A n) :
    S.κ ≤ valuationLtOne S (arithmeticAllDegreesForm_4 j) 0 ^ 2 ∧ valuationLtOne S (arithmeticAllDegreesForm_4 j) 0 ^ 2 ≤
        n * S.κ * (∑ q, (arithmeticAllDegreesForm_4 j q : ℝ)) ^ 2 := by
  have mvPolynomialInProof := S.hValueNonneg_3
  have g0Impl : ∀ x y, 0 ≤ cardEqT Bool n S.κ x y := fun x y => by unfold cardEqT; split_ifs <;> positivity
  have g1 : ∀ x y, cardEqT Bool n S.κ x y ≤ n * S.κ := fun x y => by
    unfold cardEqT
    split_ifs
    · refine mul_le_mul_of_nonneg_right ?_ mvPolynomialInProof
      exact_mod_cast (show min (x.2 : ℕ) y.2 + 1 ≤ n by have := x.2.2; omega)
    · positivity
  have t0 : ∀ x y, 0 ≤ (arithmeticAllDegreesForm_4 j x : ℝ) * cardEqT Bool n S.κ x y * arithmeticAllDegreesForm_4 j y := fun x y =>
    mul_nonneg (mul_nonneg (NNReal.coe_nonneg _) (g0Impl x y)) (NNReal.coe_nonneg _)
  simp only [valuationLtOne, singleIdentityLeD, Pi.zero_apply, NNReal.coe_zero, sub_zero]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => t0 x y)]
  constructor
  · refine le_trans ?_ ((Finset.single_le_sum (fun y _ => t0 (false, j) y)
        (Finset.mem_univ (false, j))).trans
      (Finset.single_le_sum (f := fun x => ∑ y,
          (arithmeticAllDegreesForm_4 j x : ℝ) * cardEqT Bool n S.κ x y * arithmeticAllDegreesForm_4 j y)
        (fun x _ => Finset.sum_nonneg fun y _ => t0 x y) (Finset.mem_univ (false, j))))
    simp only [arithmeticAllDegreesForm_4, cardEqT, Bool.false_eq_true, if_false, if_true, NNReal.coe_one, one_mul,
        mul_one, min_self]
    exact le_mul_of_one_le_left mvPolynomialInProof (le_add_of_nonneg_left (Nat.cast_nonneg _))
  · rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have := mul_le_mul_of_nonneg_left (g1 x y)
        (mul_nonneg (arithmeticAllDegreesForm_4 j x).coe_nonneg (arithmeticAllDegreesForm_4 j y).coe_nonneg)
    linarith
end Weights

def finsuppEqAdd {R 𝒜 : Type} [CommRing R] (w : 𝒜 → R) (s : R) : Bool → 𝒜 ⊕ 𝒜 → R :=
  fun b => cond b (Sum.elim 0 w) (Sum.elim w fun l => s * w l)
def shift {𝒜 : Type} (N : ℤ) (v : 𝒜 ⊕ 𝒜 → ℤ) : 𝒜 ⊕ 𝒜 → ℤ := Sum.elim (fun α => N * v (.inr α)) 0
def ncardCard {K : ℕ} (v : Fin (K + 2)) : ℝ≥0 := if (v : ℕ) < 2 then 1 else 2⁻¹

theorem shiftGt_3 {R 𝒜 : Type} [CommRing R] [Fintype 𝒜] (w : 𝒜 → R) (N : ℤ) :
    TopBotCondition (fun v => v + shift N v) (finsuppEqAdd w 0) (finsuppEqAdd w N) := by
  refine ⟨⟨fun v v' => funext fun x => ?_, fun v => ⟨v + shift (-N) v, funext fun x => ?_⟩⟩,
      fun b v => ?_⟩
  · cases x <;> simp [shift]
    ring
  · cases x <;> simp [shift]
  · cases b <;> simp [natDegreeIdentity, finsuppEqAdd, shift, Fintype.sum_sum_type, mul_add, Finset.sum_add_distrib,
        mul_left_comm, mul_assoc]
theorem matrixIdentity_285 {A : SubmoduleMaskElimMaskData} {𝒜 : Type} (P : A.PrImpl) (w : 𝒜 → A.idealMvPowerSeries) (s : A.idealMvPowerSeries) :
    (Matrix.of fun α l => P.2 (finsuppEqAdd w s α l)) =
      matrixInProof_83 (fun _ : Unit => false) (fun _ => true) (P.2 s)
          (Matrix.of fun α l => P.2 (finsuppEqAdd w 0 α l)) := by
  ext b l : 1
  cases b <;> cases l <;> simp [finsuppEqAdd, matrixInProof_83]
theorem sumEqAdd_5 {K : ℕ} (a b : ℝ) : ∑ v : Fin (K + 2), (if (v : ℕ) < 2 then a else b) =
    2 * a + K * b := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_congr rfl fun i _ => if_neg (by simp)]
  simp
  ring
theorem minEqQ (K : ℕ) : ∑ v : Fin (K + 2), (ncardCard v : ℝ) = 2 + K / 2 := by
  rw [Finset.sum_congr rfl (g := fun v : Fin (K + 2) => if (v : ℕ) < 2 then (1 : ℝ) else 2⁻¹)
    fun v _ => by unfold ncardCard; split_ifs <;> simp, sumEqAdd_5]
  ring
theorem powLeDist_5 (mulMemOfReal : MetricSpaceDistCondition) {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {K : ℕ}
    {u y z : Fin (K + 2) → X}
    {r ρ e : ℝ} (tendstoGtAtTop : 0 < r) (he : 2 * e ≤ r) (hz : ∀ v, radius (z v) = r) (hy : ∀ v, radius (y v) = ρ)
    (hd : ∀ v, dist (y v) (z v) ≤ e) (hu : ∀ v, dist (u v) (ncardCard v • y v) ≤ 2) :
    r * ((2 + K / 2) * ρ - 2 * (K + 2) - 4 * e) - K * e ^ 2 ≤ ∑ v, r * (r - dist (u v) (z v)) := by
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum (f := fun v : Fin (K + 2) =>
    if (v : ℕ) < 2 then r * (ρ - 2 * e - 2) else r * (ρ / 2 - e ^ 2 / r - 2)) fun v _ => ?_)
  · rw [sumEqAdd_5]
    field_simp
    ring
  · have triImpl := dist_triangle (u v) (ncardCard v • y v) (z v)
    have hu := hu v
    unfold ncardCard at triImpl hu
    split_ifs at triImpl hu ⊢
    · have : ρ ≤ e + r := hy v ▸ (dist_triangle (y v) (z v) 0).trans (add_le_add (hd v) (hz v).le)
      rw [one_smul] at triImpl hu
      exact mul_le_mul_of_nonneg_left (by linarith [hd v]) tendstoGtAtTop.le
    · have := mulMemOfReal (y v) (z v) r e (hz v) (hd v) tendstoGtAtTop he
      rw [hy v] at this
      exact mul_le_mul_of_nonneg_left (by linarith) tendstoGtAtTop.le
theorem mulBoundInProof_15 {h S k r e G lam κ₁ : ℝ} (h0 : 0 ≤ h) (mvPolynomialInProof : 0 ≤ k) (e0 : 0 ≤ e) (valueNeZero_21 : 0 < lam)
    (hr : lam / 2 ≤ r)
    (hh : h ≤ k * (r + e)) (hG : (S - h) * r ≤ G) (EvalEvalCondition : 0 ≤ G) (submonoidInProof : G ≤ lam ^ 2 / 2)
    (hκ : G + e * lam ≤ κ₁) :
    h * (S - h) ≤ k * κ₁ := by
  rcases le_total (S - h) 0 with d | d
  · exact (mul_nonpos_of_nonneg_of_nonpos h0 d).trans (mul_nonneg mvPolynomialInProof (le_trans (by positivity) hκ))
  · have h₁ : S - h ≤ lam := le_of_mul_le_mul_right (by nlinarith [mul_le_mul_of_nonneg_left hr d])
        (half_pos valueNeZero_21)
    have h₂ := mul_le_mul_of_nonneg_left h₁ e0
    calc h * (S - h) ≤ k * (r + e) * (S - h) := mul_le_mul_of_nonneg_right hh d
      _ = k * ((S - h) * r + e * (S - h)) := by ring
      _ ≤ k * κ₁ := mul_le_mul_of_nonneg_left (by linarith) mvPolynomialInProof
end ElimLogCondition

end Arithmetic.AllDegreesForm.GaussianGeometryMethod

end

end
