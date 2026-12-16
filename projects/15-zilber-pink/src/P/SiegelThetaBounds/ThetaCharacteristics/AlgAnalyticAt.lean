import P.SiegelThetaBounds.ThetaNullValues.SubIffHscalarCondition
import P.SiegelThetaBounds.ThetaCharacteristics.ValuationBound2
import P.SiegelThetaBounds.ThetaCharacteristics.MatrixIdentity
import P.SiegelThetaBounds.ThetaCharacteristics.XMemT

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.OfAssociativeAlgebraOfAssociativeTheory
open Matrix Complex SiegelModularVarieties.colIdentityMemValuationSubring
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open SiegelModularVarieties.GaloisOrbitLemmas SiegelModularVarieties.hPowIdentity_8

theorem inlInrAddBound (l1 : coefficientNormImpl) (logLeMul : ModelSequenceOfBlowupsCondition) (addBound_3 : LieSubmoduleCondition) (dimInProof_3 : LieSubmoduleSubmoduleCondition) (dimInProof_5 : LieSubmoduleSubmoduleCondition_3) (c0 : addSubgroupToAffine) (g2 : MumfordTateBounds.idealMvPowerSeries_3) (continuousLinearMapInProof : MumfordTateBounds.MvPolynomialIdealCondition)
    (impLieMem : MumfordTateBounds.MinpolyIdentitySubDepCondition) : LieSubmonoidCondition :=
  fun _ _ _ _ _ _ _ mk h4 a p _ inlInr_2 _ _ h => xMemT l1 logLeMul addBound_3 dimInProof_3 dimInProof_5 c0 g2 continuousLinearMapInProof impLieMem mk h4 a p inlInr_2 h

theorem mulMemP (y z : DerivationConstLinOrdCases g ℤ) (A : matrixSymplecticGroup g ℤ) : eNNRealIdentity (y * z) A = eNNRealIdentity y (eNNRealIdentity z A) := by
  ext i j
  exact congrFun (mulVec_mulVec (fun q : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g => A q.1 q.2) y z).symm (i, j)
theorem castInProof_16 (γ : submoduleAddSubmonoid g) (A : matrixSymplecticGroup g ℤ) : eNNRealIdentity (kroneckerMapCast_2 γ) A = γ.1 * A * (γ⁻¹).1 := by
  ext i j
  simp only [eNNRealIdentity, kroneckerMapCast_2, of_apply, kroneckerMap_apply, transpose_apply, mul_apply, Fintype.sum_prod_type,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem singleEqMatrix (y : DerivationConstLinOrdCases g ℤ) (a b : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) : eNNRealIdentity y (single b.1 b.2 1) a.1 a.2 = y a b := by
  simp only [eNNRealIdentity, of_apply]
  rw [Finset.sum_eq_single b (fun q _ h => ?_) (by simp)]
  · simp
  · rw [single_apply_of_ne _ _ _ _ _ fun e => h (Prod.ext e.1.symm e.2.symm), mul_zero]
theorem singleMatrix {l : ℕ} {y z : DerivationConstLinOrdCases g ℤ} (h : ∀ A, CoreCondition l (eNNRealIdentity y A) (eNNRealIdentity z A)) : Dv l (y - z) := fun a b => by
  have := h (single b.1 b.2 1) a.1 a.2
  rwa [Matrix.sub_apply, singleEqMatrix, singleEqMatrix] at this

theorem valuationEqOne_68 (O : ValuationSubring ℂ) {a b : ℕ} (d : a ∣ b) (h : O.valuation (b : ℂ) = 1) :
    O.valuation (a : ℂ) = 1 := by
  obtain ⟨c, rfl⟩ := d
  rw [Nat.cast_mul, map_mul] at h
  exact le_antisymm (valuationEqOne_19 _ a) (h.ge.trans (mul_le_of_le_one_right' (valuationEqOne_19 _ c)))
theorem matrixSubgroup (sys : MatrixSubmoduleCondition_2) {M l : ℕ} (analyticAtInProof : 0 < l) {c₀ : toLexInProof g M} {τ : Pt g} (h : τ ∈ pNeEval g)
    (n0 : spanBound M τ c₀ ≠ 0) : EvenAevalIdentityValuationData (2 * l) (matrixInProof_49 (2 * l)) (detNeAlgebraMap l c₀ τ) ∧ subgroupInProof_19 (2 * l) (detNeAlgebraMap l c₀ τ) := by
  obtain ⟨S, H⟩ := sys g (2 * l) (by omega) τ h
  rw [show ((2 * l : ℕ) : ℤ) = 2 * l by push_cast; rfl] at S H
  refine ⟨?_, fun a => (H a).imp fun m hm => div_ne_zero hm n0⟩
  convert mulGt_6 S (spanBound M τ c₀)⁻¹ using 2
  rw [detNeAlgebraMap, div_eq_inv_mul]
theorem subgroupConditionMatrix {l : ℕ} (analyticAtInProof : 0 < l) : SubgroupCondition l (matrixInProof_49 (2 * l)) := fun n h => by
  have l1 : (l : ℂ) ≠ 0 := by exact_mod_cast analyticAtInProof.ne'
  refine ((isPrimitiveRoot analyticAtInProof).zpow_eq_one_iff_dvd n).1 (Eq.trans ?_ h)
  rw [matrixInProof_49, ex, ex, ← exp_int_mul]
  congr 1; push_cast; field_simp; ring
theorem matrixIdentityIdentity_8 {M l : ℕ} (M0 : 0 < M) (analyticAtInProof : 0 < l) (c₀ c : toLexInProof g M) (τ : Pt g) {e : LtImpl g}
    (h : ∀ i, 4 * ((c i : ℕ) : ℤ) = M * e i) : detNeAlgebraMap l c₀ τ ((l : ℤ) • e) = matrixIdentity_3 M c₀ τ c := by
  rw [detNeAlgebraMap, matrixIdentity_3, submoduleEqMul_2, spanBoundIdentity_2 M τ c]
  congr 2
  funext i
  have : (4 : ℚ) * ((c i : ℕ) : ℤ) = M * e i := by exact_mod_cast h i
  rw [div_eq_div_iff (by positivity) (by positivity), Pi.smul_apply, smul_eq_mul]
  push_cast at this ⊢
  linear_combination -l * this
theorem matrixIdentity_1322 {M l : ℕ} (M0 : 0 < M) (d : 4 ∣ M) (analyticAtInProof : 0 < l) {c₀ : toLexInProof g M} {τ : Pt g}
    (S : EvenAevalIdentityValuationData (2 * l) (matrixInProof_49 (2 * l)) (detNeAlgebraMap l c₀ τ)) (e : LtImpl g) :
    ∃ n c, detNeAlgebraMap l c₀ τ ((l : ℤ) • e) = matrixInProof_49 (2 * l) n * matrixIdentity_3 M c₀ τ c := by
  obtain ⟨q, rfl⟩ := d
  have lt : ∀ i, (e i % 4).toNat * q < 4 * q := fun i => Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have := S.mapsToIdentity ((l : ℤ) • fun i => e i % 4) fun i => e i / 4
  rw [matrixIdentityIdentity_8 M0 analyticAtInProof c₀ (fun i => ⟨_, lt i⟩) τ fun i => by
    push_cast; rw [Int.toNat_of_nonneg (by omega)]; ring] at this
  refine ⟨_, _, Eq.trans (congrArg _ (funext fun i => ?_)) this⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -(l : ℤ) * Int.emod_add_mul_ediv (e i) 4
theorem valuationConditionValuation_2 {M l : ℕ} (M0 : 0 < M) (d : 4 ∣ M) (analyticAtInProof : 0 < l) {c₀ : toLexInProof g M} {τ : Pt g}
    (S : EvenAevalIdentityValuationData (2 * l) (matrixInProof_49 (2 * l)) (detNeAlgebraMap l c₀ τ)) (O : ValuationSubring ℂ) (h : ∀ c, matrixIdentity_3 M c₀ τ c ∈ O)
    {T : Finset (toLexInProof g M)} (q : CardSubalgebraCondition T) {χ : ℂ} (hχ : χ ∈ O) (e : χ * ∏ c ∈ T, matrixIdentity_3 M c₀ τ c = 1) :
    ValuationCondition O.valuation l (detNeAlgebraMap l c₀ τ) := fun a => by
  classical
  constructor
  · obtain ⟨n, c, e⟩ := matrixIdentity_1322 M0 d analyticAtInProof S a
    rw [e, map_mul, oneIdentity_31 _ S (by omega), one_mul]
    exact (O.valuation_le_one_iff _).2 (h c)
  · obtain ⟨c, hc, k⟩ := q.2 a
    choose m hm using k
    refine ⟨m, ?_⟩
    rw [show (l : ℤ) • a + (2 * l : ℤ) • m = (l : ℤ) • (a + (2 : ℤ) • m) by module,
      matrixIdentityIdentity_8 M0 analyticAtInProof c₀ c τ fun i => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination hm i]
    rw [← Finset.mul_prod_erase T _ hc, mul_left_comm] at e
    have := congrArg O.valuation e
    rw [map_mul, map_one] at this
    exact le_antisymm ((O.valuation_le_one_iff _).2 (h c)) (this.ge.trans (mul_le_of_le_one_right'
      ((O.valuation_le_one_iff _).2 (mul_mem hχ (prod_mem fun c _ => h c)))))
theorem isAlgebraicInProof_46 {M l : ℕ} (M0 : 0 < M) (d : 4 ∣ M) (analyticAtInProof : 0 < l) {c₀ : toLexInProof g M} {τ : Pt g}
    (S : EvenAevalIdentityValuationData (2 * l) (matrixInProof_49 (2 * l)) (detNeAlgebraMap l c₀ τ)) (h : ∀ c, IsAlgebraic ℚ (matrixIdentity_3 M c₀ τ c)) (a : LtImpl g) :
    IsAlgebraic ℚ (detNeAlgebraMap l c₀ τ a) := by
  have i1Impl : IsIntegral (integralClosure ℚ ℂ) (2 ^ g * detNeAlgebraMap l c₀ τ a) :=
    valuationLeMul S (by omega) (integralClosure ℚ ℂ).toSubring (fun m => by
      obtain ⟨n, c, e⟩ := matrixIdentity_1322 M0 d analyticAtInProof S ((2 : ℤ) • m)
      rw [show (2 * l : ℤ) • m = (l : ℤ) • (2 : ℤ) • m by module, e]
      refine IsIntegral.mul (IsIntegral.of_pow (n := 8 * (2 * l : ℤ).natAbs ^ 2) ?_ ?_) (h c).isIntegral
      · have := Int.natAbs_pos.2 (show (2 * l : ℤ) ≠ 0 by omega); positivity
      · rw [natAbsEqOne S]; exact isIntegral_one) a
  have := (isIntegral_algebraMap (R := ℚ) (A := ℂ) (x := (2 ^ g)⁻¹)).mul (isIntegral_trans (R := ℚ) _ i1Impl)
  rw [map_inv₀, map_pow, map_ofNat, inv_mul_cancel_left₀ (pow_ne_zero _ two_ne_zero)] at this
  exact this.isAlgebraic
theorem zIdentity_26 {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : IsAlgebraicValuationCondition O σ) {n : ℕ} (hn : O.valuation (n : ℂ) = 1)
    {z : ℂ} (e : z ^ n = 1) : σ z = z := by
  have n0 : n ≠ 0 := by rintro rfl; simp at hn
  have evalIff_4 := oneIdentity_27 O.valuation n0 e
  have z0 : z ≠ 0 := by rintro rfl; simp at evalIff_4
  have := h z (IsIntegral.of_pow (R := ℚ) (Nat.pos_of_ne_zero n0) (e ▸ isIntegral_one)).isAlgebraic
    ((O.valuation_le_one_iff _).1 evalIff_4.le)
  refine (div_eq_one_iff_eq z0).1 (oneIdentity_17 O.valuation hn (by rw [div_pow, ← map_pow, e, map_one, div_one]) ?_)
  rwa [div_sub_one z0, map_div₀, evalIff_4, div_one]

theorem algAnalyticAt (uniformPoints_3 : SubringSpanBoundCondition) (aevalIff_3 : LieSubmonoidCondition) (c0 : addSubgroupToAffine) (h4 : CoreConditionRingEquivCondition) (sys : MatrixSubmoduleCondition_2) : SubringLieCondition_2 := by
  rintro g M m lv I c₀ ⟨T, c₁⟩ τ τ' S X 𝔥 N₀ v l ⟨hτ, hτ', n0, hValueNeZero_40, commuteInProof_58, euImpl⟩ ⟨q, e1, e2, -⟩ alg a p lp lo
  obtain ⟨𝒯, ⟨M0, d, -⟩, -⟩ := lv.2.1
  have analyticAtInProof := lp.pos
  obtain ⟨S1, H1⟩ := matrixSubgroup sys analyticAtInProof hτ n0
  obtain ⟨S2Impl, H2⟩ := matrixSubgroup sys analyticAtInProof hτ' hValueNeZero_40
  simp only [fun c => (euImpl c).1] at e1
  simp only [fun c => (euImpl c).2] at e2
  have key : ∀ (O : ValuationSubring ℂ) σ, O.valuation (M * l : ℂ) = 1 → (∀ i, S i ∈ O) → IsAlgebraicValuationCondition O σ →
      (∀ c, σ (S (I.u c)) = S (I.u' c)) → ∀ γ : submoduleAddSubmonoid g, submonoidInProof_3 32 γ.1 → ValuationSubmonoidCondition (S I.ζ) (detNeAlgebraMap l c₀ τ) (detNeAlgebraMap l c₀ τ') O γ.1 →
      ∃ u, SrcTgtCoreConditionToRData σ τ τ' u ∧ CoreCondition 4 (u 4) 1 ∧ (fractionRingAlgebraMap l (u l) = fractionRingAlgebraMap l γ.1 ∨ fractionRingAlgebraMap l (u l) = -fractionRingAlgebraMap l γ.1) := by
    rintro O σ v1 hO valuationLtOne_6 hσ γ pm ⟨k', rel⟩
    rw [← Nat.cast_mul] at v1
    have valuationInProof_88 := valuationEqOne_68 O (Dvd.intro l rfl) v1
    have v2 : O.valuation 2 = 1 := valuationEqOne_68 O (a := 2) (Dvd.dvd.trans (by norm_num) d) valuationInProof_88
    have powBoundInProof_23 : 0 < 8 * M ^ 2 := by positivity
    have z1Impl : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 := by exact_mod_cast (isPrimitiveRoot powBoundInProof_23).pow_eq_one
    have evalIff_4 := oneIdentity_27 O.valuation powBoundInProof_23.ne' z1Impl
    obtain ⟨u, mk, isUnitComap, k, hk⟩ := uniformPoints_3 g M lv σ c₀ τ hτ τ' hτ' n0 (zIdentity_26 valuationLtOne_6 (by
      rw [show ((8 * M ^ 2 : ℕ) : ℂ) = 2 ^ 3 * M ^ 2 by push_cast; ring, map_mul, map_pow, map_pow, v2, valuationInProof_88]
      simp) z1Impl) fun c => by rw [← (euImpl c).1, ← (euImpl c).2, hσ]
    have hIsCoprimeEqPowRight : CoreCondition 32 (u 32) 1 := by
      have : 32 ∣ 2 * M := Nat.mul_dvd_mul_left 2 lv.1
      exact coreCondition_3 (mk.zModIdentity _ _ (by omega) this) (colIdentityMemValuationSubring.coreCondition this isUnitComap)
    have filterIdentity : 0 < 32 * l ^ 2 := by positivity
    have submonoidInProof := valuationConditionValuation_2 M0 d analyticAtInProof S1 O (fun c => (euImpl c).1 ▸ hO _) q (hO _) e1
    have G2 := valuationConditionValuation_2 M0 d analyticAtInProof S2Impl O (fun c => (euImpl c).2 ▸ hO _) q (hO _) e2
    have fr := vEqAlgebraicIndependent O.valuation l lo S2Impl H2 v2 (valuationEqOne_68 O (Dvd.intro_left M rfl) v1) (subgroupConditionMatrix analyticAtInProof) G2
      (.inl (coreCondition_3 (coreCondition_4 (mk.zModIdentity _ _ filterIdentity (Dvd.intro _ rfl))) hIsCoprimeEqPowRight)) pm
      (κ := ex (1 / (8 * M ^ 2)) ^ k' / ex (1 / (8 * M ^ 2)) ^ k) (by simp only [map_div₀, map_pow, evalIff_4]; simp)
      fun x => by
        have h1 := valuationLtOne_6 _ (isAlgebraicInProof_46 M0 d analyticAtInProof S1 (fun c => (euImpl c).1 ▸ alg _) x)
          ((O.valuation_le_one_iff _).1 (valuationCondition_2 _ S1 H1 (by omega) v2 submonoidInProof x).1)
        have h2 := O.valuation.map_add_lt h1 (rel x)
        rw [hk l _ filterIdentity dvd_rfl, commuteInProof_58, sub_add_sub_cancel] at h2
        have z0 := pow_ne_zero k (valueNeZero (1 / (8 * M ^ 2)))
        rwa [← mul_div_cancel₀ (ex (1 / (8 * M ^ 2)) ^ k') z0, mul_assoc, ← mul_sub, map_mul, map_pow, evalIff_4,
          one_pow, one_mul] at h2
    have co := colIdentityMemValuationSubring.matrixIff.1 (mk.zModIdentity l _ filterIdentity ⟨32 * l, by ring⟩)
    exact ⟨u, mk, coreCondition_3 (mk.zModIdentity 4 32 (by norm_num) (by norm_num)) (colIdentityMemValuationSubring.coreCondition (by norm_num) hIsCoprimeEqPowRight),
      fr.imp (fun h => co.trans (colIdentityMemValuationSubring.matrixIff.1 h)) fun h => co.trans ((colIdentityMemValuationSubring.matrixIff.1 h).trans (map_neg _ _))⟩
  by_cases ex : ∃ σ₀ u₀, ∃ γ₀ : submoduleAddSubmonoid g, SrcTgtCoreConditionToRData σ₀ τ τ' u₀ ∧ CoreCondition 4 (u₀ 4) 1 ∧
      (fractionRingAlgebraMap l (u₀ l) = fractionRingAlgebraMap l γ₀.1 ∨ fractionRingAlgebraMap l (u₀ l) = -fractionRingAlgebraMap l γ₀.1)
  swap
  · exact ⟨0, fun O σ a b c d γ e f => let ⟨u, h⟩ := key O σ a b c d γ e f; (ex ⟨σ, u, γ, h⟩).elim⟩
  obtain ⟨σ₀, u₀, γ₀, mk₀, f₀, s₀⟩ := ex
  refine ⟨kroneckerMapCast_2 γ₀ * v * kroneckerMapCast_2 γ₀⁻¹, fun O σ v1 hO valuationLtOne_6 hσ γ pm rel => singleMatrix fun A => ?_⟩
  obtain ⟨u, mk, f, s⟩ := key O σ v1 hO valuationLtOne_6 hσ γ pm rel
  obtain ⟨u', mk', hu'⟩ := (c0 g σ₀ τ τ' u₀ mk₀).1
  have i0 := colIdentityMemValuationSubring.matrixIff.1 (hu' l analyticAtInProof).1
  have i1Impl := congrArg (fractionRingAlgebraMap l) (mulEqOne_16 γ₀)
  have i2Impl := congrArg (fractionRingAlgebraMap l) (mulEqOne_16 γ)
  have i3Impl := congrArg (fractionRingAlgebraMap l) (mulEqOne_26 γ)
  rw [map_mul, map_one] at i0 i1Impl i2Impl i3Impl
  have s' : fractionRingAlgebraMap l (u' l) = fractionRingAlgebraMap l (γ₀⁻¹).1 ∨ fractionRingAlgebraMap l (u' l) = -fractionRingAlgebraMap l (γ₀⁻¹).1 :=
    s₀.imp (fun h => left_inv_eq_right_inv (h ▸ i0) i1Impl) fun h =>
      left_inv_eq_right_inv (h ▸ i0) (by rw [neg_mul_neg, i1Impl])
  have equivPerm : ∀ Y Z : matrixSymplecticGroup g ℤ, CoreCondition l (u' l * u l * Y) (Z * (u' l * u l)) ↔
      fractionRingAlgebraMap l (γ₀⁻¹).1 * fractionRingAlgebraMap l γ.1 * fractionRingAlgebraMap l Y = fractionRingAlgebraMap l Z * (fractionRingAlgebraMap l (γ₀⁻¹).1 * fractionRingAlgebraMap l γ.1) := fun Y Z => by
    rw [colIdentityMemValuationSubring.matrixIff]
    rcases s with s | s <;> rcases s' with s' | s' <;>
      simp only [map_mul, s, s', mul_neg, neg_mul, neg_neg, neg_inj]
  have := (equivPerm _ _).1 (aevalIff_3 g _ τ _ 𝔥 N₀ v ((h4 g).1 _ _ _ _ _ _ _ mk mk')
    (.inl (coreCondition_3 (matrixIffMulAssoc (coreCondition_2 _ _) (coreCondition_3 f (coreCondition_4 f₀))) (hu' 4 (by norm_num)).1)) a p l analyticAtInProof A
    ((γ₀⁻¹).1 * (γ.1 * A * (γ⁻¹).1) * γ₀.1) ((equivPerm _ _).2 (by
      simp only [map_mul, mul_assoc]
      rw [← mul_assoc (fractionRingAlgebraMap l γ₀.1), i1Impl, one_mul, i3Impl, mul_one])))
  simp only [mulMemP, castInProof_16, inv_inv]
  rw [colIdentityMemValuationSubring.matrixIff, map_mul, map_mul, map_mul, map_mul, ← one_mul (fractionRingAlgebraMap l γ.1), ← i1Impl, mul_assoc (fractionRingAlgebraMap l γ₀.1),
    mul_assoc (fractionRingAlgebraMap l γ₀.1), this]
  simp only [mul_assoc, i2Impl, mul_one]

end SiegelModularVarieties.OfAssociativeAlgebraOfAssociativeTheory
