module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ShiftLastCoord
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.AlgebraMapMapRingHom
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.Matrix
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.InfinitePlaceLocalResolutionData
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.DistLeSum
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.CardBound
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.PowEqRange
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.CardLeExp
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.SuppRpowNonnegTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace HfdisjHflattenTheory

theorem mulLeS_2 (E : LocalResolutionData L) {v : LocalResolutionData.PrimesResLargeErrData L} {s : ℝ} (hs : 0 < s)
    (hvImpl : ∀ τ j d, (E.A : ℝ) * v τ j d ≤ s) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    (E.A : ℝ) * (E.coneAckMembershipNe v τ k μ : ℝ) ≤ s := by
  set v' : LocalResolutionData.PrimesResLargeErrData L := fun τ j d => E.A * v τ j d / s.toNNReal with hv'
  have hs' : (0 : ℝ≥0) < s.toNNReal := Real.toNNReal_pos.mpr hs
  have h1 : ∀ τ j d, v' τ j d ≤ 1 := by
    intro τ j d
    rw [hv', div_le_one hs', ← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ hs.le]
    exact hvImpl τ j d
  have h2 : (E.coneAckMembershipNe v' τ k μ : ℝ) ≤ 1 := by
    exact_mod_cast LocalResolutionData.AntitoneCoeToNNRealTheory.ToNNRealOneIntegrableFinsetSumTheory.oneBound_91 E h1 τ k μ
  have h3 : (E.coneAckMembershipNe v' τ k μ : ℝ) = (E.A : ℝ) / s * (E.coneAckMembershipNe v τ k μ : ℝ) := by
    simp only [LocalResolutionData.coneAckMembershipNe, hv']
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.coe_toNNReal _ hs.le]
    ring
  rw [h3] at h2
  calc (E.A : ℝ) * (E.coneAckMembershipNe v τ k μ : ℝ) = s * ((E.A : ℝ) / s * (E.coneAckMembershipNe v τ k μ : ℝ)) := by
        field_simp
    _ ≤ s * 1 := mul_le_mul_of_nonneg_left h2 hs.le
    _ = s := mul_one s

theorem finsuppIdentity_11 (E : LocalResolutionData L) {a₀ : ℝ} {f : (L ≃ₐ[ℚ] L) → ℝ → ℝ} {M : ℕ} (h0 : ∀ τ u, 0 ≤ f τ u)
    (hM : ∀ τ u, f τ u ≤ M) (τ : L ≃ₐ[ℚ] L) (j : ℕ) : E.flat a₀ f τ j ≤ M := by
  unfold LocalResolutionData.flat
  apply Nat.floor_le_of_le
  by_cases hNeInProof : ((fun μ => f τ (Real.log (a₀ / μ))) '' E.framePre_2 j).Nonempty
  · obtain ⟨y, hy⟩ := hNeInProof
    have hb : BddBelow ((fun μ => f τ (Real.log (a₀ / μ))) '' E.framePre_2 j) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨μ, _, rfl⟩
      exact h0 _ _
    refine (csInf_le hb hy).trans ?_
    obtain ⟨μ, _, rfl⟩ := hy
    exact hM _ _
  · rw [Set.not_nonempty_iff_eq_empty.mp hNeInProof, Real.sInf_empty]
    positivity

theorem flatEqZero (E : LocalResolutionData L) {a₀ : ℝ} {f g : (L ≃ₐ[ℚ] L) → ℝ → ℝ} (hg0 : ∀ τ u, 0 ≤ g τ u)
    (hd : ∀ τ u, f τ u = 0 ∨ g τ u = 0) (τ : L ≃ₐ[ℚ] L) (j : ℕ) (hf : E.flat a₀ f τ j ≠ 0) :
    E.flat a₀ g τ j = 0 := by
  unfold LocalResolutionData.flat at hf ⊢
  have h1 : 1 ≤ sInf ((fun μ => f τ (Real.log (a₀ / μ))) '' E.framePre_2 j) :=
    Nat.floor_pos.mp (Nat.pos_of_ne_zero hf)
  have hNeInProof : ((fun μ => f τ (Real.log (a₀ / μ))) '' E.framePre_2 j).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sInf_empty] at h1
    norm_num at h1
  obtain ⟨_, μ₀, hμ₀, rfl⟩ := hNeInProof
  have rEqZero : f τ (Real.log (a₀ / μ₀)) ≠ 0 := by
    intro h0
    have hle : sInf ((fun μ => f τ (Real.log (a₀ / μ))) '' E.framePre_2 j) ≤ f τ (Real.log (a₀ / μ₀)) := by
      by_cases hb : BddBelow ((fun μ => f τ (Real.log (a₀ / μ))) '' E.framePre_2 j)
      · exact csInf_le hb ⟨μ₀, hμ₀, rfl⟩
      · rw [Real.sInf_of_not_bddBelow hb, h0]
    rw [h0] at hle
    linarith
  have hg : g τ (Real.log (a₀ / μ₀)) = 0 := (hd τ _).resolve_left rEqZero
  have hb : BddBelow ((fun μ => g τ (Real.log (a₀ / μ))) '' E.framePre_2 j) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨μ, _, rfl⟩
    exact hg0 _ _
  have hle : sInf ((fun μ => g τ (Real.log (a₀ / μ))) '' E.framePre_2 j) ≤ 0 := by
    rw [← hg]
    exact csInf_le hb ⟨μ₀, hμ₀, rfl⟩
  exact Nat.floor_of_nonpos hle

theorem localResolutionDataLeTrans (E : LocalResolutionData L) {m q : ℕ} (h : E.TopCondition m m q) : E.NumberFieldCloseLogHeightSetupData m (m / 2) q := by
  apply LocalResolutionData.oneLeIffNeZeroNeZero (E := E)
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, le_trans ?_ h2, h3⟩
  have hP : 1 ≤ E.P := le_trans (by norm_num) E.mBound
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hP (Nat.mul_div_le m 2))


theorem addLtCard {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B} {K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl : ℕ}
    (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl) (hx : 3 ≤ subalgebraInProof.x) (p : R.supp) (hp : p ∈ R.logLeFinrank) :
    1 ≤ subalgebraInProof.mvPolynomialInProof_5 ∧ (subalgebraInProof.mvPolynomialInProof_5 : ℝ) ≤ R.Z ∧ (subalgebraInProof.I : ℝ) ≤ R.Z ∧ ((p.1.1.P : ℕ) : ℝ) ≤ R.Z ∧ 0 < subalgebraInProof.bMembership p.1 ∧
      subalgebraInProof.bMembership p.1 ≤ ((R.L' p).A : ℝ) ∧ (R.L' p).g.β ≤ subalgebraInProof.bMembership p.1 ∧
      (R.L' p).g.β * ((R.L' p).Z ^ 1)⁻¹ ≤ subalgebraInProof.bMembership p.1 * subalgebraInProof.x ^ (-8 : ℝ) := by
  have hx0 : (0 : ℝ) < subalgebraInProof.x := by linarith
  have hx1 : (1 : ℝ) ≤ subalgebraInProof.x := by linarith
  have hZImpl : (100 : ℝ) ≤ R.Z := R.hZBound
  have hZ0 : (0 : ℝ) < R.Z := by linarith
  have hG : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have hq : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.primeInProof_2.two_le
  have hq0Impl : (0 : ℝ) < R.q₀ := by linarith
  have ha : 0 ≤ a := R.hANonneg
  have hAevalIdentity_10 : (R.q₀ : ℝ) ^ 3 * subalgebraInProof.x ^ (8 : ℕ) ≤ R.Z := by
    refine le_trans ?_ R.hCardLeZ
    refine mul_le_mul (pow_le_pow_right₀ (by linarith) (by omega)) ?_ (by positivity) (by positivity)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have hSubalgebraEqPowNonneg : subalgebraInProof.x ^ (8 : ℕ) ≤ R.Z :=
    le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))) hAevalIdentity_10
  have differentiableOnEqExp : 0 < Real.log subalgebraInProof.x := Real.log_pos (by linarith)
  have hLogEqBy_5 : Real.log subalgebraInProof.x ≤ subalgebraInProof.x := Real.log_le_self hx0.le
  have hm1 : 1 ≤ subalgebraInProof.mvPolynomialInProof_5 := Nat.ceil_pos.mpr (by positivity)
  have hSubalgebraIdentity_75 : (1 : ℝ) ≤ subalgebraInProof.mvPolynomialInProof_5 := by exact_mod_cast hm1
  have hMaxEqPowLePowLeft : (subalgebraInProof.mvPolynomialInProof_5 : ℝ) ≤ subalgebraInProof.x ^ (8 : ℕ) := by
    have h1 : (subalgebraInProof.mvPolynomialInProof_5 : ℝ) < subalgebraInProof.x * Real.log subalgebraInProof.x ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : Real.log subalgebraInProof.x ^ 2 ≤ subalgebraInProof.x ^ 2 := pow_le_pow_left₀ differentiableOnEqExp.le hLogEqBy_5 2
    have h3 : subalgebraInProof.x * Real.log subalgebraInProof.x ^ 2 ≤ subalgebraInProof.x * subalgebraInProof.x ^ 2 := mul_le_mul_of_nonneg_left h2 hx0.le
    have h5 : (1 : ℝ) ≤ subalgebraInProof.x ^ 3 := one_le_pow₀ hx1
    have h6Impl : (2 : ℝ) ≤ subalgebraInProof.x ^ 5 := le_trans (by linarith) (le_self_pow₀ hx1 (by norm_num))
    have h8Impl : subalgebraInProof.x ^ 3 * 2 ≤ subalgebraInProof.x ^ 3 * subalgebraInProof.x ^ 5 := mul_le_mul_of_nonneg_left h6Impl (by positivity)
    have h7 : subalgebraInProof.x ^ 8 = subalgebraInProof.x ^ 3 * subalgebraInProof.x ^ 5 := by ring
    have h9Impl : subalgebraInProof.x * subalgebraInProof.x ^ 2 = subalgebraInProof.x ^ 3 := by ring
    rw [h7]
    linarith
  have hPc : K₀ < (p.1.1.P : ℕ) := (Finset.mem_filter.mp hp).2
  have realInProof_31 : (p.1.1.P : ℕ) ≤ R.q₀ ^ 2 := by
    rcases (R.mem_supp p.1).mp p.2 with h | h
    · exact h.2
    · exfalso
      have := R.hQBound
      omega
  have ncardInProof_6 : (5 : ℝ) ≤ ((p.1.1.P : ℕ) : ℝ) := by exact_mod_cast (R.pl p.1 p.2).mBound
  have hP0 : (0 : ℝ) < ((p.1.1.P : ℕ) : ℝ) := by linarith
  have hdimLe : ((p.1.1.P : ℕ) : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := by
    have : ((p.1.1.P : ℕ) : ℝ) ≤ (R.q₀ : ℝ) ^ 2 := by exact_mod_cast realInProof_31
    exact this.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hq3 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := one_le_pow₀ (by linarith)
  have hh : 0 < subalgebraInProof.h := lt_of_lt_of_le (by positivity) R.hGamLeSubalgebra
  have ha0 : 0 < subalgebraInProof.a₀ := mul_pos hh hx0
  have hβ : (R.L' p).g.β = subalgebraInProof.a₀ / (R.q₀ : ℝ) ^ 3 := (R.hEqInProof_5 p.1 p.2).trans R.β_eq
  have hbEq : subalgebraInProof.bMembership p.1 = subalgebraInProof.mvPolynomialInProof_5 * subalgebraInProof.a₀ / ((p.1.1.P : ℕ) : ℝ) := rfl
  have hSubalgebraEqDivPos_2 : 0 < subalgebraInProof.bMembership p.1 := by rw [hbEq]; exact div_pos (mul_pos (by linarith) ha0) hP0
  have hqm : (R.q₀ : ℝ) ^ 3 * subalgebraInProof.mvPolynomialInProof_5 ≤ R.Z :=
    le_trans (mul_le_mul_of_nonneg_left hMaxEqPowLePowLeft (by positivity)) hAevalIdentity_10
  refine ⟨hm1, ?_, ?_, ?_, hSubalgebraEqDivPos_2, ?_, ?_, ?_⟩
  · linarith [le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ subalgebraInProof.x ^ (8 : ℕ)) hq3]
  · refine le_trans subalgebraInProof.bMembership_3 (le_trans ?_ R.hCardLeZ)
    refine le_trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : a ≤ 4 * (a + 30))) ?_
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))
  · linarith [le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ (R.q₀ : ℝ) ^ 3) (one_le_pow₀ hx1 : (1 : ℝ) ≤ subalgebraInProof.x ^ (8 : ℕ))]
  · have hA : ((R.L' p).A : ℝ) = (R.L' p).g.β * R.Z :=
      Real.coe_toNNReal _ (by rw [hβ]; exact mul_nonneg (div_nonneg ha0.le (by positivity)) hZ0.le)
    rw [hA, hβ, hbEq, div_mul_eq_mul_div, div_le_div_iff₀ hP0 (by positivity)]
    have h1 : subalgebraInProof.mvPolynomialInProof_5 * subalgebraInProof.a₀ * (R.q₀ : ℝ) ^ 3 ≤ subalgebraInProof.a₀ * R.Z := by nlinarith
    have h2 : subalgebraInProof.a₀ * R.Z ≤ subalgebraInProof.a₀ * R.Z * ((p.1.1.P : ℕ) : ℝ) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    linarith
  · rw [hβ, hbEq, div_le_div_iff₀ (by positivity) hP0]
    have h1 : subalgebraInProof.a₀ * ((p.1.1.P : ℕ) : ℝ) ≤ subalgebraInProof.a₀ * (R.q₀ : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hdimLe ha0.le
    have h3 : 0 ≤ subalgebraInProof.a₀ * (R.q₀ : ℝ) ^ 3 := by positivity
    linarith [mul_le_mul_of_nonneg_right hSubalgebraIdentity_75 h3]
  · have hr : subalgebraInProof.x ^ (-8 : ℝ) = (subalgebraInProof.x ^ (8 : ℕ))⁻¹ := by
      rw [Real.rpow_neg hx0.le]
      congr 1
      exact_mod_cast Real.rpow_natCast subalgebraInProof.x 8
    rw [hr, hβ, hbEq, pow_one]
    show subalgebraInProof.a₀ / (R.q₀ : ℝ) ^ 3 * R.Z⁻¹ ≤ subalgebraInProof.mvPolynomialInProof_5 * subalgebraInProof.a₀ / ((p.1.1.P : ℕ) : ℝ) * (subalgebraInProof.x ^ (8 : ℕ))⁻¹
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : ((p.1.1.P : ℕ) : ℝ) * subalgebraInProof.x ^ (8 : ℕ) ≤ (R.q₀ : ℝ) ^ 3 * R.Z :=
      mul_le_mul hdimLe hSubalgebraEqPowNonneg (by positivity) (by positivity)
    have h2 : subalgebraInProof.a₀ * (((p.1.1.P : ℕ) : ℝ) * subalgebraInProof.x ^ (8 : ℕ)) ≤ subalgebraInProof.a₀ * ((R.q₀ : ℝ) ^ 3 * R.Z) :=
      mul_le_mul_of_nonneg_left h1 ha0.le
    have h3 : 0 ≤ subalgebraInProof.a₀ * ((R.q₀ : ℝ) ^ 3 * R.Z) := by positivity
    nlinarith

end HfdisjHflattenTheory

theorem expIdentityMemSubmoduleZMod_2 (hH : ZeroFreeHalfPlane.Field.QuantitativeImpl.NeZeroMeasurableConditionCondition L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ gamPrimitiveElementConstant_8 : ℕ, c₀ ≤ gamPrimitiveElementConstant_8 → ∀ (gam_2 primitiveElementConstantImpl c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl), x₀ ≤ subalgebraInProof.x →
    ∀ v : R.supp → Fin subalgebraInProof.I → LocalResolutionData.PrimesResLargeErrData L, (∀ p b, (R.L' p).SubringLocalResolutionDataCondition subalgebraInProof.mvPolynomialInProof_5 (subalgebraInProof.bMembership p.1) (v p b)) →
    ∀ (X : R.cardCharZero → MixedSampleSpace → expIdentity subalgebraInProof.w.D subalgebraInProof.q) (Xb : Fin subalgebraInProof.I → MixedSampleSpace → expIdentity subalgebraInProof.w.D R.q'), R.HaveISubalgebraCondition X Xb →
      ∀ p ∈ R.logLeFinrank,
        (R.valuationSubringSubalgebra p.1).b (R.submoduleZMod_17 X ⊞₂ R.subalgebraInProof_13 X Xb) ((R.valuationSubringSubalgebra p.1).isUnitIffEval (R.submoduleEqv p.1 p.2 (v p) X Xb)) ≤
            ∑ b, ((R.L' p).A : ℝ) * rangeIoi_6 subalgebraInProof.mvPolynomialInProof_5 ((R.L' p).coneAckMembershipNe (v p b)) + subalgebraInProof.bMembership p.1 * R.cardSubalgebra +
              (subalgebraInProof.I + 1) * subalgebraInProof.bMembership p.1 * subalgebraInProof.x ^ (-8 : ℝ) ∧
          subalgebraInProof.bMembership p.1 * R.cardSubalgebra - (subalgebraInProof.I + 1) * subalgebraInProof.bMembership p.1 * subalgebraInProof.x ^ (-8 : ℝ) ≤
            (R.valuationSubringSubalgebra p.1).b (R.subalgebraInProof_13 X Xb) ((R.valuationSubringSubalgebra p.1).isUnitIffEval (R.submoduleEqv p.1 p.2 (v p) X Xb)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cF, hF⟩ := SubalgebraGamPrimitiveElementData.algebraMapMapRingHom (L := L) β₀ A a K₀ Q cH
  obtain ⟨algebraMapInProof, hL⟩ := LeOfMaxLeRightLeOfMaxLeLeftTheory.matrixInProof_137 hH β₀ A a K₀ Q cH
  obtain ⟨k', mvPolynomialBound, hC⟩ := LocalResolutionData.infinitePlaceLocalResolutionData_3 hH 9 1
  obtain ⟨cUImpl, hU⟩ := LocalResolutionData.localResolutionDataSubring hH k'
  refine ⟨max (max cF algebraMapInProof) (max mvPolynomialBound cUImpl), fun gamPrimitiveElementConstant_8 hc gam_2 primitiveElementConstantImpl c B => ?_⟩
  have hcF : cF ≤ gamPrimitiveElementConstant_8 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hAlgebraMapLeT : algebraMapInProof ≤ gamPrimitiveElementConstant_8 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hcCImpl : mvPolynomialBound ≤ gamPrimitiveElementConstant_8 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have hcU : cUImpl ≤ gamPrimitiveElementConstant_8 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  obtain ⟨x₁, hx₁⟩ := hF gamPrimitiveElementConstant_8 hcF gam_2 primitiveElementConstantImpl c B
  obtain ⟨x₂, hx₂⟩ := hL gamPrimitiveElementConstant_8 hAlgebraMapLeT gam_2 primitiveElementConstantImpl c B
  refine ⟨max (max x₁ x₂) 3, fun subalgebraInProof R hx v hvImpl X Xb hJU p hp => ?_⟩
  have hx1 : x₁ ≤ subalgebraInProof.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x₂ ≤ subalgebraInProof.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : (3 : ℝ) ≤ subalgebraInProof.x := le_trans (le_max_right _ _) hx
  obtain ⟨hflatImpl, hColMembership, -, -, hadm, hadm', hNeZeroIdentity, -, -, hDLtQ, hcard, hSubgroupIdentity_2⟩ := hx₁ subalgebraInProof R hx1
  have hflatten := hx₂ subalgebraInProof R hx2 v hvImpl X Xb hJU p hp
  obtain ⟨hm1, realInProof_34, hIZ, hAddLeZ, hbEq, hsA, hSStrictBound, hErrBound⟩ := HfdisjHflattenTheory.addLtCard R hx3 p hp
  haveI := subalgebraInProof.neZeroInProof
  have hZImpl : (100 : ℝ) ≤ R.Z := R.hZBound
  have hZ1 : (1 : ℝ) ≤ R.Z := by linarith
  have ncardInProof_6 : 5 ≤ (R.L' p).P := (R.pl p.1 p.2).mBound
  have hOneBound_29 : 0 < (R.L' p).Υ := pow_pos (by omega) _
  have hmn : subalgebraInProof.mvPolynomialInProof_5 ≤ (R.L' p).sc.n := by
    show subalgebraInProof.mvPolynomialInProof_5 ≤ R.sc'.n
    rw [R.n'_eq]
    exact Nat.cast_le.mp (realInProof_34.trans (Nat.le_ceil _))
  have hr : ((subalgebraInProof.mvPolynomialInProof_5 / 2 : ℕ) : ℝ) ≤ (R.L' p).Z ^ 3 :=
    (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans (realInProof_34.trans (le_self_pow₀ hZ1 (by norm_num)))
  have hTopEqLeTrans_2 : R.q' ≤ (R.L' p).top := le_trans (Nat.le_mul_of_pos_right _ hOneBound_29) (hNeZeroIdentity p).2.2.1
  have hLogEqLogNatCastNonneg_5 : Real.log R.q' ≤ 2 * R.Z ^ 6 := by
    have hCastPosIdentity_2 : (0 : ℝ) < R.q' := by exact_mod_cast NeZero.pos R.q'
    have h1 : Real.log R.q' ≤ Real.log ((R.L' p).top : ℝ) :=
      Real.log_le_log hCastPosIdentity_2 (by exact_mod_cast hTopEqLeTrans_2)
    have h2 : Real.log ((R.L' p).top : ℝ) = (⌈R.Z ^ 5⌉₊ : ℝ) * Real.log ((R.L' p).P : ℝ) := by
      show Real.log (((R.L' p).P ^ ⌈R.Z ^ 5⌉₊ : ℕ) : ℝ) = _
      push_cast
      rw [Real.log_pow]
    have h3 : (⌈R.Z ^ 5⌉₊ : ℝ) ≤ 2 * R.Z ^ 5 := by
      have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ R.Z ^ 5)
      have : (1 : ℝ) ≤ R.Z ^ 5 := one_le_pow₀ hZ1
      linarith
    have hP1 : (1 : ℝ) ≤ ((R.L' p).P : ℝ) := by exact_mod_cast (le_trans (by norm_num) ncardInProof_6)
    have h4 : Real.log ((R.L' p).P : ℝ) ≤ R.Z := (Real.log_le_self (by positivity)).trans hAddLeZ
    have h5 := mul_le_mul h3 h4 (Real.log_nonneg hP1) (by positivity)
    have h6Impl : 2 * R.Z ^ 5 * R.Z = 2 * R.Z ^ 6 := by ring
    linarith
  have hTopIdentity_3 : subalgebraInProof.q * (R.L' p).Υ ≤ (R.L' p).top := by
    have h1 := (hNeZeroIdentity p).2.2.2
    have h2 : Real.exp (R.Z ^ 2) ≤ ((R.L' p).top : ℝ) := by
      show Real.exp (R.Z ^ 2) ≤ (((R.L' p).P ^ ⌈R.Z ^ 5⌉₊ : ℕ) : ℝ)
      push_cast
      have e1 : R.Z ^ 2 ≤ (⌈R.Z ^ 5⌉₊ : ℝ) :=
        (pow_le_pow_right₀ hZ1 (by norm_num)).trans (Nat.le_ceil _)
      have e2 : Real.exp 1 ≤ ((R.L' p).P : ℝ) := by
        have := Real.exp_one_lt_d9
        have : (5 : ℝ) ≤ ((R.L' p).P : ℝ) := by exact_mod_cast ncardInProof_6
        linarith
      calc Real.exp (R.Z ^ 2) ≤ Real.exp (⌈R.Z ^ 5⌉₊ : ℝ) := Real.exp_le_exp.mpr e1
        _ = Real.exp 1 ^ ⌈R.Z ^ 5⌉₊ := (Real.exp_one_pow _).symm
        _ ≤ ((R.L' p).P : ℝ) ^ ⌈R.Z ^ 5⌉₊ := pow_le_pow_left₀ (Real.exp_pos 1).le e2 _
    exact_mod_cast h1.trans h2
  have hCardLogEqBy : (R.L' p).cardLog (Fin subalgebraInProof.I) R.q' ≤ (R.L' p).Z ^ 9 := by
    unfold LocalResolutionData.cardLog
    rw [Fintype.card_fin]
    have hd : (Fintype.card (R.L' p).w.D : ℝ) ≤ R.Z := LocalResolutionData.REqIsGaloisTheory.REqIsGaloisTheory_3.cardBound_19 (R.L' p)
    have hlq : 0 ≤ Real.log R.q' := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
    have h1 : (subalgebraInProof.I : ℝ) * Fintype.card (R.L' p).w.D ≤ R.Z * R.Z :=
      mul_le_mul hIZ hd (by positivity) (by positivity)
    have h2 := mul_le_mul h1 hLogEqLogNatCastNonneg_5 hlq (by positivity)
    have h3 : R.Z * R.Z * (2 * R.Z ^ 6) = 2 * R.Z ^ 8 := by ring
    have h4 : R.Z ^ 9 = R.Z * R.Z ^ 8 := by ring
    have h5 : 2 * R.Z ^ 8 ≤ R.Z * R.Z ^ 8 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    show (subalgebraInProof.I : ℝ) * Fintype.card (R.L' p).w.D * Real.log R.q' ≤ R.Z ^ 9
    linarith
  have hframe : (R.L' p).CardInfinitePlaceCondition 9 R.subalgebraInProof_18 subalgebraInProof.mvPolynomialInProof_5 subalgebraInProof.q R.q' X Xb := by
    refine ⟨hm1, realInProof_34, hJU, ?_, ?_, ?_, hCardLogEqBy, hadm, hadm', hDLtQ, hTopIdentity_3, (hNeZeroIdentity p).2.2.1⟩
    · rw [Fintype.card_fin]
      exact hIZ.trans (le_self_pow₀ hZ1 (by norm_num))
    · exact hcard.trans (le_self_pow₀ hZ1 (by norm_num))
    · exact hSubgroupIdentity_2.trans (le_self_pow₀ hZ1 (by norm_num))
  have hdiscInProof_2 : ∀ b, MeasurableBddAboveCarrier.subringInProof_3 (R.L' p).g subalgebraInProof.mvPolynomialInProof_5 ((R.L' p).coneAckMembershipNe (v p b)) := fun b => (hvImpl p b).2.2.2.1
  have evalInProof_33 : ∀ b, (R.L' p).NeZeroSubmoduleCondition subalgebraInProof.mvPolynomialInProof_5 (subalgebraInProof.mvPolynomialInProof_5 / 2) ((R.L' p).Z ^ k')⁻¹ ((R.L' p).coneAckMembershipNe (v p b)) := by
    intro b
    obtain ⟨f, hf1, hf2, hf3Impl⟩ := (hvImpl p b).2.2.2.2
    exact hU (R.L' p) (LocalResolutionData.SubringLamCondition.mono hcU (R.hZBound_2 p.1 p.2)) subalgebraInProof.mvPolynomialInProof_5 (subalgebraInProof.mvPolynomialInProof_5 / 2) (v p b) f hm1 realInProof_34 hmn hr
      hf1 (hvImpl p b).2.2.2.1 hf2 hf3Impl
  have hMulIdentity_141 : ∀ b τ j μ, ((R.L' p).A : ℝ) * ((R.L' p).coneAckMembershipNe (v p b) τ j μ : ℝ) ≤ subalgebraInProof.bMembership p.1 :=
    fun b τ j μ => HfdisjHflattenTheory.mulLeS_2 _ hbEq (hvImpl p b).2.2.1 τ j μ
  have hPosLogIdentity : ∀ k τ u, 0 ≤ R.S k τ u := fun k τ u => (hflatImpl p (R.subalgebraInProof_18 k)).nonneg ⟨k, rfl⟩ τ u
  have hSLeMul : ∀ k τ u, R.S k τ u ≤ (subalgebraInProof.mvPolynomialInProof_5 : ℝ) / 2 := by
    intro k τ u
    have hsum := hColMembership p (R.subalgebraInProof_18 k) τ u
    have hinImpl : k ∈ Finset.univ.filter (fun k' => R.subalgebraInProof_18 k' = R.subalgebraInProof_18 k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hnn : ∀ i : ℕ, ∀ k' ∈ Finset.univ.filter (fun k' => R.subalgebraInProof_18 k' = R.subalgebraInProof_18 k),
        0 ≤ R.S k' ((R.L' p).frameInProof ^ i * τ) (u + (i : ℝ) * Real.log ((R.L' p).P : ℝ)) :=
      fun i k' hk' => (hflatImpl p (R.subalgebraInProof_18 k)).nonneg ⟨k', (Finset.mem_filter.mp hk').2⟩ _ _
    have h1 := Finset.single_le_sum
      (f := fun k' => R.S k' ((R.L' p).frameInProof ^ (0 : ℕ) * τ) (u + ((0 : ℕ) : ℝ) * Real.log ((R.L' p).P : ℝ)))
      (hnn 0) hinImpl
    have h2 := Finset.single_le_sum
      (f := fun i : ℕ => ∑ k' ∈ Finset.univ.filter (fun k' => R.subalgebraInProof_18 k' = R.subalgebraInProof_18 k),
        R.S k' ((R.L' p).frameInProof ^ i * τ) (u + (i : ℝ) * Real.log ((R.L' p).P : ℝ)))
      (fun i _ => Finset.sum_nonneg (hnn i))
      (Finset.mem_range.mpr (Nat.succ_pos _) : 0 ∈ Finset.range ((R.L' p).intermediateFieldAlgebraicClosure + 1))
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, add_zero] at h1 h2
    linarith
  have hfleImpl : ∀ k τ j, (R.L' p).flat subalgebraInProof.a₀ (R.S k) τ j ≤ subalgebraInProof.mvPolynomialInProof_5 := fun k τ j =>
    HfdisjHflattenTheory.finsuppIdentity_11 _ (hPosLogIdentity k)
      (fun τ u => (hSLeMul k τ u).trans (by linarith [(Nat.cast_nonneg subalgebraInProof.mvPolynomialInProof_5 : (0 : ℝ) ≤ subalgebraInProof.mvPolynomialInProof_5)])) τ j
  have hfdisj : ∀ k k', k ≠ k' → R.subalgebraInProof_18 k = R.subalgebraInProof_18 k' → ∀ τ j,
      (R.L' p).flat subalgebraInProof.a₀ (R.S k) τ j ≠ 0 → (R.L' p).flat subalgebraInProof.a₀ (R.S k') τ j = 0 :=
    fun k k' hNeInProof hb τ j hf => HfdisjHflattenTheory.flatEqZero _ (hPosLogIdentity k')
      (fun τ u => (hflatImpl p (R.subalgebraInProof_18 k)).disjointSpan ⟨k, rfl⟩ ⟨k', hb.symm⟩ τ u
        (fun h => hNeInProof (congrArg Subtype.val h))) τ j hf
  have hkeyImpl := hC (R.L' p) (LocalResolutionData.SubringLamCondition.mono hcCImpl (R.hZBound_2 p.1 p.2)) R.subalgebraInProof_18 subalgebraInProof.mvPolynomialInProof_5 subalgebraInProof.q R.q' X Xb hframe
    (subalgebraInProof.mvPolynomialInProof_5 / 2) (fun b => (R.L' p).coneAckMembershipNe (v p b)) (subalgebraInProof.bMembership p.1) hdiscInProof_2 evalInProof_33
    (HfdisjHflattenTheory.localResolutionDataLeTrans _ (hNeZeroIdentity p).1) (hNeZeroIdentity p).2.1 hr hMulIdentity_141 hsA hSStrictBound
    (fun k => (R.L' p).flat subalgebraInProof.a₀ (R.S k)) hfleImpl hfdisj
  have hI0 : 0 ≤ (subalgebraInProof.I : ℝ) * subalgebraInProof.bMembership p.1 * subalgebraInProof.x ^ (-8 : ℝ) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hbEq.le) (Real.rpow_nonneg (by linarith) _)
  refine ⟨?_, ?_⟩
  · have key1Impl : (R.valuationSubringSubalgebra p.1).b
        ((haveI := subalgebraInProof.neZeroInProof
          boxSum Finset.univ fun k => R.ℛ.fractionRingAlgebraMap ((R.L' p).idealInclusion ((R.L' p).flat subalgebraInProof.a₀ (R.S k))) subalgebraInProof.q (X k)) ⊞₂
          R.subalgebraInProof_13 X Xb)
        ((R.valuationSubringSubalgebra p.1).isUnitIffEval (R.submoduleEqv p.1 p.2 (v p) X Xb)) ≤
        ∑ b, ((R.L' p).A : ℝ) * rangeIoi_6 subalgebraInProof.mvPolynomialInProof_5 ((R.L' p).coneAckMembershipNe (v p b)) + subalgebraInProof.bMembership p.1 * R.cardSubalgebra +
          (R.L' p).g.β * ((R.L' p).Z ^ 1)⁻¹ := hkeyImpl.1
    linarith
  · have key2Impl : subalgebraInProof.bMembership p.1 * R.cardSubalgebra - (R.L' p).g.β * ((R.L' p).Z ^ 1)⁻¹ ≤
        (R.valuationSubringSubalgebra p.1).b (R.subalgebraInProof_13 X Xb) ((R.valuationSubringSubalgebra p.1).isUnitIffEval (R.submoduleEqv p.1 p.2 (v p) X Xb)) := hkeyImpl.2
    linarith

end ArtinLSeries.SuppRpowNonnegTheory

end
