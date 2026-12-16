import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound
import P.GaussianGeometryMethod.RandomIntegerVariables.ArithmeticElimInr2

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard
open Arithmetic.E (submoduleInProof_16 LocMeasureCondition subalgebraMvPolynomial submoduleInProof_21 ZModCondition)
open Arithmetic.E.RuleSystemTransfer (eNNRealIdentity topBot SubmoduleLiftCondition)

namespace SubmoduleSubgroupEquivCondition
variable {A : SubmoduleMaskElimMaskData} {n : ℕ} {L : LiftData A n}

private theorem lamOneLePowLe (h : L.FieldIdentitySubmatrixCondition) : 2 ≤ L.ρ := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h.arithmeticAllDegreesFormLe.1
  have hl : (L.U : ℝ) ^ 30 ≤ L.S.lam := h.lam.1
  have h9Impl : (2 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam := by
    have a : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 := one_le_pow₀ (by linarith)
    have b : (2 : ℝ) ≤ (L.U : ℝ) ^ 30 :=
      le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
    nlinarith
  have hρ : (L.U : ℝ) ^ 9 * L.S.lam ≤ L.ρ := Nat.le_ceil _
  exact_mod_cast h9Impl.trans hρ

private theorem lamLeTransLe (h : L.FieldIdentitySubmatrixCondition) : 2 ≤ L.ε / 10 := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h.arithmeticAllDegreesFormLe.1
  have hl : (L.U : ℝ) ^ 30 ≤ L.S.lam := h.lam.1
  have h5 : (0 : ℝ) < (L.U : ℝ) ^ 5 := by positivity
  have memComplSingletonIff_5 : (20 : ℝ) ≤ (L.U : ℝ) ^ 25 :=
    le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
  have key : 20 * (L.U : ℝ) ^ 5 ≤ L.S.lam := by
    calc 20 * (L.U : ℝ) ^ 5 ≤ (L.U : ℝ) ^ 25 * (L.U : ℝ) ^ 5 := by gcongr
      _ = (L.U : ℝ) ^ 30 := by ring
      _ ≤ L.S.lam := hl
  rw [LiftData.ε, div_div, le_div_iff₀ (by positivity)]
  linarith

private theorem mulBoundInProof_154 (h : L.FieldIdentitySubmatrixCondition) {G : ℝ} (hG : G ≤ n * L.S.κ * (L.U : ℝ) ^ 2) :
    2 * G / ((L.ρ - 1 : ℕ) : ℝ) ≤ L.ε / 100 := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h.arithmeticAllDegreesFormLe.1
  have hn : (n : ℝ) ≤ L.U / 10 := by
    have : ((10 * n : ℕ) : ℝ) ≤ L.U := by exact_mod_cast h.arithmeticAllDegreesFormLe.2.2
    push_cast at this
    linarith
  have hκ : L.S.κ ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2 := h.lam.2.2
  have hl : (L.U : ℝ) ^ 30 ≤ L.S.lam := h.lam.1
  have hLogEqMulPos : (0 : ℝ) < L.S.lam := lt_of_lt_of_le (by positivity) hl
  have two := lamOneLePowLe h
  have hc : ((L.ρ - 1 : ℕ) : ℝ) = (L.ρ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hρ : (L.U : ℝ) ^ 9 * L.S.lam ≤ L.ρ := Nat.le_ceil _
  have h9Impl : (2 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam := by
    have a : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 := one_le_pow₀ (by linarith)
    have b : (2 : ℝ) ≤ (L.U : ℝ) ^ 30 :=
      le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
    nlinarith
  have cpos : (0 : ℝ) < ((L.ρ - 1 : ℕ) : ℝ) := by
    have : (2 : ℝ) ≤ L.ρ := by exact_mod_cast two
    rw [hc]; linarith
  have continuousInProof_22 : (L.U : ℝ) ^ 9 * L.S.lam / 2 ≤ ((L.ρ - 1 : ℕ) : ℝ) := by rw [hc]; linarith
  have hNLeT_2 : (0 : ℝ) < (L.U : ℝ) ^ 5 := by positivity
  rw [div_le_iff₀ cpos]
  calc 2 * G ≤ 2 * ((L.U / 10) * (2 / 5 * (L.S.lam : ℝ) ^ 2) * (L.U : ℝ) ^ 2) := by
        have := L.S.hValueNonneg_3
        have : (n : ℝ) * L.S.κ ≤ (L.U / 10) * (2 / 5 * (L.S.lam : ℝ) ^ 2) :=
          mul_le_mul hn hκ this (by positivity)
        nlinarith [sq_nonneg (L.U : ℝ)]
    _ = 2 / 25 * (L.S.lam : ℝ) ^ 2 * (L.U : ℝ) ^ 3 := by ring
    _ ≤ (L.S.lam : ℝ) ^ 2 * (L.U : ℝ) ^ 4 / 200 := by
        have : 2 / 25 * (L.U : ℝ) ^ 3 ≤ (L.U : ℝ) ^ 4 / 200 := by
          have : 0 ≤ (L.U : ℝ) ^ 3 := by positivity
          nlinarith
        nlinarith [sq_nonneg (L.S.lam : ℝ)]
    _ = L.ε / 100 * ((L.U : ℝ) ^ 9 * L.S.lam / 2) := by
        rw [LiftData.ε]; field_simp; ring
    _ ≤ L.ε / 100 * ((L.ρ - 1 : ℕ) : ℝ) := by
        have : 0 ≤ L.ε / 100 := by rw [LiftData.ε]; positivity
        gcongr
end SubmoduleSubgroupEquivCondition

open SubmoduleSubgroupEquivCondition in
theorem repLoc : HeightTransferCondition_5 := by
  intro parInProof_21 fderivInProof_19 typCondition_2 lamInProof_85 A n L h 𝒜 σ _ _ _ _ 𝒜' _ _ Z Z' φ w w' a y g k D e m hk xEqZero hD
    rep evalEqZero_3 loc off shiftGt_2 card sum
  set c : ℝ≥0 := ((L.ρ - 1 : ℕ) : ℝ≥0) with hCEqAdd
  have two := lamOneLePowLe h
  have cpos : 0 < c := by rw [hCEqAdd]; exact_mod_cast (by omega : 0 < L.ρ - 1)
  have f1 : A.RangeStepCondition (k⁻¹ • y) := xEqZero.smul k⁻¹
  obtain ⟨y₃, f₃, hCposInProof, D₃, d₃⟩ :=
    A.supportMonomialLeDist (f1.inlConditionLeDist c) (L2Filtration.lowIteEqLeft (k⁻¹ • y) c) 1
  have lab : BinaryForms.IsIntegerStepWithin y₃ L.ρ := by
    have e1 : ⌈((1 : ℝ≥0) : ℝ) * (c : ℝ)⌉₊ + 1 = L.ρ := by
      rw [NNReal.coe_one, one_mul, hCEqAdd, NNReal.coe_natCast, Nat.ceil_natCast]
      omega
    rwa [e1] at hCposInProof
  have hD1 : A.D (k⁻¹ • y) ≤ D := by
    have e1 := A.natAbsEqMul_2 k⁻¹ 0 y
    rw [L2Filtration.natAbsEqX] at e1
    rw [e1, NNReal.coe_inv]
    calc (k : ℝ)⁻¹ * A.D y ≤ (k : ℝ)⁻¹ * (k * D) := by gcongr
      _ = D := by field_simp
  refine ⟨g • y₃, ⟨f₃.valuationStrictBound g, TransIsBigOCeilLtAddOneTheory.mapTopMapBot lab g, ?_⟩, ?_⟩
  · change A.D (A.toMassActSubmoduleSystemChainData.actFiltration g y₃) ≤ D
    rw [A.actNatAbsEq g f₃]
    calc A.D y₃ ≤ (1 : ℝ≥0) * A.D ((k⁻¹ • y).truncate c) := D₃
      _ ≤ A.D (k⁻¹ • y) := by rw [NNReal.coe_one, one_mul]; exact A.negLeNegIntegralMonoLe f1 c
      _ ≤ D := hD1
  refine (parInProof_21 L.S).mono rep le_rfl fun P hP hR => ?_
  have hπ : 0 < L.π := h.arithmeticOrder.1
  have hπ' : L.π ≤ 1 / 1000 := h.arithmeticOrder.2.1
  have m1 := (lamInProof_85 L.S P Z w (k • a) y (k * e) (90 * L.π) hP hR).smul k⁻¹
  rw [smul_smul, inv_mul_cancel₀ hk.ne', one_smul] at m1
  have algebraMapIdentity_6 : ((k⁻¹ : ℝ≥0) : ℝ) * (k * e) = e := by
    rw [NNReal.coe_inv]; field_simp
  rw [algebraMapIdentity_6] at m1
  have addBound : L.S.MatrixConditionZModCondition P Z w a y₃ (e + L.ε / 100 + 2) (90 * L.π) := by
    refine ⟨m1.1, fun E hE => ?_⟩
    have pl := typCondition_2 L.S P w E hP m1.1 hE.1
    have intermediateFieldIff : 0 ≤ valuationLtOne L.S a 0 := Real.sqrt_nonneg _
    have hPowEqBy_182 : valuationLtOne L.S a 0 ^ 2 ≤ n * L.S.κ * (L.U : ℝ) ^ 2 := by
      have s0 : 0 ≤ ∑ x, (a x : ℝ) := Finset.sum_nonneg fun _ _ => (a _).coe_nonneg
      have mulIdentity_16 : 0 ≤ (n : ℝ) * L.S.κ := mul_nonneg n.cast_nonneg L.S.hValueNonneg_3
      calc valuationLtOne L.S a 0 ^ 2 ≤ (√(n * L.S.κ) * ∑ x, (a x : ℝ)) ^ 2 :=
            pow_le_pow_left₀ intermediateFieldIff (fderivInProof_19 L.S a 0).2.1 2
        _ = n * L.S.κ * (∑ x, (a x : ℝ)) ^ 2 := by rw [mul_pow, Real.sq_sqrt mulIdentity_16]
        _ ≤ n * L.S.κ * (L.U : ℝ) ^ 2 := by gcongr
    have hDistEqBy_25 : dist ((L.S.mvPolynomialEqAeval w a P E).truncate c) (L.S.mvPolynomialEqAeval w a P E) ≤ L.ε / 100 := by
      refine (pl.clip a c cpos).trans ?_
      have := mulBoundInProof_154 h hPowEqBy_182
      rwa [hCEqAdd, NNReal.coe_natCast]
    have d1 : dist (A.resInProof P y₃) (A.resInProof P ((k⁻¹ • y).truncate c)) ≤ 2 := by
      refine ((A.distBound_3 P).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul]
      simpa only [one_smul] using d₃
    have d2 : dist (A.resInProof P ((k⁻¹ • y).truncate c)) ((L.S.mvPolynomialEqAeval w a P E).truncate c) ≤ e := by
      rw [A.resIdentity_10]
      refine ((L2Filtration.lipschitzWithGtLam c).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul]
      exact m1.2 E hE
    linarith [dist_triangle (A.resInProof P y₃) (A.resInProof P ((k⁻¹ • y).truncate c)) (L.S.mvPolynomialEqAeval w a P E),
      dist_triangle (A.resInProof P ((k⁻¹ • y).truncate c)) ((L.S.mvPolynomialEqAeval w a P E).truncate c) (L.S.mvPolynomialEqAeval w a P E)]
  have zMod_4 := (lamInProof_85 L.S P Z w a y₃ _ _ hP addBound).isOpenMemTarget y₃ _ L.π (by rw [dist_self, zero_add])
    (by linarith)
  obtain ⟨E, hE⟩ := evalEqZero_3 P hP
  have hboundaryEq := (lamInProof_85 L.S P Z w a y₃ _ _ hP zMod_4).reset Z' φ w' g L.π (100 * L.π) loc ⟨E, hE⟩ off
    shiftGt_2 (by linarith)
  have hAddEqBy_79 : 0 ≤ L.S.binEntropyBound (L.π + L.π + 100 * L.π) := by
    unfold SubReadSurjReadData.binEntropyBound; positivity
  have hAddIdentity_184 := h.arithmeticOrder.2.2.2.2.2 (L.π + L.π + 100 * L.π) (by linarith) (by linarith)
  have hCardEqSqrt : (Fintype.card 𝒜' : ℝ) ≤ L.N := by exact_mod_cast card
  have step : (∑ x, (a x : ℝ)) * Fintype.card 𝒜' * L.S.binEntropyBound (L.π + L.π + 100 * L.π) ≤
      L.U * L.N * L.S.binEntropyBound (L.π + L.π + 100 * L.π) := by
    have s0 : 0 ≤ ∑ x, (a x : ℝ) := Finset.sum_nonneg fun _ _ => (a _).coe_nonneg
    gcongr
  have e2 := lamLeTransLe h
  refine (lamInProof_85 L.S P Z' w' a (g • y₃) _ _ hP hboundaryEq).isOpenMemTarget (g • y₃) (e + L.ε / 2) _
    (by rw [dist_self, zero_add]; linarith) le_rfl

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction
open Arithmetic.E (submoduleInProof_16 LocMeasureCondition subalgebraMvPolynomial submoduleInProof_21 ZModCondition)
open Arithmetic.E.RuleSystemTransfer (eNNRealIdentity)

namespace BaseLiftCondition

variable {A : SubmoduleMaskElimMaskData} {n : ℕ}

theorem valueNonneg_78 (L : LiftData A n) : 0 ≤ L.ε := by
  unfold LiftData.ε
  positivity

theorem valueNonneg_58 {L : LiftData A n} (hL : L.FieldIdentitySubmatrixCondition) : 0 ≤ L.h := by
  have hJImpl : 0 ≤ L.J := by
    have hx : (0 : ℝ) ≤ L.x := (Nat.cast_nonneg L.U).trans hL.size.2.2.2
    have hH : (0 : ℝ) ≤ L.H := zero_le_one.trans hL.size.2.2.1
    exact (mul_nonneg (by positivity) (add_nonneg hH hx)).trans hL.size.1
  unfold LiftData.h
  positivity

theorem valueNonneg_10 {L : LiftData A n} (hL : L.FieldIdentitySubmatrixCondition) : 0 ≤ L.μ₁ :=
  (by positivity : (0 : ℝ) ≤ (L.U : ℝ) ^ 15 * L.J ^ 2).trans hL.lamBinEntropy_2.2.2.1

theorem unfoldMulLeMulOfNonnegRight (S : SubReadSurjReadData A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    {Z : 𝒜 → submoduleInProof_16} {w : σ → 𝒜 → A.idealMvPowerSeries} {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e e' p p' m m' : ℝ}
    (h : S.SubmoduleFinrankBoundCondition Z w a y e p m) (he : e ≤ e') (hp : p' ≤ p) (hm : m ≤ m') :
    S.SubmoduleFinrankBoundCondition Z w a y e' p' m' := by
  unfold SubReadSurjReadData.SubmoduleFinrankBoundCondition SubReadSurjReadData.EvalGtNcardCondition SubReadSurjReadData.MatrixConditionZModCondition at *
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB.trans (mul_le_mul_of_nonneg_right hm (zero_le_one.trans A.one_le_dim)),
    fun P hP logHeightInProof_8 => ⟨(hq P hP logHeightInProof_8).1, fun E hE => ((hq P hP logHeightInProof_8).2 E ?_).trans he⟩⟩
  unfold ZModCondition at *
  exact ⟨hE.1, hE.2.trans hp⟩

theorem mono {L : LiftData A n} (hL : L.FieldIdentitySubmatrixCondition) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.idealMvPowerSeries} {a : σ × Fin n → ℝ≥0} {D D' : ℝ} {c c' : ℕ}
    (h : L.Lift z w a D c) (hD : D + c * L.h ≤ D' + c' * L.h) (hc : c ≤ c') :
    L.Lift z w a D' c' := by
  intro Z hZImpl
  obtain ⟨y, ⟨xEqZero, isIntegralZMod, valueEqZero_14⟩, hr⟩ := h Z hZImpl
  have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
  exact ⟨y, ⟨xEqZero, isIntegralZMod, valueEqZero_14.trans hD⟩, unfoldMulLeMulOfNonnegRight _ hr (mul_le_mul_of_nonneg_right hc' (valueNonneg_78 L))
    le_rfl (mul_le_mul_of_nonneg_right hc' (valueNonneg_10 hL))⟩

theorem aevalIff (hp : TypCondition_2) (L : LiftData A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.idealMvPowerSeries) (hw : ∀ P, MatrixCondition_2 P w) :
    L.Lift z w 0 0 0 := by
  classical
  intro Z _
  refine ⟨0, ⟨SubmoduleMaskElimMaskData.RangeStepCondition.aevalIff, BinaryForms.IsIntegerStepWithin.mono ResidueGeometry.ExpectSumCommExpectConstTheory.ceilNonpos (Nat.zero_le _),
    by simp [A.depEqOne]⟩, ?_⟩
  unfold SubReadSurjReadData.SubmoduleFinrankBoundCondition SubReadSurjReadData.EvalGtNcardCondition SubReadSurjReadData.MatrixConditionZModCondition
  refine ⟨∅, by simp, fun P hP _ => ⟨hw P, fun E hE => ?_⟩⟩
  have hptImpl := ((hp L.S P w E hP (hw P) hE.1).metric 0 0).2.1
  have h0 : valuationLtOne L.S (0 : σ × Fin n → ℝ≥0) 0 = 0 := by simp [valuationLtOne, singleIdentityLeD]
  rw [h0, iffDistEqZeroDistIdentity] at hptImpl
  have hred : A.resInProof P 0 = 0 := iffDistEqZeroDistIdentity.1 (by rw [SubmoduleMaskElimMaskData.resIdentity_3]; exact iffDistEqZeroDistIdentity.2 rfl)
  rw [hptImpl, hred, dist_self]
  simp

theorem mvPolynomialIffEval (hp : TypCondition_2) {L : LiftData A n} {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.idealMvPowerSeries} {a : σ × Fin n → ℝ≥0} {D : ℝ}
    {c : ℕ} (h : L.Lift z w a D c) {τ : Type} [Fintype τ] (f : τ → σ) (hf : Function.Injective f)
    (ha : ∀ q, q.1 ∉ Set.range f → a q = 0) :
    L.Lift z (w ∘ f) (fun q => a (f q.1, q.2)) D c := by
  classical
  intro Z hZImpl
  obtain ⟨y, hy, hr⟩ := h Z hZImpl
  refine ⟨y, hy, ?_⟩
  unfold SubReadSurjReadData.SubmoduleFinrankBoundCondition SubReadSurjReadData.EvalGtNcardCondition SubReadSurjReadData.MatrixConditionZModCondition at *
  obtain ⟨B, hB, hq⟩ := hr
  refine ⟨B, hB, fun P hP logHeightInProof_8 => ⟨(hq P hP logHeightInProof_8).1.comp f hf, fun E hE => ?_⟩⟩
  rw [← ((hp L.S P w E hP (hq P hP logHeightInProof_8).1 hE.1).sub f a _ hf (fun _ _ => rfl) ha).2]
  exact (hq P hP logHeightInProof_8).2 E hE

theorem liftInProof_4 (hm : SubmoduleDecCondition) {L : LiftData A n} {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.idealMvPowerSeries} {a : σ × Fin n → ℝ≥0} {D : ℝ}
    {c : ℕ} (h : L.Lift z w a D c) {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜 → 𝒜')
    (z' : 𝒜' → ℝ) (w' : σ → 𝒜' → A.idealMvPowerSeries) (hf : Function.Injective f) (hz : z' ∘ f = z)
    (hw : ∀ α v, natDegreeIdentity w' α v = natDegreeIdentity w α (v ∘ f)) : L.Lift z' w' a D c := by
  classical
  intro Z' hZ'
  have hZImpl : LocMeasureCondition (Z' ∘ f) z 0 := by
    have := Arithmetic.E.arithmeticElimInr.1 Z' z' 0 hZ' ⟨f, hf⟩
    rwa [show ((⟨f, hf⟩ : 𝒜 ↪ 𝒜') : 𝒜 → 𝒜') = f from rfl, hz] at this
  obtain ⟨y, hy, hr⟩ := h _ hZImpl
  refine ⟨y, hy, ?_⟩
  unfold SubReadSurjReadData.SubmoduleFinrankBoundCondition SubReadSurjReadData.EvalGtNcardCondition at *
  obtain ⟨B, hB, hq⟩ := hr
  refine ⟨B, hB, fun P hP logHeightInProof_8 => ?_⟩
  have off : subalgebraMvPolynomial (submoduleInProof_21 1 (Z' ∘ f)) (eNNRealIdentity (fun v => v ∘ f) Z') 0 := by
    change ResidueGeometry.eventProbability (fun ω => ∃ α, Z' (f α) ω ≠ Z' (f α) ω) ≤ 0
    simp [ResidueGeometry.eventProbability]
  have shiftGt_2 : TopBotCondition (fun v : 𝒜' → ℤ => v ∘ f) w w' :=
    ⟨⟨fun _ _ => rfl, fun u => ⟨Function.extend f u 0, funext fun α => hf.extend_apply u 0 α⟩⟩, hw⟩
  simpa using (hm L.S P _ w a y _ _ hP (hq P hP logHeightInProof_8)).carry Z' _ w' 1 0 (fun α => hZImpl.1 α) off shiftGt_2

theorem liftGtSingle (hf : SubmoduleSubgroupEquivCondition) (hb : SubmoduleFamCondition) {L : LiftData A n} (hL : L.FieldIdentitySubmatrixCondition) (z : ℝ)
    (hz : L.x ≤ z) (hB : L.Base z) (j : Fin n) :
    L.Lift (fun _ : Unit => z) (fun _ _ : Unit => 1) (Pi.single ((), j) 1) 0 1 := by
  intro Z hZImpl
  obtain ⟨y, R, ⟨xEqZero, -, hy⟩, hr⟩ := hB j Z hZImpl
  have hπ : 0 < L.π := hL.arithmeticOrder.1
  have hfam : L.S.FamImpl Z L.π := by
    have h2 : (2 : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by
      have h1 : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.arithmeticAllDegreesFormLe.1
      have h3 : (1 : ℝ) ≤ L.N := by exact_mod_cast hL.arithmeticOrder.2.2.2.2.1
      have h4 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 20 := le_self_pow₀ (by linarith) (by norm_num)
      nlinarith
    have hle : 2 * (Fintype.card Unit : ℝ) * Real.exp (n * L.S.memOfValuationLeOne - L.x) ≤ L.π := by
      rw [Fintype.card_unit, Nat.cast_one, mul_one]
      exact (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans hL.arithmeticOrder.2.2.1
    intro P hP
    obtain ⟨E, hE⟩ := (hb Z (fun _ => z) L.x hZImpl).1 L.S (fun _ => hz) P hP
    unfold ZModCondition at *
    exact ⟨E, hE.1, hE.2.trans hle⟩
  have hrep : L.S.SubmoduleFinrankBoundCondition Z (fun _ _ : Unit => 1) ((1 : ℝ≥0) • Pi.single ((), j) 1) y
      ((1 : ℝ≥0) * (L.ε / 2)) (90 * L.π) (L.μ₁ / 2) := by
    rw [one_smul, NNReal.coe_one, one_mul]
    exact unfoldMulLeMulOfNonnegRight _ hr le_rfl (by linarith) le_rfl
  have hD : A.D y ≤ (1 : ℝ≥0) * (0 + ((1 : ℕ) : ℝ) * L.h) := by
    simp only [NNReal.coe_one, Nat.cast_one, one_mul, zero_add]
    linarith [valueNonneg_58 hL]
  have off : subalgebraMvPolynomial (submoduleInProof_21 1 (eNNRealIdentity id Z)) Z L.π := by
    change ResidueGeometry.eventProbability (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ L.π
    simpa [ResidueGeometry.eventProbability] using hπ.le
  have hsum : ∑ q, ((Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) q : ℝ) ≤ L.U := by
    have h1 : ∑ q, (Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) q = 1 := by simp
    rw [← NNReal.coe_sum, h1, NNReal.coe_one]
    exact_mod_cast (by have := hL.arithmeticAllDegreesFormLe.1; omega : 1 ≤ L.U)
  obtain ⟨y', hy', hr'⟩ := hf L hL Z Z id _ _ _ y 1 1 _ _ _ one_pos xEqZero hD hrep hfam
    (fun α => hZImpl.1 α) off ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
    (by simpa using hL.arithmeticOrder.2.2.2.2.1) hsum
  refine ⟨y', hy', unfoldMulLeMulOfNonnegRight _ hr' ?_ le_rfl ?_⟩
  · simp only [Nat.cast_one, one_mul]
    linarith
  · simp only [Nat.cast_one, one_mul]
    linarith [valueNonneg_10 hL]

end BaseLiftCondition

theorem aevalIffMono : HeightTransferCondition_21 := by
  intro _ hp hm hb hf A n L hL
  exact ⟨fun z hz hB j => BaseLiftCondition.liftGtSingle hf hb hL z hz hB j, fun z w =>
    ⟨BaseLiftCondition.aevalIff hp L z w, fun _ _ _ h =>
      ⟨fun _ _ hD hc => BaseLiftCondition.mono hL h hD hc, fun f hf ha => BaseLiftCondition.mvPolynomialIffEval hp h f hf ha,
        fun f z' w' hf hz hw => BaseLiftCondition.liftInProof_4 hm h f z' w' hf hz hw⟩⟩⟩

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits

variable {n : ℕ} {σ : Type}

private theorem sumEqSub_4 {M : Type} [AddCommMonoid M] {k : ℕ} (hk : k ≤ n) (f : ℕ → M) :
    ∑ i : Fin n, (if (i : ℕ) + 1 = k then f i else 0) = if 0 < k then f (k - 1) else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨k - 1, by omega⟩ : Fin n)
      (fun i _ hi => ite_eq_right fun e => hi (Fin.ext (by simp; omega))) (by simp),
      ite_eq_left (by simp; omega)]
  · exact Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)

private theorem sumEqSub_3 (o : σ → ℕ) {α : σ} (ho : o α ≤ n) (f : ℕ → ℝ) :
    ∑ i : Fin n, (cardIffValuationIdentity o (α, i) : ℝ) * f i = if 0 < o α then f (o α - 1) else 0 := by
  rw [← sumEqSub_4 ho]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [cardIffValuationIdentity]
  split_ifs <;> simp

private theorem subMembershipIdentity_32 (o : σ → ℕ) {α : σ} (ho : o α ≤ n) (l : ℕ) :
    subMembership (fun j : Fin n => cardIffValuationIdentity o (α, j)) l = if l < o α then 1 else 0 := by
  rw [subMembership, Finset.sum_congr rfl (g := fun i : Fin n =>
      if (i : ℕ) + 1 = o α then (if l ≤ (i : ℕ) then (1 : ℝ≥0) else 0) else 0)
    fun i _ => by simp only [cardIffValuationIdentity]; split_ifs <;> rfl,
    sumEqSub_4 ho fun i => if l ≤ i then (1 : ℝ≥0) else 0]
  split_ifs <;> first | rfl | omega

private theorem mulIdentity_698 (o : σ → ℕ) {α : σ} (ho : o α ≤ n) (κ : ℝ) :
    Ultralimits.eNNRealLeMetric n κ (fun j : Fin n => cardIffValuationIdentity o (α, j)) = o α * κ := by
  rw [Ultralimits.eNNRealLeMetric, Finset.sum_congr rfl fun i _ => mul_assoc _ _ _,
    sumEqSub_3 o ho fun i => ((i : ℝ) + 1) * κ]
  split_ifs with h
  · rw [Nat.cast_sub h]
    ring
  · simp [Nat.eq_zero_of_not_pos h]

private theorem minIdentity_9 [Fintype σ] [DecidableEq σ] {A : SubmoduleMaskElimMaskData} (S : SubReadSurjReadData A n) {o o' : σ → ℕ}
    (ho : ∀ α, o α ≤ n) (ho' : ∀ α, o' α ≤ n) :
    singleIdentityLeD S (fun q => (cardIffValuationIdentity o q : ℝ)) (fun q => (cardIffValuationIdentity o' q : ℝ)) =
      (∑ α, min (o α) (o' α) : ℕ) * S.κ := by
  simp only [singleIdentityLeD, Fintype.sum_prod_type]
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  have inner : ∀ i : Fin n, ∑ β, ∑ j : Fin n,
      (cardIffValuationIdentity o (α, i) : ℝ) * cardEqT σ n S.κ (α, i) (β, j) * cardIffValuationIdentity o' (β, j) =
        (cardIffValuationIdentity o (α, i) : ℝ) *
          if 0 < o' α then ((min (i : ℕ) (o' α - 1) : ℕ) + 1) * S.κ else 0 := by
    intro i
    rw [Finset.sum_eq_single α
      (fun β _ hβ => Finset.sum_eq_zero fun j _ => by simp [cardEqT, Ne.symm hβ]) (by simp),
      ← sumEqSub_3 o' (ho' α) fun j => ((min (i : ℕ) j : ℕ) + 1 : ℝ) * S.κ,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [cardEqT, ite_true]
    ring
  rw [Finset.sum_congr rfl fun i _ => inner i,
    sumEqSub_3 o (ho α) fun i => if 0 < o' α then ((min i (o' α - 1) : ℕ) + 1 : ℝ) * S.κ else 0]
  split_ifs with h h'
  · rw [show min (o α) (o' α) = min (o α - 1) (o' α - 1) + 1 by omega]
    push_cast
    ring
  · simp [Nat.eq_zero_of_not_pos h']
  · simp [Nat.eq_zero_of_not_pos h]

theorem mvPolynomialHo : TypConditionCondition_7 := by
  intro A n S σ _ _ o ho
  have mvPolynomialInProof := S.hValueNonneg_3
  refine ⟨?_, ?_, fun α l => subMembershipIdentity_32 o (ho α) l, fun o' ho' => minIdentity_9 S ho ho', ?_⟩
  · simp only [valuationLtOne, Pi.zero_apply, NNReal.coe_zero, sub_zero]
    rw [minIdentity_9 S ho ho, Real.sq_sqrt (by positivity)]
    simp
  · rw [Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_le_sum fun α _ => ?_
    rw [Finset.sum_congr rfl fun i _ => (mul_one (cardIffValuationIdentity o (α, i) : ℝ)).symm,
      sumEqSub_3 o (ho α) fun _ => 1]
    split_ifs with h
    · exact_mod_cast h
    · positivity
  · intro B _ top bot hP
    have hb : ∀ β, o (bot β) ≤ n := fun β => ho _
    refine ⟨fun β l => ?_, ?_⟩
    · simp only [subMembershipIdentity_32 o (ho _), hP.2 β]
      refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | simp
    · simp only [mulIdentity_698 o (ho _), univFilter_9, Finset.card_filter]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [hP.2 β]
      split_ifs with h
      · rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h)]
        ring
      · simp [not_not.mp h]

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

end
