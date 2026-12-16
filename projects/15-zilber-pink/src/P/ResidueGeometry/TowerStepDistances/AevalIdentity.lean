module

public import P.ResidueGeometry.TowerStepDistances.High

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory
open RadialMetricAction

theorem conjHEEq_2 {K : Type} [Field K] {W : GaussianGeometry K} {Γ : Type} [Fintype Γ]
    {x : (MixedSampleSpace → Γ) → W.M.F} (hx : Eqv x) {E E' : MixedSampleSpace → Γ} (hE : IsUniformLocal E) (hEImpl : IsUniformLocal E') :
    polynomialIff (x E) = polynomialIff (x E') := by
  obtain ⟨g, hg⟩ := conj' hE.1 hEImpl.1 (bothInProof hE hEImpl)
  subst hg
  rw [← hx g E hE]
  exact ((polynomialIffIdentity g (x E)).1).symm

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {s : Sc} {n C₀ : ℕ}
  (h : PowBoundAddBoundLamSqLeData s n C₀ p) {T : TowerConstantsImpl W n s.lam s.subringMembership} {j : ℕ} (hj : j < n)
include h

omit [W.IsDense] in
theorem lamIdentityLeLam {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) : radius (s.lamIdentity • entropyFiltration W E) ≤ s.lam * s.t := by
  have sq := radius_sq_entropyFiltration_eq_entropy (W := W) hE.1
  rw [hE.H, ZMod.card] at sq
  rw [valuationIdentity_3, h.lamIdentityEqLam]
  nlinarith [valueNonneg (entropyFiltration W E), h.hLe_6, h.hLogLePow, h.lamStrictBound]

include hj
omit [W.IsDense] in
theorem lamBound_19 {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) :
    radius (hiN s.subringMembership s.lam • T.G j E) ≤ 2 * s.lam * s.t := by
  have hjn : (j : ℝ) ≤ n := by exact_mod_cast hj.le
  have : radius (T.G j E) ≤ s.t := by
    nlinarith [(T.hPowEqMul j hj.le E hE).1, valueNonneg (T.G j E), h.addBound_6, h.hLe_6,
      mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) j) h.expBound_2]
  rw [valuationIdentity_3]
  exact mul_le_mul h.lamBound_17.2 this (valueNonneg _) (by linarith [h.lamStrictBound])

omit [W.IsDense] in
theorem lamBound_20 {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) : radius (T.q j E) ≤ 2 * s.lam * s.t := by
  refine (T.hLamBound j hj E hE).trans (mul_le_mul_of_nonneg_left ?_ (by linarith [h.lamStrictBound]))
  exact Real.sqrt_le_iff.2 ⟨by linarith [h.hLe_6], by nlinarith [h.addBound_6, h.hLe_6]⟩

theorem aevalIdentity_8 {q q' : ℕ} [NeZero q] [NeZero q'] (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J)
    (realInProof_31 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hq' : 2 * (p : ℝ) ^ (n + 1) ≤ q') {δ ε : ℝ} {ρ : ℝ≥0}
    (hρ : 1 ≤ ρ) (hδ : 1 ≤ δ) (e₁ : 10 * (ρ * δ) ≤ ε)
    (e₂ : √(2 * (3 * ρ * s.lam * s.t) * (5 * (ρ * δ))) ≤ ε) (e₃ : √(s.lam ^ 2 / ρ) ≤ ε)
    {yo : (MixedSampleSpace → ZMod q) → W.M.F} {X : MixedSampleSpace → ZMod q} {X' : MixedSampleSpace → ZMod q'} (hS : submoduleInProof_7 T j δ yo)
    (hP : SubmoduleZModIndepLamData T j δ (2 * q') yo) (hu : IsUniformLocal (pairVariables X X')) {E₀ : MixedSampleSpace → ZMod (p ^ n)}
    (eqvInProof_53 : IsUniformLocal E₀) (hSubmoduleDistinct_4 : eventProbability (fun ω => E₀ ω ≠ submoduleInProof_2 _ (lieLeNorm X') ω) ≤ 2 * s.J⁻¹ ^ 5)
    (hvImpl : radius (polynomialIff (projFixedByStabilizer X' (ρ • yo X ⊞₂ s.lamIdentity • entropyFiltration W (mvPolynomialPolynomial_2 X (lieLeNorm X'))))) ≤ δ) :
    ∃ yh, SubmoduleSubmoduleConditionCondition T j (5 * ε) yh ∧
      ∀ E, FilterPrimesPrimesCondition s E (lieLeNorm X') →
        dist (projFixedByStabilizer X' (ρ • yo X ⊞₂ s.lamIdentity • entropyFiltration W (mvPolynomialPolynomial_2 X (lieLeNorm X')))) (yh E) ≤ 5 * ε := by
  obtain ⟨eqvInProof_51, -, iX⟩ := indepIff.1 hu
  have r1 : (1 : ℝ) ≤ ρ := hρ
  have hAdjoinRoot : δ ≤ ρ * δ := by nlinarith
  have rr : (ρ : ℝ) ≤ ρ * δ := by nlinarith
  have lt : 0 ≤ s.lam * s.t := mul_nonneg h.lamStrictBound.le (by linarith [h.hLe_6])
  have hLamIdentity_73 : s.lam * s.t ≤ ρ * (s.lam * s.t) := by nlinarith
  have SubmoduleIdealConditionCondition := h.ncardCard 4
  have IdealCondition := h.ncardCard 3
  set y := projFixedByStabilizer X' (ρ • yo X ⊞₂ s.lamIdentity • entropyFiltration W (mvPolynomialPolynomial_2 X (lieLeNorm X')))
  set yh := (submoduleZMod_17 s.lamIdentity ρ yo : (MixedSampleSpace → ZMod (p ^ n)) → W.M.F)
  have eqv : Eqv yh := eqvSubmoduleZMod s.lamIdentity ρ hS.eqv
  have up := submoduleZModSubmodule_3 hj hS.eqv hP (by linarith) s.lamIdentity ρ
  obtain ⟨A, powMemMem, iA, hAuxBnd⟩ := existsSubmoduleZMod (V := submoduleInProof_2 (p ^ n) (lieLeNorm X')) iX.symm (by traceDivisibilityY) eqvInProof_53
  have hMatrixConditionIdentity_2 := hAuxBnd.trans hSubmoduleDistinct_4
  have liftBound : dist y (yh A) ≤ ρ * (3 * δ + 1) :=
    distLeAdd_13 hj h hS hq hP (by linarith [h.powBoundInProof_87]) (by linarith) eqvInProof_51 powMemMem iA.symm
      (hMatrixConditionIdentity_2.trans (by linarith))
  have hν : ∀ E, IsUniformLocal E → radius (polynomialIff (yh E)) ≤ 5 * (ρ * δ) := fun E hE => by
    rw [conjHEEq_2 eqv hE powMemMem]
    have := (distBound_16 _ _).trans (add_le_add hvImpl ((dist_comm _ _).trans_le liftBound))
    linarith
  have lo := low hj h hS realInProof_31 hρ (D := 3 * ρ * s.lam * s.t) (fun E E' hE hEImpl => by
    have := mul_le_mul_of_nonneg_left (lamBound_20 (T := T) h hj hE) ρ.coe_nonneg
    have := lamIdentityLeLam (W := W) h hEImpl
    refine (spanLeCard _ _).trans ?_
    rw [valuationIdentity_3]; linarith) hν
  have hc : s.lam ≤ ((ρ * hiN s.subringMembership s.lam : ℝ≥0) : ℝ) := by
    push_cast; nlinarith [h.lamBound_17.1, h.lamStrictBound]
  have hi := high hj (T := T) eqv hc up
    (fun E E' hE => by simpa only [mul_smul] using distLeMul_27 hj hS.eqv hP (by linarith) s.lamIdentity ρ hE)
    (D := 3 * ρ * s.lam * s.t) (fun E E' hE hEImpl => by
      have := mul_le_mul_of_nonneg_left (lamBound_19 (T := T) h hj hEImpl) ρ.coe_nonneg
      have : radius (s.lam.toNNReal • entropyFiltration W E) ≤ s.lam * s.t := lamIdentityLeLam h hE
      refine (spanLeCard _ _).trans ?_
      rw [mul_smul, valuationIdentity_3 ρ]; linarith) hν
  refine ⟨yh, ⟨eqv, fun E E' hE => (up E E' hE).trans (by linarith),
    fun E E' hE => (lo E E' hE).trans (by linarith),
    fun E E' hE => (hi E E' hE).trans (by linarith)⟩, fun E hE => ?_⟩
  have statement_eq_proof_type : eventProbability (fun ω => A ω ≠ E ω) ≤ _ := addBound_5 hMatrixConditionIdentity_2 hE.2 fun ω h₁ h₂ =>
    not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)
  have liftLePow := isOpenMemTarget h.powBoundLamLe h.logBound_27 eqv up powMemMem hE.1 (statement_eq_proof_type.trans (by linarith))
  have := h.mulLeOne_3 (ϱ := s.lamIdentity) (by rw [h.lamIdentityEqLam]; linarith [h.lamStrictBound])
  linarith [dist_triangle y (yh A) (yh E)]

end ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory
