module

public import P.ResidueGeometry.ScaleRegimes.SubIffFamCondition
public import P.ResidueGeometry.TowerStepDistances.SubmoduleBound3
import P.ResidueGeometry.ScaleRegimes.AntiLam

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction

def Sc.kkImpl (s : Sc) (κ : ℕ) : ℕ := ⌈s.t ^ κ⌉₊

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {n C₀ : ℕ} (hA : NumberFieldAlgebraMapCondition d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem subringMembershipBound (C₁ : ℝ) {κ : ℕ} (hκ : 3 ≤ κ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff_2,
    ∀ (𝒮 : FamImpl A n C₀ s) (j : ℕ), j < n →
    ∀ α z ε₁ ε₂ D₁ D₂ : ℝ, 30 * s.logSubIff n C₀ ≤ z → z ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 →
    IsRatValuationIdentityCondition d 𝒮 (fun p => (𝒮 p).T.ValuationMvPolynomialCondition j α) (z / 2 + s.logSubIff n C₀) ε₁ D₁ →
    IsRatValuationIdentityCondition d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (expSubIff z)) ε₂ D₂ →
    s.kkImpl κ * (ε₁ + ε₂) ≤ √(windowMass s.subringMembership) / (16 * √n * √s.t) → D₁ ≤ s.J ^ 2 / 2 →
    D₂ ≤ s.J ^ 2 / 2 →
    IsRatValuationIdentityCondition d 𝒮 (fun p => (𝒮 p).T.ValuationMvPolynomialCondition j (α - 1 / s.kkImpl κ)) z
      (ε₁ + ε₂ + 2 * s.subringMembership * √(windowMass s.subringMembership) / s.kkImpl κ + s.erImpl (κ + 5))
      (D₁ + D₂ + s.valuationIdentity_5 * Real.log (expSubIff z) + s.lam ^ C') := by
  obtain ⟨C', hd⟩ := TranscendentalAevalCondition.adjoinIdentity_2 (n := n) hA h₀ C₁ κ
  refine ⟨C', ?_⟩
  filter_upwards [hd, TranscendentalAevalCondition.powBoundInProof_99 (κ := κ) (by omega)] with s hd ⟨h5, _, h2⟩ 𝒮 j hj
  exact hd 𝒮 j (s.kkImpl κ) hj h5 h2

omit hA in
theorem zLeLam {j a c : ℕ} (hj : j ≤ n) (h : SubIffFamCondition_3 d n C₀ j (a + 1) c)
    (hA : NumberFieldAlgebraMapCondition d C) : ∀ᶠ s : Sc in subIff_2,
    ∀ (𝒮 : FamImpl A n C₀ s) (z : ℝ), s.logSubIff n C₀ ≤ z → z ≤ 30 * s.logSubIff n C₀ →
    IsRatValuationIdentityCondition d 𝒮 (fun p => (𝒮 p).T.G j) z (s.erImpl a) (s.lam ^ c) := by
  filter_upwards [h, TranscendentalAevalCondition.injectiveIdentity_2 (n := n) hA h₀, MeasureUniformOnCondition.mulEqCard n (C₀ := C₀) (by omega),
    mulLePow_2 n (C₀ := C₀) (by omega), powBoundInProof_19 2 0 a, mulBoundInProof_7 1 (a + 1), antitoneStrictBound, cBound 1, evalEqDep 0]
    with s h tr mulEqCard ⟨hΔ, _, _⟩ h2 hti ⟨_, anti, _⟩ hJImpl ht 𝒮 z hz hz'
  have hz₀ : 0 ≤ z := by linarith
  have hb : (1 : ℝ) ≤ s.algebraMapIdentity n C₀ := (one_le_pow₀ hJImpl).trans (Nat.le_ceil _)
  have heightLeFinrank : Real.exp z ≤ s.logHeightLeFinrank_2 n C₀ (ex n j) :=
    calc Real.exp z ≤ Real.exp (30 * s.logSubIff n C₀) := Real.exp_le_exp.2 hz'
      _ = Real.exp (s.logSubIff n C₀) ^ 30 := by rw [← Real.exp_nat_mul]; norm_num
      _ = (s.algebraMapIdentity n C₀ : ℝ) ^ 30 := by rw [Sc.logSubIff, Real.exp_log (by linarith)]
      _ ≤ (s.algebraMapIdentity n C₀ : ℝ) ^ ex n j := pow_le_pow_right₀ hb (by unfold ex; omega)
      _ ≤ s.logHeightLeFinrank_2 n C₀ (ex n j) := by simp only [Sc.logHeightLeFinrank_2]; push_cast; linarith
  have hL := submoduleInProof_83 (J := s.J) (by linarith) hz₀ 0
  obtain ⟨y, hy, hl⟩ := h 𝒮 _ (mulEqCard z _ hz hL) fun ω => (submoduleLeExp hz₀ 0 ω).trans heightLeFinrank
  exact tr 𝒮 _ y _ z _ _ _ _ (fun p => ⟨((𝒮 p).T.eqvReflSubmoduleMatrix j hj).eqv, (𝒮 p).T.diffHj j hj⟩) hz hL hy hl
    (anti (by omega)) (by norm_num at h2 hti; linarith)

theorem fgDefMapSpanGt (C₁ : ℝ) {j : ℕ} (hj : j < n) (a' : ℕ) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ,
    SubIffFamCondition_3 d n C₀ (j + 1) a c → SubIffFamCondition_4 d n C₀ C₁ j a c →
    SubIffFamCondition_4 d n C₀ C₁ (j + 1) a' C' := by
  refine ⟨a' + 3 + 6, fun c => ?_⟩
  obtain ⟨C₂, hdb⟩ := subringMembershipBound (n := n) hA h₀ C₁ (κ := a' + 3) (by omega)
  obtain ⟨M, hM⟩ := TranscendentalAevalCondition.rLeLam n h₀ C₁ c C₂
  refine ⟨M + 1, fun hsmImpl heightLeFinrank => ?_⟩
  have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  filter_upwards [hdb, hM, zLeLam h₀ (a := a' + 3 + 5) hj hsmImpl hA, heightLeFinrank, TranscendentalAevalCondition.mulLePow_17 C₁,
    TranscendentalAevalCondition.powBoundInProof_99 (κ := a' + 3) (by omega), TranscendentalAevalCondition.addLeMul (n := n) (by omega) (a' + 3),
    TranscendentalAevalCondition.rLeAdd a', mulLePow_2 n (C₀ := C₀) (by omega), antitoneStrictBound, TranscendentalAevalCondition.lamNonneg, lamBound_2]
    with s hdb ⟨hM₁, hM₂⟩ base heightLeFinrank hDepPos_3 ⟨hMulEqMulLeMul, zeroLeCardDistinct, hk2Impl⟩ hErrBound hend ⟨hΔ, _, _⟩ ⟨pos, _⟩ ⟨σ, _⟩
      ⟨ht, hl, _⟩ 𝒮 z hz hzJ
  have hAddEqUnfold_2 : (5 : ℝ) ≤ (s.kkImpl (a' + 3) : ℝ) := by unfold Sc.kkImpl; exact_mod_cast hMulEqMulLeMul
  set k : ℝ := ((s.kkImpl (a' + 3) : ℕ) : ℝ)
  have hMDivisibility_2 : 0 ≤ s.lam ^ M := pow_nonneg (by linarith) _
  replace σ : 0 ≤ s.valuationIdentity_5 := σ
  have weierstrassCurve_32 : 0 ≤ s.logSubIff n C₀ := by linarith
  have hcM : s.lam ^ c ≤ s.lam ^ M := by
    have := mul_nonneg σ (mul_nonneg n.cast_nonneg (show 0 ≤ s.logSubIff n C₀ + 1 by linarith))
    linarith [pow_nonneg (show 0 ≤ s.lam by linarith) C₂]
  have hRLePow : ∀ r < ⌊5 * s.t⌋₊, (r : ℝ) ≤ 5 * s.t := fun r hr =>
    (Nat.cast_le.2 hr.le).trans (Nat.floor_le (by linarith))
  have key := TranscendentalAevalCondition.mulBoundInProof_20 (Δ := s.logSubIff n C₀) (Z := C₁ * s.J) (h := 1 / k)
    (N := ⌊5 * s.t⌋₊) (P := fun r α z => IsRatValuationIdentityCondition d 𝒮 (fun p => (𝒮 p).T.ValuationMvPolynomialCondition j α) z
      (TranscendentalAevalCondition.oneInProof s (a' + 3) k r) (s.valuationIdentity_5 * (j + 1) * z + (r + 1) * s.lam ^ M))
    (by linarith) (by positivity) (fun r z h₁ h₂ => by
      have e := base 𝒮 z (by linarith) h₂
      simp only [TranscendentalAevalCondition.addIdentity_35]
      refine TranscendentalAevalCondition.arithmeticInProof_23 e ?_ ?_
      · have := pos (a' + 3 + 6); have := pos (a' + 3 + 5); have : 0 ≤ s.subringMembership := sq_nonneg _
        exact le_add_of_nonneg_right (by positivity)
      · have : 0 ≤ s.valuationIdentity_5 * (j + 1) * z := mul_nonneg (by positivity) (by linarith)
        nlinarith [r.cast_nonneg (α := ℝ)]) (fun r hr α z h₁ h₂ hα₁ hα₂ hP => by
      obtain ⟨-, hq₁, hq₂⟩ := TranscendentalAevalCondition.oneLeLog (z := z) (by linarith)
      have mulMemOfReal := (hend k r zeroLeCardDistinct r.cast_nonneg (hRLePow r hr)).1
      have e₂ := heightLeFinrank 𝒮 (z - Real.log (expSubIff z)) (by linarith) (by linarith)
      have D₁ := (hM₂ (j + 1) (z / 2 + s.logSubIff n C₀) r hjn (by linarith) (by linarith) (hRLePow r hr)).2
      have D₂ := (hM₂ j (z - Real.log (expSubIff z)) 0 (by linarith) (by linarith) (by linarith)
        (by linarith)).2
      have e := hdb 𝒮 j hj α z _ _ _ _ h₁ h₂ (by linarith) hα₂ hP e₂
        (hErrBound k r (by linarith) hk2Impl (hRLePow r hr)) D₁ (by linarith)
      refine TranscendentalAevalCondition.arithmeticInProof_23 e (le_of_eq (by unfold TranscendentalAevalCondition.oneInProof; push_cast; ring)) ?_
      have sc := mul_le_mul_of_nonneg_left (TranscendentalAevalCondition.addBound_51 (j := j) (n := n)
        (Δ := s.logSubIff n C₀) (by positivity) hjn weierstrassCurve_32 hq₁ hq₂) σ
      push_cast
      linear_combination sc + hM₁)
  obtain ⟨α, hα₁, hα₂, hfin⟩ := key _ le_rfl z hz hzJ
    (hzJ.trans (hDepPos_3.trans (le_mul_of_one_le_left (by positivity) (by linarith))))
  have ⟨mulMemOfReal, fin⟩ := hend k _ zeroLeCardDistinct (Nat.cast_nonneg _) (Nat.floor_le (by linarith))
  intro L hL
  obtain ⟨y, hy, hlift⟩ := hfin L hL
  refine ⟨y, hy.mono le_rfl ?_, EvalGtNcardCondition.mono hlift ?_ fun p H E hE => ?_⟩
  · have := (hM₂ j z _ (by linarith) (by linarith) hzJ (Nat.floor_le (by linarith))).1
    push_cast; linarith
  · linarith [show 0 ≤ (⌊5 * s.t⌋₊ : ℝ) * (1 / k) * √(windowMass s.subringMembership) by positivity]
  refine (dist_triangle _ ((𝒮 p).evalEqZero_2 ((𝒮 p).T.ValuationMvPolynomialCondition j α E)) _).trans ?_
  rw [LamDenseIsDenseLamData.distIdentity_8, TranscendentalAevalCondition.distEqMul (𝒮 p).T hj ⟨by linarith, hα₂⟩ hE.1]
  nlinarith [H E hE, Real.sqrt_nonneg (windowMass s.subringMembership)]

theorem arithmeticInProof_30 (C₁ : ℝ) (a : ℕ) : SubIffFamCondition_4 d n C₀ C₁ 0 a 0 := by
  filter_upwards [antitoneStrictBound, evalEqDep 0] with s ⟨hp, _⟩ ht 𝒮 z _ _ L _
  refine ⟨0, (IsRat.aevalIff hA).mono (by linarith) (by simp), EvalGtNcardCondition.filterCondition (hp a).le fun p E h => ?_⟩
  simpa [iffDistEqZeroDistIdentity.1 ((resIdentity_2 p.1 0).2.trans valueEqZero_8), (𝒮 p).T.valueEqZero_21 E h.1, LamDenseIsDenseLamData.valueEqZero_31]
    using (hp a).le

end ArithmeticProofFramework.ResidueGeometry
