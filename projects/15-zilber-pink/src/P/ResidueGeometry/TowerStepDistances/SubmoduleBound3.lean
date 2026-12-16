module

public import P.ResidueGeometry.ResidueFamilies.PolynomialIffLeLam
import P.ResidueGeometry.TowerStepDistances.DistLeAdd
import P.ResidueGeometry.TowerStepDistances.SymDistinct
import P.ResidueGeometry.TowerStepDistances.AevalIdentity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction ENNRealIsDenseTheory

private theorem addIdentity_187 {n j : ℕ} (hj : j < n) : ex n j = ex n (j + 1) + 1 + 1 := by
  simp only [ex]; omega

private theorem valuePos_29 (n j : ℕ) : ex n j = (ex n j - 1) + 1 := by simp only [ex]; omega

private theorem sumLeCard (n j : ℕ) : ex n j + 1 ≤ 2 * n + 51 := by simp only [ex]; omega

private theorem addBound_181 (s : Sc) (n C₀ k : ℕ) : s.algebraMapIdentity n C₀ ≤ s.logHeightLeFinrank_2 n C₀ (k + 1) :=
  (Nat.le_self_pow k.succ_ne_zero _).trans (Nat.le_add_right _ _)

private theorem lamIdentity_22 {s : Sc} {n C₀ p : ℕ} (h : PowBoundAddBoundLamSqLeData s n C₀ p) (a : ℕ) :
    √(s.lam ^ 2 / s.matrixZMod (2 * a)) = s.erImpl a * s.lam := by
  have ht : 0 < s.t := by linarith [h.hLe_6]
  rw [(h.matrixZModEqPow _).2, Sc.erImpl, ← Real.sqrt_sq (mul_pos (pow_pos (inv_pos.2 ht) a) h.lamStrictBound).le]
  congr 1
  rw [mul_pow, ← pow_mul, inv_pow, mul_comm a 2, div_eq_inv_mul]

variable (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
include h₀
theorem arithmeticSubIff_13 : ∀ᶠ s : Sc in subIff_2, ∀ (p : submoduleInProof_12 C₀ s.J) (W : ResidueGaussianGeometry p.1) [W.IsDense]
    (T : TowerConstantsImpl W n s.lam s.subringMembership) (j : ℕ), j < n → ∀ (δ : ℝ)
    (yo : (MixedSampleSpace → ZMod (s.logHeightLeFinrank_2 n C₀ (ex n j + 1))) → W.M.F), submoduleInProof_7 T j δ yo →
    PderivGtCondition T s j δ (s.logHeightLeFinrank_2 n C₀ (ex n j)) yo →
    SubmoduleZModIndepLamData T j (10 * δ + 1) (2 * s.logHeightLeFinrank_2 n C₀ (ex n (j + 1) + 1)) yo := by
  filter_upwards [subIff_12 n h₀, arithmeticSubIff n (by omega : 1 ≤ C₀)]
    with s hN elimSym_2 p W _ T j hj δ yo hS hP
  have h := hN p
  have hq := h.logBound_75 (sumLeCard n j)
  have mulEqCard : ∀ Y : MixedSampleSpace → ZMod (s.logHeightLeFinrank_2 n C₀ (ex n j)), IsUniformLocal Y → ∃ E : MixedSampleSpace → ZMod ((p.1 : ℕ) ^ n),
      IsUniformLocal E ∧ eventProbability (fun ω => E ω ≠ submoduleInProof_2 _ (lieLeNorm Y) ω) ≤ 2 * s.J⁻¹ ^ 5 := fun Y hY =>
    (elimSym_2 _ Y (by rw [valuePos_29 n j]; exact addBound_181 s n C₀ _) hY).2 p
  have hδ : 0 ≤ δ := by
    obtain ⟨E, subInProof_14, -⟩ := isRatLeSqrt (ZMod (s.logHeightLeFinrank_2 n C₀ (ex n j + 1)))
      (Z := fun _ : MixedSampleSpace => (0 : ℕ)) ⟨∅, fun _ _ _ => rfl⟩
    obtain ⟨E', eInProof, hElim_2⟩ := isRatLeSqrt (ZMod (s.logHeightLeFinrank_2 n C₀ (ex n j + 1))) subInProof_14.1
    exact dist_nonneg.trans (hS.up E' E (finTwoArrowEquivLinearIndependent eInProof subInProof_14 hElim_2))
  have hm : (2 * s.logHeightLeFinrank_2 n C₀ (ex n (j + 1) + 1) : ℝ) / s.logHeightLeFinrank_2 n C₀ (ex n j) ≤ s.J⁻¹ ^ 5 :=
    h.addBound_22 (Nat.cast_pos.2 (by have := s.leAddLeftLamIdentityLe n C₀ (ex n j); omega))
      (by rw [addIdentity_187 hj]; exact h.ratio _)
  refine ⟨fun X V hX hi hV => (distLeAdd_7 h hj hq hS hP mulEqCard hm hX hi hV).trans (by linarith), ?_⟩
  exact fun X E hu => (distLeAdd_10 h hj hq hS hP mulEqCard (by rw [valuePos_29 n j]; exact h.powBoundInProof_144 _) hu).trans
    (by linarith)

theorem existsSubIffIsDense (a' : ℕ) : ∃ r a : ℕ, ∀ᶠ s : Sc in subIff_2, ∀ (p : submoduleInProof_12 C₀ s.J) (W : ResidueGaussianGeometry p.1)
    [W.IsDense] (T : TowerConstantsImpl W n s.lam s.subringMembership) (j : ℕ), j < n →
    ∀ (yo : (MixedSampleSpace → ZMod (s.logHeightLeFinrank_2 n C₀ (ex n j + 1))) → W.M.F)
    (X : MixedSampleSpace → ZMod (s.logHeightLeFinrank_2 n C₀ (ex n j + 1))) (X' : MixedSampleSpace → ZMod (s.logHeightLeFinrank_2 n C₀ (ex n (j + 1) + 1))),
    submoduleInProof_7 T j (s.erImpl a * s.lam) yo →
    SubmoduleZModIndepLamData T j (s.erImpl a * s.lam) (2 * s.logHeightLeFinrank_2 n C₀ (ex n (j + 1) + 1)) yo →
    IsUniformLocal (pairVariables X X') →
    let v := projFixedByStabilizer X' (s.matrixZMod r • yo X ⊞₂ s.lamIdentity • entropyFiltration W (mvPolynomialPolynomial_2 X (lieLeNorm X')))
    radius (polynomialIff v) ≤ s.erImpl a * s.lam →
    ∃ yh, SubmoduleSubmoduleConditionCondition T j (s.erImpl a' * s.lam) yh ∧
      ∀ E, FilterPrimesPrimesCondition s E (lieLeNorm X') → dist v (yh E) ≤ s.erImpl a' * s.lam := by
  obtain ⟨r, hr⟩ : ∃ r, r = 2 * (a' + 1) := ⟨_, rfl⟩
  refine ⟨r, r + (2 * r + 1) + 1, ?_⟩
  filter_upwards [subIff_12 n h₀, arithmeticSubIff n (by omega : 1 ≤ C₀), powBoundInProof_19 10 r (a' + 1),
    powBoundInProof_19 30 (2 * r + 1) r, powBoundInProof_19 5 0 a', antitoneStrictBound, oneLeLam_2 (r + (2 * r + 1) + 1)]
    with s hN elimSym_2 subNeZero hAddEqAddComm e5 anti h1 p W _ T j hj yo X X' hS hP hu v hvImpl
  have h := hN p
  have ht : 0 < s.t := by linarith [h.hLe_6]
  have hl : 0 < s.lam := h.lamStrictBound
  have hρ := (h.matrixZModEqPow r).2
  have singleIdentity : s.erImpl (r + (2 * r + 1) + 1) ≤ s.erImpl (a' + 1 + r + 1) := anti.2.1 (by omega)
  have e₁ : 10 * ((s.matrixZMod r : ℝ) * (s.erImpl (r + (2 * r + 1) + 1) * s.lam)) ≤
      s.erImpl (a' + 1) * s.lam := by
    rw [hρ]
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left singleIdentity (pow_pos ht r).le) hl.le,
      mul_le_mul_of_nonneg_right subNeZero hl.le]
  have e₂ : √(2 * (3 * (s.matrixZMod r : ℝ) * s.lam * s.t) *
      (5 * ((s.matrixZMod r : ℝ) * (s.erImpl (r + (2 * r + 1) + 1) * s.lam)))) ≤ s.erImpl (a' + 1) * s.lam := by
    refine Real.sqrt_le_iff.2 ⟨(mul_pos (anti.1 _) hl).le, ?_⟩
    rw [hρ]
    calc _ = 30 * s.t ^ (2 * r + 1) * s.erImpl (r + (2 * r + 1) + 1) * s.lam ^ 2 := by ring
      _ ≤ s.erImpl r * s.lam ^ 2 := mul_le_mul_of_nonneg_right hAddEqAddComm (sq_nonneg _)
      _ = _ := by rw [hr, Sc.erImpl, Sc.erImpl]; ring
  have e₃ : √(s.lam ^ 2 / s.matrixZMod r) ≤ s.erImpl (a' + 1) * s.lam := (hr ▸ lamIdentity_22 h _).le
  have fin : 5 * (s.erImpl (a' + 1) * s.lam) ≤ s.erImpl a' * s.lam := by
    simp only [pow_zero, mul_one, add_zero] at e5; nlinarith
  obtain ⟨eqvInProof_51, hIndep_11, -⟩ := indepIff.1 hu
  obtain ⟨E₀, eqvInProof_53, hSubmoduleDistinct_4⟩ := (elimSym_2 _ X' (addBound_181 s n C₀ _) hIndep_11).2 p
  obtain ⟨yh, hm, hd⟩ := aevalIdentity_8 h hj (h.logBound_75 (sumLeCard n j)) (h.powBoundInProof_144 _) (h.powLeAdd_5 _)
    (h.matrixZModEqPow r).1 h1 e₁ e₂ e₃ hS hP hu eqvInProof_53 hSubmoduleDistinct_4 hvImpl
  exact ⟨yh, hm.mono fin, fun E hE => (hd E hE).trans fin⟩

theorem distLeLam_4 (a' : ℕ) : ∃ r : ℕ, ∀ᶠ s : Sc in subIff_2, ∀ (p : submoduleInProof_12 C₀ s.J) (W : ResidueGaussianGeometry p.1)
    [W.IsDense] (T : TowerConstantsImpl W n s.lam s.subringMembership) (j : ℕ), j < n →
    ∀ (X' : MixedSampleSpace → ZMod (s.logHeightLeFinrank_2 n C₀ (ex n (j + 1) + 1))) (V : MixedSampleSpace → ℤ),
    IsUniformLocal X' → Indep X' V → MatrixPosCardBitsData s n C₀ V → (∀ ω, |(V ω : ℝ)| ≤ s.logHeightLeFinrank_2 n C₀ (ex n (j + 1))) →
    ∃ E₀, FilterPrimesPrimesCondition s E₀ (lieLeNorm X') ∧ ∀ E, FilterPrimesPrimesCondition s E V →
      dist (projFixedByStabilizer V (s.matrixZMod r • T.q j E₀ ⊞₂ s.lamIdentity • entropyFiltration W (mvPolynomialPolynomial_2 X' V))) (s.lamIdentity • T.G (j + 1) E) ≤
        s.erImpl a' * s.lam := by
  refine ⟨2 * (a' + 1), ?_⟩
  filter_upwards [subIff_12 n h₀, arithmeticSubIff n (by omega : 1 ≤ C₀), aevalIdentity_9 1 (2 * (a' + 1)),
    oneLeLam_2 (a' + 1), powBoundInProof_19 4 0 a'] with s hN elimSym_2 hl h1 e4 p W _ T j hj X' V hIndep_11 hi hV hm
  have h := hN p
  have hP : (((p.1 : ℕ) ^ n : ℕ) : ℝ) ≤ s.logHeightLeFinrank_2 n C₀ (ex n (j + 1) + 1) := by
    push_cast
    linarith [h.powLeAdd_5 (ex n (j + 1)), h.powBoundInProof_87,
      pow_nonneg (Nat.cast_nonneg (α := ℝ) (p.1 : ℕ)) (n + 1)]
  have hmqImpl : (s.logHeightLeFinrank_2 n C₀ (ex n (j + 1)) : ℝ) / s.logHeightLeFinrank_2 n C₀ (ex n (j + 1) + 1) ≤ s.J⁻¹ ^ 5 :=
    h.addBound_22 (Nat.cast_pos.2 (by have := s.leAddLeftLamIdentityLe n C₀ (ex n (j + 1) + 1); omega))
      (by nlinarith [h.ratio (ex n (j + 1)), pow_nonneg (by linarith [h.powBoundInProof_9] : (0 : ℝ) ≤ s.J) 5,
        Nat.cast_nonneg (α := ℝ) (s.logHeightLeFinrank_2 n C₀ (ex n (j + 1)))])
  obtain ⟨X₀, eInProof_3, hSubmoduleDistinct_5⟩ := (elimSym_2 _ X' (addBound_181 s n C₀ _) hIndep_11).2 p
  obtain ⟨L₀, eInProof_2, hSubmoduleDistinct_3⟩ := hV.2 p
  obtain ⟨E₀, distInProof_12, hd⟩ := maximalIdealIdentity_2 h (T := T) hj (h.hLogBound_14 _ (sumLeCard n (j + 1))) (h.powBoundInProof_144 _)
    (by exact_mod_cast hP) (h.matrixZModEqPow _).1 (by rw [(h.matrixZModEqPow _).2]; linarith) hIndep_11 hi hm
    hmqImpl eInProof_3 hSubmoduleDistinct_5 eInProof_2 hSubmoduleDistinct_3
  refine ⟨E₀, distInProof_12, fun E hE => (hd E hE).trans ?_⟩
  simp only [pow_zero, mul_one, add_zero] at e4
  rw [lamIdentity_22 h]
  nlinarith [h.lamStrictBound]

theorem submoduleBound_5 (c : ℕ) : ∀ᶠ s : Sc in subIff_2, ∀ (p : submoduleInProof_12 C₀ s.J) (W : ResidueGaussianGeometry p.1) [W.IsDense]
    (x x' : (MixedSampleSpace → ZMod ((p.1 : ℕ) ^ n)) → W.M.F) (X Y : MixedSampleSpace → ℤ) (Q : ℤ)
    (E' : MixedSampleSpace → ZMod ((p.1 : ℕ) ^ n)),
    IsCenteredEquivariant x → IsCenteredEquivariant x' → Le x (entropyFiltration W) → Le x' (entropyFiltration W) → Loc X → Loc Y →
    MatrixPosCardBitsData s n C₀ (fun ω => X ω + Q * Y ω) →
    IsUniformLocal E' → Indep E' (fun ω => X ω + Q * Y ω) → eventProbability (fun ω => E' ω ≠ submoduleInProof_2 _ Y ω) ≤ s.J⁻¹ ^ 5 →
    ∃ E₁ E₂, IsUniformLocal (pairVariables E₁ E₂) ∧ eventProbability (fun ω => E₁ ω ≠ submoduleInProof_2 _ X ω ∨ E₂ ω ≠ submoduleInProof_2 _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, FilterPrimesPrimesCondition s E (fun ω => X ω + Q * Y ω) →
        dist (projFixedByStabilizer (fun ω => X ω + Q * Y ω) (x (isHomogeneousMemAlgebraMap E₁ E₂ Q) ⊞₂ x' E₂)) (x E) ≤ s.tiImpl c := by
  filter_upwards [subIff_12 n h₀, lamBound_11 (c + 1), lamBound_4 8 0 c]
    with s hN hk ht p W _ x x' X Y Q E' hx hx' le _ _ _ elimSym_2 eInProof hi hSubmoduleDistinct_2
  have h := hN p
  obtain ⟨L₀, eInProof_2, hSubmoduleDistinct_3⟩ := elimSym_2.2 p
  obtain ⟨E₁, E₂, hu, hpr, hd⟩ := symDistinct h hx hx' le eInProof_2 hSubmoduleDistinct_3 eInProof hi hSubmoduleDistinct_2
  refine ⟨E₁, E₂, hu, hpr, fun E hE => (hd E hE).trans ?_⟩
  have := le_mul_of_one_le_left (valueNonneg_23 s) (one_le_pow₀ (M₀ := ℝ) (n := c + 1)
    (by linarith [h.hLe_6, h.powBoundInProof_15] : 1 ≤ s.lam))
  simp only [pow_zero, mul_one, add_zero] at ht
  linarith

end ArithmeticProofFramework.ResidueGeometry
