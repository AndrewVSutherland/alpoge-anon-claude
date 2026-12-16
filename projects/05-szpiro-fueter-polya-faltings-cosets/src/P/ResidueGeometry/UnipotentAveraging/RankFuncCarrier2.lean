module
public import P.ResidueGeometry.UnipotentAveraging.Matrix
public import P.ResidueGeometry.UnipotentAveraging.Injective
public import P.ResidueGeometry.UnipotentAveraging.MulLeLam
public import P.ResidueGeometry.ScaleRegimes.SitesLam2
public import P.ResidueGeometry.UnipotentAveraging.MulLeLam3
public import P.ResidueGeometry.UnipotentAveraging.RankFuncCarrier

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.MatrixTranslateIsSymmPhaseCases
variable [Arithmetic.ScaleRegime.subringInProof]
open RadialMetricAction ExpectSumCommExpectConstTheory
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {C₀ : ℕ}
structure _root_.Arithmetic.ScaleRegime.RankFuncCarrier (d : ArakelovDegree A) (C₀ : ℕ) (s : Sc) (y G : A.M.F) (R D : ℝ) (r : ℕ) (z₀ : A.M.F) : Prop where
  low : R + 3 * s.lam * (Arithmetic.ScaleRegime.sumIffAeval s) ≤ r * s.polynomialMvPolynomial 16
  high : (r : ℝ) * s.polynomialMvPolynomial 16 ≤ R + 3 * s.lam * (Arithmetic.ScaleRegime.sumIffAeval s) + s.tiImpl 16
  fin : A.IsFiniteStepGenerated z₀
  cellInProof : StepStepConditionCondition z₀ (s.polynomialMvPolynomial 16) (r * s.polynomialMvPolynomial 16)
  ht : d.D z₀ ≤ D
  mean : |z₀.firstMoment| ≤ 2 * s.tiImpl 16
  isOpenMemTarget : dist z₀ (y ⊞₂ hiN (Arithmetic.ScaleRegime.subringMembership s) s.lam • G) ≤ 3 * s.tiImpl 16
  red : EvalGtNcardCondition (s.tiImpl 16) fun p : submoduleInProof_12 C₀ s.J =>
    dist (A.reduceFiltration p.1 z₀) (A.reduceFiltration p.1 y ⊞₂ hiN (Arithmetic.ScaleRegime.subringMembership s) s.lam • A.reduceFiltration p.1 G) ≤ 3 * s.tiImpl 16
theorem _root_.Arithmetic.ScaleRegime.dLeArithmetic (hA : NumberFieldAlgebraMapCondition d C) (h₀ : 10 ≤ C₀) (c : ℕ)
    [Arithmetic.ScaleRegime.Bd (C : ℝ)] (hAddLeArithmetic : c + 2 ≤ Arithmetic.ScaleRegime.subringInProof.be) : ∃ C₁ : ℕ, C₁ = c + 52 ∧ (∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ (y G : A.M.F) (R D : ℝ),
    IsRat d y R D → IsRat d G ((Arithmetic.ScaleRegime.sumIffAeval s) + 1) (s.lam ^ c) → R ≤ s.lam ^ 3 → D ≤ s.J →
    ∃ r z₀, Arithmetic.ScaleRegime.RankFuncCarrier d C₀ s y G R (D + s.lam ^ C₁) r z₀) := by
  obtain ⟨C', hArithmetic_2, box⟩ := Arithmetic.ScaleRegime.isRatBound hA h₀ 16 (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))
  refine ⟨c + C' + 2, by omega, ?_⟩
  filter_upwards [box,
    Arithmetic.ScaleRegime.evalEqDep 5 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.aevalIdentity_9 2 1 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.cLeLam 4 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.lamBound 2 (c + 1) (Arithmetic.ScaleRegime.xLeSubring (by norm_num)) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.cBound 1 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.antitoneStrictBound]
    with s box ht hl boxAnti hJImpl hJ₁ anti y G R D hy hG hR hD
  clear hAddLeArithmetic hArithmetic_2
  have l₁ : 1 ≤ s.lam := by linarith
  have ϱ := Arithmetic.ScaleRegime.arithmeticLeLam (zero_le_one.trans l₁) (by linarith)
  have finrankEqSubmodule : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun h => pow_le_pow_right₀ l₁ h
  have submoduleMvPolynomial : s.J ≤ s.J ^ 3 := le_self_pow₀ hJ₁ (by norm_num)
  have range : (hiN (Arithmetic.ScaleRegime.subringMembership s) s.lam : ℝ) * ((Arithmetic.ScaleRegime.sumIffAeval s) + 1) ≤ 2 * s.lam * ((Arithmetic.ScaleRegime.sumIffAeval s) + 1) := by gcongr
  have expIdentity : 2 * s.lam * ((Arithmetic.ScaleRegime.sumIffAeval s) + 1) ≤ s.lam ^ 3 :=
    calc 2 * s.lam * ((Arithmetic.ScaleRegime.sumIffAeval s) + 1) ≤ 2 * s.lam * s.lam := by gcongr; linarith
      _ ≤ s.lam * s.lam * s.lam := by gcongr; linarith
      _ = s.lam ^ 3 := by ring
  have height : (hiN (Arithmetic.ScaleRegime.subringMembership s) s.lam : ℝ) * s.lam ^ c ≤ 2 * s.lam ^ (c + 1) := by
    rw [pow_succ', ← mul_assoc]
    gcongr
  obtain ⟨w, hw, isOpenMemTarget, red⟩ := box y _ R _ D _ hy (hG.smul hA (hiN (Arithmetic.ScaleRegime.subringMembership s) s.lam)) (hR.trans (finrankEqSubmodule (by norm_num)))
    (range.trans (expIdentity.trans (finrankEqSubmodule (by norm_num)))) (hD.trans submoduleMvPolynomial) (height.trans (hJImpl.trans submoduleMvPolynomial))
  have pos : 0 < s.tiImpl 16 := anti.2.2.1 16
  have one : s.tiImpl 16 ≤ 1 := anti.2.2.2 (Nat.zero_le 16)
  have R₀ := IsRat.rNonneg hy
  have top : 0 ≤ R + 3 * s.lam * (Arithmetic.ScaleRegime.sumIffAeval s) := by positivity
  set r := ⌈(R + 3 * s.lam * (Arithmetic.ScaleRegime.sumIffAeval s)) / s.tiImpl 16⌉₊
  have low : R + 3 * s.lam * (Arithmetic.ScaleRegime.sumIffAeval s) ≤ r * s.tiImpl 16 := (div_le_iff₀ pos).1 (Nat.le_ceil _)
  have high : (r : ℝ) * s.tiImpl 16 ≤ R + 3 * s.lam * (Arithmetic.ScaleRegime.sumIffAeval s) + s.tiImpl 16 := by
    have := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg top pos.le)).le pos.le
    rwa [add_mul, div_mul_cancel₀ _ pos.ne', one_mul] at this
  obtain ⟨z₀, fin, cellInProof, ht', totalDegreeEqElim, mean⟩ := hw.inlBound hA pos (R' := r * s.tiImpl 16) (by nlinarith)
  rw [← lamIdentity_5 (zero_le_one.trans l₁)] at low cellInProof
  refine ⟨r, z₀, low, (lamIdentity_5 (zero_le_one.trans l₁) 16).symm ▸ high, fin, cellInProof, ht'.trans ?_, mean, ?_,
    red.mono le_rfl fun p hp => ?_⟩
  · have : s.lam ^ (c + C' + 1) * 4 ≤ s.lam ^ (c + C' + 2) := by rw [pow_succ _ (c + C' + 1)]; gcongr
    linarith [finrankEqSubmodule (show c + 1 ≤ c + C' + 1 by omega), finrankEqSubmodule (show C' ≤ c + C' + 1 by omega),
      pow_nonneg (zero_le_one.trans l₁) C']
  · linarith [dist_triangle z₀ w (y ⊞₂ hiN (Arithmetic.ScaleRegime.subringMembership s) s.lam • G)]
  · rw [ArithmeticGaussianGeometry.resIdentity] at hp
    linarith [dist_triangle (A.reduceFiltration p.1 z₀) (A.reduceFiltration p.1 w) (A.reduceFiltration p.1 y ⊞₂ hiN (Arithmetic.ScaleRegime.subringMembership s) s.lam • A.reduceFiltration p.1 G),
      distBound_3 p.1 z₀ w]
theorem _root_.Arithmetic.ScaleRegime.injectiveBound (hA : NumberFieldAlgebraMapCondition d C) (h₀ : 10 ≤ C₀)
    [Arithmetic.ScaleRegime.Bd (C₀ : ℝ)] [Arithmetic.ScaleRegime.Bd (C : ℝ)] : ∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ (r : ℕ) (z₀ : A.M.F)
    (g : Fin (s.boxSubmoduleZMod C₀ + 1) → mixedRenamingGroup) (σ : Fin (2 * r) → Fin (s.boxSubmoduleZMod C₀ + 1)), A.IsFiniteStepGenerated z₀ →
    StepStepConditionCondition z₀ (s.polynomialMvPolynomial 16) (r * s.polynomialMvPolynomial 16) → (r : ℝ) * s.polynomialMvPolynomial 16 ≤ s.lam ^ 4 → d.D z₀ ≤ s.J ^ 2 →
    Function.Injective (boxSubmoduleZMod_2 ℚ ∘ σ) →
    A.IsFiniteStepGenerated (injectiveData A.mass (boxSubmoduleZMod_2 ℚ) (s.polynomialMvPolynomial 16) r (fun i => g i • z₀) σ 0) ∧
    d.D (injectiveData A.mass (boxSubmoduleZMod_2 ℚ) (s.polynomialMvPolynomial 16) r (fun i => g i • z₀) σ 0) ≤ d.D z₀ + s.lam ^ 42 ∧
    EvalGtNcardCondition (s.tiImpl 21) fun p : submoduleInProof_12 C₀ s.J => Function.Injective (boxSubmoduleZMod_2 (AlgebraicClosureZMod p.1) ∘ σ) → ∀ x : ℕ,
      (∀ v, (x : AlgebraicClosureZMod p.1) ≠ boxSubmoduleZMod_2 _ (σ v)) →
      dist (A.reduceFiltration p.1 (injectiveData A.mass (boxSubmoduleZMod_2 ℚ) (s.polynomialMvPolynomial 16) r (fun i => g i • z₀) σ x))
        (injectiveData (A.res p.1).mass (boxSubmoduleZMod_2 _) (s.polynomialMvPolynomial 16) r (fun i => g i • A.reduceFiltration p.1 z₀) σ x) ≤ s.tiImpl 21 := by
  filter_upwards [Arithmetic.ScaleRegime.sumLeData hA h₀ 21 (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.mulLeLam_4 h₀,
    Arithmetic.ScaleRegime.cLeLam 2 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.cLeLam (4 * C) (Arithmetic.ScaleRegime.mulLeSubring_5 C),
    Arithmetic.ScaleRegime.lamBound 1 16 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.cBound 1 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.antitoneStrictBound]
    with s fib sizes hl hC hJImpl hJ₁ anti r z₀ g σ fin cellInProof hr hD h
  obtain ⟨count, log, -, -⟩ := sizes r hr
  have l₀ : 0 < s.lam := by linarith
  have pos : 0 < s.polynomialMvPolynomial 16 := by rw [← NNReal.coe_pos, lamIdentity_5 l₀.le]; exact anti.2.2.1 16
  have one : (s.polynomialMvPolynomial 16 : ℝ) ≤ 1 := by rw [lamIdentity_5 l₀.le]; exact anti.2.2.2 (Nat.zero_le 16)
  obtain ⟨powLeAck, ht⟩ := injectiveDataLeLog g hA pos fin cellInProof h
  refine ⟨powLeAck, ht.trans (add_le_add_right ?_ _), ?_⟩
  · have C₀ := hA.nonneg
    calc _ ≤ s.polynomialMvPolynomial 16 * (C * (2 * r) ^ 2 * s.lam) := by gcongr
      _ ≤ 1 * (C * (2 * s.lam ^ 20) ^ 2 * s.lam) := by gcongr
      _ = 4 * C * s.lam ^ 41 := by ring
      _ ≤ s.lam * s.lam ^ 41 := by gcongr
      _ = s.lam ^ 42 := by ring
  obtain ⟨h₁, h₂⟩ := labIdentity_3 g (σ := σ) hA pos fin cellInProof
  obtain ⟨E, hE, hH, hg⟩ := dataIdentity h h₁
  have dEqAdd : E.sumR = 2 * r := by simp [hE, BinaryForms.Data.sumR, dataInProof_2]
  have sum : ∑ v, d.D (E.z v) ≤ s.J ^ 4 := by
    have e : ∑ v, d.D (E.z v) = d.D z₀ * s.lam ^ 16 := by
      have inv : (s.polynomialMvPolynomial 16 : ℝ) * s.lam ^ 16 = 1 := by rw [lamIdentity_5 l₀.le]; exact lamIdentity_8 l₀ 0 16
      rw [← h₂, mul_right_comm, inv, one_mul, hE]
      rfl
    calc _ = d.D z₀ * s.lam ^ 16 := e
      _ ≤ s.J ^ 2 * s.J := by gcongr; linarith
      _ ≤ s.J ^ 4 := by rw [← pow_succ]; exact pow_le_pow_right₀ hJ₁ (by norm_num)
  refine (fib E ?_ ?_ sum).mono le_rfl fun p hp h' x hx => (distLeMul_18 g p.1 h h' hE hg hp x hx).trans ?_
  · rw [dEqAdd, pow_succ']
    push_cast
    gcongr
  · rw [dEqAdd, hH]
    push_cast
    exact log.trans (le_self_pow₀ (by linarith) (by norm_num))
  · exact mul_le_of_le_one_left (anti.2.2.1 21).le one
end ArithmeticProofFramework.ResidueGeometry.MatrixTranslateIsSymmPhaseCases
