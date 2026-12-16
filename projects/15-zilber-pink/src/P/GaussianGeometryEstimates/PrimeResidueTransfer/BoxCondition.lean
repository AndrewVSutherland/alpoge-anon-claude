module

public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LogBound

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits.BoundedDegreeCondition
open RadialMetricAction

variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {y z : A.M.F}

theorem supportMonomialLeDist (xEqZero : A.IsFiniteStepGenerated y) {r : ℝ} (hy : y.LowStepFtopData r) (t : ℝ≥0) :
    ∃ y', A.IsFiniteStepGenerated y' ∧ BinaryForms.IsIntegerStepWithin y' (⌈(t : ℝ) * r⌉₊ + 1) ∧ d.D y' ≤ t * d.D y ∧
      dist y' (t • y) ≤ 2 := by
  obtain ⟨θ, hθ, hD⟩ := d.mulIdentity_24 (xEqZero.smul t) one_pos
  set w := (t • y).discretize 1 θ one_pos
  refine ⟨w.shift (-θ), ((xEqZero.smul t).inlBound θ one_pos).natAbsInProof _,
    TransIsBigOCeilLtAddOneTheory.inlBoundOnePos (hy.smul t) hθ, ?_, ?_⟩
  · rw [TransIsBigOCeilLtAddOneTheory.natAbsIdentity_5, ← d.natAbsEqMul_2 t 0 y, L2Filtration.natAbsEqX]
    exact hD
  · have hm := TransIsBigOCeilLtAddOneTheory.matrixIdentity_7 A
    have e₁ : dist (w.shift (-θ)) w ≤ 1 := by
      rw [L2Filtration.distIdentity_14 hm, abs_neg, abs_of_nonneg hθ.1]
      exact hθ.2.le
    have e₂ : dist w (t • y) ≤ 1 := by
      simpa [hm, dist_comm] using L2Filtration.distLeMul (θ := θ) one_pos (t • y)
    linarith [dist_triangle (w.shift (-θ)) w (t • y)]

theorem scalarColumnImageLePow {C : ℝ} (hA : d.NumberFieldAlgebraMapCondition C) {r : ℕ} (hr : 1 ≤ r) (xEqZero : A.IsFiniteStepGenerated y)
    (subringInProof_8 : A.IsFiniteStepGenerated z) (hy : BinaryForms.IsIntegerStepWithin y r) (hz : BinaryForms.IsIntegerStepWithin z r) (T : Finset Nat.Primes) :
    d.D (y ⊞₂ z) + ∑ P ∈ T, A.scalarColumnImage P y z * Real.log P ≤
      d.D y + d.D z + 2 * C * (r : ℝ) ^ 2 := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have my := supportMonomialIff.2 hy
  have idealMvPolynomial := supportMonomialIff.2 hz
  have box := hA.box y z 1 r one_pos hr' xEqZero subringInProof_8 my idealMvPolynomial
  have part := (d.summableGtLog_2 one_pos xEqZero subringInProof_8 my idealMvPolynomial).sum_le_tsum T fun P _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (ArithmeticGaussianGeometry.scalarColumnImageNonneg P y z)
  have differentiableOnEqExp : Real.log (2 * r / 1) ≤ 2 * r := by
    rw [div_one]
    exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hC := mul_le_mul_of_nonneg_left differentiableOnEqExp (mul_nonneg hA.nonneg (by linarith : (0 : ℝ) ≤ r))
  simp only [ArakelovDegree.primesLog] at box
  simp only [mul_comm (A.scalarColumnImage _ y z)]
  linarith

variable {ι : Type} (y : ι → A.M.F)

structure BoxCondition (C : ℝ) (ρ : ℕ) (s : Finset ι) (Y : A.M.F) (err : Nat.Primes → ℝ) : Prop where
  fin : A.IsFiniteStepGenerated Y
  mean : Y.firstMoment = ∑ l ∈ s, (y l).firstMoment
  valueNonneg_13 : ∀ P, 0 ≤ err P
  height : ∀ T : Finset Nat.Primes,
    d.D Y + ∑ P ∈ T, err P * Real.log P ≤
      ∑ l ∈ s, d.D (y l) + s.card * (2 * C * (ρ : ℝ) ^ 2)
  red : ∀ (P : Nat.Primes) {W : Type} [AddCommMonoid W] (f : W → (A.res P).M.F) (a : ι → W),
    f 0 = 0 →
    (∀ u v, f (u + v) = f u ⊞₂ f v) →
    dist (A.reduceFiltration P Y) (f (∑ l ∈ s, a l)) ≤
      ∑ l ∈ s, dist (A.reduceFiltration P (y l)) (f (a l)) + s.card * √(8 * ρ * err P)

theorem existsErrSupportMonomial {C : ℝ} (hA : d.NumberFieldAlgebraMapCondition C) {r ρ : ℕ} (hρ : 1 ≤ ρ)
    (fin : ∀ l, A.IsFiniteStepGenerated (y l)) (lab : ∀ l, BinaryForms.IsIntegerStepWithin (y l) r) (s : Finset ι)
    (hs : s.card * r ≤ ρ) :
    ∃ Y err, BinaryForms.IsIntegerStepWithin Y (s.card * r) ∧ BoxCondition d y C ρ s Y err := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, 0, by simpa using BinaryForms.IsIntegerStepWithin.aevalIff,
      ⟨ArithmeticGaussianGeometry.IsFiniteStepGenerated.aevalIff, by simp [L2Filtration.valueEqZero_6], fun _ => le_rfl, fun T => by simp [d.depEqOne], ?_⟩⟩
    intro P W _ f a h0 _
    have h : A.reduceFiltration P 0 = 0 := L2Filtration.valueEqZero_47 _ _ _
    simp [h, h0]
  | @insert l s hl ih =>
    rw [Finset.card_insert_of_notMem hl] at hs ⊢
    have hs' : s.card * r ≤ ρ := le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) hs
    obtain ⟨Y, err, naturalInProof_2, hY⟩ := ih hs'
    have ly : BinaryForms.IsIntegerStepWithin (y l) ρ := (lab l).mono (le_trans (by nlinarith) hs)
    have hSupportMonomialEqMono : BinaryForms.IsIntegerStepWithin Y ρ := naturalInProof_2.mono hs'
    refine ⟨y l ⊞₂ Y, fun P => A.scalarColumnImage P (y l) Y + err P, ?_,
      ⟨(fin l).box hY.fin, ?_, fun P => add_nonneg (ArithmeticGaussianGeometry.scalarColumnImageNonneg P _ _) (hY.valueNonneg_13 P),
        ?_, ?_⟩⟩
    · simpa [add_mul, add_comm] using (lab l).box naturalInProof_2
    · rw [L2Filtration.addIdentity, hY.mean, Finset.sum_insert hl]
    · intro T
      have k := scalarColumnImageLePow d hA hρ (fin l) hY.fin ly hSupportMonomialEqMono T
      have h := hY.height T
      rw [Finset.sum_insert hl, Finset.card_insert_of_notMem hl]
      push_cast
      simp only [add_mul, one_mul, Finset.sum_add_distrib]
      linarith
    · intro P W _ f a h0 hf
      simp only [Finset.sum_insert hl, Finset.card_insert_of_notMem hl]
      rw [hf]
      have c0 := ArithmeticGaussianGeometry.scalarColumnImageNonneg P (y l) Y
      have e0 := hY.valueNonneg_13 P
      have s1 := Real.abs_le_sqrt ((d.distLeScalarColumnImage one_pos (fin l) hY.fin (supportMonomialIff.2 ly)
        (supportMonomialIff.2 hSupportMonomialEqMono) P).1.trans
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity) :
            _ ≤ 8 * (ρ : ℝ) * (A.scalarColumnImage P (y l) Y + err P)))
      have s2 := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) (by positivity) :
        8 * (ρ : ℝ) * err P ≤ 8 * ρ * (A.scalarColumnImage P (y l) Y + err P))
      rw [abs_of_nonneg dist_nonneg] at s1
      have := mul_le_mul_of_nonneg_left s2 s.card.cast_nonneg
      push_cast
      linarith [hY.red P f a h0 hf,
        distBound (A.reduceFiltration P (y l)) (A.reduceFiltration P Y) (f (a l)) (f (∑ l ∈ s, a l)),
        dist_triangle (A.reduceFiltration P (y l ⊞₂ Y)) (A.reduceFiltration P (y l) ⊞₂ A.reduceFiltration P Y)
          (f (a l) ⊞₂ f (∑ l ∈ s, a l))]
end ArithmeticProofFramework.Ultralimits.BoundedDegreeCondition
