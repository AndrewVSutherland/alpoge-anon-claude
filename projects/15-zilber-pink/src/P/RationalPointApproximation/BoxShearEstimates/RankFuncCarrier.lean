module

public import P.RationalPointApproximation.StepIntegrals.Matrix
public import P.ResidueGeometry.UnipotentAveraging.Injective
public import P.RationalPointApproximation.StepIntegrals.MulLeLam

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (IsRat EvalGtNcardCondition antitoneStrictBound lamBound_2 evalEqDep injectiveDataIdentity_2)
export _root_.ArithmeticProofFramework.ResidueGeometry (subEqOne isRatBound sumLeData distBound_3)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsRat
export _root_.ArithmeticProofFramework.ResidueGeometry.IsRat (inlBound)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsRat
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.MatrixTranslateIsSymmPhaseCases
export _root_.ArithmeticProofFramework.ResidueGeometry.MatrixTranslateIsSymmPhaseCases (addEqPow_4)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.MatrixTranslateIsSymmPhaseCases
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.MatrixTranslateIsSymmPhaseCases
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry _root_.ArithmeticProofFramework.ResidueGeometry.MatrixTranslateIsSymmPhaseCases
open RadialMetricAction ExpectSumCommExpectConstTheory

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {C₀ : ℕ}

structure RankFuncCarrier (d : ArakelovDegree A) (C₀ : ℕ) (s : Sc) (y G : A.M.F) (R D : ℝ) (r : ℕ)
    (z₀ : A.M.F) : Prop where
  low : R + 3 * s.lam * s.t ≤ r * s.polynomialMvPolynomial 16
  high : (r : ℝ) * s.polynomialMvPolynomial 16 ≤ R + 3 * s.lam * s.t + s.tiImpl 16
  fin : A.IsFiniteStepGenerated z₀
  cellInProof : StepStepConditionCondition z₀ (s.polynomialMvPolynomial 16) (r * s.polynomialMvPolynomial 16)
  ht : d.D z₀ ≤ D
  mean : |z₀.firstMoment| ≤ 2 * s.tiImpl 16
  isOpenMemTarget : dist z₀ (y ⊞₂ hiN s.subringMembership s.lam • G) ≤ 3 * s.tiImpl 16
  red : EvalGtNcardCondition (s.tiImpl 16) fun p : submoduleInProof_12 C₀ s.J =>
    dist (A.reduceFiltration p.1 z₀) (A.reduceFiltration p.1 y ⊞₂ hiN s.subringMembership s.lam • A.reduceFiltration p.1 G) ≤ 3 * s.tiImpl 16

theorem IsRat.rNonneg {y : A.M.F} {R D : ℝ} (h : IsRat d y R D) : 0 ≤ R := by
  by_contra hR
  have h₁ : RealValuedLattice.val (⊤ : A.M.Sub Unit) = 1 := subEqOne A
  rw [h.range.1.symm.trans (h.range.2 _ (by linarith)), CompleteRankLattice.val_bot] at h₁
  exact zero_ne_one h₁

theorem dLeLam (hA : NumberFieldAlgebraMapCondition d C) (h₀ : 10 ≤ C₀) (c : ℕ) :
    ∃ C₁ : ℕ, ∀ᶠ s : Sc in subIff_2, ∀ (y G : A.M.F) (R D : ℝ),
    IsRat d y R D → IsRat d G (s.t + 1) (s.lam ^ c) → R ≤ s.lam ^ 3 → D ≤ s.J →
    ∃ r z₀, RankFuncCarrier d C₀ s y G R (D + s.lam ^ C₁) r z₀ := by
  obtain ⟨C', hC'⟩ := isRatBound hA h₀ (c + 16)
  refine ⟨c + C' + 3, ?_⟩
  filter_upwards [hC', lamBound_2, evalEqDep 4, cLeLam 4, antitoneStrictBound, lamBound 1 (c + 2)]
    with s prodMulDistribHprod hp ht hl hti hJImpl
  intro y G R D hy hG hR hD
  have hN := arithmeticLeLam (s := s) (by linarith) (by linarith)
  have hT := hti.2.2.1 16
  have coefficientNormInProof : s.tiImpl 16 ≤ 1 := by simpa [Sc.tiImpl] using hti.2.2.2 (Nat.zero_le 16)
  have hR0Impl := IsRat.rNonneg hy
  have h0 : (0 : ℝ) ≤ s.lam := by linarith
  have hpowImpl : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ (by linarith)
  have hc := pow_nonneg h0 c
  have e₁ : hiN s.subringMembership s.lam * (s.t + 1) ≤ s.lam ^ 3 := by
    nlinarith [mul_le_mul hN (show s.t + 1 ≤ 2 * s.lam by linarith) (by linarith) (by linarith)]
  have e₂ : hiN s.subringMembership s.lam * s.lam ^ c ≤ s.lam ^ (c + 2) := by
    nlinarith [mul_le_mul_of_nonneg_right hN hc, mul_le_mul_of_nonneg_right hl hc,
      pow_add s.lam c 2]
  have idealCondition := le_self_pow₀ (by linarith : 1 ≤ s.J) (show 3 ≠ 0 by norm_num)
  obtain ⟨u, hu, hdu, hDepGtIdentity⟩ := prodMulDistribHprod y _ R _ D _ hy (hG.smul hA _) (hR.trans (hpowImpl (by omega)))
    (e₁.trans (hpowImpl (by omega))) (hD.trans idealCondition) ((e₂.trans (by simpa using hJImpl)).trans idealCondition)
  have hx : 0 ≤ (R + 3 * s.lam * s.t) / s.tiImpl 16 := div_nonneg (by nlinarith) hT.le
  have hupImpl := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one hx) hT
  rw [add_mul, div_mul_cancel₀ _ hT.ne', one_mul] at hupImpl
  have hlowImpl := (div_le_iff₀ hT).1 (Nat.le_ceil ((R + 3 * s.lam * s.t) / s.tiImpl 16))
  generalize ⌈(R + 3 * s.lam * s.t) / s.tiImpl 16⌉₊ = r at hupImpl hlowImpl
  obtain ⟨z₀, hfin, realInProof_63, hDz, hDistStrictBound, spanUniv_33⟩ := IsRat.inlBound hA hu hT (R' := r * s.tiImpl 16) (by
    nlinarith [mul_le_mul_of_nonneg_right hN (by linarith : 0 ≤ s.t + 1),
      mul_le_mul_of_nonneg_left ht h0])
  have intermediateFieldAdjoin_53 := lamIdentity_5 (s := s) (by linarith) 16
  have expInProof_148 := hti.2.2.2 (show 16 ≤ c + 16 by omega)
  refine ⟨r, z₀, by rwa [intermediateFieldAdjoin_53], by rw [intermediateFieldAdjoin_53]; exact hupImpl.le, hfin, by rwa [intermediateFieldAdjoin_53], ?_, spanUniv_33,
    (dist_triangle _ u _).trans (by linarith), hDepGtIdentity.mono expInProof_148 fun p hq => ?_⟩
  · nlinarith [hpowImpl (show c + 2 ≤ c + C' + 2 by omega), hpowImpl (show C' ≤ c + C' + 2 by omega),
      pow_succ s.lam (c + C' + 2), mul_le_mul_of_nonneg_right hl (pow_nonneg h0 (c + C' + 2))]
  · rw [show A.reduceFiltration p.1 (hiN s.subringMembership s.lam • G) = hiN s.subringMembership s.lam • A.reduceFiltration p.1 G from
      L2Filtration.lipschitzWithMkOneEq ..] at hq
    linarith [distBound_3 p.1 z₀ u, dist_triangle (A.reduceFiltration p.1 z₀) (A.reduceFiltration p.1 u)
      (A.reduceFiltration p.1 y ⊞₂ hiN s.subringMembership s.lam • A.reduceFiltration p.1 G)]

theorem injectiveBound (hA : NumberFieldAlgebraMapCondition d C) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff_2, ∀ (r : ℕ) (z₀ : A.M.F)
    (g : Fin (s.boxSubmoduleZMod C₀ + 1) → mixedRenamingGroup) (σ : Fin (2 * r) → Fin (s.boxSubmoduleZMod C₀ + 1)), A.IsFiniteStepGenerated z₀ →
    StepStepConditionCondition z₀ (s.polynomialMvPolynomial 16) (r * s.polynomialMvPolynomial 16) → (r : ℝ) * s.polynomialMvPolynomial 16 ≤ s.lam ^ 4 → d.D z₀ ≤ s.J ^ 2 →
    Function.Injective (boxSubmoduleZMod_2 ℚ ∘ σ) →
    A.IsFiniteStepGenerated (injectiveData A.mass (boxSubmoduleZMod_2 ℚ) (s.polynomialMvPolynomial 16) r (fun i => g i • z₀) σ 0) ∧
    d.D (injectiveData A.mass (boxSubmoduleZMod_2 ℚ) (s.polynomialMvPolynomial 16) r (fun i => g i • z₀) σ 0) ≤ d.D z₀ + s.lam ^ 42 ∧
    EvalGtNcardCondition (s.tiImpl 21) fun p : submoduleInProof_12 C₀ s.J => Function.Injective (boxSubmoduleZMod_2 (AlgebraicClosureZMod p.1) ∘ σ) → ∀ x : ℕ,
      (∀ v, (x : AlgebraicClosureZMod p.1) ≠ boxSubmoduleZMod_2 _ (σ v)) →
      dist (A.reduceFiltration p.1 (injectiveData A.mass (boxSubmoduleZMod_2 ℚ) (s.polynomialMvPolynomial 16) r (fun i => g i • z₀) σ x))
        (injectiveData (A.res p.1).mass (boxSubmoduleZMod_2 _) (s.polynomialMvPolynomial 16) r (fun i => g i • A.reduceFiltration p.1 z₀) σ x) ≤
          s.tiImpl 21 := by
  filter_upwards [mulLeLam_2 h₀, sumLeData hA h₀ 21, lamBound_2, cLeLam (4 * C), antitoneStrictBound,
    lamBound 1 16] with s hs hSLeUniv hp hCardIdentity_35 hti hJImpl
  intro r z₀ g σ fin cellInProof hr hD hinj
  obtain ⟨hLamEqBy_5, differentiableOnEqExp, -, -⟩ := hs r hr
  have hl : 0 < s.lam := by linarith
  have intermediateFieldAdjoin_53 := lamIdentity_5 hl.le 16
  have hT : s.tiImpl 16 * s.lam ^ 16 = 1 := by simpa [Sc.tiImpl] using lamIdentity_8 hl 0 16
  have hT0Impl := (hti.2.2.1 16).le
  have coefficientNormInProof : s.tiImpl 16 ≤ 1 := by simpa [Sc.tiImpl] using hti.2.2.2 (Nat.zero_le 16)
  have hValuePos_4 : 0 < s.polynomialMvPolynomial 16 := by rw [← NNReal.coe_pos, intermediateFieldAdjoin_53]; exact hti.2.2.1 16
  obtain ⟨hfin, hDl⟩ := injectiveDataLeLog g hA hValuePos_4 fin cellInProof hinj
  refine ⟨hfin, hDl.trans ?_, ?_⟩
  · have h₁ : C * (2 * r) ^ 2 * Real.log (2 * (s.boxSubmoduleZMod C₀ + 1) * (2 * r)) ≤
        C * (2 * s.lam ^ 20) ^ 2 * s.lam :=
      (mul_le_mul_of_nonneg_left differentiableOnEqExp (mul_nonneg hA.nonneg (sq_nonneg _))).trans
        (by have := hA.nonneg; gcongr)
    rw [intermediateFieldAdjoin_53]
    nlinarith [mul_le_mul_of_nonneg_left h₁ hT0Impl, congrArg (4 * C * s.lam ^ 25 * ·) hT,
      mul_le_mul_of_nonneg_right (hCardIdentity_35.trans (le_self_pow₀ (by linarith) (by norm_num : 17 ≠ 0)))
        (pow_pos hl 25).le]
  obtain ⟨hU, hsum⟩ := labIdentity_3 g (σ := σ) hA hValuePos_4 fin cellInProof
  obtain ⟨E, hE, hH, hgzImpl⟩ := dataIdentity hinj hU
  have hCardLeR : E.sumR = 2 * r := by simp [BinaryForms.Data.sumR, hE, dataInProof_2]
  refine (hSLeUniv E ?_ ?_ ?_).mono le_rfl fun p hq h' x hx => ?_
  · rw [hCardLeR]; push_cast
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : 2 ≤ s.lam) (pow_pos hl 20).le,
      pow_succ s.lam 20]
  · rw [hCardLeR, hH]; push_cast; exact differentiableOnEqExp.trans (le_self_pow₀ (by linarith) (by norm_num))
  · have e : ∑ v, d.D (E.z v) = s.lam ^ 16 * d.D z₀ := by
      rw [← hsum, ← mul_assoc, show s.lam ^ 16 * (s.polynomialMvPolynomial 16 : ℝ) = 1 by rw [intermediateFieldAdjoin_53, mul_comm, hT],
        one_mul]; simp only [hE, dataInProof_2]
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hD (pow_pos hl 16).le, pow_le_pow_right₀
      (by linarith : 1 ≤ s.J) (show 3 ≤ 4 by norm_num), mul_le_mul_of_nonneg_right (one_mul
        (s.lam ^ 16) ▸ hJImpl) (sq_nonneg s.J)]
  · exact (distLeMul_18 g p.1 hinj h' hE hgzImpl hq x hx).trans
      (by rw [intermediateFieldAdjoin_53]; exact mul_le_of_le_one_left (hti.2.2.1 21).le coefficientNormInProof)

theorem injectiveDataMass {K ι : Type} [Field K] [Infinite K] [Fintype ι] [Nonempty ι]
    {W : GaussianGeometry K} (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (g : ι → mixedRenamingGroup) (z₀ : W.M.F)
    (σ : Fin (2 * r) → ι) :
    let ξ := injectiveData W.mass ν ϑ r (fun i => g i • z₀) σ
    (𝔼 i, dist (g i • z₀) (ξ (ν i)) ^ 2) =
      radius z₀ ^ 2 - radius (ξ 0) ^ 2 + 2 * (radius (ξ 0) ^ 2 - 𝔼 i, conePairing (g i • z₀) (ξ (ν i))) := by
  intro ξ
  have hd : ∀ i, dist (g i • z₀) (ξ (ν i)) ^ 2 =
      radius z₀ ^ 2 + radius (ξ 0) ^ 2 - 2 * conePairing (g i • z₀) (ξ (ν i)) := fun i => by
    rw [conePairing, injectiveDataIdentity_2 W.mass σ (ν i) 0, show radius (g i • z₀) = radius z₀ by
      rw [radius, radius, ← (isometry_smul W.M.F (g i)).dist_eq z₀ 0, valueEqZero_4]]; ring
  simp_rw [hd]
  rw [Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty, ← Finset.mul_expect]
  ring

theorem distBound_56 (P : Nat.Primes) {m k : ℕ} (hk : 8 * k ≤ (P : ℕ)) (hm : 4 * (P : ℕ) ≤ m + 1)
    {g : ℕ → mixedRenamingGroup} (hg : ∀ v v', g (v + v') = g v * g v') (z₀ : A.M.F) (ξ : ℚ → A.M.F)
    (finiteIndexInProof : AlgebraicClosureZMod P → (A.res P).M.F) (c : Fin k → AlgebraicClosureZMod P) {δ : ℝ}
    (h : ∀ x : ℕ, (∀ v, (x : AlgebraicClosureZMod P) ≠ c v) → dist (A.reduceFiltration P (ξ x)) (finiteIndexInProof x) ≤ δ) :
    dist (g P • A.reduceFiltration P z₀) (A.reduceFiltration P z₀) ≤
      3 * √(𝔼 i : Fin (m + 1), dist (g (i + 1) • z₀) (ξ (boxSubmoduleZMod_2 ℚ i)) ^ 2) + 2 * δ := by
  obtain ⟨i, i', hi, hi', hf⟩ := addEqPow_4 (K := AlgebraicClosureZMod P) (P : ℕ) P.2.pos hk hm c
    fun j : Fin (m + 1) => dist (g (j + 1) • z₀) (ξ (boxSubmoduleZMod_2 ℚ j))
  have hx : boxSubmoduleZMod_2 (AlgebraicClosureZMod P) i' = boxSubmoduleZMod_2 (AlgebraicClosureZMod P) i := by
    simp only [boxSubmoduleZMod_2]; push_cast [hi']; rw [CharP.cast_eq_zero (AlgebraicClosureZMod P) (P : ℕ)]; ring
  have e₁ : dist (A.reduceFiltration P (ξ (boxSubmoduleZMod_2 ℚ i))) (finiteIndexInProof (boxSubmoduleZMod_2 _ i)) ≤ δ := h _ hi
  have e₂ : dist (finiteIndexInProof (boxSubmoduleZMod_2 _ i)) (A.reduceFiltration P (ξ (boxSubmoduleZMod_2 ℚ i'))) ≤ δ := by
    rw [dist_comm, ← hx]; exact h _ (show ∀ v, boxSubmoduleZMod_2 (AlgebraicClosureZMod P) i' ≠ c v from hx ▸ hi)
  rw [dist_comm, ← (isometry_smul _ (g (i + 1))).dist_eq, ← mul_smul, ← hg, ← add_right_comm, ← hi',
    ← resIdentity_7, ← resIdentity_7]
  linarith [dist_triangle4 (A.reduceFiltration P (g (i + 1) • z₀)) (A.reduceFiltration P (ξ (boxSubmoduleZMod_2 ℚ i)))
    (A.reduceFiltration P (ξ (boxSubmoduleZMod_2 ℚ i'))) (A.reduceFiltration P (g (i' + 1) • z₀)),
    dist_triangle (A.reduceFiltration P (ξ (boxSubmoduleZMod_2 ℚ i))) (finiteIndexInProof (boxSubmoduleZMod_2 _ i)) (A.reduceFiltration P (ξ (boxSubmoduleZMod_2 ℚ i'))),
    distBound_3 P (g (i + 1) • z₀) (ξ (boxSubmoduleZMod_2 ℚ i)),
    distBound_3 P (ξ (boxSubmoduleZMod_2 ℚ i')) (g (i' + 1) • z₀), dist_comm (ξ (boxSubmoduleZMod_2 ℚ i')) (g (i' + 1) • z₀)]

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.MatrixTranslateIsSymmPhaseCases
