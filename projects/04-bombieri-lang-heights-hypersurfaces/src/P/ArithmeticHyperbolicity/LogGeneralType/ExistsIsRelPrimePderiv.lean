import P.ArithmeticHyperbolicity.LogGeneralType.ConeConditionPtsConditionCondition

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic.Hyperbolic.Log.IsSelfAdjointImStarDotProductMulTheory

open Arithmetic.Hyperbolic Arithmetic.Hyperbolic.Log

variable {N n : ℕ}

def existsIsRelPrimePderiv (q : Space N → ℝ) (j k : Fin N) : ℂ :=
  ((q (tendstoGtAtTop_3 j + tendstoGtAtTop_3 k) - q (tendstoGtAtTop_3 j - tendstoGtAtTop_3 k) : ℝ) : ℂ) / 4 -
    I * ((q (tendstoGtAtTop_3 j + I • tendstoGtAtTop_3 k) - q (tendstoGtAtTop_3 j - I • tendstoGtAtTop_3 k) : ℝ) : ℂ) / 4

theorem matrixEqA {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) :
    Matrix.of (existsIsRelPrimePderiv fun V => distBound_4 A V) = A := by
  have key : ∀ w : Space N, ((distBound_4 A w : ℝ) : ℂ) = star w ⬝ᵥ A.mulVec w := by
    intro w
    apply Complex.ext
    · simp [distBound_4]
    · simpa [distBound_4] using (hA.im_star_dotProduct_mulVec_self w).symm
  ext j k
  simp only [Matrix.of_apply, existsIsRelPrimePderiv, Complex.ofReal_sub, key]
  simp [tendstoGtAtTop_3, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, add_dotProduct, sub_dotProduct]
  ring_nf
  rw [I_sq]
  ring

private lemma contDiffGt : ContDiff ℝ 2 (detIdentity : Space N → ℝ) := by
  unfold detIdentity
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private lemma arithmeticPos_2 {y : Space N} (hy : y ≠ 0) : 0 < detIdentity y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

theorem isHermitianEqDistBound (hL : SpaceContDiffAtCondition) (fderivInProof_19 : DepLamAllDepData) (C : ConeSpaceToConeEqnData N n) (δ : ℝ) {φ : Space N → ℝ}
    (hφ : ContDiffOnCondition φ) {y : Space N} (hy : y ∈ C.pts) :
    ∃ A : Matrix (Fin N) (Fin N) ℂ, A.IsHermitian ∧ ∀ V, C.natDegreeIdentity δ φ y V = distBound_4 A V := by
  have hy0 : y ≠ 0 := hy.1
  obtain ⟨F, hF, hIdealIdentity_2⟩ := hL.1 N (fun z => Real.log (detIdentity z)) y
    (contDiffGt.contDiffAt.log (arithmeticPos_2 hy0).ne')
  obtain ⟨L, hunitInProof_8, hLamIdentity_4⟩ := hL.1 N φ y
    ((hφ.1.contDiffAt (isOpen_compl_singleton.mem_nhds hy0)).of_le (by norm_num))
  have hK : (Matrix.of (C.algebraicIndependentIdentity y)).IsHermitian := (C.fieldIdentityInl.2.1 y hy).1.isHermitian
  refine ⟨(1 + δ) • Matrix.of (C.algebraicIndependentIdentity y) - (((n : ℝ) + 1) * ((C.k : ℝ) + 1) - δ) • F + L,
    ((hK.smul (IsSelfAdjoint.all _)).sub (hF.smul (IsSelfAdjoint.all _))).add hunitInProof_8, fun V => ?_⟩
  rw [ConeSpaceToConeEqnData.natDegreeIdentity, ← (((fderivInProof_19 N 0).2 y hy0).2 V).1, hIdealIdentity_2, hLamIdentity_4]
  simp only [distBound_4, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_sub,
    dotProduct_smul, Complex.add_re, Complex.sub_re, Complex.smul_re, smul_eq_mul]

theorem continuousOnGtDeriv (C : ConeSpaceToConeEqnData N n) (δ : ℝ) {φ : Space N → ℝ} (hφ : ContDiffOnCondition φ) (V : Space N) :
    ContinuousOn (fun y => C.natDegreeIdentity δ φ y V) C.pts := by
  have hsub : C.pts ⊆ {0}ᶜ := fun y hy => hy.1
  have hg : ∀ i j, ContinuousOn (fun y => C.algebraicIndependentIdentity y i j) C.pts := fun i j =>
    (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn C.fieldIdentityInl.1)
  have hK : ContinuousOn (fun y => distBound_4 (Matrix.of (C.algebraicIndependentIdentity y)) V) C.pts := by
    unfold distBound_4 Matrix.mulVec dotProduct
    simp only [Matrix.of_apply]
    fun_prop (disch := assumption)
  have hn : Continuous (detIdentity : Space N → ℝ) := contDiffGt.continuous
  have hF : ContinuousOn (fun y => measurableEqCons y V) C.pts := by
    unfold measurableEqCons
    refine ContinuousOn.div (by unfold dotProduct; fun_prop) (by fun_prop) fun y hy => ?_
    exact pow_ne_zero 2 (arithmeticPos_2 hy.1).ne'
  have hD : ContinuousOn (fun y => fderiv ℝ (fderiv ℝ φ) y) {0}ᶜ :=
    (hφ.1.fderiv_of_isOpen isOpen_compl_singleton (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen
      isOpen_compl_singleton le_rfl
  have hl : ContinuousOn (fun y => fderivInProof φ y V) C.pts := by
    unfold fderivInProof
    refine (ContinuousOn.div_const ?_ _).mono hsub
    exact ((hD.clm_apply continuousOn_const).clm_apply continuousOn_const).add
      ((hD.clm_apply continuousOn_const).clm_apply continuousOn_const)
  unfold ConeSpaceToConeEqnData.natDegreeIdentity
  exact ((continuousOn_const.mul hK).sub (continuousOn_const.mul hF)).add hl

end Arithmetic.Hyperbolic.Log.IsSelfAdjointImStarDotProductMulTheory
