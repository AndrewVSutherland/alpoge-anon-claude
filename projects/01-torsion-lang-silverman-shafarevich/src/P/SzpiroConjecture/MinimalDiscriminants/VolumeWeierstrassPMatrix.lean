module
public import P.SzpiroConjecture.MinimalDiscriminants.TwoCubic

public section

namespace Corollaries

open MeasureTheory Complex Set

variable (L : PeriodPair)

private noncomputable def matrixInProof_421 : ℂ →L[ℝ] ℂ :=
  reCLM.smulRight L.ω₁ + imCLM.smulRight L.ω₂

private lemma matrixEqAdd_32 (w : ℂ) :
    matrixInProof_421 L w = (w.re : ℂ) * L.ω₁ + (w.im : ℂ) * L.ω₂ := by
  simp [matrixInProof_421, Complex.real_smul]

private lemma injectiveMatrix_30 : Function.Injective (matrixInProof_421 L) := by
  intro a b h
  rw [matrixEqAdd_32, matrixEqAdd_32] at h
  have := LinearIndependent.pair_iff.1 L.indep (a.re - b.re) (a.im - b.im)
    (by simp only [Complex.real_smul]; push_cast; linear_combination h)
  exact Complex.ext (sub_eq_zero.1 this.1) (sub_eq_zero.1 this.2)

private lemma surjectiveMatrix_4 : Function.Surjective (matrixInProof_421 L) :=
  (LinearMap.injective_iff_surjective (f := (matrixInProof_421 L : ℂ →ₗ[ℝ] ℂ))).1 (injectiveMatrix_30 L)

private lemma matrixEqMul_82 :
    (matrixInProof_421 L).det = L.ω₁.re * L.ω₂.im - L.ω₂.re * L.ω₁.im := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, matrixEqAdd_32]

private lemma injectiveMatrixEq {w : ℂ} {m n : ℤ}
    (h : (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂ = matrixInProof_421 L w) : w.re = m ∧ w.im = n := by
  have : w = ⟨m, n⟩ := injectiveMatrix_30 L (by rw [← h, matrixEqAdd_32]; simp)
  rw [this]
  exact ⟨rfl, rfl⟩

private def corollariesInProof_474 : Set ℂ := {w | 0 < w.re ∧ w.re < 1 ∧ 0 < w.im ∧ w.im < 1 / 2}

private def corollariesInProof_466 : Set ℂ := {w | 0 ≤ w.re ∧ w.re ≤ 1 ∧ 0 ≤ w.im ∧ w.im ≤ 1 / 2}

private lemma isOpenInProof_20 : IsOpen corollariesInProof_474 :=
  (isOpen_lt continuous_const continuous_re).inter ((isOpen_lt continuous_re continuous_const).inter
    ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)))

private lemma volumeIdentity_11 : volume.real corollariesInProof_474 = 1 / 2 := by
  have : corollariesInProof_474 = measurableEquivRealProd ⁻¹' (Ioo 0 1 ×ˢ Ioo 0 (1 / 2)) := by
    ext w
    simp [corollariesInProof_474, measurableEquivRealProd, and_assoc]
  rw [this, measureReal_def, volume_preserving_equiv_real_prod.measure_preimage_equiv,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  norm_num

private lemma volumeEqZero_20 : volume (corollariesInProof_466 \ corollariesInProof_474) = 0 := by
  have hsub : corollariesInProof_466 \ corollariesInProof_474 ⊆ measurableEquivRealProd ⁻¹'
      (({0, 1} : Set ℝ) ×ˢ univ ∪ univ ×ˢ ({0, 1 / 2} : Set ℝ)) := by
    rintro w ⟨⟨h1, h2, h3, h4⟩, h5⟩
    simp only [corollariesInProof_474, mem_ofPred_eq, not_and_or, not_lt] at h5
    simp only [measurableEquivRealProd, mem_preimage, mem_union, mem_prod, mem_insert_iff,
      mem_singleton_iff, mem_univ, and_true, true_and]
    rcases h5 with h | h | h | h
    · exact Or.inl (Or.inl (show w.re = 0 by linarith))
    · exact Or.inl (Or.inr (show w.re = 1 by linarith))
    · exact Or.inr (Or.inl (show w.im = 0 by linarith))
    · exact Or.inr (Or.inr (show w.im = 1 / 2 by linarith))
  refine measure_mono_null hsub ?_
  rw [volume_preserving_equiv_real_prod.measure_preimage_equiv, Measure.volume_eq_prod]
  refine measure_union_null ?_ ?_
  · rw [Measure.prod_prod, (Set.toFinite ({0, 1} : Set ℝ)).measure_zero, zero_mul]
  · rw [Measure.prod_prod, (Set.toFinite ({0, 1 / 2} : Set ℝ)).measure_zero, mul_zero]

private noncomputable def weierstrassPMatrix (W : WeierstrassCurve ℂ) (w : ℂ) : ℂ :=
  L.weierstrassP (matrixInProof_421 L w) - W.b₂ / 12

private lemma twoCubicEqDerivWeierstrassP_2 {W : WeierstrassCurve ℂ} (hL : CorollariesCondition_2 W L) {w : ℂ}
    (hw : matrixInProof_421 L w ∉ L.lattice) :
    twoCubic W (weierstrassPMatrix L W w) = L.derivWeierstrassP (matrixInProof_421 L w) ^ 2 := by
  rw [L.derivWeierstrassP_sq _ hw, weierstrassPMatrix, twoCubic, hL.1, hL.2]
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.c₆]
  ring

private lemma hasFDerivAtWeierstrassPMatrix (W : WeierstrassCurve ℂ) {w : ℂ}
    (hw : matrixInProof_421 L w ∉ L.lattice) :
    HasFDerivAt (weierstrassPMatrix L W)
      ((L.derivWeierstrassP (matrixInProof_421 L w) • ContinuousLinearMap.id ℝ ℂ).comp (matrixInProof_421 L))
      w := by
  have hd : HasDerivAt L.weierstrassP (L.derivWeierstrassP (matrixInProof_421 L w)) (matrixInProof_421 L w) := by
    have := (L.differentiableOn_weierstrassP.differentiableAt
      (L.isClosed_lattice.isOpen_compl.mem_nhds hw)).hasDerivAt
    rwa [L.deriv_weierstrassP] at this
  have h2 := ((hd.hasFDerivAt.restrictScalars ℝ).comp w
    (matrixInProof_421 L).hasFDerivAt).sub_const (W.b₂ / 12)
  exact h2.congr_fderiv (ContinuousLinearMap.ext fun x => by simp [mul_comm])

private lemma continuousLinearMapMatrix (p : ℂ) :
    |((p • ContinuousLinearMap.id ℝ ℂ).comp (matrixInProof_421 L)).det| =
      ‖p‖ ^ 2 * |(matrixInProof_421 L).det| := by
  have h : ((p • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ p :=
    LinearMap.ext fun x => by simp
  change |LinearMap.det (((p • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) ∘ₗ
    (matrixInProof_421 L : ℂ →ₗ[ℝ] ℂ))| = _
  rw [LinearMap.det_comp, h,
    ← Algebra.norm_apply, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq, abs_mul,
    abs_of_nonneg (by positivity)]

private lemma matrixNotMemLattice {w : ℂ} (hw : w ∈ corollariesInProof_474) : matrixInProof_421 L w ∉ L.lattice := by
  intro h
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
  obtain ⟨-, hn⟩ := injectiveMatrixEq L hmn
  obtain ⟨-, -, h3, h4⟩ := hw
  rw [hn] at h3 h4
  have : (0 : ℤ) < n := by exact_mod_cast h3
  have : n < 1 := by exact_mod_cast (by linarith : (n : ℝ) < 1)
  omega

private lemma injOnWeierstrassPMatrix (hF : PeriodPairLatticeCondition) (W : WeierstrassCurve ℂ) :
    InjOn (weierstrassPMatrix L W) corollariesInProof_474 := by
  intro a ha b hb hab
  have he : L.weierstrassP (matrixInProof_421 L a) = L.weierstrassP (matrixInProof_421 L b) := by
    simpa [weierstrassPMatrix] using hab
  have ha' := matrixNotMemLattice L ha
  have hb' := matrixNotMemLattice L hb
  obtain ⟨ha1Impl, ha2Impl, ha3Impl, ha4⟩ := ha
  obtain ⟨hb1, hb2, coeffInProof_53, realInProof_35⟩ := hb
  rcases (hF L).2 _ ha' _ hb' he with h | h
  · rw [← map_sub] at h
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
    obtain ⟨hm, hn⟩ := injectiveMatrixEq L hmn
    simp only [sub_re, sub_im] at hm hn
    have h1 : (-1 : ℤ) < m := by exact_mod_cast (by linarith : (-1 : ℝ) < m)
    have h2 : m < 1 := by exact_mod_cast (by linarith : (m : ℝ) < 1)
    have h3 : (-1 : ℤ) < n := by exact_mod_cast (by linarith : (-1 : ℝ) < n)
    have h4 : n < 1 := by exact_mod_cast (by linarith : (n : ℝ) < 1)
    have hm0 : m = 0 := by omega
    have hn0Impl : n = 0 := by omega
    subst hm0 hn0Impl
    push_cast at hm hn
    exact Complex.ext (by linarith) (by linarith)
  · rw [← map_add] at h
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
    obtain ⟨-, hn⟩ := injectiveMatrixEq L hmn
    simp only [add_im] at hn
    have h3 : (0 : ℤ) < n := by exact_mod_cast (by linarith : (0 : ℝ) < n)
    have h4 : n < 1 := by exact_mod_cast (by linarith : (n : ℝ) < 1)
    omega

private lemma weierstrassPMatrixInclusion (hF : PeriodPairLatticeCondition) (W : WeierstrassCurve ℂ) :
    (weierstrassPMatrix L W '' corollariesInProof_474)ᶜ ⊆
      weierstrassPMatrix L W '' {w | w ∈ corollariesInProof_466 \ corollariesInProof_474 ∧ matrixInProof_421 L w ∉ L.lattice} := by
  intro x hx
  obtain ⟨z, hz, hzx⟩ := (hF L).1 (x + W.b₂ / 12)
  obtain ⟨w, rfl⟩ := surjectiveMatrix_4 L z
  have key : ∀ v : ℂ, v ∈ corollariesInProof_466 → matrixInProof_421 L v ∉ L.lattice →
      L.weierstrassP (matrixInProof_421 L v) = L.weierstrassP (matrixInProof_421 L w) →
      x ∈ weierstrassPMatrix L W '' {w | w ∈ corollariesInProof_466 \ corollariesInProof_474 ∧ matrixInProof_421 L w ∉ L.lattice} := by
    intro v hvImpl hvl hvp
    have hxv : weierstrassPMatrix L W v = x := by rw [weierstrassPMatrix, hvp, hzx]; ring
    exact ⟨v, ⟨⟨hvImpl, fun aevalPderiv_4 => hx ⟨v, aevalPderiv_4, hxv⟩⟩, hvl⟩, hxv⟩
  have hl : (⌊w.re⌋ : ℂ) * L.ω₁ + (⌊w.im⌋ : ℂ) * L.ω₂ ∈ L.lattice :=
    PeriodPair.mem_lattice.2 ⟨_, _, rfl⟩
  set u := matrixInProof_421 L w - ((⌊w.re⌋ : ℂ) * L.ω₁ + (⌊w.im⌋ : ℂ) * L.ω₂) with hu
  have hpu : L.weierstrassP u = L.weierstrassP (matrixInProof_421 L w) :=
    L.weierstrassP_sub_coe _ ⟨_, hl⟩
  have hnot : u ∉ L.lattice := fun h => hz (by simpa [hu] using L.lattice.add_mem h hl)
  have ha0 := Int.fract_nonneg w.re
  have ha1Impl := Int.fract_lt_one w.re
  have hb0Impl := Int.fract_nonneg w.im
  have hb1 := Int.fract_lt_one w.im
  by_cases hb : Int.fract w.im ≤ 1 / 2
  · have hvImpl : matrixInProof_421 L ⟨Int.fract w.re, Int.fract w.im⟩ = u := by
      rw [hu, matrixEqAdd_32, matrixEqAdd_32, ← Int.self_sub_floor, ← Int.self_sub_floor]
      push_cast
      ring
    refine key ⟨Int.fract w.re, Int.fract w.im⟩ ⟨ha0, ha1Impl.le, hb0Impl, hb⟩ ?_ ?_ <;> rw [hvImpl]
    · exact hnot
    · exact hpu
  · have hω : L.ω₁ + L.ω₂ ∈ L.lattice := L.lattice.add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice
    have hvImpl : matrixInProof_421 L ⟨1 - Int.fract w.re, 1 - Int.fract w.im⟩ = -u + (L.ω₁ + L.ω₂) := by
      rw [hu, matrixEqAdd_32, matrixEqAdd_32, ← Int.self_sub_floor, ← Int.self_sub_floor]
      push_cast
      ring
    refine key ⟨1 - Int.fract w.re, 1 - Int.fract w.im⟩
      ⟨show (0 : ℝ) ≤ 1 - Int.fract w.re by linarith, show 1 - Int.fract w.re ≤ (1 : ℝ) by linarith,
        show (0 : ℝ) ≤ 1 - Int.fract w.im by linarith,
        show 1 - Int.fract w.im ≤ (1 / 2 : ℝ) by linarith⟩ ?_ ?_ <;> rw [hvImpl]
    · intro h
      exact hnot (by simpa using L.lattice.sub_mem hω h)
    · rw [L.weierstrassP_add_coe (-u) ⟨_, hω⟩, L.weierstrassP_neg, hpu]

private lemma twoCubicIdentity_8 (W : WeierstrassCurve ℂ) :
    {x | twoCubic W x = 0}.Finite := by
  let P : Cubic ℂ := ⟨4, W.b₂, 2 * W.b₄, W.b₆⟩
  refine (Polynomial.finite_setOfPred_isRoot
    (Cubic.ne_zero_of_a_ne_zero (P := P) (by norm_num))).subset fun x hx => ?_
  simp only [mem_ofPred_eq, Polynomial.IsRoot, Cubic.toPoly, P, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [← hx.out, twoCubic]

private lemma derivWeierstrassPIdentity (hF : PeriodPairLatticeCondition) {W : WeierstrassCurve ℂ}
    (hL : CorollariesCondition_2 W L) :
    {w | w ∈ corollariesInProof_474 ∧ L.derivWeierstrassP (matrixInProof_421 L w) = 0}.Finite := by
  refine Set.Finite.of_finite_image ((twoCubicIdentity_8 W).subset ?_)
    ((injOnWeierstrassPMatrix L hF W).mono fun w hw => hw.1)
  rintro _ ⟨w, ⟨hLogLeR, hw0⟩, rfl⟩
  simp [twoCubicEqDerivWeierstrassP_2 L hL (matrixNotMemLattice L hLogLeR), hw0]

theorem volumeWeierstrassPMatrix : CorollariesCondition_191 := by
  intro hF W L hL
  have mvPolynomialInProof_1019 : volume (weierstrassPMatrix L W '' corollariesInProof_474)ᶜ = 0 :=
    measure_mono_null (weierstrassPMatrixInclusion L hF W)
      (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        (fun w hw => (hasFDerivAtWeierstrassPMatrix L W hw.2).differentiableAt.differentiableWithinAt)
        (measure_mono_null (fun w hw => hw.1) volumeEqZero_20))
  have h1 : ∫ x, ‖twoCubic W x‖⁻¹ = ∫ x in weierstrassPMatrix L W '' corollariesInProof_474, ‖twoCubic W x‖⁻¹ := by
    rw [← setIntegral_univ]
    exact setIntegral_congr_set (ae_eq_univ.2 mvPolynomialInProof_1019).symm
  rw [curveArea, h1, integral_image_eq_integral_abs_det_fderiv_smul volume
    isOpenInProof_20.measurableSet
    (fun w hw => (hasFDerivAtWeierstrassPMatrix L W (matrixNotMemLattice L hw)).hasFDerivWithinAt)
    (injOnWeierstrassPMatrix L hF W)]
  have hZImpl := (derivWeierstrassPIdentity L hF hL).measure_zero volume
  rw [setIntegral_congr_ae (g := fun _ => |(matrixInProof_421 L).det|) isOpenInProof_20.measurableSet ?_]
  · rw [setIntegral_const, volumeIdentity_11, starRingEndInProof, matrixEqMul_82, smul_eq_mul,
      show (L.ω₁ * (starRingEnd ℂ) L.ω₂).im = -(L.ω₁.re * L.ω₂.im - L.ω₂.re * L.ω₁.im) by
        simp [Complex.mul_im]; ring, abs_neg]
    ring
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hZImpl] with w hw hLogLeR
    have hp : L.derivWeierstrassP (matrixInProof_421 L w) ≠ 0 := fun h => hw ⟨hLogLeR, h⟩
    rw [continuousLinearMapMatrix, twoCubicEqDerivWeierstrassP_2 L hL (matrixNotMemLattice L hLogLeR), smul_eq_mul, norm_pow]
    field_simp

end Corollaries
