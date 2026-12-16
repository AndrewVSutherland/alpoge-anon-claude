module
public import P.SzpiroConjecture.FixedLocusForms.CorollariesCondition
public import P.SzpiroConjecture.FixedLocusForms.OutDivisibility
public import P.SzpiroConjecture.FixedLocusForms.ExistsHasSumPeriodic
public import P.SzpiroConjecture.FixedLocusForms.ENNRealBound
public import P.SzpiroConjecture.FixedLocusForms.ModularGroupInclusion
public import P.SzpiroConjecture.FixedLocusForms.RangeIdentity
public import P.SzpiroConjecture.FixedLocusForms.OutDivisibility2

@[expose] public section

namespace Corollaries

open AbcStatement Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

private lemma expBound_232 : exp (-4 * π) ≤ 1 / 8 := by
  have h1 : 4 * π + 1 ≤ exp (4 * π) := Real.add_one_le_exp _
  have h2 : (8 : ℝ) ≤ exp (4 * π) := by linarith [Real.pi_gt_three]
  rw [show -4 * π = -(4 * π) by ring, Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) h2

private lemma eNNRealBound_39 : 4 * ENNReal.ofReal (exp (-4 * π)) ≤ 1 / 2 := by
  have h : 4 * ENNReal.ofReal (exp (-4 * π)) = ENNReal.ofReal (4 * exp (-4 * π)) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have h2 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos two_pos]; simp
  rw [h, h2]
  exact ENNReal.ofReal_le_ofReal (by linarith [expBound_232])

private lemma pLeMul_2 {P L c : ℝ≥0∞} (hP : P ≠ ⊤) (hc : c ≤ 1 / 2)
    (h : P ≤ L + c * P) : P ≤ 2 * L := by
  have h1 : c * P ≤ P / 2 := by
    calc c * P ≤ 1 / 2 * P := by gcongr
      _ = P / 2 := by rw [one_div, ENNReal.div_eq_inv_mul]
  have h3 : P / 2 ≤ L := by
    have := tsub_le_iff_right.mpr (h.trans (add_le_add le_rfl h1))
    rwa [ENNReal.sub_half hP] at this
  calc P = P / 2 + P / 2 := (ENNReal.add_halves P).symm
    _ = 2 * (P / 2) := (two_mul _).symm
    _ ≤ 2 * L := by gcongr

theorem ofComplexInProof_4 : CorollariesCondition_128 := by
  intro argumentInProof_37 modularGroup_3 M f hM
  have hM0Impl : (0 : ℝ) < M := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hModularGroup : ∀ (γ : SL(2, ℤ)) (Y : ℝ), 0 < Y →
      ofComplexInProof_3 ((f : ℍ → ℂ) ∣[(2 : ℤ)] γ) (toExtLeMatrix M Y) ≠ ⊤ := by
    intro γ Y hY
    obtain ⟨b, hb0Impl, hb⟩ := existsHasSumPeriodic hM f γ
    exact (argumentInProof_37 _ M Y b hM0Impl hY hb0Impl hb).2
  have hDistGtToNNReal : ∀ Y : ℝ, toExtLeMatrix 1 Y ⊆ toExtLeMatrix M Y := fun Y τ hτ ↦
    ⟨hτ.1, lt_of_lt_of_le hτ.2.1 hM1, hτ.2.2⟩
  have hcover : ∀ (h : ℍ → ℂ) (Y : ℝ),
      ofComplexInProof_3 h (ModularGroup.fd ∩ {τ | Y ≤ τ.im}) ≤
        ofComplexInProof_3 h (toExtLeMatrix 1 Y) + ofComplexInProof_3 (h ∣[(2 : ℤ)] ModularGroup.T⁻¹) (toExtLeMatrix 1 Y) := by
    intro h Y
    calc ofComplexInProof_3 h (ModularGroup.fd ∩ {τ | Y ≤ τ.im})
        ≤ ofComplexInProof_3 h (toExtLeMatrix 1 Y ∪ (fun τ ↦ ModularGroup.T⁻¹ • τ) '' toExtLeMatrix 1 Y) :=
          lintegralMonoSetImageMonoLe _ (modularGroupInclusion Y)
      _ ≤ _ := ofComplexBound _ _ _
      _ = _ := by rw [modularGroup_3 h ModularGroup.T⁻¹ _ (measurableSetInProof_18 1 Y)]
  have hfd : ∀ σ : SL(2, ℤ) ⧸ Gamma0 M,
      ofComplexInProof_3 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) ModularGroup.fd ≠ ⊤ := by
    intro σ
    have hY : (0 : ℝ) < 1 / 2 := by norm_num
    have hsub : ModularGroup.fd ⊆ ModularGroup.fd ∩ {τ | 1 / 2 ≤ τ.im} :=
      fun τ hτ ↦ ⟨hτ, modularGroupInclusion_2 hτ⟩
    refine ne_top_of_le_ne_top ?_ ((lintegralMonoSetImageMonoLe _ hsub).trans (hcover _ _))
    rw [← SlashAction.slash_mul]
    exact ENNReal.add_ne_top.mpr
      ⟨ne_top_of_le_ne_top (hModularGroup _ _ hY) (lintegralMonoSetImageMonoLe _ (hDistGtToNNReal _)),
        ne_top_of_le_ne_top (hModularGroup _ _ hY) (lintegralMonoSetImageMonoLe _ (hDistGtToNNReal _))⟩
  have hP := outDivisibility hM f hfd
  refine ⟨hP, ?_⟩
  rw [hP]
  set P := ∑' σ : SL(2, ℤ) ⧸ Gamma0 M, ofComplexInProof_3 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) ModularGroup.fd
    with hPdef
  have hPtop : P ≠ ⊤ := hP ▸ ENNReal.ofReal_ne_top
  have hLogExp : ∀ Y : ℝ,
      ∑' σ : SL(2, ℤ) ⧸ Gamma0 M, ofComplexInProof_3 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (toExtLeMatrix M Y) =
        M * ∑' σ : SL(2, ℤ) ⧸ Gamma0 M, ofComplexInProof_3 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (toExtLeMatrix 1 Y) := by
    intro Y
    simp_rw [rangeIdentity_110 _ M Y]
    have hs := fun (g : ℍ → ℂ) (γ : SL(2, ℤ)) ↦ modularGroup_3 g γ _ (measurableSetInProof_18 1 Y)
    simp_rw [← hs]
    rw [Summable.tsum_finsetSum (fun _ _ ↦ ENNReal.summable)]
    simp_rw [outDivisibility_2 f _ (fun h ↦ ofComplexInProof_3 h (toExtLeMatrix 1 Y))]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have honeImpl : ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
      ofComplexInProof_3 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (toExtLeMatrix 1 1) ≤ 2 * P := by
    calc _ ≤ ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
          (ofComplexInProof_3 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) ModularGroup.fd +
            ofComplexInProof_3 (((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) ∣[(2 : ℤ)] ModularGroup.T) ModularGroup.fd) := by
          refine ENNReal.tsum_le_tsum fun σ ↦ ?_
          refine (lintegralMonoSetImageMonoLe _ modularGroupInclusion_4).trans ((ofComplexBound _ _ _).trans ?_)
          rw [modularGroup_3 _ ModularGroup.T _ measurableSetModularGroup]
      _ = 2 * P := by
          rw [ENNReal.tsum_add, outDivisibility_2 f _ (fun h ↦ ofComplexInProof_3 h ModularGroup.fd)]
          exact (two_mul P).symm
  have hSumIdentity_34 : ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
      ofComplexInProof_3 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (toExtLeMatrix M (2 * M)) ≤
        ENNReal.ofReal (exp (-4 * π)) * ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
          ofComplexInProof_3 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (toExtLeMatrix M 1) := by
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun σ ↦ ?_
    obtain ⟨b, hb0Impl, hb⟩ := existsHasSumPeriodic hM f (σ.out)⁻¹
    rw [(argumentInProof_37 _ M (2 * M) b hM0Impl (by positivity) hb0Impl hb).1, (argumentInProof_37 _ M 1 b hM0Impl one_pos hb0Impl hb).1]
    exact eNNRealBound_30 M hM b
  set E := ENNReal.ofReal (exp (-4 * π)) with hE
  set X := ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
    ofComplexInProof_3 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (toExtLeMatrix 1 (2 * M)) with hX
  have hXLeMax : X ≤ 2 * E * P := by
    have hMaxEqLeMaxRight_2 : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
    have key : (M : ℝ≥0∞) * X ≤ M * (2 * E * P) := by
      calc (M : ℝ≥0∞) * X = _ := (hLogExp _).symm
        _ ≤ E * ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
              ofComplexInProof_3 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (toExtLeMatrix M 1) := hSumIdentity_34
        _ = E * (M * ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
              ofComplexInProof_3 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (toExtLeMatrix 1 1)) := by
            rw [hLogExp 1]
        _ ≤ E * (M * (2 * P)) := by gcongr
        _ = M * (2 * E * P) := by ring
    exact (ENNReal.mul_le_mul_iff_right hMaxEqLeMaxRight_2 (ENNReal.natCast_ne_top M)).mp key
  have htail : ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
      ofComplexInProof_3 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (ModularGroup.fd ∩ {τ | 2 * M ≤ τ.im}) ≤
        4 * E * P := by
    calc _ ≤ ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
          (ofComplexInProof_3 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (toExtLeMatrix 1 (2 * M)) +
            ofComplexInProof_3 (((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) ∣[(2 : ℤ)] ModularGroup.T⁻¹)
              (toExtLeMatrix 1 (2 * M))) :=
          ENNReal.tsum_le_tsum fun σ ↦ hcover _ _
      _ = 2 * X := by
          rw [ENNReal.tsum_add,
            outDivisibility_2 f _ (fun h ↦ ofComplexInProof_3 h (toExtLeMatrix 1 (2 * M)))]
          exact (two_mul X).symm
      _ ≤ 2 * (2 * E * P) := by gcongr
      _ = 4 * E * P := by ring
  have hsplit : P ≤ ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
      ofComplexInProof_3 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (ModularGroup.fd ∩ {τ | τ.im ≤ 2 * M}) +
        4 * E * P := by
    refine le_trans ?_ (add_le_add le_rfl htail)
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun σ ↦ (lintegralMonoSetImageMonoLe _ ?_).trans (ofComplexBound _ _ _)
    intro τ hτ
    rcases le_total τ.im (2 * M) with h | h
    · exact Or.inl ⟨hτ, h⟩
    · exact Or.inr ⟨hτ, h⟩
  exact pLeMul_2 hPtop eNNRealBound_39 hsplit

end Corollaries
