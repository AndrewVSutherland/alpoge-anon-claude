module
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
public import P.GaloisGeometryBaseChange.FixedSubsystems.Measure
public import P.GaloisGeometryBaseChange.FixedSubsystems.DisjointIdentity
public import P.GaloisReductionEstimates.RationalPointHeights.InfinitePlaceEqZero
import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.DivRightStep
import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
import P.Framework.GaussianModelRealization.PartitionPaths.Renaming
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal

namespace ZeroFreeHalfPlane.Field.HvwHwwTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def toExtInProof_7 (h : SubmoduleMaskElimMaskData L) : h.CharZeroInjectiveCondition := ⟨∅, fun _ => L2Point.o, fun p => (h.surjectiveIffValuation p).integralIdentityEqZero⟩

theorem suppLogEqHeight_3 (h : SubmoduleMaskElimMaskData L) (y : h.W.M.F) : h.suppLog (toExtInProof_7 h) y = h.heightImpl y := by
  simp [SubmoduleMaskElimMaskData.suppLog, toExtInProof_7]

theorem hnMulPos {M : Type} [CompleteRankLattice M] {y : L2Filtration M} {δ R : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 1 ≤ n)
    (h : StepLogCondition y (n * δ) R) : StepLogCondition y δ R := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun a => ?_, h2, h3⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnd : 0 < (n : ℝ) * δ := mul_pos hn' hδ
  have le1Impl : a ≤ δ * ⌈a / δ⌉ := by
    have := Int.le_ceil (a / δ)
    rwa [div_le_iff₀ hδ, mul_comm] at this
  have le2Impl : δ * ⌈a / δ⌉ ≤ (n * δ) * ⌈a / (n * δ)⌉ := by
    have hc : a / (n * δ) ≤ ⌈a / (n * δ)⌉ := Int.le_ceil _
    have hc' : a / δ ≤ ((n * ⌈a / (n * δ)⌉ : ℤ) : ℝ) := by
      push_cast
      rw [div_le_iff₀ hnd] at hc
      rw [div_le_iff₀ hδ]
      nlinarith
    have := Int.ceil_le.2 hc'
    have h' : ((⌈a / δ⌉ : ℤ) : ℝ) ≤ ((n * ⌈a / (n * δ)⌉ : ℤ) : ℝ) := by exact_mod_cast this
    push_cast at h'
    nlinarith
  apply le_antisymm
  · rw [h1 a]
    exact y.anti le2Impl
  · exact y.anti le1Impl

theorem htNe {M : Type} [CompleteRankLattice M] {y : L2Filtration M} {δ R : ℝ} (h : StepLogCondition y δ R) {t : ℝ≥0} (ht : 0 < t) :
    StepLogCondition (t • y) (t * δ) (t * R) := by
  obtain ⟨h1, h2, h3⟩ := h
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have ht0Impl : t ≠ 0 := ht.ne'
  have htp : (0 : ℝ) < t := by exact_mod_cast ht
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [L2Filtration.stepBoundInProof ht0Impl, L2Filtration.stepBoundInProof ht0Impl, h1 (a / t), div_div, mul_assoc, mul_div_cancel_left₀ _ ht']
  · rw [L2Filtration.stepBoundInProof ht0Impl, neg_div, mul_div_cancel_left₀ _ ht', h2]
  · rw [L2Filtration.stepBoundInProof ht0Impl]
    apply h3
    rw [gt_iff_lt, lt_div_iff₀ htp, mul_comm]
    exact ha

theorem actApp_2 (h : Ext L) (g : renamingGroup MixedAlphabetIndex) {y : h.W.M.F} {δ R : ℝ} (hy : StepLogCondition y δ R) :
    StepLogCondition (h.W.actFiltration g y) δ R := by
  obtain ⟨h1, h2, h3⟩ := hy
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [GaussianGeometry.stepEqAct, GaussianGeometry.stepEqAct, ← h1 a]
  · rw [GaussianGeometry.stepEqAct, h2]; simp
  · rw [GaussianGeometry.stepEqAct, h3 a ha]; simp

theorem monoSubsetUnionLeft_2 {h : Ext L} {K K' : Finset MixedAlphabetIndex} {x x' : h.W.M.F} (hx : RenamingDisjointCondition K x)
    (hx' : RenamingDisjointCondition K' x') : RenamingDisjointCondition (K ∪ K') (x ⊞₂ x') := by
  intro g I' hg hd
  have e := hx.mono Finset.subset_union_left g I' hg hd
  have e' := hx'.mono Finset.subset_union_right g I' hg hd
  rw [GaussianGeometry.arithmeticActionLeftMulMatrix] at e e' ⊢
  rw [GaussianGeometry.subgroupEquivNatAbsEq_2, e, e']

theorem toExtInProof_8 {h : Ext L} {K : Finset MixedAlphabetIndex} {x : h.W.M.F} (hx : RenamingDisjointCondition K x) (c : ℝ≥0) :
    RenamingDisjointCondition K (c • x) := by
  intro g I' hg hd
  have e := hx g I' hg hd
  rw [GaussianGeometry.arithmeticActionLeftMulMatrix] at e ⊢
  rw [GaussianGeometry.subgroupEquivNatAbsEq, e]

theorem xIdentity_53 {h : Ext L} (x : h.W.M.F) : (1 / 2 : ℝ≥0) • (x ⊞₂ x) = x := by
  rw [boxIdentity, addIdentity_5]
  norm_num

theorem xIdentity_87 {h : Ext L} (x : h.W.M.F) : (2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • x) = x := by
  rw [smul_smul]
  norm_num

theorem addIdentityOneSmulGe {h : Ext L} (x : h.W.M.F) : x ⊞₂ x = (2 : ℝ≥0) • x := by
  have e := addIdentity_5 (1 : ℝ≥0) 1 x
  rw [one_smul] at e
  rw [e]
  norm_num

end ZeroFreeHalfPlane.Field.HvwHwwTheory

namespace ZeroFreeHalfPlane.Field.DisjointUnionRightRenamingTheory
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

theorem disjointEqPolynomialIff : ∃ C : ℝ, ∀ (subringMvPolynomial v : h.W.M.F) (R₁ R₂ δ δ' : ℝ) (m : ℕ) (J' K I' : Finset MixedAlphabetIndex),
    h.RangeStepCondition subringMvPolynomial → StepLogCondition subringMvPolynomial δ R₁ → ResidueGeometry.RenamingDisjointCondition J' subringMvPolynomial → h.RangeStepCondition v → StepLogCondition v δ' R₂ →
    ResidueGeometry.RenamingDisjointCondition K v → Disjoint K (J' ∪ I') → 1 ≤ m → δ = m * δ' → 0 < δ' → δ ≤ 1 → 1 ≤ R₁ → 1 ≤ R₂ →
    ∃ (v' : h.W.M.F) (K' : Finset MixedAlphabetIndex), h.RangeStepCondition v' ∧ StepLogCondition v' (δ' / 2) R₂ ∧ ResidueGeometry.RenamingDisjointCondition K' v' ∧
      Disjoint K' (J' ∪ I') ∧ ResidueGeometry.polynomialIff v' = ResidueGeometry.polynomialIff v ∧
      radius v' ^ 2 = (radius v ^ 2 + radius (ResidueGeometry.polynomialIff v) ^ 2) / 2 ∧
      h.heightImpl (subringMvPolynomial ⊞₂ v') ≤ h.heightImpl (subringMvPolynomial ⊞₂ v) + C * (R₁ + R₂) * Real.log (2 * (R₁ + R₂) / δ') := by
  classical
  obtain ⟨cBImpl, hCBound_2⟩ := h.measureInProof_4
  set b0Impl := max cBImpl 0 with maxInProof_121
  have hB0 : h.LogPrimesLogCondition b0Impl := hCBound_2 b0Impl (le_max_left _ _)
  refine ⟨b0Impl / 2, ?_⟩
  intro subringMvPolynomial v R₁ R₂ δ δ' m J' K I' hdisjInProof_5 hdisjInProof_3 hdisjInProof_4 hFInProof_2 hExpIdentity_5 hValueEqZero_23 hdisj hm hδ hLe_2 hδ1 hR₁ hR₂
  obtain ⟨g, K₂, hK₂, hex⟩ := ResidueGeometry.existsDisjoint K (J' ∪ I')
  have hAevalIdentity_4 := (ResidueGeometry.EquivPermCondition.renaming hex).1
  set w := g • v with starInProof_8
  have hWIdentity_4 : w = h.W.actFiltration g v := GaussianGeometry.arithmeticActionLeftMulMatrix h.W g v
  have withZeroInProof : h.RangeStepCondition w := hWIdentity_4 ▸ h.isRatInProof_3 g hFInProof_2
  have hWMemM : StepLogCondition w δ' R₂ := hWIdentity_4 ▸ HvwHwwTheory.actApp_2 h.toExt g hExpIdentity_5
  have hwK : ResidueGeometry.RenamingDisjointCondition K₂ w := by
    have e := ResidueGeometry.RenamingDisjointCondition.elimNeZero (I := ∅) (by simpa using hValueEqZero_23) hex (by simp)
    simpa using e
  have hDisjointEqMonoRight : Disjoint K K₂ := (hK₂.mono_right Finset.subset_union_left).symm
  have hDMemJ : Disjoint J' (K ∪ K₂) := by
    refine Finset.disjoint_union_right.2 ⟨?_, ?_⟩
    · exact (hdisj.mono_right Finset.subset_union_left).symm
    · exact (hK₂.mono_right (fun x hx => Finset.mem_union_right _ (Finset.mem_union_left _ hx))).symm
  set v' := (1 / 2 : ℝ≥0) • (v ⊞₂ w) with withAbs
  have hvw : v ⊞₂ w = (2 : ℝ≥0) • v' := (HvwHwwTheory.xIdentity_87 (v ⊞₂ w)).symm
  have hHBIdentity_2 : h.RangeStepCondition v' := by
    have e := h.natAbsInProof_4 (1 / 2 : ℝ≥0) 0 (h.piFiniteIccLe hFInProof_2 withZeroInProof)
    simp only [L2Filtration.natAbsEqX] at e
    exact e
  have hComapEqValuation : ResidueGeometry.RenamingDisjointCondition (K ∪ K₂) v' := HvwHwwTheory.toExtInProof_8 (HvwHwwTheory.monoSubsetUnionLeft_2 hValueEqZero_23 hwK) _
  have hp := h.toExt.polynomialIffIdentity_3 v w (1 / 2) g
  have hAevalEqPow : ResidueGeometry.polynomialIff w = ResidueGeometry.polynomialIff v := (h.toExt.polynomialIffIdentity_3 v v 0 g).2.2.2
  have hPowIdentity_175 : ResidueGeometry.polynomialIff v' = ResidueGeometry.polynomialIff v := by
    rw [withAbs, (h.toExt.polynomialIffIdentity_3 (v ⊞₂ w) v (1 / 2) g).2.2.1, (h.toExt.polynomialIffIdentity_3 v w 0 g).2.1, hAevalEqPow,
      HvwHwwTheory.xIdentity_53]
  have hprodImpl := h.toExt.infinitePlaceEqZero K K₂ hDisjointEqMonoRight v v w w hValueEqZero_23 hValueEqZero_23 hwK hwK
  have hLe_49 : radius w ^ 2 = radius v ^ 2 := by
    rw [← matrixEqPow, ← matrixEqPow, hWIdentity_4, GaussianGeometry.matrixIdentity_34]
  have hip : conePairing v w = radius (ResidueGeometry.polynomialIff v) ^ 2 := by
    rw [hprodImpl.2.1, hAevalEqPow, matrixEqPow]
  refine ⟨v', K ∪ K₂, hHBIdentity_2, ?_, hComapEqValuation, ?_, hPowIdentity_175, ?_, ?_⟩
  ·
    have e := HvwHwwTheory.htNe (StepLogCondition.box hLe_2 hExpIdentity_5 hWMemM) (t := (1 / 2 : ℝ≥0)) (by norm_num)
    convert e using 2
    · push_cast; ring
    · push_cast; ring
  · exact Finset.disjoint_union_left.2 ⟨hdisj, hK₂.mono_right Finset.subset_union_right⟩
  ·
    rw [withAbs, valuationIdentity_3, mul_pow, powEqMatrix, hLe_49, hip]
    push_cast
    ring
  ·
    have hgSImpl : g • subringMvPolynomial = subringMvPolynomial := hdisjInProof_4 g (K ∪ K₂) hAevalIdentity_4 hDMemJ
    set a := subringMvPolynomial ⊞₂ v with hAEqAdd_2
    have haF : h.RangeStepCondition a := h.piFiniteIccLe hdisjInProof_5 hFInProof_2
    have hga : g • a = subringMvPolynomial ⊞₂ w := by
      rw [hAEqAdd_2, GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.subgroupEquivNatAbsEq_2, ← GaussianGeometry.arithmeticActionLeftMulMatrix, ← GaussianGeometry.arithmeticActionLeftMulMatrix, hgSImpl]
    have hToExt : h.RangeStepCondition (g • a) := by rw [GaussianGeometry.arithmeticActionLeftMulMatrix]; exact h.isRatInProof_3 g haF
    have hMinLeRightIdentity_4 : δ' ≤ δ := by
      rw [hδ]; have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
    have hToExt_3 : StepLogCondition subringMvPolynomial δ' R₁ := HvwHwwTheory.hnMulPos hLe_2 hm (hδ ▸ hdisjInProof_3)
    have haM : StepLogCondition a δ' (R₁ + R₂) := StepLogCondition.box hLe_2 hToExt_3 hExpIdentity_5
    have hAddEqBy_77 : StepLogCondition (g • a) δ' (R₁ + R₂) := by
      rw [GaussianGeometry.arithmeticActionLeftMulMatrix]; exact HvwHwwTheory.actApp_2 h.toExt g haM
    have prodMulDistribHprod := hB0 a (g • a) δ' (R₁ + R₂) hLe_2 (by linarith) haF hToExt haM hAddEqBy_77 (HvwHwwTheory.toExtInProof_7 h) ∅
      (by simp)
    simp only [Finset.sum_empty, add_zero, HvwHwwTheory.suppLogEqHeight_3] at prodMulDistribHprod
    have hHeightIdentity : h.heightImpl (g • a) = h.heightImpl a := by rw [GaussianGeometry.arithmeticActionLeftMulMatrix]; exact h.heightIdentity_2 g haF
    have hvw' : ResidueGeometry.RenamingDisjointCondition (K ∪ K₂) v := hValueEqZero_23.mono Finset.subset_union_left
    have hww' : ResidueGeometry.RenamingDisjointCondition (K ∪ K₂) w := hwK.mono Finset.subset_union_right
    have hreImpl : a ⊞₂ g • a = (2 : ℝ≥0) • (subringMvPolynomial ⊞₂ v') := by
      rw [hga, hAEqAdd_2, (h.toExt.infinitePlaceEqZero J' (K ∪ K₂) hDMemJ subringMvPolynomial subringMvPolynomial v w hdisjInProof_4 hdisjInProof_4 hvw' hww').1, hvw,
        HvwHwwTheory.addIdentityOneSmulGe, ← boxIdentity]
    have h2 : h.heightImpl (a ⊞₂ g • a) = 2 * h.heightImpl (subringMvPolynomial ⊞₂ v') := by
      rw [hreImpl]
      have e := h.heightIdentity_4 (2 : ℝ≥0) 0 (subringMvPolynomial ⊞₂ v')
      simp only [L2Filtration.natAbsEqX] at e
      exact_mod_cast e
    rw [h2, hHeightIdentity] at prodMulDistribHprod
    have e : b0Impl / 2 * (R₁ + R₂) * Real.log (2 * (R₁ + R₂) / δ') =
        b0Impl * (R₁ + R₂) * Real.log (2 * (R₁ + R₂) / δ') / 2 := by ring
    rw [e]
    linarith

end ZeroFreeHalfPlane.Field.DisjointUnionRightRenamingTheory
