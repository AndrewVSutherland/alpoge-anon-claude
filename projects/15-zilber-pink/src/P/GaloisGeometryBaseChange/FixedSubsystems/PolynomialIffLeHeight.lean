module
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
public import P.GaloisGeometryBaseChange.FixedSubsystems.Measure
public import P.GaloisGeometryBaseChange.FixedSubsystems.DisjointIdentity
public import P.GaloisReductionEstimates.RationalPointHeights.InfinitePlaceEqZero
public import P.GaloisGeometryBaseChange.FixedSubsystems.ToExt
public import P.GaloisGeometryBaseChange.ResidueStepBounds.HeightBound
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.ExactModel
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
import P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.DisjointUnionRightRenamingTheory
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0

namespace MulLeMulIffOfPosLeftCeilNegTheory
open ArithmeticProofFramework.ResidueGeometry
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem matrixIdentity_7 (h : Ext L) : totalRank (h.W.M.Sub Unit) = 1 := by
  rw [FiniteMassSubmoduleSystem.matrixEqRange]; exact h.W.mass

theorem actApp_2 (h : Ext L) (g : renamingGroup MixedAlphabetIndex) {y : h.W.M.F} {δ R : ℝ} (hy : StepLogCondition y δ R) :
    StepLogCondition (h.W.actFiltration g y) δ R := by
  obtain ⟨h1, h2, h3⟩ := hy
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [GaussianGeometry.stepEqAct, GaussianGeometry.stepEqAct, h1 a]
  · rw [GaussianGeometry.stepEqAct, h2, map_top]
  · rw [GaussianGeometry.stepEqAct, h3 a ha, map_bot]

theorem stepIdentityMapTopEq (h : Ext L) (g : renamingGroup MixedAlphabetIndex) (A : ℝ≥0) (y : h.W.M.F) :
    h.W.actFiltration g (y.truncate A) = (h.W.actFiltration g y).truncate A := by
  refine L2Filtration.ext (funext fun a => ?_)
  rw [GaussianGeometry.stepEqAct, L2Filtration.stepIdentity, L2Filtration.stepIdentity, GaussianGeometry.stepEqAct]
  split_ifs
  · exact map_top _
  · rfl
  · exact map_bot _

theorem disjointUnionRight {h : Ext L} {K : Finset MixedAlphabetIndex} {y : h.W.M.F} (hy : RenamingDisjointCondition K y) (A : ℝ≥0) :
    RenamingDisjointCondition K (y.truncate A) := by
  intro g I' hg hd
  have e := hy g I' hg hd
  rw [GaussianGeometry.arithmeticActionLeftMulMatrix] at e ⊢
  rw [stepIdentityMapTopEq, e]

theorem monoLeftSubsetUnionLeft {h : Ext L} {K K' : Finset MixedAlphabetIndex} {x x' : h.W.M.F} (hx : RenamingDisjointCondition K x)
    (hx' : RenamingDisjointCondition K' x') : RenamingDisjointCondition (K ∪ K') (x ⊞₂ x') := by
  intro g I' hg hd
  have e := hx g I' hg (hd.mono_left Finset.subset_union_left)
  have e' := hx' g I' hg (hd.mono_left Finset.subset_union_right)
  rw [GaussianGeometry.arithmeticActionLeftMulMatrix] at e e' ⊢
  rw [GaussianGeometry.subgroupEquivNatAbsEq_2, e, e']

theorem mulIff_31 {δ : ℝ} (hδ : 0 < δ) (m : ℤ) (a : ℝ) : a ≤ δ * m ↔ δ * ⌈a / δ⌉ ≤ δ * m := by
  rw [mul_le_mul_iff_of_pos_left hδ, Int.cast_le, Int.ceil_le, div_le_iff₀ hδ, mul_comm]

theorem mulIffMulNeg {L' : Type} [CompleteRankLattice L'] {w : L2Filtration L'} {δ R R' : ℝ} (hδ : 0 < δ) (hw : StepLogCondition w δ R') (n : ℤ) (A : ℝ≥0)
    (hA : (A : ℝ) = δ * n) (supportCoeff_37 : (A : ℝ) ≤ R) : StepLogCondition (w.truncate A) δ R := by
  obtain ⟨h1, -, -⟩ := hw
  have e1 : ∀ a, a ≤ -(A : ℝ) ↔ δ * ⌈a / δ⌉ ≤ -(A : ℝ) := fun a => by
    have e := mulIff_31 hδ (-n) a
    rw [hA]
    push_cast at e
    simpa only [mul_neg] using e
  have e2 : ∀ a, a ≤ (A : ℝ) ↔ δ * ⌈a / δ⌉ ≤ (A : ℝ) := fun a => by
    rw [hA]
    exact mulIff_31 hδ n a
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [L2Filtration.stepIdentity, L2Filtration.stepIdentity]
    by_cases ha1Impl : a ≤ -(A : ℝ)
    · rw [if_pos ha1Impl, if_pos ((e1 a).1 ha1Impl)]
    · rw [if_neg ha1Impl, if_neg (mt (e1 a).2 ha1Impl)]
      by_cases ha2Impl : a ≤ (A : ℝ)
      · rw [if_pos ha2Impl, if_pos ((e2 a).1 ha2Impl)]
        exact h1 a
      · rw [if_neg ha2Impl, if_neg (mt (e2 a).2 ha2Impl)]
  · rw [L2Filtration.stepIdentity, if_pos (by linarith)]
  · have hA0Impl : (0 : ℝ) ≤ A := A.2
    rw [L2Filtration.stepIdentity, if_neg (by linarith), if_neg (by linarith)]

theorem yIdentity_39 {L' : Type} [CompleteRankLattice L'] {y : L2Filtration L'} {δ R : ℝ} (hδ : 0 < δ) (hy : StepLogCondition y δ R) (A : ℝ≥0)
    (hA : (A : ℝ) = δ * ⌊R / δ⌋) : y.truncate A = y := by
  obtain ⟨h1, h2, h3⟩ := hy
  apply StepCondition.lamIdentity_2
  refine ⟨?_, fun a ha => ?_⟩
  · have e : -(A : ℝ) = δ * ⌈-R / δ⌉ := by
      rw [hA, neg_div, Int.ceil_neg]
      push_cast
      ring
    rw [e, ← h1, h2]
  · have h4 : (⌊R / δ⌋ : ℝ) < a / δ := by
      rw [lt_div_iff₀ hδ, mul_comm, ← hA]
      exact ha
    have h5 : ⌊R / δ⌋ < ⌈a / δ⌉ := by exact_mod_cast h4.trans_le (Int.le_ceil _)
    have hPowEqOnePow : ⌊R / δ⌋ + 1 ≤ ⌈a / δ⌉ := Int.add_one_le_iff.mpr h5
    have h8Impl : (⌊R / δ⌋ : ℝ) + 1 ≤ ⌈a / δ⌉ := by exact_mod_cast hPowEqOnePow
    have h7 : R / δ < (⌊R / δ⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have h9Impl := (div_lt_iff₀ hδ).1 (h7.trans_le h8Impl)
    rw [h1 a]
    exact h3 _ (by linarith [mul_comm (⌈a / δ⌉ : ℝ) δ])

theorem powLeLogb (h : SubmoduleMaskElimMaskData L) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ (subringMvPolynomial v₀ : h.W.M.F) (R δ : ℝ) (J' K₀ I' : Finset MixedAlphabetIndex), h.RangeStepCondition subringMvPolynomial → StepLogCondition subringMvPolynomial δ (R + 1) →
    ResidueGeometry.RenamingDisjointCondition J' subringMvPolynomial → h.RangeStepCondition v₀ → StepLogCondition v₀ δ R → ResidueGeometry.RenamingDisjointCondition K₀ v₀ → Disjoint K₀ (J' ∪ I') →
    0 < δ → δ ≤ 1 → 1 ≤ R → ∀ j : ℕ, ∃ (v : h.W.M.F) (K : Finset MixedAlphabetIndex), h.RangeStepCondition v ∧ StepLogCondition v (δ / 2 ^ j) R ∧
      ResidueGeometry.RenamingDisjointCondition K v ∧ Disjoint K (J' ∪ I') ∧ ResidueGeometry.polynomialIff v = ResidueGeometry.polynomialIff v₀ ∧
      radius v ^ 2 - radius (ResidueGeometry.polynomialIff v₀) ^ 2 = (radius v₀ ^ 2 - radius (ResidueGeometry.polynomialIff v₀) ^ 2) / 2 ^ j ∧
      h.heightImpl (subringMvPolynomial ⊞₂ v) ≤ h.heightImpl (subringMvPolynomial ⊞₂ v₀) +
        j * (c * (2 * R + 1) * Real.log (2 * (2 * R + 1) * 2 ^ j / δ)) := by
  obtain ⟨C₁, hC₁⟩ := disjointEqPolynomialIff h
  refine ⟨max C₁ 0, le_max_right _ _, ?_⟩
  intro subringMvPolynomial v₀ R δ J' K₀ I' hdisjInProof_5 hdisjInProof_3 hdisjInProof_4 hDisjointUnionRight hActAppIdentity hByIdentity_262 hDisjointIdentity_4 hδ hδ1 hR j
  have hc₁ : 0 ≤ max C₁ 0 := le_max_right _ _
  induction j with
  | zero => exact ⟨v₀, K₀, hDisjointUnionRight, by simpa using hActAppIdentity, hByIdentity_262, hDisjointIdentity_4, rfl, by simp, by simp⟩
  | succ j ih =>
    obtain ⟨v, K, hFInProof_2, hExpIdentity_5, algebraMapInProof_161, rationalInProof_3, hv0Impl, submoduleZMod_125, hvH⟩ := ih
    have hmjImpl : δ = ((2 ^ j : ℕ) : ℝ) * (δ / 2 ^ j) := by
      push_cast
      field_simp
    obtain ⟨v', K', hF', hM', hL', hD', h0Impl, hn', hHImpl⟩ :=
      hC₁ subringMvPolynomial v (R + 1) R δ (δ / 2 ^ j) (2 ^ j) J' K I' hdisjInProof_5 hdisjInProof_3 hdisjInProof_4 hFInProof_2 hExpIdentity_5 algebraMapInProof_161 rationalInProof_3
        Nat.one_le_two_pow hmjImpl (by positivity) hδ1 (by linarith) hR
    refine ⟨v', K', hF', by rw [pow_succ, ← div_div]; exact hM', hL', hD', h0Impl.trans hv0Impl, ?_, ?_⟩
    · have e : radius v ^ 2 = radius (ResidueGeometry.polynomialIff v₀) ^ 2 +
          (radius v₀ ^ 2 - radius (ResidueGeometry.polynomialIff v₀) ^ 2) / 2 ^ j := by linarith
      rw [hn', hv0Impl, e, pow_succ]
      ring
    · have hargImpl : 2 * (R + 1 + R) / (δ / 2 ^ j) = 2 * (2 * R + 1) * 2 ^ j / δ := by
        rw [div_div_eq_mul_div]
        ring
      rw [hargImpl] at hHImpl
      have hpos : 0 < 2 * (2 * R + 1) * 2 ^ j / δ := by positivity
      have hL0Impl : 0 ≤ Real.log (2 * (2 * R + 1) * 2 ^ j / δ) := by
        apply Real.log_nonneg
        rw [le_div_iff₀ hδ]
        have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
        nlinarith
      have hLLeM : Real.log (2 * (2 * R + 1) * 2 ^ j / δ) ≤
          Real.log (2 * (2 * R + 1) * 2 ^ (j + 1) / δ) := by
        apply Real.log_le_log hpos
        gcongr
        · norm_num
        · omega
      have hP : 0 ≤ max C₁ 0 * (2 * R + 1) := mul_nonneg hc₁ (by linarith)
      have hC : C₁ * (R + 1 + R) * Real.log (2 * (2 * R + 1) * 2 ^ j / δ) ≤
          max C₁ 0 * (2 * R + 1) * Real.log (2 * (2 * R + 1) * 2 ^ j / δ) := by
        have e : R + 1 + R = 2 * R + 1 := by ring
        rw [e]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) hL0Impl
      have h1 := mul_le_mul_of_nonneg_left hLLeM hP
      have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
      push_cast
      linarith

theorem powLeLog_20 {R δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) (hLe_58 : δ ≤ 1 / 3) : ∃ k : ℕ,
    (R / δ) ^ 2 ≤ 2 ^ k ∧ 0 ≤ Real.log (2 * (2 * R + 1) * 2 ^ k / δ) ∧
    (k : ℝ) * Real.log (2 * (2 * R + 1) * 2 ^ k / δ) ≤ 20 * Real.log (2 * R / δ) ^ 2 := by
  have hPowEqRpowPosOfPos : 6 ≤ 2 * R / δ := by
    rw [le_div_iff₀ hδ]
    linarith
  have hLogEqLeTrans : 1 ≤ Real.log (2 * R / δ) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (2 * R / δ) := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  generalize hℓ : Real.log (2 * R / δ) = ℓ at hLogEqLeTrans
  have hl2Impl := Real.log_two_gt_d9
  have hLogEqLogNonneg := Real.log_two_lt_d9
  refine ⟨⌈2 * ℓ / Real.log 2⌉₊, ?_⟩
  generalize hk : ⌈2 * ℓ / Real.log 2⌉₊ = k
  have hk1Impl : 2 * ℓ ≤ k * Real.log 2 := by
    have := Nat.le_ceil (2 * ℓ / Real.log 2)
    rw [hk, div_le_iff₀ (by linarith)] at this
    exact this
  have hk2Impl : (k : ℝ) ≤ 4 * ℓ := by
    have e := Nat.ceil_lt_add_one (show 0 ≤ 2 * ℓ / Real.log 2 by positivity)
    rw [hk] at e
    have e2 : 2 * ℓ / Real.log 2 ≤ 3 * ℓ := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hDisjointUnionRight_2 : 0 < R / δ := by positivity
  have hAddLePmin : (R / δ) ^ 2 ≤ 2 ^ k := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have : Real.log (R / δ) ≤ ℓ := by
      rw [← hℓ]
      exact Real.log_le_log hDisjointUnionRight_2 (by rw [mul_div_assoc]; linarith)
    push_cast
    linarith
  have hpos : 0 < 2 * (2 * R + 1) * 2 ^ k / δ := by positivity
  have hCoeffEqNormPosIff : 0 ≤ Real.log (2 * (2 * R + 1) * 2 ^ k / δ) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hδ]
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    nlinarith
  have hPowBound_81 : Real.log (2 * (2 * R + 1) * 2 ^ k / δ) ≤ 5 * ℓ := by
    have e : 2 * (2 * R + 1) * 2 ^ k / δ ≤ 3 * 2 ^ k * (2 * R / δ) := by
      rw [div_le_iff₀ hδ]
      have e3Impl : 3 * 2 ^ k * (2 * R / δ) * δ = 6 * R * 2 ^ k := by
        rw [mul_assoc, div_mul_cancel₀ _ hδ.ne']
        ring
      rw [e3Impl]
      have : (0 : ℝ) < 2 ^ k := by positivity
      nlinarith
    have e2 := Real.log_le_log hpos e
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, hℓ] at e2
    have h3 : Real.log 3 ≤ ℓ := by
      rw [← hℓ]
      exact Real.log_le_log (by norm_num) (by linarith)
    have existsDenCast : (k : ℝ) * Real.log 2 ≤ 3 * ℓ := by nlinarith
    linarith
  refine ⟨hAddLePmin, hCoeffEqNormPosIff, ?_⟩
  have := mul_le_mul hk2Impl hPowBound_81 hCoeffEqNormPosIff (by linarith)
  linarith

theorem mulBoundInProof_211 {s p δ n₀ n R : ℝ} {k : ℕ} (hs : 0 < s) (hp : 0 ≤ p) (hps : p * s ≤ 1) (hδ : 0 < δ)
    (hTotalDegreeLeS : δ * s ≤ 1) (hn₀ : 0 ≤ n₀) (hRBound_4 : n₀ ≤ R) (hn : 0 ≤ n) (hR : R ^ 2 ≤ 2 ^ k * δ ^ 2)
    (he : n ^ 2 - p ^ 2 = (n₀ ^ 2 - p ^ 2) / 2 ^ k) : s * n ≤ 3 / 2 := by
  have hX : (n₀ ^ 2 - p ^ 2) / 2 ^ k ≤ δ ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hPowEqBy_278 : s ^ 2 * p ^ 2 ≤ 1 := by
    calc s ^ 2 * p ^ 2 = (p * s) ^ 2 := by ring
      _ ≤ 1 := pow_le_one₀ (mul_nonneg hp hs.le) hps
  have hPowEqBy_240 : s ^ 2 * δ ^ 2 ≤ 1 := by
    calc s ^ 2 * δ ^ 2 = (δ * s) ^ 2 := by ring
      _ ≤ 1 := pow_le_one₀ (mul_nonneg hδ.le hs.le) hTotalDegreeLeS
  have e : n ^ 2 ≤ p ^ 2 + δ ^ 2 := by linarith
  have e2 := mul_le_mul_of_nonneg_left e (sq_nonneg s)
  by_contra hc
  push_neg at hc
  have := mul_lt_mul'' hc hc (by norm_num) (by norm_num)
  nlinarith

end MulLeMulIffOfPosLeftCeilNegTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

set_option maxHeartbeats 800000 in
theorem polynomialIffLeHeight : ∃ C : ℝ, ∀ (subringMvPolynomial : h.W.M.F) (R s δ : ℝ) (J' I' : Finset MixedAlphabetIndex), h.RangeStepCondition subringMvPolynomial →
    StepLogCondition subringMvPolynomial δ (R + 1) → ResidueGeometry.RenamingDisjointCondition J' subringMvPolynomial → Disjoint J' I' → 1 ≤ R → 3 ≤ s → 0 < δ → δ ≤ 1 / s →
    (∀ u : h.W.M.F, h.RangeStepCondition u → StepLogCondition u δ (R + 1) → (∃ K : Finset MixedAlphabetIndex, ResidueGeometry.RenamingDisjointCondition K u ∧ Disjoint K I') →
      h.heightImpl subringMvPolynomial - 1 - s * dist u subringMvPolynomial ≤ h.heightImpl u) →
    ∀ x : h.W.M.F, h.RangeStepCondition x → StepLogCondition x δ R → ResidueGeometry.RenamingDisjointCondition I' x → radius (ResidueGeometry.polynomialIff x) ≤ 1 / s →
      h.heightImpl subringMvPolynomial - C - C * R * Real.log (2 * R / δ) ^ 2 ≤ h.heightImpl (subringMvPolynomial ⊞₂ x) := by
  obtain ⟨c₁, hc₁, hC₁⟩ := MulLeMulIffOfPosLeftCeilNegTheory.powLeLogb h
  refine ⟨5 + 60 * c₁, ?_⟩
  intro subringMvPolynomial R s δ J' I' hdisjInProof_5 hdisjInProof_3 hdisjInProof_4 hJI hR hs hδ hTotalDegreeLeS hminImpl x hxF hAevalEqRange hxI hx0
  have hm := MulLeMulIffOfPosLeftCeilNegTheory.matrixIdentity_7 h.toExt
  have hs0 : 0 < s := by linarith
  have hMulEqLeDivIff_2 : δ * s ≤ 1 := (le_div_iff₀ hs0).1 hTotalDegreeLeS
  have hLe_58 : δ ≤ 1 / 3 := hTotalDegreeLeS.trans (one_div_le_one_div_of_le (by norm_num) hs)
  have hδ1 : δ ≤ 1 := by linarith
  obtain ⟨σ, MatrixSuccCondition, hc, hJ0Impl⟩ := ResidueGeometry.integralEqSum (I := ∅) (I₁ := I') (Finset.disjoint_empty_left _) J'
  have hex := hc.elimNeZero 0
  have hgSImpl : σ 0 • subringMvPolynomial = subringMvPolynomial := hdisjInProof_4 (σ 0) (I' ∪ MatrixSuccCondition 0) (ResidueGeometry.EquivPermCondition.renaming hex).1
    (Finset.disjoint_union_right.mpr ⟨hJI, (hJ0Impl 0).symm⟩)
  have hDisjointUnionRight_3 : h.W.actFiltration (σ 0) subringMvPolynomial = subringMvPolynomial := by rw [← GaussianGeometry.arithmeticActionLeftMulMatrix]; exact hgSImpl
  have hDisjointUnionRight : h.RangeStepCondition (h.W.actFiltration (σ 0) x) := h.isRatInProof_3 (σ 0) hxF
  have hActAppIdentity : StepLogCondition (h.W.actFiltration (σ 0) x) δ R := MulLeMulIffOfPosLeftCeilNegTheory.actApp_2 h.toExt (σ 0) hAevalEqRange
  have hByIdentity_262 : ResidueGeometry.RenamingDisjointCondition (MatrixSuccCondition 0) (h.W.actFiltration (σ 0) x) := by
    have e := ResidueGeometry.RenamingDisjointCondition.elimNeZero (I := ∅) (by simpa using hxI) hex (Finset.disjoint_empty_left _)
    rw [Finset.empty_union, GaussianGeometry.arithmeticActionLeftMulMatrix] at e
    exact e
  have hDisjointIdentity_4 : Disjoint (MatrixSuccCondition 0) (J' ∪ I') :=
    Finset.disjoint_union_right.mpr ⟨hJ0Impl 0, by simpa using hc.indepFunGt 0⟩
  have memSpanPair : h.heightImpl (subringMvPolynomial ⊞₂ h.W.actFiltration (σ 0) x) = h.heightImpl (subringMvPolynomial ⊞₂ x) := by
    conv_lhs => rw [← hDisjointUnionRight_3, ← GaussianGeometry.subgroupEquivNatAbsEq_2]
    exact h.heightIdentity_2 (σ 0) (h.piFiniteIccLe hdisjInProof_5 hxF)
  have hp0 : ResidueGeometry.polynomialIff (h.W.actFiltration (σ 0) x) = ResidueGeometry.polynomialIff x := by
    rw [← GaussianGeometry.arithmeticActionLeftMulMatrix]
    exact (ResidueGeometry.polynomialIffIdentity (σ 0) x).1
  have hStepConditionIdentity : radius (h.W.actFiltration (σ 0) x) ≤ R := (ResidueGeometry.StepCondition.filterLeB ⟨hActAppIdentity.2.1, hActAppIdentity.2.2⟩ hm).1
  have hp : radius (ResidueGeometry.polynomialIff (h.W.actFiltration (σ 0) x)) ≤ 1 / s := by rw [hp0]; exact hx0
  generalize h.W.actFiltration (σ 0) x = v₀ at hDisjointUnionRight hActAppIdentity hByIdentity_262 hDisjointIdentity_4 memSpanPair hStepConditionIdentity hp
  obtain ⟨k, hAddLePmin, hCoeffEqNormPosIff, hprodImpl⟩ := MulLeMulIffOfPosLeftCeilNegTheory.powLeLog_20 hR hδ hLe_58
  obtain ⟨derivationSubmoduleSum, subalgebraInProof_15, hInstFintypeNeZero, hKLtM, hKStrictBound, hAddBound_22, -, hknImpl, hkH⟩ :=
    hC₁ subringMvPolynomial v₀ R δ J' (MatrixSuccCondition 0) I' hdisjInProof_5 hdisjInProof_3 hdisjInProof_4 hDisjointUnionRight hActAppIdentity hByIdentity_262 hDisjointIdentity_4 hδ hδ1 hR k
  have hR2Impl : R ^ 2 ≤ 2 ^ k * δ ^ 2 := by
    rw [div_pow, div_le_iff₀ (by positivity)] at hAddLePmin
    exact hAddLePmin
  have hMulIdentity_200 : s * radius derivationSubmoduleSum ≤ 3 / 2 :=
    MulLeMulIffOfPosLeftCeilNegTheory.mulBoundInProof_211 hs0 (valueNonneg _) ((le_div_iff₀ hs0).1 hp) hδ hMulEqLeDivIff_2 (valueNonneg _) hStepConditionIdentity
      (valueNonneg _) hR2Impl hknImpl
  obtain ⟨w, withZeroInProof, hWMemM, hValuePos_33, hwH, hWLeD⟩ :=
    SqrtOneTopUniqueTheory.heightBound_3 h.toExt (R' := R + 1 + R + 2 * δ) hδ (h.piFiniteIccLe hdisjInProof_5 hInstFintypeNeZero)
      (ResidueGeometry.StepCondition.box ⟨hdisjInProof_3.2.1, hdisjInProof_3.2.2⟩ ⟨hKLtM.2.1, hKLtM.2.2⟩) le_rfl (MulLeMulIffOfPosLeftCeilNegTheory.monoLeftSubsetUnionLeft hdisjInProof_4 hKStrictBound)
  have hn0Impl : (0 : ℝ) ≤ (⌊(R + 1) / δ⌋ : ℤ) := by
    exact_mod_cast Int.floor_nonneg.mpr (by positivity)
  obtain ⟨A, hA⟩ : ∃ A : ℝ≥0, (A : ℝ) = δ * (⌊(R + 1) / δ⌋ : ℤ) :=
    ⟨⟨δ * (⌊(R + 1) / δ⌋ : ℤ), mul_nonneg hδ.le hn0Impl⟩, rfl⟩
  have supportCoeff_37 : (A : ℝ) ≤ R + 1 := by
    rw [hA]
    have := Int.floor_le ((R + 1) / δ)
    calc δ * (⌊(R + 1) / δ⌋ : ℝ) ≤ δ * ((R + 1) / δ) := mul_le_mul_of_nonneg_left this hδ.le
      _ = R + 1 := by field_simp
  have hCoeffEqMulValInv : Disjoint (J' ∪ subalgebraInProof_15) I' :=
    Finset.disjoint_union_left.mpr ⟨hJI, (Finset.disjoint_union_right.mp hAddBound_22).2⟩
  have hminImpl_2 := hminImpl (w.truncate A) (h.isRatInProof_7 A withZeroInProof) (MulLeMulIffOfPosLeftCeilNegTheory.mulIffMulNeg hδ hWMemM _ A hA supportCoeff_37)
    ⟨J' ∪ subalgebraInProof_15, MulLeMulIffOfPosLeftCeilNegTheory.disjointUnionRight hValuePos_33 A, hCoeffEqMulValInv⟩
  have huH : h.heightImpl (w.truncate A) ≤ h.heightImpl (subringMvPolynomial ⊞₂ derivationSubmoduleSum) := (h.heightBound_5 withZeroInProof A).trans hwH
  have hud : dist (w.truncate A) subringMvPolynomial ≤ 2 * δ + radius derivationSubmoduleSum := by
    have e1 : dist (w.truncate A) (subringMvPolynomial.truncate A) ≤ dist w subringMvPolynomial := by
      have := (L2Filtration.lipschitzWithGtLam A).dist_le_mul w subringMvPolynomial
      simpa using this
    rw [MulLeMulIffOfPosLeftCeilNegTheory.yIdentity_39 hδ hdisjInProof_3 A hA] at e1
    have e2 : dist (subringMvPolynomial ⊞₂ derivationSubmoduleSum) subringMvPolynomial = radius derivationSubmoduleSum := by rw [dist_comm]; exact distIdentity_4 subringMvPolynomial derivationSubmoduleSum
    calc dist (w.truncate A) subringMvPolynomial ≤ dist w subringMvPolynomial := e1
      _ ≤ dist w (subringMvPolynomial ⊞₂ derivationSubmoduleSum) + dist (subringMvPolynomial ⊞₂ derivationSubmoduleSum) subringMvPolynomial := dist_triangle _ _ _
      _ ≤ 2 * δ + radius derivationSubmoduleSum := add_le_add hWLeD e2.le
  generalize dist (w.truncate A) subringMvPolynomial = d at hud hminImpl_2
  generalize h.heightImpl (w.truncate A) = HomogeneousStdElimFderivData at hminImpl_2 huH
  generalize radius derivationSubmoduleSum = mulIdentity_16 at hud hMulIdentity_200
  generalize Real.log (2 * (2 * R + 1) * 2 ^ k / δ) = SubmoduleParSubalgebraMatrixBindData at hCoeffEqNormPosIff hprodImpl hkH
  generalize Real.log (2 * R / δ) = ℓ at hprodImpl ⊢
  have hsdImpl : s * d ≤ 7 / 2 := by
    have := mul_le_mul_of_nonneg_left hud hs0.le
    have e : s * (2 * δ + mulIdentity_16) = 2 * (δ * s) + s * mulIdentity_16 := by ring
    linarith
  have hP : c₁ * (2 * R + 1) ≤ c₁ * (3 * R) := mul_le_mul_of_nonneg_left (by linarith) hc₁
  have e2 := mul_le_mul_of_nonneg_left hprodImpl (mul_nonneg hc₁ (by linarith : (0 : ℝ) ≤ 2 * R + 1))
  have e3Impl := mul_le_mul_of_nonneg_right hP (by positivity : (0 : ℝ) ≤ 20 * ℓ ^ 2)
  have e4 : (k : ℝ) * (c₁ * (2 * R + 1) * SubmoduleParSubalgebraMatrixBindData) = c₁ * (2 * R + 1) * ((k : ℝ) * SubmoduleParSubalgebraMatrixBindData) := by ring
  have lastInProof_6 : 0 ≤ R * ℓ ^ 2 := by positivity
  linarith

end ZeroFreeHalfPlane.Field.DisjointUnionRightRenamingTheory

