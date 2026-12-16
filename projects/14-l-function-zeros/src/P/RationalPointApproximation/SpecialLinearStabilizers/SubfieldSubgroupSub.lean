module

public import P.WittLinearExtension.TeichmullerWords.EvalEqZero
public import P.CellFunctionalCalculus.CellStabilisers.TorCell
public import P.ResidueGeometry.GroupActionModules.CeilAnti
public import P.CellFunctionalCalculus.FrobeniusLimitApproximation.MvPolynomialIdentity
public import P.CellFunctionalCalculus.FrobeniusLimitApproximation.CeilIntCastCoeffXAddOnePow
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.OnePoint
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.StabImC

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.GtIffLtDivLtDivIffOfPosRightTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArithmeticProofFramework.BinaryForms

variable {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {N : MatrixZModCondition M}

theorem subfieldSubgroupSub (aevalIdentityEqZero_2 : ∀ a, N.up.rankMeasure {a} = 0) {y : M.F}
    (h : ∀ j i : ℕ, LocSubmoduleCondition_2 (N.instMulIdentityCard fun a => stabInProof_2 (PrimeFieldClosure p) (-1) (-1) i (coeffFinsuppMeasurableId p j a)) y y (i / (p : ℝ) ^ j))
    (D : ℕ) (t : (PrimeFieldClosure p)ˣ) (ht : (t : PrimeFieldClosure p) ^ p ^ D ≠ 1) :
    ArithmeticProofFramework.PrimePowerModules.CondSuccCondition (ceilInProof N y ((t : PrimeFieldClosure p) ^ p ^ D : PrimeFieldClosure p)) (subgroupSub (N.tor p D t)⁻¹ • y) (3 / (p : ℝ) ^ D) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  set Λ : ℝ≥0 := (p : ℝ≥0) ^ D with hΛ
  have hValueNonneg_23 : Λ ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp)
  have hPowIdentity_75 : (Λ : ℝ) = (p : ℝ) ^ D := by rw [hΛ]; push_cast; rfl
  have hLtOfLtOfLeIdentity_4 : (0 : ℝ) < Λ := by rw [hPowIdentity_75]; exact pow_pos (by exact_mod_cast Nat.pos_of_ne_zero hp) D
  obtain ⟨G, -, hfnImpl, hgeImpl, hlt⟩ := N.existsStepStab hp D
  set b : M.F := OfLeAddMulInfiniteTheory.natAbsInlBound 0 (Λ • y) with hBEqMatrix
  have hb : ∀ a, b.step a = (Λ • y).step (⌈a⌉ : ℤ) := fun a => by
    rw [hBEqMatrix, OfLeAddMulInfiniteTheory.stepIdentity_20, sub_zero]
  have hint : ∀ a, b.step a = b.step (⌈a⌉ : ℤ) := fun a => by rw [hb, hb, Int.ceil_intCast]
  have hsy : ∀ a, (Λ • y).step a = y.step (a / Λ) := fun a => L2Filtration.stepBoundInProof hValueNonneg_23 y a
  have low : ∀ n, SubAddChooseEqTheory.AntiCondition (fun l : ℤ => b.step l) n (G.instMulIdentityCard (stabInProof_2 (PrimeFieldClosure p) (-1) (-1) n)) := by
    intro n l
    show (b.step (l : ℝ)).subInProof_3 (G.instMulIdentityCard (stabInProof_2 (PrimeFieldClosure p) (-1) (-1) n)) ≤ b.step ((l - n : ℤ) : ℝ)
    rw [hfnImpl, hb, hb, Int.ceil_intCast, Int.ceil_intCast, hsy, hsy]
    have e : (((l - n : ℤ) : ℝ) / Λ) = (l : ℝ) / Λ - n / (p : ℝ) ^ D := by
      rw [← hPowIdentity_75]; push_cast; field_simp
    rw [e]
    exact h D n ((l : ℝ) / Λ)
  have ht0Impl : (t : PrimeFieldClosure p) ≠ 0 := t.ne_zero
  have ht1Impl : (t : PrimeFieldClosure p) ≠ 1 := fun h1 => ht (by rw [h1, one_pow])
  have hu : ((N.tor p D t)⁻¹).1 = G.instMulIdentityCard fun H => (t : PrimeFieldClosure p)⁻¹ ^ H := by
    rw [hfnImpl, ← map_inv, MatrixZModCondition.torEqPow]
    simp only [Units.val_inv_eq_inv_val]
  have hSLeUniv := CeilSubOneCeilIntCastTheory.mvPolynomialIdentity_81 G hint low ht0Impl ht1Impl hu
  have hsmImpl := CeilSubOneCeilIntCastTheory.powEqSubfield N.up y N.totalDegreeIffEval D (t : PrimeFieldClosure p)
  have existsMatrixFinrank : ∀ r, (Λ • N.up).step r ≤ (CeilSubOneCeilIntCastTheory.mvPolynomialInProof_3 G).step (r - 1) := fun r => by
    rw [CeilSubOneCeilIntCastTheory.mvPolynomialIdentity_53, hgeImpl, L2Filtration.stepBoundInProof hValueNonneg_23, ← hPowIdentity_75]
    refine N.up.anti (div_le_div_of_nonneg_right ?_ hLtOfLtOfLeIdentity_4.le)
    have := Int.ceil_lt_add_one (r - 1)
    linarith
  have cardLeMinpoly : ∀ r, (CeilSubOneCeilIntCastTheory.mvPolynomialInProof_3 G).step r ≤ (Λ • N.up).step (r - 0) := fun r => by
    rw [CeilSubOneCeilIntCastTheory.mvPolynomialIdentity_53, hgeImpl, L2Filtration.stepBoundInProof hValueNonneg_23, ← hPowIdentity_75, sub_zero]
    exact N.up.anti (div_le_div_of_nonneg_right (Int.le_ceil r) hLtOfLtOfLeIdentity_4.le)
  have padicIntIffAlgebraMap : ∀ r, (Λ • N.totalDegreeIffEval).step r ≤ (CeilSubOneCeilIntCastTheory.natAbsInProof_2 G).step (r - 0) := fun r => by
    rw [CeilSubOneCeilIntCastTheory.natAbsEqSub, hlt, L2Filtration.stepBoundInProof hValueNonneg_23, sub_zero]
    refine le_iSup₂_of_le (f := fun b (_ : b > -((((1 - ⌈r⌉ : ℤ)) : ℝ) / (p : ℝ) ^ D)) => N.totalDegreeIffEval.step b) (r / Λ) ?_ le_rfl
    rw [← hPowIdentity_75, gt_iff_lt, ← neg_div, div_lt_div_iff_of_pos_right hLtOfLtOfLeIdentity_4]
    have := Int.ceil_lt_add_one r
    push_cast
    linarith
  have inlLeExp : ∀ r, (CeilSubOneCeilIntCastTheory.natAbsInProof_2 G).step r ≤ (Λ • N.totalDegreeIffEval).step (r - 1) := fun r => by
    rw [CeilSubOneCeilIntCastTheory.natAbsEqSub, hlt, L2Filtration.stepBoundInProof hValueNonneg_23]
    refine iSup₂_le fun c hc => N.totalDegreeIffEval.anti ?_
    rw [← hPowIdentity_75, gt_iff_lt, ← neg_div] at hc
    have h2 : (r - 1) / Λ ≤ -(((1 - ⌈r⌉ : ℤ)) : ℝ) / Λ := by
      refine div_le_div_of_nonneg_right ?_ hLtOfLtOfLeIdentity_4.le
      have := Int.le_ceil r
      push_cast
      linarith
    linarith
  have y1Impl : ∀ r, (Λ • y).step r ≤ b.step (r - 1) := fun r => by
    rw [hb]
    refine (Λ • y).anti ?_
    have := Int.ceil_lt_add_one (r - 1)
    linarith
  have y0Impl : ∀ r, b.step r ≤ (Λ • y).step (r - 0) := fun r => by
    rw [hb, sub_zero]
    exact (Λ • y).anti (Int.le_ceil r)
  have hcoordEach := CeilSubOneCeilIntCastTheory.stepBoundInProof_16 existsMatrixFinrank y1Impl padicIntIffAlgebraMap ((t : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))
  have NumberFieldLamCondition := CeilSubOneCeilIntCastTheory.stepBoundInProof_16 cardLeMinpoly y0Impl inlLeExp ((t : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))
  rw [hsmImpl, hSLeUniv] at hcoordEach NumberFieldLamCondition
  have hW : ∀ a, (ceilInProof N y ((t : PrimeFieldClosure p) ^ p ^ D : PrimeFieldClosure p)).step a =
      ((Λ : ℝ≥0) • frobeniusLimit p (onePointZMod_3 p) (onePointZMod_8 N.up y N.totalDegreeIffEval) ((t : PrimeFieldClosure p) ^ p ^ D : PrimeFieldClosure p)).step (Λ * a) := by
    intro a
    rw [L2Filtration.stepBoundInProof hValueNonneg_23, mul_div_cancel_left₀ _ hLtOfLtOfLeIdentity_4.ne']
    rfl
  have hV : ∀ a, (subgroupSub (N.tor p D t)⁻¹ • y).step a = ((Λ • y).step (Λ * a)).subInProof_3 ((N.tor p D t)⁻¹).1 := by
    intro a
    rw [subgroupSubEqStep, hsy, mul_div_cancel_left₀ _ hLtOfLtOfLeIdentity_4.ne']
  have h3 : (3 : ℝ) / (p : ℝ) ^ D = 3 / Λ := by rw [hPowIdentity_75]
  refine ⟨fun a => ?_, fun a => ?_⟩
  · rw [hW, hV, h3]
    refine (hcoordEach (Λ * a)).trans ?_
    rw [stepIdentity_6]
    refine (SubmoduleSystem.Sub.monotoneLLe _ (y0Impl _)).trans (SubmoduleSystem.Sub.monotoneLLe _ ((Λ • y).anti ?_))
    have : (Λ : ℝ) * (a - 3 / Λ) = Λ * a - 3 := by field_simp
    rw [this]
    linarith
  · rw [hW, hV, h3]
    refine (SubmoduleSystem.Sub.monotoneLLe _ (y1Impl _)).trans ?_
    rw [← stepIdentity_6]
    refine (NumberFieldLamCondition (Λ * a - 1)).trans (L2Filtration.anti _ ?_)
    have : (Λ : ℝ) * (a - 3 / Λ) = Λ * a - 3 := by field_simp
    rw [this]
    linarith

