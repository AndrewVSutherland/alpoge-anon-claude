module
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
public import P.Framework.SubmoduleSystems.L2Filtrations.IntOfRealOfNonpos
public import P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.Const

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroFreeHalfPlane.Field.ToFENNRealTheory
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0

namespace IntegralBiUnionFinsetVolumeRealIocTheory_2

theorem stepEqRange {M : Type*} [CompleteRankLattice M] {x z : L2Filtration M} {R : ℕ}
    (hx : ∀ a, x.step a = x.step (⌈a⌉ : ℤ)) (hz : ∀ a, z.step a = z.step (⌈a⌉ : ℤ))
    (hxW : x.LowStepFtopData R) (hzWImpl : z.LowStepFtopData R) :
    ∫ a, RealValuedLattice.rankDistance (x.step a) (z.step a) =
      ∑ j ∈ Finset.range (2 * R), RealValuedLattice.rankDistance (x.step (R - j)) (z.step (R - j)) := by
  set f : ℝ → ℝ := fun a => RealValuedLattice.rankDistance (x.step a) (z.step a) with hf
  have hint : Integrable f := IntegrableSqMeasureTheory.integrableGtStep_9 x z
  set s : ℕ → Set ℝ := fun j => Set.Ioc ((R : ℝ) - j - 1) (R - j) with hs
  have hdisj : Set.Pairwise (↑(Finset.range (2 * R)) : Set ℕ) (Function.onFun Disjoint s) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro a ha hb
    simp only [hs, Set.mem_Ioc] at ha hb
    rcases Nat.lt_or_gt_of_ne hij with hl | hl
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hl
      linarith
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast hl
      linarith
  have hvalImpl : ∀ j, ∫ a in s j, f a = f (R - j) := by
    intro j
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => f (R - j)) (fun a ha => ?_)]
    · simp [Real.volume_real_Ioc]
    · have hc : ⌈a⌉ = (R : ℤ) - j := by
        rw [Int.ceil_eq_iff]
        push_cast
        constructor <;> linarith [ha.1, ha.2]
      simp only [hf]
      rw [hx a, hz a, hc]
      push_cast
      rfl
  have hout : ∀ a ∉ ⋃ j ∈ Finset.range (2 * R), s j, f a = 0 := by
    intro a ha
    by_cases h1 : a ≤ -(R : ℝ)
    · simp only [hf]
      rw [hxW.low a h1, hzWImpl.low a h1, RealValuedLattice.valueEqZero_30]
    by_cases h2 : (R : ℝ) < a
    · simp only [hf]
      rw [hxW.high a h2, hzWImpl.high a h2, RealValuedLattice.valueEqZero_30]
    exfalso
    apply ha
    rw [not_le] at h1
    rw [not_lt] at h2
    have hc1 : -(R : ℤ) < ⌈a⌉ := by
      have h3 : ((-(R : ℤ) : ℤ) : ℝ) < (⌈a⌉ : ℝ) := by
        push_cast
        exact lt_of_lt_of_le h1 (Int.le_ceil a)
      exact_mod_cast h3
    have hc2Impl : ⌈a⌉ ≤ (R : ℤ) := Int.ceil_le.2 (by exact_mod_cast h2)
    have hn : ((((R : ℤ) - ⌈a⌉).toNat : ℕ) : ℤ) = (R : ℤ) - ⌈a⌉ := Int.toNat_of_nonneg (by omega)
    have ht : ((((R : ℤ) - ⌈a⌉).toNat : ℕ) : ℝ) = (R : ℝ) - (⌈a⌉ : ℝ) := by
      have := congrArg (fun t : ℤ => (t : ℝ)) hn
      push_cast at this
      exact this
    refine Set.mem_iUnion₂.2 ⟨((R : ℤ) - ⌈a⌉).toNat, ?_, ?_⟩
    · simp only [Finset.mem_range]
      omega
    · simp only [hs, Set.mem_Ioc, ht]
      constructor
      · linarith [Int.ceil_lt_add_one a]
      · linarith [Int.le_ceil a]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout,
    integral_biUnion_finset _ (fun _ _ => measurableSet_Ioc) hdisj fun _ _ => hint.integrableOn]
  exact Finset.sum_congr rfl fun j _ => hvalImpl j

end IntegralBiUnionFinsetVolumeRealIocTheory_2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

theorem distLeRange_3 {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (p : 𝓞 L × 𝓞 L) (q : valuationSubringInProof L)
    (E' : BinaryForms.Data (h.A.res q.1.P).M k) (hE : E.ResCondition q E') (hq : (q.1.ι p.1, q.1.ι p.2) ≠ 0) :
    dist (h.resInProof q (E.saturatedFiltration.fiber ((p.1 : L), (p.2 : L)))) (E'.saturatedFiltration.fiber (q.1.ι p.1, q.1.ι p.2)) ^ 2 ≤
      4 * E.sumR * ∑ j ∈ Finset.range (2 * E.sumR),
        RealValuedLattice.rankDistance ((h.res q).red ((E.saturatedFiltration.fiber ((p.1 : L), (p.2 : L))).step (E.sumR - j)))
          ((E'.saturatedFiltration.fiber (q.1.ι p.1, q.1.ι p.2)).step (E.sumR - j)) := by
  classical
  have : Infinite L := CharZero.infinite L
  set y := E.saturatedFiltration.fiber ((p.1 : L), (p.2 : L)) with hy
  set z := E'.saturatedFiltration.fiber (q.1.ι p.1, q.1.ι p.2) with hz
  have hp0 : ((p.1 : L), (p.2 : L)) ≠ 0 := by
    intro h0
    apply hq
    have e1 : p.1 = 0 := by simpa using congrArg Prod.fst h0
    have e2 : p.2 = 0 := by simpa using congrArg Prod.snd h0
    simp [e1, e2]
  have hCardLeR : E'.sumR = E.sumR := by
    simp only [BinaryForms.Data.sumR, hE.2.2]
  have hyI : BinaryForms.IsIntegerStepWithin y E.sumR := BinaryForms.Data.onePointInfty E.toData hp0
  have hzI : BinaryForms.IsIntegerStepWithin z E.sumR := by
    rw [← hCardLeR]
    exact BinaryForms.Data.onePointInfty E' hq
  have hxs : ∀ a, (h.resInProof q y).step a = (h.res q).red (y.step a) := fun a => by
    simp only [SubmoduleMaskElimMaskData.resInProof, Field.DepSubalgebraEndDegreeDepData.resInProof, L2Filtration.stepIdentity_2]
  have hbot : (h.res q).red (⊥ : h.W.M.Sub Unit) = ⊥ := by
    refine (RealValuedLattice.aEqB_5 ?_).symm
    rw [RealValuedLattice.subIdentity_3 bot_le]
    rw [sub_eq_zero]
    have e := (h.res q).finrankBoundPolynomialIdentity (⊥ : h.W.M.Sub Unit)
    rw [← FiniteMassSubmoduleSystem.subCardEq, ← FiniteMassSubmoduleSystem.subCardEq] at e
    rw [e]
    simp only [FiniteMassSubmoduleSystem.subCardEq, FiniteMassSubmoduleSystem.rank_bot]
  have hyWImpl := hyI.existsComputableEffectiveCase
  have hzWImpl := hzI.existsComputableEffectiveCase
  have hxW : (h.resInProof q y).LowStepFtopData E.sumR :=
    ⟨fun a ha => by rw [hxs, hyWImpl.low a ha, (h.res q).redEqTop],
      fun a ha => by rw [hxs, hyWImpl.high a ha, hbot]⟩
  have hx' : ∀ a, (h.resInProof q y).step a = (h.resInProof q y).step (⌈a⌉ : ℤ) := fun a => by
    rw [hxs, hxs, ← hyI.1 a]
  obtain ⟨h1, -⟩ := L2Filtration.distLeMeasure hxW hzWImpl
  rw [← IntegrableSqMeasureTheory.stepEqMeasure, IntegralBiUnionFinsetVolumeRealIocTheory_2.stepEqRange hx' hzI.1 hxW hzWImpl] at h1
  simp only [hxs] at h1
  have hS : 0 ≤ ∑ j ∈ Finset.range (2 * E.sumR),
      RealValuedLattice.rankDistance ((h.res q).red (y.step (E.sumR - j))) (z.step (E.sumR - j)) :=
    Finset.sum_nonneg fun j _ => RealValuedLattice.valueNonneg_8 _ _
  have hR0Impl : (0 : ℝ) ≤ E.sumR := Nat.cast_nonneg _
  calc _ ≤ _ := h1
    _ ≤ _ := by nlinarith

end ZeroFreeHalfPlane.Field.ToFENNRealTheory
