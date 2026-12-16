module
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.HeightLog
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.StepEqSupportMonomial
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.ELeMul
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.ELeHeightLog
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.SupportMonomialMatrixMatrix2
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.ELeSupportMonomial
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.LogLeMax

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroFreeHalfPlane.Field.ToFENNRealTheory
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

def dimCondition (c : ℝ) {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (Hp : ℕ) : ℝ :=
  c * ((E.sumR : ℝ) + 1) * (∑ v, h.heightImpl (E.z v) +
    ((E.sumR : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.sumR : ℝ) + 1)) + ((E.sumR : ℝ) + 1) * Real.log Hp)

theorem resDistinct : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (p : 𝓞 L × 𝓞 L) (Hp : ℕ), p ≠ 0 → 1 ≤ Hp →
    NumberField.house (p.1 : L) ≤ Hp → NumberField.house (p.2 : L) ≤ Hp →
    ∃ ε : ℕ → valuationSubringInProof L → ℝ, ∀ j < 2 * E.sumR, (∀ q, 0 ≤ ε j q) ∧
      (∀ s : Finset (valuationSubringInProof L), ∑ q ∈ s, ε j q * h.logCard q ≤ dimCondition h c E Hp) ∧
      -h.onePoint ((E.saturatedFiltration.fiber ((p.1 : L), (p.2 : L))).step (E.sumR - j)) ≤ dimCondition h c E Hp ∧
      ∀ (q : valuationSubringInProof L) (E' : BinaryForms.Data (h.A.res q.1.P).M k), E.ResCondition q E' → (q.1.ι p.1, q.1.ι p.2) ≠ 0 →
        RealValuedLattice.rankDistance ((h.res q).red ((E.saturatedFiltration.fiber ((p.1 : L), (p.2 : L))).step (E.sumR - j)))
          ((E'.saturatedFiltration.fiber (q.1.ι p.1, q.1.ι p.2)).step (E.sumR - j)) ≤ ε j q := by
  obtain ⟨c1, hc1, H1⟩ := ToFOneLeTheory.eLeMul h
  obtain ⟨c2, hc2Impl, H2⟩ := ToFOneLeTheory.eLeHeightLog h
  obtain ⟨c3Impl, hc3, H3Impl⟩ := ToFOneLeTheory.eLeAdd h
  obtain ⟨ofNatCond, hc4Impl, CharZeroIsAlgClosedCondition_2⟩ := ToFOneLeTheory.eLeSupportMonomial h
  obtain ⟨ofNatCond_2, complexInProof_9, PolynomialIsAlgebraicCondition⟩ := ToFOneLeTheory.logLeMax h
  have hm : (0 : ℝ) ≤ 2 * max 1 c1 := by positivity
  refine ⟨2 * max 1 c1 + c2 + c3Impl + ofNatCond + ofNatCond_2, by positivity, ?_⟩
  intro k E p Hp hp hHp hp1 hp2
  obtain ⟨ε, hε⟩ := PolynomialIsAlgebraicCondition E p Hp hp hHp hp1 hp2
  refine ⟨fun j q => ε (j + 1) q, fun j hj => ?_⟩
  have he1 : 1 ≤ j + 1 := by omega
  have he2Impl : j + 1 ≤ 2 * E.sumR := by omega
  obtain ⟨hε0, hPowStrictBound_2, hCardEqLeTrans⟩ := hε (j + 1) he1 he2Impl
  have hq : ((p.1 : L), (p.2 : L)) ≠ 0 := by
    intro h0
    apply hp
    have a1 : (p.1 : L) = 0 := congrArg Prod.fst h0
    have a2 : (p.2 : L) = 0 := congrArg Prod.snd h0
    ext
    · exact_mod_cast a1
    · exact_mod_cast a2
  have hstepImpl := ToFOneLeTheory.stepEqSupportMonomial E.toData hq j
  have hlb : ∀ c, dimCondition h c E Hp = ToFOneLeTheory.heightLog h c E Hp := fun _ => rfl
  refine ⟨hε0, fun s => ?_, ?_, ?_⟩
  · rw [hlb]
    refine (hPowStrictBound_2 s).trans (ToFOneLeTheory.heightLogBound_3 h ?_ E hHp)
    linarith
  · rw [hstepImpl, hlb]
    have g1 := H1 E (j + 1) he1 he2Impl
    have g2 := H2 E (j + 1) he1 he2Impl
    have continuousLinearMapInProof := H3Impl E (j + 1) he1 he2Impl
    have subgroupInProof_2 := CharZeroIsAlgClosedCondition_2 E p Hp hp hHp hp1 hp2 (j + 1) he1 he2Impl
    have b2Impl := ToFOneLeTheory.heightLogBound h hc2Impl E hHp
    have b3Impl := ToFOneLeTheory.heightLogBound h hc3 E hHp
    have b1Impl := ToFOneLeTheory.heightLogBound_2 h (c := c1) E hHp
    have hCardLeR : (0 : ℝ) ≤ 2 * (E.sumR : ℝ) + 1 := by positivity
    have subalgebraCoreCondition : (2 * (E.sumR : ℝ) + 1) * -h.onePoint (E.sections (j + 1)) ≤ (2 * (E.sumR : ℝ) + 1) * ToFOneLeTheory.heightLog_2 h c1 E :=
      mul_le_mul_of_nonneg_left g1 hCardLeR
    have hsum : ToFOneLeTheory.heightLog h (2 * max 1 c1) E Hp + ToFOneLeTheory.heightLog h c2 E Hp + ToFOneLeTheory.heightLog h c3Impl E Hp +
        ToFOneLeTheory.heightLog h ofNatCond E Hp + ToFOneLeTheory.heightLog h ofNatCond_2 E Hp =
        ToFOneLeTheory.heightLog h (2 * max 1 c1 + c2 + c3Impl + ofNatCond + ofNatCond_2) E Hp := by
      simp only [ToFOneLeTheory.heightLogIdentity]
    have pointSubmoduleLePow : 0 ≤ ToFOneLeTheory.heightLog h ofNatCond_2 E Hp := by
      rw [ToFOneLeTheory.heightLogEqAdd]
      have := ToFOneLeTheory.valueNonneg_132 h E hHp
      have : (0 : ℝ) ≤ E.sumR := Nat.cast_nonneg _
      positivity
    linarith
  · intro q E' hE hq'
    have hUnivEqCardUniv : E'.sumR = E.sumR := by
      unfold BinaryForms.Data.sumR
      rw [hE.2.2]
    have hstep' := ToFOneLeTheory.stepEqSupportMonomial E' hq' j
    rw [hUnivEqCardUniv] at hstep'
    rw [hstepImpl, hstep']
    exact hCardEqLeTrans q E' hE hq'

end ZeroFreeHalfPlane.Field.ToFENNRealTheory
