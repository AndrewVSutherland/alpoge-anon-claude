module

public import P.CellFunctionalCalculus.CellBoxCounting.Kernel
public import P.CellFunctionalCalculus.CellBoxCounting.FramePre
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubBound

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.RPosPiUnivIccTheory
open FiniteMassSubmoduleSystem SubmoduleSystem

section Cube
variable {B : Type} [Fintype B]
def expIdentity (B : Type) (x y : ℝ) : Set (B → ℝ) := Set.pi Set.univ fun _ => Set.Icc x y

omit [Fintype B] in
theorem subIff_14 {x y : ℝ} {v : B → ℝ} : v ∈ expIdentity B x y ↔ ∀ β, x ≤ v β ∧ v β ≤ y :=
  Set.mem_univ_pi.trans <| forall_congr' fun _ => Set.mem_Icc

theorem measurableSetExpIdentity (x y : ℝ) : MeasurableSet (expIdentity B x y) :=
  .univ_pi fun _ => measurableSet_Icc

theorem volumeEqCard_2 {x y : ℝ} (h : x ≤ y) : volume.real (expIdentity B x y) = (y - x) ^ Fintype.card B := by
  simp [expIdentity, measureReal_def, Set.pi_univ_Icc, Real.volume_Icc_pi_toReal fun _ => h]
end Cube

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : SubringGenEvalCanData dep)

abbrev cellInProof (β : WittCoordinatePolynomials.elimInr dep) : ℝ := (S.p : ℝ) ^ β.1.2

theorem oneBound_81 (β : WittCoordinatePolynomials.elimInr dep) : 1 ≤ cellInProof S β :=
  one_le_pow₀ (by exact_mod_cast S.hp.out.one_lt.le)

theorem cardLeOne : 100 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.ε + 100 * S.P.ε ≤ 1 := by
  linarith [S.ok.cardDepLe]

theorem cardNonneg : 0 ≤ Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.ε := by
  have := S.ok.ε_pos; positivity

theorem cardDepLe : S.P.ε ≤ 1 / 100 := by
  linarith [cardLeOne S, cardNonneg S]

theorem mulBoundInProof_65 : 100 * S.P.Δ ≤ S.P.N := by
  nlinarith [cardDepLe S, S.valuePos_7, S.ok.variableChangeEq]

theorem comapBound_5 {t d : WittCoordinatePolynomials.elimInr dep → ℕ} (h : d ∈ S.integralBound t) (β : WittCoordinatePolynomials.elimInr dep) :
    t β / cellInProof S β ≤ S.comapInProof d β ∧ S.comapInProof d β < t β / cellInProof S β + 1 := by
  obtain ⟨h₁, h₂⟩ := S.toCMemIntegralBound.1 h β
  refine ⟨h₁, h₂.trans_le ?_⟩
  rw [add_div]
  gcongr
  exact div_le_one_of_le₀ (oneBound_81 S β) (by positivity)

def elimInrDep_7 (a : ℝ) : Set (WittCoordinatePolynomials.elimInr dep → ℕ) := ⋃ t ∈ framePre (cellInProof S) a S.P.Δ, S.integralBound t

variable {S} {a : ℝ}

theorem aLeComap {d : WittCoordinatePolynomials.elimInr dep → ℕ} (h : d ∈ elimInrDep_7 S a)
    (β : WittCoordinatePolynomials.elimInr dep) :
    a ≤ S.comapInProof d β ∧ S.comapInProof d β < a + S.P.Δ + 1 := by
  obtain ⟨t, ht, hd⟩ := Set.mem_iUnion₂.1 h
  have := (framePreIffMul (oneBound_81 S)).1 ht β
  have := comapBound_5 S hd β
  constructor <;> linarith

theorem dMembership {d : WittCoordinatePolynomials.elimInr dep → ℕ}
    (h : ∀ β, a + 1 ≤ S.comapInProof d β ∧ S.comapInProof d β < a + S.P.Δ) :
    d ∈ elimInrDep_7 S a := by
  have own : d ∈ S.integralBound fun β => d β / S.p ^ S.ddImpl := fun _ => rfl
  refine Set.mem_iUnion₂.2 ⟨_, (framePreIffMul (oneBound_81 S)).2 fun β => ?_, own⟩
  have := comapBound_5 S own β
  have := h β
  constructor <;> linarith

theorem framePreIdentity_4 {Z : S.m.N.Sub Unit} (h : S.m.a.G.IsLocalRingIdealCondition Z) :
    rank (Z ⊓ S.m.a.G.intermediateFieldGt (elimInrDep_7 S a)) = ∑ t ∈ framePre (cellInProof S) a S.P.Δ, rank (Z ⊓ S.oneLeValuation t) :=
  h.sumIdentity_93 _ _ fun _ _ _ _ ne => Set.disjoint_left.2 fun _ h₁ h₂ =>
    ne <| funext fun β => (h₁ β).symm.trans (h₂ β)

theorem cellEqFIff {E : Set (subringInProof (WittCoordinatePolynomials.elimInr dep))} (hE : MeasurableSet E) :
    rank (S.X.C.cell E) = (existsCastSubmatrix (fIff dep) S.κ).real E := by
  rw [← S.X.law, ← S.X.C.hCellEqReal E hE, subCardEq]

theorem liftBound_13 : S.m.a.G.intermediateFieldGt (elimInrDep_7 S a) ≤
    S.m.lift (S.X.C.cell (S.P.subringInProof_124 (expIdentity _ (a - 2) (a + S.P.Δ + 3)))) := by
  refine S.m.a.G.coordLeWithZero fun d hd => (S.m.liftBound_2 d).trans <| S.m.mono <| S.X.C.cellBound ?_
    (S.P.measurableSetSubring_5 (measurableSetExpIdentity _ _)) <| LE.le.eventuallySubset fun ω hω =>
      ⟨hω.1.1, subIff_14.2 fun β => ?_⟩
  · simp only [Set.ofPred_forall]
    exact S.P.measurableSetSubring_2.inter <| .iInter fun β => measurableSet_le
      (((measurable_pi_apply β).comp S.P.measurableSubring).sub_const _).abs measurable_const
  · have := abs_le.1 (hω.2 β)
    have := aLeComap hd β
    constructor <;> linarith

theorem liftBound_11 : S.m.lift (S.X.C.cell (S.P.subringInProof_124 (expIdentity _ (a + 3) (a + S.P.Δ - 3)))) ≤
    S.m.a.G.intermediateFieldGt (elimInrDep_7 S a) := by
  refine (S.m.liftLeComap _ (S.P.measurableSetSubring_5 (measurableSetExpIdentity _ _))).trans <|
    S.m.a.G.sBoundSubLe fun d ⟨ω, hω, hd⟩ _ => dMembership fun β => ?_
  have := abs_le.1 (hd β)
  have := subIff_14.1 hω.1.2 β
  constructor <;> linarith

theorem subringInclusion_3 (ha : 2 * S.P.Δ ≤ a) (ha' : a + S.P.Δ ≤ 2 * S.P.N) :
    S.P.subringInProof_124 (expIdentity (WittCoordinatePolynomials.elimInr dep) (a + 3) (a + S.P.Δ - 3)) ⊆ S.P.subringPadicAlgCl := by
  refine fun ω hω => ⟨hω.1, fun β => ?_⟩
  have := hω.1 β
  have := subIff_14.1 hω.2 β
  simp only [IdealIndRenameBindData.y, morGt] at *
  constructor <;> linarith [S.factorialBoundValuePosLe, S.ok.hMulBound_2, S.valuePos_7]

theorem depLeLift {E : Set (subringInProof (WittCoordinatePolynomials.elimInr dep))} (hE : MeasurableSet E)
    (h : E ⊆ S.P.subringPadicAlgCl) :
    (existsCastSubmatrix (fIff dep) S.κ).real E ≤ rank (S.m.lift (S.X.C.cell E)) := by
  have := S.m.hLiftBound (S.X.C.cell E)
  rwa [MatrixMvPolynomialMatrixZeroLocus.M, MatrixMvPolynomialMatrixZeroLocus.submoduleMatrix_5, ← S.X.C.hCellIdentity _ _ hE S.P.measurableSetSubring,
    ← S.X.C.hCellIdentity _ _ hE (S.P.measurableSetSubring.diff S.P.measurableSetSubring_2),
    (Set.inter_eq_left.2 fun ω hω β => ⟨((h hω).1 β).1, ((h hω).2 β).1⟩ : E ∩ S.P.subringInProof_28 = E),
    (Set.eq_empty_of_forall_notMem fun ω hω => hω.2.2 (h hω.1) : E ∩ (S.P.subringInProof_28 \ S.P.subringPadicAlgCl) = ∅),
    S.X.C.cellEqBot, FiniteMassSubmoduleSystem.rank_bot, sub_zero,
    cellEqFIff hE] at this

theorem liftLeDep {E : Set (subringInProof (WittCoordinatePolynomials.elimInr dep))} (hE : MeasurableSet E) :
    rank (S.m.lift (S.X.C.cell E)) ≤
      (existsCastSubmatrix (fIff dep) S.κ).real E +
        S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittCoordinatePolynomials.elimInr dep)) := by
  linarith [S.m.logLePow (S.X.C.cell E), powLePowLeftSuccLeSuccLe (inf_le_left : S.X.C.cell E ⊓ S.X.M S.P ≤ _),
    valueNonneg_5 (S.X.C.cell E ⊓ S.X.submoduleMatrix_5 S.P), cellEqFIff (S := S) hE]

theorem cardBound_60 (ha : 2 * S.P.Δ ≤ a) (ha' : a + S.P.Δ ≤ 2 * S.P.N) :
    rank (S.m.a.G.intermediateFieldGt (elimInrDep_7 S a)) ≤
      (1 + (13 * Fintype.card (WittCoordinatePolynomials.elimInr dep) + 1) * S.P.ε) *
        (S.P.r * S.P.Δ ^ Fintype.card (WittCoordinatePolynomials.elimInr dep)) := by
  have := S.factorialBoundValuePosLe
  have := S.ok.ε_pos
  have hb := cardLeOne S
  have := cardNonneg S
  have X : 0 ≤ S.P.r * S.P.Δ ^ Fintype.card (WittCoordinatePolynomials.elimInr dep) :=
    mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)
  have flat := (abs_le.1 (S.ok.hMulBound_18 (expIdentity _ (a - 2) (a + S.P.Δ + 3)) (measurableSetExpIdentity _ _)
    fun x hx β => by obtain ⟨h₁, h₂⟩ := subIff_14.1 hx β; constructor <;> linarith [mulBoundInProof_65 S])).2
  rw [volumeEqCard_2 (by linarith), show a + S.P.Δ + 3 - (a - 2) = S.P.Δ + 5 by ring] at flat
  have side := powBoundInProof_126 (Δ := S.P.Δ) (s := 5) (n := Fintype.card (WittCoordinatePolynomials.elimInr dep))
    (by linarith) (by norm_num) S.ok.ε_pos.le (by linarith [S.ok.factorialBound]) (by linarith)
  have len := (powLePowLeftSuccLeSuccLe (liftBound_13 (a := a))).trans
    (liftLeDep (S.P.measurableSetSubring_5 (measurableSetExpIdentity _ _)))
  have key : (1 + 10 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.ε) *
      (1 + 2 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.ε) + S.P.ε ^ 2 ≤
      1 + (13 * Fintype.card (WittCoordinatePolynomials.elimInr dep) + 1) * S.P.ε := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left side (by nlinarith [S.ok.r_pos] :
    0 ≤ S.P.r * (1 + 10 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.ε)),
    mul_le_mul_of_nonneg_right key X]

theorem cardBound_67 (ha : 2 * S.P.Δ ≤ a) (ha' : a + S.P.Δ ≤ 2 * S.P.N) :
    (1 - (13 * Fintype.card (WittCoordinatePolynomials.elimInr dep) + 1) * S.P.ε) *
        (S.P.r * S.P.Δ ^ Fintype.card (WittCoordinatePolynomials.elimInr dep)) ≤
      rank (S.m.a.G.intermediateFieldGt (elimInrDep_7 S a)) := by
  have := S.factorialBoundValuePosLe
  have := S.ok.ε_pos
  have hb := cardLeOne S
  have := cardNonneg S
  have X : 0 ≤ S.P.r * S.P.Δ ^ Fintype.card (WittCoordinatePolynomials.elimInr dep) :=
    mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)
  have flat := (abs_le.1 (S.ok.hMulBound_18 (expIdentity _ (a + 3) (a + S.P.Δ - 3)) (measurableSetExpIdentity _ _)
    fun x hx β => by obtain ⟨h₁, h₂⟩ := subIff_14.1 hx β; constructor <;> linarith [mulBoundInProof_65 S])).1
  rw [volumeEqCard_2 (by linarith), show a + S.P.Δ - 3 - (a + 3) = S.P.Δ - 6 by ring] at flat
  have side := powBoundInProof_143 (Δ := S.P.Δ) (s := 6) (ε := S.P.ε)
    (Fintype.card (WittCoordinatePolynomials.elimInr dep)) (by linarith) (by linarith)
    (by linarith [S.ok.factorialBound])
  have len := (depLeLift (S.P.measurableSetSubring_5 (measurableSetExpIdentity _ _))
    (subringInclusion_3 ha ha')).trans (powLePowLeftSuccLeSuccLe (liftBound_11 (a := a)))
  have key : 1 - (13 * Fintype.card (WittCoordinatePolynomials.elimInr dep) + 1) * S.P.ε ≤
      (1 - 10 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.ε) *
        (1 - Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.ε) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left side (by nlinarith [S.ok.r_pos] :
    0 ≤ S.P.r * (1 - 10 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.ε)),
    mul_le_mul_of_nonneg_right key X]

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.RPosPiUnivIccTheory
