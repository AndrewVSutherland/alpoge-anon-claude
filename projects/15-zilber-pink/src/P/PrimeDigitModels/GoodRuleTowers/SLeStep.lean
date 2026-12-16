module

public import P.PrimeDigitModels.GoodRuleTowers.GoodRuleTower
import P.PrimeDigitModels.GoodRuleTowers.FinsuppEqAdd
import P.PrimeDigitModels.GoodRuleTowers.ToFunInvFun
import P.PrimeDigitModels.GoodRuleTowers.LiftEqLab
import P.PrimeDigitModels.GoodRuleTowers.MatrixConditionEqLab
import P.PrimeDigitModels.GoodRuleTowers.EqvZMod
import P.PrimeDigitModels.GoodRuleTowers.PrimeIcoLinearIndependentIndicator
import all P.GaloisReductionEstimates.RationalBoxSums.IsGoodRule

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.PrimePowerModules.AddEquivToEquivTheory
open _root_.ArithmeticProofFramework
open RadialMetricAction ResidueGeometry
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W} {η l η' l' : ℝ} {j : ℕ}
  [W.IsDense] {G G' : PrimePowerFiltrationRule W j} {O : LiftingModel D η l G} {O' : LiftingModel D η' l' G'}

private theorem liftGt_4 (O : LiftingModel D η l G) (h : ResidueGeometry.IsAdmissibleWindow p η l)
    (hG : IsGoodRule D η l j G) (c : ℝ≥0) :
    O.Lift c (Set.univ.indicator fun _ => c) fun E => c • lowDigitExtension G E := by
  simpa [Pi.smul_def] using (O.liftInProof_5 h hG).smul h hG c

private theorem memLowLe (h' : ResidueGeometry.IsAdmissibleWindow p η' l') (sub : window η' l' ⊆ window η l) {μ : ℝ}
    (hμ : 1 ≤ μ) : windowTent η' l' μ ≤ (hiEndNNReal η' l' • windowIndicator η l) μ := by
  by_cases hA : μ ∈ window η l
  · simp only [Pi.smul_apply, windowIndicator, Set.indicator_of_mem hA, Pi.one_apply, smul_eq_mul, mul_one]
    exact Real.toNNReal_le_toNNReal ((min_le_left _ _).trans (by linarith))
  · simp [nonpos_iff_eq_zero.1 (not_lt.1 fun e => hA (sub ((h'.memLowLe μ).2.1 e)))]

omit [Fact p.Prime] in
private theorem toNNRealBound_6 (h : ResidueGeometry.IsAdmissibleWindow p η l) : l.toNNReal ≤ hiEndNNReal η l :=
  Real.toNNReal_le_toNNReal (by rw [hiEnd]; nlinarith [h.eta_pos, h.expLeY])

variable (h : ResidueGeometry.IsAdmissibleWindow p η l) (h' : ResidueGeometry.IsAdmissibleWindow p η' l') (hG : IsGoodRule D η l j G)
  (hG' : IsGoodRule D η' l' j G') (le : Le G' G)
include h h' hG hG' le

private theorem exists_liftImpl (O : LiftingModel D η l G) {q' : PrimePowerFiltrationRule W (j + 1)}
    (hq' : O'.Lift (hiEndNNReal η' l') (windowTent η' l') q') : ∃ q, O.Lift (hiEndNNReal η' l') (windowTent η' l') q ∧ Le q' q := by
  set c := l'.toNNReal
  have hx := liftGt_4 O h hG c
  have hx' := liftGt_4 O' h' hG' c
  have y := (O.liftGtAdd h hG c).isCenteredEquivariant
  have y' := (O'.liftGtAdd h' hG' c).isCenteredEquivariant
  have r := (O.liftGtAdd h hG (hiEndNNReal η' l')).isCenteredEquivariant
  have r' := (O'.liftGtAdd h' hG' (hiEndNNReal η' l')).isCenteredEquivariant
  obtain ⟨q, hq, ratFunc_6⟩ := liftEqLab_2 O h hG h' .univ (Set.subset_univ _) hx
  refine ⟨q, hq, indAllHx hq'.isCenteredEquivariant r' hq.isCenteredEquivariant.eqv r (traceEqZero_2
    (fun v => eqvInProof_14 hx'.isCenteredEquivariant.eqv y'.eqv v) (fun v => eqvInProof_14 hx.isCenteredEquivariant.eqv y.eqv v)
    (fun E E' hE => ?_) (fun E => matrixCondition_17 hq'.isCenteredEquivariant r' _) (fun E => matrixCondition_17 hq.isCenteredEquivariant r _)
    (fun E => PrimeCharPCondition_3.matrixConditionEqLab h' hG' hq' .univ (Set.subset_univ _) hx'
      (E₁ := fun ω => (E ω).1))
    (fun E => ratFunc_6 (fun ω => (E ω).1) (fun ω => (E ω).2)) fun v => starIdentityHx hx'.isCenteredEquivariant y' hx.isCenteredEquivariant.eqv
      y.eqv ((addGtSubmodule hG'.isCenteredEquivariant.eqv (hG'.succHG h') hG.isCenteredEquivariant.eqv le).smul c)
      ((PrimeCharPCondition_3.xLePow_3 j.le_succ le).smul c) v)⟩
  exact hx'.labIdentity h' hG' (E₁ := fun ω => (E ω).1) hE.computableGt _ hE.pEqZero _
    (fun v _ => (eqvInProof_14 hx.isCenteredEquivariant.eqv y.eqv v).aevalEqU hE.snd) _

theorem sLeStep (sub : window η' l' ⊆ window η l) {G₁ hScIdentity q q' : PrimePowerFiltrationRule W (j + 1)}
    (hG₁ : IsGoodRule D η l (j + 1) G₁) (step : IsGoodStep D η l G G₁ q) (stepIdentity_8 : IsGoodStep D η' l' G' hScIdentity q') :
    Le hScIdentity G₁ := by
  obtain ⟨O, hStepInProof_2, -, -⟩ := step
  obtain ⟨O', -, hq', hLamBound_4⟩ := stepIdentity_8
  set c := l'.toNNReal
  have hl : 0 < l' := by linarith [h'.expLeY]
  obtain ⟨q₂, hq₂, le₂⟩ := exists_liftImpl h h' hG hG' le O hq'
  have top := hStepInProof_2.smul h hG (hiEndNNReal η' l')
  have below : Le q' fun E => hiEndNNReal η' l' • G₁ E := le₂.trans hq'.isCenteredEquivariant.eqv hq₂.isCenteredEquivariant top.isCenteredEquivariant.eqv
    (hq₂.mono h hG top (mul_one _).ge fun μ hμ => memLowLe h' sub hμ.1)
  set ρ : ℕ → ℝ≥0 := fun n => ((n : ℝ≥0) + 1) ^ 2
  have one_le : ∀ n, 1 ≤ ρ n := fun n => one_le_pow₀ le_add_self
  have powNeZero : ∀ n, Le (shiftProj W c fun E => ρ n • q' E) fun E => c • G₁ E := fun n => by
    have hy := eqvSmulGt hG₁.isCenteredEquivariant (ρ n * hiEndNNReal η' l')
    have hc : c ≤ ρ n * hiEndNNReal η' l' := (toNNRealBound_6 h').trans (le_mul_of_one_le_left' (one_le n))
    have eq := fun E (hE : IsUniformLocal E) => hG₁.indZModGt h hc hE
    refine xInProof (indAllInProof_2 (eqvSmulGt hq'.isCenteredEquivariant _) hy c
      (O'.liftGt h' hG' hq' (one_le n)).isCenteredEquivariant
      ⟨eqvInProof_6 hy.eqv c, fun E hE => (eq E hE).symm ▸ (eqvSmulGt hG₁.isCenteredEquivariant c).isCentered E hE⟩ ?_) eq
    simpa only [smul_smul] using below.smul (ρ n)
  refine invSmulSmulSmul (Real.toNNReal_pos.2 hl).ne' (limBound powNeZero fun L hL => ?_)
  refine tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (g := fun n : ℕ => l' * (1 / ((n : ℝ) + 1))) (fun _ => dist_nonneg) (fun n => ?_)
      (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul l'))
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1
    ((hLamBound_4 _ (one_le n) L hL).trans_eq ?_)
  push_cast [ρ]
  field_simp

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.PrimePowerModules.AddEquivToEquivTheory
