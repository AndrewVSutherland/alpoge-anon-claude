module

public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.MatrixLeStep

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction L2Filtration RealValuedLattice

variable {L : Type*} [CompleteRankLattice L]

structure BotAbsLeIioInsertData (R : ℝ) (g : L → ℝ) : Prop where
  bot : g ⊥ = 0
  abs_le : ∀ {V W}, V ≤ W → |g W - g V| ≤ R * (val W - val V)

theorem StepCondition.botValBotGt {z : L2Filtration L} {R : ℝ} (hz : StepCondition z R) (hR : 0 ≤ R) :
    BotAbsLeIioInsertData R fun V => conePairing z (ofLatticeElement V) where
  bot := by rw [botEqZero, matrixEqZero]
  abs_le := fun {V W} hVW => by
    have hi := intervalIntegrableGtStep z
    have key : ∀ a, 0 ≤ val (z.step a ⊓ W) - val (z.step a ⊓ V) ∧
        val (z.step a ⊓ W) - val (z.step a ⊓ V) ≤ val W - val V := fun a => by
      have e := RealValuedLattice.val_sup_add_val_inf (z.step a ⊓ W) V
      rw [inf_assoc, inf_eq_right.2 hVW] at e
      have := RealValuedLattice.strictMonotoneLe (sup_le inf_le_right hVW : z.step a ⊓ W ⊔ V ≤ W)
      exact ⟨sub_nonneg.2 (RealValuedLattice.strictMonotoneLe (inf_le_inf_left _ hVW)), by linarith⟩
    have hCardLeR : -R ≤ R := by linarith
    have h₁ := intervalIntegral.integral_nonneg (μ := volume) hCardLeR fun a _ => (key a).1
    have h₂ := intervalIntegral.integral_mono_on (μ := volume) hCardLeR ((hi W _ _).sub (hi V _ _))
      intervalIntegrable_const fun a _ => (key a).2
    rw [intervalIntegral.integral_sub (hi W _ _) (hi V _ _)] at h₁ h₂
    rw [intervalIntegral.integral_const, smul_eq_mul] at h₂
    rw [hz.matrixEqRange_2 hR, hz.matrixEqRange_2 hR, abs_le]
    constructor <;> nlinarith

namespace BotAbsLeIioInsertData
variable {R : ℝ} {g : L → ℝ}

theorem subLeMul (hg : BotAbsLeIioInsertData R g) (V W : L) : |g V - g W| ≤ R * rankDistance V W := by
  have h₁ := _root_.abs_le.1 (hg.abs_le (inf_le_left : V ⊓ W ≤ V))
  have h₂ := _root_.abs_le.1 (hg.abs_le (inf_le_right : V ⊓ W ≤ W))
  rw [RealValuedLattice.rankDistance, _root_.abs_le, show val (V ⊔ W) = val V + val W - val (V ⊓ W) by
    linarith [RealValuedLattice.val_sup_add_val_inf V W]]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

private def polynomialMvPolynomial_2 (R : ℝ) (g : L → ℝ) (V S : L) : ℝ := 2 * R * val (V ⊓ S) - R * val S - g S

private theorem infEqRightRootLe (hg : BotAbsLeIioInsertData R g) {V S T : L} (hST : S ≤ T) (hT : T ≤ V) :
    polynomialMvPolynomial_2 R g V S ≤ polynomialMvPolynomial_2 R g V T := by
  have := (_root_.abs_le.1 (hg.abs_le hST)).2
  simp only [polynomialMvPolynomial_2, inf_eq_right.2 hT, inf_eq_right.2 (hST.trans hT)]
  linarith

private theorem infEqLeftRootLe (hg : BotAbsLeIioInsertData R g) {V S T : L} (hST : S ≤ T) (hS : V ≤ S) :
    polynomialMvPolynomial_2 R g V T ≤ polynomialMvPolynomial_2 R g V S := by
  have := (_root_.abs_le.1 (hg.abs_le hST)).1
  simp only [polynomialMvPolynomial_2, inf_eq_left.2 hS, inf_eq_left.2 (hS.trans hST)]
  linarith

private theorem botEqZero_4 (hg : BotAbsLeIioInsertData R g) (V : L) : polynomialMvPolynomial_2 R g V ⊥ = 0 := by
  simp [polynomialMvPolynomial_2, hg.bot, CompleteRankLattice.val_bot]

private theorem sumGe (hg : BotAbsLeIioInsertData R g) (n : ℕ) : ∀ (S : Fin n → L), Antitone S →
    ∀ (w : Fin n → ℝ≥0) (c : ℝ≥0),
    ∃ V, V ≤ ⨆ i, S i ∧ c * polynomialMvPolynomial_2 R g V ⊤ ≤ ∑ i, w i * polynomialMvPolynomial_2 R g V (S i) := by
  induction n with
  | zero =>
    refine fun S _ w c => ⟨⊥, bot_le, ?_⟩
    simpa using mul_nonpos_of_nonneg_of_nonpos c.coe_nonneg
      ((infEqLeftRootLe hg (le_top : (⊥ : L) ≤ ⊤) le_rfl).trans (botEqZero_4 hg ⊥).le)
  | succ n ih =>
    intro S hS w c
    have pos : ∀ {V} i, S i ≤ V → 0 ≤ polynomialMvPolynomial_2 R g V (S i) := fun i h =>
      (botEqZero_4 hg _).ge.trans (infEqRightRootLe hg bot_le h)
    by_cases hc : c ≤ w 0
    · refine ⟨S 0, le_iSup S 0, ?_⟩
      rw [Fin.sum_univ_succ]
      have h₁ := mul_le_mul_of_nonneg_left (infEqLeftRootLe hg (le_top : S 0 ≤ ⊤) le_rfl) c.coe_nonneg
      have h₂ := mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 hc) (pos 0 le_rfl)
      have h₃ := Finset.sum_nonneg fun (i : Fin n) (_ : i ∈ Finset.univ) =>
        mul_nonneg (w i.succ).coe_nonneg (pos i.succ (hS (Fin.zero_le _)))
      linarith
    · obtain ⟨V, hV, h⟩ := ih (fun i => S i.succ) (hS.comp_monotone Fin.strictMono_succ.monotone)
        (fun i => w i.succ) (c - w 0)
      have hV0 : V ≤ S 0 := hV.trans (iSup_le fun i => hS (Fin.zero_le _))
      refine ⟨V, hV0.trans (le_iSup S 0), ?_⟩
      rw [Fin.sum_univ_succ]
      rw [NNReal.coe_sub (not_le.1 hc).le] at h
      nlinarith [mul_le_mul_of_nonneg_left (infEqLeftRootLe hg (le_top : S 0 ≤ ⊤) hV0) (w 0).coe_nonneg]

theorem bound (hg : BotAbsLeIioInsertData R g) (hR : 0 ≤ R) (hm : totalRank L = 1) {n : ℕ} {S : Fin n → L}
    (hS : Antitone S) (w : Fin n → ℝ≥0) (c : ℝ≥0) (x : L2Filtration L)
    (hx : ∀ z, conePairing z x = ∑ i, w i * conePairing z (ofLatticeElement (S i)) - c * z.firstMoment) :
    ∑ i, w i * g (S i) - c * g ⊤ ≤ 3 * R * radius x := by
  obtain ⟨V, -, hV⟩ := sumGe hg n S hS w c
  have e : ∑ i, (w i : ℝ) * polynomialMvPolynomial_2 R g V (S i) = 2 * R * ∑ i, (w i : ℝ) * val (V ⊓ S i) -
      R * ∑ i, (w i : ℝ) * val (S i) - ∑ i, (w i : ℝ) * g (S i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [polynomialMvPolynomial_2]; ring
  have cs : ∀ T : L, |conePairing (ofLatticeElement T) x| ≤ radius x := fun T => by
    have := powIdentity_5 T ▸ (CompleteRankLattice.leTopOrdNonnegLe T).trans hm.le
    exact (matrixLeMul _ _).trans
      (mul_le_of_le_one_left (valueNonneg x) (by nlinarith [valueNonneg (ofLatticeElement T)]))
  have hV' := hx (ofLatticeElement V)
  have hT := hx (ofLatticeElement ⊤)
  simp only [matrixIdentity_29, matrixIdentityEq, top_inf_eq] at hV' hT
  rw [e] at hV
  simp only [polynomialMvPolynomial_2, inf_top_eq] at hV
  nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (conePairing (ofLatticeElement V) x) |>.trans (cs V)) hR,
    mul_le_mul_of_nonneg_left (neg_le_abs (conePairing (ofLatticeElement ⊤) x) |>.trans (cs ⊤)) hR]

theorem eqTopIffLeIInf_2 (hg : BotAbsLeIioInsertData R g) {h : L2Filtration L} (htop : g ⊤ ≤ conePairing (ofLatticeElement ⊤) h)
    (hstepImpl : ∀ a, conePairing (ofLatticeElement (h.step a)) h ≤ g (h.step a)) : StepCondition h R := by
  refine ⟨?_, fun a ha => CompleteRankLattice.aEqBot ?_⟩
  · rw [h.left (-R), eq_top_iff]
    refine le_iInf₂ fun b (hb : b < -R) => (CompleteRankLattice.aEqTop ?_).ge
    have h₁ := matrixLeStep h b
    have h₂ := (_root_.abs_le.1 (hg.abs_le (le_top : h.step b ≤ ⊤))).1
    rw [show val (⊤ : L) = totalRank L from rfl] at h₂
    nlinarith [hstepImpl b]
  · have h₁ := (_root_.abs_le.1 (hg.abs_le (bot_le : ⊥ ≤ h.step a))).2
    rw [hg.bot, CompleteRankLattice.val_bot] at h₁
    nlinarith [stepLeMatrix h a, hstepImpl a, CompleteRankLattice.padicValRatNonneg (h.step a)]

end BotAbsLeIioInsertData

end ArithmeticProofFramework.ResidueGeometry
