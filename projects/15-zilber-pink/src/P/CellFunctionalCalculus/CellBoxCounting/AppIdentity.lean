module

public import P.CellFunctionalCalculus.CellBoxCounting.Kernel
import P.CellFunctionalCalculus.CellBoxCounting.ElimInrDep
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubBound

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
open FiniteMassSubmoduleSystem SubmoduleSystem

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem SubringGenEvalCanData.expLeRange (S : SubringGenEvalCanData dep) (t : WittCoordinatePolynomials.elimInr dep → ℕ) {a : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep}
    (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.submoduleInProof_35) :
    rank (S.oneLeValuation t) - rank (S.oneLeValuation t ⊓ S.cardEqLinearMap) ≤ rank (S.oneLeValuation (t + a)) := by
  have e := subIdentity_6 (S.h.μ (MvPolynomial.monomial a 1)) (S.oneLeValuation t)
  have h₁ := powLePowLeftSuccLeSuccLe ((S.mvPolynomialMonomial_2 a).oneLeValuation t)
  have h₂ := powLePowLeftSuccLeSuccLe (inf_le_inf_left (S.oneLeValuation t) (S.subBound_14 h))
  linarith

namespace RPosPiUnivIccTheory
variable (S : SubringGenEvalCanData dep)

private theorem subBound_42 {t t' : WittCoordinatePolynomials.elimInr dep → ℕ}
    (ht : t ∈ framePre (cellInProof S) (2 * S.P.Δ) S.P.Δ)
    (ht' : t' ∈ framePre (cellInProof S) (3 * S.P.Δ) S.P.Δ) :
    rank (S.oneLeValuation t) - rank (S.oneLeValuation t ⊓ S.cardEqLinearMap) ≤ rank (S.oneLeValuation t') := by
  have hq β : (0 : ℝ) < cellInProof S β := one_pos.trans_le (oneBound_81 S β)
  simp only [framePreIffMul (oneBound_81 S), div_lt_iff₀ (hq _), le_div_iff₀ (hq _)] at ht ht'
  have hN : 4 * S.P.Δ ≤ S.submoduleInProof_35 := by
    linarith [mulBoundInProof_65 S, S.factorialBoundValuePosLe, show S.P.N ≤ S.submoduleInProof_35 from Nat.le_ceil _]
  have hle β : t β ≤ t' β := by
    exact_mod_cast (by linarith [(ht β).2, (ht' β).1] : (t β : ℝ) ≤ t' β)
  convert S.expLeRange t (a := Finsupp.equivFunOnFinite.symm (t' - t)) fun β => ?_ using 3
  · funext β; simp [Nat.add_sub_cancel' (hle β)]
  simp only [Finsupp.coe_equivFunOnFinite_symm, Pi.sub_apply]
  refine (Nat.sub_le _ _).trans ((Nat.cast_le (α := ℝ)).1 ?_)
  push_cast
  nlinarith [(ht' β).2, hq β]

private theorem framePreIdentity_11 (a : ℝ) :
    ∑ t ∈ framePre (cellInProof S) a S.P.Δ, rank (S.oneLeValuation t) = rank (S.m.a.G.intermediateFieldGt (elimInrDep_7 S a)) := by
  simpa only [top_inf_eq] using (framePreIdentity_4 (S := S) (a := a) (Z := ⊤) fun _ => le_top).symm

private theorem framePreLeCard : ∑ t ∈ framePre (cellInProof S) (2 * S.P.Δ) S.P.Δ, rank (S.oneLeValuation t ⊓ S.cardEqLinearMap) ≤
    5 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.ε ^ 2 *
      (S.P.r * S.P.Δ ^ Fintype.card (WittCoordinatePolynomials.elimInr dep)) := by
  simp only [inf_comm (S.oneLeValuation _)]
  rw [← framePreIdentity_4 S.subInProof_79]
  refine le_trans (powLePowLeftSuccLeSuccLe (inf_le_inf_left _ (S.m.a.G.sBoundSubLe fun d hd _ => ?_))) S.kernel
  intro β
  linarith [(aLeComap hd β).2, mulBoundInProof_65 S, S.factorialBoundValuePosLe, show S.P.N ≤ S.submoduleInProof_35 from Nat.le_ceil _]

private theorem finrankLeNcard {a : ℝ} (ha : 0 ≤ a) : (framePre (cellInProof S) a S.P.Δ).card ≤
    (1 + 2 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.ε) *
      S.P.Δ ^ Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.elimInrDep_6 := by
  refine (insertLeSubfield (oneBound_81 S) ha (by linarith [S.factorialBoundValuePosLe])).trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right (powBoundInProof_126 (by linarith [S.factorialBoundValuePosLe]) zero_le_one
    S.ok.ε_pos.le (by linarith [S.ok.factorialBound])
    (by linarith [cardLeOne S, cardNonneg S, S.ok.ε_pos])) S.valuePos_41.le

private theorem cardLeFramePre_2 {a : ℝ} (ha : 0 ≤ a) :
    (1 - Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.ε) *
      S.P.Δ ^ Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.elimInrDep_6 ≤
      (framePre (cellInProof S) a S.P.Δ).card := by
  refine le_trans ?_ (cardLeFramePre (oneBound_81 S) ha (by linarith [S.factorialBoundValuePosLe]))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (powBoundInProof_143 _ (by linarith [S.factorialBoundValuePosLe]) (by linarith [cardDepLe S])
    (by linarith [S.ok.factorialBound])) S.valuePos_41.le

private theorem subLeMul_8 {η : ℝ}
    (hη : η = (13 * Fintype.card (WittCoordinatePolynomials.elimInr dep) + 1) * S.P.ε) :
    ∃ t ∈ framePre (cellInProof S) (2 * S.P.Δ) S.P.Δ,
      |rank (S.oneLeValuation t) - S.P.r / S.elimInrDep_6| ≤ 5 * η * (S.P.r / S.elimInrDep_6) ∧
      rank (S.oneLeValuation t ⊓ S.cardEqLinearMap) ≤ 5 * η * (S.P.r / S.elimInrDep_6) := by
  have hΔ : 0 < S.P.Δ := by linarith [S.factorialBoundValuePosLe]
  have hV := mul_pos (pow_pos hΔ (Fintype.card (WittCoordinatePolynomials.elimInr dep))) S.valuePos_41
  have hVr : S.P.Δ ^ Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.elimInrDep_6 * (S.P.r / S.elimInrDep_6) =
      S.P.r * S.P.Δ ^ Fintype.card (WittCoordinatePolynomials.elimInr dep) := by field_simp [S.valuePos_41.ne']
  have := cardLeOne S
  have := cardNonneg S
  have hε := S.ok.ε_pos
  subst hη
  refine jLeFinrank hV (div_pos S.ok.r_pos S.valuePos_41) (by positivity) (by linarith) hε
    (by linarith) (fun _ => valueNonneg_5 _) (Finset.card_pos.1 ?_) ((finrankLeNcard S (by linarith)).trans ?_)
    ((cardLeFramePre_2 S (by linarith)).trans' ?_) ?_ ?_ ?_ fun _ ht _ ht' => subBound_42 S ht ht'
  · exact_mod_cast (mul_pos (mul_pos (by linarith) (pow_pos hΔ _)) S.valuePos_41).trans_le
      (cardLeFramePre_2 S (a := 2 * S.P.Δ) (by linarith))
  all_goals try rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) hV.le
  all_goals rw [hVr]
  · rw [framePreIdentity_11]; exact cardBound_67 le_rfl (by linarith [mulBoundInProof_65 S])
  · rw [framePreIdentity_11]; exact cardBound_60 (by linarith) (by linarith [mulBoundInProof_65 S])
  · exact (framePreLeCard S).trans (mul_le_mul_of_nonneg_right (by nlinarith)
      (mul_pos S.ok.r_pos (pow_pos hΔ _)).le)
end RPosPiUnivIccTheory

theorem appIdentity_2 (dep : ι → ℕ) : DepCondition_6 dep fun S C => ∃ t, S.GeneralPositionImpl t C := by
  refine ⟨5 * (13 * Fintype.card (WittCoordinatePolynomials.elimInr dep) + 1), 1, by positivity, one_pos,
    fun S _ => ?_⟩
  obtain ⟨t, ht, hm, hk⟩ := RPosPiUnivIccTheory.subLeMul_8 S rfl
  rw [RPosPiUnivIccTheory.framePreIffMul (RPosPiUnivIccTheory.oneBound_81 S)] at ht
  have hP := S.valuePos_41
  rw [← mul_div_assoc, le_div_iff₀ hP] at hm hk
  refine ⟨t, fun β => (ht β).1, fun β => by linarith [(ht β).2], ?_, by linarith⟩
  rw [show S.elimInrDep_6 * rank (S.oneLeValuation t) - S.P.r = (rank (S.oneLeValuation t) - S.P.r / S.elimInrDep_6) * S.elimInrDep_6 by
    field_simp [hP.ne'], abs_mul, abs_of_pos hP]
  linarith

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
