module
public import P.EffectiveFaltingsCosets.FiniteRankCosets.AddSubgroupOfSub
public import P.EffectiveFaltingsCosets.FiniteRankCosets.Subring

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial

namespace SubringGeneratesReducedActionData
variable {S : UltrafilterTendstoTendstoCharZero} {O : ValuationSubring S.E}

theorem pEqQ_7 {p : S.G.Point S.E} {x y : Fin (S.r + 1) → S.E} {o : Fin (S.r + 1)} (hx : p.SrcCompatAevalIffTgtData x)
    (hy : p.SrcCompatAevalIffTgtData y) (hxo : x o = 1) (hyo : y o = 1) : x = y := by
  obtain ⟨u, -, rfl⟩ := hx.existsAlgebraMapRange hy
  have hu : u = 1 := by simpa [hxo] using hyo
  simp [hu]

theorem oMembership_25 {e z : Fin (S.r + 1) → S.E} {γ : O.ValueGroup} (he : ∀ l, e l ∈ O) (hγ : γ < 1)
    (hz : ∀ l, O.valuation (z l - e l) ≤ γ) (l : Fin (S.r + 1)) : z l ∈ O := by
  rw [← O.valuation_le_one_iff, show z l = (z l - e l) + e l by ring]
  exact Valuation.map_add_le _ ((hz l).trans hγ.le) ((O.valuation_le_one_iff _).2 (he l))

def aevalElim_14 (j : Fin S.G.n) (o : Fin (S.r + 1)) (a w : Fin (S.r + 1) → S.E) : Fin (S.r + 1) → S.E :=
  fun l => aeval (Sum.elim a w) (S.G.law j l) / aeval (Sum.elim a w) (S.G.law j o)

theorem aevalElimEqOne {p q : S.G.Point S.E} {a w : Fin (S.r + 1) → S.E} (hp : p.SrcCompatAevalIffTgtData a) (hq : q.SrcCompatAevalIffTgtData w)
    {j : Fin S.G.n} {o : Fin (S.r + 1)} (h : aeval (Sum.elim a w) (S.G.law j o) ≠ 0) :
    (p - q).SrcCompatAevalIffTgtData (aevalElim_14 j o a w) ∧ aevalElim_14 j o a w o = 1 := by
  refine ⟨?_, by simp [aevalElim_14, h]⟩
  have hs := (S.G.sound _ p q a w hp hq j o h).smul (inv_ne_zero h)
  have he : aevalElim_14 j o a w = (aeval (Sum.elim a w) (S.G.law j o))⁻¹ • fun l => aeval (Sum.elim a w) (S.G.law j l) := by
    funext l
    simp [aevalElim_14, div_eq_mul_inv, mul_comm]
  rw [he]
  exact hs

theorem aevalElimEqValuation (hO : S.MvPolynomialSubtypeCondition O) {j : Fin S.G.n} {o : Fin (S.r + 1)} {γ γ' : O.ValueGroup} (hγ : γ < 1)
    (hγ' : γ' < 1) {x x₀ y y₀ : Fin (S.r + 1) → S.E} (hx : ∀ l, x l ∈ O) (hx₀ : ∀ l, x₀ l ∈ O)
    (hy : ∀ l, y l ∈ O) (hy₀ : ∀ l, y₀ l ∈ O) (hxx : ∀ l, O.valuation (x l - x₀ l) ≤ γ)
    (hyyImpl : ∀ l, O.valuation (y l - y₀ l) ≤ γ')
    (hc : O.valuation (aeval (Sum.elim x₀ y₀) (S.G.law j o)) = 1) :
    (∀ l, (aevalElim_14 j o x y l, aevalElim_14 j o x y₀ l, aevalElim_14 j o x₀ y l, aevalElim_14 j o x₀ y₀ l) ∈
      subringInProof_261 O γ γ') ∧ O.valuation (aeval (Sum.elim x y) (S.G.law j o)) = 1 ∧
      O.valuation (aeval (Sum.elim x y₀) (S.G.law j o)) = 1 ∧
      O.valuation (aeval (Sum.elim x₀ y) (S.G.law j o)) = 1 := by
  have hB := aevalMemSubring_4 (S.G.law j o) (hO.1 j o) hx hx₀ hy hy₀ hxx hyyImpl
  refine ⟨fun l => ?_, valuationIdentity_65 hγ hγ' hB hc⟩
  have hA := aevalMemSubring_4 (S.G.law j l) (hO.1 j l) hx hx₀ hy hy₀ hxx hyyImpl
  convert Subring.mul_mem _ hA (subringMembership_42 hγ hγ' hB hc) using 1
  simp [aevalElim_14, div_eq_mul_inv]

theorem addEqValuation (hO : S.MvPolynomialSubtypeCondition O) {o : Fin (S.r + 1)} {e : Fin (S.r + 1) → S.E} (he : S.ω.AevalCondition o e)
    (h0 : (0 : S.G.Point S.E).SrcCompatAevalIffTgtData e) (hOMembership_5 : ∀ l, e l ∈ O) {p q : S.G.Point S.E} {x y : Fin (S.r + 1) → S.E}
    {γ γ' : O.ValueGroup} (hp : p.SrcCompatAevalIffTgtData x) (hq : q.SrcCompatAevalIffTgtData y) (hxo : x o = 1) (hyo : y o = 1) (hγ : γ < 1)
    (hγ' : γ' < 1) (hxe : ∀ l, O.valuation (x l - e l) ≤ γ) (hyeImpl : ∀ l, O.valuation (y l - e l) ≤ γ') :
    ∃ z, (p + q).SrcCompatAevalIffTgtData z ∧ z o = 1 ∧ ∀ l, O.valuation (z l - x l - y l + e l) ≤ γ * γ' := by
  have hprim : S.FamIsAlgebraicCondition O e := ⟨hOMembership_5, o, he.1, by rw [he.2.1, map_one]⟩
  obtain ⟨j, hj⟩ := hO.2.2 0 0 e e h0 h0 hprim hprim
  have hc : O.valuation (aeval (Sum.elim e e) (S.G.law j o)) = 1 := by
    have h00Impl := ValuationSubringAddSubgroupCondition.subGtAeval h0 h0 hj
    rw [sub_zero] at h00Impl
    obtain ⟨u, -, maxInProof_112⟩ := h0.existsAlgebraMapRange h00Impl
    have hcoImpl : aeval (Sum.elim e e) (S.G.law j o) = u := by
      simpa [he.2.1] using congrFun maxInProof_112 o
    obtain ⟨hFormallyUnramified, o₁, -, ho₁⟩ := hj
    have hValuationIdentity_56 : O.valuation (aeval (Sum.elim e e) (S.G.law j o₁)) = 1 := ho₁
    have h1 : aeval (Sum.elim e e) (S.G.law j o₁) = u * e o₁ := by
      simpa using congrFun maxInProof_112 o₁
    refine le_antisymm ((O.valuation_le_one_iff _).2 (hFormallyUnramified o)) ?_
    rw [hcoImpl]
    calc (1 : O.ValueGroup) = O.valuation u * O.valuation (e o₁) := by rw [← map_mul, ← h1, hValuationIdentity_56]
      _ ≤ O.valuation u := mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (hOMembership_5 o₁))
  have hxO := oMembership_25 hOMembership_5 hγ hxe
  have hyO := oMembership_25 hOMembership_5 hγ' hyeImpl
  have hee : ∀ l, O.valuation (e l - e l) ≤ γ := fun l => by simp
  have hAevalElimIdentity_2 : aevalElim_14 j o e e = e := by
    obtain ⟨h, h1⟩ := aevalElimEqOne h0 h0 (o := o) (j := j) (fun h => by simp [h] at hc)
    rw [sub_zero] at h
    exact pEqQ_7 h h0 h1 he.2.1
  obtain ⟨hQ₁, -, -, hd₁⟩ := aevalElimEqValuation hO hγ hγ' hOMembership_5 hOMembership_5 hyO hOMembership_5 hee hyeImpl hc
  obtain ⟨hn, hno⟩ := aevalElimEqOne (j := j) (o := o) h0 hq (fun h => by simp [h] at hd₁)
  set y' := aevalElim_14 j o e y
  have hValuationIdentity_80 : ∀ l, O.valuation (y' l - e l) ≤ γ' := fun l => by
    have h := (hQ₁ l).2.2.2.2.2.2.1
    rwa [hAevalElimIdentity_2] at h
  have hByIdentity_24 := oMembership_25 hOMembership_5 hγ' hValuationIdentity_80
  obtain ⟨hQ, hd, hd', hMulDvdMulIffLeftIdentity⟩ := aevalElimEqValuation hO hγ hγ' hxO hOMembership_5 hByIdentity_24 hOMembership_5 hxe hValuationIdentity_80 hc
  obtain ⟨hz, hzo⟩ := aevalElimEqOne (j := j) (o := o) hp hn (fun h => by simp [h] at hd)
  obtain ⟨hx', hHsucc⟩ := aevalElimEqOne (j := j) (o := o) hp h0 (fun h => by simp [h] at hd')
  obtain ⟨hBaseChangeEqAdd, hLaw_4⟩ := aevalElimEqOne (j := j) (o := o) h0 hn (fun h => by simp [h] at hMulDvdMulIffLeftIdentity)
  rw [sub_zero] at hx'
  rw [zero_sub, sub_neg_eq_add] at hz
  rw [zero_sub, zero_sub, neg_neg] at hBaseChangeEqAdd
  have hAevalElimEqHx : aevalElim_14 j o x e = x := pEqQ_7 hx' hp hHsucc hxo
  have hAevalEqNegNeg : aevalElim_14 j o e y' = y := pEqQ_7 hBaseChangeEqAdd hq hLaw_4 hyo
  refine ⟨_, hz, hzo, fun l => ?_⟩
  have h := (hQ l).2.2.2.2.2.2.2.2
  rwa [hAevalElimEqHx, hAevalEqNegNeg, hAevalElimIdentity_2] at h

theorem uEqZero_13 (hO : S.MvPolynomialSubtypeCondition O) {u : S.G.Point S.E} {m : ℕ} (hu : S.ArithmeticActionToGrpCondition O u 0)
    (hm : O.valuation (m : S.E) = 1) (hmuImpl : m • u = 0) : u = 0 := by
  obtain ⟨x, y, hx, hy, hxp, hxy⟩ := hu
  obtain ⟨hyO, o, ho, hyo⟩ := ValuationSubringAddSubgroupCondition.valuationLeOneIffValuation hxp hxy
  have hxo : O.valuation (x o) = 1 := by
    rw [show x o = y o + (x o - y o) by ring, Valuation.map_add_eq_of_lt_left _ (by rw [hyo]; exact hxy o), hyo]
  have hHo : x o ≠ 0 := fun h => by simp [h] at hxo
  have hHo_2 : y o ≠ 0 := fun h => by simp [h] at hyo
  set e : Fin (S.r + 1) → S.E := (y o)⁻¹ • y with measurableEquivPiFinSuccAbove
  set x' : Fin (S.r + 1) → S.E := (x o)⁻¹ • x with lawInProof_7
  have h0 : (0 : S.G.Point S.E).SrcCompatAevalIffTgtData e := hy.smul (inv_ne_zero hHo_2)
  have hu : u.SrcCompatAevalIffTgtData x' := hx.smul (inv_ne_zero hHo)
  have hMulEqZero_10 : e o = 1 := by simp [measurableEquivPiFinSuccAbove, hHo_2]
  have hHsucc : x' o = 1 := by simp [lawInProof_7, hHo]
  have he : S.ω.AevalCondition o e := ⟨ho, hMulEqZero_10, LogForms.Point.SrcCompatAevalIffTgtData.aevalIffEval S.homogeneous h0⟩
  have hOMembership_5 : ∀ l, e l ∈ O := fun l => by
    have hinv : (y o)⁻¹ ∈ O := by rw [← O.valuation_le_one_iff, map_inv₀, hyo, inv_one]
    simp only [measurableEquivPiFinSuccAbove, Pi.smul_apply, smul_eq_mul]
    exact mul_mem hinv (hyO l)
  have aevalInProof_80 : ∀ l, O.valuation (x' l - e l) < 1 := fun l => by
    have key : x' l - e l = ((x l - y l) * y o + y l * (y o - x o)) * ((x o)⁻¹ * (y o)⁻¹) := by
      simp only [lawInProof_7, measurableEquivPiFinSuccAbove, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    rw [key, map_mul, map_mul, map_inv₀, map_inv₀, hxo, hyo, inv_one, mul_one, mul_one]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul, hyo, mul_one]
      exact hxy l
    · rw [map_mul]
      refine (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hyO l))).trans_lt ?_
      rw [Valuation.map_sub_swap]
      exact hxy o
  set γ := Finset.univ.sup' Finset.univ_nonempty fun l => O.valuation (x' l - e l) with hKInProof_2
  have hγ : γ < 1 := (Finset.sup'_lt_iff _).2 fun l _ => aevalInProof_80 l
  have hle : ∀ l, O.valuation (x' l - e l) ≤ γ := fun l =>
    Finset.le_sup' (fun l => O.valuation (x' l - e l)) (Finset.mem_univ l)
  have hMulEqMulLeOfLeOneLeft : γ * γ ≤ γ := mul_le_of_le_one_left' hγ.le
  have step : ∀ k : ℕ, ∃ z, (k • u).SrcCompatAevalIffTgtData z ∧ z o = 1 ∧ (∀ l, O.valuation (z l - e l) ≤ γ) ∧
      ∀ l, O.valuation (z l - e l - k * (x' l - e l)) ≤ γ * γ := by
    intro k
    induction k with
    | zero => exact ⟨e, by rw [zero_smul]; exact h0, hMulEqZero_10, fun l => by simp, fun l => by simp⟩
    | succ k ih =>
      obtain ⟨z, hz, hzo, hSubringMemDep, hzkImpl⟩ := ih
      obtain ⟨z', hz', hHzIdentity, hBallSubsetBallIdentity_2⟩ := addEqValuation hO he h0 hOMembership_5 hz hu hzo hHsucc hγ hγ hSubringMemDep hle
      have hk : ∀ l, O.valuation (z' l - e l - ((k + 1 : ℕ) : S.E) * (x' l - e l)) ≤ γ * γ := fun l => by
        rw [show z' l - e l - ((k + 1 : ℕ) : S.E) * (x' l - e l) =
          (z' l - z l - x' l + e l) + (z l - e l - k * (x' l - e l)) by push_cast; ring]
        exact Valuation.map_add_le _ (hBallSubsetBallIdentity_2 l) (hzkImpl l)
      refine ⟨z', by rw [succ_nsmul]; exact hz', hHzIdentity, fun l => ?_, hk⟩
      rw [show z' l - e l = (z' l - e l - ((k + 1 : ℕ) : S.E) * (x' l - e l)) +
        ((k + 1 : ℕ) : S.E) * (x' l - e l) by ring]
      refine Valuation.map_add_le _ ((hk l).trans hMulEqMulLeOfLeOneLeft) ?_
      rw [map_mul]
      exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (natCast_mem O _))).trans (hle l)
  obtain ⟨z, hz, hzo, -, hzmImpl⟩ := step m
  rw [hmuImpl] at hz
  have hSubringMemDep : z = e := pEqQ_7 hz h0 hzo hMulEqZero_10
  have finsuppSingle_53 : ∀ l, O.valuation (x' l - e l) ≤ γ * γ := fun l => by
    have h := hzmImpl l
    rwa [hSubringMemDep, sub_self, zero_sub, Valuation.map_neg, map_mul, hm, one_mul] at h
  have hValueNonneg_24 : γ = 0 := by
    by_contra hNeInProof
    have h1 : γ ≤ γ * γ := Finset.sup'_le _ _ fun l _ => finsuppSingle_53 l
    have h2 := mul_le_mul_left h1 γ⁻¹
    rw [mul_inv_cancel₀ hNeInProof, mul_assoc, mul_inv_cancel₀ hNeInProof, mul_one] at h2
    exact absurd hγ (not_lt.2 h2)
  have hLaw_2 : x' = e := funext fun l => by
    have h := hle l
    rw [hValueNonneg_24] at h
    exact sub_eq_zero.1 ((Valuation.zero_iff _).1 (le_antisymm h zero_le'))
  rw [hLaw_2] at hu
  exact hu.ext h0

end SubringGeneratesReducedActionData

open SubringGeneratesReducedActionData in
theorem lawInProof_3 : SubringGeneratesReducedActionData := fun _ _ hO =>
  ⟨fun _ _ he h0 hOMembership_5 _ _ _ _ _ _ hp hq hxo hyo hγ hγ' hxe hyeImpl => addEqValuation hO he h0 hOMembership_5 hp hq hxo hyo hγ hγ' hxe hyeImpl,
    fun _ _ hu hm hmuImpl => uEqZero_13 hO hu hm hmuImpl⟩

end Corollaries.LogCotangent
