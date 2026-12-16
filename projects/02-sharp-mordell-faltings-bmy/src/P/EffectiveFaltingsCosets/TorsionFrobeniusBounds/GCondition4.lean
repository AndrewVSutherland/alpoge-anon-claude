module
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.MvPolynomialIsHomogeneousCondition6Mono
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.AlgebraicIndependentIff

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial Arithmetic.V.EffectiveForm

namespace PointCardCondition

theorem existsAevalConditionAlgOfSize_10 {G : ℕ → ℕ} (hG : SizeCalculus.AlgOfSizeQuotOfSizeCondition G) (hG' : ValuationCondition G) (S : UltrafilterTendstoTendstoCharZero) {g : ℕ} {θ : S.k}
    (hS : S.GenCardCondition g θ) {L : Type} [Field L] [CharZero L] [Algebra S.k L] {τ : Type} [Fintype τ] {y : τ → L}
    (hy : AlgebraicIndependent ℚ y) {η : S.G.Point L} {x : Fin (S.r + 1) → L} (hx : η.SrcCompatAevalIffTgtData x)
    (hs : ∀ l, AlgOfSize g y (x l)) {a : ℤ} (ha : a.natAbs ≤ g) :
    ∃ o z, S.ω.AevalCondition o z ∧ (a • η).SrcCompatAevalIffTgtData z ∧ ∀ l, AlgOfSize (G^[3 * g + 2] g) y (z l) := by
  rcases lt_trichotomy a 0 with h | h | h
  · obtain ⟨-, z, -, hz, hzs⟩ := S.existsAevalConditionAlgOfSize_5 hG hG' hS hy (m := a.natAbs) (Int.natAbs_pos.2 h.ne) hx hs
    obtain ⟨o, w, hw, hMvPolynomialEqZero_2, hws⟩ := S.existsAevalConditionAlgOfSize_6 hG hG' (hS.mono (hG'.bLePow _ g)) hy hz hzs
    have e : a = -((a.natAbs : ℕ) : ℤ) := by
      rw [← Int.natAbs_neg, Int.natAbs_of_nonneg (by linarith : 0 ≤ -a), neg_neg]
    refine ⟨o, w, hw, ?_, fun l => (hws l).mono ?_⟩
    · rw [e, neg_zsmul, natCast_zsmul]; exact hMvPolynomialEqZero_2
    · rw [← Function.iterate_add_apply]; exact hG'.powLeSize (by omega) le_rfl
  · subst h
    obtain ⟨o, z, hz, hPz, hzs⟩ := S.existsAevalConditionAlgOfSize_3 hG hS hy hx hx hs hs
    refine ⟨o, z, hz, by simpa using hPz, fun l => (hzs l).mono ?_⟩
    exact hG'.powLeSize (i := 1) (by omega) le_rfl
  · obtain ⟨o, z, hz, hPz, hzs⟩ := S.existsAevalConditionAlgOfSize_5 hG hG' hS hy (m := a.natAbs) (Int.natAbs_pos.2 h.ne') hx hs
    refine ⟨o, z, hz, ?_, fun l => (hzs l).mono (hG'.powLeSize (by omega) le_rfl)⟩
    have e : a = ((a.natAbs : ℕ) : ℤ) := (Int.natAbs_of_nonneg h.le).symm
    rw [e, natCast_zsmul]
    exact hPz

end PointCardCondition

open PointCardCondition in
theorem gCondition_3 : GCondition_11 := by
  intro G G' hJImpl hT S g θ hS Ω _ _ _ _ τ _ v n η b a hcard hvImpl hη
  have hG' : ValuationCondition G := hJImpl.1
  have hR : SizeCalculus.AlgOfSizeQuotOfSizeCondition G := hT.1.2.1
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap S.E Ω).injective
  have hy : AlgebraicIndependent ℚ v := (S.algebraicIndependentIff v).1 hvImpl
  have htermImpl : ∀ i, ∃ o z, S.ω.AevalCondition o z ∧ (a i • η i).SrcCompatAevalIffTgtData z ∧ ∀ l, AlgOfSize (G^[3 * g + 2] g) v (z l) :=
    fun i => existsAevalConditionAlgOfSize_10 hR hG' S hS hy (hη i).1 (hη i).2.2 (hη i).2.1
  choose o z hz hPz hzs using htermImpl
  have hM : g ≤ G^[3 * g + 2] g := hG'.bLePow _ g
  obtain ⟨o', y, hy', hAlgebraicNumbersDivisibility, hysImpl⟩ :=
    S.existsAevalConditionAlgOfSize hR hG' (hS.mono hM) hy (Nat.succ_pos n) (fun i => a i • η i) z hPz hzs
  refine ⟨o', y, hy', hAlgebraicNumbersDivisibility, fun l => (hysImpl l).mono ?_⟩
  have hn : n ≤ g := by omega
  have h6Impl : 6 * (g + 1) ≤ G^[2 + 1] g :=
    hG'.mulLeMax (by have := hG'.powBoundInProof_7 g; omega) (by have := hG'.addLeMax 2 g; omega)
  have hle : 3 * (n + 1) + (3 * g + 2) ≤ G^[99] g := by
    have := hG'.up h6Impl (j := 99) (by norm_num); omega
  rw [← Function.iterate_add_apply]
  exact (hG'.powLeJump_2 hle).trans (by simpa using hJImpl.2 g)

end Corollaries.LogCotangent
