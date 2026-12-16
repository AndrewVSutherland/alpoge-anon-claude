module
public import P.EffectiveFunctionFields.BirationalPresentations.HeightTransfer

@[expose] public section

namespace Arithmetic.CurveReduction.EffectiveFormImpl
open MvPolynomial Arithmetic.V.EffectiveForm
open Fintype (card)

private theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded g P)
    (hg : g ≤ g') : Bounded g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem boundedDegree_7 {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : NatDegreeBoundedDegreeCondition g q) (hg : g ≤ g') : NatDegreeBoundedDegreeCondition g' q :=
  ⟨h.1.trans hg, fun k => boundedDegree (h.2 k) hg⟩

private theorem boundedDegree_92 {τ R : Type} [CommRing R] {g g' : ℕ} {w : τ → R} {x : R}
    (h : PolynomialMvPolynomialCondition_19 g w x) (hg : g ≤ g') : PolynomialMvPolynomialCondition_19 g' w x := by
  obtain ⟨ν, hν, hNeInProof, hx⟩ := h
  exact ⟨ν, boundedDegree_7 hν hg, hNeInProof, hx⟩

private theorem sizedInProof {ι : Type} [Fintype ι] [DecidableEq ι] {𝒟 : NormedAddCommGroupInnerProduct ι} {g g' : ℕ}
    (h : 𝒟.SizedImpl g) (hg : g ≤ g') : 𝒟.SizedImpl g' :=
  ⟨h.card_le.trans hg, fun l => boundedDegree_7 (h.bounded l) hg, h.pos,
    boundedDegree h.boundedDegree_26 hg, h.hDvd_2, h.hLeadDivisibility⟩

private theorem bBound_2 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem powBoundInProof_6 {G : ℕ → ℕ} (hG : ValuationCondition G) {k l : ℕ} (existsDenCast : k ≤ l) (b : ℕ) :
    G^[k] b ≤ G^[l] b :=
  monotone_nat_of_le_succ (f := fun j => G^[j] b)
    (fun j => by simpa only [Function.iterate_succ_apply'] using bBound_2 hG _) existsDenCast

private theorem existsSizedSubmodule (hE : CharZeroExceptionalCondition_2) {G : ℕ → ℕ} (hG : ValuationCondition G) (hT : HeightTransferImpl G)
    (hC : PrimeCharPCondition_92 G) {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [CharZero F] {g : ℕ}
    {S : Set (MvPolynomial ι ℤ)} {D : MvPolynomial ι ℤ} {t : ι → F} (hι : card ι ≤ g)
    (hS : BoundedDegreeCondition_7 g S) (hD : Bounded g D) (ht : AevalCondition_7 S t) (hDt : aeval t D ≠ 0)
    (n : ℕ) (T : Finset ι) (h : ℕ) (hn : T.card = n) (hgh : g ≤ h)
    (hroots : ∀ l ∉ T, PolynomialMvPolynomialCondition_19 h (fun i : T => t i) (t l)) :
    ∃ 𝒟 : NormedAddCommGroupInnerProduct ι, 𝒟.SizedImpl (G^[2 * n + 1] h) ∧ 𝒟.submoduleInProof_80 t S D := by
  induction n using Nat.strong_induction_on generalizing T h with
  | _ n ih =>
  rcases hC ι F h S D t T (hι.trans hgh) (fun q hq => boundedDegree (hS q hq) hgh)
    (boundedDegree hD hgh) ht hDt hroots with ⟨𝒟, hs, intermediateFieldAdjoin_53⟩ | hex
  · exact ⟨𝒟, sizedInProof hs (powBoundInProof_6 hG (k := 1) (by omega) h), intermediateFieldAdjoin_53⟩
  obtain ⟨i, hi, hri⟩ := hE ι F (G h) T t hex
  have hn0Impl : 0 < n := hn ▸ Finset.card_pos.2 ⟨i, hi⟩
  have hCoeffEqBy := bBound_2 hG (G h)
  obtain ⟨𝒟, hs, intermediateFieldAdjoin_53⟩ := ih (n - 1) (by omega) (T.erase i) (G (G h))
    (by rw [Finset.card_erase_of_mem hi, hn]) (hgh.trans ((bBound_2 hG h).trans hCoeffEqBy))
    fun l hl => by
      by_cases hli : l = i
      · subst hli
        exact boundedDegree_92 hri hCoeffEqBy
      · exact hT ι F (G h) T i t (t l) hi hri (boundedDegree_92
          (hroots l fun hLogBound_42 => hl (Finset.mem_erase.2 ⟨hli, hLogBound_42⟩)) (bBound_2 hG h))
  refine ⟨𝒟, ?_, intermediateFieldAdjoin_53⟩
  rwa [show G (G h) = G^[2] h from rfl, ← Function.iterate_add_apply,
    show 2 * (n - 1) + 1 + 2 = 2 * n + 1 by omega] at hs

theorem cardUniv_2 : ConeConditionCondition_2 := by
  intro hE G G' hJImpl hT hC ι F _ _ _ _ g S D t hι hS hD ht hDt
  obtain ⟨𝒟, hs, intermediateFieldAdjoin_53⟩ := existsSizedSubmodule hE hJImpl.1 hT hC hι hS hD ht hDt (card ι) Finset.univ g
    Finset.card_univ le_rfl fun l hl => absurd (Finset.mem_univ l) hl
  refine ⟨𝒟, sizedInProof hs ?_, intermediateFieldAdjoin_53⟩
  have hsq : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have existsSmall : 2 * card ι + 1 ≤ G^[99] g :=
    calc 2 * card ι + 1 ≤ G^[1] g := by
          have := hJImpl.1.2 g
          simp only [Function.iterate_one]
          nlinarith
      _ ≤ G^[99] g := powBoundInProof_6 hJImpl.1 (by omega) g
  exact (powBoundInProof_6 hJImpl.1 existsSmall g).trans (hJImpl.2 g)

end Arithmetic.CurveReduction.EffectiveFormImpl
