import P.TranscendenceValuations.ConstructibleSets.UnpairAtTop
import P.TranscendenceValuations.ConstructibleSets.AlgebraicIndependentEqZero

set_option autoImplicit false
noncomputable section
namespace EffectiveDefinability.FinSuccEquivBindTheory
open MvPolynomial Filter ErgodicHeights.A

theorem constantZeroIdeal (neBotIffMemIff : IdealValuationSubringCondition_2) (cut : SubringContainsSpecialLinear) (cm : ErgodicHeights.repEqZero.IdealValuationSubringCondition_5) : ValuationSubringEvalCondition := fun ι _ b Z ⟨r, _, a, _, ⟨π, B, p1, constantZeroImpl, _, hB⟩, lt, h⟩ => by
  let I : Ideal (valuationSubringInProof ι) := ⨅ y ∈ Z, RingHom.ker (eval y)
  have iffIdealMemSpanSingleton : ∀ P, P ∈ I ↔ ∀ y ∈ Z, eval y P = 0 := fun P => by simp only [I, Ideal.mem_iInf, RingHom.mem_ker]
  obtain ⟨w, wp, le, hw⟩ := adjoinMembership_2 π I fun A m => (mul_eq_zero.1 (MvPolynomial.funext (p := A * B) (q := 0) fun t => by
    rw [map_mul, map_zero, mul_eq_zero, or_iff_not_imp_right]
    intro n
    obtain ⟨x, hx, rfl⟩ := hB t n
    exact (evalIdentity_47 π x A).symm.trans ((iffIdealMemSpanSingleton _).1 m x hx))).resolve_right constantZeroImpl
  obtain ⟨q, hPowEqMapPow, qp, hq, d⟩ := cm.1 ι Z w wp fun P m => le ((iffIdealMemSpanSingleton P).2 m)
  have d' := (((neBotIffMemIff ι q).1 qp).2.2 Z).2.1 d
  have rel : ∀ π' : Fin (r + 1) → valuationSubringInProof ι, (∀ i, (π' i).totalDegree ≤ 1) → ∃ A ≠ 0, A.totalDegree ≤ a ∧ bind₁ π' A ∈ q := fun π' l =>
    (lt π' l).imp fun A ⟨n, t, z⟩ => ⟨n, t, hq _ fun y m => (evalIdentity_47 π' y A).trans (z y m)⟩
  have var : elimInr q r := ⟨qp, algebraicIndependentEqZero π q (fun A m => hw A (hPowEqMapPow m)) fun i => (rel _ fun j => by
    cases _root_.finSuccEquiv r j with
    | none => exact (totalDegree_X i).le
    | some k => exact p1 k).imp fun A t => ⟨t.1, t.2.2⟩⟩
  have sub : ∀ x ∈ Z, x ∈ idealMvPolynomial_9 q := fun x hx => by_contra fun n => by
    obtain ⟨π', A₀, l, n0, natDegreeBound⟩ := cut ι q r var x n
    obtain ⟨A, A0Impl, t, m⟩ := rel π' l
    obtain ⟨A', n', -, z⟩ := (h (bind₁ π' A₀) ((bindLeTotalDegree π' l A₀).trans ((totalDegreeBound_13 ((natDegreeBound A).1 m) A0Impl).trans t))).resolve_left
      (fun z => n0 ((evalIdentity_47 π' x A₀).symm.trans (z x hx))) π p1
    obtain ⟨y, hy, v, ne⟩ := d' (bind₁ π A') fun m => n' (hw _ (hPowEqMapPow m))
    exact ne ((evalIdentity_47 π y A').trans (z y ⟨hy, v ((natDegreeBound A₀).2 dvd_rfl)⟩))
  obtain ⟨y, hy, -⟩ := d' 1 ((Ideal.ne_top_iff_one q).1 qp.ne_top)
  exact ⟨⟨y, hy⟩, fun P Q z => (qp.mem_or_mem (hq _ z)).imp (fun m x hx => sub x hx m) fun m x hx => sub x hx m⟩
end EffectiveDefinability.FinSuccEquivBindTheory
