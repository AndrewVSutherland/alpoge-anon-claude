import P.TranscendenceValuations.UncountableBaseFields.UncountableOver
import P.TranscendenceValuations.ValuationIntegrality.TotalDegreeFinsetSumLeTotalDegree
set_option autoImplicit false

namespace UniformPoints.SupportNonemptyNotIsUnitZeroTheory.W
open MvPolynomial UniformPoints.SupportNonemptyNotIsUnitZeroTheory.PrImpl
open Fintype (card)

theorem adjoinMembership_2 (lin : UniformPoints.CardCondition_2) : UniformPoints.W.MvPolynomialCardCondition_6 := by
  refine ⟨fun n => 9 * ((n + 1) ^ (n + 1) * (n + 1) ^ (n + 1)), fun n => UniformPoints.W.Bd.mono (j := 4)
    (.mul .ackBound (.mul (.pow (.succImpl .subInProof_2) (.succImpl .subInProof_2)) (.pow (.succImpl .subInProof_2) (.succImpl .subInProof_2)))), fun n k _ _ _ τ ι ν _ _ _ N hc hN δ => ?_⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (n + 1) ^ (n + 1) := ⟨_, rfl⟩
  simp only [← hY]
  have y0Impl : n + 1 ≤ Y := hY ▸ Nat.le_self_pow n.succ_ne_zero _
  have y1Impl : ∀ d e, d ≤ n → e ≤ n → (d + 1) ^ e ≤ Y := fun d e a b =>
    hY ▸ (Nat.pow_le_pow_left (Nat.succ_le_succ a) e).trans (Nat.pow_le_pow_right n.succ_pos (b.trans n.le_succ))
  have valuationLePow : ∀ t, (constantCoeffEqAdd t N).totalDegree ≤ n ∧ ∀ α, ((constantCoeffEqAdd t N).coeff α).totalDegree ≤ n := fun t => mvPolynomialGtTotalDegree.polynomialIdentity_3 (by
    rintro (i | i | i)
    exacts [mvPolynomialBound_4 i, mvPolynomialBound _ (totalDegree_X i).le, mvPolynomialBound _ ((totalDegree_C _).trans_le zero_le_one)]) hN
  have ev : ∀ t a z, eval₂ (eval z) a (constantCoeffEqAdd t N) = eval (Sum.elim a (Sum.elim z t)) N := fun t a z => (optionEquivLeftEqAeval_2 a z _ N).trans
    (congrArg (eval · N) (funext (by rintro (i | i | i) <;> simp)))
  have dg : ∀ t (c : MvPolynomial ι k) P, c ≠ 0 → constantCoeffEqAdd t N = C c * P → ∀ α ∈ P.support,
      ∑ i ∈ α.support, α i ≤ n ∧ c.totalDegree + (P.coeff α).totalDegree ≤ n := fun t c P c0 e α m => by
    have u : (constantCoeffEqAdd t N).coeff α = c * P.coeff α := by rw [e, coeff_C_mul]
    refine ⟨(le_totalDegree (mem_support_iff.2 (u.trans_ne (mul_ne_zero c0 (mem_support_iff.1 m))))).trans (valuationLePow t).1, ?_⟩
    rw [← totalDegree_mul_of_isDomain c0 (mem_support_iff.1 m), ← u]
    exact (valuationLePow t).2 α
  by_cases hδ : δ ≤ n
  swap
  · obtain ⟨M, l, T, e, h1, h2⟩ := aevalEqRange (k := k) (ν := ν) (V := Empty) (B := 9 * (Y * Y)) (by
      have := Nat.le_mul_self Y
      simp only [Fintype.card_sum, Fintype.card_eq_zero]
      omega) (fun _ : Unit => 1) fun _ => by simp
    refine ⟨M, l, _, e, ⟨T, h1, rfl⟩, h2.trans (Set.ext fun t => ⟨fun ⟨w, h⟩ => absurd (h ()) (by simp), fun ⟨c, c0, P, p, u⟩ => absurd ?_ hδ⟩)⟩
    exact p.2 ▸ Finset.sup_le fun α m => (Nat.le_add_left _ _).trans (dg t c P c0 u α m).2
  obtain ⟨F, f1, f2⟩ := box ι n
  obtain ⟨F', hLogEqLogNatCastNonneg_3, hLogEqLogNatCastNonneg_2⟩ := box ι δ
  obtain ⟨G, g1, g2⟩ := box τ n
  obtain ⟨b1Impl, b2Impl⟩ := ackBound y0Impl (a := card ν) (b := card ι) (by omega) (by omega) (f1.trans (y1Impl _ _ le_rfl (by omega)))
    (hLogEqLogNatCastNonneg_3.trans (y1Impl _ _ hδ (by omega))) (g1.trans (y1Impl _ _ le_rfl (by omega))) hδ
  obtain ⟨M, l, T, e, h1, h2⟩ := evalEqSum_2 N F F' G hN (fun β => (f2 β).1) (fun β m => ((hLogEqLogNatCastNonneg_2 β).1 m).trans hδ) (fun β => (g2 β).1) b1Impl b2Impl
  refine ⟨M, l, _, e, ⟨T, h1, rfl⟩, h2.trans (Set.ext fun t => ?_)⟩
  have e1 : ∀ (c : F → k) (P : G → F' → k), constantCoeffEqAdd t N = C (mvPolynomialIdentity_8 F c) * mvPolynomialIdentity_8 G (fun α => mvPolynomialIdentity_8 F' (P α)) ↔
      ∀ a z, eval (Sum.elim a (Sum.elim z t)) N = oneLeFinrank F c z * oneLeFinrank G (fun α => oneLeFinrank F' (P α) z) a := fun c P => by
    have u : ∀ a z, eval₂ (eval z) a (C (mvPolynomialIdentity_8 F c) * mvPolynomialIdentity_8 G fun α => mvPolynomialIdentity_8 F' (P α)) = oneLeFinrank F c z * oneLeFinrank G (fun α => oneLeFinrank F' (P α) z) a := fun a z => by
      rw [eval₂_mul, eval₂_C, aevalEqSum_4]
      exact congrArg₂ (· * oneLeFinrank G · a) (aevalEqSum_4 (RingHom.id k) c z) (funext fun α => aevalEqSum_4 (RingHom.id k) (P α) z)
    exact ⟨fun h a z => by rw [← ev, h, u], fun h => mvPolynomialIdentity_4 fun a z => by rw [ev, h, u]⟩
  have e2 : ∀ P : G → F' → k, IsPrimitiveRootCondition δ (mvPolynomialIdentity_8 G fun α => mvPolynomialIdentity_8 F' (P α)) ↔ ∃ (p q : ι → k) (A : G → Fin (δ + 1) → k) (w : G → k) (ρ : Fin δ → k),
      (∀ s, ∑ α, w α * oneLeFinrank F' (P α) (fun i => p i + q i * s) = s ^ δ + ∑ j, ρ j * s ^ j.1) ∧
        ∀ s, ∑ α, (∑ j, A α j * s ^ j.1) * oneLeFinrank F' (P α) (fun i => p i + q i * s) = 1 := fun P => by
    have d : ∀ α, ((mvPolynomialIdentity_8 G fun α => mvPolynomialIdentity_8 F' (P α)).coeff α).totalDegree ≤ δ := fun α => by
      by_cases m : α ∈ G
      · exact (congrArg totalDegree (coeffEqConstantCoeff_2 _ ⟨α, m⟩)).trans_le (totalDegreeLeD_6 _ fun β => (hLogEqLogNatCastNonneg_2 β).1)
      · simp [coeffEqZero _ m]
    refine (lin k ι τ δ _).trans ((and_iff_right d).trans (exists₂_congr fun p q => (elimBound (G := G)
      (fun α m => by_contra fun u => mem_support_iff.1 m (coeffEqZero _ u)) (fun α m => by rw [notMem_support_iff.1 m, map_zero]) fun α =>
        (aeval_natDegree_le _ (d α) _ (n := 1) fun i => by
          rw [add_comm]
          exact Polynomial.natDegree_linear_le).trans_eq (mul_one δ)).trans ?_))
    simp only [aevalEqEval, coeffEqConstantCoeff_2, aevalEqSum_4, RingHom.id_apply]
  constructor
  · rintro ⟨c, u, P, p, q, A, w, ρ, a, b, h⟩
    refine ⟨mvPolynomialIdentity_8 F c, fun z => one_ne_zero (b.symm.trans (Finset.sum_eq_zero fun β _ => ?_)), _, (e2 P).2 ⟨p, q, A, w, ρ, h⟩, (e1 c P).2 a⟩
    rw [← coeffEqConstantCoeff_2 c β, z]
    simp
  · rintro ⟨c, c0, P, pr, u⟩
    have P0 : P ≠ 0 := fun z => not_isUnit_zero (pr.1 0 fun α => by simp [z])
    obtain ⟨α, m⟩ := support_nonempty.2 P0
    have s1 : c.support ⊆ F := fun β b => (f2 β).2 ((le_totalDegree b).trans ((Nat.le_add_right _ _).trans (dg t c P c0 u α m).2))
    have s2 : (mvPolynomialIdentity_8 G fun α => mvPolynomialIdentity_8 F' fun β => (P.coeff α).coeff β) = P :=
      (congrArg (mvPolynomialIdentity_8 G) (funext fun α => coeffEqP_3 fun β b => (hLogEqLogNatCastNonneg_2 β).2 ((le_totalDegree b).trans (((lin k ι τ δ P).1 pr).1 α)))).trans
        (coeffEqP_3 fun α m => (g2 α).2 (dg t c P c0 u α m).1)
    obtain ⟨β, b⟩ := support_nonempty.2 c0
    obtain ⟨p, q, A, w, ρ, h⟩ := (e2 fun α β => (P.coeff α).coeff β).1 (s2.symm ▸ pr)
    classical
    refine ⟨fun β => c.coeff β, Pi.single ⟨β, s1 b⟩ (c.coeff β)⁻¹, _, p, q, A, w, ρ, (e1 _ _).1 (by rw [s2, coeffEqP_3 s1, u]), ?_, h⟩
    simp only [Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact inv_mul_cancel₀ (mem_support_iff.1 b)

end UniformPoints.SupportNonemptyNotIsUnitZeroTheory.W
