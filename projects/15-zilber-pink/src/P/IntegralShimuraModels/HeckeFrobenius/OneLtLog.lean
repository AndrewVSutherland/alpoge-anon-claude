import P.IntegralShimuraModels.HeckeFrobenius.ToSubringConstantCoeff
import P.IntegralShimuraModels.HeckeFrobenius.Den
set_option autoImplicit false
noncomputable section
namespace PureShimura.HeckeFrobenius.ValuationMapSumLtTheory
open MvPowerSeries PureShimura.GradedRingModels PureShimura.IntegralExpansions PureShimura.distLeAdd.T
open PureShimura.GradedRingModels.subgroupInProof hiding X ext

variable {P Q : ℕ → ValuationSubring ℂ → Prop}
theorem isAlgebraicAdjoin_8 (h : PrimeValuationSubringCondition P) (k : ∀ p V, P p V → Q p V) : PrimeValuationSubringCondition Q := h.imp fun _ h => ⟨h.1, fun p a b V c => k p V (h.2 p a b V c)⟩
theorem onePosValuationSubring (k : ∀ p V, P p V) : PrimeValuationSubringCondition P := ⟨1, one_pos, fun p _ _ V _ => k p V⟩
theorem ofFiniteProdPosGt_2 {ι : Type} [Finite ι] {P : ι → ℕ → ValuationSubring ℂ → Prop} (h : ∀ i, PrimeValuationSubringCondition (P i)) : PrimeValuationSubringCondition fun p V => ∀ i, P i p V := by
  have := Fintype.ofFinite ι
  choose N a b using h
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => a i, fun p u v V l i =>
    b i p u (fun d => v (d.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))) V l⟩
theorem mulPosMulRightGt (h : PrimeValuationSubringCondition P) (k : PrimeValuationSubringCondition Q) : PrimeValuationSubringCondition fun p V => P p V ∧ Q p V :=
  let ⟨N, a, b⟩ := h
  let ⟨M, c, d⟩ := k
  ⟨N * M, mul_pos a c, fun p u v V l => ⟨b p u (fun e => v (e.mul_right _)) V l, d p u (fun e => v (e.mul_left _)) V l⟩⟩
variable {T T₁ : subgroupInProof} (m : T.AlgebraicNumbersMatrixIntermediate) {f : T.R}
theorem mvPolynomialInlIdentityMem (S : ValuationSubring ℂ → Subring T.R) (c : ∀ c : AlgebraicNumbersImpl, PrimeValuationSubringCondition fun _ V => algebraMap AlgebraicNumbersImpl T.R c ∈ S V) (z : ∀ V i, m.z i ∈ S V)
    (h : f ∈ T.aevalEqU m.Γ) : PrimeValuationSubringCondition fun _ V => f ∈ S V := by
  refine Algebra.adjoin_induction (p := fun f _ => PrimeValuationSubringCondition fun _ V => f ∈ S V) ?_ c (fun _ _ _ _ a b => isAlgebraicAdjoin_8 (mulPosMulRightGt a b) fun _ _ k =>
    add_mem k.1 k.2) (fun _ _ _ _ a b => isAlgebraicAdjoin_8 (mulPosMulRightGt a b) fun _ _ k => mul_mem k.1 k.2) ((m.full f).1 h)
  rintro _ ⟨i, rfl⟩
  exact onePosValuationSubring fun _ V => z V i
theorem botGt (f : T.R) : PrimeValuationSubringCondition fun _ V => f ∈ m.B V ⊥ := by
  obtain ⟨P, a, b, c⟩ := m.existsMvPolynomialAeval_2 f
  refine isAlgebraicAdjoin_8 (ofFiniteProdPosGt_2 fun n : P.support => mvPolynomialInlIdentityMem m (m.A · ⊤) (fun c => isAlgebraicAdjoin_8 (den (mem_algebraicClosure_iff.1 c.2)) fun _ _ => m.supportedMembership)
    (fun V => m.lamMembership V) (c n).1) fun _ V k => m.valuationBound_12.2 ⟨fun g u => by rw [Subgroup.mem_bot.1 u, map_one]; rfl, isIntegralInProof_11 _ a (fun n => ?_) b⟩
  by_cases e : n ∈ P.support
  · exact k ⟨n, e⟩
  · rw [Polynomial.notMem_support_iff.1 e]; exact zero_mem _
theorem aevalIdentity_92 (L : matrixInProof_25 T T₁) {a y} {t : ℂˣ} (h : t.1 = L.s a y) (f : T.R) : T₁.ev y (L.lam a f) = T.ev (t • L.l y) f := by
  obtain ⟨N, g, d, rfl⟩ := T.grImpl f
  simp only [map_sum]
  exact Finset.sum_congr rfl fun j _ => ((L.ev.2 a j _ (d j)).2 y).trans (h ▸ (d j t _).symm)

theorem oneLtLog (constantCoeffEqAdd : GeneralTypeIsAlgebraicCondition) : MvPolynomialSubgroupCondition := by
  refine fun T T₁ m m₁ L => ⟨?_, fun V p x I τ a y t τ₁ G k h e c0 f c => ?_⟩
  swap
  · obtain ⟨d, hd, u⟩ := k.2.1
    have c1 : ∀ f, constantCoeff ((τ₁.comp (L.lam a)) f) = T.ev x f := fun f => (c0 _).trans (e ▸ aevalIdentity_92 L h f)
    refine (congrArg _ (constantCoeffEqAdd T m V p G d hd x I τ (fun e => by simp [e] at u) k.2.2 _ _ c1 f)).trans ?_
    rw [coeffIdentity_83 fun b => by rw [map_sub, c1, constantCoeff_C, sub_self]]
    simp only [map_sub, coeffEqZero_3, sub_zero]; rfl
  let u (i : Fin L.N × m.χ) := L.lam i.1 (m.optionEquivLeftEqZero i.2)
  obtain ⟨A, l, fx⟩ := m₁.intCard u
  choose N r e using fun c : m₁.χ => show ∃ N : ℕ, ∃ r : _ → T₁.R, ∑ i, r i * u i = (m₁.optionEquivLeftEqZero c * 1) ^ N from
    (m₁.idealMembership l.op (.range u) (Set.range_subset_iff.2 fx) (fun _ _ => map_one _) (fun y h => by
      obtain ⟨a, n⟩ := L.evalEqFderiv y
      obtain ⟨c, k, z⟩ := ((m.pts _).1 ⟨Units.mk0 _ n • L.l y, rfl⟩).1
      exact absurd ((aevalIdentity_92 L rfl _).symm.trans (h _ ⟨(a, ⟨c, k⟩), rfl⟩))
        ((m.evalIffSupport (T.ev (Units.mk0 _ n • L.l y) : T.R →+* ℂ)).2 z)) c.2).imp fun _ => Ideal.mem_span_range_iff_exists_fun.1
  refine isAlgebraicAdjoin_8 (mulPosMulRightGt (ofFiniteProdPosGt_2 fun i : _ × m.κ => botGt m₁ (L.lam i.1 (m.z i.2))) (ofFiniteProdPosGt_2 fun i : _ × _ => botGt m₁ (r i.1 i.2))) fun _ V ⟨a, b⟩ => ?_
  have k : ∀ j, ∀ f ∈ m.A V ⊤, L.lam j f ∈ m₁.B V ⊥ := fun j => m.powBoundInProof_5 (S := (m₁.B V ⊥).comap (L.lam j : T.R →+* T₁.R))
    (fun c h => show L.lam j _ ∈ m₁.B V ⊥ from (L.lam j).commutes c ▸ m₁.topBound bot_le (m₁.supportedMembership h)) fun i => a (j, i)
  refine ⟨fun j f h => m₁.valuationBound_12.2 ⟨fun g u => by rw [Subgroup.mem_bot.1 u, map_one]; rfl, isIntegral_trans (A := integralClosure (m₁.A V ⊤) T₁.R) _
    ((m.valuationBound_12.1 h).2.map_of_comp_eq (((L.lam j : T.R →+* T₁.R).comp (m.A V ⊤).subtype).codRestrict _ fun b => (m₁.valuationBound_12.1 (k j _ b.2)).2)
      (L.lam j : T.R →+* T₁.R) rfl)⟩, fun y h => ?_⟩
  obtain ⟨c, hc, v⟩ := h.2
  obtain ⟨i, w⟩ : ∃ i, V.valuation (T₁.ev y (u i)) = 1 := by
    by_contra! n
    have := V.valuation.map_sum_lt one_ne_zero fun i (_ : i ∈ Finset.univ) => submatrixIdentity_14 V (vMembership_2 h (b (⟨c, hc⟩, i)))
      (not_not.1 (mt (valuationIffCoeff V (vMembership_2 h (k _ _ (m.aevalMemDegree V _)))).2 (n i)))
    simp only [← map_mul (T₁.ev y), ← map_sum (T₁.ev y)] at this
    rw [e ⟨c, hc⟩, mul_one, map_pow, map_pow, v, one_pow] at this
    exact this.false
  have n : L.s i.1 y ≠ 0 := fun z => by
    rw [(L.ev.2 _ _ _ (m.matrixDegree _)).2, z, m.hDegreeEqE.2 _ i.2.2, zero_pow m.hDegreeEqE.1.ne', zero_mul, map_zero] at w
    exact zero_ne_one w
  exact ⟨i.1, .mk0 _ n, rfl, fun j => aevalIdentity_92 L (t := .mk0 _ n) rfl _ ▸ vMembership_2 h (a (_, j)), _, i.2.2, aevalIdentity_92 L (t := .mk0 _ n) rfl _ ▸ w⟩

end PureShimura.HeckeFrobenius.ValuationMapSumLtTheory
