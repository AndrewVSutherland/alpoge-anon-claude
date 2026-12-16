import P.FunctionFieldValuations.LaurentExpansions.Points

namespace Arithmetic.FunctionFieldValuations.LaurentExpansions
open AlgebraicFunctionFields.V IsLocalRing WithZero
open scoped Classical
namespace NegOneZsmulFilterInsertTheory

section
variable {k F : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F] [submoduleInProof_4 k F]

theorem mvPolynomialDistinct_8 (h : ExpSymSubmoduleValuationSubringData) (D : Dv k F) (A : Finset (valuationSubringInProof k F)) (τ : valuationSubringInProof k F → F) (w : valuationSubringInProof k F → k)
    (hτ : ∀ P, P.1 (τ P) = exp (D P)) (d : 2 * (genusImpl k F : ℤ) - 1 + A.card ≤ D.degree) :
    ∃ y ∈ pImpl D, ∀ P ∈ A, P.1 (y / τ P - algebraMap k F (w P)) < 1 := by
  obtain ⟨y, hy, e⟩ := (h k F).2 D (D - ∑ Q ∈ A, mvPolynomialEqAeval Q) (sub_le_self _ (Finset.sum_nonneg fun _ _ => by simp))
    (by simp; omega) (fun P => algebraMap k F (w P) * τ P) fun P => by
      rw [map_mul, hτ]; exact mul_le_of_le_one_left' (algebraMapLeOne P _)
  refine ⟨y, hy, fun P a => ?_⟩
  have t0 : τ P ≠ 0 := fun z => by simpa [z] using (hτ P).symm
  have e : P.1 (algebraMap k F (w P) * τ P - y) ≤ exp ((D - ∑ Q ∈ A, mvPolynomialEqAeval Q) P) := e P
  have q : (D - ∑ Q ∈ A, mvPolynomialEqAeval Q : Dv k F) P = D P - 1 := by simp [Finsupp.single_apply, a]
  rw [div_sub' t0, map_div₀, Valuation.map_sub_swap, mul_comm, hτ, div_lt_one₀ (by simp [pos_iff_ne_zero])]
  exact e.trans_lt (by rw [q, exp_lt_exp]; omega)

theorem existsSubringClosure (h : ExpSymSubmoduleValuationSubringData) {D : Dv k F} (g : (genusImpl k F : ℤ) = 0) (d : D.degree = 0) :
    ∃ y : F, y ≠ 0 ∧ D + natDegreeBound k y = 0 := by
  have e := (h k F).1 D (by omega)
  obtain ⟨y, hy, y0Impl⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := pImpl D) fun z => by
    rw [canonicalHeights_2, z, finrank_bot] at e
    omega
  refine ⟨y, y0Impl, ?_⟩
  have p := (addIff_4 y0Impl).1 hy
  have q : (natDegreeBound k y + D).degree = 0 := by rw [map_add, pderivLeTotalDegree, d, add_zero]
  rw [add_comm]
  ext P
  by_contra c
  exact c ((Finset.sum_eq_zero_iff_of_nonneg fun R _ => p R).1 q P (Finsupp.mem_support_iff.2 c))

omit [CharZero k] in
theorem mulMemAdd_2 {D : Dv k F} {x s : F} (s0 : s ≠ 0) (hx : x ∈ pImpl (D + natDegreeBound k s)) : x * s ∈ pImpl D := by
  rcases eq_or_ne x 0 with rfl | x0
  · simp
  · rw [addIff_4 (mul_ne_zero x0 s0), mulEqEval x0 s0, add_assoc, add_comm _ D]
    exact (addIff_4 x0).1 hx

end

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L} {m : ℕ} {Q : Fin m → valuationSubringInProof K L}

theorem genIdentity_7 (c : SubringResidueFieldUnitData W f) (b : AnalyticOnNhdSubfieldCondition L W) (a : b.1 ∈ isReducedCompleteOrthogonal W f) :
    b.2.1 (b.1.polynomialIdentity (c.t (b.detLog f))) = exp (c.E b.1 b.2) := by
  rw [c.closed b a]; exact b.2.subtypeIdentity (b.1.polynomialIdentityIffValuation_2.2 (c.unit b a))

variable [IsAlgClosed K] [CharZero K] [submoduleInProof_4 K L]

theorem separableEqEval (h : ValuationSubringData_28) (hW : ∀ q : ℚ, (q : K) ∈ W) (c : SubringResidueFieldUnitData W f) (N : Finset (AnalyticOnNhdSubfieldCondition L W))
    (w : Subring L → ResidueField W) {V : OrderEmbOfFinCondition L W} (hV : V ∈ isReducedCompleteOrthogonal W f)
    (d : 2 * V.g - 1 + (N.filter fun b => b.1 = V).card ≤ (c.E V).degree) : ∃ y ∈ pImpl (c.E V), ∀ p, ⟨V, p⟩ ∈ N →
      p.1 (y / V.polynomialIdentity (c.t (AnalyticOnNhdSubfieldCondition.detLog ⟨V, p⟩ f)) - algebraMap _ _ (w (AnalyticOnNhdSubfieldCondition.detLog ⟨V, p⟩ f))) < 1 := by
  obtain ⟨_, _, hvImpl, -⟩ := h.basic K L W hW
  have := (hvImpl V).1
  have inj : Function.Injective fun p : valuationSubringInProof (ResidueField W) V.AlgebraicClosureMvPolynomialCarrier => (⟨V, p⟩ : AnalyticOnNhdSubfieldCondition L W) :=
    fun p q e => by cases e; rfl
  have le : (N.preimage _ inj.injOn).card ≤ (N.filter fun b => b.1 = V).card :=
    Finset.card_le_card_of_injOn _ (fun p a => Finset.mem_filter.2 ⟨Finset.mem_preimage.1 a, rfl⟩) inj.injOn
  obtain ⟨y, hy, e⟩ := mvPolynomialDistinct_8 h.matrixNeZero (c.E V) (N.preimage _ inj.injOn) (fun p => V.polynomialIdentity (c.t (AnalyticOnNhdSubfieldCondition.detLog ⟨V, p⟩ f)))
    (fun p => w (AnalyticOnNhdSubfieldCondition.detLog ⟨V, p⟩ f)) (fun p => genIdentity_7 c ⟨V, p⟩ hV) (by unfold OrderEmbOfFinCondition.g at d; omega)
  exact ⟨y, hy, fun p a => e p (Finset.mem_preimage.2 a)⟩

theorem twoInProof_5 (h : ValuationSubringData_28) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : ValuationSubringTranscendentalPair W f Q) (c : SubringResidueFieldUnitData W f)
    (w : Subring L → ResidueField W) {y : ∀ V : OrderEmbOfFinCondition L W, V.AlgebraicClosureMvPolynomialCarrier} (hy : ∀ V ∈ isReducedCompleteOrthogonal W f, y V ∈ pImpl (c.E V))
    (e : ∀ b ∈ ν.N, b.2.ev (y b.1 / b.1.polynomialIdentity (c.t (b.detLog f))) = w (b.detLog f)) : c.ValuationSubringAlgebraMapCondition_4 y :=
  ⟨hy, fun b b' a a' l => by
    by_cases q : b = b'
    · subst q; rfl
    · have two := (h.exact K L W hW f m Q ν).2.1
      rw [e b (two b b' a a' l q).1, e b' (two b' b a' a l.symm (Ne.symm q)).1, l]⟩

theorem largeImpl (h : ValuationSubringData_28) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : ValuationSubringTranscendentalPair W f Q) (c : SubringResidueFieldUnitData W f) {b : AnalyticOnNhdSubfieldCondition L W}
    (hb : b.1 ∈ isReducedCompleteOrthogonal W f) (d : ∀ V ∈ isReducedCompleteOrthogonal W f, V ≠ b.1 → 2 * V.g - 1 + ν.rangeBound V ≤ (c.E V).degree)
    (d' : 2 * b.1.g + ν.rangeBound b.1 ≤ (c.E b.1).degree) :
    ∃ z ∈ pImpl c.D, (∀ V ∈ isReducedCompleteOrthogonal W f, z ∈ V.V) ∧ b.2.1 (b.1.polynomialIdentity z) = exp (c.E b.1 b.2) := by
  choose! y hy e using fun V (hV : V ∈ isReducedCompleteOrthogonal W f) => separableEqEval h hW c (insert b ν.N) 1 hV (by
    rw [Finset.filter_insert]
    split_ifs with q
    · subst q
      have := Finset.card_insert_le b (ν.N.filter fun a => a.1 = b.1)
      unfold ValuationSubringTranscendentalPair.rangeBound at d'
      omega
    · exact d V hV (Ne.symm q))
  obtain ⟨x, hx, r⟩ := h.lift K L W hW f m Q ν c ∅ (by simp) (by simp) (fun V a _ => by
    by_cases q : V = b.1
    · subst q; omega
    · exact d V a q) y (twoInProof_5 h hW ν c 1 hy fun a n => a.2.optionEquivLeftEqAeval (e a.1 (ν.on a n) a.2 (Finset.mem_insert_of_mem n)))
  refine ⟨x, hx, fun V a => (r V a).1, ?_⟩
  have := b.2.1.map_one_add_of_lt (e b.1 hb b.2 (Finset.mem_insert_self _ _))
  rw [Pi.one_apply, map_one, add_sub_cancel, map_div₀, genIdentity_7 c b hb, div_eq_one_iff_eq (by simp)] at this
  rw [(r _ hb).2, this]

theorem trivial (h : ValuationSubringData_28) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : ValuationSubringTranscendentalPair W f Q) (c : SubringResidueFieldUnitData W f) {V₀ : OrderEmbOfFinCondition L W}
    (h₀ : V₀ ∈ isReducedCompleteOrthogonal W f) (d : ∀ V ∈ isReducedCompleteOrthogonal W f, V ≠ V₀ → 2 * V.g - 1 + ν.rangeBound V ≤ (c.E V).degree) (g : V₀.g = 0)
    (e₀ : c.E V₀ = 0) (self : ∀ a ∈ ν.N, ∀ a' ∈ ν.N, a.1 = V₀ → a'.1 = V₀ → a.detLog f = a'.detLog f → a = a') :
    ∃ z ∈ pImpl c.D, (∀ V ∈ isReducedCompleteOrthogonal W f, z ∈ V.V) ∧ V₀.polynomialIdentity z = 1 := by
  have : ∀ O : Subring L, ∃ w : ResidueField W, ∀ a ∈ ν.N, a.1 = V₀ → a.detLog f = O →
      a.2.ev (1 / a.1.polynomialIdentity (c.t (a.detLog f))) = w := fun O => by
    by_cases q : ∃ a ∈ ν.N, a.1 = V₀ ∧ a.detLog f = O
    · obtain ⟨a, n, p, rfl⟩ := q
      exact ⟨_, fun a' n' p' l => by rw [self a' n' a n p' p l]⟩
    · exact ⟨0, fun a n p l => (q ⟨a, n, p, l⟩).elim⟩
  choose w hw using this
  choose! y hy e using fun V (hV : V ∈ isReducedCompleteOrthogonal W f) (q : V ≠ V₀) => separableEqEval h hW c ν.N w hV (d V hV q)
  obtain ⟨x, hx, r⟩ := h.lift K L W hW f m Q ν c {V₀} (by simp [g, e₀]) self d (fun V => if V = V₀ then 1 else y V)
    (twoInProof_5 h hW ν c w (fun V a => by
      split_ifs with q
      · subst q
        exact e₀ ▸ withZeroIff.2 fun _ => by simp
      · exact hy V a q) fun a n => by
      split_ifs with q
      · exact hw _ a n q rfl
      · exact a.2.optionEquivLeftEqAeval (e a.1 (ν.on a n) q a.2 n))
  exact ⟨x, hx, fun V a => (r V a).1, by rw [(r _ h₀).2, ite_eq_left rfl]⟩

theorem residualByPow (h : ValuationSubringData_28) (hW : ∀ q : ℚ, (q : K) ∈ W) (tr : Transcendental K f) (c : SubringResidueFieldUnitData W f) {s : L}
    (u : ∀ V ∈ isReducedCompleteOrthogonal W f, V.V.valuation s = 1) :
    ∃ c' : SubringResidueFieldUnitData W f, c'.D = c.D + natDegreeBound K s ∧ ∀ V, c'.E V = c.E V + natDegreeBound _ (V.polynomialIdentity s) := by
  obtain ⟨_, _, hvImpl, -⟩ := h.basic K L W hW
  obtain ⟨c', -, eD, cardInProof_2⟩ := (h.sections K L W hW f tr).2.2 c ⟨fun _ => s, -natDegreeBound K s, fun V => -natDegreeBound _ (V.polynomialIdentity s),
    fun a n => u _ n, fun R => by rw [Finsupp.neg_apply, valuationIdentityIdentity_3], fun a n => by
      have := (hvImpl a.1).1
      rw [Finsupp.neg_apply, valuationIdentityIdentity_3]⟩ (-1)
  exact ⟨c', by rw [eD, neg_one_zsmul, neg_neg], fun V => by rw [cardInProof_2, neg_one_zsmul, neg_neg]⟩

end NegOneZsmulFilterInsertTheory
open NegOneZsmulFilterInsertTheory

theorem baseInProof_9 (h : ValuationSubringData_28) : LaurentExpansions.LeadInlCarrier := by
  intro K L _ _ _ _ _ _ W hW f m Q ν c b hb _ d d'
  obtain d' | ⟨g, d', self⟩ := d'
  · exact largeImpl h hW ν c hb d d'
  obtain ⟨_, _, hvImpl, -⟩ := h.basic K L W hW
  have : ∀ V : OrderEmbOfFinCondition L W, ∃ y : V.AlgebraicClosureMvPolynomialCarrier, y ≠ 0 ∧ (V = b.1 → c.E V + natDegreeBound _ y = 0) := fun V => by
    by_cases q : V = b.1
    · subst q
      have := (hvImpl b.1).1
      exact (existsSubringClosure h.matrixNeZero g d').imp fun y a => ⟨a.1, fun _ => a.2⟩
    · exact ⟨1, one_ne_zero, fun e => (q e).elim⟩
  choose y y0Impl hy using this
  obtain ⟨s, hs⟩ := (h.closure K L W hW f ν.tr).2.2.2.2.2.2.2.2 y
  have u : ∀ V ∈ isReducedCompleteOrthogonal W f, V.V.valuation s = 1 := fun V a => V.polynomialIdentityIffValuation_2.1 ((hs V a).2.trans_ne (y0Impl V))
  have s0 : s ≠ 0 := fun z => by simpa [z] using u _ hb
  obtain ⟨c', eD, cardInProof_2⟩ := residualByPow h hW ν.tr c u
  obtain ⟨x, hx, r, r'⟩ := NegOneZsmulFilterInsertTheory.trivial h hW ν c' hb (fun V a q => by
    have := (hvImpl V).1
    rw [cardInProof_2, map_add, pderivLeTotalDegree, add_zero]; exact d V a q) g (by rw [cardInProof_2, (hs _ hb).2, hy _ rfl]) self
  have hz : x * s ∈ pImpl c.D := NegOneZsmulFilterInsertTheory.mulMemAdd_2 s0 (withZeroExpLeExpLe eD.le hx)
  have r₁ : ∀ V ∈ isReducedCompleteOrthogonal W f, x * s ∈ V.V := fun V a => V.V.mul_mem x s (r V a) (hs V a).1
  refine ⟨x * s, hz, r₁, ?_⟩
  have := (hvImpl b.1).1
  rw [b.1.polynomialIdentityIdentity (r _ hb) (hs _ hb).1, r', one_mul, (hs _ hb).2, b.2.subtypeIdentity (y0Impl _),
    eq_neg_of_add_eq_zero_left (hy _ rfl), Finsupp.neg_apply, valuationIdentityIdentity_3]

end Arithmetic.FunctionFieldValuations.LaurentExpansions
