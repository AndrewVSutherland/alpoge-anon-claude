import P.FunctionFieldValuations.LaurentExpansions.Points

namespace Arithmetic.FunctionFieldValuations.LaurentExpansions
open AlgebraicFunctionFields.V IsLocalRing WithZero
open scoped Classical
namespace FinsumMemSingletonTwoLtCardTheory
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L} {m : ℕ} {Q : Fin m → valuationSubringInProof K L}

theorem topBound_6 (ν : ValuationSubringTranscendentalPair W f Q) (V : OrderEmbOfFinCondition L W) : ν.rangeBound V ≤ ν.formallySmoothIsLocalRing V := by
  unfold ValuationSubringTranscendentalPair.formallySmoothIsLocalRing; omega

theorem rangeBoundStrictBound (ν : ValuationSubringTranscendentalPair W f Q) (i : Fin m) : ν.rangeBound (ν.logLeLogHeight i).1 < ν.formallySmoothIsLocalRing (ν.logLeLogHeight i).1 := by
  have : 0 < (Finset.univ.filter fun j => (ν.logLeLogHeight j).1 = (ν.logLeLogHeight i).1).card := Finset.card_pos.2 ⟨i, by simp⟩
  unfold ValuationSubringTranscendentalPair.formallySmoothIsLocalRing; omega

variable [IsAlgClosed K] [CharZero K] [submoduleInProof_4 K L]

theorem aevalNeIdeal (h : ValuationSubringData_21) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : ValuationSubringTranscendentalPair W f Q) (factorialBound : 3 < 2 * genusImpl K L + m)
    {V₀ : OrderEmbOfFinCondition L W} (h₀ : V₀ ∈ isReducedCompleteOrthogonal W f) (wt : 2 * V₀.g - 2 + ν.formallySmoothIsLocalRing V₀ ≤ 1) (lt : ν.rangeBound V₀ < ν.formallySmoothIsLocalRing V₀) :
    V₀.g = 0 ∧ ∀ a ∈ ν.N, ∀ a' ∈ ν.N, a.1 = V₀ → a'.1 = V₀ → a.detLog f = a'.detLog f → a = a' := by
  have two := (h.exact K L W hW f m Q ν).2.1
  have logLeFinrank := ν.count
  obtain ⟨b, b', hb, mb', l, hEdge⟩ : ∃ b b' : AnalyticOnNhdSubfieldCondition L W, b.1 = V₀ ∧ b'.1 ∈ isReducedCompleteOrthogonal W f ∧ b.detLog f = b'.detLog f ∧
      b'.1 ≠ V₀ := by
    by_contra! c
    have e := h.connected K L W hW f ν.tr {V₀} (by simpa using h₀) ⟨_, rfl⟩ c
    rw [ValuationSubringTranscendentalPair.formallySmoothIsLocalRing, ValuationSubringTranscendentalPair.rangeBound, Finset.filter_true_of_mem fun b a => show b.1 = V₀ from e.ge (ν.on b a),
      Finset.filter_true_of_mem fun j _ => show (ν.logLeLogHeight j).1 = V₀ from e.ge (ν.hMem_4 j), Finset.card_univ,
      Fintype.card_fin] at wt
    rw [← e, finsum_mem_singleton] at logLeFinrank
    omega
  have ne : b ≠ b' := fun e => hEdge (e ▸ hb)
  obtain ⟨bN, only⟩ := two b b' (hb ▸ h₀) mb' l ne
  unfold ValuationSubringTranscendentalPair.rangeBound at lt
  set A := ν.N.filter fun b => b.1 = V₀
  have iterateAttributeLe : ∀ b, b ∈ A ↔ b ∈ ν.N ∧ b.1 = V₀ := fun b => Finset.mem_filter
  have bAImpl := (iterateAttributeLe b).2 ⟨bN, hb⟩
  have pos := Finset.card_pos.2 ⟨b, bAImpl⟩
  have : 0 ≤ V₀.g := Int.natCast_nonneg _
  refine ⟨by omega, fun c a c' a' p p' q => by_contra fun n => ?_⟩
  have key : ∀ d ∈ ν.N, d.1 = V₀ → b.detLog f = d.detLog f → d = b := fun d x y z =>
    (only d (ν.on d x) z).resolve_right fun e => hEdge (e ▸ y)
  have : 2 < A.card := Finset.two_lt_card.2 ⟨b, bAImpl, c, (iterateAttributeLe _).2 ⟨a, p⟩, c', (iterateAttributeLe _).2 ⟨a', p'⟩,
    fun e => n (e.symm.trans (key c' a' p' (by rw [e]; exact q)).symm),
    fun e => n ((key c a p (by rw [e]; exact q.symm)).trans e), n⟩
  omega

theorem mvPolynomialIdentity (h : ValuationSubringData_21) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : ValuationSubringTranscendentalPair W f Q) (T : ν.ContinuousOnClosedBallCondition) (i : Fin m)
    (c : SubringResidueFieldUnitData W f) (e : ∀ P, AnalyticAtBallCondition ν i P → c.D P = 0) {z : L} (hz : z ∈ pImpl c.D) (hV : z ∈ (ν.logLeLogHeight i).1.V)
    (v : (ν.logLeLogHeight i).2.1 ((ν.logLeLogHeight i).1.polynomialIdentity z) = exp (c.E (ν.logLeLogHeight i).1 (ν.logLeLogHeight i).2)) : SubringCondition_4 (subringInProof_112 ν i) z := by
  obtain ⟨-, -, p3Impl, -, primrecGt⟩ := h.valuationSubringInProof_24 K L W hW f m Q ν T i
  obtain ⟨-, -, -, hb, -⟩ := h.basic K L W hW
  obtain ⟨-, -, le, inv, -⟩ := h.contractInProof K L W hW f ν.tr _ (hb (ν.logLeLogHeight i)).1
  have u := c.unit _ (ν.hMem_4 i)
  have t0 : c.t (subringInProof_112 ν i) ≠ 0 := fun q => by simp [q] at u
  have a : (c.t (subringInProof_112 ν i))⁻¹ ∈ subringInProof_112 ν i := (p3Impl _).2 ⟨(ValuationSubring.valuation_le_one_iff _ _).1 (by simp [u]),
    fun P q => by rw [map_inv₀, P.subtypeIdentity t0, ← q, ← c.specIdentity, e P q]; simp⟩
  have a' := (primrecGt _ a).2.2.1
  rw [(ν.logLeLogHeight i).1.redIdentity_2 u, map_inv₀, (ν.logLeLogHeight i).2.subtypeIdentity ((ν.logLeLogHeight i).1.polynomialIdentityIffValuation_2.2 u), ← c.closed _ (ν.hMem_4 i),
    ← v] at a'
  have m : z ∈ subringInProof_112 ν i := (p3Impl _).2 ⟨hV, fun P q => by simpa [e P q] using withZeroIff.1 hz P⟩
  refine ⟨fun q => by simpa [q, OrderEmbOfFinCondition.polynomialIdentityEqZero] using v.symm, m, inv _ m
    (((ValuationSubring.valuation_le_one_iff _ _).2 (le m)).antisymm (not_lt.1 fun s => ?_))⟩
  exact (((hb _).2 _).2.2.1 s).2.not_ge ((inv_le_one₀ (by simp [v, pos_iff_ne_zero])).1 a')

end FinsumMemSingletonTwoLtCardTheory
open FinsumMemSingletonTwoLtCardTheory

theorem factorialBoundOff (h : ValuationSubringData_21) : LaurentExpansions.SubfieldWittVectorCondition := by
  intro K L _ _ _ _ _ _ W hW f m Q ν T i st factorialBound d C hd hC
  obtain ⟨-, p2, -, primrecGtPair, -⟩ := h.valuationSubringInProof_24 K L W hW f m Q ν T i
  obtain ⟨-, ⟨c₁, D₁, E₁⟩, -⟩ := h.valuationConditionIff K L W hW f m Q ν T d C hd hC
  obtain ⟨⟨c₂, D₂, E₂, E₂'⟩, -⟩ := (h.gEqInl K L W hW f m Q ν).2 _ (ν.hMem_4 i) (ν.off i) (Q i) (ν.centre i).symm
  have add := (h.sections K L W hW f ν.tr).2.2
  obtain ⟨c₃, -, D₃, E₃⟩ := add c₁ c₂ (-1)
  obtain ⟨c, -, D, E⟩ := add c₃ c₃ 15
  have deg : ∀ V ∈ isReducedCompleteOrthogonal W f, (c.E V).degree = 16 * (2 * V.g - 2 + ν.formallySmoothIsLocalRing V - (c₂.E V).degree) := fun V a => by
    simp only [E, E₃, map_add, map_zsmul, E₁ V a, smul_eq_mul]; ring
  have val : ∀ P, c.D P = (16 • (C + ∑ j, mvPolynomialEqAeval (Q j) - mvPolynomialEqAeval (Q i)) : Dv K L) P + 16 * P.valuationIdentity (d f) := fun P => by
    simp only [D, D₃, D₁, D₂, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.sub_apply, valuationIdentityIdentity_3, smul_eq_mul,
      nsmul_eq_mul]
    push_cast; ring
  obtain ⟨z, hz, r, v⟩ := h.valuationSubringInProof_62 K L W hW f m Q ν c _ (ν.hMem_4 i) (ν.off i) (fun V a q => by
    have := st V a
    have := topBound_6 ν V
    rw [deg V a, E₂' V q, map_zero]; omega) (by
    have := st _ (ν.hMem_4 i)
    have lt := rangeBoundStrictBound ν i
    rw [deg _ (ν.hMem_4 i), E₂, Finsupp.degree_single]
    by_cases q : 2 * (ν.logLeLogHeight i).1.g - 2 + ν.formallySmoothIsLocalRing (ν.logLeLogHeight i).1 ≤ 1
    · obtain ⟨g, s⟩ := aevalNeIdeal h hW ν factorialBound (ν.hMem_4 i) q lt
      exact .inr ⟨g, by omega, s⟩
    · exact .inl (by omega))
  have d0 := evalNeZero_4 hd ν.tr
  refine ⟨z * d f ^ 16, withZeroIff.2 fun P => ?_, ?_⟩
  · rw [map_mul, map_pow, P.subtypeIdentity d0, ← exp_nsmul, eq_sub_of_add_eq (val P).symm, sub_eq_add_neg, exp_add]
    exact mul_le_mul' (withZeroIff.1 hz P) (by simp)
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ d0)]
  refine ⟨r, mvPolynomialIdentity h hW ν T i c (fun P q => ?_) hz (r _ (ν.hMem_4 i)) v⟩
  have o : P.valuationIdentity (d f) = -C P := by
    have := (isSeparableMapDivNe hd P (primrecGtPair P q).1).2
    rw [map_sub, Derivation.map_algebraMap, sub_zero] at this
    rw [hC P, neg_neg, valuationSubringInProof.valuationIdentity, this, valuationSubringInProof.valuationIdentity]
  have s : (∑ j, mvPolynomialEqAeval (Q j) : Dv K L) P = mvPolynomialEqAeval (Q i) P := by
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_single i (fun j _ n => Finsupp.single_eq_of_ne' fun e => n (ν.inj ?_)) (by simp)
    exact p2 _ (ν.hMem_4 j) ((ν.centre j).trans (e ▸ q))
  rw [val, Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.add_apply, s, o]
  simp

end Arithmetic.FunctionFieldValuations.LaurentExpansions
