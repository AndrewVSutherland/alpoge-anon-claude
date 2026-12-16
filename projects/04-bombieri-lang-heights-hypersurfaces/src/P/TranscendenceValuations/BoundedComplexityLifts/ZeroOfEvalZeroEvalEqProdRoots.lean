import P.TranscendenceValuations.BoundedComplexityLifts.Grp
import P.TranscendenceValuations.BoundedComplexityLifts.FiniteDimensionalFinrankCondition
import P.TranscendenceValuations.BoundedComplexityLifts.AevalRenameCardEqFintypeCard
set_option autoImplicit false
open FunctionFieldHeights GrpAlgebraicClosureTheory EquationIffNonsingularOfEventuallyTheory EffectiveEliminationInputs.EffectiveForm
open MvPolynomial (aeval optionEquivLeft)
open EffectiveElimination.B.Z (boundedDegree_10 boundedDegreeOptionEquivLeft_2 optionEquivLeftEqAeval_5)
noncomputable section

namespace GrpLeadingCoeffNeZeroTheory.ZeroOfEvalZeroRootsMapTheory
variable {Ω : Type} [Field Ω] [Algebra AlgebraicNumbersImpl Ω] {O : ValuationSubring Ω} {u u' : Ω} {c c' : AlgebraicNumbersImpl} {p : Polynomial Ω} {p' : Polynomial AlgebraicNumbersImpl}
def subringInProof_13 (O : ValuationSubring Ω) (u : Ω) (c : AlgebraicNumbersImpl) : Prop := O.valuation (u - algebraMap AlgebraicNumbersImpl Ω c) < 1
omit [Algebra AlgebraicNumbersImpl Ω] in
theorem smImpl (h : O.valuation u < 1) (h' : O.valuation u' ≤ 1) : O.valuation (u * u') < 1 := by
  rw [map_mul]; exact (mul_le_of_le_one_right' h').trans_lt h
omit [Algebra AlgebraicNumbersImpl Ω] in
theorem mvPolynomialIdentity (p0 : p ≠ 0) (h : ∀ i ∈ p.support, O.valuation (p.coeff i) = 1) (e : p.eval u = 0) (u0 : u ≠ 0) :
    O.valuation u = 1 := by_contra fun n => by
  have v0 : 0 < O.valuation u := (Valuation.pos_iff _).2 u0
  obtain ⟨j, hj, m⟩ := p.support.exists_max_image (fun i => O.valuation u ^ i) (Polynomial.support_nonempty.2 p0)
  have t : ∀ i ∈ p.support, O.valuation (p.coeff i * u ^ i) = O.valuation u ^ i := fun i s => by rw [map_mul, map_pow, h i s, one_mul]
  have := O.valuation.map_sum_eq_of_lt (f := fun i => p.coeff i * u ^ i) hj fun i s => by
    obtain ⟨a, b⟩ := Finset.mem_sdiff.1 s
    rw [t i a, t j hj]
    exact (m i a).lt_of_ne fun q => b (Finset.mem_singleton.2 (pow_right_injective₀ v0 n q))
  rw [Polynomial.eval_eq_sum, Polynomial.sum] at e
  rw [e, t j hj, map_zero] at this
  exact (pow_pos v0 j).ne this
omit [Algebra AlgebraicNumbersImpl Ω] in
theorem aevalIdentity_5 (sp : p.Splits) (h : ∀ z ∈ p.roots, 1 ≤ O.valuation (u - z)) (l : O.valuation (u' - u) ≤ 1) :
    O.valuation (p.eval u') ≤ O.valuation (p.eval u) := by
  rw [sp.eval_eq_prod_roots, sp.eval_eq_prod_roots, map_mul, map_mul, map_multiset_prod, map_multiset_prod, Multiset.map_map,
    Multiset.map_map]
  refine mul_le_mul' le_rfl (Multiset.prod_map_le_prod_map _ _ fun z m => ?_)
  have := O.valuation.map_add_le (l.trans (h z m)) le_rfl
  rwa [sub_add_sub_cancel] at this
theorem add (h : subringInProof_13 O u c) (h' : subringInProof_13 O u' c') : subringInProof_13 O (u + u') (c + c') := by
  unfold subringInProof_13; rw [map_add, add_sub_add_comm]; exact O.valuation.map_add_lt h h'
theorem self (c : AlgebraicNumbersImpl) : subringInProof_13 O (algebraMap AlgebraicNumbersImpl Ω c) c := by simp [subringInProof_13]
theorem valuationLtOne_3 (h : ∀ i, subringInProof_13 O (p.coeff i) (p'.coeff i)) (l : O.valuation u ≤ 1) :
    O.valuation (p.eval u - (p'.map (algebraMap AlgebraicNumbersImpl Ω)).eval u) < 1 := by
  rw [← Polynomial.eval_sub, Polynomial.eval_eq_sum_range]
  exact O.valuation.map_sum_lt one_ne_zero fun i _ => smImpl (by rw [Polynomial.coeff_sub, Polynomial.coeff_map]; exact h i)
    (by rw [map_pow]; exact pow_le_one' l i)
theorem polynomialEqMvPolynomial (c : AlgebraicNumbersImpl) : (p'.map (algebraMap AlgebraicNumbersImpl Ω)).eval (algebraMap AlgebraicNumbersImpl Ω c) = algebraMap AlgebraicNumbersImpl Ω (p'.eval c) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
section
variable (coeffEqSupport : ∀ c, algebraMap AlgebraicNumbersImpl Ω c ∈ O)
include coeffEqSupport
theorem le1Impl (c : AlgebraicNumbersImpl) : O.valuation (algebraMap AlgebraicNumbersImpl Ω c) ≤ 1 := (O.valuation_le_one_iff _).2 (coeffEqSupport c)
theorem valuationEqOne_5 (h : c ≠ 0) : O.valuation (algebraMap AlgebraicNumbersImpl Ω c) = 1 := (le1Impl coeffEqSupport c).antisymm (not_lt.1 fun l => by
  have := smImpl l (le1Impl coeffEqSupport c⁻¹)
  rw [← map_mul, mul_inv_cancel₀ h, map_one, map_one] at this
  exact this.false)
theorem le (h : subringInProof_13 O u c) : O.valuation u ≤ 1 := by
  have := O.valuation.map_add_le (le_of_lt h) (le1Impl coeffEqSupport c)
  rwa [sub_add_cancel] at this
theorem ackMembership (h : subringInProof_13 O u c) (n : c ≠ 0) : O.valuation u = 1 :=
  (O.valuation.map_eq_of_sub_lt (lt_of_lt_of_eq h (valuationEqOne_5 coeffEqSupport n).symm)).trans (valuationEqOne_5 coeffEqSupport n)
theorem mul (h : subringInProof_13 O u c) (h' : subringInProof_13 O u' c') : subringInProof_13 O (u * u') (c * c') := by
  unfold subringInProof_13
  rw [show u * u' - algebraMap AlgebraicNumbersImpl Ω (c * c') = (u - algebraMap AlgebraicNumbersImpl Ω c) * u' + (u' - algebraMap AlgebraicNumbersImpl Ω c') * algebraMap AlgebraicNumbersImpl Ω c by
    rw [map_mul]; ring]
  exact O.valuation.map_add_lt (smImpl h (le coeffEqSupport h')) (smImpl h' (le1Impl coeffEqSupport c))
theorem fderivIdentity (h : subringInProof_13 O u c) (n : c ≠ 0) : subringInProof_13 O u⁻¹ c⁻¹ := by
  have e := ackMembership coeffEqSupport h n
  have u0 : u ≠ 0 := by rintro rfl; simp at e
  have c0 := (map_ne_zero (algebraMap AlgebraicNumbersImpl Ω)).2 n
  unfold subringInProof_13
  rw [show u⁻¹ - algebraMap AlgebraicNumbersImpl Ω c⁻¹ = (u - algebraMap AlgebraicNumbersImpl Ω c) * -(u⁻¹ * algebraMap AlgebraicNumbersImpl Ω c⁻¹) by rw [map_inv₀]; field_simp; ring]
  exact smImpl h (by rw [Valuation.map_neg, map_mul, map_inv₀, e, inv_one, one_mul]; exact le1Impl coeffEqSupport _)
theorem valuationStrictBound {R κ : Type} [CommRing R] {_ : Algebra R AlgebraicNumbersImpl} {_ : Algebra R Ω} (e : ∀ a, algebraMap R Ω a = algebraMap AlgebraicNumbersImpl Ω (algebraMap R AlgebraicNumbersImpl a))
    {w : κ → Ω} {ξ : κ → AlgebraicNumbersImpl} (h : ∀ l, subringInProof_13 O (w l) (ξ l)) (P : MvPolynomial κ R) : subringInProof_13 O (aeval w P) (aeval ξ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, e]; exact self _
  | add p q hp hq => rw [map_add, map_add]; exact add hp hq
  | mul_X p i hp => rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]; exact mul coeffEqSupport hp (h i)
theorem idealMvPolynomial {κ : Type} {_ : Algebra ℤ AlgebraicNumbersImpl} {_ : Algebra ℤ Ω} {w : κ → Ω} {ξ : κ → AlgebraicNumbersImpl} (h : ∀ l, subringInProof_13 O (w l) (ξ l)) (P : MvPolynomial κ ℤ) :
    subringInProof_13 O (aeval w P) (aeval ξ P) := valuationStrictBound coeffEqSupport (fun a => by rw [eq_intCast, eq_intCast, map_intCast]) h P
theorem evalIdentity_12 (h : ∀ i, subringInProof_13 O (p.coeff i) (p'.coeff i)) (c : AlgebraicNumbersImpl) : subringInProof_13 O (p.eval (algebraMap AlgebraicNumbersImpl Ω c)) (p'.eval c) := by
  have := valuationLtOne_3 h (le1Impl coeffEqSupport c)
  rwa [polynomialEqMvPolynomial] at this
theorem pNeNatDegree (h : ∀ i, subringInProof_13 O (p.coeff i) (p'.coeff i)) (n : p' ≠ 0) (e : p.eval u = 0) (l : O.valuation u ≤ 1) : ∃ c, subringInProof_13 O u c :=
  by_contra fun m => by
  obtain ⟨c, hc⟩ := not_forall.1 (mt (Polynomial.zero_of_eval_zero p') n)
  have a := valuationLtOne_3 h l
  have b := aevalIdentity_5 (O := O) (u := u) ((IsAlgClosed.splits p').map (algebraMap AlgebraicNumbersImpl Ω)) (fun z s => by
    rw [(IsAlgClosed.splits p').roots_map] at s
    obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 s
    exact not_lt.1 fun v => m ⟨c, v⟩) (O.valuation.map_sub_le (le1Impl coeffEqSupport c) l)
  rw [e, zero_sub, Valuation.map_neg] at a
  rw [polynomialEqMvPolynomial, valuationEqOne_5 coeffEqSupport hc] at b
  exact a.not_ge b
theorem lift [IsAlgClosed Ω] (h : ∀ i, subringInProof_13 O (p.coeff i) (p'.coeff i)) (n : p' ≠ 0) (e : p'.eval c = 0) : ∃ z, p.eval z = 0 ∧ subringInProof_13 O z c :=
  by_contra fun m => by
  obtain ⟨c', hc⟩ := not_forall.1 (mt (Polynomial.zero_of_eval_zero p') n)
  have a := evalIdentity_12 coeffEqSupport h c
  have b := aevalIdentity_5 (O := O) (IsAlgClosed.splits p) (fun z s => not_lt.1 fun v => m ⟨z, Polynomial.isRoot_of_mem_roots s,
    (O.valuation.map_sub_swap _ _).trans_lt v⟩) (O.valuation.map_sub_le (le1Impl coeffEqSupport c') (le1Impl coeffEqSupport c))
  rw [subringInProof_13, e, map_zero, sub_zero] at a
  rw [ackMembership coeffEqSupport (evalIdentity_12 coeffEqSupport h c') hc] at b
  exact a.not_ge b
end

theorem val : FiniteDimensionalFinrankCondition_2 := fun Ω τ _ _ _ _ G M => by
  have k : ∀ {u c}, subringInProof_13 M.O u c → M.SrcCompatAevalIffTgtData u ∧ M.val u = c := fun h => by
    obtain rfl := M.spec _ _ h
    exact ⟨h, rfl⟩
  refine ⟨fun g u l ⟨_, H, h0, hb, he⟩ => ?_, fun κ w h => ⟨fun P => k (valuationStrictBound M.coeffEqSupport (fun _ => rfl) h P), fun P => k (idealMvPolynomial M.coeffEqSupport h P)⟩,
    fun u h n => k (fderivIdentity M.coeffEqSupport h n), fun p p' c h n e => (lift M.coeffEqSupport (fun i => (h i).2 ▸ (h i).1) n e).imp fun z v => ⟨v.1, k v.2⟩⟩
  obtain rfl | u0 := eq_or_ne u 0
  · exact ⟨(k (c := 0) (by simp [subringInProof_13])).1, fun _ => rfl⟩
  rw [← optionEquivLeftEqAeval_5, Polynomial.eval₂_eq_eval_map] at he
  replace h0 := Polynomial.leadingCoeff_ne_zero.2 ((map_ne_zero_iff _ (optionEquivLeft ℤ τ).injective).2 h0)
  replace hb := fun j => boundedDegree_10 (boundedDegreeOptionEquivLeft_2 hb j) l
  generalize optionEquivLeft ℤ τ H = q at he h0 hb
  have ne : ∀ j, q.coeff j ≠ 0 → aeval (fun t => M.val (M.y t)) (q.coeff j) ≠ 0 := fun j n e => M.gen ⟨_, n, hb j, e⟩
  have un : ∀ j, q.coeff j ≠ 0 → M.O.valuation (aeval M.y (q.coeff j)) = 1 := fun j n => ackMembership M.coeffEqSupport (idealMvPolynomial M.coeffEqSupport M.pt _) (ne j n)
  have v := mvPolynomialIdentity (O := M.O) (fun e => by
    have a := un _ h0
    have b : aeval M.y (q.coeff q.natDegree) = 0 := (Polynomial.coeff_map _ _).symm.trans (congrArg (Polynomial.coeff · _) e)
    rw [b, map_zero] at a
    exact zero_ne_one a) (fun i s => (congrArg _ (Polynomial.coeff_map _ _)).trans
      (un i (Polynomial.mem_support_iff.1 (Polynomial.support_map_subset _ _ s)))) he u0
  obtain ⟨c, hc⟩ := pNeNatDegree (p' := q.map (aeval (fun t => M.val (M.y t)) : _ →ₐ[ℤ] AlgebraicNumbersImpl)) M.coeffEqSupport (fun i => by
    rw [Polynomial.coeff_map, Polynomial.coeff_map]; exact idealMvPolynomial M.coeffEqSupport M.pt _)
    (fun e => ne _ h0 ((Polynomial.coeff_map _ _).symm.trans (congrArg (Polynomial.coeff · _) e))) he v.le
  refine ⟨(k hc).1, fun e => ?_⟩
  rw [subringInProof_13, ← (k hc).2, e, map_zero, sub_zero, v] at hc
  exact hc.false.elim
end GrpLeadingCoeffNeZeroTheory.ZeroOfEvalZeroRootsMapTheory
