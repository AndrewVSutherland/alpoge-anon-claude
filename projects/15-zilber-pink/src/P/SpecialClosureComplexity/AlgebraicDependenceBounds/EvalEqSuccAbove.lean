import P.SpecialClosureComplexity.AlgebraicDependenceBounds.IsAlgClosedCharZeroCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.AlgebraicCoordinates.H.Y
open MvPolynomial W K Filter
open BaseChangeLmulCharpolyBaseChangeTheory (subringInProof_16)

theorem cardMembership_7 {ι : Type} (s : Finset ι) {d : ι → ℂ} {X : ℝ} (h : ∀ i ∈ s, PowLePowRightOneLeTwoCondition X (d i)) : PowLePowRightOneLeTwoCondition (s.card * X) (∏ i ∈ s, d i) :=
  ⟨IsIntegral.prod _ fun i m => (h i m).1, fun σ => by
    rw [map_prod, norm_prod, Real.exp_nat_mul, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i m => (h i m).2 σ⟩
theorem dMemO {d : ℂ} {X : ℝ} (h : PowLePowRightOneLeTwoCondition X d) (O : ValuationSubring ℂ) : d ∈ O :=
  let ⟨w, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (h.1.tower_top (A := O)); e ▸ w.2
variable {e : ℕ} {q : Fin e → MvPolynomial (Fin e) subringInProof_16} {x : Fin e → ℂ}
abbrev evalEqSuccAbove (q : Fin e → MvPolynomial (Fin e) subringInProof_16) (x : Fin e → ℂ) (i : Fin e) : Polynomial ℂ := (mvPolynomialPolynomial_2 i (q i)).map (ez x)
theorem coeffNeZero_8 {i} (h : ez x (q i) ≠ 0) : (evalEqSuccAbove q x i).coeff 0 ≠ 0 := (evalIdentity_98 _ x).trans_ne h
theorem valueNeZero_49 {i} (h : ez x (q i) ≠ 0) : evalEqSuccAbove q x i ≠ 0 := fun z => coeffNeZero_8 h (by rw [z, Polynomial.coeff_zero])
theorem submoduleMembership_30 {i} (h : ez x (q i) ≠ 0) {r : ℂ} : r ∈ (evalEqSuccAbove q x i).roots ↔ ez (x + Pi.single i r) (q i) = 0 := by
  rw [Polynomial.mem_roots (valueNeZero_49 h), Polynomial.IsRoot, evalIdentity_94]
theorem natDegreeLeTotalDegree_6 (i : Fin e) : (evalEqSuccAbove q x i).natDegree ≤ (q i).totalDegree := Polynomial.natDegree_map_le.trans natDegreeLeTotalDegree_3.1
theorem rootsLeTotalDegree (i : Fin e) : (evalEqSuccAbove q x i).roots.toFinset.card ≤ (q i).totalDegree :=
  (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (natDegreeLeTotalDegree_6 i))
theorem logLeNatAbs (fr : CharZeroIsAlgClosedCondition_8) : LogCondition_5 := fun e n => by
  obtain ⟨c, h1⟩ := yEqElim fr e n
  have p := (((valuationSubringInProof.const (e + 1)).mul (valuationSubringInProof.idImpl.add (valuationSubringInProof.const 2))).mul valuationSubringInProof.idImpl)
  replace p := ((p.add p).add (valuationSubringInProof.const 2)).pow c
  obtain ⟨c', h2⟩ := ((((valuationSubringInProof.idImpl.pow e).mul p).add p).add ((((valuationSubringInProof.const e).mul valuationSubringInProof.idImpl).add (valuationSubringInProof.const 1)).mul valuationSubringInProof.idImpl)).exists
  refine ⟨c', fun κ _ ω j o o' q Q w B hn h => ?_⟩
  obtain ⟨LatticeSubmoduleCondition, placeValuation_2, constantZeroImpl⟩ := h.num
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = _ := ⟨_, rfl⟩
  choose! d d0 hd le using fun f r => h1 κ ω j o o' q Q w B hn h f r X hX
  have xNeZeroIsHomogeneousXNotMem : 0 ≤ X := hX ▸ by positivity
  have valuationLePow : (Q ^ e : ℕ) * X + X + (e * w + 1 : ℕ) * (Q : ℝ) ≤ (Q + B + 2) ^ c' := by
    refine le_trans ?_ ((le_abs_self _).trans (h2 _ (by positivity)))
    have a : (Q : ℝ) ≤ Q + B := le_add_of_nonneg_right constantZeroImpl
    have a' : (w : ℝ) ≤ Q + B := (Nat.cast_le.2 placeValuation_2).trans a
    rw [hX, add_comm B]
    push_cast
    gcongr
  have n0 := fun i => (h.mNePolynomial i).2.1
  have n1 := fun i => (h.mNePolynomial i).1.1
  have n2Impl := fun i => (h.mNePolynomial i).2.2
  clear h h1 hX
  generalize ω ∘ j = x at *
  have toNNRealSubmodule : ∀ i (c : Fin 2), (c : ℕ) - x i ∈ (evalEqSuccAbove q x i).roots := fun i c => (submoduleMembership_30 (n0 i)).2 (n2Impl i _ c (by simp))
  let F := Fintype.piFinset fun i => (evalEqSuccAbove q x i).roots.toFinset
  have mF : ∀ f, f ∈ F ↔ SingleSubmoduleCondition q x f := fun f => Fintype.mem_piFinset.trans (forall_congr' fun i => Multiset.mem_toFinset.trans (submoduleMembership_30 (n0 i)))
  have hz : ∀ s ⊆ F, PowLePowRightOneLeTwoCondition ((Q ^ e : ℕ) * X) (∏ f ∈ s, d f) := fun s l => (cardMembership_7 s fun f m => hd f ((mF f).1 (l m))).imp_right fun u σ =>
    (u σ).trans (by
      gcongr
      exact (Finset.card_le_card l).trans ((Fintype.card_piFinset _).trans_le ((Finset.prod_le_pow_card _ _ _ fun i _ =>
        (rootsLeTotalDegree i).trans (n1 i)).trans_eq (by simp))))
  have sp : ∀ f ∈ F, (∏ f ∈ F, d f) * (ω o / ω o') * (∏ i, f i) ^ w = (∏ f ∈ F.erase f, d f) * (d f * (ω o / ω o' * (∏ i, f i) ^ w)) :=
    fun f m => by rw [← F.prod_erase_mul d m]; ring
  have valuationSubringInProof_2 : ∀ (a : ℂ) i (c : Fin 2), a / (x i - (c : ℕ)) = -(a / ((c : ℕ) - x i)) := fun a i c => by rw [← neg_sub, div_neg]
  refine ⟨∏ f ∈ F, d f, Finset.prod_ne_zero_iff.2 fun f m => d0 f ((mF f).1 m), (hz F le_rfl).imp_right fun u σ => (u σ).trans
    (Real.exp_le_exp.2 (le_trans (by rw [add_assoc]; exact le_add_of_nonneg_right (by positivity)) valuationLePow)), fun O => ?_, fun φ => ?_⟩
  · choose f m k using fun i => (evalEqSuccAbove q x i).roots.toFinset.exists_min_image O.valuation ⟨_, Multiset.mem_toFinset.2 (toNNRealSubmodule i 0)⟩
    replace m := Fintype.mem_piFinset.2 m
    have k : ∀ i, ∀ r ∈ (evalEqSuccAbove q x i).roots, f i / r ∈ O := fun i r u => (O.valuation_le_one_iff _).1 (by
      rw [map_div₀]; exact div_le_one_of_le₀ (k i r (Multiset.mem_toFinset.2 u)) zero_le)
    refine ⟨f, (mF f).1 m, sp f m ▸ mul_mem (dMemO (hz _ (F.erase_subset f)) O) ?_⟩
    refine (by simpa only [one_pow, one_mul] using ·) ((le f ((mF f).1 m)).1 O 1 ?_)
    rintro (_ | ⟨i, l | l⟩) <;> rw [one_mul]
    exacts [one_mem O, coeffMemO (O := O.toSubring) (coeffNeZero_8 (n0 i)) (k i) _, (congrArg (· ∈ O) (valuationSubringInProof_2 _ i l)).mpr (neg_mem (k i _ (toNNRealSubmodule i l)))]
  · choose f m k using fun i => (evalEqSuccAbove q x i).roots.toFinset.exists_min_image (‖φ ·‖) ⟨_, Multiset.mem_toFinset.2 (toNNRealSubmodule i 0)⟩
    replace m := Fintype.mem_piFinset.2 m
    have k : ∀ i, ∀ r ∈ (evalEqSuccAbove q x i).roots, ‖φ (f i / r)‖ ≤ 1 := fun i r u => by
      rw [map_div₀, norm_div]; exact div_le_one_of_le₀ (k i r (Multiset.mem_toFinset.2 u)) (norm_nonneg _)
    refine ⟨f, (mF f).1 m, le_trans ?_ (Real.exp_le_exp.2 valuationLePow)⟩
    have t : (2 : ℝ) ^ Q ≤ Real.exp Q := by
      rw [← Real.exp_one_pow]; exact pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1]) Q
    have t' : 1 ≤ Real.exp Q := Real.one_le_exp (by positivity)
    rw [sp f m, map_mul, norm_mul, add_assoc, Real.exp_add, Real.exp_add, Real.exp_nat_mul (Q : ℝ)]
    refine mul_le_mul ((hz _ (F.erase_subset f)).2 φ) (((le f ((mF f).1 m)).2 φ).trans ?_) (norm_nonneg _) (by positivity)
    gcongr
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 ?_
    rintro (_ | ⟨i, l | l⟩)
    exacts [by simpa using t', (maxBound_3 (coeffNeZero_8 (n0 i)) ((natDegreeLeTotalDegree_6 i).trans (n1 i)) φ (k i) _).trans t,
      (congrArg (‖φ ·‖) (valuationSubringInProof_2 _ i l)).trans_le (by rw [map_neg, norm_neg]; exact (k i _ (toNNRealSubmodule i l)).trans t')]

end PureShimura.AlgebraicCoordinates.H.Y
