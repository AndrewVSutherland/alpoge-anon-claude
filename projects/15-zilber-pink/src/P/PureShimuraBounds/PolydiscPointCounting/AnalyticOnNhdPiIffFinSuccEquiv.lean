import P.PureShimuraBounds.PolydiscPointCounting.Tower
import P.PureShimuraBounds.PolydiscPointCounting.ValuationSubringInProofMono
import P.PureShimuraBounds.PolydiscPointCounting.AckAckThree
import P.PureShimuraBounds.PolydiscPointCounting.RowCoordinates2

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolydiscPointCounting.LtSuccIffEvalXTheory
open MvPolynomial Finset Filter Topology
variable {s a a' m r n d R : ℕ} {ζ : V s} {ρ : ℝ} {κ κ' : Type} {F : ℕ → ℕ} {S : Set (V a)}

def mvPolynomialInProof_380 (ζ : V s) (κ : Type) : Set (MvPolynomial κ ℂ) := Set.range (Sum.elim (fun i => C (ζ i)) X)
section
variable {Q : MvPolynomial κ ℂ}
theorem polynomialInProof_4.X (i : κ) : polynomialInProof_4 (mvPolynomialInProof_380 ζ κ) n (X i) := .gen ⟨.inr i, rfl⟩
theorem polynomialInProof_4.asIdealEqP (h : polynomialInProof_4 (mvPolynomialInProof_380 ζ κ) n Q) : Q.totalDegree ≤ 2 ^ n := by
  induction h with
  | gen h => obtain ⟨i | i, rfl⟩ := h <;> simp [Nat.one_le_two_pow]
  | one => simp
  | zero => simp
  | neg _ h => simpa using h
  | add _ _ h k => exact (totalDegree_add _ _).trans (max_le (by omega) (by omega))
  | mul _ _ h k => exact (totalDegree_mul _ _).trans (by omega)
theorem polynomialInProof_4.evalGt_2 (h : polynomialInProof_4 (mvPolynomialInProof_380 ζ κ) n Q) (o : κ) : polynomialInProof_4 (mvPolynomialInProof_380 ζ κ) (2 * n) (pderiv o Q) := by
  classical
  induction h with
  | gen h =>
    obtain ⟨i | i, rfl⟩ := h
    · rw [Sum.elim_inl, pderiv_C]; exact .zero
    · rw [Sum.elim_inr, pderiv_X, Pi.single_apply]; split_ifs; exacts [.one, .zero]
  | one => rw [pderiv_one]; exact .zero
  | zero => rw [map_zero]; exact .zero
  | neg _ h => rw [map_neg]; exact h.neg
  | add _ _ h k => rw [map_add]; exact (h.add k).mono
  | mul p q h k => rw [pderiv_mul]; exact (h.mul q.mono).add (.mul p.mono k)
theorem sumIffAeval {j : ℕ} (h : n ≤ A j R) : 2 ^ 2 ^ (n + 5) ≤ A (j + 1) R := (N.factorialBound n).trans (ValInvImpTheory.addEqAck ▸ ack_mono_right 6 h)
theorem linearIndependentIff {j k : ℕ} (h : n ≤ A j R) (l : k ≤ 32 * 2 ^ n) : k ≤ A (j + 1) R ∧ 2 ^ k ≤ A (j + 1) R :=
  have := (Nat.pow_le_pow_right two_pos (show k ≤ 2 ^ (n + 5) by rw [pow_add]; omega)).trans (sumIffAeval h)
  ⟨k.lt_two_pow_self.le.trans this, this⟩
variable (L : SubmoduleCompletionMvPolynomialData ζ F)
include L
theorem rBound_10 (R : ℕ) : R ≤ F R := (ValInvImpTheory.powIdentity_2 le_rfl).trans (L.grImpl.le R)
theorem liftRange (h : polynomialInProof_4 (mvPolynomialInProof_380 ζ κ) n Q) (l : n ≤ A 8 R) : MvPolynomialAevalCondition_8 ζ (F R) Q := by
  obtain ⟨P, p, e⟩ := h.lift (U := Set.range X)
    (aeval (Sum.elim (fun i => C (ζ i)) X) : MvPolynomial (Fin s ⊕ κ) ℤ →ₐ[ℤ] MvPolynomial κ ℂ).toRingHom
    (by rintro _ ⟨i, rfl⟩; exact ⟨X i, ⟨i, rfl⟩, aeval_X _ i⟩)
  have := linearIndependentIff l (k := 2 ^ n) (by omega)
  exact ⟨P, ⟨p.logHeightLeFinrank_2.1.trans (this.1.trans (L.grImpl.le R)), fun m => (p.logHeightLeFinrank_2.2 m).trans (Nat.cast_le.2 (this.2.trans (L.grImpl.le R)))⟩, e.symm⟩
theorem polynomialMvPolynomial_88 (B : ContainsSpecialLinearImpl R) {Q : MvPolynomial (Option (Fin r)) ℂ} (h : MvPolynomialAevalCondition_8 ζ R Q) (l : r ≤ R) : polynomialInProof_4 (mvPolynomialInProof_380 ζ _) (A 3 (F R)) Q := by
  obtain ⟨P, p, rfl⟩ := h
  have h0 := rBound_10 L R
  have h1 := L.up.1.trans (L.grImpl.mono R.zero_le)
  have h2 : s + (R + 1) ≤ A 1 (F R) := (linearIndependentIff (j := 0) le_rfl (by have := (F R).lt_two_pow_self; change _ ≤ 32 * 2 ^ F R; omega)).1
  have h3 := ValInvImpTheory.finrankEqSubmodule (B.trans h0) (le_add_self.trans h2) h2
  have h4 := ValInvImpTheory.up (k := 1 + 1) h2
  exact ((polynomialInProof_4.logDetEqMax p.1 p.2 (m := s + (R + 1)) (by simpa using l)).polynomialInProof_33
    (aeval (Sum.elim (fun i => C (ζ i)) X) : MvPolynomial (Fin s ⊕ _) ℤ →ₐ[ℤ] MvPolynomial _ ℂ).toRingHom
    (by rintro _ ⟨i, rfl⟩; exact ⟨i, (aeval_X _ i).symm⟩)).mono
    (linearIndependentIff (j := 1 + 1) le_rfl (by have := (A (1 + 1) (F R)).lt_two_pow_self; omega)).1
end

variable {Q : MvPolynomial (Option (Fin r)) ℂ}
theorem evalIdentity_156 (Q : MvPolynomial (Option (Fin r)) ℂ) (p : V r) (y : ℂ) : (ringHomBound Q p).eval y = eval (fun o => o.elim y p) Q := by
  unfold ringHomBound
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]
theorem derivativeEqPderiv (Q : MvPolynomial (Option (Fin r)) ℂ) (p : V r) : (ringHomBound Q p).derivative = ringHomBound (pderiv none Q) p := by
  unfold ringHomBound
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp] <;> ring
theorem valueNeZero_594 (h : Q ≠ 0) {x : V r} (hx : x ∈ RangeIsAlgClosedCondition ρ r) : ∃ x ∈ RangeIsAlgClosedCondition ρ r, ringHomBound Q x ≠ 0 := by_contra fun c => h (by
  refine pEqZero_3 (x := fun o => o.elim 0 x) ?_
  filter_upwards [(isOpenInProof_11.preimage (show Continuous fun (y : Option (Fin r) → ℂ) i => y (some i) by fun_prop)).mem_nhds hx] with y hy
  have := evalIdentity_156 Q (fun i => y (some i)) (y none)
  rw [show ringHomBound Q (fun i => y (some i)) = 0 from by_contra fun e => c ⟨_, hy, e⟩, Polynomial.eval_zero] at this
  exact (congrArg (eval · Q) (funext fun o => by cases o <;> rfl)).trans this.symm)

def subringInProof_2 (S : Set (V a)) : Subalgebra ℂ (S → ℂ) where
  carrier := {f | ∃ F, AnalyticOnNhd ℂ F S ∧ f = fun x => F x.1}
  mul_mem' := by rintro _ _ ⟨F, h, rfl⟩ ⟨G, k, rfl⟩; exact ⟨F * G, h.mul k, rfl⟩
  add_mem' := by rintro _ _ ⟨F, h, rfl⟩ ⟨G, k, rfl⟩; exact ⟨F + G, h.add k, rfl⟩
  algebraMap_mem' c := ⟨fun _ => c, analyticOnNhd_const, rfl⟩
theorem mvPolynomialEqAdjoin {x : V a} (hx : x ∈ RangeIsAlgClosedCondition ρ a) : IsDomain (subringInProof_2 (RangeIsAlgClosedCondition ρ a)) := by
  haveI : Nonempty (RangeIsAlgClosedCondition ρ a) := ⟨⟨x, hx⟩⟩
  haveI : NoZeroDivisors (subringInProof_2 (RangeIsAlgClosedCondition ρ a)) := ⟨by
    rintro ⟨_, F, h, rfl⟩ ⟨_, G, k, rfl⟩ e
    refine or_iff_not_imp_left.2 fun c => Subtype.ext (funext fun y => ?_)
    obtain ⟨x, hx⟩ := Function.ne_iff.1 fun e => c (Subtype.ext e)
    exact isDomainSubring isOpenInProof_11 isPreconnectedInProof_2 x.2 (h x x.2).continuousAt hx k (fun y hy => congrFun (congrArg Subtype.val e) ⟨y, hy⟩) y y.2⟩
  exact NoZeroDivisors.to_isDomain _
def ev (x : S) : subringInProof_2 S →+* ℂ := (Pi.evalRingHom _ x).comp (subringInProof_2 S).val.toRingHom
def starIdentity_3 (γ : Fin r → subringInProof_2 S) : MvPolynomial (Option (Fin r)) ℂ →ₐ[ℂ] Polynomial (subringInProof_2 S) :=
  aeval fun o => o.elim Polynomial.X fun i => Polynomial.C (γ i)
theorem starIdentityEqAlgebraMap (γ : Fin r → subringInProof_2 S) (c : ℂ) : (starIdentity_3 γ).toRingHom (C c) = .C (algebraMap ℂ _ c) := by simp [starIdentity_3, Polynomial.algebraMap_apply]
theorem starIdentityIdentity_6 (γ : Fin r → subringInProof_2 S) : (starIdentity_3 γ).toRingHom (X none) = .X := by simp [starIdentity_3]
theorem starIdentityIdentity_5 (γ : Fin r → subringInProof_2 S) (i : Fin r) : (starIdentity_3 γ).toRingHom (X (some i)) = .C (γ i) := by simp [starIdentity_3]
theorem ringHomCompAssoc (γ : Fin r → subringInProof_2 S) (x : S) (Q : MvPolynomial (Option (Fin r)) ℂ) : (starIdentity_3 γ Q).map (ev x) = ringHomBound Q fun i => ev x (γ i) := by
  unfold ringHomBound starIdentity_3
  induction Q using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C, Polynomial.algebraMap_apply, Polynomial.map_C]; rfl
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]
theorem starIdentityEqEval (γ : Fin r → subringInProof_2 S) (x : S) (b : subringInProof_2 S) : ev x ((starIdentity_3 γ Q).eval b) = (ringHomBound Q fun i => ev x (γ i)).eval (ev x b) := by
  rw [← ringHomCompAssoc, Polynomial.eval_map, Polynomial.eval₂_at_apply]
theorem isAlgebraicAdjoin_2 {γ : Fin r → subringInProof_2 S} {b : subringInProof_2 S} {U : Set (subringInProof_2 S)} (h : polynomialInProof_4 (mvPolynomialInProof_380 ζ _) n Q) (u : ∀ i, algebraMap ℂ _ (ζ i) ∈ U) (v : ∀ i, γ i ∈ U)
    (z : ∀ x, (ringHomBound Q fun i => ev x (γ i)).eval (ev x b) = 0) (x : S) (c : (ringHomBound Q fun i => ev x (γ i)) ≠ 0) : AlgImpl U (8 * 2 ^ n) b := by
  have := (h.polynomialInProof_33 (starIdentity_3 γ).toRingHom (W := insertPolynomial U) (by
    rintro _ ⟨i | _ | i, rfl⟩
    exacts [.inr ⟨_, u i, (starIdentityEqAlgebraMap γ _).symm⟩, .inl (starIdentityIdentity_6 γ), .inr ⟨_, v i, (starIdentityIdentity_5 γ i).symm⟩])).prodGt
  exact ⟨starIdentity_3 γ Q, fun e => c (by rw [← ringHomCompAssoc, e, Polynomial.map_zero]), this.1.trans (by omega), this.2,
    Subtype.ext (funext fun x => (starIdentityEqEval γ x b).trans (z x))⟩

theorem mulIdentityCard : SubringComapIdentityCondition := fun s ζ F R L B a m ρ g h Q la lm hg hh elimMono isAlgebraicIff z ⟨x, hx, c⟩ => by
  classical
  haveI := mvPolynomialEqAdjoin hx
  let ξ : Fin a → subringInProof_2 (RangeIsAlgClosedCondition ρ a) := fun i => ⟨_, (· i), analyticOnNhd_pi_iff.1 analyticOnNhd_id i, rfl⟩
  let γ : Fin m → subringInProof_2 (RangeIsAlgClosedCondition ρ a) := fun i => ⟨_, (g · i), analyticOnNhd_pi_iff.1 hg i, rfl⟩
  let U := Set.range (Sum.elim (fun i => algebraMap ℂ _ (ζ i)) ξ)
  obtain ⟨p, p0, p1, p2, p3Impl⟩ := AlgImpl.towerImpl (U := U) (c := ⟨_, h, hh, rfl⟩) (univ.image γ) _ (forall_mem_image.2 fun i _ => by
      obtain ⟨P, a1, a2, a3⟩ := elimMono i
      obtain ⟨y, hy, c⟩ := valueNeZero_594 a2 hx
      exact isAlgebraicAdjoin_2 (γ := ξ) (polynomialMvPolynomial_88 L B a1 la) (fun i => ⟨.inl i, rfl⟩) (fun i => ⟨.inr i, rfl⟩)
        (fun x => (evalIdentity_156 _ _ _).trans (a3 x x.2)) ⟨y, hy⟩ c)
    (isAlgebraicAdjoin_2 (γ := γ) (polynomialMvPolynomial_88 L B isAlgebraicIff lm) (fun i => .inl ⟨.inl i, rfl⟩) (fun i => .inr (mem_image_of_mem γ (mem_univ i)))
      (fun x => z x x.2) ⟨x, hx⟩ c)
  obtain ⟨P, a1, rfl⟩ := (polynomialInProof_4.traceEqZero p1 p2).lift (U := mvPolynomialInProof_380 ζ _) (starIdentity_3 ξ).toRingHom (by
    rintro _ (rfl | ⟨_, ⟨i | i, rfl⟩, rfl⟩)
    exacts [⟨_, ⟨.inr none, rfl⟩, starIdentityIdentity_6 ξ⟩, ⟨_, ⟨.inl i, rfl⟩, starIdentityEqAlgebraMap ξ _⟩, ⟨_, ⟨.inr (some i), rfl⟩, starIdentityIdentity_5 ξ i⟩])
  have b1Impl : (univ.image γ).card ≤ A 3 (F R) := card_image_le.trans (ValInvImpTheory.powIdentity_2 (by simpa using lm.trans (rBound_10 L R)))
  have b2Impl := (ackBound_7 _ _).trans ((ack_mono_right 6 (linearIndependentIff (j := 3) (R := F R) le_rfl (k := 8 * 2 ^ A 3 (F R) + 2 * (univ.image γ).card)
    (by have := (A 3 (F R)).lt_two_pow_self; omega)).1).trans_eq ValInvImpTheory.addEqAck.symm)
  refine ⟨P, liftRange (R := F R) L a1 (ValInvImpTheory.up (linearIndependentIff b2Impl ?_).1), fun e => p0 (e ▸ map_zero _), fun x hx => ?_⟩
  · generalize (ack 5)^[_] _ = k
    have := k.lt_two_pow_self; omega
  · exact (evalIdentity_156 _ _ _).symm.trans ((starIdentityEqEval ξ ⟨x, hx⟩ ⟨_, h, hh, rfl⟩).symm.trans ((congrArg _ p3Impl).trans (map_zero _)))

theorem eqEmptyOrNonemptyLiftRange (L : SubmoduleCompletionMvPolynomialData ζ F) (B : ContainsSpecialLinearImpl R) {g : V a → V r} {h : V a → ℂ} (la : a ≤ R) (mulMemToSubmodule : r ≤ R) (hg : AnalyticOnNhd ℂ g (RangeIsAlgClosedCondition ρ a))
    (hh : AnalyticOnNhd ℂ h (RangeIsAlgClosedCondition ρ a)) (elimMono : ∀ i, ValuationAlgebraMapCondition ζ R (RangeIsAlgClosedCondition ρ a) (g · i)) (z : (RangeIsAlgClosedCondition ρ a).Nonempty → ∃ Q, MvPolynomialAevalCondition_8 ζ R Q ∧
      (∀ x ∈ RangeIsAlgClosedCondition ρ a, (ringHomBound Q (g x)).eval (h x) = 0) ∧ ∃ x ∈ RangeIsAlgClosedCondition ρ a, ringHomBound Q (g x) ≠ 0) : ValuationAlgebraMapCondition ζ (F (F R)) (RangeIsAlgClosedCondition ρ a) h := by
  rcases (RangeIsAlgClosedCondition ρ a).eq_empty_or_nonempty with e | e
  · exact ⟨1, liftRange L .one (Nat.zero_le _), one_ne_zero, by simp [e]⟩
  · obtain ⟨Q, a1, a2, a3⟩ := z e
    exact mulIdentityCard s ζ F R L B a r ρ g h Q la mulMemToSubmodule hg hh elimMono a1 a2 a3

theorem shift {S Y : Set (V r)} (o : IsOpen S) (u : Y ⊆ S) (y : Y.Nonempty) {f : V r → ℂ} (hf : ∀ x ∈ S, ContinuousAt f x)
    (h : polynomialInProof_4 (mvPolynomialInProof_380 ζ _) n Q) (h0 : Q ≠ 0) (z : ∀ x ∈ S, eval (fun o => o.elim (f x) x) Q = 0) :
    ∃ P, polynomialInProof_4 (mvPolynomialInProof_380 ζ _) (8 * 2 ^ (2 ^ n + 3 + n)) P ∧ (∀ p ∈ Y, (ringHomBound P p).eval (f p) = 0) ∧ ∃ p ∈ Y, ringHomBound P p ≠ 0 := by
  classical
  obtain ⟨w, w1Impl, w2Impl⟩ : ∃ w : Option (Fin r) → ℕ, (∀ i, w i ≤ 2 ^ n) ∧ eval (fun i => (w i : ℂ)) Q ≠ 0 := by_contra fun c =>
    h0 (eq_zero_of_eval_zero_at_prod_finset Q (fun _ => (range (2 ^ n + 1)).image Nat.cast) (fun i => by
      rw [card_image_of_injective _ Nat.cast_injective, card_range]
      exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree Q i).trans h.asIdealEqP)) fun v hvImpl => by
      choose w w1Impl w2Impl using fun i => mem_image.1 (hvImpl i)
      exact by_contra fun e => c ⟨w, fun i => Nat.lt_succ_iff.1 (mem_range.1 (w1Impl i)), by rwa [funext w2Impl]⟩)
  let Φ : MvPolynomial (Option (Fin r)) ℂ →ₐ[ℂ] Polynomial (MvPolynomial (Option (Fin r)) ℂ) := aeval fun o =>
    o.elim (.C (X none)) fun i => .C (X (some i)) + .X * ((w (some i) : Polynomial _) - .C (X (some i)))
  have e : ∀ (y : ℂ) (p : V r) (t : ℂ) P, ((Φ P).map (eval fun o => o.elim y p)).eval t =
      eval (fun o => o.elim y fun i => p i + t * (w (some i) - p i)) P := fun y p t P => by
    induction P using MvPolynomial.induction_on with
    | C a => simp [Φ, Polynomial.algebraMap_apply]
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => rw [map_mul, map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp]; cases i <;> simp [Φ]
  have g : ∀ o, ∀ {k}, polynomialInProof_4 (insertPolynomial (mvPolynomialInProof_380 ζ (Option (Fin r)))) k (.C (X o)) := fun o _ => .gen (.inr ⟨_, ⟨.inr o, rfl⟩, rfl⟩)
  have d := (h.map Φ.toRingHom (W := insertPolynomial (mvPolynomialInProof_380 ζ _)) (m := 2 ^ n + 3) (by
    rintro _ ⟨i | _ | i, rfl⟩
    · exact .gen (.inr ⟨_, ⟨.inl i, rfl⟩, by simp [Φ, Polynomial.algebraMap_apply]⟩)
    · simpa [Φ] using g none
    · simpa [Φ] using (g (some i)).add (.mul (.gen (.inl rfl)) (((polynomialInProof_4.contDiffAtEqFderiv_2 _).mono (w1Impl (some i))).intermediateFieldGt (g (some i)))))).prodGt
  have ex : ∃ k, ∃ p ∈ Y, ringHomBound ((Φ Q).coeff k) p ≠ 0 := by_contra fun c => w2Impl (by
    obtain ⟨p, hp⟩ := y
    have := e (w none) p 1 Q
    rw [show (Φ Q).map _ = 0 from Polynomial.ext fun k => by
      rw [Polynomial.coeff_map, ← evalIdentity_156, show ringHomBound _ p = 0 from by_contra fun e => c ⟨k, p, hp, e⟩]; simp, Polynomial.eval_zero] at this
    exact (congrArg (eval · Q) (funext fun o => by cases o <;> simp)).trans this.symm)
  refine ⟨_, d.2 _, fun p hp => ?_, Nat.find_spec ex⟩
  obtain ⟨W, hW⟩ : ∃ W : Polynomial (MvPolynomial (Option (Fin r)) ℂ), ∀ j, W.coeff j = (Φ Q).coeff (j + Nat.find ex) := by
    induction Nat.find ex with
    | zero => exact ⟨_, fun _ => rfl⟩
    | succ k ih => exact ih.elim fun W h => ⟨W.divX, fun j => by rw [Polynomial.coeff_divX, h, add_right_comm, add_assoc]⟩
  let l : ℂ → V r := fun t i => p i + t * (w (some i) - p i)
  have analyticAtInProof : l 0 = p := funext fun i => by simp [l]
  have l1 : Continuous l := by fun_prop
  have c1 : ContinuousAt (fun t => (W.map (eval fun o => o.elim (f (l t)) p)).eval t) 0 := by
    simp only [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, ← evalIdentity_156]
    exact tendsto_finset_sum _ fun j _ => ContinuousAt.mul
      ((Polynomial.continuous _).continuousAt.comp ((hf p (u hp)).comp_of_eq l1.continuousAt analyticAtInProof)) (by fun_prop)
  have c2 := tendsto_nhds_unique (c1.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))) (tendsto_const_nhds (x := (0 : ℂ)).congr' (by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((o.preimage l1).mem_nhds (show l 0 ∈ S from analyticAtInProof ▸ u hp))] with t t0 ht
    have := (e (f (l t)) p t Q).trans (z _ ht)
    rw [show (Φ Q).map _ = .X ^ Nat.find ex * W.map (eval fun o => o.elim (f (l t)) p) from Polynomial.ext fun k => by
      rw [Polynomial.coeff_X_pow_mul', Polynomial.coeff_map, Polynomial.coeff_map, hW]
      split_ifs with c
      · rw [Nat.sub_add_cancel c]
      · rw [← evalIdentity_156, show ringHomBound _ p = 0 from by_contra fun e => Nat.find_min ex (not_le.1 c) ⟨p, hp, e⟩, Polynomial.eval_zero],
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at this
    exact ((mul_eq_zero.1 this).resolve_left (pow_ne_zero _ t0)).symm))
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, hW, zero_add, analyticAtInProof, ← evalIdentity_156] at c2
  exact c2

theorem lst_4 [Fintype κ] (u : κ → V a → ℂ) {φ : V a → V r} (lc : Fintype.card κ ≤ R) (la : a ≤ R) (mulMemToSubmodule : r ≤ R)
    (analyticAtGtPolynomial : ∀ i, AnalyticOnNhd ℂ (u i) (RangeIsAlgClosedCondition ρ a) ∧ ValuationAlgebraMapCondition ζ R (RangeIsAlgClosedCondition ρ a) (u i)) (pl : ∀ m (f : V a → V m), (∀ i, valuationSubringInProof 1 (RangeIsAlgClosedCondition ρ a) f (u i)) →
      ∀ j i, valuationSubringInProof R (RangeIsAlgClosedCondition ρ a) f fun x => fderiv ℂ (u i) x (Pi.single j 1)) (e : ∀ k, ∃ i, ∀ x ∈ RangeIsAlgClosedCondition ρ a, φ x k = u i x) : Lst ζ R ρ φ :=
  ⟨la, mulMemToSubmodule, _, lc, fun x i => u ((Fintype.equivFin κ).symm i) x, .subringLinearMap fun i => ⟨(analyticAtGtPolynomial _).1, fun j => pl _ _
    (fun i => .totalDegreeEqC ⟨Fintype.equivFin κ i, by simp⟩) j _⟩, fun _ => (analyticAtGtPolynomial _).2, fun k => (e k).elim fun i e => ⟨Fintype.equivFin κ i, by simpa using e⟩⟩
theorem toLexIdentity {f : V a → V m} {f' : V a → V r} {g : V a → ℂ} (n : PrimrecPredEncCondition R (RangeIsAlgClosedCondition ρ a) f) (h : ∀ i, valuationSubringInProof 1 (RangeIsAlgClosedCondition ρ a) f' (f · i))
    (k : valuationSubringInProof 1 (RangeIsAlgClosedCondition ρ a) f g) (j : Fin a) : valuationSubringInProof (1 + R) (RangeIsAlgClosedCondition ρ a) f' fun x => fderiv ℂ g x (Pi.single j 1) :=
  ((k.aevalEqPolynomial isOpenInProof_11 n j).comp h).mono (mul_one _).le

theorem aevalIdentity_5 : IntermediateFieldGeneralType := fun s ζ F R L B a r ρ φ H => by
  have l1 := rBound_10 L R
  have l2Impl := l1.trans (rBound_10 L _)
  have expLeNorm := (rBound_10 L (F (F R))).trans (rBound_10 L _)
  have logLeMul : ∀ k ≤ 32 * 2 ^ A 3 (F R), k ≤ F^[4] R := fun k h => ((ValInvImpTheory.up (linearIndependentIff le_rfl h).1).trans (L.grImpl.le _)).trans expLeNorm
  have addBound_3 : R < 2 ^ A 3 (F R) := (ValInvImpTheory.powIdentity_2 l1).trans_lt Nat.lt_two_pow_self
  have addLePow_2 := (A 3 (F R)).lt_two_pow_self
  have analyticAtGtPolynomial := H.analyticAtGtPolynomial
  have elimMono := H.elimMono
  refine ⟨analyticAtGtPolynomial, fun _ _ => H.mono, fun a' ρ' ψ K u => ?_, fun r' φ' K => ?_, fun r' mulMemToSubmodule h Q decreasingByInProof q => ?_⟩ <;>
    obtain ⟨la, hAnalyticOnNhdPiIff, m, lm, f, n, g, e⟩ := H
  · have hAnalyticAtEqSubmonoid := K.analyticAtGtPolynomial
    have hStarRingAutEqStar := K.elimMono
    obtain ⟨la', -, m', lInProof_3, f', n', g', e'⟩ := K
    have c := analyticOnNhd_pi_iff.1 (n.1.comp hAnalyticAtEqSubmonoid u)
    refine lst_4 (Sum.elim (fun i w => f (ψ w) i) fun i w => f' w i) (logLeMul _ (by simp; omega)) (logLeMul _ (by omega)) (logLeMul _ (by omega))
      ?_ (fun _ f₁ p j => ?_) fun k => (e k).elim fun i e => ⟨.inl i, fun x hx => e _ (u hx)⟩
    · rintro (i | i)
      · refine ⟨c i, eqEmptyOrNonemptyLiftRange L (B.trans l2Impl) (la'.trans l2Impl) (la.trans l2Impl) hAnalyticAtEqSubmonoid (c i)
          (fun i => (hStarRingAutEqStar i).mono l2Impl subset_rfl fun _ _ => rfl) fun y => ?_⟩
        obtain ⟨Q, a1, a2, a3⟩ := g i
        obtain ⟨P, b1Impl, b2Impl, _, ⟨x, hx, rfl⟩, b3Impl⟩ := shift isOpenInProof_11 u.image_subset (y.image ψ)
          (fun x hx => (analyticOnNhd_pi_iff.1 n.1 i x hx).continuousAt) (polynomialMvPolynomial_88 L B a1 la) a2 a3
        exact ⟨P, liftRange L b1Impl (ValInvImpTheory.up (linearIndependentIff (linearIndependentIff (j := 3) le_rfl (by omega)).1 (Nat.mul_le_mul_right _ (by omega))).1), fun x hx => b2Impl _ ⟨x, hx, rfl⟩, x, hx, b3Impl⟩
      · exact ⟨analyticOnNhd_pi_iff.1 n'.1 i, (g' i).mono (l2Impl.trans expLeNorm) subset_rfl fun _ _ => rfl⟩
    · rintro (i | i)
      · refine ((valuationSubringInProof.mprInProof univ fun l _ => (toLexIdentity n' (fun i => p (.inr i)) (.totalDegreeEqC (e' l)) j).mul
          (((n.2 i l).pull u).comp fun i => p (.inl i))).mono (logLeMul _ (by omega))).congr fun x hx => ?_
        have d1 := (n.1 _ (u hx)).differentiableAt
        have d2 := (hAnalyticAtEqSubmonoid x hx).differentiableAt
        refine (fderivIdentity_26 (d1.comp x d2) _ i).symm.trans ?_
        rw [fderiv_comp x d1 d2, ContinuousLinearMap.comp_apply, pi_eq_sum_univ' (fderiv ℂ ψ x (Pi.single j 1)), map_sum,
          Finset.sum_apply]
        exact sum_congr rfl fun l _ => by rw [map_smul, fderivIdentity_26 d2]; rfl
      · exact (toLexIdentity n' (fun i => p (.inr i)) (.existsArithmeticAbelianHeights i) j).mono (logLeMul _ (by omega))
  · obtain ⟨-, hFinrankIdentity_34, m', lInProof_3, f', n', g', e'⟩ := K
    refine lst_4 (Sum.elim (fun i w => f w i) fun i w => f' w i) (logLeMul _ (by simp; omega)) (logLeMul _ (by omega)) (logLeMul _ (by omega))
      ?_ (fun _ f₁ p j => ?_) (Fin.addCases (fun k => (e k).elim fun i e => ⟨.inl i, by simpa using e⟩)
        fun k => (e' k).elim fun i e => ⟨.inr i, by simpa using e⟩)
    · rintro (i | i)
      exacts [⟨analyticOnNhd_pi_iff.1 n.1 i, (g i).mono (l2Impl.trans expLeNorm) subset_rfl fun _ _ => rfl⟩,
        ⟨analyticOnNhd_pi_iff.1 n'.1 i, (g' i).mono (l2Impl.trans expLeNorm) subset_rfl fun _ _ => rfl⟩]
    · rintro (i | i)
      exacts [(toLexIdentity n (fun i => p (.inl i)) (.existsArithmeticAbelianHeights i) j).mono (logLeMul _ (by omega)),
        (toLexIdentity n' (fun i => p (.inr i)) (.existsArithmeticAbelianHeights i) j).mono (logLeMul _ (by omega))]
  · let w : Fin r' → V a → Option (Fin r) → ℂ := fun i x o => o.elim (h x i) (φ x)
    have hAnalyticOnNhdPiIffIdentity := analyticOnNhd_pi_iff.1 decreasingByInProof
    have subringInProof_25 : ∀ i, ∀ x ∈ RangeIsAlgClosedCondition ρ a, ∀ o, AnalyticAt ℂ (w i · o) x := fun i x hx o => by
      cases o
      exacts [hAnalyticOnNhdPiIffIdentity i x hx, analyticOnNhd_pi_iff.1 analyticAtGtPolynomial _ x hx]
    have q0 := fun i => polynomialMvPolynomial_88 L B (q i).1 hAnalyticOnNhdPiIff
    have q2Impl : ∀ i, ∀ x ∈ RangeIsAlgClosedCondition ρ a, eval (w i x) (pderiv none (Q i)) ≠ 0 := fun i x hx => by
      have := ((q i).2 x hx).2
      rwa [derivativeEqPderiv, evalIdentity_156] at this
    have ackBound_6 : ∀ i, AnalyticOnNhd ℂ (fun x => (eval (w i x) (pderiv none (Q i)))⁻¹) (RangeIsAlgClosedCondition ρ a) := fun i x hx =>
      (analyticAtGtMvPolynomial_2 (subringInProof_25 i x hx) _).inv (q2Impl i x hx)
    have submoduleInProof_71 : ∀ i, ValuationAlgebraMapCondition ζ (F (F R)) (RangeIsAlgClosedCondition ρ a) (h · i) := fun i => eqEmptyOrNonemptyLiftRange L B la hAnalyticOnNhdPiIff analyticAtGtPolynomial (hAnalyticOnNhdPiIffIdentity i) elimMono fun ⟨x, hx⟩ =>
      ⟨Q i, (q i).1, fun x hx => ((q i).2 x hx).1, x, hx, fun e => ((q i).2 x hx).2 (by rw [e]; simp)⟩
    have fd := fun i x hx P => hasFDerivAtGtEval (fun o => (subringInProof_25 i x hx o).differentiableAt.hasFDerivAt) P
    refine lst_4 (Sum.elim (fun i x => f x i) (Sum.elim (fun i x => h x i) fun i x => (eval (w i x) (pderiv none (Q i)))⁻¹))
      (logLeMul _ (by simp; omega)) (logLeMul _ (by omega)) (logLeMul _ (by omega)) ?_ (fun _ f₁ p j => ?_) fun k => ⟨.inr (.inl k), fun _ _ => rfl⟩
    · rintro (i | i | i)
      · exact ⟨analyticOnNhd_pi_iff.1 n.1 i, (g i).mono (l2Impl.trans expLeNorm) subset_rfl fun _ _ => rfl⟩
      · exact ⟨hAnalyticOnNhdPiIffIdentity i, (submoduleInProof_71 i).mono expLeNorm subset_rfl fun _ _ => rfl⟩
      · have eeImpl : ∀ x y, (ringHomBound (X none * rename (fun o => some ((_root_.finSuccEquiv r).symm o)) (pderiv none (Q i)) - 1)
            fun k => w i x (_root_.finSuccEquiv r k)).eval y = y * eval (w i x) (pderiv none (Q i)) - 1 := fun x y => by
          rw [evalIdentity_156, map_sub, map_mul, eval_X, eval_rename, map_one]
          exact congrArg (y * eval · _ - 1) (funext fun o => by simp)
        refine ⟨ackBound_6 i, eqEmptyOrNonemptyLiftRange L (B.trans l2Impl) (g := fun x k => w i x (_root_.finSuccEquiv r k)) (la.trans l2Impl)
          ((ValInvImpTheory.up (linearIndependentIff (j := 3) le_rfl (by omega)).1).trans (L.grImpl.le _)) (analyticOnNhd_pi_iff.2 fun k x hx => subringInProof_25 i x hx _) (ackBound_6 i)
          (fun k => ?_) fun ⟨x, hx⟩ => ⟨X none * rename (fun o => some ((_root_.finSuccEquiv r).symm o)) (pderiv none (Q i)) - 1,
            liftRange L (((polynomialInProof_4.X none).mul (((q0 i).evalGt_2 none).polynomialInProof_33
            (rename fun o => some ((_root_.finSuccEquiv r).symm o)).toRingHom ?_)).intermediateFieldGt .one)
            (ValInvImpTheory.up (linearIndependentIff (j := 3) le_rfl (by omega)).1), fun x hx => (eeImpl x _).trans
              (sub_eq_zero.2 (inv_mul_cancel₀ (q2Impl i x hx))), x, hx, fun c => by
                have := (eeImpl x 0).symm.trans (congrArg (Polynomial.eval 0) c)
                simp at this⟩⟩
        · cases _root_.finSuccEquiv r k
          exacts [submoduleInProof_71 i, (elimMono _).mono l2Impl subset_rfl fun _ _ => rfl]
        · rintro _ ⟨i | i, rfl⟩
          exacts [⟨.inl i, by simp⟩, ⟨.inr (some ((_root_.finSuccEquiv r).symm i)), by simp⟩]
    · have finrankEqSubmodule : ∀ i o, valuationSubringInProof 1 (RangeIsAlgClosedCondition ρ a) f₁ (w i · o) := fun i o => by
        cases o
        exacts [p (.inr (.inl i)), (valuationSubringInProof.totalDegreeEqC (e _)).comp fun i => p (.inl i)]
      have hInlIdentity_11 := fun l => toLexIdentity n (fun i => p (.inl i)) (.totalDegreeEqC (e l)) j
      have primrecGtUnpair_2 : ∀ i, valuationSubringInProof (1 + (2 ^ A 3 (F R) * 1 + (1 + R))) (RangeIsAlgClosedCondition ρ a) f₁ fun x => fderiv ℂ (h · i) x (Pi.single j 1) := fun i =>
        ((p (.inr (.inr i))).mul (valuationSubringInProof.mprInProof univ fun l _ => (valuationSubringInProof.aevalEqEval ((pderivLtTotalDegree _ (some l)).trans (q0 i).asIdealEqP) (finrankEqSubmodule i)).mul (hInlIdentity_11 l))).existsCharZeroIsAlgClosed.congr
          fun x hx => by
          have := congrArg (· (Pi.single j 1)) ((fd i x hx (Q i)).unique ((hasFDerivAt_const 0 x).congr_of_eventuallyEq
            (mem_of_superset (isOpenInProof_11.mem_nhds hx) fun y hy => (evalIdentity_156 _ _ _).symm.trans ((q i).2 y hy).1)))
          simp only [Fintype.sum_option, ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply,
            ContinuousLinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.zero_apply] at this
          rw [← mul_neg]
          exact (eq_inv_mul_iff_mul_eq₀ (q2Impl i x hx)).2 (eq_neg_of_add_eq_zero_left this)
      rintro (i | i | i)
      · exact (toLexIdentity n (fun i => p (.inl i)) (.existsArithmeticAbelianHeights i) j).mono (logLeMul _ (by omega))
      · exact (primrecGtUnpair_2 i).mono (logLeMul _ (by omega))
      · refine ((((p (.inr (.inr i))).pow 2).existsCharZeroIsAlgClosed.mul (valuationSubringInProof.mprInProof univ fun o _ =>
          (valuationSubringInProof.aevalEqEval ((pderivLtTotalDegree _ o).trans ((pderivLtTotalDegree _ none).trans (q0 i).asIdealEqP)) (finrankEqSubmodule i)).mul
            (g' := fun x => fderiv ℂ (w i · o) x (Pi.single j 1)) (d' := 1 + (2 ^ A 3 (F R) * 1 + (1 + R))) ?_)).mono
              (logLeMul _ (by omega))).congr fun x hx => ?_
        · cases o
          exacts [primrecGtUnpair_2 i, (hInlIdentity_11 _).mono (by omega)]
        · refine (congrArg (· (Pi.single j 1)) ((hasDerivAt_inv (q2Impl i x hx)).comp_hasFDerivAt x (fd i x hx _)).fderiv).trans ?_
          simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, smul_eq_mul, Sum.elim_inr, inv_pow]

end PureShimuraBounds.PolydiscPointCounting.LtSuccIffEvalXTheory
