import P.PureShimuraBounds.ZariskiClosureBounds.PriorityExample
import P.PureShimuraBounds.ZariskiClosureBounds.AffineHeight

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimuraBounds.K
open MvPolynomial AckLeAckLtAckRightTheory P
variable {R d i j k l : ℕ} {s : Sc} {K α σ : Type} [Field K] [LstSubgroupCondition K α]
theorem mulLeAck_3 (x : ℕ) : 9 * x ≤ ack 5 x := by
  have := @Nat.lt_two_pow_self x
  refine le_trans ?_ ((ack_succ_right_le_ack_succ_left 3 _).trans (ack_succ_right_le_ack_succ_left 4 x))
  rw [ack_three, add_assoc, add_assoc, pow_add]; omega
def cardGt (b : ContainsSpecialLinearImpl R) : Sc := ⟨(ack 5)^[2], R, (ack_mono_right 5).iterate 2,
  fun x b => ((starIdentity_4 1 b).le x b).trans (ack_mono_right 5 (lt_ack_right 5 x).le), b⟩
instance {b : ContainsSpecialLinearImpl R} : mulIdentity (cardGt b) R 0 := ⟨le_rfl⟩
theorem cardGtMvPolynomial (b : ContainsSpecialLinearImpl R) (j : ℕ) (h : j ≤ 9999 := by omega) : (cardGt b).mvPolynomialInProof_3 j ≤ A 1 R := by
  have e : ∀ r c, ack 6 (r + c) = (ack 5)^[c] (ack 6 r) := fun r c => by
    induction c with
    | zero => rfl
    | succ c t => rw [Function.iterate_succ_apply', ← t, ← add_assoc, ack_succ_succ]
  have : 65536 ≤ R := b
  obtain ⟨r, rfl⟩ : ∃ r, R = r + 2 * j := ⟨R - 2 * j, by omega⟩
  exact ((congrFun (Function.iterate_mul _ 2 j) _).ge.trans ((ack_mono_right 5).iterate _
    ((show r + 2 * j ≤ 9 * r by omega).trans ((mulLeAck_3 r).trans (ack_le_ack (by omega) le_rfl))))).trans_eq (e r _).symm
theorem cardGt_22 [CharZero K] {T : intermediateFieldInProof K} (ρ : ∀ w, primePadicAlgCl_2.subalgebraInProof_9 (T.r w)) (c : ∀ w w', primePadicAlgCl_2.Core (T.r w) (T.r w')) (b : ContainsSpecialLinearImpl R) : FInProof T (cardGt b) :=
  ⟨fun _ β _ _ R o p q _ _ _ _ h => have : 65536 ≤ R := o
    primePadicAlgCl_2.existsEqv_2 ρ c (by omega) p q (eqvInProof_4 h ((primePadicAlgCl_2.ackIdentity 4 _ R).trans (ack_mono_right 5
      ((show R + (7 * contDiffAtEqFderiv K β + 14) ≤ 9 * R by omega).trans (mulLeAck_3 R)))))⟩
instance {b : ContainsSpecialLinearImpl R} : FInProof intermediateFieldInProof_2 (cardGt b) := cardGt_22 (T := intermediateFieldInProof_2) (fun _ => primePadicAlgCl_2.subalgebraEqY) (fun _ _ => primePadicAlgCl_2.coreEqY) b
instance {b : ContainsSpecialLinearImpl R} : FInProof intermediateFieldInProof_9 (cardGt b) := cardGt_22 (T := intermediateFieldInProof_9) (fun _ => ForAllDataInProof.subalgebraGt_6) (fun _ _ => unpairPair.sMemEval) b
instance {b : ContainsSpecialLinearImpl R} : FInProof intermediateFieldInProof_21 (cardGt b) := cardGt_22 (T := intermediateFieldInProof_21) (fun w : {O : ValuationSubring ℂ // O ≠ ⊤} => subringInProof_34.pderivGt (v := w.1.valuation))
  (fun w w' : {O : ValuationSubring ℂ // O ≠ ⊤} => subringInProof_34.sMemEval (subringInProof_34.oneLtValuation w.2) (subringInProof_34.oneLtValuation w'.2)) b
theorem containsSpecialLinearIntermediate (b : ContainsSpecialLinearImpl R) (n : ℕ) [h : mulIdentity (cardGt b) n j] (l : j ≤ 9999 := by first | decide | omega) : n ≤ A 1 R := h.le.trans (cardGtMvPolynomial b j l)
theorem addSubmonoidImp (b : ContainsSpecialLinearImpl R) {T : intermediateFieldInProof K} {S : T.W → α → Prop} [h : logDet T (cardGt b) S j] (l : j ≤ 9999 := by first | decide | omega) :
    EqvAddSubmonoidCondition T (A 1 R) S := eqvAddSubmonoid h.h (cardGtMvPolynomial b j l)
theorem polynomialNotForall {φ : α × K → K} (h : addSubmonoidInProof K R φ) {a : α} {z : K} (e : φ (a, z) = 0) (n : ∃ t, φ (a, t) ≠ 0) : SubmoduleMatrixCondition K R a z := fun _ =>
  (h ()).imp fun _ p => ⟨p.1, (p.2 _).symm.trans e, n.imp fun _ u v => u ((p.2 _).trans v)⟩

variable [Fintype σ] [DecidableEq σ]
abbrev subringInProof_17 (σ : Type) (d : ℕ) := σ → Fin (d + 1)
def finsuppAntidiagIffDegree (m : subringInProof_17 σ d) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => m i
theorem injectiveSubring : Function.Injective (finsuppAntidiagIffDegree : subringInProof_17 σ d → _) := fun _ _ h => funext fun i => Fin.ext (DFunLike.congr_fun h i)
def valuationLtOne_3 (c : subringInProof_17 σ d → K) : MvPolynomial σ K := ∑ m, monomial (finsuppAntidiagIffDegree m) (c m)
theorem evalEqSum_3 (x : σ → K) (c : subringInProof_17 σ d → K) : eval x (valuationLtOne_3 c) = ∑ m, c m * ∏ i, x i ^ (m i).1 := by
  simp [valuationLtOne_3, finsuppAntidiagIffDegree, eval_monomial, Finsupp.prod_fintype]
theorem coeffIdentity_27 (c : subringInProof_17 σ d → K) (m) : (valuationLtOne_3 c).coeff (finsuppAntidiagIffDegree m) = c m := by simp [valuationLtOne_3, coeff_sum, coeff_monomial, injectiveSubring.eq_iff]
theorem coeffEqZero_5 (c : subringInProof_17 σ d → K) {μ} (h : μ ∉ Set.range (finsuppAntidiagIffDegree : subringInProof_17 σ d → _)) : (valuationLtOne_3 c).coeff μ = 0 :=
  (coeff_sum _ _ _).trans (Finset.sum_eq_zero fun m _ => (coeff_monomial _ _ _).trans (if_neg fun e => h ⟨m, e⟩))
theorem subringEqP {P : MvPolynomial σ K} (h : P.totalDegree ≤ d) : valuationLtOne_3 (fun m : subringInProof_17 σ d => P.coeff (finsuppAntidiagIffDegree m)) = P := MvPolynomial.ext _ _ fun μ => by
  by_cases q : μ ∈ Set.range (finsuppAntidiagIffDegree : subringInProof_17 σ d → _)
  · obtain ⟨m, rfl⟩ := q; exact coeffIdentity_27 _ m
  · exact (coeffEqZero_5 _ q).trans (by_contra fun n => q ⟨fun i => ⟨μ i, Nat.lt_succ_of_le ((monomial_le_degreeOf i (mem_support_iff.2
      (Ne.symm n))).trans ((degreeOf_le_totalDegree P i).trans h))⟩, Finsupp.ext fun _ => rfl⟩)
theorem totalDegreeLeCard_6 (c : subringInProof_17 σ d → K) : (valuationLtOne_3 c).totalDegree ≤ Fintype.card σ * d := totalDegree_finsetSum_le fun m _ =>
  (totalDegree_monomial_le _ _).trans ((Finsupp.sum_fintype _ _ fun _ => rfl).trans_le
    (Finset.sum_le_card_nsmul _ _ d fun i _ => Nat.le_of_lt_succ (m i).2))
theorem matrixInProof_211 {c : subringInProof_17 σ d → K} (h : ∀ m, IsAlgebraicSubringCondition R (c m)) (l : Fintype.card σ * d ≤ R) : matrixInProof_9 R (valuationLtOne_3 c) := ⟨(totalDegreeLeCard_6 c).trans l, fun μ => by
  by_cases q : μ ∈ Set.range (finsuppAntidiagIffDegree : subringInProof_17 σ d → _)
  · obtain ⟨m, rfl⟩ := q; exact (coeffIdentity_27 c m).symm ▸ h m
  · exact (coeffEqZero_5 c q).symm ▸ subringCard (oneLeR (h 0))⟩
instance valuationSubringInProof.valuationLtOne_3 {f : α → σ → K} {g : α → subringInProof_17 σ d → K} [h : MvPolynomialCarrier_3 K s f i] [h' : MvPolynomialCarrier_3 K s g j] [mulIdentity s (Fintype.card σ) k] [mulIdentity s d l] :
    valuationSubringInProof K s (fun a => eval (f a) (valuationLtOne_3 (g a))) (max (max i j) (max k l) + 9) := by
  have := h.p; have := h'.p
  have : mulIdentity s (contDiffAtEqFderiv K α) i := ⟨h.p.c⟩
  exact valuationSubringInProof.continuousAtGt ⟨subgroupEquivEval s _ _, natDegreeNeEval_2 s _⟩ fun a => evalEqSum_3 _ _
theorem valuationSubringInProof.aevalEqEval {P : MvPolynomial σ K} (p : matrixInProof_9 R P) [mulIdentity s R j] [mulIdentity s (Fintype.card σ) k] (α : Type) [LstSubgroupCondition K α] (f : α → σ → K) (i : ℕ)
    [h : MvPolynomialCarrier_3 K s f i] : valuationSubringInProof K s (fun a => eval (f a) P) (max i (max j k) + 9) := by
  have : mulIdentity s (contDiffAtEqFderiv K α) i := ⟨h.p.c⟩
  have : CsImpl K s (fun m : subringInProof_17 σ R => P.coeff (finsuppAntidiagIffDegree m)) j := ⟨fun m => subringMono (p.2 _) (subgroupEquivEval s _ _)⟩
  have := valuationSubringInProof.valuationLtOne_3 (s := s) (f := f) (g := fun (_ : α) (m : subringInProof_17 σ R) => P.coeff (finsuppAntidiagIffDegree m)) (j := max i j) (h' := ⟨valuationSubringInProof.const⟩)
  exact this.up.continuousAtGt fun a => by rw [subringEqP p.1]
theorem rangeIffLeTrans (b : ContainsSpecialLinearImpl R) (n : Fintype.card σ ≤ R) {P Q : MvPolynomial σ K} (p : matrixInProof_9 R P) (q : matrixInProof_9 R Q) {x : σ → K} {z : K}
    (u : eval x Q ≠ 0) (e : z * eval x Q = eval x P) : SubmoduleMatrixCondition K (A 1 R) x z := by
  have : mulIdentity (cardGt b) (Fintype.card σ) 0 := ⟨n⟩
  have := valuationSubringInProof.aevalEqEval (s := cardGt b) p
  have := valuationSubringInProof.aevalEqEval (s := cardGt b) q
  exact polynomialNotForall (φ := fun a : (σ → K) × K => a.2 * eval a.1 Q - eval a.1 P) (mono (natDegreeNeEval_2 (cardGt b) 30) (cardGtMvPolynomial b 30)) (sub_eq_zero.2 e)
    ⟨z + 1, by rwa [← e, add_mul, one_mul, add_sub_cancel_left]⟩
theorem zeroLocusGt_2 (b : ContainsSpecialLinearImpl R) (n : Fintype.card σ ≤ R) {q : Ideal (MvPolynomial σ ℂ)} (h : q = Ideal.span {f ∈ q | matrixInProof_9 R f}) :
    ElimCardValuationSubringCondition (A 1 R) fun x : σ → ℂ => x ∈ zeroLocus ℂ q := by
  have : mulIdentity (cardGt b) (Fintype.card σ) 0 := ⟨n⟩
  intro _ x _ y e m
  rw [h, zeroLocus_span]
  intro f t
  obtain ⟨P, p, u⟩ := mono (valuationSubringInProof.aevalEqEval (s := cardGt b) t.2 _ id _).h (cardGtMvPolynomial b _ (by decide)) ()
  have := (e P 0 p (C_0 (σ := σ × Unit) (R := ℂ) ▸ matrixMvPolynomial_4 (subringCard (oneLeR (p.2 0))))).1 (((u x).symm.trans (m f t.1)).trans (map_zero _).symm)
  exact (u y).trans (this.trans (map_zero _))
end PureShimuraBounds.K
