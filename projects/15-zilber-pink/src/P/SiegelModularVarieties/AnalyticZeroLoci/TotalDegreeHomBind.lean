import P.PureShimuraBounds.ZariskiClosureBounds.MatrixEqSpan
import P.SiegelModularVarieties.AnalyticZeroLoci.MNePolynomial

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.Z.TransLeTransEqTheory
open MvPolynomial Finset PureShimuraBounds.AckLeAckLtAckRightTheory Matrix
open scoped Classical
variable {α β σ : Type} [LstSubgroupCondition ℂ α] [LstSubgroupCondition ℂ β] [Fintype σ] {R R' N : ℕ} {f g : α → ℂ} {a a' : α} {w w' : intermediateFieldInProof_2.W}

def submoduleSubmodule_2 (R : ℕ) (f : α → ℂ) : Prop := ∃ P, matrixInProof_9 R P ∧ ∀ a, f a = ev a P
theorem submoduleSubmodule_2.mono (h : submoduleSubmodule_2 R f) (l : R ≤ R') : submoduleSubmodule_2 R' f := h.imp fun _ h => ⟨matrixInProof_46 h.1 l, h.2⟩
theorem submoduleSubmodule_2.co (l : 1 ≤ R) (j : LstSubgroupCondition.ι ℂ α) : submoduleSubmodule_2 R fun a : α => LstSubgroupCondition.e a j := ⟨X j, matrixMvPolynomial_2 l j, fun _ => (eval_X j).symm⟩
theorem submoduleSubmodule_2.aevalIff (l : 1 ≤ R) : submoduleSubmodule_2 R fun _ : α => 0 := ⟨C 0, matrixMvPolynomial_4 (subringCard l), fun _ => (eval_C 0).symm⟩
theorem submoduleSubmodule_2.eq (h : submoduleSubmodule_2 R f) (h' : submoduleSubmodule_2 R g) (q : Eqv intermediateFieldInProof_2 R w a w' a') : f a = g a ↔ f a' = g a' := by
  obtain ⟨P, p, e⟩ := h
  obtain ⟨Q, p', e'⟩ := h'
  rw [e a, e a', e' a, e' a']
  exact q P Q p p'
theorem impContainsSpecialLinearGt (coeffEqSign : K.SubringAddSubmonoidCondition) (b : ContainsSpecialLinearImpl R) (n : contDiffAtEqFderiv ℂ α ≤ R) (n' : contDiffAtEqFderiv ℂ β ≤ R) {S : α × β → Prop} (h : ElimCardValuationSubringCondition R S) :
    ElimCardValuationSubringCondition (A 1 R) fun a => ∃ y, S (a, y) := fun w a w' a' q ⟨y, k⟩ => (coeffEqSign α β R b n n' w a w' a' q y).imp fun _ e => h _ _ _ _ e k
variable (n : contDiffAtEqFderiv ℂ α ≤ R) (l : 2 ≤ R)
include n l
theorem submoduleSubmodule_2.mul (h : submoduleSubmodule_2 R f) (h' : submoduleSubmodule_2 R g) : submoduleSubmodule_2 (finrankEqSubmodule^[8] R) fun a => f a * g a :=
  let ⟨P, p, e⟩ := h; let ⟨Q, p', e'⟩ := h'; ⟨P * Q, matrixInProof_99 n p p' l, fun a => (congrArg₂ (· * ·) (e a) (e' a)).trans (map_mul (eval _) P Q).symm⟩
variable (n' : Fintype.card σ ≤ R) {v : α → σ → ℂ} (hvImpl : ∀ j, submoduleSubmodule_2 R (v · j))
include n' hvImpl
theorem submoduleSubmodule_2.ev {T : MvPolynomial σ ℂ} (t : matrixInProof_9 R T) : submoduleSubmodule_2 (finrankEqSubmodule^[28] R) fun a => eval (v a) T := by
  choose P p e using hvImpl
  exact ⟨bind₁ P T, matrixBind n n' l p t, fun a => ((eval₂Hom_bind₁ (RingHom.id ℂ) _ P T).trans
    (congrArg (eval₂Hom (RingHom.id ℂ) · T) (funext fun j => (e j a).symm))).symm⟩
theorem submoduleSubmodule_2.mNePolynomial (k : N ≤ R) {c : α → (σ → Fin (N + 1)) → ℂ} (hc : ∀ m, submoduleSubmodule_2 R (c · m)) :
    submoduleSubmodule_2 (finrankEqSubmodule^[28] R) fun a => eval (v a) (mNePolynomial N (c a)) := by
  choose P p e using hvImpl
  choose Q p' e' using hc
  refine ⟨∑ m, Q m * ∏ j, P j ^ (m j).1, matrixMonomial (R := finrankEqSubmodule^[24] R) (le_trans ?_ (powBoundInProof_27 (k := 1) (by omega) R)) fun m _ =>
    matrixInProof_99 (R := finrankEqSubmodule^[16] R) (n.trans (xLePow_2 _ _)) (matrixInProof_46 (p' m) (xLePow_2 _ _)) (submoduleMemCard (R := finrankEqSubmodule^[8] R) (n.trans (xLePow_2 _ _))
      (n'.trans (xLePow_2 _ _)) fun j _ => ?_) (l.trans (xLePow_2 _ _)), fun a => ?_⟩
  · rw [card_univ, Fintype.card_fun, Fintype.card_fin]; exact derivIdealSheafIterate_pow_le (x := R) (by omega) (by omega)
  · simpa only [prod_const, card_range] using submoduleMemCard n (s := range (m j)) ((card_range _).trans_le (by omega)) fun _ _ => p j
  · simp only [prodGtEqAdd, PureShimuraBounds.ev, map_sum, map_mul, map_prod, map_pow, eval_C, eval_X] at e e' ⊢
    simp only [e, e']
omit n l hvImpl in
theorem mvPolynomialIdentity (he : K.MatrixMvPolynomialCondition_9) (b : ContainsSpecialLinearImpl R) {I : Ideal (MvPolynomial σ ℂ)} (h : I = Ideal.span {f ∈ I | f.totalDegree ≤ R}) (i : σ)
    {B : MvPolynomial σ ℂ} (m : 1 - X i * B ∈ I) : ∃ B, B.totalDegree ≤ A 2 R ∧ 1 - X i * B ∈ I := by
  obtain ⟨k, k1Impl, f, f1, f2⟩ := rangeEqTop {f ∈ I | f.totalDegree ≤ R} fun f m => m.2
  obtain ⟨g, hg⟩ := Ideal.mem_span_range_iff_exists_fun.1 (f2 (h.le m))
  have r := rBound_3 1 R
  have e : ∀ y : Option (Fin k) → MvPolynomial σ ℂ, ((of fun (_ : Unit) (o : Option (Fin k)) => o.elim (X i) f) *ᵥ y) () =
      X i * y none + ∑ j, y (some j) * f j := fun y => by simp [mulVec, dotProduct, mul_comm]
  have e1 : ((of fun (_ : Unit) (o : Option (Fin k)) => o.elim (X i) f) *ᵥ fun o => o.elim B g) () = 1 :=
    (e _).trans ((congrArg _ hg).trans (add_sub_cancel _ _))
  obtain ⟨y, y1Impl, y2⟩ := (he ℂ σ Unit (Option (Fin k)) (A 1 R) (of fun _ o => o.elim (X i) f) (le_trans b r) (n'.trans r) (by
    have := k1Impl.trans (derivIdealSheafIterate_pow_le (x := R) (by omega) (by omega))
    have := idealLeValuationBound (finrankEqSubmodule R)
    rw [Fintype.card_option, Fintype.card_fin]
    exact le_trans (show _ ≤ finrankEqSubmodule (finrankEqSubmodule R) by nlinarith) (powBoundUnfold (k := 2) b)) (by
      rintro _ (_ | j)
      exacts [(totalDegree_X i).trans_le (le_trans (le_trans (by omega) (show 65536 ≤ R from b)) r), (f1 j).2.trans r])).2
    (fun o => o.elim B g) 0 fun _ => (congrArg totalDegree e1).trans_le totalDegree_one.le
  refine ⟨y none, (y2 none).trans_eq ((mul_one _).trans (addIdentity_4 1 1 R)), ?_⟩
  rw [← e1, ← y1Impl, e, add_sub_cancel_left]
  exact sum_mem fun j _ => I.mul_mem_left _ (f1 j).1

end PureShimuraBounds.Z.TransLeTransEqTheory
