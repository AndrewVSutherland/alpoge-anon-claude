import P.PureShimuraBounds.SpreadingOutSubrings.LiePlaceMaxCondition
import P.PureShimuraBounds.ZariskiClosureBounds.OfNatLeTotalDegreeMonomialLe
import P.PureShimuraBounds.ZariskiClosureBounds.BasisAevalMapAlgebraMap

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.AnalyticAtCondition_3
open MvPolynomial ValInvImpTheory K
variable {F : ℕ → ℕ} (mvPolynomialInProof_15 : ContainsSpecialLinearCardCondition_4) (id : ContainsSpecialLinearCardCondition) (fl : ContainsSpecialLinearNcardCondition) (f : ∀ R, A 31 R ≤ F R)
theorem prodLeDegree {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : TotalDegreeCondition a P) (l : a ≤ b) : TotalDegreeCondition b P :=
  ⟨h.1.trans l, fun m => (h.2 m).trans (Int.ofNat_le.2 l)⟩
theorem leRflAddIdentityLe (g : submoduleCompletion F) (R) : A 31 R ≤ casesZero F R := (up (j := 22 + 9) le_rfl).trans (addIdentity_4.ge.trans
  (((ack_mono_right 6).iterate 22 (g.le R)).trans (leRflSuccLe g (by norm_num))))
include mvPolynomialInProof_15 id fl f
theorem evalIdentity_166 : C.CardCondition_64 F := by
  intro R σ B _ _ _ _ ρ b ⟨n, s, d⟩ ι _ a a₀ c h ⟨Q, q, e⟩ v
  choose P p r using h
  obtain ⟨_, k⟩ := logLeFinrank (factorialBound (j := 15) b) (powIdentity_2 n) (S := {P | TotalDegreeCondition (A 15 R) P ∧ aeval ρ P = 0}) fun _ h => h.1
  haveI := Fintype.ofFinite {P : MvPolynomial σ ℤ | TotalDegreeCondition (A 15 R) P ∧ aeval ρ P = 0}
  rw [addIdentity_4, Nat.card_eq_fintype_card] at k
  obtain ⟨N, m, z, l, l', y, t, u⟩ := mvPolynomialEqSum_10 (R := A 19 R) mvPolynomialInProof_15 (factorialBound b) (powIdentity_2 n) (Fintype.card_sum.trans_le (ad b (powIdentity_2 c) k)) (f := Sum.elim P Subtype.val)
    (Sum.forall.2 ⟨fun i => prodLeDegree (p i) (powIdentity_2 le_rfl), fun i => prodLeDegree i.2.1 (up le_rfl)⟩) (prodLeDegree q (powIdentity_2 le_rfl)) fun ξ w => by
      obtain ⟨x, o⟩ := gen b id fl n s d ξ fun P m => w (.inr ⟨P, m⟩)
      rw [← o, ← e]
      exact v x fun i => (congrArg x (r i)).trans ((o _).trans (w (.inl i)))
  have o : A 8 (A 19 R) ≤ F R := (up addIdentity_4.le).trans (f R)
  refine ⟨N, m, z, l.trans o, l'.trans o, fun i => aeval ρ (y (.inl i)), fun i => ⟨_, prodLeDegree (t _) o, rfl⟩, ?_⟩
  have := congrArg (aeval ρ) u
  simp only [map_mul, map_pow, map_natCast, map_sum, map_add, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← r, ← e] at this
  rwa [Finset.sum_eq_zero (s := .univ) (f := fun i => aeval ρ (y (.inr i)) * aeval ρ i.1) fun i _ => mul_eq_zero_of_right _ i.2.2, add_zero] at this
theorem existsMvPolynomialTotalDegree : C.AlgebraMapLocalizationCondition F := by
  intro R σ B _ _ _ _ ρ b ⟨n, s, d⟩ m t N h z e
  choose T p r using h
  obtain rfl : t = fun b => aeval ρ (T b) := funext r
  refine subringMembership s z e (Nat.factorial_pos _) fun L _ w M0 h h' i => ?_
  have n' : Fintype.card (σ ⊕ σ) ≤ A 1 R := Fintype.card_sum.trans_le (ad b (j := 0) n n)
  obtain ⟨_, k⟩ := logLeFinrank (factorialBound (j := 20) b) (up n') (S := {P | TotalDegreeCondition (A 20 R) P ∧ aeval w P = 0}) fun _ h => h.1
  haveI := Fintype.ofFinite {P : MvPolynomial (σ ⊕ σ) ℤ | TotalDegreeCondition (A 20 R) P ∧ aeval w P = 0}
  rw [addIdentity_4, Nat.card_eq_fintype_card] at k
  have q : ∀ P : MvPolynomial σ ℤ, TotalDegreeCondition (A 15 R) P → TotalDegreeCondition (A 20 R) (rename (Sum.inl : σ → σ ⊕ σ) P) ∧ TotalDegreeCondition (A 20 R) (mvPolynomialInProof_44 P) := fun P a =>
    (renameInl_2 (factorialBound b) (powIdentity_2 n) a).imp (prodLeDegree · addIdentity_4.le) (prodLeDegree · addIdentity_4.le)
  obtain ⟨N', j, z', l, -, y, -, u⟩ := mvPolynomialEqSum_10 (R := A 23 R) mvPolynomialInProof_15 (factorialBound b) (up n') k (f := Subtype.val) (b := X (.inr i)) (fun i => prodLeDegree i.2.1 (up le_rfl))
    ((matrixIff_20 (factorialBound b)).2 (AckLeAckLtAckRightTheory.matrixMvPolynomial_2 (coeffEqSupport b (by norm_num)) _)) fun ξ v => (aeval_X _ _).trans (aevalNeElim z e (gen b id fl n s d) ξ
      (fun P a => ⟨v ⟨_, (q P a.1).1, (h P a.2).1⟩, v ⟨_, (q P a.1).2, (h P a.2).2⟩⟩) (fun c => v ⟨_, (q _ (prodLeDegree (p c) (powIdentity_2 le_rfl))).2, h' c⟩) i)
  have := congrArg (aeval w) u
  rw [map_sum, Finset.sum_eq_zero fun i _ => (map_mul _ _ _).trans (mul_eq_zero_of_right _ i.2.2), map_mul, map_natCast, map_pow, aeval_X] at this
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.1 this).resolve_left (ne_zero_of_dvd_ne_zero M0 (Nat.cast_dvd_cast
    (Nat.dvd_factorial z' (l.trans (addIdentity_4.le.trans (f R)))))))

end PureShimuraBounds.AnalyticAtCondition_3
