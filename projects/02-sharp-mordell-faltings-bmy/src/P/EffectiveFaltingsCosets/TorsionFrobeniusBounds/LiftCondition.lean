module
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.HcardHclos

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial Arithmetic.V.EffectiveForm

namespace LiftCondition_7

variable {σ τ : Type}

theorem boundedDegreeMvPolynomial_15 (a b : σ) : Bounded 2 (X a - X b : MvPolynomial σ ℤ) := by
  obtain ⟨-, -, -, -, hneg, -⟩ := boundedDegree_2 σ σ 1 1 (X b) (X b)
  obtain ⟨-, -, -, -, -, haddImpl, -⟩ := boundedDegree_2 σ σ 1 1 (X a) (-X b)
  rw [sub_eq_add_neg]
  exact haddImpl (ValuationConditionPointCondition.boundedDegreeMvPolynomial a) (hneg (ValuationConditionPointCondition.boundedDegreeMvPolynomial b))

theorem boundedDegreeRename {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) (f : σ → τ) : Bounded g (rename f P) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := boundedDegree_2 σ τ g g P P
  exact h hP f

theorem boundedDegree_3 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded g P) (hQ : Bounded g' Q) :
    Bounded (g + g') (P * Q) := by
  obtain ⟨-, -, -, -, -, -, h, -⟩ := boundedDegree_2 σ σ g g' P Q
  exact h hP hQ

theorem boundedDegree_4 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) (k : ℕ) : Bounded (k * g) (P ^ k) := by
  obtain ⟨-, -, -, -, -, -, -, h, -⟩ := boundedDegree_2 σ σ g g P P
  exact h hP k

theorem boundedDegreeMembership_2 {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (hf : ∀ i ∈ s, Bounded g (f i)) :
    Bounded (g + s.card) (∑ i ∈ s, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := boundedDegree_2 σ τ g g 0 0
  exact (h s f hf).1

theorem aevalIdentity_157 {S : Type} [CommRing S] [inst : Algebra ℤ S] (f : σ → S) (s : σ) :
    @aeval ℤ S σ _ _ inst f (X s) = f s :=
  aeval_X f s

theorem aevalEqA {S : Type} [CommRing S] [inst : Algebra ℤ S] (f : σ → S) (a : ℤ) :
    @aeval ℤ S σ _ _ inst f (C a) = a := by
  rw [aeval_C]
  exact eq_intCast _ a

end LiftCondition_7

theorem liftCondition_14 : LiftCondition_7 := by
  intro G G' hJImpl hT E g R x _ hR hdegImpl hcoefImpl hx
  classical
  have hL : Lift G G' := ClosedConditionDimCondition.lift (i := 0) hJImpl
  have valuationCondition_92 : SizeCalculus.MvPolynomialAlgOfSizeCondition G := hT.1.2.2.2.2.2.2.2.2.1
  let y' : Option E.τ → (RatFunc E.K) := fun o => o.elim RatFunc.X fun j => algebraMap E.K (RatFunc E.K) (E.y j)
  have hind : AlgebraicIndependent ℚ y' := by
    have h0 : AlgebraicIndependent E.K fun _ : PUnit.{1} => (RatFunc.X : (RatFunc E.K)) :=
      algebraicIndependent_unique_type_iff.2 (RatFunc.transcendental_X (K := E.K))
    have h1 := AlgebraicIndependent.sumElim_comp (A := (RatFunc E.K)) E.indep h0
    refine (algebraicIndependent_equiv' ((Equiv.optionEquivSumPUnit E.τ).trans (Equiv.sumComm _ _)) ?_).2 h1
    funext o
    cases o <;> rfl
  let E' : FieldCharZeroCharZeroQuotData := { K := (RatFunc E.K), τ := Option E.τ, y := y', indep := hind }
  let mvPolynomialInProof_57 : Option E.τ ⊕ Fin (g + 1) → Polynomial E.K :=
    Sum.elim (fun o => o.elim Polynomial.X fun j => Polynomial.C (E.y j)) fun i => Polynomial.C (R.coeff i)
  let w : Option E.τ ⊕ Fin (g + 1) → E'.K := Sum.elim y' fun i => algebraMap E.K (RatFunc E.K) (R.coeff i)
  let w' : Option E.τ ⊕ Fin (g + 1) → E.K := Sum.elim (fun o => o.elim x E.y) fun i => R.coeff i
  let h : MvPolynomial (Option E.τ ⊕ Fin (g + 1)) ℤ :=
    ∑ i : Fin (g + 1), X (Sum.inr i) * X (Sum.inl none) ^ (i : ℕ)
  have hw : w = algebraMap (Polynomial E.K) (RatFunc E.K) ∘ mvPolynomialInProof_57 := by
    funext l
    rcases l with (_ | j) | i
    · simp [w, mvPolynomialInProof_57, y', RatFunc.algebraMap_X]
    · simp [w, mvPolynomialInProof_57, y', RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
    · simp [w, mvPolynomialInProof_57, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
  have hw' : w' = Polynomial.evalRingHom x ∘ mvPolynomialInProof_57 := by
    funext l
    rcases l with (_ | j) | i <;> simp [w', mvPolynomialInProof_57]
  have hAevalIdentity_65 : aeval mvPolynomialInProof_57 h = R := by
    simp only [h, mvPolynomialInProof_57, map_sum, map_mul, map_pow, aeval_X, Sum.elim_inl, Sum.elim_inr, Option.elim_none]
    rw [Fin.sum_univ_eq_sum_range (fun i => Polynomial.C (R.coeff i) * Polynomial.X ^ i) (g + 1)]
    conv_rhs => rw [R.as_sum_range' (g + 1) (by omega)]
    simp only [Polynomial.C_mul_X_pow_eq_monomial]
  have key : ∀ f : MvPolynomial (Option E.τ ⊕ Fin (g + 1)) ℤ,
      @aeval ℤ E'.K _ _ _ (Ring.toIntAlgebra E'.K) w f = algebraMap (Polynomial E.K) (RatFunc E.K) (aeval mvPolynomialInProof_57 f) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a => rw [LiftCondition_7.aevalEqA (inst := Ring.toIntAlgebra E'.K)]; simp
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p l hp =>
      rw [map_mul, map_mul, map_mul, hp, LiftCondition_7.aevalIdentity_157 (inst := Ring.toIntAlgebra E'.K), aeval_X,
        congrFun hw l]
      rfl
  have hNeInProof : @aeval ℤ E'.K _ _ _ (Ring.toIntAlgebra E'.K) w h ≠ 0 := by
    rw [key, hAevalIdentity_65]
    exact (map_ne_zero_iff _ (RatFunc.algebraMap_injective (K := E.K))).2 hR
  have key₂ : ∀ (v : Option E.τ → E.K) (P : MvPolynomial (Option E.τ) ℤ),
      @aeval ℤ E'.K (Option E.τ) _ _ (Ring.toIntAlgebra E'.K) (fun o => algebraMap E.K (RatFunc E.K) (v o)) P =
        algebraMap E.K (RatFunc E.K) (aeval v P) := by
    intro v P
    induction P using MvPolynomial.induction_on with
    | C a => rw [LiftCondition_7.aevalEqA (inst := Ring.toIntAlgebra E'.K)]; simp
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p l hp =>
      rw [map_mul, map_mul, map_mul, hp, LiftCondition_7.aevalIdentity_157 (inst := Ring.toIntAlgebra E'.K), aeval_X]
  have hsize : ∀ l, AlgOfSize (2 * g + 2) E'.y (w l) := by
    rintro (o | i)
    · refine ⟨X none - X (some o), fun h0 => ?_, ValuationConditionPointCondition.boundedDegree (by omega) (LiftCondition_7.boundedDegreeMvPolynomial_15 _ _), ?_⟩
      · exact absurd (X_injective (sub_eq_zero.1 h0)) (by simp)
      · simp [w, E']
    · obtain ⟨H, hH0, boundedDegree_138, hAevalIdentity_5⟩ := hcoefImpl (i : ℕ)
      refine ⟨rename (Option.map some) H, fun h0 => hH0 (rename_injective _ (Option.map_injective (Option.some_injective _))
        (h0.trans (map_zero _).symm)), ValuationConditionPointCondition.boundedDegree (by omega) (LiftCondition_7.boundedDegreeRename boundedDegree_138 _), ?_⟩
      rw [aeval_rename]
      have e : ((fun o : Option (Option E.τ) => o.elim (w (Sum.inr i)) E'.y) ∘ Option.map some) =
          fun o : Option E.τ => (algebraMap E.K (RatFunc E.K) (o.elim (R.coeff i) E.y) : E'.K) := by
        funext o
        cases o <;> rfl
      rw [e]
      exact (key₂ (fun o => o.elim (R.coeff i) E.y) H).trans (by rw [hAevalIdentity_5, map_zero])
  have hh : Bounded (2 * g + 2) h := by
    have := LiftCondition_7.boundedDegreeMembership_2 (g := g + 1) (Finset.univ : Finset (Fin (g + 1)))
      (fun i => (X (Sum.inr i) * X (Sum.inl none) ^ (i : ℕ) : MvPolynomial (Option E.τ ⊕ Fin (g + 1)) ℤ))
      fun i _ => ValuationConditionPointCondition.boundedDegree (by have := i.2; omega)
        (LiftCondition_7.boundedDegree_3 (ValuationConditionPointCondition.boundedDegreeMvPolynomial _) (LiftCondition_7.boundedDegree_4 (ValuationConditionPointCondition.boundedDegreeMvPolynomial _) _))
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact ValuationConditionPointCondition.boundedDegree (by omega) this
  obtain ⟨H, hH0, boundedDegree_138, hHs⟩ := valuationCondition_92 E' (2 * g + 2) _ w Sum.inl h rfl hsize hh hNeInProof
  have hspec : Specialises w w' := by
    intro f hf
    rw [key] at hf
    have hf' : aeval mvPolynomialInProof_57 f = 0 := (map_eq_zero_iff _ (RatFunc.algebraMap_injective (K := E.K))).1 hf
    rw [hw', ValuationConditionPointCondition.aevalIdentity_43, hf', map_zero]
  have hzeroImpl : aeval w' h = 0 := by
    rw [hw', ValuationConditionPointCondition.aevalIdentity_43, hAevalIdentity_65]
    simpa using hx
  refine ⟨H, hH0, ValuationConditionPointCondition.boundedDegree ?_ boundedDegree_138, hHs E.K w' hspec hzeroImpl⟩
  have h1 : 2 * g + 2 ≤ G g :=
    le_trans (by nlinarith) ((Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ g + 2)).trans (hJImpl.1.2 g))
  exact hL.le (i := 2) (show G (2 * g + 2) ≤ G^[2] g from hJImpl.1.1 h1) (by norm_num)

end Corollaries.LogCotangent
