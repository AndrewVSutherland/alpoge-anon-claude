module
public import P.EffectiveVojtaInequality.SizeCalculusRules.Count

@[expose] public section

namespace Arithmetic.V.EffectiveForm.SizeCalculus
open MvPolynomial

private theorem boundedDegree {σ : Type} {e e' : ℕ} (hee : e ≤ e') {P : MvPolynomial σ ℤ} (hP : Bounded e P) :
    Bounded e' P :=
  ⟨hP.1.trans hee, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hee)⟩

private theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {e e' : ℕ} (hee : e ≤ e')
    (hx : AlgOfSize e y x) : AlgOfSize e' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, boundedDegree hee hb, hz⟩

private theorem boundedDegreeMvPolynomial_107 {σ : Type} (i : σ) : Bounded 1 (X i : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X], ?_⟩
  classical
  rw [support_X, Finset.sum_singleton, coeff_X]
  norm_num

private theorem bLePow_3 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : G b ≤ G^[99] b := by
  have hlt : ∀ c, c ≤ G c := fun c => by
    have hpowImpl : c + 2 < (c + 2) ^ (c + 2) := Nat.lt_pow_self (by omega)
    have hgood := hG.2 c
    omega
  have hn : ∀ n, b ≤ G^[n] b := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (hlt _)
  rw [Function.iterate_succ_apply']
  exact hG.1 (hn 98)

theorem hcardCardPosIff : LiftSpanCondition_3 := by
  classical
  intro G G' hL finrankLog_3 arithmeticAllDegreesForm g ι F _ _ _ T ρ x hcard hρ hx l
  have hg : 1 ≤ g := (Fintype.card_pos_iff.mpr ⟨l⟩).trans_le hcard
  have hb : ∀ o : Option ι, Bounded g
      (o.elim (X l) fun i => if i ∈ T then X i else ρ i : MvPolynomial ι ℤ) := by
    rintro (_ | i)
    · exact boundedDegree hg (boundedDegreeMvPolynomial_107 l)
    · by_cases hi : i ∈ T
      · simpa [hi] using boundedDegree hg (boundedDegreeMvPolynomial_107 i)
      · simpa [hi] using hρ i hi
  have key := finrankLog_3 ι F T ρ x (X l) (G g) hx (arithmeticAllDegreesForm g ι _ hcard hb)
  rw [aeval_X] at key
  exact algOfSize ((bLePow_3 hL.1 g).trans (hL.2 g)) key

end Arithmetic.V.EffectiveForm.SizeCalculus
