module
public import P.EffectiveVojtaInequality.SizeCalculusRules.Count

@[expose] public section

namespace Arithmetic.V.EffectiveForm
open MvPolynomial

private theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded g P) : Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem boundedDegreeMvPolynomial {σ : Type} {g : ℕ} (hg : 1 ≤ g) (i : σ) :
    Bounded g (X i : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X i).le.trans hg, ?_⟩
  classical
  simp only [support_X, Finset.sum_singleton, coeff_X]
  exact Nat.one_le_two_pow

private theorem algOfSize {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K}
    (h : g ≤ g') (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, boundedDegree h hb, hz⟩

namespace SizeCalculus

private theorem leAddRightLeSelfPowLe {G G' : ℕ → ℕ} (h : Lift G G') (b : ℕ) : G b ≤ G' b := by
  have hle : ∀ c, c ≤ G c := fun c =>
    (Nat.le_add_right c 2).trans ((Nat.le_self_pow (by omega) _).trans (h.1.2 c))
  exact (h.1.1.monotone_iterate_of_le_map (hle b) (by norm_num : 1 ≤ 99)).trans (h.2 b)

theorem hcardCardPosIff : LiftSpanCondition_3 := by
  classical
  intro G G' hG finrankLog_3 arithmeticAllDegreesForm g ι F _ _ _ T ρ x hcard hρ hx l
  have hg : 1 ≤ g := (Fintype.card_pos_iff.2 ⟨l⟩).trans_le hcard
  have hf : ∀ o : Option ι,
      Bounded g ((fun o : Option ι => o.elim (X l) fun i => if i ∈ T then X i else ρ i) o) := by
    rintro (_ | i)
    · exact boundedDegreeMvPolynomial hg l
    · dsimp only [Option.elim]
      split_ifs with hi
      · exact boundedDegreeMvPolynomial hg i
      · exact hρ i hi
  have h := finrankLog_3 ι F T ρ x (X l) (G g) hx (arithmeticAllDegreesForm g ι _ hcard hf)
  rw [aeval_X] at h
  exact algOfSize (leAddRightLeSelfPowLe hG g) h

end SizeCalculus
end Arithmetic.V.EffectiveForm
