module
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.AlgOfSizeMembership
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.AlgebraicIndependentIff

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GCondition_5
open MvPolynomial Arithmetic.V.EffectiveForm

private theorem aevalIdentity_37 (S : UltrafilterTendstoTendstoCharZero) {K : Type} [Field K] [Algebra S.k K] (θ : S.k)
    (ξ : Fin (S.r + 1) → K) (q : MvPolynomial (Option (Fin (S.r + 1))) ℤ) :
    aeval ξ (GeneratedCotangent.specialise θ q) =
      aeval (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k K θ) ξ) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [GeneratedCotangent.specialise]
  | add p q hp hq => simp only [GeneratedCotangent.specialise, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [GeneratedCotangent.specialise, map_mul] at hp ⊢
    rw [hp]
    cases i <;> simp

theorem valueMemAlgOfSize {G : ℕ → ℕ} (hG : SizeCalculus.ModelCondition G) (hFInProof : ValuationCondition G) (S : UltrafilterTendstoTendstoCharZero) {g : ℕ} {θ : S.k}
    (hS : S.GenCardCondition g θ) {K : Type} [Field K] [CharZero K] [Algebra S.k K] {τ : Type} [Fintype τ] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {m : ℕ} (hgm : g ≤ m) (L : IntermediateField ℚ K)
    (hθ : algebraMap S.k K θ ∈ L) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → K)
    (hξ : ∀ l, ξ l ∈ L ∧ AlgOfSize m y (ξ l)) (D : K → K) (hD : ∀ l, D (ξ l) ∈ L ∧ AlgOfSize m y (D (ξ l)))
    (a : Fin S.ω.g) : S.ω.value a o ξ D ∈ L ∧ AlgOfSize (G^[2] m) y (S.ω.value a o ξ D) := by
  obtain ⟨_, dataLam, -⟩ := id hS
  choose q hq hqe using fun l => dataLam.2.2.2.2.2.2.2 a o l
  let w : Option (Fin (S.r + 1)) ⊕ Fin (S.r + 1) → K :=
    Sum.elim (fun j => j.elim (algebraMap S.k K θ) ξ) fun l => D (ξ l)
  let Q : MvPolynomial (Option (Fin (S.r + 1)) ⊕ Fin (S.r + 1)) ℤ :=
    ∑ l, rename Sum.inl (q l) * X (Sum.inr l)
  have hQ : aeval w Q = S.ω.value a o ξ D := by
    simp only [Q, map_sum, map_mul, aeval_rename, aeval_X, LogForms.value]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← hqe l, aevalIdentity_37]
    rfl
  have hValuePos_33 : ∀ j, w j ∈ L := by
    rintro ((_ | l) | l)
    · exact hθ
    · exact (hξ l).1
    · exact (hD l).1
  have hr : S.r + 1 ≤ g := dataLam.2.2.2.1
  have h2 : (m + 2) ^ 2 ≤ G m := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hFInProof.2 m)
  have hQb : Bounded (G m) Q := by
    have h := Bounded.mprInProof Finset.univ (fun l => rename Sum.inl (q l) * X (Sum.inr l)) (g := g + 1)
      (fun l _ => ((hq l).rename _).mul (boundedDegreeMvPolynomial _))
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact h.mono (by nlinarith)
  have hm : m ≤ G m := (hFInProof.valuationStrictBound_2 m).le
  refine ⟨hQ ▸ aevalMemA_2 L w hValuePos_33 Q, ?_⟩
  refine ((hG.2.1 : SizeCalculus.AlgOfSizeQuotOfSizeCondition G) { K := K, τ := τ, y := y, indep := hy } (G m) _).1 w _ (fun j => ?_)
    ⟨Q, 1, hQb, boundedDegreeMvPolynomial_2 _, by simp, by rw [map_one, one_mul, hQ]⟩
  rcases j with (_ | l) | l
  · exact (UltrafilterTendstoTendstoCharZero.algOfSizeAlgebraMap S hS y).mono (hgm.trans hm)
  · exact (hξ l).2.mono hm
  · exact (hD l).2.mono hm

end Corollaries.LogCotangent.GCondition_5
