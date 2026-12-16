module
public import P.VarietiesOverNumberFields.PlacesAndVarieties.Dominates
public import P.EffectiveVojtaInequality.SizeCalculusRules.Count

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties.LiftCondition_21
open Arithmetic.CompleteVarieties Arithmetic.V.EffectiveForm

private lemma boundedDegree_8 {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : g ≤ g')
    (hP : Bounded g P) :
    Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private lemma algOfSize_4 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, boundedDegree_8 h hb, hz⟩

private lemma bLePow_3 {G : ℕ → ℕ} (hG : ValuationCondition G) (b r : ℕ) : b ≤ G^[r] b := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    have h1 : G^[r] b + 2 ≤ (G^[r] b + 2) ^ (G^[r] b + 2) := Nat.le_self_pow (by omega) _
    have h2 := hG.2 (G^[r] b)
    omega

theorem algOfSizeFoldr {G : ℕ → ℕ} (hG : ValuationCondition G) (hL : SizeCalculus.ModelCondition G) {K : Type} [Field K]
    [CharZero K] {n b : ℕ} {τ : Fin n → K} (hτ : AlgebraicIndependent ℚ τ) (hn : n ≤ b)
    (d : Fin n → Derivation ℚ K K)
    (hd : ∀ l j, AlgOfSize b τ (d l (τ j))) {h : K} (hh : AlgOfSize b τ h) (L : List (Fin n)) :
    AlgOfSize (G^[L.length] b) τ (foldrInProof_2 d L h) := by
  induction L with
  | nil => exact hh
  | cons l L ih =>
    rw [List.length_cons, Function.iterate_succ_apply']
    have hb : b ≤ G^[L.length] b := bLePow_3 hG b L.length
    let E : FieldCharZeroCharZeroQuotData := { K := K, τ := Fin n, y := τ, indep := hτ }
    have hfam : E.FamImpl (G^[L.length] b) (fun j => d l (E.y j)) :=
      ⟨by simpa [E] using hn.trans hb, by simpa [E] using hn.trans hb,
        fun j => algOfSize_4 hb (hd l j)⟩
    exact hL.2.2.2.2.2.2.2.1 E (G^[L.length] b) (d l) (foldrInProof_2 d L h) hfam ih

end Arithmetic.CompleteVarieties.LiftCondition_21
