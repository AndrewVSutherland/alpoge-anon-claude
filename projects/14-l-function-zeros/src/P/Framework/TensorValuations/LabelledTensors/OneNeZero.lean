module

public import P.Framework.TensorValuations.LabelledTensors.OfIsomorphic

@[expose] public section

open Finset

namespace ArithmeticProofFramework.PointImpl

variable {V V' : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

def ackMembership (V : Type) : (V → Unit) → ℚ := fun _ => 1

omit [Fintype V] [DecidableEq V] in
theorem one_ne_zero' : ackMembership V ≠ 0 :=
  fun h => by simpa [ackMembership] using congrFun h fun _ => ()

theorem univProdGt [Nonempty V] {A : Type} [Fintype A] [DecidableEq A]
    {S : (∀ v, X v) → ℚ}
    (α : A → ∀ v, X v → ℚ) (h : ∀ z, S z = ∑ a, ∏ v, α a v (z v)) :
    IsRationalTensorRestriction S (equalityTensor (A := A) (univ : Finset V)) := by
  rw [show S = ∑ a, fun x => ∏ v, α a v (x v) from
    funext fun z => by simp [h, Finset.sum_apply]]
  exact (IsRationalTensorRestriction.mprInProof (T := ackMembership V) fun a => IsRationalTensorRestriction.prodGt_7 (α a) one_ne_zero').trans
    (IsRationalTensorRestriction.sub' (fun _ x => x.1) fun z => by simp [tensorKroneckerProduct, ackMembership])

theorem pushInProof_7 [Nonempty V] [Fintype V'] [DecidableEq V'] (h : V → V') :
    IsRationalTensorRestriction (push h (equalityTensor (A := Bool) (univ : Finset V)))
      (equalityTensor (A := Bool) (univ : Finset V')) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  haveI : Nonempty V' := ⟨h v₀⟩
  refine univProdGt (fun b v' x => if ∀ v, h v = v' → x v = b then 1 else 0) fun z => ?_
  have key : ∀ b, (∀ v' v, h v = v' → z v' v = b) ↔ ∀ v, z (h v) v = b :=
    fun b => ⟨fun H v => H _ v rfl, fun H v' v hvImpl => hvImpl ▸ H v⟩
  simp only [push, equalityTensor, Fintype.prod_boole, key, mem_univ, true_implies]
  rw [sum_eq_single (z (h v₀) v₀) (fun b _ hb => if_neg fun H => hb (H v₀).symm) (by simp)]
  exact if_congr ⟨fun H v => H v v₀, fun H u v => (H u).trans (H v).symm⟩ rfl rfl

theorem prodGt_32 (S T : (∀ v, X v) → ℚ) {n k : ℕ} (s : Finset (Fin n)) (hs : s.card = k) :
    IsRationalTensorRestriction (fun z : ∀ v, Fin n → X v =>
            (∏ i ∈ s, S fun v => z v i) * ∏ i ∈ sᶜ, T fun v => z v i)
      (tensorKroneckerProduct (tensorPower k S) (tensorPower (n - k) T)) := by
  let mvPolynomialSubring := (Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans hs)).symm
  let polynomialEqMvPolynomial := (Fintype.equivFinOfCardEq ((Fintype.card_coe sᶜ).trans
    (by rw [card_compl, Fintype.card_fin, hs]))).symm
  refine IsRationalTensorRestriction.sub' (fun v x => (fun j => x (mvPolynomialSubring j), fun j => x (polynomialEqMvPolynomial j))) fun z => ?_
  simp only [tensorKroneckerProduct, tensorPower]
  rw [← prod_coe_sort s, ← prod_coe_sort sᶜ]
  congr 1 <;> exact (Equiv.prod_comp _ _).symm

theorem addEqRange_3 [Nonempty V] (S T : (∀ v, X v) → ℚ) (n : ℕ) :
    ∃ W : ℕ → (∀ v, Fin n → X v) → ℚ, tensorPower n (S + T) = ∑ k ∈ range (n + 1), W k ∧ ∀ k,
      IsRationalTensorRestriction (W k) (tensorKroneckerProduct (equalityTensor (A := powersetCard k (univ : Finset (Fin n))) univ)
        (tensorKroneckerProduct (tensorPower k S) (tensorPower (n - k) T))) := by
  refine ⟨fun k => ∑ t : powersetCard k (univ : Finset (Fin n)), fun z =>
    (∏ i ∈ t.1, S fun v => z v i) * ∏ i ∈ t.1ᶜ, T fun v => z v i, ?_, fun k =>
    IsRationalTensorRestriction.mprInProof fun t => prodGt_32 S T t.1 (mem_powersetCard.1 t.2).2⟩
  funext z
  simp only [tensorPower, Pi.add_apply, Finset.sum_apply, prod_add, sum_powerset, card_univ,
    Fintype.card_fin, compl_eq_univ_sdiff]
  exact sum_congr rfl fun k _ => (sum_coe_sort _ _).symm

omit [Fintype V] in
theorem ifCongrMemInsertEq {A : Type} [DecidableEq A] (u v : V) (z : V → A) :
    equalityTensor {u, v} z = if z u = z v then 1 else 0 := by
  by_cases h : z u = z v
  · simp [equalityTensor, h]
  · simp [equalityTensor, h, Ne.symm h]

omit [Fintype V] in
theorem logIdentityEqIntegral {E : Type} [Fintype E] [DecidableEq E] (en : E → Bool → V) (A : E → Type)
    [∀ e, DecidableEq (A e)] :
    logIdentity en A =
      integralInProof (X := fun e _ => A e) fun e => equalityTensor (A := A e) {en e false, en e true} := by
  funext z; simp only [logIdentity, integralInProof, ifCongrMemInsertEq, Fintype.prod_boole]

theorem aNonpos_2 {a c : ℝ} (h : ∀ n : ℕ, n * a ≤ c) : a ≤ 0 := by
  by_contra ha
  obtain ⟨n, hn⟩ := exists_nat_gt (c / a)
  exact (h n).not_gt ((div_lt_iff₀ (not_le.1 ha)).1 hn)

end ArithmeticProofFramework.PointImpl
