module

public import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.EquivPermRangeChainData
import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.InlInrLog
import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.NodeCarrier

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
open Flat (Vleft)
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

section subalgebraInProof_23
variable {A : Type} [Fintype A]

private theorem subalgebraNeZero_2 [Nonempty A] {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) :
    subalgebraInProof_23 T A ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hT
  refine Function.ne_iff.2 ⟨fun p => x p.1, ?_⟩
  simpa [FiniteZeroMemFintypeSumTheory.subalgebraIdentity_4 T (Classical.arbitrary A)] using hx

private theorem subalgebraIdentity_19 [Nonempty A] (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    subalgebraInProof_23 (tensorKroneckerProduct S T) A = tensorKroneckerProduct (subalgebraInProof_23 S A) (subalgebraInProof_23 T A) := by
  funext z
  obtain ⟨a₀⟩ := ‹Nonempty A›
  simp only [tensorKroneckerProduct, FiniteZeroMemFintypeSumTheory.subalgebraIdentity_4 _ a₀]
  split_ifs <;> first | rfl | (simp only [Prod.ext_iff, forall_and] at *; tauto) | simp

private theorem subalgebraIdentity_23 [Nonempty A] (n : ℕ) (T : (∀ v, X v) → ℚ) :
    subalgebraInProof_23 (tensorPower n T) A = tensorPower n (subalgebraInProof_23 T A) := by
  funext z
  obtain ⟨a₀⟩ := ‹Nonempty A›
  simp only [tensorPower, FiniteZeroMemFintypeSumTheory.subalgebraIdentity_4 _ a₀]
  split_ifs with h
  · exact prod_congr rfl fun i _ => (if_pos fun v a => congrFun (h v a) i).symm
  · push_neg at h
    obtain ⟨v, a, hva⟩ := h
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hva
    exact (prod_eq_zero (mem_univ i) (if_neg fun h' => hi (h' v a))).symm

end subalgebraInProof_23

theorem PolynomialVleftCondition.kroneckerMapEqTrace {G : Flat} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {y : V → EuclideanPlane} {c c' : ℝ}
    (hS : S ≠ 0) (hT : T ≠ 0) (h : PolynomialVleftCondition G S y c) (h' : PolynomialVleftCondition G T y c') :
    PolynomialVleftCondition G (tensorKroneckerProduct S T) y (c + c') := by
  intro A _ _ _ k
  rw [subalgebraIdentity_19, G.mul _ _ _ hS hT, G.mul _ _ _ (subalgebraNeZero_2 hS) (subalgebraNeZero_2 hT)]
  linarith [h A k, h' A k]

theorem PolynomialVleftCondition.finrankEqSubmodule {G : Flat} {T : (∀ v, X v) → ℚ} {y : V → EuclideanPlane} {c : ℝ} (hT : T ≠ 0)
    (h : PolynomialVleftCondition G T y c) (n : ℕ) : PolynomialVleftCondition G (tensorPower n T) y (n * c) := by
  intro A _ _ _ k
  rw [subalgebraIdentity_23, G.pow, G.pow]
  linarith [mul_le_mul_of_nonneg_left (h A k) (Nat.cast_nonneg (α := ℝ) n)]

theorem logCard_6 (G : Flat) {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]
    {S : Finset V} (hS : S.Nonempty) (y : V → EuclideanPlane) :
    PolynomialVleftCondition G (equalityTensor (A := M) S) y ((1 + #Sᶜ) * Real.log (Fintype.card M)) := by
  intro A _ _ _ k
  obtain ⟨a₀⟩ := ‹Nonempty A›
  let D : Option (Sᶜ : Finset V) → Finset V := fun i => i.elim S fun v => {v.1}
  let idx : V → Option (Sᶜ : Finset V) := fun v =>
    if hvImpl : v ∈ S then none else some ⟨v, mem_compl.2 hvImpl⟩
  have hinImpl : ∀ v ∈ S, idx v = none := fun v hvImpl => dif_pos hvImpl
  have hout : ∀ v (hvImpl : v ∉ S), idx v = some ⟨v, mem_compl.2 hvImpl⟩ := fun v hvImpl => dif_neg hvImpl
  have hm : ∀ v (a : A), (v, a) ∈ D (idx v) ×ˢ univ := fun v a => mem_product.2 ⟨by
    by_cases hvImpl : v ∈ S
    · rwa [hinImpl v hvImpl]
    · rw [hout v hvImpl]; exact mem_singleton_self _, mem_univ _⟩
  have hD : ∀ i, (D i).Nonempty := fun i => i.rec hS fun _ => singleton_nonempty _
  have hres : IsRationalTensorRestriction (integralInProof fun i => equalityTensor (A := M) (D i ×ˢ (univ : Finset A)))
      (subalgebraInProof_23 (equalityTensor (A := M) S) A) := by
    refine IsRationalTensorRestriction.sub' (fun p w => w (idx p.1)) fun x => ?_
    rw [integralInProof, FiniteZeroMemFintypeSumTheory.subalgebraIdentity_4 _ a₀]
    simp only [equalityTensor]
    split_ifs with hP hQ
    · refine prod_eq_one fun i _ => if_pos ?_
      rcases i with _ | v
      · rintro ⟨u, a⟩ hu ⟨w, b⟩ hw
        have hu' : u ∈ S := (mem_product.1 hu).1
        have hw' : w ∈ S := (mem_product.1 hw).1
        have e := (hP u a).trans ((hQ u hu' w hw').trans (hP w b).symm)
        rwa [hinImpl u hu', hinImpl w hw'] at e
      · rintro ⟨u, a⟩ hu ⟨w, b⟩ hw
        obtain rfl : u = v.1 := mem_singleton.1 (mem_product.1 hu).1
        obtain rfl : w = v.1 := mem_singleton.1 (mem_product.1 hw).1
        have e := (hP v.1 a).trans (hP v.1 b).symm
        rwa [hout v.1 (mem_compl.1 v.2)] at e
    · refine prod_eq_zero (mem_univ none) (if_neg fun h => hQ fun u hu w hw => ?_)
      rw [hinImpl u hu, hinImpl w hw]
      exact h (u, a₀) (mem_product.2 ⟨hu, mem_univ _⟩) (w, a₀) (mem_product.2 ⟨hw, mem_univ _⟩)
    · push_neg at hP
      obtain ⟨v, a, hva⟩ := hP
      exact prod_eq_zero (mem_univ (idx v)) (if_neg fun h => hva (h _ (hm v a) _ (hm v a₀)))
  have hk : SetoidSubsetConvexHullTheory.integralIdentity k (univ : Finset A) = Vleft k := by simp [SetoidSubsetConvexHullTheory.integralIdentity, vleftEqRange]
  have hSumEqZero : ∀ i, G.val (labelledTensor (equalityTensor (A := M) (D i ×ˢ (univ : Finset A)))
      fun p : V × A => y p.1 + k p.2) =
        (SetoidSubsetConvexHullTheory.integralIdentity y (D i) + Vleft k) * Real.log (Fintype.card M) :=
    fun i => by
      rw [G.logCard_2, SetoidSubsetConvexHullTheory.integralIdentityIdentity_15 G (fun p : V × A => y p.1 + k p.2)
        ((hD i).product univ_nonempty),
        SetoidSubsetConvexHullTheory.integralIdentityIdentity_18 y k (hD i) univ_nonempty, hk]
  have hle := G.finrankBound hres fun p : V × A => y p.1 + k p.2
  rw [G.integralInProof _ (fun i => neIffArbitrary _) _, Fintype.sum_option] at hle
  simp only [hSumEqZero] at hle
  simp only [D, Option.elim, SetoidSubsetConvexHullTheory.integralIdentity, coe_singleton, Set.image_singleton, valueEqZero_55,
    zero_add, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul] at hle
  rw [G.logCard_2, SetoidSubsetConvexHullTheory.integralIdentityIdentity_15 G y hS, SetoidSubsetConvexHullTheory.integralIdentity]
  linarith

theorem PolynomialVleftCondition.castSuccEqLast {G : Flat} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {y : V → EuclideanPlane} {c : ℝ}
    (e : ∀ v, Y v → X v) (he : ∀ v, Function.Injective (e v))
    (h : ∀ z, S (fun v => e v (z v)) = T z)
    (h0 : ∀ x, S x ≠ 0 → ∀ v, x v ∈ Set.range (e v)) : PolynomialVleftCondition G S y c ↔ PolynomialVleftCondition G T y c := by
  have hE : ProtectedCondition S T := ⟨MaxCondition.castSuccEqLast e he h h0, MaxCondition.sub' e fun z => (h z).symm⟩
  have hA : ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A],
      ProtectedCondition (subalgebraInProof_23 S A) (subalgebraInProof_23 T A) := by
    intro A _ _ _
    obtain ⟨a₀⟩ := ‹Nonempty A›
    have h' : ∀ z, subalgebraInProof_23 S A (fun p => e p.1 (z p)) = subalgebraInProof_23 T A z := fun z => by
      rw [FiniteZeroMemFintypeSumTheory.subalgebraIdentity_4 _ a₀, FiniteZeroMemFintypeSumTheory.subalgebraIdentity_4 _ a₀, h]
      exact SetoidSubsetConvexHullTheory.hqEq (forall_congr' fun v => forall_congr' fun _ => (he v).eq_iff)
    have h0Impl : ∀ x, subalgebraInProof_23 S A x ≠ 0 → ∀ p, x p ∈ Set.range (e p.1) := by
      rintro x hx ⟨v, a⟩
      rw [FiniteZeroMemFintypeSumTheory.subalgebraIdentity_4 _ a₀] at hx
      split_ifs at hx with hc
      · exact hc v a ▸ h0 _ hx v
      · exact (hx rfl).elim
    exact ⟨MaxCondition.castSuccEqLast (fun p => e p.1) (fun p => he p.1) h' h0Impl,
      MaxCondition.sub' (fun p => e p.1) fun z => (h' z).symm⟩
  exact forall_congr' fun A => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun k => by rw [G.congr hE, G.congr (hA A)]

section chain
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
variable {T : (∀ v, X v) → ℚ} {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ]
  {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

theorem EquivPermRangeChainData.polynomialLeInl (h : EquivPermRangeChainData T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 1 ≤ L) :
    G.val (labelledTensor T (inlInr_23 ξ L)) ≤ (L - 1) * logInProof_26 T (.inl true) + logInProof_26 T (.inl false) +
      ioiLog T ξ + logInProof_26 T (.inl false) * Y ^ 2 / 4 :=
  SetoidSubsetConvexHullTheory.polynomialLeLog_3 h G hL

theorem EquivPermRangeChainData.maximalIdealIdentity (h : EquivPermRangeChainData T ξ Y Γ ρ) {L D δ Q : ℝ} (hL : 2 ≤ L) (hD : 0 ≤ D)
    (hδ : 0 ≤ δ) (inlInProof_59 : logInProof_26 T (.inl false) ≤ logInProof_26 T (.inl true) + δ)
    (hQ : ∀ s, logInProof_26 T (.inl s) * Y ^ 2 ≤ Q) :
    SecNilIsNilpotentSecData T (inlInr_23 ξ L) (L * logInProof_26 T (.inl true) + ioiLog T ξ - D)
      (logInProof_26 T (.inl true) - 4 * (D + δ + Q) / L) :=
  fun G hf => SetoidSubsetConvexHullTheory.inlInrLog h G hL inlInProof_59 hQ hf hD hδ
end chain

end ArithmeticProofFramework.FlatRealization
