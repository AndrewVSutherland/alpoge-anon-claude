module

public import P.ArithmeticVariants.ParameterDependence.ArithmeticVariantsCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.Toolkit.ParameterDependence.SystemValuationCondition
open MvPolynomial
open Fintype (card)

namespace EncodeExponentTheory

section Exponent
variable {ν : Type} [Fintype ν] {n : ℕ}

def kindInProof (m : ν → Fin (n + 1)) : ν →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)

theorem natAbsIdentity_13 (m : ν → Fin (n + 1)) (i : ν) : kindInProof m i = m i := rfl

theorem injectiveInProof_65 : Function.Injective (kindInProof (ν := ν) (n := n)) := by
  intro m m' h
  funext i
  exact Fin.ext (by simpa [natAbsIdentity_13] using DFunLike.congr_fun h i)

theorem sumIdentity_734 (m : ν → Fin (n + 1)) : ((kindInProof m).sum fun _ e => e) = ∑ i, (m i : ℕ) := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  rfl

theorem sumIdentity_812 (α : ν →₀ ℕ) (h : (α.sum fun _ e => e) ≤ n) :
    ∃ m : ν → Fin (n + 1), ∑ i, (m i : ℕ) ≤ n ∧ kindInProof m = α := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  refine ⟨fun i => ⟨α i, Nat.lt_succ_of_le
    ((Finset.single_le_sum (fun j _ => Nat.zero_le (α j)) (Finset.mem_univ i)).trans h)⟩, h, ?_⟩
  ext i
  rfl

end Exponent

section Decode
variable {γ σ S : Type} [Fintype σ] [DecidableEq σ] [CommRing S] {s r n : ℕ}
  (u : CardCarrier_3 γ σ s r n → S) (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) (k : Fin n)

theorem addGtMonomial_2 : cardMvPolynomial u b I l k = ∑ m ∈ Finset.univ.filter
    (fun m : (Fin s → σ ⊕ Fin r) → Fin (n + 1) => ∑ i, (m i : ℕ) ≤ n),
    monomial (kindInProof m) (u (.inr (.inl (b, I, l, k, m)))) := rfl

theorem coeffEqInr (m : (Fin s → σ ⊕ Fin r) → Fin (n + 1)) (hm : ∑ i, (m i : ℕ) ≤ n) :
    (cardMvPolynomial u b I l k).coeff (kindInProof m) = u (.inr (.inl (b, I, l, k, m))) := by
  rw [addGtMonomial_2, coeff_sum, Finset.sum_eq_single m]
  · rw [coeff_monomial]
    exact ite_eq_left_iff.2 fun h => (h rfl).elim
  · intro m' _ hNeInProof
    rw [coeff_monomial]
    exact ite_eq_right_iff.2 fun h => (hNeInProof (injectiveInProof_65 h)).elim
  · intro hm'
    simp [hm] at hm'

theorem coeffEqZero_98 (α : (Fin s → σ ⊕ Fin r) →₀ ℕ)
    (h : ∀ m : (Fin s → σ ⊕ Fin r) → Fin (n + 1), ∑ i, (m i : ℕ) ≤ n → kindInProof m ≠ α) :
    (cardMvPolynomial u b I l k).coeff α = 0 := by
  rw [addGtMonomial_2, coeff_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [coeff_monomial]
  exact ite_eq_right_iff.2 fun h' => (h m (Finset.mem_filter.1 hm).2 h').elim

theorem totalDegreeLeN_6 : (cardMvPolynomial u b I l k).totalDegree ≤ n := by
  rw [addGtMonomial_2]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  exact (totalDegree_monomial_le _ _).trans ((sumIdentity_734 m).le.trans (Finset.mem_filter.1 hm).2)

theorem coeffMemInsert (α : (Fin s → σ ⊕ Fin r) →₀ ℕ) :
    (cardMvPolynomial u b I l k).coeff α ∈ insert 0 (Set.range u) := by
  by_cases h : ∃ m : (Fin s → σ ⊕ Fin r) → Fin (n + 1), ∑ i, (m i : ℕ) ≤ n ∧ kindInProof m = α
  · obtain ⟨m, hm, rfl⟩ := h
    rw [coeffEqInr u b I l k m hm]
    exact Set.mem_insert_of_mem _ ⟨_, rfl⟩
  · push Not at h
    rw [coeffEqZero_98 u b I l k α h]
    exact Set.mem_insert _ _

end Decode

section Encode
variable {γ σ S : Type} [Fintype σ] [DecidableEq σ] [CommRing S] {s r n : ℕ}

def computableGtEncodable (z : Fin (card σ) → γ → S)
    (q : Fin (card σ) → (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin n → MvPolynomial (Fin s → σ ⊕ Fin r) S)
    (t₀ : Fin s → S) (germInProof_16 : S) : CardCarrier_3 γ σ s r n → S
  | .inl (b, k) => z b k
  | .inr (.inl (b, I, l, k, m)) => (q b I l k).coeff (kindInProof m)
  | .inr (.inr (.inl j)) => t₀ j
  | .inr (.inr (.inr _)) => germInProof_16

theorem pushNotInProof_35 (z : Fin (card σ) → γ → S)
    (q : Fin (card σ) → (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin n → MvPolynomial (Fin s → σ ⊕ Fin r) S)
    (t₀ : Fin s → S) (germInProof_16 : S) (hq : ∀ b I l k, (q b I l k).totalDegree ≤ n) :
    cardMvPolynomial (computableGtEncodable (γ := γ) z q t₀ germInProof_16) = q := by
  funext b I l k
  ext α
  by_cases h : ∃ m : (Fin s → σ ⊕ Fin r) → Fin (n + 1), ∑ i, (m i : ℕ) ≤ n ∧ kindInProof m = α
  · obtain ⟨m, hm, rfl⟩ := h
    rw [coeffEqInr _ b I l k m hm]
    rfl
  · push Not at h
    rw [coeffEqZero_98 _ b I l k α h]
    by_contra hNeInProof
    obtain ⟨m, hm, he⟩ := sumIdentity_812 α
      ((le_totalDegree (mem_support_iff.2 (Ne.symm hNeInProof))).trans (hq b I l k))
    exact h m hm he

end Encode

end EncodeExponentTheory

theorem pushNotInProof_19 : TotalDegreeCoeffCondition_5 := by
  intro γ σ S _ _ _ s r n
  exact ⟨fun u b I l k => ⟨EncodeExponentTheory.totalDegreeLeN_6 u b I l k, EncodeExponentTheory.coeffMemInsert u b I l k⟩,
    fun z q t₀ germInProof_16 hq => ⟨EncodeExponentTheory.computableGtEncodable z q t₀ germInProof_16, rfl, EncodeExponentTheory.pushNotInProof_35 z q t₀ germInProof_16 hq, rfl, rfl⟩⟩

end Arithmetic.Variants.Toolkit.ParameterDependence.SystemValuationCondition
