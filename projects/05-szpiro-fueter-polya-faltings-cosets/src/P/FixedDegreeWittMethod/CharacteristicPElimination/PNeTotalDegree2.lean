module
public import P.FixedDegreeWittMethod.CharacteristicPElimination.ClsPadicValRat

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic.WittVectorMethod.IntegerPointTransfer
open MvPolynomial Arithmetic.WittVectorMethod.Core

variable {ι : Type}

theorem sumIdentity_566 (d : Option ι →₀ ℕ) :
    (d.sum fun _ n => n) = d none + d.some.sum fun _ n => n :=
  Finsupp.sum_option_index _ _ (fun _ => rfl) fun _ _ _ => rfl

theorem degreeEqSum (a : ι →₀ ℕ) : a.degree = a.sum fun _ n => n := rfl

theorem prodEqSum_40 {S : Type} [CommMonoid S] (a : ι →₀ ℕ) (c : S) (t : ι → S) :
    (a.prod fun l n => (c * t l) ^ n) = c ^ (a.sum fun _ n => n) * a.prod fun l n => t l ^ n := by
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]

theorem aevalEqSum_10 {S : Type} [CommRing S] (x : Option ι → S) (t : ι → S)
    (hx : ∀ l, x (some l) = x none * t l) (d : Option ι →₀ ℕ) (c : ℤ) :
    aeval x (monomial d c) = x none ^ (d.sum fun _ n => n) * aeval t (monomial d.some c) := by
  rw [aeval_monomial, aeval_monomial,
    Finsupp.prod_option_index _ _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _), sumIdentity_566]
  simp only [hx, prodEqSum_40]
  ring

theorem aevalIdentity_838 {S α : Type} [CommRing S] (x : Option ι → S) (t : ι → S)
    (hx : ∀ l, x (some l) = x none * t l) (k : ℕ) (s : Finset α) (e : α → Option ι →₀ ℕ) (c : α → ℤ)
    (he : ∀ a ∈ s, ((e a).sum fun _ n => n) = k) :
    aeval x (∑ a ∈ s, monomial (e a) (c a)) =
      x none ^ k * aeval t (∑ a ∈ s, monomial (e a).some (c a)) := by
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [aevalEqSum_10 x t hx, he a ha]

theorem monomialLeK_2 {σ α : Type} {s : Finset α} {e : α → σ →₀ ℕ} (c : α → ℤ) {k : ℕ}
    (h : ∀ a ∈ s, ((e a).sum fun _ n => n) ≤ k) : (∑ a ∈ s, monomial (e a) (c a)).totalDegree ≤ k :=
  (totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun a ha => (totalDegree_monomial_le _ _).trans (h a ha))

theorem monomialIdentity_75 {σ α : Type} {s : Finset α} {e : α → σ →₀ ℕ} (he : Set.InjOn e s)
    (c : α → ℤ) {a : α} (ha : a ∈ s) : (∑ b ∈ s, monomial (e b) (c b)).coeff (e a) = c a := by
  classical
  rw [coeff_sum, Finset.sum_eq_single a]
  · simp [coeff_monomial]
  · intro b hb hNeInProof
    rw [coeff_monomial, ite_eq_right_iff]
    exact fun h => absurd (he (Finset.mem_coe.2 hb) (Finset.mem_coe.2 ha) h) hNeInProof
  · exact fun h => absurd ha h

theorem monomialIdentity_73 {σ α : Type} {s : Finset α} {e : α → σ →₀ ℕ}
    (he : Set.InjOn e s) (c : α → ℤ) (d : σ →₀ ℕ) :
    (∑ b ∈ s, monomial (e b) (c b)).coeff d = 0 ∨
      ∃ a, (∑ b ∈ s, monomial (e b) (c b)).coeff d = c a := by
  classical
  by_cases h : ∃ a ∈ s, e a = d
  · obtain ⟨a, ha, rfl⟩ := h
    exact Or.inr ⟨a, monomialIdentity_75 he c ha⟩
  · refine Or.inl ?_
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [coeff_monomial, ite_eq_right_iff]
    exact fun h' => absurd ⟨b, hb, h'⟩ h

def finsuppMapDomain (k : ℕ) (a : ι →₀ ℕ) : Option ι →₀ ℕ :=
  a.mapDomain some + Finsupp.single none (k - a.degree)

theorem supportIdentity_10 (k : ℕ) (F : MvPolynomial ι ℤ) :
    hom k F = ∑ a ∈ F.support, monomial (finsuppMapDomain k a) (F.coeff a) := rfl

theorem aIdentity_188 (k : ℕ) (a : ι →₀ ℕ) : (finsuppMapDomain k a).some = a := by
  ext l
  simp [finsuppMapDomain, Finsupp.mapDomain_apply_of_injective (Option.some_injective ι)]

theorem degreeIdentity_12 (k : ℕ) (a : ι →₀ ℕ) : finsuppMapDomain k a none = k - a.degree := by
  rw [finsuppMapDomain, Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ (by simp),
    Finsupp.single_eq_same, zero_add]

theorem injectiveInProof_50 (k : ℕ) : Function.Injective (finsuppMapDomain (ι := ι) k) := fun a b h => by
  rw [← aIdentity_188 k a, h, aIdentity_188]

theorem sumEqK (k : ℕ) {a : ι →₀ ℕ} (ha : (a.sum fun _ n => n) ≤ k) :
    ((finsuppMapDomain k a).sum fun _ n => n) = k := by
  rw [sumIdentity_566, degreeIdentity_12, aIdentity_188, degreeEqSum]
  omega

theorem sumEqK_2 {σ : Type} {H : MvPolynomial σ ℤ} {k : ℕ} (hH : H.IsHomogeneous k)
    {d : σ →₀ ℕ} (hd : d ∈ H.support) : (d.sum fun _ n => n) = k := by
  have h := hH (mem_support_iff.1 hd)
  simpa [Finsupp.weight_apply, Finsupp.sum] using h

theorem injOnGtSupport {H : MvPolynomial (Option ι) ℤ} {k : ℕ} (hH : H.IsHomogeneous k) :
    Set.InjOn (fun d : Option ι →₀ ℕ => d.some) (H.support : Set (Option ι →₀ ℕ)) := by
  intro d hd d' hd' h
  dsimp only at h
  have e₁ := sumEqK_2 hH (Finset.mem_coe.1 hd)
  have e₂ := sumEqK_2 hH (Finset.mem_coe.1 hd')
  rw [sumIdentity_566, h] at e₁
  rw [sumIdentity_566] at e₂
  ext o
  cases o with
  | none => omega
  | some l => simpa using DFunLike.congr_fun h l

def pNeTotalDegree (H : MvPolynomial (Option ι) ℤ) : MvPolynomial ι ℤ :=
  ∑ d ∈ H.support, monomial d.some (H.coeff d)

theorem aevalEqEval_11 {σ : Type} (x : σ → ℤ) (H : MvPolynomial σ ℤ) :
    aeval (fun o => (x o : ℚ)) H = ((eval x H : ℤ) : ℚ) := by
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem supportIdentityLeTotalDegree : MvPolynomialTotalDegreeCondition_30 := by
  intro ι k
  refine ⟨fun F hF => ⟨?_, fun d => ?_, fun S _ x t hx => ?_⟩, ?_⟩
  · rw [supportIdentity_10]
    exact monomialLeK_2 _ fun a ha => (sumEqK k ((le_totalDegree ha).trans hF)).le
  · rw [supportIdentity_10]
    rcases monomialIdentity_73 (e := finsuppMapDomain k) (fun _ _ _ _ h => injectiveInProof_50 k h)
      (fun a => F.coeff a) d with h | ⟨a, h⟩
    exacts [Or.inl h, Or.inr ⟨a, h⟩]
  · rw [supportIdentity_10, aevalIdentity_838 x t hx k F.support (finsuppMapDomain k) (fun a => F.coeff a)
      fun a ha => sumEqK k ((le_totalDegree ha).trans hF)]
    simp only [aIdentity_188]
    conv_rhs => rw [F.as_sum]
  · intro H x t m J hJImpl hH0 hconstInProof iffInProof_2 hx0 hx logHeightLeFinrank
    obtain ⟨hdegImpl, hcoeff⟩ := iffInProof_2
    have hinj := injOnGtSupport hconstInProof
    unfold Arithmetic.WittVectorMethod.Core.ValuationSubmonoidCondition CharZeroCondition
    refine ⟨pNeTotalDegree H, ?_, ⟨?_, fun a => ?_⟩, ?_⟩
    · obtain ⟨d, hd⟩ := ne_zero_iff.1 hH0
      rw [ne_zero_iff]
      refine ⟨d.some, ?_⟩
      rwa [show (pNeTotalDegree H).coeff d.some = H.coeff d from
        monomialIdentity_75 hinj (fun d => H.coeff d) (mem_support_iff.2 hd)]
    · refine monomialLeK_2 _ fun d hd => ?_
      have h := sumEqK_2 hconstInProof hd
      rw [sumIdentity_566] at h
      omega
    · rcases (show (pNeTotalDegree H).coeff a = 0 ∨ ∃ d, (pNeTotalDegree H).coeff a = H.coeff d from
        monomialIdentity_73 hinj (fun d => H.coeff d) a) with h | ⟨d, h⟩
      · rw [h]
        simp [intLogHeight, hJImpl]
      · rw [h]
        exact hcoeff d
    · have key := aevalIdentity_838 (fun o => (x o : ℚ)) t hx k H.support (fun d => d)
        (fun d => H.coeff d) fun d hd => sumEqK_2 hconstInProof hd
      rw [← H.as_sum, aevalEqEval_11, logHeightLeFinrank, Int.cast_zero] at key
      have hValueNonneg_37 : ((x none : ℤ) : ℚ) ^ k ≠ 0 := pow_ne_zero _ (Int.cast_ne_zero.2 hx0)
      exact (mul_eq_zero.1 key.symm).resolve_left hValueNonneg_37

end Arithmetic.WittVectorMethod.IntegerPointTransfer
