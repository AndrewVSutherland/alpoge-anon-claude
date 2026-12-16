module
public import P.ThetaNullHeights.SymmetricForms.MvPolynomialIsHomogeneousCondition

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.ThetaNullHeight.LiftBelowConditionCondition
open MvPolynomial Arithmetic.V.EffectiveForm

namespace MvPolynomialIsHomogeneousCondition_53

variable {κ : Type}

def chartImpl (H : MvPolynomial (Option κ) ℤ) : MvPolynomial κ ℤ :=
  ∑ m ∈ H.support, monomial (Finsupp.some m) (H.coeff m)

theorem aevalIdentity_269 {A : Type} [CommRing A] (z : κ → A) (H : MvPolynomial (Option κ) ℤ) :
    aeval (fun o => o.elim 1 z) H = aeval z (chartImpl H) := by
  conv_lhs => rw [H.as_sum]
  simp only [chartImpl, map_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  rw [Finsupp.prod_option_index]
  · simp
  · intro o; simp
  · intro o a b; exact pow_add _ _ _

theorem finsuppIdentity_106 [Fintype κ] (m : Option κ →₀ ℕ) :
    Finsupp.degree m = m none + Finsupp.degree (Finsupp.some m) := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fintype.sum_option]
  simp [Finsupp.some_apply]

theorem finsuppIdentityFinsuppEq [Fintype κ] (k : ℕ) {m₁ m₂ : Option κ →₀ ℕ} (h₁ : Finsupp.degree m₁ = k)
    (h₂ : Finsupp.degree m₂ = k) (h : Finsupp.some m₁ = Finsupp.some m₂) : m₁ = m₂ := by
  have e₁ := finsuppIdentity_106 m₁
  have e₂ := finsuppIdentity_106 m₂
  rw [h] at e₁
  have hn : m₁ none = m₂ none := by omega
  ext o
  cases o with
  | none => exact hn
  | some i => simpa [Finsupp.some_apply] using DFunLike.congr_fun h i

theorem finsuppEqK {H : MvPolynomial (Option κ) ℤ} {k : ℕ} (hH : H.IsHomogeneous k)
    {m : Option κ →₀ ℕ} (hm : m ∈ H.support) : Finsupp.degree m = k := by
  rw [Finsupp.degree_eq_weight_one]
  exact hH (mem_support_iff.mp hm)

theorem chartEqCoeff [Fintype κ] {H : MvPolynomial (Option κ) ℤ} {k : ℕ} (hH : H.IsHomogeneous k)
    {m₀ : Option κ →₀ ℕ} (hm₀ : m₀ ∈ H.support) : (chartImpl H).coeff (Finsupp.some m₀) = H.coeff m₀ := by
  classical
  rw [chartImpl, coeff_sum, Finset.sum_eq_single m₀]
  · simp [coeff_monomial]
  · intro m hm hNeInProof
    rw [coeff_monomial, if_neg]
    intro h
    exact hNeInProof (finsuppIdentityFinsuppEq k (finsuppEqK hH hm) (finsuppEqK hH hm₀) h)
  · intro h
    exact absurd hm₀ h

theorem chartSubsetSupport [DecidableEq κ] (H : MvPolynomial (Option κ) ℤ) :
    (chartImpl H).support ⊆ H.support.image Finsupp.some := by
  intro m' hm'
  obtain ⟨m, hm, hm'⟩ := Finset.mem_biUnion.mp (support_sum hm')
  have h := support_monomial_subset hm'
  rw [Finset.mem_singleton] at h
  exact Finset.mem_image.mpr ⟨m, hm, h.symm⟩

theorem chartLeTotalDegree [Fintype κ] (H : MvPolynomial (Option κ) ℤ) :
    (chartImpl H).totalDegree ≤ H.totalDegree := by
  classical
  rw [totalDegree]
  refine Finset.sup_le fun m' hm' => ?_
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp (chartSubsetSupport H hm')
  calc ((Finsupp.some m).sum fun _ e => e) = Finsupp.degree (Finsupp.some m) := rfl
    _ ≤ Finsupp.degree m := by rw [finsuppIdentity_106 m]; omega
    _ ≤ H.totalDegree := le_totalDegree hm

theorem supportLeTotalDegree [Fintype κ] {H : MvPolynomial (Option κ) ℤ} {n : ℕ} (hd : H.totalDegree ≤ n) :
    H.support.card ≤ (n + 1) ^ (Fintype.card κ + 1) := by
  classical
  have key : ∀ m ∈ H.support, ∀ o, m o < n + 1 := fun m hm o =>
    Nat.lt_succ_of_le ((Finsupp.le_degree o m).trans ((le_totalDegree hm).trans hd))
  calc H.support.card ≤ (Fintype.piFinset fun _ : Option κ => Finset.range (n + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun m => ⇑m) ?_ ?_
        · intro m hm
          exact Fintype.mem_piFinset.mpr fun o => Finset.mem_range.mpr (key m hm o)
        · intro m₁ _ m₂ _ h
          exact DFunLike.coe_injective h
    _ = (n + 1) ^ (Fintype.card κ + 1) := by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ,
          Fintype.card_option]

theorem chartLeSupport [Fintype κ] {H : MvPolynomial (Option κ) ℤ} {k n : ℕ} (hH : H.IsHomogeneous k)
    (hc : ∀ m, (H.coeff m).natAbs ≤ n) :
    ∑ m ∈ (chartImpl H).support, ((chartImpl H).coeff m).natAbs ≤ H.support.card * n := by
  classical
  calc ∑ m ∈ (chartImpl H).support, ((chartImpl H).coeff m).natAbs
      ≤ ∑ m ∈ H.support.image Finsupp.some, ((chartImpl H).coeff m).natAbs :=
        Finset.sum_le_sum_of_subset (chartSubsetSupport H)
    _ = ∑ m ∈ H.support, ((chartImpl H).coeff (Finsupp.some m)).natAbs :=
        Finset.sum_image fun m₁ h₁ m₂ h₂ h => finsuppIdentityFinsuppEq k (finsuppEqK hH h₁) (finsuppEqK hH h₂) h
    _ = ∑ m ∈ H.support, (H.coeff m).natAbs :=
        Finset.sum_congr rfl fun m hm => by rw [chartEqCoeff hH hm]
    _ ≤ ∑ _m ∈ H.support, n := Finset.sum_le_sum fun m _ => hc m
    _ = H.support.card * n := by rw [Finset.sum_const, smul_eq_mul]

end MvPolynomialIsHomogeneousCondition_53

open MvPolynomialIsHomogeneousCondition_53 in
public theorem unfoldArithmetic_3 : MvPolynomialIsHomogeneousCondition_53 := by
  unfold Arithmetic.AbelianHeights.ThetaNullHeight.LiftBelowConditionCondition.MvPolynomialIsHomogeneousCondition_53
  intro κ _ n k H hH0 hH hd hc
  classical
  have hpowImpl : (n + 1) ^ (Fintype.card κ + 1) * (n + 1) = (n + 1) ^ (Fintype.card κ + 2) := by
    rw [← pow_succ]
  have hn : n ≤ (n + 1) ^ (Fintype.card κ + 2) :=
    calc n ≤ (n + 1) ^ 1 := by rw [pow_one]; omega
      _ ≤ (n + 1) ^ (Fintype.card κ + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨chartImpl H, ?_, ?_, fun A _ z => aevalIdentity_269 z H⟩
  · obtain ⟨m, hm⟩ := ne_zero_iff.mp hH0
    intro h0
    have h := chartEqCoeff hH (mem_support_iff.mpr hm)
    exact hm (by simpa [h0] using h.symm)
  · refine And.intro ((chartLeTotalDegree H).trans (hd.trans hn)) ?_
    calc ∑ m ∈ (chartImpl H).support, ((chartImpl H).coeff m).natAbs ≤ H.support.card * n := chartLeSupport hH hc
      _ ≤ (n + 1) ^ (Fintype.card κ + 1) * (n + 1) := Nat.mul_le_mul (supportLeTotalDegree hd) (by omega)
      _ = (n + 1) ^ (Fintype.card κ + 2) := hpowImpl
      _ ≤ 2 ^ (n + 1) ^ (Fintype.card κ + 2) := (Nat.lt_two_pow_self (n := _)).le

end Arithmetic.AbelianHeights.ThetaNullHeight.LiftBelowConditionCondition
