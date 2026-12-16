module

public import P.Framework.FlatPrimeFunctionals.UltrafilterLimits.UltrafilterFlat
import P.Framework.FlatPrimeFunctionals.UltrafilterLimits.AddSubmonoid
import P.Framework.FlatPrimeFunctionals.UltrafilterLimits.Below
import P.Framework.FlatPrimeFunctionals.UltrafilterLimits.MonoHs

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization

open AddSubmonoidBddBelowTheory in
theorem existsLogLogPos (I : Finset BinaryIndex) (E : Finset ℝ) (J : ColumnFunctional BinaryIndex) (haddImpl : IsAdmissibleLocalCondition I E J)
    (hdiag : LocalWittVectorCondition I E J) (P : Finset ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime) (q : ℕ → ColumnFunctional BinaryIndex)
    (hq : ∀ ℓ ∈ P, MonoTriPrimeUltrafilterData I E (q ℓ) J ℓ ∧ IsAdmissibleLocalCondition_3 I E (q ℓ) ∧ IsAdmissibleLocalCondition_4 I E (q ℓ))
    (hstar : IsAdmissibleLocalCondition_2 I E J P q) :
    ∃ Δ : ℕ → ColumnFunctional BinaryIndex, (∀ ℓ ∈ P, MonoTriPrimeUltrafilterData I E (Δ ℓ) J ℓ ∧ IsAdmissibleLocalCondition I E (Δ ℓ) ∧ LocalWittVectorCondition I E (Δ ℓ)) ∧
      IsAdmissibleLocalCondition_2 I E J P Δ := by
  classical
  have hm : ∀ ℓ ∈ P, MatrixIsAdmissibleCondition I E (q ℓ) := fun ℓ h => (hq ℓ h).1.mono
  set W : ℝ := ∑ ℓ : P, Real.log ((ℓ : ℕ) : ℝ)
  have hW : W = ∑ ℓ ∈ P, Real.log ℓ := sum_coe_sort P fun ℓ : ℕ => Real.log ℓ
  have hw : ∀ ℓ : P, 0 < Real.log ((ℓ : ℕ) : ℝ) := fun ℓ =>
    Real.log_pos (by exact_mod_cast (hP ℓ ℓ.2).one_lt)
  obtain ⟨D, hD, hB⟩ := sumBound_47 (B := addSubmonoidInProof_7 haddImpl hdiag W) hw
    (fun ℓ => quotientOutInProof (q ℓ))
    (fun ℓ a b => a.adjoinEqTop fun hs => b.adjoinEqTop fun hs' => by
      simpa only [idealInclusionIdentity_5, quotientOutIdentity (hm ℓ ℓ.2)] using (hq ℓ ℓ.2).2.1 _ _ hs hs')
    (fun ℓ a => a.adjoinEqTop fun hs => by
      simpa only [idealInclusionIdentity_5, quotientOutIdentity (hm ℓ ℓ.2)] using (hq ℓ ℓ.2).2.2 _ hs)
    (fun a => a.adjoinEqTop fun hs => by
      obtain ⟨x, β, hx, hrel⟩ := AddSubmonoidBddBelowTheory.tendstoBound_2 hs
      refine ⟨AddSubmonoidBddBelowTheory.idealInclusion (isAdmissibleInProof hx β), ∑ j, β j,
        ⟨⟨isAdmissibleInProof hx β⟩, rfl, belowWittVector hdiag hx β⟩, fun ℓ => ?_, fun ℓ => hrel _ (hm ℓ ℓ.2)⟩
      rw [quotientOutIdentity (hm ℓ ℓ.2)]
      exact ((hq ℓ ℓ.2).1.le _ (isAdmissibleInProof hx β)).trans_eq (hdiag x β hx))
    (fun x hx => by
      obtain ⟨a, ha, h⟩ := hx
      rw [ha]
      exact (rLeLog.1 hstar a.s a.valid x.2 (hW ▸ h)).trans_eq ((sum_coe_sort P _).symm.trans
        (sum_congr rfl fun ℓ _ => by rw [quotientOutIdentity (hm ℓ ℓ.2)])))
  let D' : ℕ → MvPolynomialSubringCondition I E →+ ℝ := fun ℓ => if h : ℓ ∈ P then D ⟨ℓ, h⟩ else 0
  have hD' : ∀ ℓ (h : ℓ ∈ P), D' ℓ = D ⟨ℓ, h⟩ := fun ℓ h => dite_eq_left h
  have hΔ : ∀ ℓ ∈ P, ∀ a b c, ValuationSubmonoidCondition (quotientOutInProof (q ℓ)) a b c → D' ℓ a ≤ D' ℓ b + c := fun ℓ h =>
    hD' ℓ h ▸ hD ⟨ℓ, h⟩
  have hS : IsAdmissibleLocalCondition_2 I E J P fun ℓ => matrixInProof_282 (D' ℓ) := rLeLog.2 fun s hs r hr =>
    (hB (AddSubmonoidBddBelowTheory.idealInclusion hs, r) ⟨⟨hs⟩, rfl, hW ▸ hr⟩).trans_eq ((sum_congr rfl fun ℓ _ => by
      rw [matrixEqIdealInclusion _ hs, hD' ℓ ℓ.2]).trans (sum_coe_sort P fun ℓ => Real.log ℓ * matrixInProof_282 (D' ℓ) s))
  refine ⟨_, fun ℓ h => ⟨monoHs_2 (hΔ ℓ h) (hq ℓ h).1 (hq ℓ h).2.1, hsBetaReduce _,
    fun x β hx => ?_⟩, hS⟩
  have hd := isAdmissibleInProof hx β
  refine rIdentity_3 hw (t := fun ℓ : P => matrixInProof_282 (D' ℓ) (FilteredColumnSystem.identitySystem x β)) (fun ℓ => ?_) ?_ ⟨ℓ, h⟩
  · exact ((idealInclusionZeroAddLe (hΔ ℓ ℓ.2) (hm ℓ ℓ.2) (hq ℓ ℓ.2).2.1 hd).trans
      ((hq ℓ ℓ.2).1.le _ hd)).trans_eq (hdiag x β hx)
  · exact (rLeLog.1 hS _ hd (W * ∑ j, β j) (hW ▸ belowWittVector hdiag hx β)).trans_eq
      (sum_coe_sort P _).symm

end ArithmeticProofFramework.FlatRealization
