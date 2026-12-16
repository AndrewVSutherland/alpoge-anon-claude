import P.MilnorWoodMethod.GenericSimpleBranching.Isomorphic
import P.MilnorWoodMethod.GenericSimpleBranching.ShiftIdentity

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PointedCurveAlgebra
open GenusImpl

theorem existsShiftConditionSeparable (cl : CardInjectiveSupportMonomialPrimes) (existsCastSubmatrix : IsAdmissibleSubalgebraCondition) (pf : SubalgebraIsAdmissibleCondition) (nm : SubalgebraIsIntegrallyClosed_2) (sf : IsAdmissibleIsIntegrallyClosed_2)
    {g k d : ℕ} {C : MvPolynomialPolynomialConstBallData ℂ g} (hC : C.IsAdmissibleImpl) (hn : IsIntegrallyClosed C.ring) (hg : 2 * g + 6 ≤ k)
    (hd : d + 1 = 2 * g + k) : ∃ a : Fin k → ℤ, ∀ (a' : Fin (k + 1) → ℂ) (u : ComputableIrreducibleCondition k d),
      ShiftCondition_2 C (fun j => (a j : ℂ)) a' u → (orderEqLeadingCoeff u.2).Separable := by
  have hk : 0 < k := by omega
  have hg' : 2 * g ≤ k := by omega
  obtain ⟨φ, hφ, hβ⟩ := sf g k C hC hn hg
  obtain ⟨a, ha⟩ := ((cl g ℂ C hC).2.2.2.1 k hg' φ.1).1 ⟨φ.2, hφ⟩
  obtain ⟨f, hf, -⟩ := cl.logBound_8 hC (hg'.trans k.le_succ) 0
  obtain ⟨w, -, -, -, hw⟩ := pf g k d Unit ⊤ C.cardLeDistBound (fun _ => C) (fun _ => a) (fun _ => 0) hk hg' hd
    (fun _ => ⟨hC, rfl⟩) (fun _ _ => Algebra.mem_top) (fun _ => Algebra.mem_top) fun _ => Algebra.mem_top
  have hgood := (nm C.ring g k d φ f (w ()) (existsCastSubmatrix.1 g C hC) hk ((hw () φ f ha hf _).2 rfl)).2.2 hn hβ
  obtain ⟨Q, hQ⟩ := separableIffMvPolynomial cl pf hC hk hg' hd
  have hQa := (hQ a 0 (w ()) fun φ f hφ hf => (hw () φ f hφ hf _).2 rfl).1 hgood.2
  obtain ⟨b, hb⟩ := mvPolynomialNeZero_22 (Q := Q) fun h => hQa (by rw [h, map_zero])
  exact ⟨b, fun a' u hu => (hQ _ a' u hu).2 hb⟩

theorem separableIff (cl : CardInjectiveSupportMonomialPrimes) (residueEqZero : IsAdmissibleCoeffConditionCondition_2) {g k d : ℕ} {R : Type} [CommRing R]
    {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) (hk : 0 < k) (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k)
    (a : Fin k → ℤ) : ∃ h : R, ∀ (ρ : R →+* ℂ) (φ f : (C.map ρ).ring), φ.1 = shift (C.map ρ) k (fun j => a j) →
      f.1 = shift (C.map ρ) (k + 1) 0 → ∃ u : ComputableIrreducibleCondition k d, CoeffConditionCondition φ f u ∧ ((orderEqLeadingCoeff u.2).Separable ↔ ρ h ≠ 0) := by
  obtain ⟨c, hc, H⟩ := residueEqZero g k d hk hd
  obtain ⟨φ, hφ, hφ'⟩ := cl.logBound_8 hC hg fun j => (a j : R)
  obtain ⟨f, hf, hf'⟩ := cl.logBound_8 hC (hg.trans k.le_succ) 0
  obtain ⟨e, D, hD⟩ := H R C φ.1 f.1 hC φ.2 f.2 hφ' hf'
  obtain ⟨h, hh⟩ := separableIdentity D d
  refine ⟨h, fun ρ φ' f' h₁ h₂ => ?_⟩
  obtain ⟨u, hu, -, hu'⟩ := hD ρ φ' f' (by simp only [h₁, hφ, ← shiftIdentity, map_intCast])
    (by rw [h₂, hf, shiftEqA, shiftEqA]; rfl)
  exact ⟨u, hu, hh ρ c _ (Int.cast_ne_zero.2 hc) (monicInProof_2 _) (natDegreeEqD _) hu'⟩

theorem hgIsPoint : ArithmeticCondition_142 := by
  intro cl existsCastSubmatrix dl residueEqZero pf nm sf g k d R _ _ _ _ C hC hS hg hd
  have hk : 0 < k := by omega
  have hg' : 2 * g ≤ k := by omega
  have hV : ∀ ρ : R →+* ℂ, (C.map ρ).IsAdmissibleImpl := fun ρ => ((cl g R C hC).2.2.2.2 ℂ ρ).1
  obtain ⟨ι, hι⟩ := existsInjective_2 R
  obtain ⟨a, ha⟩ := existsShiftConditionSeparable cl existsCastSubmatrix pf nm sf (hV ι) (hS ℂ ι hι) hg hd
  obtain ⟨h, hh⟩ := separableIff cl residueEqZero hC hk hg' hd a
  refine ⟨a, h, ?_, fun ρ φ f u hρ hφ hu => ?_⟩
  · obtain ⟨φ, hφ, -⟩ := cl.logBound_8 (hV ι) hg' fun j => (a j : ℂ)
    obtain ⟨f, hf, -⟩ := cl.logBound_8 (hV ι) (hg'.trans k.le_succ) 0
    obtain ⟨u, hu, hs⟩ := hh ι φ f hφ hf
    have hNeInProof := hs.1 (ha 0 u fun φ' f' h₁ h₂ => by
      rwa [Subtype.ext (h₁.trans hφ.symm), Subtype.ext (h₂.trans hf.symm)])
    exact fun h0 => hNeInProof (by rw [h0, map_zero])
  · obtain ⟨f', hf', -⟩ := cl.logBound_8 (hV ρ) (hg'.trans k.le_succ) 0
    obtain ⟨v, hvImpl, hs⟩ := hh ρ φ f' hφ hf'
    have hA := existsCastSubmatrix.1 g _ (hV ρ)
    have huv : orderEqLeadingCoeff u.2 = orderEqLeadingCoeff v.2 := (dl _ g k φ f hA hk hu.1 hu.2.1).1.unique
      ⟨monicInProof_2 _, hu.2.2.2⟩ ⟨monicInProof_2 _, hvImpl.2.2.2⟩
    exact (nm _ g k d φ f u hA hk hu).2.1 (huv ▸ hs.2 hρ)

end Arithmetic.MilnorWood.PointedCurveAlgebra
