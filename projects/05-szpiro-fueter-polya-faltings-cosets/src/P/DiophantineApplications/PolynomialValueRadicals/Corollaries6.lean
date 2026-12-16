module
public import P.DiophantineApplications.PolynomialValueRadicals.DescendedBlowupData

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement

def corollariesInProof_24 (e H n : ℕ) : ℕ := maxDescendedBlowupData_2 e (e, H + 1, n)

def corollariesInProof_27 (e H n : ℕ) : ℕ := maxDescendedBlowupData e (e, H + 1, n)

theorem polynomialConditionCastRingHom : CastRingHomSeparableCondition_22 corollariesInProof_24 corollariesInProof_27 := by
  intro f hf H n hH F _ _ B hB
  have hQ : PolynomialCondition_2 (f.map (Int.castRingHom ℚ)) f.natDegree (H + 1) :=
    ((castRingHomNatDegree f hH).mono le_rfl (Nat.le_succ H)).polynomialCondition (Nat.le_add_left 1 H)
  have hk : aevalNcard (f.map (Int.castRingHom ℚ)) ≤ f.natDegree :=
    (aevalNcardLeNatDegree hf).trans (natDegree_map_le)
  exact leZeroLeRfl f.natDegree (f.natDegree, H + 1, n) _ hf hk hQ F B hB

theorem castRingHomInProof_3 {D C : ℕ → ℕ → ℕ → ℕ} (h : CastRingHomSeparableCondition_22 D C) (f : ℤ[X])
    (hf : (f.map (Int.castRingHom ℚ)).Separable) : NumberFieldCondition_43 (f.map (Int.castRingHom ℚ)) := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  set H : ℕ := ∑ i ∈ f.support, (f.coeff i).natAbs
  have hH : ∀ i, |f.coeff i| ≤ (H : ℤ) := by
    intro i
    rw [Int.abs_eq_natAbs]
    by_cases hi : i ∈ f.support
    · exact_mod_cast Finset.single_le_sum (f := fun j => (f.coeff j).natAbs) (fun _ _ => Nat.zero_le _) hi
    · simp only [Polynomial.mem_support_iff, not_not] at hi
      simp [hi]
  refine ⟨1 / ((D f.natDegree H n : ℝ) + 1), by positivity, C f.natDegree H n, ?_⟩
  intro F _ _ B hB
  exact mulLeMulOfNonnegRightValueNonneg hn.le (h f hf H n hH F B hB)

end Corollaries
