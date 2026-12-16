import P.NumberFieldHouses.FixedDegreeWittVectors.Chart

noncomputable section
namespace Arithmetic.FixedDegree.PrimeCondition_8
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.FixedDegree

variable {p : ℕ} [Fact p.Prime]

def elimInr_11 {κ κ' : Type} (n : ℕ) (f : κ' → κ) (v : elimInr fun _ : κ' => n) : elimInr fun _ : κ => n :=
  ⟨(f v.1.1, v.1.2), v.2⟩

omit [Fact p.Prime] in
theorem finsuppIdentity_5 {κ κ' : Type} {n : ℕ} (f : κ' → κ) (a : ProjectiveVarietiesCondition fun _ : κ' => n) :
    asIdealEqP p (1 : κ → ℝ) (Finsupp.mapDomain (elimInr_11 n f) a) = asIdealEqP p 1 a := by
  unfold asIdealEqP
  rw [Finsupp.weight_apply, Finsupp.weight_apply]
  exact (Finsupp.sum_mapDomain_index (h := fun (i : elimInr fun _ : κ => n) (c : ℕ) => c • ((1 : κ → ℝ) i.1.1 * natDegreeBound p i))
    (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)).trans rfl

theorem renameMembership {κ κ' R : Type} [CommRing R] {n : ℕ} (f : κ' → κ) {γ γ' : ℝ} (h : γ ≤ γ')
    {P : idealMvPowerSeries R fun _ : κ' => n} (hP : P ∈ submoduleDep p (fun _ : κ' => n) R 1 γ) :
    rename (elimInr_11 n f) P ∈ submoduleDep p (fun _ : κ => n) R 1 γ' := by
  rw [depIffSupport] at hP ⊢
  intro b hb
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ P b (mem_support_iff.1 hb)
  rw [finsuppIdentity_5]
  exact (hP u (mem_support_iff.2 hu)).trans h

theorem renameMemDep {κ κ' R : Type} [CommRing R] {n : ℕ} (f : κ' → κ) {γ : ℝ} {P : idealMvPowerSeries R fun _ : κ' => n}
    (hP : P ∈ submoduleDep_3 p (fun _ : κ' => n) R 1 γ) : rename (elimInr_11 n f) P ∈ submoduleDep_3 p (fun _ : κ => n) R 1 γ := by
  rw [depIffSupport_3] at hP ⊢
  intro b hb
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ P b (mem_support_iff.1 hb)
  rw [finsuppIdentity_5]
  exact hP u (mem_support_iff.2 hu)

end PrimeCondition_8

open MvPolynomial

theorem primeCondition_4 : PrimeCondition_8 := by
  intro p _ K S κ κ' _ _ _ n k k' r e hk y hy
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hy
  refine Submodule.mem_map.2 ⟨rename (PrimeCondition_8.elimInr_11 n e) P,
    ⟨PrimeCondition_8.renameMemDep e hP.1, PrimeCondition_8.renameMembership e (Nat.cast_le.2 hk) hP.2⟩, ?_⟩
  show aeval _ (rename _ P) = aeval _ P
  rw [aeval_rename]
  rfl

end Arithmetic.FixedDegree
