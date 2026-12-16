module
public import P.EffectiveVojtaInequality.RestrictionOfScalars.ArithmeticCondition

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic
namespace MemToAddSubgroupToAddSubgroupTheory
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section gen
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {σ : Type} {dep : σ → ℕ}

theorem depMemSubmoduleDep_21 (ω : σ → ℝ) : (1 : idealMvPowerSeries K dep) ∈ submoduleDep_2 p dep K ω 0 := by
  have h := powMemDep_2 (zero_mem (submoduleDep_2 p dep K ω 0)) 0
  simpa using h

theorem prodMemSubmoduleDep_5 {ω : σ → ℝ} {α : Type} (s : Finset α) (g : α → idealMvPowerSeries K dep) (e : α → ℝ)
    (h : ∀ i ∈ s, g i ∈ submoduleDep_2 p dep K ω (e i)) : ∏ i ∈ s, g i ∈ submoduleDep_2 p dep K ω (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using depMemSubmoduleDep_21 (p := p) (K := K) (dep := dep) ω
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mulMemDep_3 (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem depMembership_12 (ω : σ → ℝ) (v : elimInr dep) : (X v : idealMvPowerSeries K dep) ∈ submoduleDep_2 p dep K ω (ω v.1.1 * natDegreeBound p v) := by
  rw [depIffSupport_2]
  intro a ha
  have ha' : a ∈ (monomial (Finsupp.single v 1) (1 : K)).support := ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha'), asIdealEqP, Finsupp.weight_single, one_smul]

theorem depMemSubmoduleDep_12 (ω : σ → ℝ) (x : K) : (C x : idealMvPowerSeries K dep) ∈ submoduleDep_2 p dep K ω 0 := by
  rw [depIffSupport_2]
  intro a ha
  rw [C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), asIdealEqP, map_zero]

variable (p K dep) in
def depInProof_62 (ω : σ → ℝ) (c : ℝ) : WittVectorDegrees.MulCompatibleAddSubgroups (idealMvPowerSeries K dep) where
  F γ := (submoduleDep_2 p dep K ω (c * γ)).toAddSubgroup
  one := by
    rw [Submodule.mem_toAddSubgroup]
    simpa using depMemSubmoduleDep_21 (p := p) (K := K) (dep := dep) ω
  mul := by
    intro x y a b ha hb
    rw [Submodule.mem_toAddSubgroup] at ha hb ⊢
    have h := mulMemDep_3 ha hb
    rw [Int.cast_add, mul_add]
    exact h

theorem depIffSubmoduleDep_2 {ω : σ → ℝ} {c : ℝ} {γ : ℤ} {x : idealMvPowerSeries K dep} :
    x ∈ (depInProof_62 p K dep ω c).F γ ↔ x ∈ submoduleDep_2 p dep K ω (c * γ) := Iff.rfl
end gen

section lin
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι : Type} {d n : ℕ}

abbrev depInProof_123 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (ι : Type) (d n : ℕ) (ω : ι → ℝ) (l : ι) :
    WittVectorDegrees.MulCompatibleAddSubgroups (idealMvPowerSeries K (fun _ : ι × Fin d => n)) :=
  depInProof_62 p K (fun _ : ι × Fin d => n) (fun q => ω q.1) (ω l * ((p : ℝ) / (p : ℝ) ^ n))

omit [Fact p.Prime] in
theorem finsuppIdentity_4 (ω : ι → ℝ) (l : ι) (j : ℕ) :
    ω l * ((p : ℝ) / (p : ℝ) ^ n) * (((1 * (p : ℤ) ^ j : ℤ)) : ℝ) = ω l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  push_cast
  rw [pow_succ]
  ring

theorem univGt (ω : ι → ℝ) (l : ι) (a : Fin d) (m : ℕ) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_123 p K ι d n ω l) 1 m (aevalIdentity p (fun _ : ι × Fin d => n) K (l, a)) := by
  intro j _
  rw [depIffSubmoduleDep_2]
  simp only [aevalIdentity, WittVector.coeff_mk]
  split_ifs with h
  · have hx := depMembership_12 (p := p) (K := K) (dep := fun _ : ι × Fin d => n) (fun q : ι × Fin d => ω q.1) (⟨((l, a), j), h⟩ : elimInr (fun _ : ι × Fin d => n))
    rw [finsuppIdentity_4]
    exact hx
  · exact zero_mem _

theorem depGt_10 (ω : ι → ℝ) (l : ι) (m : ℕ) (c : WittVector p K) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_123 p K ι d n ω l) 0 m (WittVector.map (C : K →+* idealMvPowerSeries K (fun _ : ι × Fin d => n)) c) := by
  intro j _
  rw [depIffSubmoduleDep_2, WittVector.map_coeff]
  simpa using depMemSubmoduleDep_12 (p := p) (dep := fun _ : ι × Fin d => n) (fun q : ι × Fin d => ω q.1) (c.coeff j)

theorem depGt_11 (ω : ι → ℝ) (l : ι) (m : ℕ) (c : Fin d → WittVector p K) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_123 p K ι d n ω l) 1 m
      (∑ a : Fin d, WittVector.map (C : K →+* idealMvPowerSeries K (fun _ : ι × Fin d => n)) (c a) *
        aevalIdentity p (fun _ : ι × Fin d => n) K (l, a)) :=
  WittVectorDegrees.AnalyticAtCondition.mprInProof fun a _ => ((depGt_10 ω l m (c a)).mul (univGt ω l a m)).of_eqImpl (zero_add 1)

theorem wittVectorMemSubmoduleDep_2 (ω : ι → ℝ) (c : Fin d → Fin d → WittVector p K) (v : elimInr (fun _ : ι × Fin d => n)) :
    (∑ a : Fin d, WittVector.map (C : K →+* idealMvPowerSeries K (fun _ : ι × Fin d => n)) (c v.1.1.2 a) *
        aevalIdentity p (fun _ : ι × Fin d => n) K (v.1.1.1, a)).coeff v.1.2 ∈
      submoduleDep_2 p (fun _ : ι × Fin d => n) K (fun q => ω q.1) ((fun q : ι × Fin d => ω q.1) v.1.1 * natDegreeBound p v) := by
  have h := depGt_11 (n := n) ω v.1.1.1 v.1.2 (c v.1.1.2) v.1.2 le_rfl
  rw [depIffSubmoduleDep_2, finsuppIdentity_4] at h
  exact h
end lin
end MemToAddSubgroupToAddSubgroupTheory

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial MemToAddSubgroupToAddSubgroupTheory in
theorem aevalMonomialMapOne : PrimeWittVectorCondition_23 := by
  intro p _ K _ ι d n c ω a
  simp only [wittVectorAevalIdentity_2, ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  have e : asIdealEqP p (fun q : ι × Fin d => ω q.1) a =
      ∑ v ∈ a.support, (a v : ℝ) * ((fun q : ι × Fin d => ω q.1) v.1.1 * natDegreeBound p v) := by
    simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
  rw [e]
  exact prodMemSubmoduleDep_5 _ _ _ fun v _ => powMemDep_2 (wittVectorMemSubmoduleDep_2 ω c v) (a v)

end Arithmetic
