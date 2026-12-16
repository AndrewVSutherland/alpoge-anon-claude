module
public import P.NumberFieldHouses.WeightedWittVectors.PrimeDepCondition

@[expose] public section

noncomputable section
namespace Arithmetic.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.BinaryForms

namespace PrimeWittVectorCondition_2

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

variable (p m) in
private def depInProof_41 (v : elimInr (depInProof 3 (m + 1))) : ℤ := if v.1.1 = 1 then 0 else (p : ℤ) ^ v.1.2

omit [Fact p.Prime] in
private theorem univGt (σ : ℤ) (t : Fin 3) :
    WittVectorDegrees.AnalyticAtCondition (WittVectorDegrees.mvPolynomialInProof_14 K fun v => σ * depInProof_41 p m v) (if t = 1 then 0 else σ) m (aevalIdentity p (depInProof 3 (m + 1)) K t) := by
  intro j hj
  have hj' : j < depInProof 3 (m + 1) t := Nat.lt_succ_of_le hj
  let w : elimInr (depInProof 3 (m + 1)) := ⟨(t, j), hj'⟩
  have hc : (aevalIdentity p (depInProof 3 (m + 1)) K t).coeff j = X w := by
    rw [aevalIdentity, WittVector.coeff_mk, dite_eq_left hj']
  have hw : (if t = 1 then 0 else σ) * (p : ℤ) ^ j = σ * depInProof_41 p m w := by
    by_cases ht : t = 1 <;> simp [depInProof_41, w, ht]
  rw [hc, hw]
  exact WittVectorDegrees.mvPolynomialMembership_2 (R := K) (fun v => σ * depInProof_41 p m v) w

private theorem wittVectorGt_3 (σ : ℤ) (θ : WittVector p K) :
    WittVectorDegrees.AnalyticAtCondition (WittVectorDegrees.mvPolynomialInProof_14 K fun v => σ * depInProof_41 p m v) 0 m (WittVector.map (C : K →+* idealMvPowerSeries K (depInProof 3 (m + 1))) θ) := by
  intro j _
  rw [WittVector.map_coeff, zero_mul]
  exact WittVectorDegrees.mvPolynomialMembership _ _

private theorem mulGt_18 (σ : ℤ) (θ : WittVector p K) (e : ℕ) (i : Fin 2) :
    WittVectorDegrees.AnalyticAtCondition (WittVectorDegrees.mvPolynomialInProof_14 K fun v => σ * depInProof_41 p m v) σ m (finrankIdentityDep p K m θ e i) := by
  have h0 := univGt (p := p) (K := K) (m := m) σ 0
  have h1 := univGt (p := p) (K := K) (m := m) σ 1
  have h2 := univGt (p := p) (K := K) (m := m) σ 2
  rw [ite_eq_right (by decide)] at h0 h2
  rw [ite_eq_left rfl] at h1
  have hθ := ((wittVectorGt_3 σ θ).mul h0).of_eqImpl (zero_add σ)
  have hl := ((h1.pow e).mul h2).of_eqImpl (δ := σ) (by ring)
  fin_cases i
  · exact h0
  · exact hθ.add hl

private theorem finsuppEqSum_8 {θ : WittVector p K} {e : ℕ} {a : ProjectiveVarietiesCondition (depInProof 2 (m + 1))} {c : K}
    {b : ProjectiveVarietiesCondition (depInProof 3 (m + 1))} (hb : b ∈ (ev K _ (finrankIdentityDep p K m θ e) (monomial a c)).support) :
    Finsupp.weight (depInProof_41 p m) b = ∑ i, (mapDomainEqDegree p a i : ℤ) := by
  have key : ∀ σ : ℤ, σ * Finsupp.weight (depInProof_41 p m) b ≤ σ * ∑ i, (mapDomainEqDegree p a i : ℤ) := by
    intro σ
    have logHeightLeFinrank : ev K _ (finrankIdentityDep p K m θ e) (monomial a c) ∈
        (WittVectorDegrees.mvPolynomialInProof_14 K fun v => σ * depInProof_41 p m v).F (σ * ∑ i, (mapDomainEqDegree p a i : ℤ)) := by
      refine depMembership_7 (K := K) (dep := depInProof 2 (m + 1)) (WittVectorDegrees.mvPolynomialInProof_14 K fun v => σ * depInProof_41 p m v) (WittVectorDegrees.monotoneMvPolynomial _)
        (fun c => ?_) (z := finrankIdentityDep p K m θ e) (g := fun _ => σ) (fun i j hj => ?_) fun a' ha' => ?_
      · rw [algebraMap_eq]; exact WittVectorDegrees.mvPolynomialMembership _ c
      · exact mulGt_18 σ θ e i j (Nat.le_of_lt_succ hj)
      · rw [Finset.mem_singleton.1 (support_monomial_subset ha'), Finset.mul_sum]
    have hle := WittVectorDegrees.mvPolynomialIffSupport.1 logHeightLeFinrank b hb
    have hσ : Finsupp.weight (fun v => σ * depInProof_41 p m v) b = σ * Finsupp.weight (depInProof_41 p m) b := by
      simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_smul_comm]
    rwa [hσ] at hle
  have h1 := key 1
  have h2 := key (-1)
  linarith

omit [Fact p.Prime] in
private theorem finsuppEqSum_15 (a : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) :
    Finsupp.weight (depInProof_2 p (depInProof 2 (m + 1))) a = ∑ i, mapDomainEqDegree p a i := by
  induction a using Finsupp.induction_linear with
  | zero => simp [mapDomainEqDegree]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp [mapDomainEqDegree]
  | single v k =>
    rw [Finsupp.weight_single, Finset.sum_eq_single v.1.1]
    · simp [mapDomainEqDegree, depInProof_2, Finsupp.weight_single]
    · intro i _ hi
      simp [mapDomainEqDegree, Finsupp.weight_single, Ne.symm hi]
    · simp

private theorem finsuppIdentity_73 {θ : WittVector p K} {e : ℕ} {I : ProjectiveVarietiesCondition (depInProof 2 (m + 1))}
    {P : idealMvPowerSeries K (depInProof 2 (m + 1))} {b : ProjectiveVarietiesCondition (depInProof 3 (m + 1))}
    (hb : b ∈ (ev K _ (finrankIdentityDep p K m θ e) (D p K I P)).support) :
    ∃ a ∈ P.support, (Finsupp.weight (depInProof_2 p (depInProof 2 (m + 1))) a : ℤ) =
      Finsupp.weight (depInProof_41 p m) b + Finsupp.weight (depInProof_2 p (depInProof 2 (m + 1))) I := by
  classical
  rw [(D p K I P).as_sum, map_sum] at hb
  obtain ⟨a', ha', hb'⟩ := Finset.mem_biUnion.1 (support_sum hb)
  obtain ⟨a, ha, htwImpl⟩ := addIdentity_12 ha'
  refine ⟨a, ha, ?_⟩
  rw [finsuppEqSum_8 hb', finsuppEqSum_15, finsuppEqSum_15, htwImpl]
  simp [Finset.sum_add_distrib]

private theorem pMembership_7 {θ : WittVector p K} {e : ℕ} {g : ℝ} {P P' : idealMvPowerSeries K (depInProof 2 (m + 1))} {N : ℕ}
    (h : P + P' ∈ submoduleInProof_85 p K m θ e g)
    (hP : ∀ a ∈ P.support, Finsupp.weight (depInProof_2 p (depInProof 2 (m + 1))) a = N)
    (hP' : ∀ a ∈ P'.support, Finsupp.weight (depInProof_2 p (depInProof 2 (m + 1))) a ≠ N) :
    P ∈ submoduleInProof_85 p K m θ e g := by
  simp only [submoduleInProof_85, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_comp, Function.comp_apply,
    AlgHom.toLinearMap_apply] at h ⊢
  intro I
  have hI : ∀ b ∈ (ev K _ (finrankIdentityDep p K m θ e) (D p K I (P + P'))).support,
      g - ((e : ℝ) + m + 1) * asIdealEqP p 1 I ≤ (b (succPos m) : ℝ) / (p : ℝ) ^ m := h I
  show ∀ b ∈ (ev K _ (finrankIdentityDep p K m θ e) (D p K I P)).support,
    g - ((e : ℝ) + m + 1) * asIdealEqP p 1 I ≤ (b (succPos m) : ℝ) / (p : ℝ) ^ m
  intro b hb
  refine hI b ?_
  have hb' : b ∉ (ev K _ (finrankIdentityDep p K m θ e) (D p K I P')).support := fun hb' => by
    obtain ⟨a, ha, hd⟩ := finsuppIdentity_73 hb
    obtain ⟨a', ha', hd'⟩ := finsuppIdentity_73 hb'
    refine hP' a' ha' ?_
    have := hP a ha
    omega
  rw [map_add, map_add, mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    notMem_support_iff.1 hb', add_zero]
  exact mem_support_iff.1 hb

end PrimeWittVectorCondition_2

open PrimeWittVectorCondition_2 in
theorem supportNonemptyWeightedHomogeneous : PrimeWittVectorCondition_2 := by
  intro p _ K _ m q θ R l T s P N h
  classical
  set P₁ := weightedHomogeneousComponent (depInProof_2 p (depInProof 2 (m + 1))) N P
  have hc : ∀ a, P₁.coeff a =
      if Finsupp.weight (depInProof_2 p (depInProof 2 (m + 1))) a = N then P.coeff a else 0 := fun a =>
    coeff_weightedHomogeneousComponent _ _ _
  have hsupp : ∀ a ∈ P₁.support, Finsupp.weight (depInProof_2 p (depInProof 2 (m + 1))) a = N ∧ a ∈ P.support :=
    fun a ha => by
      rw [mem_support_iff, hc] at ha
      simpa using ha
  have hrestImpl : ∀ a ∈ (P - P₁).support, Finsupp.weight (depInProof_2 p (depInProof 2 (m + 1))) a ≠ N := fun a ha hw => by
    rw [mem_support_iff, coeff_sub, hc, ite_eq_left hw, sub_self] at ha
    exact ha rfl
  simp only [submoduleInProof_78, Submodule.mem_inf, Submodule.mem_iInf] at h ⊢
  refine ⟨depIffSupport.2 fun a ha => depIffSupport.1 h.1 a (hsupp a ha).2, fun v e he torsionPoints_2 => ?_⟩
  refine pMembership_7 (P' := P - P₁) ?_ (fun a ha => (hsupp a ha).1) hrestImpl
  rw [add_sub_cancel]
  exact h.2 v e he torsionPoints_2

end Arithmetic.BinaryForms.WittVectorWeights
