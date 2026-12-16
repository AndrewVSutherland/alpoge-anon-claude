import P.AbcPolynomialMethod.BinaryFormAbc.ArithmeticMonicConditionCondition
import P.AbcPolynomialMethod.AbcNullCertificates.ArithmeticBoundedDegree
import P.AbcPolynomialMethod.DerivativeIdealElimination.Elim

section

noncomputable section
namespace Arithmetic.BinaryForms.MonicCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

namespace PrimeWittVectorCondition_2

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

variable (p m) in
private def depInProof_41 (v : elimInr (depInProof 3 (m + 1))) : ℤ := if v.1.1 = 1 then 0 else (p : ℤ) ^ v.1.2

omit [Fact p.Prime] in
private theorem univGt (σ : ℤ) (t : Fin 3) :
    WittVectorDegrees.AnalyticAtCondition (WittVectorDegrees.mvPolynomialInProof_14 K fun v => σ * depInProof_41 p m v) (if t = 1 then 0 else σ) m
        (aevalIdentity p (depInProof 3 (m + 1)) K t) := by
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
    WittVectorDegrees.AnalyticAtCondition (WittVectorDegrees.mvPolynomialInProof_14 K fun v => σ * depInProof_41 p m v) 0 m
        (WittVector.map (C : K →+* idealMvPowerSeries K (depInProof 3 (m + 1))) θ) := by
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
      refine depMembership_7 (K := K) (dep := depInProof 2 (m + 1)) (WittVectorDegrees.mvPolynomialInProof_14 K fun v => σ * depInProof_41 p m v)
          (WittVectorDegrees.monotoneMvPolynomial _)
        (fun c => ?_) (z := finrankIdentityDep p K m θ e) (g := fun _ => σ)
            (fun i j hj => ?_) fun a' ha' => ?_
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

private theorem finsuppIdentity_32 {θ : WittVector p K} {e : ℕ} {I : ProjectiveVarietiesCondition (depInProof 2 (m + 1))}
    {P : idealMvPowerSeries K (depInProof 2 (m + 1))} {b : ProjectiveVarietiesCondition (depInProof 3 (m + 1))}
    (hb : b ∈ (ev K _ (finrankIdentityDep p K m θ e) (D p K I P)).support) :
    ∃ a ∈ P.support,
      asIdealEqP p 1 a = (Finsupp.weight (depInProof_41 p m) b : ℤ) *
              ((p : ℝ) / (p : ℝ) ^ (m + 1)) + asIdealEqP p 1 I := by
  classical
  rw [(D p K I P).as_sum, map_sum] at hb
  obtain ⟨a', ha', hb'⟩ := Finset.mem_biUnion.1 (support_sum hb)
  obtain ⟨a, ha, htwImpl⟩ := addIdentity_12 ha'
  refine ⟨a, ha, ?_⟩
  rw [finsuppEqSum_8 hb']
  simp only [depIdentity, htwImpl, Pi.add_apply, Pi.one_apply, Fin.sum_univ_two]
  push_cast
  ring

private theorem pMembership_7 {θ : WittVector p K} {e : ℕ} {g γ : ℝ} {P P' : idealMvPowerSeries K (depInProof 2 (m + 1))}
    (h : P + P' ∈ submoduleInProof_85 p K m θ e g) (hP : ∀ a ∈ P.support, asIdealEqP p 1 a = γ)
    (hP' : ∀ a ∈ P'.support, asIdealEqP p 1 a ≠ γ) : P ∈ submoduleInProof_85 p K m θ e g := by
  simp only [submoduleInProof_85, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_comp,
      Function.comp_apply,
    AlgHom.toLinearMap_apply] at h ⊢
  intro I
  have hI : ∀ b ∈ (ev K _ (finrankIdentityDep p K m θ e) (D p K I (P + P'))).support,
      g - ((e : ℝ) + m + 1) * asIdealEqP p 1 I ≤ (b (succPos m) : ℝ) / (p : ℝ) ^ m := h I
  show ∀ b ∈ (ev K _ (finrankIdentityDep p K m θ e) (D p K I P)).support,
    g - ((e : ℝ) + m + 1) * asIdealEqP p 1 I ≤ (b (succPos m) : ℝ) / (p : ℝ) ^ m
  intro b hb
  refine hI b ?_
  have hb' : b ∉ (ev K _ (finrankIdentityDep p K m θ e) (D p K I P')).support := fun hb' => by
    obtain ⟨a, ha, hd⟩ := finsuppIdentity_32 hb
    obtain ⟨a', ha', hd'⟩ := finsuppIdentity_32 hb'
    exact hP' a' ha' (by rw [hd', ← hd, hP a ha])
  rw [map_add, map_add, mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    notMem_support_iff.1 hb', add_zero]
  exact mem_support_iff.1 hb

end PrimeWittVectorCondition_2

open PrimeWittVectorCondition_2 in
theorem supportNonemptyWeightedHomogeneous : PrimeWittVectorCondition_2 := by
  intro p _ K _ m q θ r l T s P h h0
  classical
  obtain ⟨a₀, ha₀⟩ := support_nonempty.2 h0
  set P₁ := weightedHomogeneousComponent (fun v => (1 : Fin 2 → ℝ) v.1.1 * natDegreeBound p v) (asIdealEqP p 1 a₀) P
  have hc : ∀ a, P₁.coeff a = if asIdealEqP p 1 a = asIdealEqP p 1 a₀ then P.coeff a else 0 := fun a =>
    coeff_weightedHomogeneousComponent _ _ _
  have hsupp : ∀ a ∈ P₁.support, asIdealEqP p 1 a = asIdealEqP p 1 a₀ ∧ a ∈ P.support := fun a ha => by
    rw [mem_support_iff, hc] at ha
    simpa using ha
  have hrestImpl : ∀ a ∈ (P - P₁).support, asIdealEqP p 1 a ≠ asIdealEqP p 1 a₀ := fun a ha hdegImpl => by
    rw [mem_support_iff, coeff_sub, hc, ite_eq_left hdegImpl, sub_self] at ha
    exact ha rfl
  refine ⟨P₁, asIdealEqP p 1 a₀, fun hz => ?_, ?_, depIffSupport_2.2 fun a ha => (hsupp a ha).1⟩
  · have := hc a₀
    rw [hz, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    exact mem_support_iff.1 ha₀ this.symm
  simp only [submoduleInProof_78, Submodule.mem_inf, Submodule.mem_iInf] at h ⊢
  refine ⟨depIffSupport.2 fun a ha => depIffSupport.1 h.1 a (hsupp a ha).2, fun v e he torsionPoints_2 => ?_⟩
  refine pMembership_7 (P' := P - P₁) ?_ (fun a ha => (hsupp a ha).1) hrestImpl
  rw [add_sub_cancel]
  exact h.2 v e he torsionPoints_2

end Arithmetic.BinaryForms.MonicCondition

end

end

namespace Arithmetic.BinaryForms.MonicCondition

theorem factorialMulLeMulRight (m N : ℕ) (hN : 2 * m + 3 ≤ N) : PrimeCharPCondition_31 m N ((N + 1) ^ (4 * m + 2)) := by
  have le : WittCoordinateVanishing.factorialInProof_5 2 m N ≤ (N + 1) ^ (4 * m + 2) :=
    calc _ ≤ (N + 1) * (N + 1) * (N + 1) ^ (2 * m) * (N + 1) ^ (2 * m) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
            ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by omega) _)))
      _ = _ := by ring
  intro p _ hp K _ _ Q γ h₀ h₁ h₂
  obtain ⟨h, δ, a, b, c, e⟩ := WittCoordinateVanishing.elim p K 2 m N Q γ (by omega) (le.trans_lt hp) h₀ h₁ h₂
  exact ⟨h, δ, a, b, c.trans le, e⟩

theorem factorialInProof_40 (q : ℕ) : IhCasesCondition q (arithmeticMonicCondition q) (sizeDepthFactorial q) (arithmeticMonicCondition_5 q) :=
  zeroLe (mulLeMulRightSupp (infiniteOfInjective finCasesArithmeticAction) castNeZeroOut)
      (supportNonemptySubmod degreeNonnegZeroLeOne supportNonemptyWeightedHomogeneous)
    (fun q l => Arithmetic.E.MonicCondition.filterInProof.outPrime_3 2 q _ _ l
      (Arithmetic.E.MonicCondition.filterInProof.arithmeticBoundedDegree 2 (q + 1) (arithmeticMonicCondition_2 q) (arithmeticMonicCondition_4 q) (unfoldMulLeMulLeft q).1
          (unfoldMulLeMulLeft q).2 l))
    factorialMulLeMulRight q

end Arithmetic.BinaryForms.MonicCondition
