import P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.RulesDep
import P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open Arithmetic
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

variable {p : ℕ} [Fact p.Prime]

section degrees
variable {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

omit [Fact p.Prime] in
private theorem supportIdentity_24 (a : ProjectiveVarietiesCondition dep) :
    asIdealEqP p 1 a = ∑ v ∈ a.support, (a v : ℝ) * natDegreeBound p v := by
  rw [asIdealEqP, Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [nsmul_eq_mul, Pi.one_apply, one_mul]

private theorem depMembership_8 : (1 : idealMvPowerSeries K dep) ∈ submoduleDep p dep K 1 0 := by
  simpa using powMemDep (Submodule.zero_mem (submoduleDep p dep K 1 0)) 0

private theorem depMembership_22 : (1 : idealMvPowerSeries K dep) ∈ submoduleDep_2 p dep K 1 0 := by
  simpa using powMemDep_2 (Submodule.zero_mem (submoduleDep_2 p dep K 1 0)) 0

private theorem prodMemDep_3 {σ : Type} (s : Finset σ) (f : σ → idealMvPowerSeries K dep) (e : σ → ℕ)
    (β : σ → ℝ) (h : ∀ v ∈ s, f v ∈ submoduleDep p dep K 1 (β v)) :
    ∏ v ∈ s, f v ^ e v ∈ submoduleDep p dep K 1 (∑ v ∈ s, e v * β v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using depMembership_8
  | insert v s hvImpl ih =>
    rw [Finset.prod_insert hvImpl, Finset.sum_insert hvImpl]
    exact mulMemDep (powMemDep (h v (Finset.mem_insert_self v s)) (e v))
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

private theorem prodMemSubmoduleDep_11 {σ : Type} (s : Finset σ) (f : σ → idealMvPowerSeries K dep) (e : σ → ℕ)
    (β : σ → ℝ) (h : ∀ v ∈ s, f v ∈ submoduleDep_2 p dep K 1 (β v)) :
    ∏ v ∈ s, f v ^ e v ∈ submoduleDep_2 p dep K 1 (∑ v ∈ s, e v * β v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using depMembership_22
  | insert v s hvImpl ih =>
    rw [Finset.prod_insert hvImpl, Finset.sum_insert hvImpl]
    exact mulMemDep_3 (powMemDep_2 (h v (Finset.mem_insert_self v s)) (e v))
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

private theorem depBound {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : idealMvPowerSeries K dep} (hQ : Q ∈ submoduleDep p dep K 1 γ) :
    Q ∈ submoduleDep p dep K 1 γ' :=
  depIffSupport.2 fun a ha => (depIffSupport.1 hQ a ha).trans hγ

private theorem qMemSubmoduleDep {γ : ℝ} {Q : idealMvPowerSeries K dep} (hQ : Q ∈ submoduleDep_2 p dep K 1 γ) :
    Q ∈ submoduleDep p dep K 1 γ :=
  depIffSupport.2 fun a ha => (depIffSupport_2.1 hQ a ha).le

private theorem monomialMemSubmoduleDep_5 (I : ProjectiveVarietiesCondition dep) :
    (monomial I 1 : idealMvPowerSeries K dep) ∈ submoduleDep_2 p dep K 1 (asIdealEqP p 1 I) :=
  depIffSupport_2.2 fun a ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]

private theorem qEqZero_15 {γ : ℝ} (hγ : γ < 0) {Q : idealMvPowerSeries K dep}
    (hQ : Q ∈ submoduleDep_2 p dep K 1 γ) : Q = 0 := by
  refine support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
  have h0 := degreeNonneg (p := p) (ω := 1) (fun _ => zero_le_one) a
  rw [depIffSupport_2.1 hQ a ha] at h0
  exact absurd h0 (not_le.2 hγ)
end degrees

section values
variable {K : Type} [Field K] {ι ι' : Type} (dep : ι → ℕ) (naturalInProof_37 : ι' → ℕ)

theorem depMemSubmoduleDep_4 (z : Pt p ι (idealMvPowerSeries K naturalInProof_37)) {c : ℝ} (hc : 0 ≤ c)
    (hz : ∀ l, ∀ j < dep l,
      (z l).coeff j ∈ submoduleDep p naturalInProof_37 K 1 (c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (dep l))))
    {Q : idealMvPowerSeries K dep} {γ : ℝ} (hQ : Q ∈ submoduleDep p dep K 1 γ) : ev K dep z Q ∈ submoduleDep p naturalInProof_37 K 1 (c * γ) := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [ev, aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (depBound ?_ (prodMemDep_3 a.support _ a (fun v => c * natDegreeBound p v)
    fun v _ => hz v.1.1 v.1.2 v.2))
  calc ∑ v ∈ a.support, (a v : ℝ) * (c * natDegreeBound p v) = c * asIdealEqP p 1 a := by
        rw [supportIdentity_24, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ ≤ c * γ := mul_le_mul_of_nonneg_left (depIffSupport.1 hQ a ha) hc

theorem depMemSubmoduleDep_10 (z : Pt p ι (idealMvPowerSeries K naturalInProof_37)) {c : ℝ}
    (hz : ∀ l, ∀ j < dep l,
      (z l).coeff j ∈ submoduleDep_2 p naturalInProof_37 K 1 (c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (dep l))))
    {Q : idealMvPowerSeries K dep} {γ : ℝ} (hQ : Q ∈ submoduleDep_2 p dep K 1 γ) : ev K dep z Q ∈ submoduleDep_2 p naturalInProof_37 K 1 (c * γ) := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [ev, aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  have h := prodMemSubmoduleDep_11 a.support _ a (fun v => c * natDegreeBound p v) fun v _ => hz v.1.1 v.1.2 v.2
  have e : ∑ v ∈ a.support, (a v : ℝ) * (c * natDegreeBound p v) = c * γ := by
    rw [← depIffSupport_2.1 hQ a ha, supportIdentity_24, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e] at h
  exact h
end values

section taylor
variable {K : Type} [Field K] {ι κ : Type} {N n k : ℕ}

theorem supportLtMonomial (Q : idealMvPowerSeries K fun _ : Fin N => n) {γ c : ℝ} (hQ : Q ∈ submoduleDep_2 p _ K 1 γ)
    (hγ : γ ≤ k) (hc : 0 ≤ c) (xNeZeroIsHomogeneousXNotMem ε : Pt p (Fin N) (idealMvPowerSeries K fun _ : ι => n))
    (r : Pt p κ (idealMvPowerSeries K fun _ : ι => n)) (E : Pt p (Fin N) (idealMvPowerSeries K fun _ : κ => n))
    (hClosedBallMembership : ∀ j, ∀ l < n, (xNeZeroIsHomogeneousXNotMem j).coeff l ∈ submoduleDep p _ K 1 (c * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ n)))
    (hE : ∀ j, ∀ l < n, (E j).coeff l ∈ submoduleDep_2 p _ K 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ n))
    (hε : ∀ j,
      WittVector.truncate n (ε j) = WittVector.truncate n (Pt.map (ev K _ r).toRingHom E j)) :
    ev K _ (xNeZeroIsHomogeneousXNotMem + ε) Q - ∑ I ∈ (isRelPrimeBind p _ K Q).support with asIdealEqP p 1 I < 1,
        ev K _ xNeZeroIsHomogeneousXNotMem (D p K I Q) * ev K _ ε (monomial I 1) ∈
      submoduleInProof_15 p K n k r * submoduleDep p _ K 1 (c * γ) := by
  classical
  rw [ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.aevalIdentity_10 xNeZeroIsHomogeneousXNotMem ε Q subset_rfl,
    ← Finset.sum_filter_add_sum_filter_not _ (fun I => asIdealEqP p 1 I < 1), add_sub_cancel_left]
  refine Submodule.sum_mem _ fun I hI => ?_
  rw [Finset.mem_filter, not_lt] at hI
  have hD := depMembership_10 I hQ
  by_cases hIntegrableIdentity_4 : asIdealEqP p 1 I ≤ γ
  · have logHeightLeFinrank : ev K _ ε (monomial I 1) = ev K _ r (ev K _ E (monomial I 1)) := by
      rw [ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.evalIdentity_5 (K := K) (dep := fun _ : Fin N => n) hε,
        AlgHom.toRingHom_eq_coe, subfieldIdentity]
    have dependsOnInProof_18 : ev K _ E (monomial I 1) ∈ submoduleDep_2 p (fun _ : κ => n) K 1 (asIdealEqP p 1 I) := by
      have h := depMemSubmoduleDep_10 (fun _ : Fin N => n) (fun _ : κ => n) E (c := 1)
        (fun j l hl => by rw [one_mul]; exact hE j l hl) (monomialMemSubmoduleDep_5 I)
      rwa [one_mul] at h
    rw [mul_comm (ev K (fun _ : Fin N => n) xNeZeroIsHomogeneousXNotMem (D p K I Q))]
    refine Submodule.mul_mem_mul ?_ ?_
    · rw [logHeightLeFinrank]
      refine Submodule.mem_map_of_mem (f := (ev K (fun _ : κ => n) r).toLinearMap) ⟨?_, ?_⟩
      · exact depIffSupport_3.2 fun a ha => (depIffSupport_2.1 dependsOnInProof_18 a ha).symm ▸ hI.2
      · exact depIffSupport.2 fun a ha => (depIffSupport_2.1 dependsOnInProof_18 a ha).trans_le (hIntegrableIdentity_4.trans hγ)
    · refine depBound ?_ (depMemSubmoduleDep_4 (fun _ : Fin N => n) (fun _ : ι => n) xNeZeroIsHomogeneousXNotMem hc hClosedBallMembership
        (qMemSubmoduleDep hD))
      exact mul_le_mul_of_nonneg_left
        (sub_le_self _ (degreeNonneg (ω := 1) (fun _ => zero_le_one) I)) hc
  · rw [qEqZero_15 (sub_neg.2 (not_le.1 hIntegrableIdentity_4)) hD, map_zero, zero_mul]
    exact Submodule.zero_mem _
end taylor

end ExplicitBounds.SubspaceTheorem

end
