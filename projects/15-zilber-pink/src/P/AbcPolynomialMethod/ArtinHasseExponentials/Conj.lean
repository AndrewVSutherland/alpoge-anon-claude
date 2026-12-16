module
public import P.AbcPolynomialMethod.ArtinHasseExponentials.SubalgebraMvPolynomial

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.VarPderivCTheory
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

section ring
variable {K : Type} [CommRing K] {y : elimInr dep}

theorem finsuppIdentity_35 (x : elimInr dep) (Q R : idealMvPowerSeries K dep) :
    D p K (Finsupp.single x 1) (Q * R) =
      Q * D p K (Finsupp.single x 1) R + R * D p K (Finsupp.single x 1) Q := by
  simp only [finsuppEqElimInr x (Q * R), finsuppEqElimInr x Q, finsuppEqElimInr x R, pderiv_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Fintype.sum_congr _ _ fun u => by ring

omit [Fintype ι] in
theorem finsuppMembership_2 (hy : y.1.2 + 1 = dep y.1.1) (x u : elimInr dep) :
    D p K (Finsupp.single x 1) (X u) ∈ subalgebraMvPolynomial K y := by
  refine supported_mono ?_ (finsuppIdentity_18 x u).2.2
  rintro t ⟨h1, h2⟩ rfl
  have hu := u.2
  rw [← h1] at hu
  omega

theorem finsuppMembership_4 (hy : y.1.2 + 1 = dep y.1.1) (x : elimInr dep) {a : idealMvPowerSeries K dep}
    (ha : a ∈ subalgebraMvPolynomial K y) : D p K (Finsupp.single x 1) a ∈ subalgebraMvPolynomial K y := by
  have h1 := finsuppIdentity_35 (p := p) x (1 : idealMvPowerSeries K dep) 1
  rw [mul_one, one_mul] at h1
  have h0 : D p K (Finsupp.single x 1) 1 = 0 := by linear_combination -h1
  induction ha using Algebra.adjoin_induction with
  | mem a ha => obtain ⟨u, -, rfl⟩ := ha; exact finsuppMembership_2 hy x u
  | algebraMap c => rw [Algebra.algebraMap_eq_smul_one, map_smul, h0, smul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b ha' hb' ha hb => rw [finsuppIdentity_35]; exact add_mem (mul_mem ha' hb) (mul_mem hb' ha)

theorem finsuppEqPderiv (hy : y.1.2 + 1 = dep y.1.1) (Q : idealMvPowerSeries K dep) :
    D p K (Finsupp.single y 1) Q = pderiv y Q := by
  rw [finsuppEqElimInr, Fintype.sum_eq_single y, (finsuppIdentity_18 y y).1 rfl, one_mul]
  intro u hu
  refine mul_eq_zero_of_left ((finsuppIdentity_18 y u).2.1 (or_iff_not_imp_left.2 fun h => ?_)) _
  have hl := not_not.1 h
  have hu' := u.2
  rw [hl] at hu'
  exact lt_of_le_of_ne (by omega) fun e => hu (Subtype.ext (Prod.ext hl e))

variable (K y) in
def conj (E : Module.End K (idealMvPowerSeries K dep)) : Polynomial (subalgebraMvPolynomial K y) →+ Polynomial (subalgebraMvPolynomial K y) :=
  AddMonoidHom.mk' (fun f => θ K y (E (ε K y f))) fun f g => by rw [map_add, map_add, map_add]

omit [Fintype ι] in
theorem conjIdentity_3 (E : Module.End K (idealMvPowerSeries K dep)) (f : Polynomial (subalgebraMvPolynomial K y)) :
    conj K y E f = θ K y (E (ε K y f)) := rfl

omit [Fintype ι] in
theorem conjEqPow (E : Module.End K (idealMvPowerSeries K dep)) (i : ℕ) (Q : idealMvPowerSeries K dep) :
    (conj K y E)^[i] (θ K y Q) = θ K y ((E ^ i) Q) := by
  have h : Function.Semiconj (θ K y) E (conj K y E) := fun Q => by rw [conjIdentity_3, qIdentity_3]
  rw [← (h.iterate_right i).eq, Module.End.pow_apply]

theorem conjFinsupp (hy : y.1.2 + 1 = dep y.1.1) (x : elimInr dep) :
    ConstVarSaturationData (conj K y (D p K (Finsupp.single x 1))) where
  mul f g := by simp only [conjIdentity_3, map_mul, finsuppIdentity_35, map_add, fIdentity_8]
  const a := ⟨⟨_, finsuppMembership_4 hy x a.2⟩, by rw [conjIdentity_3, polynomialEqA]; exact polynomialIdentity_34 ⟨_, _⟩⟩
  var := ⟨⟨_, finsuppMembership_2 hy x y⟩, by rw [conjIdentity_3, polynomialIdentity_31]; exact polynomialIdentity_34 ⟨_, _⟩⟩

theorem powMemSubmoduleDep_4 {ω : ι → ℝ} {γ : ℝ} {Q : idealMvPowerSeries K dep} (h : Q ∈ submoduleDep_2 p dep K ω γ) (I : ProjectiveVarietiesCondition dep)
    (i : ℕ) : (D p K I ^ i) Q ∈ submoduleDep_2 p dep K ω (γ - i * asIdealEqP p ω I) := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    have e : γ - ↑(i + 1) * asIdealEqP p ω I = γ - i * asIdealEqP p ω I - asIdealEqP p ω I := by push_cast; ring
    rw [pow_succ', Module.End.mul_apply, e]
    exact depMembership_10 I ih

omit [Fintype ι] [DecidableEq ι] in
theorem oneIdentity_80 (hy : y.1.2 + 1 = dep y.1.1) : natDegreeBound p y = 1 := by
  rw [natDegreeBound, hy]
  exact div_self (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))

theorem mulIdentity_569 {ω : ι → ℝ} {I J : ProjectiveVarietiesCondition dep} {k : ℕ} (h : mapDomainEqDegree p J = k • mapDomainEqDegree p I) :
    asIdealEqP p ω J = k * asIdealEqP p ω I := by
  rw [depIdentity, depIdentity, h, Finset.mul_sum]
  exact Fintype.sum_congr _ _ fun l => by simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
end ring

variable {K : Type} [Field K] [Infinite K]

theorem powMemIdeal_4 (I : ProjectiveVarietiesCondition dep) (i : ℕ) {c : ℝ} (h : i * asIdealEqP p 1 I ≤ c) (Q : idealMvPowerSeries K dep) :
    (D p K I ^ i) Q ∈ Ideal.span {x | ∃ J : ProjectiveVarietiesCondition dep, asIdealEqP p 1 J ≤ c ∧ x = D p K J Q} := by
  have hS : {E | ∃ J : ProjectiveVarietiesCondition dep, mapDomainEqDegree p J = i • mapDomainEqDegree p I ∧ E = D p K J} ⊆
      ((Ideal.span {x | ∃ J : ProjectiveVarietiesCondition dep, asIdealEqP p 1 J ≤ c ∧ x = D p K J Q}).restrictScalars K).comap
        (LinearMap.applyₗ Q) := by
    rintro _ ⟨J, hJImpl, rfl⟩
    show D p K J Q ∈ Ideal.span _
    exact Ideal.subset_span ⟨J, (mulIdentity_569 hJImpl).trans_le h, rfl⟩
  exact Submodule.span_le.2 hS (powMemSubmodule_3 (p := p) (K := K) I i)

theorem sIdentity_4 [CharP K p] {y : elimInr dep} (hy : y.1.2 + 1 = dep y.1.1) (hy0 : y.1.2 ≠ 0) :
    ∃ x : elimInr dep, natDegreeBound p x * p = 1 ∧
      ∀ Q : idealMvPowerSeries K dep, (D p K (Finsupp.single x 1) ^ p) Q = pderiv y Q := by
  obtain ⟨⟨l, _ | j⟩, hj⟩ := y
  · exact (hy0 rfl).elim
  refine ⟨⟨(l, j), by dsimp only at hj ⊢; omega⟩, ?_, fun Q => ?_⟩
  · rw [← oneIdentity_80 (p := p) hy]
    simp only [natDegreeBound, div_mul_eq_mul_div, ← pow_succ]
  · rw [finsuppIdentity_21 l j 1 hj]
    exact finsuppEqPderiv hy Q

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.VarPderivCTheory
