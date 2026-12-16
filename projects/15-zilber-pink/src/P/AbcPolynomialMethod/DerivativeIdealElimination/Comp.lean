module
public import P.AbcPolynomialMethod.DerivativeIdealElimination.IdealDep

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.FinsuppWeightTheory
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {K : Type} [Field K]

omit [Fintype ι] [DecidableEq ι] in
theorem idealDepBound {c c' : ℝ} (h : c ≤ c') (Q : idealMvPowerSeries K dep) : idealDep p c Q ≤ idealDep p c' Q :=
  Ideal.span_le.2 fun _ ⟨I, hI, e⟩ => Ideal.subset_span ⟨I, hI.trans h, e⟩

omit [Fintype ι] [DecidableEq ι] in
theorem supportedMembership_3 {c : ℝ} {I : ProjectiveVarietiesCondition dep} (h : asIdealEqP p 1 I ≤ c) (Q : idealMvPowerSeries K dep) : D p K I Q ∈ idealDep p c Q :=
  Ideal.subset_span ⟨I, h, rfl⟩

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem depEqZero_3 (ω : ι → ℝ) : asIdealEqP p ω (0 : ProjectiveVarietiesCondition dep) = 0 := by simp [asIdealEqP]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem finsuppEqMul (v : elimInr dep) (k : ℕ) : asIdealEqP p 1 (Finsupp.single v k) = k * natDegreeBound p v := by
  simp [asIdealEqP, Finsupp.weight_single, nsmul_eq_mul]

omit [Fintype ι] [DecidableEq ι] in
theorem qMemIdealDep {c : ℝ} (h : 0 ≤ c) (Q : idealMvPowerSeries K dep) : Q ∈ idealDep p c Q := by
  simpa [depEqOne] using supportedMembership_3 (p := p) (I := (0 : ProjectiveVarietiesCondition dep)) (by simpa [depEqZero_3] using h) Q

omit [Fintype ι] [DecidableEq ι] in
theorem valueNonneg_32 (a : ProjectiveVarietiesCondition dep) : 0 ≤ asIdealEqP p 1 a := degreeNonneg (fun _ => by norm_num) a

theorem addIdentity_582 {I J L : ProjectiveVarietiesCondition dep} (h : mapDomainEqDegree p L = mapDomainEqDegree p I + mapDomainEqDegree p J) :
    asIdealEqP p 1 L = asIdealEqP p 1 I + asIdealEqP p 1 J := by
  simp only [depIdentity, h, Pi.add_apply, Nat.cast_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem idealDepMembership_3 (I J : ProjectiveVarietiesCondition dep) (Q : idealMvPowerSeries K dep) :
    D p K I (D p K J Q) ∈ idealDep p (asIdealEqP p 1 J + asIdealEqP p 1 I) Q := by
  rw [show D p K I (D p K J Q) = (D p K I * D p K J) Q from rfl, mulEqDepIdentity, LinearMap.sum_apply]
  refine Ideal.sum_mem _ fun L hL => ?_
  rw [LinearMap.smul_apply, smul_eq_C_mul]
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hL
  exact Ideal.mul_mem_left _ _ (supportedMembership_3 ((addIdentity_582 hL).le.trans (add_comm _ _).le) Q)

theorem idealDepMembership {c : ℝ} {Q R : idealMvPowerSeries K dep} (h : R ∈ idealDep p c Q) (I : ProjectiveVarietiesCondition dep) :
    D p K I R ∈ idealDep p (c + asIdealEqP p 1 I) Q := by
  induction h using Submodule.span_induction generalizing I with
  | mem x hx =>
    obtain ⟨J, hJImpl, rfl⟩ := hx
    exact idealDepBound (by linarith) Q (idealDepMembership_3 I J Q)
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using Ideal.add_mem _ (hx I) (hy I)
  | smul A x _ hx =>
    rw [smul_eq_mul, mulEqHasAntidiagonal]
    refine Ideal.sum_mem _ fun q hq => ?_
    have hq' := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
    refine Ideal.mul_mem_left _ _ (idealDepBound ?_ Q (hx q.2))
    rw [← hq', mLeAdd]
    linarith [valueNonneg_32 (p := p) q.1]

theorem powMemIdealDep (I : ProjectiveVarietiesCondition dep) (k : ℕ) (Q : idealMvPowerSeries K dep) :
    (D p K I ^ k) Q ∈ idealDep p (k * asIdealEqP p 1 I) Q := by
  induction k with
  | zero => simpa using qMemIdealDep (p := p) le_rfl Q
  | succ k ih => simpa [pow_succ', add_mul] using idealDepMembership ih I

theorem powMemDep_7 (I : ProjectiveVarietiesCondition dep) (k : ℕ) {Q : idealMvPowerSeries K dep} {γ : ℝ} (h : Q ∈ submoduleDep_2 p dep K 1 γ) :
    (D p K I ^ k) Q ∈ submoduleDep_2 p dep K 1 (γ - k * asIdealEqP p 1 I) := by
  induction k with
  | zero => simpa using h
  | succ k ih => simpa [pow_succ', add_mul, sub_add_eq_sub_sub] using depMembership_10 I ih

omit [Fintype ι] [DecidableEq ι] in
theorem valueNonneg_67 {Q : idealMvPowerSeries K dep} {γ : ℝ} (hQ : Q ≠ 0) (h : Q ∈ submoduleDep_2 p dep K 1 γ) : 0 ≤ γ := by
  obtain ⟨a, ha⟩ := ne_zero_iff.1 hQ
  linarith [depIffSupport_2.1 h a (mem_support_iff.2 ha), valueNonneg_32 (p := p) a]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem monomialMemDep_3 (ω : ι → ℝ) (a : ProjectiveVarietiesCondition dep) (c : K) :
    monomial a c ∈ submoduleDep_2 p dep K ω (asIdealEqP p ω a) := by
  intro b hb
  obtain rfl := Finset.mem_singleton.1 (support_monomial_subset hb)
  rfl

section submoduleIdentity
open Classical in
variable (p dep K) in
def comp (δ : ℝ) : idealMvPowerSeries K dep →ₗ[K] idealMvPowerSeries K dep :=
  weightedHomogeneousComponent (fun v : elimInr dep => (1 : ι → ℝ) v.1.1 * natDegreeBound p v) δ

omit [Fintype ι] [DecidableEq ι] in
theorem isWeightedHomogeneousElimInr {Q : idealMvPowerSeries K dep} {γ : ℝ} (h : Q ∈ submoduleDep_2 p dep K 1 γ) :
    IsWeightedHomogeneous (fun v : elimInr dep => (1 : ι → ℝ) v.1.1 * natDegreeBound p v) Q γ :=
  fun a ha => depIffSupport_2.1 h a (mem_support_iff.2 ha)

omit [Fintype ι] [DecidableEq ι] in
theorem depEqQ_2 {Q : idealMvPowerSeries K dep} {γ : ℝ} (h : Q ∈ submoduleDep_2 p dep K 1 γ) : comp p dep K γ Q = Q :=
  (isWeightedHomogeneousElimInr h).weightedHomogeneousComponent_same

omit [Fintype ι] [DecidableEq ι] in
theorem depEqZero_12 {Q : idealMvPowerSeries K dep} {γ δ : ℝ} (h : Q ∈ submoduleDep_2 p dep K 1 γ) (hδ : δ ≠ γ) :
    comp p dep K δ Q = 0 :=
  (isWeightedHomogeneousElimInr h).weightedHomogeneousComponent_ne δ hδ

theorem depMemSubmodule {c γ δ : ℝ} {Q R : idealMvPowerSeries K dep} (hQ : Q ∈ submoduleDep_2 p dep K 1 γ) (h : R ∈ idealDep p c Q)
    (B : idealMvPowerSeries K dep) : comp p dep K δ (R * B) ∈
      Submodule.span K
        {x | ∃ I : ProjectiveVarietiesCondition dep, asIdealEqP p 1 I ≤ c ∧ ∃ A ∈ submoduleDep p dep K 1 δ, x = D p K I Q * A} := by
  induction h using Submodule.span_induction generalizing B with
  | mem x hx =>
    obtain ⟨I, hI, rfl⟩ := hx
    rw [B.as_sum, Finset.mul_sum, map_sum]
    refine Submodule.sum_mem _ fun a _ => ?_
    rcases eq_or_ne (D p K I Q) 0 with h0 | h0
    · simp [h0]
    have hD := depMembership_10 I hQ
    have hm := monomialMemDep_3 (p := p) 1 a (B.coeff a)
    by_cases hδ : δ = γ - asIdealEqP p 1 I + asIdealEqP p 1 a
    · subst hδ
      rw [depEqQ_2 (mulMemDep_3 hD hm)]
      refine Submodule.subset_span
        ⟨I, hI, monomial a (B.coeff a), depIffSupport.2 fun a' ha' => ?_, rfl⟩
      linarith [depIffSupport_2.1 hm a' ha', valueNonneg_67 h0 hD]
    · rw [depEqZero_12 (mulMemDep_3 hD hm) hδ]; exact Submodule.zero_mem _
  | zero => simp
  | add x y _ _ hx hy => simpa only [add_mul, map_add] using Submodule.add_mem _ (hx B) (hy B)
  | smul A x _ hx => rw [smul_eq_mul, mul_assoc, mul_left_comm]; exact hx _
end submoduleIdentity

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.FinsuppWeightTheory
