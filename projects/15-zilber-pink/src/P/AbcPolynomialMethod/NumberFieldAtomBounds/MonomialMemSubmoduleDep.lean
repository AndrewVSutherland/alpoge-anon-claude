module
public import P.AbcPolynomialMethod.DerivativeIdealElimination.Submodule

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.SupportMonomialSubsetWeightTheory
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  {ω ω' : ι → ℝ} {γ γ' : ℝ} {Q R : idealMvPowerSeries K dep}

theorem qMemDep_2 (hω : ∀ l, ω l ≤ ω' l) (hγ : γ ≤ γ') (h : Q ∈ submoduleDep p dep K ω' γ) :
    Q ∈ submoduleDep p dep K ω γ' :=
  depIffSupport.2 fun a ha => by linarith [supportIdentitySumLeSumLe (p := p) hω a, depIffSupport.1 h a ha]

theorem qMemSubmoduleDep_11 (hω : ∀ l, ω l ≤ ω' l) (hγ : γ ≤ γ') (h : Q ∈ submoduleDep_6 p dep K ω' γ) : Q ∈ submoduleDep_6 p dep K ω γ' :=
  depIffSupport_4.2 fun a ha => ((supportIdentitySumLeSumLe hω a).trans_lt (depIffSupport_4.1 h a ha)).trans_le hγ

theorem qMemSubmoduleDep_12 (h : Q ∈ submoduleDep_6 p dep K ω γ) : Q ∈ submoduleDep p dep K ω γ :=
  depIffSupport.2 fun a ha => (depIffSupport_4.1 h a ha).le

theorem qMemSubmoduleDep (h : Q ∈ submoduleDep_2 p dep K ω γ) : Q ∈ submoduleDep p dep K ω γ :=
  depIffSupport.2 fun a ha => le_of_eq (depIffSupport_2.1 h a ha)

theorem qMemSubmoduleDep_5 (h : Q ∈ submoduleDep_2 p dep K ω γ) : Q ∈ submoduleDep_3 p dep K ω γ :=
  depIffSupport_3.2 fun a ha => ge_of_eq (depIffSupport_2.1 h a ha)

theorem qMemSubmoduleDep_2 (hγ : γ' < γ) (h : Q ∈ submoduleDep_3 p dep K ω γ) : Q ∈ submoduleDep_7 p dep K ω γ' :=
  depIffSupport_5.2 fun a ha => lt_of_lt_of_le hγ (depIffSupport_3.1 h a ha)

theorem qMemSubmoduleDep_13 (hω : ∀ l, 0 ≤ ω l) (Q : idealMvPowerSeries K dep) : Q ∈ submoduleDep_3 p dep K ω 0 :=
  depIffSupport_3.2 fun a _ => degreeNonneg hω a

theorem depMembership_12 (ω : ι → ℝ) (v : elimInr dep) :
    (X v : idealMvPowerSeries K dep) ∈ submoduleDep_2 p dep K ω (ω v.1.1 * natDegreeBound p v) := depIffSupport_2.2 fun a ha => by
  classical
  obtain rfl := Finset.mem_singleton.1
    (support_monomial_subset (s := Finsupp.single v 1) (a := (1 : K)) ha)
  rw [asIdealEqP, Finsupp.weight_single, one_smul]

omit [Fact p.Prime] in
theorem mulIdentity_103 (τ : ℝ) (a : ProjectiveVarietiesCondition dep) : asIdealEqP p (fun _ => τ) a = τ * asIdealEqP p 1 a := by
  induction a using Finsupp.induction_linear with
  | zero => simp only [asIdealEqP, map_zero, mul_zero]
  | add a b ha hb => simp only [asIdealEqP, map_add] at ha hb ⊢; rw [ha, hb, mul_add]
  | single v k => simp only [asIdealEqP, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply]; ring

variable [DecidableEq ι]

theorem valueNonneg_21 (T : Finset ι) (l : ι) : 0 ≤ valuationLtOne_2 T l := by
  by_cases hl : l ∈ T <;> simp [valuationLtOne_2, hl]

theorem unfoldLe_3 (T : Finset ι) (l : ι) : valuationLtOne_2 T l ≤ (1 : ι → ℝ) l := by
  unfold valuationLtOne_2; split_ifs <;> norm_num

theorem univEqOne [Fintype ι] : valuationLtOne_2 (Finset.univ : Finset ι) = 1 :=
  funext fun l => ite_eq_left (Finset.mem_univ l)

omit [Fact p.Prime] [DecidableEq ι] in
private theorem finsuppIdentity_140 (u : elimInr dep → ℕ) (a : ProjectiveVarietiesCondition dep) :
    Finsupp.weight (fun v => (u v : ℤ)) a = (Finsupp.weight u a : ℤ) ∧
      Finsupp.weight (fun v => -(u v : ℤ)) a = -(Finsupp.weight u a : ℤ) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Nat.cast_add, ha.1, ha.2, hb.1, hb.2, neg_add, and_self]
  | single v k => simp [Finsupp.weight_single]

theorem qMemSubmoduleDep_4 {n : ℕ} (hn : ∀ l, dep l ≤ n) {T : Finset ι} {k : ℤ}
    (h : Q ∈ (depInProof_4 p dep K n T).F k) :
    Q ∈ submoduleDep p dep K (valuationLtOne_2 T) (k * p / (p : ℝ) ^ n) := depIffSupport.2 fun a ha => by
  have h1 := WittVectorDegrees.mvPolynomialIffSupport.1 h a ha
  rw [(finsuppIdentity_140 _ a).1] at h1
  rw [le_div_iff₀ (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) n), ← finsuppEqPow hn]
  gcongr; exact_mod_cast h1

theorem depMemSubmoduleDep_7 {n : ℕ} (hn : ∀ l, dep l ≤ n) {T : Finset ι} {y : Pt p ι K} {k : ℤ}
    (h : Q ∈ (depInProof_10 dep K n T y).F (-k)) :
    algebraicIndependentEqZero dep K y Q ∈ submoduleDep_3 p dep K (valuationLtOne_2 T) (k * p / (p : ℝ) ^ n) := depIffSupport_3.2 fun a ha => by
  have h1 := WittVectorDegrees.mvPolynomialIffSupport.1 h a ha
  rw [(finsuppIdentity_140 _ a).2, neg_le_neg_iff] at h1
  rw [div_le_iff₀ (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) n), ← finsuppEqPow hn]
  gcongr; exact_mod_cast h1

section point
variable {d m : ℕ}

theorem depMemFinsupp {S : Type} [CommRing S] [Algebra K S] {Φ : WittVectorDegrees.MulCompatibleAddSubgroups S} (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : Pt p (Fin d) S} {g : ℤ}
    (hz : ∀ l, WittVectorDegrees.AnalyticAtCondition Φ g m (z l)) (I : ProjectiveVarietiesCondition (depInProof d (m + 1))) (c : K) :
    ev K _ z (monomial I c) ∈ Φ.F (g * ∑ l, (mapDomainEqDegree p I l : ℤ)) := by
  refine depMembership_7 Φ hm hK (g := fun _ => g) (fun l j hj => hz l j (Nat.le_of_lt_succ hj)) ?_
  intro a ha; obtain rfl := Finset.mem_singleton.1 (by classical exact support_monomial_subset ha)
  exact (Finset.mul_sum _ _ _).ge

private theorem sumEqMul_5 (g : ℤ) (I : ProjectiveVarietiesCondition (depInProof d (m + 1))) :
    ((g * ∑ l, (mapDomainEqDegree p I l : ℤ) : ℤ) : ℝ) * p / (p : ℝ) ^ (m + 1) = g * asIdealEqP p 1 I := by
  rw [depIdentity, Finset.mul_sum]; push_cast
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by simp only [Pi.one_apply, depInProof]; ring

theorem depMemSubmoduleDep_13 (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : Pt p (Fin d) (idealMvPowerSeries K dep)}
    {g : ℤ} (hz : ∀ l, WittVectorDegrees.AnalyticAtCondition (depInProof_4 p dep K (m + 1) T) g m (z l)) (I : ProjectiveVarietiesCondition (depInProof d (m + 1)))
    (c : K) : ev K _ z (monomial I c) ∈ submoduleDep p dep K (valuationLtOne_2 T) (g * asIdealEqP p 1 I) :=
  sumEqMul_5 (p := p) g I ▸ qMemSubmoduleDep_4 hn (depMemFinsupp (Φ := depInProof_4 p dep K (m + 1) T)
    (WittVectorDegrees.monotoneMvPolynomial _) (fun c => WittVectorDegrees.mvPolynomialMembership _ c) hz I c)

theorem depMemSubmoduleDep (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : Pt p (Fin d) (idealMvPowerSeries K dep)} {g : ℤ}
    (hg : 0 ≤ g) (hz : ∀ l, WittVectorDegrees.AnalyticAtCondition (depInProof_4 p dep K (m + 1) T) g m (z l))
    {A : idealMvPowerSeries K (depInProof d (m + 1))} (hA : A ∈ submoduleDep p _ K 1 γ) :
    ev K _ z A ∈ submoduleDep p dep K (valuationLtOne_2 T) (g * γ) := by
  rw [A.as_sum, map_sum]
  exact Submodule.sum_mem _ fun a ha => qMemDep_2 (fun _ => le_rfl)
    (mul_le_mul_of_nonneg_left (depIffSupport.1 hA a ha) (by exact_mod_cast hg))
    (depMemSubmoduleDep_13 hn hz a _)

theorem monomialMemSubmoduleDep (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {y : Pt p ι K} {z : Pt p (Fin d) (idealMvPowerSeries K dep)}
    (hz : ∀ l, WittVectorDegrees.AnalyticAtCondition (depInProof_10 dep K (m + 1) T y) (-1) m (z l)) {I : ProjectiveVarietiesCondition (depInProof d (m + 1))} (hI : γ < asIdealEqP p 1 I) :
    ev K _ z (monomial I 1) ∈ submoduleDep_4 dep K y (valuationLtOne_2 T) γ := by
  have h := depMemFinsupp (K := K) (Φ := depInProof_10 dep K (m + 1) T y)
    (fun _ _ hxy _ hP => WittVectorDegrees.monotoneMvPolynomial _ hxy hP)
    (fun c => by
      show algebraicIndependentEqZero dep K y (algebraMap K _ c) ∈ (WittVectorDegrees.mvPolynomialInProof_14 K _).F 0
      rw [AlgHom.commutes]
      exact WittVectorDegrees.mvPolynomialMembership _ c) hz I 1
  rw [neg_mul] at h
  have h' := depMemSubmoduleDep_7 hn h
  rw [sumEqMul_5, Int.cast_one, one_mul] at h'
  exact qMemSubmoduleDep_2 hI h'
end point

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.SupportMonomialSubsetWeightTheory
