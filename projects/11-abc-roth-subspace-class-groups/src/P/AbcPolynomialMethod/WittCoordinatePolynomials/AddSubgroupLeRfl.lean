import P.AbcPolynomialMethod.WittCoordinatePolynomials.PderivEqZero
import P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval
import P.AbcPolynomialMethod.WittCoordinatePolynomials.ElimInrDep
import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ArithmeticAction
import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.WeightedTotalDegreeMemVars

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.WittTaylorExpansion
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

namespace FiltrationWeightTheory

section Weight
variable (p : ℕ)

def depInProof_2 {ι : Type} {dep : ι → ℕ} (a : ProjectiveVarietiesCondition dep) : ℤ :=
  Finsupp.weight (fun v : elimInr dep => (p : ℤ) ^ v.1.2) a

theorem depIdentity_37 {ι : Type} {dep : ι → ℕ} (a b : ProjectiveVarietiesCondition dep) :
    depInProof_2 p (a + b) = depInProof_2 p a + depInProof_2 p b := map_add _ _ _

theorem depEqZero_6 {ι : Type} {dep : ι → ℕ} : depInProof_2 p (0 : ProjectiveVarietiesCondition dep) = 0 := map_zero _

variable [Fact p.Prime]

theorem powEqFinsupp {ι : Type} (n : ℕ) (a : ProjectiveVarietiesCondition fun _ : ι => n) :
    asIdealEqP p 1 a * (p : ℝ) ^ n = p * (depInProof_2 p a : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [asIdealEqP, depInProof_2, Finsupp.weight_apply, Finsupp.sum, Int.cast_sum, Finset.sum_mul,
    Finset.mul_sum, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Pi.one_apply,
    one_mul, natDegreeBound]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

theorem finsuppIff {ι : Type} {n : ℕ} (hn : 0 < n) (a : ProjectiveVarietiesCondition fun _ : ι => n) (k : ℝ) :
    asIdealEqP p 1 a ≤ k ↔ (depInProof_2 p a : ℝ) ≤ k * (p : ℝ) ^ (n - 1) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e := powEqFinsupp p n a
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ'] at e
  have e' : (depInProof_2 p a : ℝ) = asIdealEqP p 1 a * (p : ℝ) ^ m :=
    mul_left_cancel₀ hp.ne' (by rw [← e]; ring)
  rw [Nat.add_sub_cancel, e']
  exact ⟨fun h => mul_le_mul_of_nonneg_right h (pow_pos hp m).le, fun h =>
      le_of_mul_le_mul_right h (pow_pos hp m)⟩

theorem depMemSubmoduleDep_3 {K ι : Type} [CommRing K] {dep : ι → ℕ} (c : K) :
    (C c : idealMvPowerSeries K dep) ∈ submoduleDep p dep K 1 0 := by
  classical
  rw [depIffSupport]
  intro a ha
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · rw [← h]; exact (map_zero _).le
  · exact absurd rfl ha
end Weight

section Filtration
variable (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] {Φ ι κ : Type} (n : ℕ) (N : ℝ)

def addSubgroupInProof_28 (x : ℤ) : AddSubgroup (idealMvPowerSeries (idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) where
  carrier := {G | ∀ J a, (G.coeff J).coeff a ∈ submoduleDep p _ K 1 (N * asIdealEqP p 1 J) ∧
    (x < depInProof_2 p a → (G.coeff J).coeff a = 0)}
  zero_mem' := fun J a => ⟨by simp, fun _ => by simp⟩
  add_mem' := fun {G H} hG hH J a => by
    refine ⟨?_, fun h => ?_⟩
    · rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add]; exact add_mem (hG J a).1 (hH J a).1
    · rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, (hG J a).2 h, (hH J a).2 h, add_zero]
  neg_mem' := fun {G} hG J a => by
    refine ⟨?_, fun h => ?_⟩
    · rw [coeff_neg, coeff_neg]; exact neg_mem (hG J a).1
    · rw [coeff_neg, coeff_neg, (hG J a).2 h, neg_zero]

variable {p n N}

theorem addSubgroupMembership_9 {h : idealMvPowerSeries K fun _ : Φ => n} (hh : h ∈ submoduleDep p _ K 1 0) {x : ℤ} (hx : 0 ≤ x) :
    (C (C h) : idealMvPowerSeries (idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ addSubgroupInProof_28 p n N x := by
  classical
  intro J a
  rw [coeff_C]
  split_ifs with hJImpl
  · rw [coeff_C]
    split_ifs with ha
    · subst hJImpl ha
      refine ⟨by simpa [asIdealEqP] using hh, fun h => ?_⟩
      rw [depEqZero_6] at h
      exact absurd hx (not_le.2 h)
    · exact ⟨zero_mem _, fun _ => rfl⟩
  · exact ⟨by simp, fun _ => by simp⟩

theorem mvPolynomialMemAddSubgroup {P : idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) fun _ : κ => n}
    (hP : ∀ J, P.coeff J ∈ submoduleDep p _ K 1 (N * asIdealEqP p 1 J)) :
    (MvPolynomial.map C P : idealMvPowerSeries (idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ addSubgroupInProof_28 p
        n N 0 := by
  classical
  intro J a
  rw [coeff_map, coeff_C]
  split_ifs with ha
  · subst ha
    exact ⟨hP J, fun h => absurd h (by rw [depEqZero_6]; exact lt_irrefl 0)⟩
  · exact ⟨zero_mem _, fun _ => rfl⟩

theorem addSubgroupMembership_5 (v : elimInr fun _ : ι => n) :
    (C (X v) : idealMvPowerSeries (idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ addSubgroupInProof_28 p n N
        ((p : ℤ) ^ v.1.2) := by
  classical
  intro J a
  rw [coeff_C]
  split_ifs with hJImpl
  · subst hJImpl
    rw [coeff_X]
    split_ifs with ha
    · exact ⟨by simpa [asIdealEqP] using depMemSubmoduleDep_3 p (1 : K),
        fun h => absurd h (by subst ha; simp [depInProof_2, Finsupp.weight_single])⟩
    · exact ⟨zero_mem _, fun _ => rfl⟩
  · exact ⟨by simp, fun _ => by simp⟩

variable (p n N) in
def addSubgroupLeRfl : WittVectorDegrees.MulCompatibleAddSubgroups (idealMvPowerSeries (idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) where
  F := addSubgroupInProof_28 p n N
  one := by simpa using addSubgroupMembership_9 (ι := ι) (κ := κ) (N := N) (depMemSubmoduleDep_3 p (1 : K)) le_rfl
  mul := by
    classical
    intro x y G H hG hH J a
    rw [coeff_mul, coeff_sum]
    refine ⟨sum_mem fun q hq => ?_, fun h => Finset.sum_eq_zero fun q hq => ?_⟩
    · rw [coeff_mul]
      refine sum_mem fun r _ => ?_
      have hJImpl := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      have := mulMemDep (hG q.1 r.1).1 (hH q.2 r.2).1
      rwa [← mul_add, ← mLeAdd, hJImpl] at this
    · rw [coeff_mul]
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hr, depIdentity_37] at h
      rcases lt_or_ge x (depInProof_2 p r.1) with h1 | h1
      · rw [(hG q.1 r.1).2 h1, zero_mul]
      · rw [(hH q.2 r.2).2 (by linarith), mul_zero]

theorem monotoneInProof_15 : Monotone (addSubgroupLeRfl (K := K) (Φ := Φ) (ι := ι) (κ := κ) p n N).F :=
  fun _ _ hxy _ hG J a => ⟨(hG J a).1, fun h => (hG J a).2 (lt_of_le_of_lt hxy h)⟩

theorem algebraMapMembership_8 (c : K) :
    algebraMap K (idealMvPowerSeries (idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) c ∈
        (addSubgroupLeRfl p n N).F 0 := by
  have : algebraMap K (idealMvPowerSeries (idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) c =
      C (C (C c)) := rfl
  rw [this]
  exact addSubgroupMembership_9 (depMemSubmoduleDep_3 p c) le_rfl

theorem powMembership_3 {S : Type} [CommRing S] (Ψ : WittVectorDegrees.MulCompatibleAddSubgroups S) {a : S} (ha : a ∈ Ψ.F 0) (r : ℕ) :
    a ^ r ∈ Ψ.F 0 := by
  induction r with
  | zero => simpa using Ψ.one
  | succ r ih => simpa [pow_succ] using Ψ.mul ih ha
end Filtration

end FiltrationWeightTheory
end ExplicitBounds.NumberFieldAbc.WittTaylorExpansion
