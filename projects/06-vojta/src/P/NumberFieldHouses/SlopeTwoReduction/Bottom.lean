import P.NumberFieldHouses.SlopeTwoReduction.PrimeMvPolynomialCondition

noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

namespace PrimeSubfieldCondition_18

section degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

omit [Fact p.Prime] in
theorem mulIdentity_641 {v : elimInr dep} {k : ℕ} {a : ProjectiveVarietiesCondition dep} (ha : a ∈ ((X v ^ k : idealMvPowerSeries K dep)).support) :
    asIdealEqP p 1 a = k * natDegreeBound p v := by
  classical
  rw [X_pow_eq_monomial] at ha
  have := support_monomial_subset ha
  rw [Finset.mem_singleton] at this
  subst this
  simp [asIdealEqP, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem depBound {γ γ' : ℝ} (h : γ ≤ γ') {Q : idealMvPowerSeries K dep} (hQ : Q ∈ submoduleDep p dep K 1 γ) : Q ∈ submoduleDep p dep K 1 γ' :=
  depIffSupport.2 fun a ha => (depIffSupport.1 hQ a ha).trans h

def bottomImpl {n : ℕ} (hn : 0 < n) (l : ι) : elimInr fun _ : ι => n := ⟨(l, 0), hn⟩

theorem bottomEqOne {n : ℕ} (hn : 0 < n) (l : ι) :
    ((p ^ (n - 1) : ℕ) : ℝ) * natDegreeBound p (bottomImpl hn l) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by
    rw [← pow_succ]; congr 1; omega
  simp only [natDegreeBound, bottomImpl, Nat.cast_pow, hpn, zero_add, pow_one]
  field_simp

theorem tIdentity_17 {n : ℕ} (hn : 0 < n) (l : ι) (t : ℕ) {a : ProjectiveVarietiesCondition fun _ : ι => n}
    (ha : a ∈ ((X (bottomImpl hn l) ^ (p ^ (n - 1) * t) : idealMvPowerSeries K fun _ : ι => n)).support) : asIdealEqP p 1 a = t := by
  rw [mulIdentity_641 ha, Nat.cast_mul, mul_comm ((p ^ (n - 1) : ℕ) : ℝ), mul_assoc, bottomEqOne, mul_one]

theorem bottomMemSubmoduleDep {n : ℕ} (hn : 0 < n) (l : ι) :
    (X (bottomImpl hn l) ^ p ^ (n - 1) : idealMvPowerSeries K fun _ : ι => n) ∈ submoduleDep p (fun _ : ι => n) K 1 1 := by
  refine depIffSupport.2 fun a ha => ?_
  rw [← mul_one (p ^ (n - 1))] at ha
  rw [tIdentity_17 hn l 1 ha, Nat.cast_one]
end degrees

variable {p : ℕ} [Fact p.Prime] {ν κ : Type} {n : ℕ}

theorem depIdentity_4 (hn : 0 < n) (l : ν) :
    grpOver p (fun _ : ν => n) (ResidueGeometry.PrimeFieldClosure p) (X l) = X (bottomImpl hn l) ^ p ^ (n - 1) := by
  simp [grpOver, aevalIdentity, bottomImpl, hn]

theorem evalEqCoeff_8 (hn : 0 < n) (m : WittVectorSubfieldCarrier p) (a b c : ν) :
    (eval₂ (WittVector.map C) (aevalIdentity p (fun _ : ν => n) (ResidueGeometry.PrimeFieldClosure p)) (C m * X a - X b * X c)).coeff 0 =
      C (m.coeff 0) * X (bottomImpl hn a) - X (bottomImpl hn b) * X (bottomImpl hn c) := by
  change WittVector.constantCoeff _ = _
  simp only [eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, map_sub, map_mul]
  simp [WittVector.map_coeff, aevalIdentity, bottomImpl, hn]

theorem subfieldMemSubmoduleDep {γ : ℝ} (N : ℕ) {Q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ν => n}
    (hQ : Q ∈ submoduleDep p (fun _ : ν => n) (ResidueGeometry.PrimeFieldClosure p) 1 γ) :
    (N : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ν => n) * Q ∈ submoduleDep p (fun _ : ν => n) (ResidueGeometry.PrimeFieldClosure p) 1 γ := by
  rw [← nsmul_eq_mul]
  exact nsmul_mem hQ N

theorem coeffMemSubfield (hn : 0 < n) (r : Pt p κ (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ν => n)) (i : κ) {t k' : ℕ}
    (ht : 1 ≤ t) (mulIdentity_19 : t ≤ k') : ((r i).coeff 0 ^ p ^ (n - 1)) ^ t ∈ submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n k' r := by
  rw [← pow_mul, submoduleInProof_15]
  refine ⟨X (bottomImpl hn i) ^ (p ^ (n - 1) * t), ⟨depIffSupport_3.2 fun a ha => ?_, depIffSupport.2 fun a ha => ?_⟩, ?_⟩
  · rw [tIdentity_17 hn i t ha]; exact_mod_cast ht
  · rw [tIdentity_17 hn i t ha]; exact_mod_cast mulIdentity_19
  · change ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : κ => n) r (X (bottomImpl hn i) ^ _) = _
    rw [map_pow, ev, aeval_X]
    rfl

end PrimeSubfieldCondition_18

open PrimeSubfieldCondition_18 in
theorem depIdentityCoeff : PrimeSubfieldCondition_18 := by
  intro p _ ν κ n k k' g r i m a b c hn hm hgk hk hr
  rw [depIdentity_4 hn a, depIdentity_4 hn b]
  have hR : (r i).coeff 0 = C (m.coeff 0) * X (bottomImpl hn a) - X (bottomImpl hn b) * X (bottomImpl hn c) := by
    rw [hr, evalEqCoeff_8 hn]
  have hm0 : m.coeff 0 ≠ 0 := (hm.map WittVector.constantCoeff).ne_zero
  have hc0 : m.coeff 0 ^ p ^ (n - 1) ≠ 0 := pow_ne_zero _ hm0
  have isIntegralInProof_184 : (r i).coeff 0 ^ p ^ (n - 1) = C (m.coeff 0 ^ p ^ (n - 1)) * X (bottomImpl hn a) ^ p ^ (n - 1) -
      X (bottomImpl hn b) ^ p ^ (n - 1) * X (bottomImpl hn c) ^ p ^ (n - 1) := by
    rw [hR, sub_pow_char_pow, mul_pow, mul_pow, map_pow]
  have hA : X (bottomImpl hn a) ^ p ^ (n - 1) = C (m.coeff 0 ^ p ^ (n - 1))⁻¹ *
      ((r i).coeff 0 ^ p ^ (n - 1) + X (bottomImpl hn b) ^ p ^ (n - 1) * X (bottomImpl hn c) ^ p ^ (n - 1)) := by
    rw [isIntegralInProof_184, sub_add_cancel, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc0, C_1, one_mul]
  rw [Submodule.mul_le]
  intro x hx y hy
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hx
  rw [smul_mul_assoc]
  refine Submodule.smul_mem _ s ?_
  rw [hA, mul_pow, ← map_pow, mul_assoc, ← smul_eq_C_mul, add_pow, Finset.sum_mul]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun t ht => ?_)
  have eqnCutSubIff : t ≤ g := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)
  have hb := bottomMemSubmoduleDep (p := p) (K := ResidueGeometry.PrimeFieldClosure p) hn b
  have hc := bottomMemSubmoduleDep (p := p) (K := ResidueGeometry.PrimeFieldClosure p) hn c
  rcases Nat.eq_zero_or_pos t with rfl | ht0Impl
  · rw [pow_zero, one_mul, Nat.sub_zero, mul_pow, show ∀ u v w z : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ν => n),
      u * v * w * z = u * (w * v * z) from fun u v w z => by ring]
    refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) ?_
    refine depBound ?_ (mulMemDep (subfieldMemSubmoduleDep _ (powMemDep hc g)) hy)
    have : g + k ≤ k' := by omega
    have : ((g + k : ℕ) : ℝ) ≤ k' := by exact_mod_cast this
    push_cast at this
    linarith
  · rw [show ∀ u v w z : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ν => n),
      u * v * w * z = u * (w * v * z) from fun u v w z => by ring]
    refine Submodule.mul_mem_mul (Submodule.mem_sup_right (coeffMemSubfield hn r i ht0Impl (k' := k') (by omega))) ?_
    refine depBound ?_ (mulMemDep (subfieldMemSubmoduleDep _ (powMemDep (mulMemDep hb hc) (g - t))) hy)
    have : (g - t) * 2 + k ≤ k' := by omega
    have : (((g - t) * 2 + k : ℕ) : ℝ) ≤ k' := by exact_mod_cast this
    push_cast [Nat.cast_sub eqnCutSubIff] at this ⊢
    linarith
end Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition
