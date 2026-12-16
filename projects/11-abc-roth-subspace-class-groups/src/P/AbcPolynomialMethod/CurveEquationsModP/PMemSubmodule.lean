import P.AbcPolynomialMethod.CurveEquationsModP.MvPolynomialEval
import P.AbcPolynomialMethod.CurveEquationsModP.FEqIsHomogeneous

noncomputable section
namespace ExplicitBounds.CurvesImpl
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

section degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem qMemDep {ω : ι → ℝ} {x y : ℝ} {Q : idealMvPowerSeries K dep} (h : Q ∈ submoduleDep p dep K ω x)
    (hxy : x ≤ y) : Q ∈ submoduleDep p dep K ω y :=
  depIffSupport.2 fun a ha => (depIffSupport.1 h a ha).trans hxy

private theorem depMembership_5 (ω : ι → ℝ) (c : K) : (C c : idealMvPowerSeries K dep) ∈ submoduleDep p dep K ω 0 := by
  classical
  refine depIffSupport.2 fun a ha => ?_
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · simp [← h, asIdealEqP]
  · exact absurd rfl ha

private theorem depMemSubmoduleDep_19 (v : elimInr dep) (e : ℕ) :
    (X v ^ e : idealMvPowerSeries K dep) ∈ submoduleDep_2 p dep K 1 (e * natDegreeBound p v) := by
  refine depIffSupport_2.2 fun a ha => ?_
  rw [X_pow_eq_monomial] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), asIdealEqP,
    Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply, one_mul]

private theorem aevalMemDep {σ : Type} (f : σ → idealMvPowerSeries K dep) {γ : ℝ}
    (hf : ∀ i, f i ∈ submoduleDep p dep K 1 γ) {F : MvPolynomial σ K} {d : ℕ} (hF : F.IsHomogeneous d) :
    aeval f F ∈ submoduleDep p dep K 1 (d * γ) := by
  classical
  rw [F.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  refine Submodule.smul_mem _ _ ?_
  have hd : (d : ℝ) = ∑ i ∈ s.support, (s i : ℝ) := by
    rw [← hF (mem_support_iff.1 hs)]
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [Finsupp.prod, hd, Finset.sum_mul]
  induction s.support using Finset.induction_on with
  | empty => simpa using depMembership_5 (p := p) (dep := dep) 1 (1 : K)
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mulMemDep (powMemDep (hf i) _) ih

end degrees

section matrixNeZero
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem submoduleDepMembership_25 (l : Fin 5) :
    (X (elimInr_32 l 0) : idealMvPowerSeries K explicitBoundsCurves_7) ∈ submoduleDep p explicitBoundsCurves_7 K 1 (1 / p) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h := depMemSubmoduleDep_19 (p := p) (K := K) (elimInr_32 l 0) 1
  refine depIffSupport.2 fun a ha => (depIffSupport_2.1 (by simpa using h) a ha).le.trans_eq ?_
  simp only [natDegreeBound, elimInr_32, explicitBoundsCurves_7, Fin.val_zero, zero_add, pow_one]
  field_simp

private theorem mulEqX_2 (x : ℕ) : ((p * x : ℕ) : ℝ) * (1 / p) = x := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  push_cast
  field_simp

omit [Fact p.Prime] in
private theorem grpOverEqPow_3 :
    grpOver p explicitBoundsCurves_7 K (X 0) = X (elimInr_32 0 0) ^ p := by
  simp [grpOver, aevalIdentity, elimInr_32, WittVector.coeff_mk]

private theorem coeffMemArithmetic (r : Fin 2 → WittVector p (idealMvPowerSeries K explicitBoundsCurves_7)) {k : ℕ} (hk : 1 ≤ k)
    (q : Fin 2) :
    (r q).coeff 0 ^ p ∈ Arithmetic.submoduleInProof_15 p K 2 k r ∧ (r q).coeff 1 ∈ Arithmetic.submoduleInProof_15 p K 2 k r :=
        by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have key : ∀ (v : elimInr (fun _ : Fin 2 => 2)) (e : ℕ), (e : ℝ) * natDegreeBound p v = 1 →
      (r v.1.1).coeff v.1.2 ^ e ∈ Arithmetic.submoduleInProof_15 p K 2 k r := by
    intro v e he
    have h := depMemSubmoduleDep_19 (p := p) (K := K) v e
    rw [he] at h
    rw [Arithmetic.submoduleInProof_15, Submodule.mem_map]
    refine ⟨X v ^ e, Submodule.mem_inf.2 ⟨depIffSupport_3.2 fun a ha => (depIffSupport_2.1 h a ha).ge,
      depIffSupport.2 fun a ha => (depIffSupport_2.1 h a ha).trans_le (by exact_mod_cast hk)⟩, ?_⟩
    simp [ev]
  refine ⟨key ⟨(q, 0), by norm_num⟩ p ?_, ?_⟩
  · simp only [natDegreeBound, zero_add, pow_one]
    field_simp
  · simpa using key ⟨(q, 1), by norm_num⟩ 1 (by simp [natDegreeBound, hp0])

private theorem powEqAeval_13 {Δ : MvPolynomial (Fin 2) K} {δ T n : ℕ}
    (hΔ : Δ.IsHomogeneous δ) (h01Impl : eval ![0, 1] Δ ≠ 0) {i j : ℕ}
    (hij : i + j = p * (T * δ + n + 1)) :
    ∃ a b : idealMvPowerSeries K explicitBoundsCurves_7, X (elimInr_32 0 0) ^ i * X (elimInr_32 2 0) ^ j =
      a * aeval ![X (elimInr_32 0 0), X (elimInr_32 2 0)] Δ ^ (p * T) +
        b * grpOver p explicitBoundsCurves_7 K (X 0) ^ (n + 1) ∧
      a ∈ submoduleDep p explicitBoundsCurves_7 K 1 ((n + 1 : ℕ) : ℝ) ∧ b ∈ submoduleDep p explicitBoundsCurves_7 K 1 ((T * δ : ℕ) : ℝ) := by
  have h1 : 1 ≤ p * (n + 1) := Nat.mul_pos (Fact.out : p.Prime).pos n.succ_pos
  have hF : (X 0 ^ i * X 1 ^ j : MvPolynomial (Fin 2) K).IsHomogeneous (p * (T * δ + n + 1)) :=
    hij ▸ (isHomogeneous_X_pow 0 i).mul (isHomogeneous_X_pow 1 j)
  obtain ⟨A, B, hAB, hA, hB⟩ := ExplicitBounds.fEqIsHomogeneous (T := p * T)
    (n := p * (n + 1) - 1) hΔ h01Impl ((Nat.add_le_add_left (Nat.sub_le _ 1) _).trans_eq (by ring)) hF
  rw [Nat.sub_add_cancel h1] at hAB hB
  have eA : p * (T * δ + n + 1) - p * T * δ = p * (n + 1) := Nat.sub_eq_of_eq_add (by ring)
  have eB : p * (T * δ + n + 1) - p * (n + 1) = p * (T * δ) := Nat.sub_eq_of_eq_add (by ring)
  rw [eA] at hA
  rw [eB] at hB
  have hf : ∀ l, (![X (elimInr_32 0 0), X (elimInr_32 2 0)] : Fin 2 → idealMvPowerSeries K explicitBoundsCurves_7) l ∈
      submoduleDep p explicitBoundsCurves_7 K 1 (1 / p) := by
    intro l
    fin_cases l <;> exact submoduleDepMembership_25 _
  refine ⟨aeval ![X (elimInr_32 0 0), X (elimInr_32 2 0)] A,
    aeval ![X (elimInr_32 0 0), X (elimInr_32 2 0)] B, ?_, ?_, ?_⟩
  · have := congrArg (aeval ![X (elimInr_32 0 0), X (elimInr_32 2 0)] :
      MvPolynomial (Fin 2) K →ₐ[K] idealMvPowerSeries K explicitBoundsCurves_7) hAB
    simp only [map_mul, map_pow, map_add, aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one] at this
    rw [this, grpOverEqPow_3, ← pow_mul]
  · exact mulEqX_2 (p := p) (n + 1) ▸ aevalMemDep _ hf hA
  · exact mulEqX_2 (p := p) (T * δ) ▸ aevalMemDep _ hf hB

private theorem powEqAeval_15 {Δ : MvPolynomial (Fin 2) K} {δ T n : ℕ}
    (hΔ : Δ.IsHomogeneous δ) (h01Impl : eval ![0, 1] Δ ≠ 0) :
    ∃ a b : idealMvPowerSeries K explicitBoundsCurves_7, (X (elimInr_32 3 0) * X (elimInr_32 0 0) +
        X (elimInr_32 4 0) * X (elimInr_32 2 0)) ^ (p * (T * δ + n + 1)) =
      a * aeval ![X (elimInr_32 0 0), X (elimInr_32 2 0)] Δ ^ (p * T) +
        b * grpOver p explicitBoundsCurves_7 K (X 0) ^ (n + 1) ∧
      a ∈ submoduleDep p explicitBoundsCurves_7 K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) ∧
      b ∈ submoduleDep p explicitBoundsCurves_7 K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((T * δ : ℕ) : ℝ)) := by
  rw [add_pow]
  refine Finset.sum_induction _ (fun y => ∃ a b : idealMvPowerSeries K explicitBoundsCurves_7,
      y = a * aeval ![X (elimInr_32 0 0), X (elimInr_32 2 0)] Δ ^ (p * T) +
        b * grpOver p explicitBoundsCurves_7 K (X 0) ^ (n + 1) ∧
      a ∈ submoduleDep p explicitBoundsCurves_7 K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) ∧
      b ∈ submoduleDep p explicitBoundsCurves_7 K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((T * δ : ℕ) : ℝ))) ?_ ?_ ?_
  · rintro _ _ ⟨a, b, rfl, ha, hb⟩ ⟨a', b', rfl, ha', hb'⟩
    exact ⟨a + a', b + b', by ring, add_mem ha ha', add_mem hb hb'⟩
  · exact ⟨0, 0, by ring, zero_mem _, zero_mem _⟩
  · intro i hi
    have hi' : i ≤ p * (T * δ + n + 1) := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    obtain ⟨a, b, hab, ha, hb⟩ := powEqAeval_13 (p := p) hΔ h01Impl (Nat.add_sub_of_le hi')
    have hch : (((p * (T * δ + n + 1)).choose i : ℕ) : idealMvPowerSeries K explicitBoundsCurves_7) ∈ submoduleDep p explicitBoundsCurves_7 K 1 0 := by
      rw [← map_natCast (C : K →+* idealMvPowerSeries K explicitBoundsCurves_7)]
      exact depMembership_5 1 _
    have hc := mulMemDep (mulMemDep hch (powMemDep (submoduleDepMembership_25 (p := p) (K := K) 3) i))
      (powMemDep (submoduleDepMembership_25 (p := p) (K := K) 4) (p * (T * δ + n + 1) - i))
    rw [zero_add, ← add_mul, ← Nat.cast_add, Nat.add_sub_of_le hi', mulEqX_2] at hc
    refine ⟨_ * a, _ * b, ?_, mulMemDep hc ha, mulMemDep hc hb⟩
    linear_combination ((((p * (T * δ + n + 1)).choose i : ℕ) : idealMvPowerSeries K explicitBoundsCurves_7) *
      X (elimInr_32 3 0) ^ i * X (elimInr_32 4 0) ^ (p * (T * δ + n + 1) - i)) * hab

private theorem sumMemRange_18 (m : K) (L : ℕ) :
    ∑ i ∈ Finset.range L, ((C m : idealMvPowerSeries K explicitBoundsCurves_7) ^ p) ^ i *
      ((X (elimInr_32 3 0) * X (elimInr_32 0 0) +
        X (elimInr_32 4 0) * X (elimInr_32 2 0)) ^ p) ^ (L - 1 - i) ∈
      submoduleDep p explicitBoundsCurves_7 K 1 (2 * (L : ℝ)) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hη : (X (elimInr_32 3 0) * X (elimInr_32 0 0) +
      X (elimInr_32 4 0) * X (elimInr_32 2 0) : idealMvPowerSeries K explicitBoundsCurves_7) ∈
      submoduleDep p explicitBoundsCurves_7 K 1 (1 / p + 1 / p) :=
    add_mem (mulMemDep (submoduleDepMembership_25 3) (submoduleDepMembership_25 0))
      (mulMemDep (submoduleDepMembership_25 4) (submoduleDepMembership_25 2))
  refine Submodule.sum_mem _ fun i hi => ?_
  have hm : ((C m : idealMvPowerSeries K explicitBoundsCurves_7) ^ p) ^ i ∈ submoduleDep p explicitBoundsCurves_7 K 1 0 := by
    rw [← map_pow, ← map_pow]
    exact depMembership_5 1 _
  refine qMemDep (mulMemDep hm (powMemDep (powMemDep hη p) (L - 1 - i))) ?_
  have : ((L - 1 - i : ℕ) : ℝ) ≤ L := Nat.cast_le.2 (by omega)
  have h2 : (p : ℝ) * (1 / p + 1 / p) = 2 := by field_simp; ring
  rw [h2]
  linarith

end matrixNeZero

theorem pMemSubmodule_4 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
    {r : Fin 2 → WittVector p (idealMvPowerSeries K explicitBoundsCurves_7)} {m : K} {Δ : MvPolynomial (Fin 2) K}
    {P A subalgebraInProof_4 E1Impl : idealMvPowerSeries K explicitBoundsCurves_7} {δ T n c k : ℕ} (hm : m ≠ 0)
    (hr : (r 1).coeff 0 = MvPolynomial.C m - (MvPolynomial.X (elimInr_32 3 0) *
      MvPolynomial.X (elimInr_32 0 0) + MvPolynomial.X (elimInr_32 4 0) *
        MvPolynomial.X (elimInr_32 2 0)))
    (hΔ : Δ.IsHomogeneous δ) (h01Impl : MvPolynomial.eval ![0, 1] Δ ≠ 0)
    (hP : P ∈ submoduleDep p explicitBoundsCurves_7 K 1 n) (hA : A ∈ submoduleDep p explicitBoundsCurves_7 K 1 c)
    (hE0 : subalgebraInProof_4 ∈ submoduleDep p explicitBoundsCurves_7 K 1 c) (hE1 : E1Impl ∈ submoduleDep p explicitBoundsCurves_7 K 1 c)
    (heq : MvPolynomial.aeval ![MvPolynomial.X (elimInr_32 0 0),
        MvPolynomial.X (elimInr_32 2 0)] Δ ^ (p * T) * P =
      A * grpOver p explicitBoundsCurves_7 K (MvPolynomial.X 0) ^ (n + 1) + subalgebraInProof_4 * (r 0).coeff 0 ^ p +
        E1Impl * (r 0).coeff 1)
    (hk : 1 ≤ k) (hknImpl : 2 * T * δ + 3 * n + 2 + c ≤ k) :
    P ∈ (Submodule.span K {grpOver p explicitBoundsCurves_7 K (MvPolynomial.X 0) ^ (n + 1)} ⊔ Arithmetic.submoduleInProof_15 p K 2
        k r) *
      submoduleDep p explicitBoundsCurves_7 K 1 k := by
  obtain ⟨a, b, hη, ha, hb⟩ := powEqAeval_15 (p := p) (K := K) (T := T) (n := n) hΔ h01Impl
  have hg := sumMemRange_18 (p := p) m (T * δ + n + 1)
  set η : idealMvPowerSeries K explicitBoundsCurves_7 := X (elimInr_32 3 0) * X (elimInr_32 0 0) +
    X (elimInr_32 4 0) * X (elimInr_32 2 0)
  set g := ∑ i ∈ Finset.range (T * δ + n + 1), ((C m : idealMvPowerSeries K explicitBoundsCurves_7) ^ p) ^ i *
    (η ^ p) ^ (T * δ + n + 1 - 1 - i)
  have hexpImpl : (C m : idealMvPowerSeries K explicitBoundsCurves_7) ^ (p * (T * δ + n + 1)) =
      η ^ (p * (T * δ + n + 1)) + (r 1).coeff 0 ^ p * g := by
    rw [pow_mul, pow_mul, hr, sub_pow_char]
    linear_combination -geom_sum₂_mul ((C m : idealMvPowerSeries K explicitBoundsCurves_7) ^ p) (η ^ p) (T * δ + n + 1)
  have hidImpl : (C m : idealMvPowerSeries K explicitBoundsCurves_7) ^ (p * (T * δ + n + 1)) * P =
      grpOver p explicitBoundsCurves_7 K (X 0) ^ (n + 1) * (a * A + b * P) + (r 0).coeff 0 ^ p * (a * subalgebraInProof_4) +
        (r 0).coeff 1 * (a * E1Impl) + (r 1).coeff 0 ^ p * (g * P) := by
    linear_combination P * hexpImpl + P * hη + a * heq
  have hk' : 2 * ((T * δ : ℕ) : ℝ) + 3 * n + 2 + c ≤ k := by
    rw [mul_assoc] at hknImpl
    exact_mod_cast hknImpl
  have : (0 : ℝ) ≤ ((T * δ : ℕ) : ℝ) := Nat.cast_nonneg _
  push_cast at ha hb hg hk' this
  obtain ⟨hw0, hw1⟩ := coeffMemArithmetic r hk 0
  have hmem : (C m : idealMvPowerSeries K explicitBoundsCurves_7) ^ (p * (T * δ + n + 1)) * P ∈
      (Submodule.span K {grpOver p explicitBoundsCurves_7 K (X 0) ^ (n + 1)} ⊔ Arithmetic.submoduleInProof_15 p K 2 k r) *
        submoduleDep p explicitBoundsCurves_7 K 1 k := by
    rw [hidImpl]
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
        (add_mem (qMemDep (mulMemDep ha hA) ?_) (qMemDep (mulMemDep hb hP) ?_)) <;>
      linarith
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right hw0)
        (qMemDep (mulMemDep ha hE0) (by linarith))
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right hw1)
        (qMemDep (mulMemDep ha hE1) (by linarith))
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right (coeffMemArithmetic r hk 1).1)
        (qMemDep (mulMemDep hg hP) (by linarith))
  have hu : (m ^ (p * (T * δ + n + 1)))⁻¹ • ((C m : idealMvPowerSeries K explicitBoundsCurves_7) ^ (p * (T * δ + n + 1)) * P) =
      P := by
    rw [← C_mul', ← mul_assoc, ← map_pow, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hm), map_one,
      one_mul]
  exact hu ▸ Submodule.smul_mem _ _ hmem

end ExplicitBounds.CurvesImpl
