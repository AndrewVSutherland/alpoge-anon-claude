module
public import P.EffectiveVojtaInequality.WittTaylorExpansion.HasseDerivWittVector

@[expose] public section

noncomputable section
namespace Arithmetic.V.UniformlyEncardCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

theorem finsuppEqMul_5 {ι : Type} {dep : ι → ℕ} (p : ℕ) (w : elimInr dep) (e : ℕ) :
    asIdealEqP p (1 : ι → ℝ) (Finsupp.single w e) = e * natDegreeBound p w := by
  simp [asIdealEqP, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem depEqCoeff_4 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι S : Type} [CommRing S] [Algebra K S]
    {dep : ι → ℕ} (z : ι → WittVector p S) (w : elimInr dep) (e : ℕ) (a : ProjectiveVarietiesCondition dep) :
    ev K dep z (monomial (Finsupp.single w e + a) 1) = (z w.1.1).coeff w.1.2 ^ e * ev K dep z (monomial a 1) := by
  rw [show monomial (Finsupp.single w e + a) (1 : K) = monomial (Finsupp.single w e) 1 * monomial a 1 by
    rw [monomial_mul_monomial, one_mul], map_mul, ← X_pow_eq_monomial, map_pow]
  simp only [ev, aeval_X]

theorem elimIdentity_13 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {η S : Type} [CommRing S]
    [Algebra K S] (x : η → WittVector p S) (u : S) (a : ProjectiveVarietiesCondition fun _ : Option η => n) :
    ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x) (monomial a 1) = 0 ∨
      ∃ (m : ℕ) (b : ProjectiveVarietiesCondition fun _ : η => n),
        ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x) (monomial a 1) =
          u ^ m * ev K _ x (monomial b 1) ∧
        asIdealEqP p 1 a = m * ((p : ℝ) / p ^ n) + asIdealEqP p 1 b := by
  induction a using Finsupp.induction
  · exact Or.inr ⟨0, 0, by simp, by simp [asIdealEqP]⟩
  next w e a _ he ih =>
    rw [depEqCoeff_4, mLeAdd, finsuppEqMul_5]
    rcases ih with h | ⟨m, b, h, hd⟩
    · exact Or.inl (by rw [h, mul_zero])
    obtain ⟨⟨o, j⟩, hj⟩ := w
    have hj' : j < n := hj
    cases o with
    | none =>
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · refine Or.inr ⟨e + m, b, ?_, ?_⟩
        · show (WittVector.teichmuller p u).coeff 0 ^ e *
              ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x) (monomial a 1) =
            u ^ (e + m) * ev K _ x (monomial b 1)
          rw [h, WittVector.teichmuller_coeff_zero]
          ring
        · show (e : ℝ) * natDegreeBound (dep := fun _ : Option η => n) p ⟨(none, 0), hj'⟩ + asIdealEqP p 1 a =
            ((e + m : ℕ) : ℝ) * ((p : ℝ) / p ^ n) + asIdealEqP p 1 b
          rw [hd]
          simp only [natDegreeBound, zero_add, pow_one]
          push_cast
          ring
      · left
        show (WittVector.teichmuller p u).coeff j ^ e *
            ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x) (monomial a 1) = 0
        rw [WittVector.teichmuller_coeff_pos (p := p) u j hpos, zero_pow he, zero_mul]
    | some l =>
      refine Or.inr ⟨m, Finsupp.single (@id (elimInr fun _ : η => n) ⟨(l, j), hj'⟩) e + b, ?_, ?_⟩
      · calc _ = (x l).coeff j ^ e * (u ^ m * ev K _ x (monomial b 1)) :=
              congrArg (fun t => (x l).coeff j ^ e * t) h
          _ = u ^ m * ((x l).coeff j ^ e * ev K _ x (monomial b 1)) := by ring
          _ = _ := congrArg (fun t => u ^ m * t) (depEqCoeff_4 p K x ⟨(l, j), hj'⟩ e b).symm
      · rw [mLeAdd, finsuppEqMul_5, hd]
        simp only [natDegreeBound, id]
        ring

theorem submoduleMemMap : PrimeCharPCondition_41 := by
  intro p _ K _ _ n η S _ _ x v u c k hn hvu hvImpl y hy
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hy
  obtain ⟨P, hP, hPv⟩ := Submodule.mem_map.1 (hvImpl 0 hn)
  rw [AlgHom.toLinearMap_apply, WittVector.teichmuller_coeff_zero] at hPv
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hq : (0 : ℝ) < (p : ℝ) / p ^ n := div_pos hp (pow_pos hp n)
  have hLogBound_45 : ((k * p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) / p ^ n) = k := by
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    push_cast
    rw [pow_succ]
    field_simp
  rw [AlgHom.toLinearMap_apply, ← Q.support_sum_monomial_coeff, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hdegImpl : asIdealEqP p 1 a ≤ k := (depIffSupport.1 hQ) a ha
  rw [show monomial a (Q.coeff a) = Q.coeff a • monomial a (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul, mul_smul_comm]
  refine Submodule.smul_mem _ _ ?_
  rcases elimIdentity_13 p K n x u a with h | ⟨m, b, h, hd⟩
  · rw [h, mul_zero]
    exact Submodule.zero_mem _
  have hb : 0 ≤ asIdealEqP p 1 b := degreeNonneg (fun _ => zero_le_one) b
  have hmqImpl : 0 ≤ (m : ℝ) * ((p : ℝ) / p ^ n) := mul_nonneg (Nat.cast_nonneg m) hq.le
  have hm : m ≤ k * p ^ (n - 1) := by
    have : (m : ℝ) * ((p : ℝ) / p ^ n) ≤ ((k * p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) / p ^ n) := by
      rw [hLogBound_45]
      linarith
    exact_mod_cast le_of_mul_le_mul_right this hq
  rw [h, show v ^ (k * p ^ (n - 1)) * (u ^ m * ev K _ x (monomial b 1)) =
      v ^ (k * p ^ (n - 1) - m) * ev K _ x (monomial b 1) by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_add]
    rw [mul_assoc, ← mul_assoc (v ^ m), ← mul_pow, hvu, one_pow, one_mul]]
  have hmonImpl : monomial b (1 : K) ∈ submoduleDep p (fun _ : η => n) K 1 (asIdealEqP p 1 b) := depIffSupport.2 fun a' ha' => by
    rw [Finset.mem_singleton.1 (support_monomial_subset ha')]
  refine Submodule.mem_map.2 ⟨P ^ (k * p ^ (n - 1) - m) * monomial b 1, depIffSupport.2 fun a' ha' => ?_, by
    rw [AlgHom.toLinearMap_apply, map_mul, map_pow, hPv]⟩
  refine (depIffSupport.1 (mulMemDep (powMemDep hP (k * p ^ (n - 1) - m)) hmonImpl) a' ha').trans ?_
  have e1 : (c : ℝ) * (p : ℝ) ^ (0 + 1) / p ^ n = c * ((p : ℝ) / p ^ n) := by
    rw [zero_add, pow_one, mul_div_assoc]
  have e2 : (((k * p ^ (n - 1) : ℕ) : ℝ) - m) * (c * ((p : ℝ) / p ^ n)) =
      c * k - c * (m * ((p : ℝ) / p ^ n)) := by
    rw [← hLogBound_45]
    ring
  have e3Impl : (((c + 1) * k : ℕ) : ℝ) = c * k + k := by
    push_cast
    ring
  rw [e1, Nat.cast_sub hm, e2, e3Impl]
  nlinarith [mul_nonneg (Nat.cast_nonneg c : (0 : ℝ) ≤ c) hmqImpl]

end Arithmetic.V.UniformlyEncardCondition
