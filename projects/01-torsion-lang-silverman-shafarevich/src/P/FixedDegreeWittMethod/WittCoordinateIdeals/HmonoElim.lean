import P.FixedDegreeWittMethod.WittCoordinateIdeals.ArithmeticFixedDegreeCondition
import P.EffectiveVojtaInequality.WittTaylorExpansion.Submodule

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V

private theorem powMemMul (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) {y : S} {d : ℝ}
    (hy : y ∈ UniformlyEncardCondition.submoduleInProof_17 p K n x d) (k : ℕ) : y ^ k ∈ UniformlyEncardCondition.submoduleInProof_17 p K n x (k * d) := by
  obtain ⟨-, honeImpl, hmul, -⟩ := UniformlyEncardCondition.monotoneWittVector p K n η S x
  induction k with
  | zero => simpa using honeImpl
  | succ k ih =>
    rw [pow_succ]
    convert hmul _ _ _ _ ih hy using 2
    push_cast
    ring

private theorem coeffMemSubmodule_4 (hQ : PrimeCharPCondition_55) (p : ℕ) [Fact p.Prime] (m N : ℕ)
    (K S : Type) [Field K] [CharP K p] [Field S] [Algebra K S]
    (a b : Fin N × Fin N → WittVector p S) (v : WittVector p S) (σ : Fin N → ℕ)
    (hvImpl : v.coeff 0 ≠ 0) (hab : ∀ q, a q * v ^ σ q.2 = b q)
    (J : ProjectiveVarietiesCondition fun _ : Fin N × Fin N => m + 1) :
    v.coeff 0 ^ Finsupp.weight (fun q => σ q.1.1.2 * (q.1.2 + 1) * p ^ q.1.2) J *
        ev K _ a (monomial J 1) ∈ UniformlyEncardCondition.submoduleInProof_17 p K (m + 1)
      (fun o : Option (Fin N × Fin N) => o.elim v b)
      ((Finsupp.weight (fun q => (1 + σ q.1.1.2 * q.1.2) * p ^ q.1.2) J : ℕ) / p ^ m : ℝ) := by
  obtain ⟨-, honeImpl, hmul, -⟩ :=
    UniformlyEncardCondition.monotoneWittVector p K (m + 1) (Option (Fin N × Fin N)) S (fun o => o.elim v b)
  have haddImpl : ∀ f g : ProjectiveVarietiesCondition fun _ : Fin N × Fin N => m + 1,
      v.coeff 0 ^ Finsupp.weight (fun q => σ q.1.1.2 * (q.1.2 + 1) * p ^ q.1.2) f *
          ev K _ a (monomial f 1) ∈ UniformlyEncardCondition.submoduleInProof_17 p K (m + 1)
        (fun o : Option (Fin N × Fin N) => o.elim v b)
        ((Finsupp.weight (fun q => (1 + σ q.1.1.2 * q.1.2) * p ^ q.1.2) f : ℕ) / p ^ m : ℝ) →
      v.coeff 0 ^ Finsupp.weight (fun q => σ q.1.1.2 * (q.1.2 + 1) * p ^ q.1.2) g *
          ev K _ a (monomial g 1) ∈ UniformlyEncardCondition.submoduleInProof_17 p K (m + 1)
        (fun o : Option (Fin N × Fin N) => o.elim v b)
        ((Finsupp.weight (fun q => (1 + σ q.1.1.2 * q.1.2) * p ^ q.1.2) g : ℕ) / p ^ m : ℝ) →
      v.coeff 0 ^ Finsupp.weight (fun q => σ q.1.1.2 * (q.1.2 + 1) * p ^ q.1.2) (f + g) *
          ev K _ a (monomial (f + g) 1) ∈ UniformlyEncardCondition.submoduleInProof_17 p K (m + 1)
        (fun o : Option (Fin N × Fin N) => o.elim v b)
        ((Finsupp.weight (fun q => (1 + σ q.1.1.2 * q.1.2) * p ^ q.1.2) (f + g) : ℕ) / p ^ m :
          ℝ) := by
    intro f g hf hg
    have hfg : monomial (f + g) (1 : K) = monomial f 1 * monomial g 1 := by
      rw [monomial_mul_monomial, mul_one]
    convert hmul _ _ _ _ hf hg using 1
    · simp only [map_add, Nat.cast_add, add_div]
    · rw [hfg, map_mul, map_add, pow_add]
      ring
  induction J using Finsupp.induction_linear with
  | zero => simpa using honeImpl
  | add f g hf hg => exact haddImpl f g hf hg
  | single q n =>
    have h1 := hQ p m (σ q.1.1.2) K S (Option (Fin N × Fin N)) (fun o => o.elim v b) none
      (some q.1.1) (a q.1.1) hvImpl (hab q.1.1) q.1.2 (Nat.lt_succ_iff.mp q.2)
    have h1Impl : v.coeff 0 ^ Finsupp.weight (fun q => σ q.1.1.2 * (q.1.2 + 1) * p ^ q.1.2)
          (Finsupp.single q 1) * ev K _ a (monomial (Finsupp.single q 1) 1) ∈
        UniformlyEncardCondition.submoduleInProof_17 p K (m + 1) (fun o : Option (Fin N × Fin N) => o.elim v b)
          ((Finsupp.weight (fun q => (1 + σ q.1.1.2 * q.1.2) * p ^ q.1.2)
            (Finsupp.single q 1) : ℕ) / p ^ m : ℝ) := by
      simpa [Finsupp.weight_single, ev, aeval_monomial] using h1
    induction n with
    | zero => simpa using honeImpl
    | succ n ih =>
      simp only [Finsupp.single_add]
      exact haddImpl _ _ ih h1Impl

theorem hmonoElim : ArithmeticFixedDegreeCondition_7 := by
  intro hQ p _ m N K S _ _ _ _ a b v σ J E hvImpl hab hE
  obtain ⟨hmono, -, hmul, hgen, -⟩ :=
    UniformlyEncardCondition.monotoneWittVector p K (m + 1) (Option (Fin N × Fin N)) S (fun o => o.elim v b)
  have hkeyImpl := coeffMemSubmodule_4 hQ p m N K S a b v σ hvImpl hab J
  set W := Finsupp.weight (fun q : elimInr fun _ : Fin N × Fin N => m + 1 =>
    σ q.1.1.2 * (q.1.2 + 1) * p ^ q.1.2) J
  set D := Finsupp.weight (fun q : elimInr fun _ : Fin N × Fin N => m + 1 =>
    (1 + σ q.1.1.2 * q.1.2) * p ^ q.1.2) J
  set P := Finsupp.weight (fun q : elimInr fun _ : Fin N × Fin N => m + 1 => p ^ q.1.2) J
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h0 : v.coeff 0 ∈ UniformlyEncardCondition.submoduleInProof_17 p K (m + 1)
      (fun o : Option (Fin N × Fin N) => o.elim v b) (1 / p ^ m : ℝ) := by
    have e : (1 / p ^ m : ℝ) = 1 * (p : ℝ) ^ (0 + 1) / p ^ (m + 1) := by
      field_simp
      ring
    rw [e]
    exact hgen none 0 (Nat.succ_pos m)
  have polynomialInProof_117 : D ≤ P + W := by
    simp only [D, P, W, Finsupp.weight_apply, ← Finsupp.sum_add]
    refine Finset.sum_le_sum fun q _ => ?_
    simp only [smul_eq_mul]
    have : (1 + σ q.1.1.2 * q.1.2) * p ^ q.1.2 ≤
        p ^ q.1.2 + σ q.1.1.2 * (q.1.2 + 1) * p ^ q.1.2 := by
      nlinarith [Nat.zero_le (σ q.1.1.2 * p ^ q.1.2)]
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ this
  have hsplit : v.coeff 0 ^ E = v.coeff 0 ^ (E - W) * v.coeff 0 ^ W := by
    rw [← pow_add, Nat.sub_add_cancel hE]
  rw [hsplit, mul_assoc]
  refine hmono ?_ (hmul _ _ _ _ (powMemMul p K (m + 1) _ h0 (E - W)) hkeyImpl)
  have hle : ((E - W : ℕ) : ℝ) + D ≤ ((E + P : ℕ) : ℝ) := by exact_mod_cast (by omega)
  calc ((E - W : ℕ) : ℝ) * (1 / p ^ m) + (D : ℝ) / p ^ m
        = (((E - W : ℕ) : ℝ) + D) / p ^ m := by ring
    _ ≤ ((E + P : ℕ) : ℝ) / p ^ m := by gcongr

end Arithmetic.FixedDegree
