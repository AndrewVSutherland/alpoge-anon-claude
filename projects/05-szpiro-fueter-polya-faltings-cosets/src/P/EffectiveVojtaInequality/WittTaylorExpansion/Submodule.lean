module
public import P.EffectiveVojtaInequality.WittTaylorExpansion.HasseDerivWittVector
public import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ArithmeticAction

@[expose] public section

noncomputable section
namespace Arithmetic.V.UniformlyEncardCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section bGt
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {η S : Type} [CommRing S] [Algebra K S]
  (x : η → WittVector p S)

theorem monotoneInProof_3 : Monotone (submoduleInProof_17 p K n x) := fun _ _ hab =>
  Submodule.map_mono fun _ hQ => depIffSupport.2 fun d hd => (depIffSupport.1 hQ d hd).trans hab

theorem algebraMapMemSubmodule_2 (c : K) : algebraMap K S c ∈ submoduleInProof_17 p K n x 0 := by
  classical
  refine ⟨C c, depIffSupport.2 fun d hd => ?_, ?_⟩
  · rw [mem_support_iff, coeff_C] at hd
    split_ifs at hd with h
    · subst h
      simp [asIdealEqP]
    · exact absurd rfl hd
  · simp

theorem submoduleZeroMemMem : (1 : S) ∈ submoduleInProof_17 p K n x 0 := by
  simpa using algebraMapMemSubmodule_2 p K n x 1

theorem mulMemAdd {a b : ℝ} {y z : S} (hy : y ∈ submoduleInProof_17 p K n x a) (hz : z ∈ submoduleInProof_17 p K n x b) :
    y * z ∈ submoduleInProof_17 p K n x (a + b) := by
  obtain ⟨Q, hQ, rfl⟩ := hy
  obtain ⟨R, hR, rfl⟩ := hz
  exact ⟨Q * R, mulMemDep hQ hR, by simp⟩

theorem powMemMul {a : ℝ} {y : S} (hy : y ∈ submoduleInProof_17 p K n x a) (e : ℕ) :
    y ^ e ∈ submoduleInProof_17 p K n x (e * a) := by
  induction e with
  | zero => simpa using submoduleZeroMemMem p K n x
  | succ e ih =>
    have h := mulMemAdd p K n x ih hy
    rw [pow_succ]
    convert h using 2
    push_cast
    ring

theorem mvPolynomialMemSubmodule {σ : Type} (g : σ → S) (u : σ → ℝ) (hg : ∀ v, g v ∈ submoduleInProof_17 p K n x (u v))
    (P : MvPolynomial σ K) {k : ℝ} (hP : ∀ d ∈ P.support, Finsupp.weight u d ≤ k) :
    aeval g P ∈ submoduleInProof_17 p K n x k := by
  classical
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (monotoneInProof_3 p K n x (hP d hd) ?_)
  have ht : ∀ t : Finset σ, ∏ i ∈ t, g i ^ d i ∈ submoduleInProof_17 p K n x (∑ i ∈ t, (d i : ℝ) * u i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using submoduleZeroMemMem p K n x
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact mulMemAdd p K n x (powMemMul p K n x (hg i) _) ih
  simpa [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul] using ht d.support

omit [Algebra K S] in
theorem depMembership_6 (v : elimInr fun _ : η => n) : (X v : idealMvPowerSeries K fun _ : η => n) ∈ submoduleDep p (fun _ : η => n) K 1 (natDegreeBound p v) :=
  depIffSupport.2 fun d hd => by
    rw [support_X, Finset.mem_singleton] at hd
    subst hd
    simp [asIdealEqP, Finsupp.weight_single]

theorem oneMulDepMembership (l : η) : OfEquivEquivCondition p K n x 1 (x l) := fun j hj => by
  rw [one_mul]
  exact ⟨X ⟨(l, j), hj⟩, depMembership_6 p K n ⟨(l, j), hj⟩, aeval_X _ _⟩

theorem wittVector_40 (m : ℤ) : OfEquivEquivCondition p K n x 0 (m : WittVector p S) := fun j _ => by
  rw [← map_intCast (WittVector.map (p := p) (algebraMap K S)) m, WittVector.map_coeff, zero_mul, zero_div]
  exact algebraMapMemSubmodule_2 p K n x _

def submoduleInProof_268 : WittVectorDegrees.MulCompatibleAddSubgroups S where
  F z := (submoduleInProof_17 p K n x ((z : ℝ) / (p : ℝ) ^ (n - 1))).toAddSubgroup
  one := by simpa using submoduleZeroMemMem p K n x
  mul := fun ha hb => by
    have h := mulMemAdd p K n x ha hb
    rwa [← add_div, ← Int.cast_add] at h

theorem submoduleIff_48 {c : ℕ} {a : WittVector p S} (hn : 0 < n) :
    OfEquivEquivCondition p K n x c a ↔ WittVectorDegrees.AnalyticAtCondition (submoduleInProof_268 p K n x) (c : ℤ) (n - 1) a := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have key : ∀ j : ℕ, (c : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n =
      (((c : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) / (p : ℝ) ^ (n - 1) := by
    intro j
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    push_cast
    rw [div_eq_div_iff (pow_ne_zero _ hp) (pow_ne_zero _ hp)]
    ring
  constructor
  · intro h j hj
    have h' := h j (by omega)
    rw [key] at h'
    exact h'
  · intro h j hj
    rw [key]
    exact h j (by omega)

end bGt

theorem monotoneWittVector : PrimeCharPCondition_2 := by
  intro p _ K _ _ n η S _ _ x
  refine ⟨monotoneInProof_3 p K n x, submoduleZeroMemMem p K n x, fun a b y z => mulMemAdd p K n x,
    oneMulDepMembership p K n x, wittVector_40 p K n x, fun c a b ha hb => ?_, fun c c' a b ha hb => ?_,
    fun η' y c k hy => ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    · have ha' := (submoduleIff_48 p K n x hn).1 ha
      have hb' := (submoduleIff_48 p K n x hn).1 hb
      exact ⟨(submoduleIff_48 p K n x hn).2 (ha'.add hb'), (submoduleIff_48 p K n x hn).2 ha'.existsCharZeroIsAlgClosed⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact fun j hj => absurd hj (Nat.not_lt_zero _)
    · have ha' := (submoduleIff_48 p K n x hn).1 ha
      have hb' := (submoduleIff_48 p K n x hn).1 hb
      exact (submoduleIff_48 p K n x hn).2 ((ha'.mul hb').of_eqImpl (Nat.cast_add c c').symm)
  · rintro _ ⟨Q, hQ, rfl⟩
    rw [AlgHom.toLinearMap_apply]
    refine mvPolynomialMemSubmodule p K n x (fun v : elimInr fun _ : η' => n => (y v.1.1).coeff v.1.2)
      (fun v => c * natDegreeBound p v) (fun v => ?_) Q fun d hd => ?_
    · have h := hy v.1.1 v.1.2 v.2
      rw [mul_div_assoc] at h
      exact h
    · have hw : Finsupp.weight (fun v : elimInr fun _ : η' => n => (c : ℝ) * natDegreeBound p v) d = c * asIdealEqP p 1 d := by
        rw [asIdealEqP, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp only [nsmul_eq_mul, Pi.one_apply, one_mul]
        ring
      rw [hw]
      exact mul_le_mul_of_nonneg_left (depIffSupport.1 hQ d hd) (Nat.cast_nonneg c)

end Arithmetic.V.UniformlyEncardCondition
