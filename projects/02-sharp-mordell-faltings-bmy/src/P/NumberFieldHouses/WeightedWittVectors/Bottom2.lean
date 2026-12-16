import P.NumberFieldHouses.WeightedWittVectors.Truncate
import P.NumberFieldHouses.WeightedWittVectors.DepVarsNeg
import P.NumberFieldHouses.WeightedWittVectors.DepLam

noncomputable section
namespace Arithmetic.Flat.One
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial modularFormCard Arithmetic.AllDegreesForm
open Arithmetic.BinaryForms.WittVectorWeights (PrimeCharPCondition_14 PrimeDepCondition)

namespace PrimeSubfieldCondition_9

section Degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ}

variable (p K ι m) in
def CoeffSubmoduleDepCondition (ω : ι → ℝ) (lam : ℝ) (x : WittVector p (idealMvPowerSeries K (truncateInProof ι m))) : Prop :=
  ∀ j ≤ m, x.coeff j ∈ submoduleDep p (truncateInProof ι m) K ω (lam * p ^ j / p ^ m)

theorem depBound {ω : ι → ℝ} {γ γ' : ℝ} {Q : idealMvPowerSeries K (truncateInProof ι m)} (h : Q ∈ submoduleDep p (truncateInProof ι m) K ω γ)
    (hγ : γ ≤ γ') : Q ∈ submoduleDep p (truncateInProof ι m) K ω γ' :=
  depIffSupport.2 fun a ha => (depIffSupport.1 h a ha).trans hγ

theorem CoeffSubmoduleDepCondition.mono {ω : ι → ℝ} {lam mvPolynomialInProof_1020 : ℝ} {x : WittVector p (idealMvPowerSeries K (truncateInProof ι m))}
    (h : CoeffSubmoduleDepCondition p K ι m ω lam x) (hle : lam ≤ mvPolynomialInProof_1020) : CoeffSubmoduleDepCondition p K ι m ω mvPolynomialInProof_1020 x := fun j hj =>
  depBound (h j hj) (by gcongr)

variable {ω : ι → ℝ}

theorem CoeffSubmoduleDepCondition.mul (hW : PrimeDepCondition) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ} {x y : WittVector p (idealMvPowerSeries K (truncateInProof ι m))}
    (hlam : 0 ≤ lam) (hmuImpl : 0 ≤ mu) (hx : CoeffSubmoduleDepCondition p K ι m ω lam x) (hy : CoeffSubmoduleDepCondition p K ι m ω mu y) :
    CoeffSubmoduleDepCondition p K ι m ω (lam + mu) (x * y) := fun j hj =>
  ((hW p K (truncateInProof ι m) m ω hω).1 x y lam mu hlam hmuImpl hx hy j hj).1

theorem CoeffSubmoduleDepCondition.add (hW : PrimeDepCondition) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ} {x y : WittVector p (idealMvPowerSeries K (truncateInProof ι m))}
    (hlam : 0 ≤ lam) (hmuImpl : 0 ≤ mu) (hx : CoeffSubmoduleDepCondition p K ι m ω lam x) (hy : CoeffSubmoduleDepCondition p K ι m ω mu y) :
    CoeffSubmoduleDepCondition p K ι m ω (max lam mu) (x + y) := fun j hj =>
  ((hW p K (truncateInProof ι m) m ω hω).1 x y lam mu hlam hmuImpl hx hy j hj).2.1

theorem CoeffSubmoduleDepCondition.intermediateFieldGt (hW : PrimeDepCondition) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ} {x y : WittVector p (idealMvPowerSeries K (truncateInProof ι m))}
    (hlam : 0 ≤ lam) (hmuImpl : 0 ≤ mu) (hx : CoeffSubmoduleDepCondition p K ι m ω lam x) (hy : CoeffSubmoduleDepCondition p K ι m ω mu y) :
    CoeffSubmoduleDepCondition p K ι m ω (max lam mu) (x - y) := fun j hj =>
  ((hW p K (truncateInProof ι m) m ω hω).1 x y lam mu hlam hmuImpl hx hy j hj).2.2

theorem CoeffSubmoduleDepCondition.const (hW : PrimeDepCondition) (hω : ∀ l, 0 ≤ ω l) (c : WittVector p K) :
    CoeffSubmoduleDepCondition p K ι m ω 0 (WittVector.map C c) := fun j _ => by
  simpa using (hW p K (truncateInProof ι m) m ω hω).2.2.1 c j

theorem CoeffSubmoduleDepCondition.aevalIdentity (hW : PrimeDepCondition) (hω : ∀ l, 0 ≤ ω l) (l : ι) :
    CoeffSubmoduleDepCondition p K ι m ω (ω l) (aevalIdentity p (truncateInProof ι m) K l) :=
  (hW p K (truncateInProof ι m) m ω hω).2.2.2 l rfl

theorem CoeffSubmoduleDepCondition.lamWittVector (hW : PrimeDepCondition) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (hlam : 0 ≤ lam) {c : idealMvPowerSeries K (truncateInProof ι m)}
    (hc : c ∈ submoduleDep p (truncateInProof ι m) K ω (lam / p ^ m)) : CoeffSubmoduleDepCondition p K ι m ω lam (WittVector.teichmuller p c) :=
  (hW p K (truncateInProof ι m) m ω hω).2.1 c lam hlam hc

omit [Fact p.Prime] in
theorem CoeffSubmoduleDepCondition.hahnSeriesEqPowerSeries {lam : ℝ} {x : WittVector p (idealMvPowerSeries K (truncateInProof ι m))} (h : CoeffSubmoduleDepCondition p K ι m ω lam x) :
    x.coeff 0 ∈ submoduleDep p (truncateInProof ι m) K ω (lam / p ^ m) := by
  simpa using h 0 (Nat.zero_le m)

theorem CoeffSubmoduleDepCondition.pow (hW : PrimeDepCondition) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (hlam : 0 ≤ lam)
    {x : WittVector p (idealMvPowerSeries K (truncateInProof ι m))} (hx : CoeffSubmoduleDepCondition p K ι m ω lam x) (n : ℕ) :
    CoeffSubmoduleDepCondition p K ι m ω (n * lam) (x ^ n) := by
  induction n with
  | zero =>
    have h1 := CoeffSubmoduleDepCondition.const (ι := ι) (m := m) hW hω (1 : WittVector p K)
    simpa using h1
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul]
    exact ih.mul hW hω (by positivity) hlam hx

theorem CoeffSubmoduleDepCondition.inlMemInr (hW : PrimeDepCondition) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (hlam : 0 ≤ lam) {τ' : Type}
    (s : Finset τ') (f : τ' → WittVector p (idealMvPowerSeries K (truncateInProof ι m))) (hf : ∀ i ∈ s, CoeffSubmoduleDepCondition p K ι m ω lam (f i)) :
    CoeffSubmoduleDepCondition p K ι m ω (s.card * lam) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 := CoeffSubmoduleDepCondition.const (ι := ι) (m := m) hW hω (1 : WittVector p K)
    simpa using h1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ, add_one_mul, add_comm]
    exact (hf a (Finset.mem_insert_self a s)).mul hW hω hlam (by positivity)
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end Degrees

section Algebra
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ}

theorem existsWittVectorTruncate [CharP K p] (hInv : PrimeCharPCondition_14) (y : WittVector p (idealMvPowerSeries K (truncateInProof ι m))) :
    ∃ w : WittVector p (idealMvPowerSeries K (truncateInProof ι m)),
      WittVector.truncate (m + 1) (y * w) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p (y.coeff 0 ^ (m + 1))) ∧
      ∀ (ω : ι → ℝ) (lam : ℝ), 0 ≤ lam → (∀ l, 0 ≤ ω l) → CoeffSubmoduleDepCondition p K ι m ω lam y →
        CoeffSubmoduleDepCondition p K ι m ω (m * lam) w := by
  classical
  obtain ⟨w, h1, h2, -⟩ := hInv p K (truncateInProof ι m) m y
  exact ⟨w, h1, fun ω lam hlam hω hy j hj => h2 ω lam hlam hω hy j hj⟩

end Algebra

section inverseInProof_5
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ}

variable (ι m) in
abbrev bottomImpl (y : ι) : elimInr (truncateInProof ι m) := ⟨(y, 0), Nat.succ_pos m⟩

theorem grpOverEqMonomial_4 (y : ι) (N : ℕ) :
    grpOver p (truncateInProof ι m) K (X y) ^ N =
      monomial (Finsupp.single (bottomImpl ι m y) (p ^ m * N)) 1 := by
  have h : grpOver p (truncateInProof ι m) K (X y) = X (bottomImpl ι m y) ^ p ^ m := by
    simp [grpOver, aevalIdentity, truncateInProof, bottomImpl]
  rw [h, ← pow_mul, X_pow_eq_monomial]

omit [Fact p.Prime] in
theorem finsuppEqMul_2 [Fact p.Prime] (y : ι) (N : ℕ) (ω : ι → ℝ) :
    asIdealEqP p ω (Finsupp.single (bottomImpl ι m y) (p ^ m * N)) = N * ω y := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [asIdealEqP, Finsupp.weight_single, nsmul_eq_mul]
  simp only [natDegreeBound, truncateInProof, bottomImpl]
  push_cast
  field_simp
  ring

theorem grpOverMemSubmoduleDep_3 (ω : ι → ℝ) (y : ι) : grpOver p (truncateInProof ι m) K (X y) ∈ submoduleDep p (truncateInProof ι m) K ω (ω y) := by
  have h := grpOverEqMonomial_4 (p := p) (K := K) (m := m) y 1
  rw [pow_one] at h
  rw [h]
  refine depIffSupport.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), finsuppEqMul_2]
  simp

theorem rMemSubmoduleDep_4 (y : ι) (N : ℕ) {Q R : idealMvPowerSeries K (truncateInProof ι m)} (ω : ι → ℝ) (γ : ℝ)
    (hQ : Q = grpOver p (truncateInProof ι m) K (X y) ^ N * R) (hmem : Q ∈ submoduleDep p (truncateInProof ι m) K ω γ) :
    R ∈ submoduleDep p (truncateInProof ι m) K ω (γ - N * ω y) := by
  rw [submoduleDep, mem_restrictSupport_iff] at hmem ⊢
  intro a ha
  have hs : Finsupp.single (bottomImpl ι m y) (p ^ m * N) + a ∈ Q.support := by
    rw [mem_support_iff, hQ, grpOverEqMonomial_4, coeff_monomial_mul, one_mul]
    exact mem_support_iff.mp (Finset.mem_coe.mp ha)
  have hdegImpl : asIdealEqP p ω (Finsupp.single (bottomImpl ι m y) (p ^ m * N) + a) ≤ γ := hmem (Finset.mem_coe.mpr hs)
  rw [mLeAdd, finsuppEqMul_2] at hdegImpl
  show asIdealEqP p ω a ≤ γ - N * ω y
  linarith

end inverseInProof_5

end PrimeSubfieldCondition_9
end Arithmetic.Flat.One
