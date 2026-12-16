import P.AbcPolynomialMethod.BinaryFormAbc.ResidualByPow
import P.AbcPolynomialMethod.BinaryFormAbc.FinsuppEquivFunOnFinite
import P.FixedDegreeWittMethod.CharacteristicPElimination.Clear
import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.ElimInrDep

section

noncomputable section
namespace Arithmetic.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

namespace PrimeWittVectorCondition_3

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem pMemSubmoduleDep_3 {m N₀ D : ℕ} {P : idealMvPowerSeries K (depInProof 2 (m + 1))}
    (hP : P.IsWeightedHomogeneous (depInProof_2 p (depInProof 2 (m + 1))) N₀) (hN : N₀ ≤ p ^ m * D) :
    P ∈ submoduleDep p _ K 1 D := by
  refine depIffSupport.2 fun a ha => ?_
  have hw : Finsupp.weight (depInProof_2 p (depInProof 2 (m + 1))) a = N₀ := hP (mem_support_iff.1 ha)
  have hw' : (N₀ : ℝ) = ∑ v ∈ a.support, (a v : ℝ) * (p : ℝ) ^ v.1.2 := by
    rw [← hw, Finsupp.weight_apply, Finsupp.sum]
    push_cast
    simp [depInProof_2, smul_eq_mul]
  have hpmImpl : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [PrimeDepCondition_9.supportIdentity_11]
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div, ← hw', div_le_iff₀ hpmImpl]
  have : ((N₀ : ℕ) : ℝ) ≤ ((p ^ m * D : ℕ) : ℝ) := Nat.cast_le.2 hN
  push_cast at this
  linarith

theorem mulMemDep_2 {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {I : Submodule K (idealMvPowerSeries K dep)} {A B : ℝ}
    {s t : idealMvPowerSeries K dep} (hs : s ∈ submoduleDep p dep K ω B) (ht : t ∈ I * submoduleDep p dep K ω A) :
    s * t ∈ I * submoduleDep p dep K ω (A + B) := by
  induction ht using Submodule.mul_induction_on' with
  | mem_mul_mem i hi u hu =>
    rw [mul_left_comm]
    exact Submodule.mul_mem_mul hi (by rw [mul_comm]; exact mulMemDep hu hs)
  | add x _ z _ hx hz =>
    rw [mul_add]
    exact add_mem hx hz

end PrimeWittVectorCondition_3

end Arithmetic.BinaryForms.WittVectorWeights

end

end

section

noncomputable section
namespace Arithmetic.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

namespace PrimeCharPCondition_14

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ)

def depInProof_80 (m : ℕ) (ω : ι → ℝ) (lam : ℝ) : WittVectorDegrees.MulCompatibleAddSubgroups (idealMvPowerSeries K dep) where
  F γ := (submoduleDep p dep K ω (γ * lam / p ^ m)).toAddSubgroup
  one := by
    have h := powMemDep (p := p) (dep := dep) (K := K) (ω := ω) (Q := 0)
        (zero_mem (submoduleDep p dep K ω 0)) 0
    simpa using h
  mul := fun {x y a b} ha hb => by
    have h := mulMemDep (p := p) ha hb
    show a * b ∈ submoduleDep p dep K ω (((x + y : ℤ) : ℝ) * lam / p ^ m)
    convert h using 2
    push_cast
    ring

def depInProof_14 (u : elimInr dep) : WittVectorDegrees.MulCompatibleAddSubgroups (idealMvPowerSeries K dep) where
  F _ :=
    { carrier := {P | u ∉ P.vars}
      add_mem' := fun {a b} ha hb h => by
        classical
        exact (Finset.mem_union.1 (vars_add_subset a b h)).elim ha hb
      zero_mem' := by simp
      neg_mem' := fun {a} ha => by simpa [vars_neg] using ha }
  one := by simp
  mul := fun {_ _ a b} ha hb h => by
    classical
    exact (Finset.mem_union.1 (vars_mul a b h)).elim ha hb

end PrimeCharPCondition_14

theorem depArithmetic : PrimeCharPCondition_14 := by
  intro p _ K _ _ ι dep m y
  refine ⟨Arithmetic.WittVectorMethod.CharPElimination.wittVector_15 (m + 1) y, ?_, ?_, ?_⟩
  · rw [Arithmetic.WittVectorMethod.CharPElimination.wittVectorIdentity_33]
    exact congrArg _ (map_pow _ _ _).symm
  · intro ω lam _ _ hy j hj
    have hI : WittVectorDegrees.AnalyticAtCondition (PrimeCharPCondition_14.depInProof_80 p K dep m ω lam) 1 m y := fun i hi => by
      show y.coeff i ∈ submoduleDep p dep K ω _
      convert hy i hi using 2
      push_cast
      ring
    have h := Arithmetic.WittVectorMethod.CharPElimination.wittVector_55 (m + 1) hI j hj
    change _ ∈ submoduleDep p dep K ω _ at h
    convert h using 2
    push_cast
    ring
  · intro u hu j hj
    exact Arithmetic.WittVectorMethod.CharPElimination.wittVector_55 (Φ := PrimeCharPCondition_14.depInProof_14 K dep u) (m + 1) (D := y)
        (fun i hi => hu i hi) j hj

end Arithmetic.BinaryForms.WittVectorWeights

end

end

section

noncomputable section
namespace Arithmetic.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.BinaryForms

namespace PrimeConditionCondition_6

section General
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem qMemDep_2 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : idealMvPowerSeries K dep} (hQ : Q ∈ submoduleDep p dep K ω γ) :
    Q ∈ submoduleDep p dep K ω γ' :=
  depIffSupport.2 fun a ha => (depIffSupport.1 hQ a ha).trans h

theorem algebraMapMemSubmoduleDep (ω : ι → ℝ) (c : K) : algebraMap K (idealMvPowerSeries K dep) c ∈ submoduleDep p dep K ω 0 := by
  have h := powMemDep (Submodule.zero_mem (submoduleDep p dep K ω 0)) 0
  rw [pow_zero, Nat.cast_zero, zero_mul] at h
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ _ h

theorem submoduleDepBound_2 (N : Submodule K (idealMvPowerSeries K dep)) {c c' : ℝ} (h : c ≤ c') {x : idealMvPowerSeries K dep}
    (hx : x ∈ N * submoduleDep p dep K 1 c) : x ∈ N * submoduleDep p dep K 1 c' :=
  Submodule.mul_le.2 (fun _ hu _ hvImpl => Submodule.mul_mem_mul hu (qMemDep_2 h hvImpl)) hx

omit [Fact p.Prime] in
theorem xMemSubmoduleDep (N N' : Submodule K (idealMvPowerSeries K dep)) {c : ℝ} {x : idealMvPowerSeries K dep}
    (hx : x ∈ N * submoduleDep p dep K 1 c) :
    x ∈ (N' ⊔ N) * submoduleDep p dep K 1 c :=
  Submodule.mul_le.2 (fun _ hu _ hvImpl => Submodule.mul_mem_mul (Submodule.mem_sup_right hu) hvImpl) hx

theorem mulMemDep_2 (N : Submodule K (idealMvPowerSeries K dep)) {c c' : ℝ} {x y : idealMvPowerSeries K dep}
    (hx : x ∈ N * submoduleDep p dep K 1 c) (hy : y ∈ submoduleDep p dep K 1 c') :
        x * y ∈ N * submoduleDep p dep K 1 (c + c') := by
  have h : N * submoduleDep p dep K 1 c * submoduleDep p dep K 1 c' ≤ N * submoduleDep p dep K 1 (c + c') := by
    rw [mul_assoc]
    exact Submodule.mul_le.2 fun u hu v hvImpl =>
      Submodule.mul_mem_mul hu (Submodule.mul_le.2 (fun f hf g hg => mulMemDep hf hg) hvImpl)
  exact h (Submodule.mul_mem_mul hx hy)

theorem sumMemRange_2 {x y : idealMvPowerSeries K dep} {c : ℝ} (hc : 0 ≤ c) (hx : x ∈ submoduleDep p dep K 1 c)
    (hy : y ∈ submoduleDep p dep K 1 c) (n : ℕ) :
    ∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i) ∈ submoduleDep p dep K 1 (n * c) := by
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  refine qMemDep_2 ?_ (mulMemDep (powMemDep hx i) (powMemDep hy (n - 1 - i)))
  have h : (i : ℝ) + ((n - 1 - i : ℕ) : ℝ) ≤ n := by
    rw [← Nat.cast_add]
    exact Nat.cast_le.2 (by omega)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right h hc

end General

theorem powBoundInProof_317 {q s l m κ r : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    2 * submoduleInProof_99 r s l m + submoduleMaxBeta_2 q m * submoduleInProof_77 s l m +
        submoduleInProof_77 s l m * (submoduleMaxBeta_2 q m + (r ^ 2 + 1) * r ^ 2 + 1) + κ ≤ cardInProof_10 q r s l m κ := by
  unfold cardInProof_10
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have hg : submoduleInProof_99 r s l m ≤ submoduleInProof_26 m * (r * l) :=
    Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
  have hG : submoduleInProof_77 s l m ≤ submoduleInProof_26 m * l := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hC : 2 * (submoduleInProof_26 m * l) ≤ submoduleMaxBeta_4 s l m := by
    unfold submoduleMaxBeta_4 totalDegreeNatDegree
    nlinarith [Nat.zero_le (submoduleInProof_26 m * s)]
  have hr4 : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have hPowEqOneLePow_37 : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hΨ : (r ^ 2 + 1) * r ^ 2 ≤ 2 * r ^ 4 := by nlinarith [Nat.one_le_pow 2 r (by omega)]
  have h1 : 2 * submoduleInProof_99 r s l m ≤ r ^ 4 * submoduleMaxBeta_4 s l m := by
    calc 2 * submoduleInProof_99 r s l m ≤ r * (2 * (submoduleInProof_26 m * l)) := by nlinarith
      _ ≤ r ^ 4 * submoduleMaxBeta_4 s l m := Nat.mul_le_mul hr4 hC
  have h2 : submoduleInProof_77 s l m * ((r ^ 2 + 1) * r ^ 2) ≤ r ^ 4 * submoduleMaxBeta_4 s l m := by
    calc submoduleInProof_77 s l m * ((r ^ 2 + 1) * r ^ 2) ≤ submoduleInProof_26 m * l * (2 * r ^ 4) := Nat.mul_le_mul hG hΨ
      _ = r ^ 4 * (2 * (submoduleInProof_26 m * l)) := by ring
      _ ≤ r ^ 4 * submoduleMaxBeta_4 s l m := Nat.mul_le_mul_left _ hC
  have h3 : submoduleInProof_77 s l m ≤ r ^ 4 * submoduleMaxBeta_4 s l m :=
    (hG.trans (by omega)).trans (Nat.le_mul_of_pos_left _ hPowEqOneLePow_37)
  set Y := submoduleMaxBeta_2 q m + submoduleMaxBeta_4 s l m + submoduleMaxBeta q s l m + submoduleMaxBeta_3 1 q s l m κ (1 + 1) with hY
  have hY' : submoduleMaxBeta_3 1 q s l m κ (1 + 1) = 64 * (submoduleMaxBeta q s l m + κ + 1) := by
    simp [submoduleMaxBeta_3, submoduleMaxBeta_5]
  have hqr : 1 ≤ q * r ^ 4 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hHahnSeriesIdentity : r ^ 4 * submoduleMaxBeta_4 s l m ≤ q * r ^ 4 * Y :=
    calc r ^ 4 * submoduleMaxBeta_4 s l m ≤ q * r ^ 4 * submoduleMaxBeta_4 s l m := by nlinarith
      _ ≤ q * r ^ 4 * Y := Nat.mul_le_mul_left _ (by omega)
  have hOneIdentity_12 : submoduleMaxBeta q s l m + κ ≤ q * r ^ 4 * Y :=
      (show submoduleMaxBeta q s l m + κ ≤ Y by omega).trans (Nat.le_mul_of_pos_left _ hqr)
  have hA : submoduleMaxBeta_2 q m * submoduleInProof_77 s l m = submoduleMaxBeta q s l m := rfl
  have e : submoduleInProof_77 s l m * (submoduleMaxBeta_2 q m + (r ^ 2 + 1) * r ^ 2 + 1) =
      submoduleMaxBeta q s l m + submoduleInProof_77 s l m * ((r ^ 2 + 1) * r ^ 2) + submoduleInProof_77 s l m := by
    rw [← hA]; ring
  rw [hA, e, show cardInProof 1 q r s l m κ = 100 * (q * r ^ 4 * Y) by unfold cardInProof; ring]
  omega

end PrimeConditionCondition_6

end Arithmetic.BinaryForms.WittVectorWeights

end

end

section

noncomputable section
namespace Arithmetic.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.BinaryForms

namespace ArithmeticConditionCondition_3

section general
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem qMemDep {x y : ℝ} {Q : idealMvPowerSeries K dep} (hQ : Q ∈ submoduleDep p dep K ω x) (h : x ≤ y) :
    Q ∈ submoduleDep p dep K ω y :=
  depIffSupport.2 fun a ha => (depIffSupport.1 hQ a ha).trans h

theorem xMemMul {M M' N N' : Submodule K (idealMvPowerSeries K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : idealMvPowerSeries K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  Submodule.mul_le.2 (fun _ ha _ hb => Submodule.mul_mem_mul (hM ha) (hN hb)) hx

theorem depBound {x y : ℝ} (h : x ≤ y) : submoduleDep p dep K ω x ≤ submoduleDep p dep K ω y :=
  fun _ hQ => qMemDep hQ h

end general

section existsMatrixDiagonal
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem depMembership_4 {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (y : ι) :
    grpOver p (fun _ : ι => m + 1) K (X y) ∈ submoduleDep p (fun _ : ι => m + 1) K 1 1 := by
  simpa using SigDepTheory.qMemSubmoduleDep (grpOverMemSubmoduleDep (p := p) (dep := fun _ : ι => m + 1) (K := K)
    (fun _ => Nat.le_add_left 1 m) (isHomogeneous_X K y))

end existsMatrixDiagonal

section existsMatrixBlockDiagonal
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

omit [Fact p.Prime] in
theorem xMemArithmetic {ι κ φ : Type} {n k : ℕ} {rr : Pt p κ (idealMvPowerSeries K fun _ : ι => n)}
    {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → idealMvPowerSeries K fun _ : ι => n} {j : ℕ} {x : idealMvPowerSeries K fun _ : ι => n}
    (h1 : x ∈ submoduleDep p (fun _ : ι => n) K 1 k) (h2 : x ∈ submoduleDep p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ submoduleInProof_15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U j) *
      submoduleDep p (fun _ : ι => n) K 1 k) :
    x ∈ Arithmetic.null p K n k rr τ γ U (j + 1) := by
  rw [Arithmetic.null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2
      ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

end existsMatrixBlockDiagonal

theorem finrankBound_10 {q s l m κ d r : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q) (hr : 2 ≤ r) :
    d * cardInProof 1 q r s l m κ ≤ cardInProof d q r s l m κ ∧
    2 * cardInProof_10 q r s l m κ + submoduleInProof_99 r s l m + κ + submoduleMaxBeta q s l m ≤ cardInProof 1 q r s l m κ / 2 ∧
    submoduleInProof_77 s l m + 2 * cardInProof_10 q r s l m κ ≤ cardInProof 1 q r s l m κ := by
  have hB : submoduleMaxBeta_3 1 q s l m κ (1 + 1) ≤ submoduleMaxBeta_3 d q s l m κ (d + 1) := by
    simp only [submoduleMaxBeta_3]
    refine Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by norm_num)
        (by omega : 1 + 1 ≤ d + 1)).trans
      (Nat.pow_le_pow_left (by omega) _))
  have hκ : κ ≤ submoduleMaxBeta_3 1 q s l m κ (1 + 1) := by
    simp only [submoduleMaxBeta_3, submoduleMaxBeta_5]
    rw [show (8 * 1) ^ (1 + 1) = 64 by norm_num]; omega
  have hlead : submoduleInProof_77 s l m ≤ submoduleMaxBeta q s l m := by
    unfold submoduleMaxBeta submoduleMaxBeta_2; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hbeta : submoduleInProof_99 r s l m ≤ r * submoduleMaxBeta_4 s l m := by
    have h1 : submoduleInProof_99 r s l m ≤ r * (submoduleInProof_26 m * l) := by
      unfold submoduleInProof_99
      calc submoduleInProof_26 m * ((r - 1) * l - (s + 1) * r) ≤ submoduleInProof_26 m * (r * l) :=
            Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right l (Nat.sub_le r 1)))
        _ = r * (submoduleInProof_26 m * l) := by ring
    have h2 : submoduleInProof_26 m * l ≤ submoduleMaxBeta_4 s l m := by
      unfold submoduleMaxBeta_4 totalDegreeNatDegree
      have e : 2 * submoduleInProof_26 m * (l + s) = submoduleInProof_26 m * l + (submoduleInProof_26 m * l + 2 * submoduleInProof_26 m * s) := by ring
      calc submoduleInProof_26 m * l ≤ 2 * submoduleInProof_26 m * (l + s) := by rw [e]; exact Nat.le_add_right _ _
        _ ≤ (m + 1) * (2 * submoduleInProof_26 m * (l + s)) := Nat.le_mul_of_pos_left _ (by omega)
    exact h1.trans (Nat.mul_le_mul_left _ h2)
  set X₁ := submoduleMaxBeta_2 q m + submoduleMaxBeta_4 s l m + submoduleMaxBeta q s l m + submoduleMaxBeta_3 1 q s l m κ (1 + 1) with hX₁
  have hr4 : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have hBNotMemRoots : submoduleInProof_99 r s l m ≤ r ^ 4 * X₁ := hbeta.trans (Nat.mul_le_mul hr4 (by omega))
  have polynomialInProof_119 : X₁ ≤ r ^ 4 * X₁ := Nat.le_mul_of_pos_left _ (by positivity)
  have realInProof_31 : r ^ 4 * X₁ ≤ q * (r ^ 4 * X₁) := Nat.le_mul_of_pos_left _ (by omega)
  have hS1 : cardInProof 1 q r s l m κ = 100 * (q * (r ^ 4 * X₁)) := by
    simp only [cardInProof, hX₁]; ring
  have hSd : cardInProof d q r s l m κ = 100 * d * q * r ^ 4 *
      (submoduleMaxBeta_2 q m + submoduleMaxBeta_4 s l m + submoduleMaxBeta q s l m + submoduleMaxBeta_3 d q s l m κ (d + 1)) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hS1, hSd]
    have : X₁ ≤ submoduleMaxBeta_2 q m + submoduleMaxBeta_4 s l m + submoduleMaxBeta q s l m + submoduleMaxBeta_3 d q s l m κ
        (d + 1) := by omega
    calc d * (100 * (q * (r ^ 4 * X₁))) = 100 * d * q * r ^ 4 * X₁ := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ this
  · unfold cardInProof_10; rw [hS1]; omega
  · unfold cardInProof_10; rw [hS1]; omega

end ArithmeticConditionCondition_3

end Arithmetic.BinaryForms.WittVectorWeights

end

end
