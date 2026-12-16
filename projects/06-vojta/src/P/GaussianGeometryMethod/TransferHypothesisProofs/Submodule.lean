import P.GaussianGeometryMethod.LiftsAndGenerators.ArithmeticAllDegreesFormCondition
import P.GaussianGeometryMethod.LiftsAndGenerators.MulBound
import P.GaussianGeometryMethod.RandomIntegerVariables.ArithmeticElimInr2

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits
open Arithmetic.E (submoduleInProof_16 LocMeasureCondition subalgebraMvPolynomial submoduleInProof_21 ZModCondition MeasureSubgroupEquivCondition SubmoduleExpCondition NeZeroSubmoduleCondition_6 SubmoduleDependsOnCondition_2 SubmoduleSubgroupEquivCondition_5)
open Arithmetic.E.RuleSystemTransfer (eNNRealIdentity)

namespace SubmoduleFamCondition

variable {𝒜 : Type}

def submoduleInProof_364 [DecidableEq 𝒜] (f : (𝒜 → ℤ) → 𝒜 → ℤ) (Z : 𝒜 → submoduleInProof_16) (t : Finset 𝒜) : 𝒜 → submoduleInProof_16 :=
  fun α ω => Z α ω + if α ∈ t then f (fun β => Z β ω) α else 0

theorem submoduleEqZ_5 [DecidableEq 𝒜] (f : (𝒜 → ℤ) → 𝒜 → ℤ) (Z : 𝒜 → submoduleInProof_16) : submoduleInProof_364 f Z ∅ = Z := by
  funext α ω
  simp [submoduleInProof_364]

theorem submoduleEqAdd_6 [Fintype 𝒜] [DecidableEq 𝒜] (f : (𝒜 → ℤ) → 𝒜 → ℤ) (Z : 𝒜 → submoduleInProof_16) :
    submoduleInProof_364 f Z Finset.univ = eNNRealIdentity (fun v => v + f v) Z := by
  funext α ω
  simp [submoduleInProof_364, eNNRealIdentity]

theorem submoduleIdentity_179 [DecidableEq 𝒜] {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (rEqZero : ∀ v, ∀ α ∉ s, f v α = 0)
    (Z : 𝒜 → submoduleInProof_16) (t : Finset 𝒜) (ω : MixedSampleSpace) {β : 𝒜} (hβ : β ∉ s) : submoduleInProof_364 f Z t β ω = Z β ω := by
  simp [submoduleInProof_364, rEqZero _ β hβ]

theorem submoduleEqUpdate [DecidableEq 𝒜] {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (hfsImpl : ∀ α, DependsOn (fun v => f v α) sᶜ) (rEqZero : ∀ v, ∀ α ∉ s, f v α = 0)
    (Z : 𝒜 → submoduleInProof_16) {a : 𝒜} {t : Finset 𝒜} (ha : a ∉ t) :
    submoduleInProof_364 f Z (insert a t) = Function.update (submoduleInProof_364 f Z t) a
      (fun ω => submoduleInProof_364 f Z t a ω + f (fun β => submoduleInProof_364 f Z t β ω) a) := by
  funext α ω
  have key : f (fun β => submoduleInProof_364 f Z t β ω) a = f (fun β => Z β ω) a :=
    hfsImpl a fun β hβ => submoduleIdentity_179 rEqZero Z t ω hβ
  by_cases h : α = a
  · subst h
    simp only [Function.update_self]
    rw [key]
    simp [submoduleInProof_364, ha]
  · simp [submoduleInProof_364, h]

theorem dependsOnGt_2 {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (hfsImpl : ∀ α, DependsOn (fun v => f v α) sᶜ) (rEqZero : ∀ v, ∀ α ∉ s, f v α = 0) (a : 𝒜) :
    DependsOn (fun v => f v a) ({a}ᶜ : Set 𝒜) := by
  by_cases ha : a ∈ s
  · refine (hfsImpl a).mono fun β hβ => ?_
    rintro rfl
    exact hβ ha
  · intro v w _
    simp only [rEqZero v a ha, rEqZero w a ha]

theorem submoduleCard_13 [Fintype 𝒜] [DecidableEq 𝒜] (hAdd : SubmoduleDependsOnCondition_2) {Z : 𝒜 → submoduleInProof_16} {z : 𝒜 → ℝ} {x : ℝ}
    (hZImpl : LocMeasureCondition Z z 0)
    {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (hfsImpl : ∀ α, DependsOn (fun v => f v α) sᶜ) (rEqZero : ∀ v, ∀ α ∉ s, f v α = 0)
    (prodMulDistribHprod : ∀ v : 𝒜 → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (z β)) →
      ∀ α, |(f v α : ℝ)| ≤ Real.exp (z α - x))
    (t : Finset 𝒜) : LocMeasureCondition (submoduleInProof_364 f Z t) z (t.card * (2 * Real.exp (-x))) := by
  induction t using Finset.induction_on with
  | empty => simpa [submoduleEqZ_5] using hZImpl
  | insert a t ha ih =>
    have h := hAdd (submoduleInProof_364 f Z t) z _ ih a (fun v => f v a)
      (dependsOnGt_2 hfsImpl rEqZero a) (Real.exp (z a - x)) fun v hvImpl => prodMulDistribHprod v hvImpl a
    rw [← submoduleEqUpdate hfsImpl rEqZero Z ha] at h
    have e : 2 * Real.exp (z a - x) / Real.exp (z a) = 2 * Real.exp (-x) := by
      rw [mul_div_assoc, ← Real.exp_sub]
      congr 2
      ring
    refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
    rw [e, Finset.card_insert_of_notMem ha]
    push_cast
    ring

theorem powLeExp_2 {p : ℕ} (hp : 0 < p) {memOfValuationLeOne : ℝ} (h : Real.log p ≤ memOfValuationLeOne) (n : ℕ) :
    ((p ^ n : ℕ) : ℝ) ≤ Real.exp (n * memOfValuationLeOne) := by
  have h1 : (p : ℝ) ≤ Real.exp memOfValuationLeOne := (Real.log_le_iff_le_exp (by exact_mod_cast hp)).1 h
  rw [Real.exp_nat_mul]
  push_cast
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1 n

theorem expLeCard_4 [Fintype 𝒜] {z : 𝒜 → ℝ} {x L : ℝ} (hx : ∀ α, x ≤ z α) {q : ℕ}
    (hq : (q : ℝ) ≤ Real.exp L) :
    ∑ α : 𝒜, (if q = 1 then 0 else 2 * (q : ℝ) / Real.exp (z α)) ≤
      2 * Fintype.card 𝒜 * Real.exp (L - x) := by
  have term : ∀ α : 𝒜, (if q = 1 then 0 else 2 * (q : ℝ) / Real.exp (z α)) ≤
      2 * Real.exp (L - x) := by
    intro α
    split_ifs
    · positivity
    · calc 2 * (q : ℝ) / Real.exp (z α) ≤ 2 * (q : ℝ) / Real.exp x :=
            div_le_div_of_nonneg_left (by positivity) (Real.exp_pos x)
              (Real.exp_le_exp.2 (hx α))
        _ ≤ 2 * Real.exp L / Real.exp x := by gcongr
        _ = 2 * Real.exp (L - x) := by rw [Real.exp_sub]; ring
  calc ∑ α : 𝒜, (if q = 1 then 0 else 2 * (q : ℝ) / Real.exp (z α))
      ≤ ∑ _α : 𝒜, 2 * Real.exp (L - x) := Finset.sum_le_sum fun α _ => term α
    _ = 2 * Fintype.card 𝒜 * Real.exp (L - x) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

end SubmoduleFamCondition

open SubmoduleFamCondition in
theorem arithmeticPos_3 : HeightTransferCondition_14 := by
  obtain ⟨-, -, -, -, -, -, hAdd, -, -, -, -, -, -, -, hclosedInProof_4, hHasDerivAtEqDifferentiableAt_2, -, -, -, -, -, -, -, -, -, -, -,
    -, -, arithmeticInProof_375⟩ := Arithmetic.E.arithmeticElimInr
  intro 𝒜 _ _ Z z x hZImpl
  refine ⟨fun {A} {n} S hx => ?_, fun s f hfsImpl rEqZero prodMulDistribHprod => ?_⟩
  · intro P hP
    have hp : 0 < (P.1 : ℕ) := P.1.2.pos
    have hR := hclosedInProof_4 Z z 0 hZImpl (fun _ => (P.1 : ℕ) ^ n) fun _ => Nat.one_le_pow _ _ hp
    have hR' : MeasureSubgroupEquivCondition Z (fun _ => (P.1 : ℕ) ^ n) (2 * Fintype.card 𝒜 * Real.exp (n * S.memOfValuationLeOne - x)) := by
      unfold MeasureSubgroupEquivCondition at hR ⊢
      refine hR.trans ?_
      rw [zero_add]
      exact expLeCard_4 hx (powLeExp_2 hp (S.hP P hP).2 n)
    exact hHasDerivAtEqDifferentiableAt_2 _ Z _ hZImpl.1 hR'
  · obtain ⟨g, hg⟩ := arithmeticInProof_375 Z _ z 0 _ hZImpl (submoduleCard_13 hAdd hZImpl hfsImpl rEqZero prodMulDistribHprod Finset.univ)
    refine ⟨g, ?_⟩
    rw [submoduleEqAdd_6] at hg
    unfold subalgebraMvPolynomial at hg ⊢
    refine hg.trans (le_of_eq ?_)
    rw [Finset.card_univ]
    ring

end Arithmetic.AllDegreesForm.GaussianGeometryMethod
