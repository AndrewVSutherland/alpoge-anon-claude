import Mathlib

namespace FunctionFieldHeights
open IntermediateField WithZero
noncomputable section

class IrreducibleSubmoduleCondition (k Φ : Type) [Field k] [Field Φ] [Algebra k Φ] : Prop where
  out : ∃ t : Φ, Transcendental k t ∧ FiniteDimensional k⟮t⟯ Φ

@[ext] structure PlaceImpl (k Φ : Type) [Field k] [Field Φ] [Algebra k Φ] where
  val : Valuation Φ ℤᵐ⁰
  surj : Function.Surjective val
  const : ∀ c : k, c ≠ 0 → val (algebraMap k Φ c) = 1

def asIdealEqP (k : Type) {Φ : Type} [Field k] [Field Φ] [Algebra k Φ] (u : Φ) : ℕ := Module.finrank k⟮u⟯ Φ

def finrankLeMinpoly {k E L : Type} [Field k] [Field E] [Field L] [Algebra k E] [Algebra k L] (φ : E →ₐ[k] L) : ℕ :=
  Module.finrank φ.fieldRange L

variable {k Φ : Type} [Field k] [Field Φ] [Algebra k Φ]

namespace PlaceImpl
variable (v : PlaceImpl k Φ)

def valuationIdentity (u : Φ) : ℤ := -log (v.val u)

def WithTopCondition (u : Φ) (n : ℤ) : Prop := v.val u ≤ exp (-n)

def valuationIdentity_2 : Φ := (v.surj (exp (-1))).choose

theorem valuationIdentityEqExp : v.val v.valuationIdentity_2 = exp (-1) := (v.surj (exp (-1))).choose_spec
theorem valuationIdentityNeZero_2 : v.valuationIdentity_2 ≠ 0 := fun h => by
  have := v.valuationIdentityEqExp
  rw [h, map_zero] at this
  exact exp_ne_zero this.symm
@[simp] theorem valuationIdentityEqOne : v.valuationIdentity v.valuationIdentity_2 = 1 := by simp [valuationIdentity, valuationIdentityEqExp]
@[simp] theorem valuationEqWithZero : v.valuationIdentity 0 = 0 := by simp [valuationIdentity]
@[simp] theorem valuationIdentityIffExp : v.valuationIdentity 1 = 0 := by simp [valuationIdentity]
@[simp] theorem valuationIdentityIdentity_6 (u : Φ) : v.valuationIdentity (-u) = v.valuationIdentity u := by simp [valuationIdentity]
@[simp] theorem orderIdentity (u : Φ) : v.valuationIdentity u⁻¹ = -v.valuationIdentity u := by simp [valuationIdentity]
@[simp] theorem orderIdentity_3 (u : Φ) (n : ℕ) : v.valuationIdentity (u ^ n) = n * v.valuationIdentity u := by simp [valuationIdentity]
@[simp] theorem valuationIdentityIdentity (u : Φ) (n : ℤ) : v.valuationIdentity (u ^ n) = n * v.valuationIdentity u := by simp [valuationIdentity]
@[simp] theorem algebraMapEqZero (c : k) : v.valuationIdentity (algebraMap k Φ c) = 0 := by
  by_cases h : c = 0
  · simp [h]
  · simp [valuationIdentity, v.const c h]

theorem aevalEqC {u : Φ} (h : u ≠ 0) : v.val u = exp (-v.valuationIdentity u) := by
  rw [valuationIdentity, neg_neg, exp_log (by simpa using h)]

theorem orderIdentity_2 {u w : Φ} (hu : u ≠ 0) (hw : w ≠ 0) : v.valuationIdentity (u * w) = v.valuationIdentity u + v.valuationIdentity w := by
  rw [valuationIdentity, map_mul, log_mul (by simpa using hu) (by simpa using hw), valuationIdentity, valuationIdentity]; ring

theorem valuationIdentityIdentity_2 {u w : Φ} (hu : u ≠ 0) (hw : w ≠ 0) : v.valuationIdentity (u / w) = v.valuationIdentity u - v.valuationIdentity w := by
  rw [div_eq_mul_inv, v.orderIdentity_2 hu (inv_ne_zero hw), orderIdentity]; ring

theorem cardGt_6 {ι : Type*} (s : Finset ι) (u : ι → Φ) (h : ∀ i ∈ s, u i ≠ 0) :
    v.valuationIdentity (∏ i ∈ s, u i) = ∑ i ∈ s, v.valuationIdentity (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, v.orderIdentity_2 (h i (by simp))
      (Finset.prod_ne_zero_iff.2 fun j hj => h j (by simp [hj])), ih fun j hj => h j (by simp [hj])]

theorem valuationIff_3 {u : Φ} (h : u ≠ 0) {n : ℤ} : v.WithTopCondition u n ↔ n ≤ v.valuationIdentity u := by
  rw [WithTopCondition, v.aevalEqC h, exp_le_exp]; omega

theorem valuationIdentityIff_4 {u : Φ} {n : ℤ} : v.WithTopCondition u n ↔ u = 0 ∨ n ≤ v.valuationIdentity u := by
  by_cases h : u = 0
  · simp [h, WithTopCondition]
  · simp [h, v.valuationIff_3 h]

@[simp] theorem genInProof_2 (n : ℤ) : v.WithTopCondition 0 n := by simp [WithTopCondition]
theorem valuationIdentity_16 (u : Φ) : v.WithTopCondition u (v.valuationIdentity u) := v.valuationIdentityIff_4.2 (Or.inr le_rfl)
theorem valuationIff_10 {u : Φ} : v.WithTopCondition u 0 ↔ v.val u ≤ 1 := by simp [WithTopCondition]
theorem algebraMapIff_3 {u : Φ} : v.WithTopCondition u 1 ↔ v.val u < 1 := by
  by_cases h : u = 0
  · simp [h]
  · rw [v.valuationIff_3 h, v.aevalEqC h, ← exp_zero, exp_lt_exp]; omega
theorem algebraMapInProof_4 (c : k) : v.WithTopCondition (algebraMap k Φ c) 0 := v.valuationIdentityIff_4.2 (Or.inr (by simp))
theorem nonunitsIff : v.WithTopCondition 1 0 := v.valuationIdentityIff_4.2 (Or.inr (by simp))
theorem algebraMapIff_6 {c : k} : v.WithTopCondition (algebraMap k Φ c) 1 ↔ c = 0 := by
  rw [valuationIdentityIff_4]; simp

variable {v}
theorem WithTopCondition.mono {u : Φ} {m n : ℤ} (h : v.WithTopCondition u n) (hm : m ≤ n) : v.WithTopCondition u m :=
  le_trans h (exp_le_exp.2 (by omega))
theorem WithTopCondition.add {u w : Φ} {n : ℤ} (hu : v.WithTopCondition u n) (hw : v.WithTopCondition w n) : v.WithTopCondition (u + w) n := v.val.map_add_le hu hw
theorem WithTopCondition.existsCharZeroIsAlgClosed {u : Φ} {n : ℤ} (hu : v.WithTopCondition u n) : v.WithTopCondition (-u) n := by simpa [WithTopCondition] using hu
theorem WithTopCondition.intermediateFieldGt {u w : Φ} {n : ℤ} (hu : v.WithTopCondition u n) (hw : v.WithTopCondition w n) : v.WithTopCondition (u - w) n := v.val.map_sub_le hu hw
theorem WithTopCondition.mul {u w : Φ} {m n : ℤ} (hu : v.WithTopCondition u m) (hw : v.WithTopCondition w n) : v.WithTopCondition (u * w) (m + n) := by
  unfold WithTopCondition at *
  rw [map_mul, neg_add, exp_add]; exact mul_le_mul' hu hw
theorem WithTopCondition.smul {u : Φ} {n : ℤ} (hu : v.WithTopCondition u n) (c : k) : v.WithTopCondition (c • u) n := by
  simpa [Algebra.smul_def] using (v.algebraMapInProof_4 c).mul hu
theorem WithTopCondition.mprInProof {ι : Type*} {s : Finset ι} {u : ι → Φ} {n : ℤ} (h : ∀ i ∈ s, v.WithTopCondition (u i) n) :
    v.WithTopCondition (∑ i ∈ s, u i) n := v.val.map_sum_le h
theorem WithTopCondition.inlMemInr {ι : Type*} {s : Finset ι} {u : ι → Φ} {n : ι → ℤ} (h : ∀ i ∈ s, v.WithTopCondition (u i) (n i)) :
    v.WithTopCondition (∏ i ∈ s, u i) (∑ i ∈ s, n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using v.nonunitsIff
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))
theorem WithTopCondition.pow {u : Φ} {n : ℤ} (hu : v.WithTopCondition u n) (m : ℕ) : v.WithTopCondition (u ^ m) (m * n) := by
  simpa using WithTopCondition.inlMemInr (s := Finset.range m) (u := fun _ => u) (n := fun _ => n) fun _ _ => hu
theorem WithTopCondition.aeval {σ : Type*} {y : σ → Φ} (hy : ∀ i, v.WithTopCondition (y i) 0) (A : MvPolynomial σ k) :
    v.WithTopCondition (MvPolynomial.aeval y A) 0 := by
  induction A using MvPolynomial.induction_on with
  | C a => simpa using v.algebraMapInProof_4 a
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (hy i)
theorem WithTopCondition.aInProof {u w : Φ} {m n : ℤ} (h : v.WithTopCondition (u * w) (m + n)) (hu : ¬ v.WithTopCondition u (m + 1)) : v.WithTopCondition w n := by
  by_cases hw : w = 0
  · simp [hw]
  have hu0 : u ≠ 0 := fun e => hu (by simp [e])
  rw [v.valuationIff_3 (mul_ne_zero hu0 hw), v.orderIdentity_2 hu0 hw] at h
  rw [v.valuationIff_3 hu0] at hu
  rw [v.valuationIff_3 hw]; omega

variable (v)
def logUniv_3 {ι : Type} [Fintype ι] (y : ι → Φ) : ℤ := -log (Finset.univ.sup fun i => v.val (y i))

def valuationIdentityIdentity_17 (D : Derivation k Φ Φ) : ℤ := v.valuationIdentity (D v.valuationIdentity_2)
end PlaceImpl

def ht (k : Type) {Φ : Type} [Field k] [Field Φ] [Algebra k Φ] {ι : Type} [Fintype ι] (y : ι → Φ) : ℤ :=
  ∑ᶠ v : PlaceImpl k Φ, -v.logUniv_3 y

open Classical in
def aevalEqPolynomial (k Φ : Type) [Field k] [Field Φ] [Algebra k Φ] : Derivation k Φ Φ :=
  if h : ∃ D : Derivation k Φ Φ, D ≠ 0 then h.choose else 0

def aevalIdentity_3 (k Φ : Type) [Field k] [Field Φ] [Algebra k Φ] : ℤ := ∑ᶠ v : PlaceImpl k Φ, v.valuationIdentityIdentity_17 (aevalEqPolynomial k Φ)

end
end FunctionFieldHeights
