module
public import P.SerreUniformityBounds.WeilRepresentationForms.ArithmeticConditionCondition
import P.SerreUniformityBounds.WeilRepresentationForms.ZModMapMul
import P.SerreUniformityBounds.WeilRepresentationForms.ZModTwoNeZero
import P.SerreUniformityBounds.WeilRepresentationForms.Discr

@[expose] public section

namespace Arithmetic.Variants.ModularFormHeights

open Corollaries Matrix
open scoped MatrixGroups

namespace ArithmeticVariantsCondition_66

section DepSubalgebraEndDegreeDepData

variable {L : Subfield ℂ} (v : AbsoluteValue L ℝ) (hvImpl : IsNonarchimedean v)

def abc_and_logarithmicRadicalBound : Subring L where
  carrier := {a | v a ≤ 1}
  mul_mem' {a b} ha hb := by
    have ha' : v a ≤ 1 := ha
    have hb' : v b ≤ 1 := hb
    show v (a * b) ≤ 1
    rw [map_mul]
    nlinarith [v.nonneg a, v.nonneg b]
  one_mem' := by simp
  add_mem' {a b} ha hb := (hvImpl a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

def idealAbcAndLogarithmicRadicalBound : Ideal (abc_and_logarithmicRadicalBound v hvImpl) where
  carrier := {a | v a < 1}
  add_mem' {a b} ha hb := (hvImpl a b).trans_lt (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' c a ha := by
    have ha' : v (a : L) < 1 := ha
    show v ((c : L) * a) < 1
    rw [map_mul]
    calc v c * v a ≤ 1 * v a := mul_le_mul_of_nonneg_right c.2 (v.nonneg _)
      _ < 1 := by rwa [one_mul]

theorem isMaximalInProof_11 : (idealAbcAndLogarithmicRadicalBound v hvImpl).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => ?_, fun I x hle hx hxI => ?_⟩
  · have h1 : v ((1 : abc_and_logarithmicRadicalBound v hvImpl) : L) < 1 := h
    simp at h1
  · have hx1 : v (x : L) = 1 := le_antisymm x.2 (not_lt.mp hx)
    have hx0 : (x : L) ≠ 0 := by
      intro h
      rw [h, map_zero] at hx1
      exact zero_ne_one hx1
    have hinv : (x : L)⁻¹ ∈ abc_and_logarithmicRadicalBound v hvImpl := by
      show v (x : L)⁻¹ ≤ 1
      rw [map_inv₀, hx1, inv_one]
    have h1 : (1 : abc_and_logarithmicRadicalBound v hvImpl) = ⟨(x : L)⁻¹, hinv⟩ * x :=
      Subtype.ext (by simp [hx0])
    rw [h1]
    exact I.mul_mem_left _ hxI

instance : (idealAbcAndLogarithmicRadicalBound v hvImpl).IsMaximal := isMaximalInProof_11 v hvImpl

abbrev existsPresheafStalk : Type := abc_and_logarithmicRadicalBound v hvImpl ⧸ idealAbcAndLogarithmicRadicalBound v hvImpl

noncomputable instance : Field (existsPresheafStalk v hvImpl) := Ideal.Quotient.field _

noncomputable def rangeConditionImage : Subring ℂ := (abc_and_logarithmicRadicalBound v hvImpl).map L.subtype

theorem algHomMemFieldRangeMem {z : ℂ} : z ∈ rangeConditionImage v hvImpl ↔ ∃ a : L, v a ≤ 1 ∧ (a : ℂ) = z := by
  simp only [rangeConditionImage, Subring.mem_map]
  rfl

noncomputable def idealQuotient_19 : rangeConditionImage v hvImpl →+* existsPresheafStalk v hvImpl :=
  (Ideal.Quotient.mk (idealAbcAndLogarithmicRadicalBound v hvImpl)).comp
    ((abc_and_logarithmicRadicalBound v hvImpl).equivMapOfInjective L.subtype Subtype.val_injective).symm.toRingHom

noncomputable def reduce (z : ℂ) : existsPresheafStalk v hvImpl := by
  classical
  exact if h : z ∈ rangeConditionImage v hvImpl then idealQuotient_19 v hvImpl ⟨z, h⟩ else 0

theorem reduceEqIsLocalRing {z : ℂ} (h : z ∈ rangeConditionImage v hvImpl) : reduce v hvImpl z = idealQuotient_19 v hvImpl ⟨z, h⟩ := by
  simp [reduce, h]

theorem reduceIdentity_4 {z w : ℂ} (hz : z ∈ rangeConditionImage v hvImpl) (hw : w ∈ rangeConditionImage v hvImpl) :
    reduce v hvImpl (z + w) = reduce v hvImpl z + reduce v hvImpl w := by
  rw [reduceEqIsLocalRing v hvImpl (add_mem hz hw), reduceEqIsLocalRing v hvImpl hz, reduceEqIsLocalRing v hvImpl hw, ← map_add]
  rfl

theorem reduceIdentity {z w : ℂ} (hz : z ∈ rangeConditionImage v hvImpl) (hw : w ∈ rangeConditionImage v hvImpl) :
    reduce v hvImpl (z * w) = reduce v hvImpl z * reduce v hvImpl w := by
  rw [reduceEqIsLocalRing v hvImpl (mul_mem hz hw), reduceEqIsLocalRing v hvImpl hz, reduceEqIsLocalRing v hvImpl hw, ← map_mul]
  rfl

theorem reduceEqOne : reduce v hvImpl 1 = 1 := by
  rw [reduceEqIsLocalRing v hvImpl (one_mem _), ← map_one (idealQuotient_19 v hvImpl)]
  rfl

theorem reduceEqZero : reduce v hvImpl 0 = 0 := by
  rw [reduceEqIsLocalRing v hvImpl (zero_mem _), ← map_zero (idealQuotient_19 v hvImpl)]
  rfl

theorem reduceEqM (m : ℕ) : reduce v hvImpl (m : ℂ) = m := by
  rw [reduceEqIsLocalRing v hvImpl (natCast_mem _ m), ← map_natCast (idealQuotient_19 v hvImpl) m]
  rfl

theorem reduceIdentity_7 {ι : Type*} (t : Finset ι) (f : ι → ℂ) (h : ∀ i ∈ t, f i ∈ rangeConditionImage v hvImpl) :
    reduce v hvImpl (∑ i ∈ t, f i) = ∑ i ∈ t, reduce v hvImpl (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [reduceEqZero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      reduceIdentity_4 v hvImpl (h a (Finset.mem_insert_self a t))
        (sum_mem fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

theorem reduceEqResidue {a : L} (ha : v a ≤ 1) :
    reduce v hvImpl (a : ℂ) = Ideal.Quotient.mk (idealAbcAndLogarithmicRadicalBound v hvImpl) ⟨a, ha⟩ := by
  have hm : (a : ℂ) ∈ rangeConditionImage v hvImpl := (algHomMemFieldRangeMem v hvImpl).2 ⟨a, ha, rfl⟩
  rw [reduceEqIsLocalRing v hvImpl hm]
  have he : ((abc_and_logarithmicRadicalBound v hvImpl).equivMapOfInjective L.subtype Subtype.val_injective).symm ⟨(a : ℂ), hm⟩ =
      ⟨a, ha⟩ := by
    rw [RingEquiv.symm_apply_eq]
    rfl
  change Ideal.Quotient.mk _
    (((abc_and_logarithmicRadicalBound v hvImpl).equivMapOfInjective L.subtype Subtype.val_injective).symm ⟨(a : ℂ), hm⟩) = _
  rw [he]

theorem reduceNeZero_2 {a : L} (ha : v a = 1) : reduce v hvImpl (a : ℂ) ≠ 0 := by
  rw [reduceEqResidue v hvImpl ha.le, Ne, Ideal.Quotient.eq_zero_iff_mem]
  intro h
  have h1 : v a < 1 := h
  rw [ha] at h1
  exact lt_irrefl _ h1

theorem existsLeAntisymmNotLt {z : ℂ} (hz : z ∈ rangeConditionImage v hvImpl) (h : reduce v hvImpl z ≠ 0) :
    ∃ a : L, (a : ℂ) = z ∧ v a = 1 := by
  obtain ⟨a, ha, rfl⟩ := (algHomMemFieldRangeMem v hvImpl).1 hz
  refine ⟨a, rfl, le_antisymm ha (not_lt.mp fun hlt => h ?_)⟩
  rw [reduceEqResidue v hvImpl ha, Ideal.Quotient.eq_zero_iff_mem]
  exact hlt

end DepSubalgebraEndDegreeDepData

section reduceInProof_5

variable {p : ℕ} [Fact p.Prime]

theorem addEqMul_12 (s t : ZMod p) : zModStdAddChar_4 (s + t) = zModStdAddChar_4 s * zModStdAddChar_4 t := by
  simp only [zModStdAddChar_4, mul_add, AddChar.map_add_eq_mul]

theorem zModEqOne_8 : zModStdAddChar_4 (0 : ZMod p) = 1 := by
  simp [zModStdAddChar_4]

theorem existsSubtypeSubmonoidClass {L : Subfield ℂ} (v : AbsoluteValue L ℝ)
    (hζ : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L) (t : ZMod p) :
    ∃ a : L, (a : ℂ) = zModStdAddChar_4 t ∧ v a = 1 := by
  set ζ : L := ⟨_, hζ⟩ with aevalInProof_102
  have hpowImpl : ζ ^ p = 1 := by
    apply Subtype.ext
    simp only [aevalInProof_102, SubmonoidClass.coe_pow, OneMemClass.coe_one]
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self, AddChar.map_zero_eq_one]
  have hv1 : v ζ = 1 := by
    have h : v ζ ^ p = 1 := by rw [← map_pow, hpowImpl, map_one]
    exact (pow_eq_one_iff_of_nonneg (v.nonneg _) (Fact.out : p.Prime).ne_zero).1 h
  refine ⟨ζ ^ ((48 : ZMod p)⁻¹ * t).val, ?_, by rw [map_pow, hv1, one_pow]⟩
  simp only [aevalInProof_102, SubmonoidClass.coe_pow, zModStdAddChar_4]
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

theorem zModEqZero_10 (zMod_269 : (48 : ZMod p) ≠ 0) : ∑ t : ZMod p, zModStdAddChar_4 t = 0 := by
  have hNeInProof : (ZMod.stdAddChar (N := p)).mulShift (48 : ZMod p)⁻¹ ≠ 1 :=
    ZMod.isPrimitive_stdAddChar p (inv_ne_zero zMod_269)
  simpa [AddChar.mulShift_apply, zModStdAddChar_4] using AddChar.sum_eq_zero_of_ne_one hNeInProof

end reduceInProof_5

def piFinsetIcc_4 (n : ℕ) : Finset (Fin 3 → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (-6 : ℤ) 6).filter
    fun w => w 0 * w 0 + w 1 * w 1 + w 2 * w 2 = 2 * n ∧ (6 : ℤ) ∣ w 0 + w 1 + w 2

theorem cardBound_114 {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) :
    (piFinsetIcc_4 n).card ≤ 36 ∧ 0 < (piFinsetIcc_4 n).card := by
  rcases hn with rfl | rfl | rfl | rfl <;> decide +kernel

theorem addIff_14 {n : ℕ} {w : Fin 3 → ℤ} : w ∈ piFinsetIcc_4 n ↔ (∀ i, -6 ≤ w i ∧ w i ≤ 6) ∧
    w 0 * w 0 + w 1 * w 1 + w 2 * w 2 = 2 * n ∧ (6 : ℤ) ∣ w 0 + w 1 + w 2 := by
  simp [piFinsetIcc_4, Fintype.mem_piFinset]

theorem zModIff_8 {n : ℕ} (hn : n ≤ 19) {w : Fin 3 → ℤ} (hw : w ⬝ᵥ w = 2 * n)
    (h6Impl : (6 : ℤ) ∣ ∑ i, w i) : w ∈ piFinsetIcc_4 n := by
  simp only [dotProduct, Fin.sum_univ_three] at hw h6Impl
  have hn' : (n : ℤ) ≤ 19 := by exact_mod_cast hn
  refine addIff_14.2 ⟨fun i => ?_, hw, h6Impl⟩
  fin_cases i <;> simp <;> constructor <;>
    nlinarith [mul_self_nonneg (w 0), mul_self_nonneg (w 1), mul_self_nonneg (w 2)]

theorem wIdentity_23 {p : ℕ} (hp : 13 ≤ p) {n : ℕ} {w w' : Fin 3 → ℤ} (hw : w ∈ piFinsetIcc_4 n)
    (hw' : w' ∈ piFinsetIcc_4 n) (h : (fun i => (w i : ZMod p)) = fun i => (w' i : ZMod p)) : w = w' := by
  funext i
  have hi := congrFun h i
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hi
  have b := (addIff_14.1 hw).1 i
  have b' := (addIff_14.1 hw').1 i
  have hlt : |w' i - w i| < (p : ℤ) := by
    rw [abs_lt]
    constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd hi hlt
  omega

theorem addIffZMODEq {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : ZMODIsCoprimeCondition n κ) {w : Fin 3 → ℤ}
    (hw : w ∈ piFinsetIcc_4 n) : κ w = 1 ∨ κ w = -1 := by
  obtain ⟨-, hsq, h6Impl⟩ := addIff_14.1 hw
  have h := hκ.1 w
  have hc : (6 : ℤ) ∣ ∑ i, w i ∧ w ⬝ᵥ w ≡ 2 * n [ZMOD 48] := by
    refine ⟨by simpa [Fin.sum_univ_three] using h6Impl, ?_⟩
    simp only [dotProduct, Fin.sum_univ_three]
    rw [hsq]
  simp only [hc, and_self, ite_true] at h
  have h2 : (κ w - 1) * (κ w + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h2 with h1 | h1
  · left; linarith
  · right; linarith

theorem zModIdentity_275 {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : n ≤ 19) {κ : (Fin 3 → ℤ) → ℤ}
    (hκ : ZMODIsCoprimeCondition n κ) (x : Fin 3 → ZMod p) :
    zMod_42 n κ x = ∑ w ∈ piFinsetIcc_4 n, if (fun i => (w i : ZMod p)) = x then (κ w : ℂ) else 0 := by
  classical
  unfold zMod_42
  have hinImpl : ∀ w : Fin 3 → ℤ, (∑ᶠ (_ : w ⬝ᵥ w = 2 * n ∧ (fun i => (w i : ZMod p)) = x), (κ w : ℂ)) =
      if w ⬝ᵥ w = 2 * n ∧ (fun i => (w i : ZMod p)) = x then (κ w : ℂ) else 0 := fun w => finsum_eq_if
  simp_rw [hinImpl]
  rw [finsum_eq_sum_of_support_subset (s := piFinsetIcc_4 n)]
  · refine Finset.sum_congr rfl fun w hw => ?_
    have hsq : w ⬝ᵥ w = 2 * n := by
      simp only [dotProduct, Fin.sum_univ_three]
      exact (addIff_14.1 hw).2.1
    simp [hsq]
  · intro w hw
    rw [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hw
    obtain ⟨⟨hsq, -⟩, hMulLeMulOfNonnegLeftIdentity_10⟩ := hw
    refine zModIff_8 hn hsq ?_
    have h := hκ.1 w
    have hNeInProof : κ w ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hMulLeMulOfNonnegLeftIdentity_10)
    rw [h] at hNeInProof
    by_contra h6Impl
    exact hNeInProof (ite_eq_right_iff.2 fun hc => absurd hc.1 h6Impl)

section Cube

variable {p : ℕ} [Fact p.Prime] {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ}

theorem zModEqSum (hρ : SubringZModCondition ρ) {g : SL(2, ZMod p)} (hg : g 1 0 ≠ 0)
    (V : Finset (Fin 3 → ZMod p)) (ν : ZMod p) (φ : (Fin 3 → ZMod p) → ℂ) (hφ : ∀ y ∉ V, φ y = 0)
    (hV : ∀ y ∈ V, y ⬝ᵥ y = ν) (x : Fin 3 → ZMod p) :
    zMod_13 ρ g φ x = ∑ y ∈ V, (ρ g 0 0 ^ 3 * zModStdAddChar_4 (g 1 1 * ν / g 1 0) * φ y) *
      zModStdAddChar_4 ((g 0 0 * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ y)) / g 1 0) := by
  obtain ⟨C, hC⟩ := hρ.2.2.1 g hg
  have hC0Impl : ρ g 0 0 = C := by rw [hC]; simp [zModEqOne_8]
  unfold zMod_13
  rw [← Finset.sum_subset (Finset.subset_univ V) fun y _ hy => by rw [hφ y hy, mul_zero]]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [hC0Impl]
  simp only [hC, Fin.prod_univ_three]
  have key : zModStdAddChar_4 ((g 0 0 * x 0 ^ 2 - 2 * x 0 * y 0 + g 1 1 * y 0 ^ 2) / g 1 0) *
      zModStdAddChar_4 ((g 0 0 * x 1 ^ 2 - 2 * x 1 * y 1 + g 1 1 * y 1 ^ 2) / g 1 0) *
      zModStdAddChar_4 ((g 0 0 * x 2 ^ 2 - 2 * x 2 * y 2 + g 1 1 * y 2 ^ 2) / g 1 0) =
      zModStdAddChar_4 (g 1 1 * ν / g 1 0) * zModStdAddChar_4 ((g 0 0 * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ y)) / g 1 0) := by
    rw [← addEqMul_12, ← addEqMul_12, ← addEqMul_12]
    congr 1
    rw [← hV y hy]
    simp only [dotProduct, Fin.sum_univ_three]
    ring
  linear_combination (C ^ 3 * φ y) * key

theorem zModEqZero_9 (hρ : SubringZModCondition ρ) {g : SL(2, ZMod p)} (hg : g 1 0 = 0)
    (φ : (Fin 3 → ZMod p) → ℂ) (x : Fin 3 → ZMod p) (hx : φ (fun i => g 0 0 * x i) = 0) :
    zMod_13 ρ g φ x = 0 := by
  classical
  obtain ⟨C, -, hC⟩ := hρ.2.2.2 g hg
  unfold zMod_13
  refine Finset.sum_eq_zero fun y _ => ?_
  by_cases hy : y = fun i => g 0 0 * x i
  · rw [hy, hx, mul_zero]
  · obtain ⟨i, hi⟩ : ∃ i, y i ≠ g 0 0 * x i := by
      by_contra h
      push Not at h
      exact hy (funext h)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hC]; exact ite_eq_right_iff.2 fun h => absurd h hi),
      zero_mul]

theorem zModIdentity_28 (φ : (Fin 3 → ZMod p) → ℂ) : zMod_13 ρ 1 φ = φ := by
  classical
  funext x
  unfold zMod_13
  rw [map_one, Finset.sum_eq_single x (fun y _ hy => ?_) (by simp)]
  · simp [Matrix.one_apply_eq]
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra h
      push Not at h
      exact hy (funext h).symm
    rw [Finset.prod_eq_zero (Finset.mem_univ i)
      (show (1 : Matrix (ZMod p) (ZMod p) ℂ) (x i) (y i) = 0 from Matrix.one_apply_ne hi), zero_mul]

theorem valueNeZero_568 (hρ : SubringZModCondition ρ) {g : SL(2, ZMod p)} (hg : g 1 0 ≠ 0) : ρ g 0 0 ≠ 0 := by
  obtain ⟨C, hC⟩ := hρ.2.2.1 g hg
  intro h0
  have hC0Impl : C = 0 := by rw [← h0, hC]; simp [zModEqOne_8]
  have hz : ρ g = 0 := by
    ext x y
    rw [hC, hC0Impl, zero_mul, Matrix.zero_apply]
  have h1 := hρ.1 g
  rw [hz, zero_mul] at h1
  exact zero_ne_one h1

end Cube

section BilinMapToQuadraticMapTheory

variable {p : ℕ} [Fact p.Prime]

theorem primesEquivNeZero {m : ℕ} (h0 : 0 < m) (hm : m < p) : (m : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => absurd (Nat.le_of_dvd h0 h) (by omega)

theorem valueNeZero_196 (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (htrImpl : J.trace = 0)
    (h10Impl : J 1 0 ≠ 0) : ∃ g ∈ zMod_21 J, g 1 0 ≠ 0 := by
  classical
  have h11Impl : J 1 1 = -J 0 0 := by
    rw [Matrix.trace_fin_two] at htrImpl
    linear_combination htrImpl
  set d : ZMod p := -J 0 0 ^ 2 - J 0 1 * J 1 0 with hd
  have h2 : (2 : ZMod p) ≠ 0 := by exact_mod_cast primesEquivNeZero (p := p) (m := 2) (by omega) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by exact_mod_cast primesEquivNeZero (p := p) (m := 3) (by omega) (by omega)
  obtain ⟨a, ha, hN⟩ : ∃ a : ZMod p, a ≠ 0 ∧ a ^ 2 + d ≠ 0 := by
    by_cases h1 : (1 : ZMod p) + d = 0
    · refine ⟨2, h2, fun h => h3 ?_⟩
      linear_combination h - h1
    · exact ⟨1, one_ne_zero, by simpa using h1⟩
  set N := a ^ 2 + d
  let M : Matrix (Fin 2) (Fin 2) (ZMod p) :=
    !![N⁻¹ * (a ^ 2 - d + 2 * a * J 0 0), N⁻¹ * (2 * a * J 0 1);
      N⁻¹ * (2 * a * J 1 0), N⁻¹ * (a ^ 2 - d - 2 * a * J 0 0)]
  have hM : M.det = 1 := by
    rw [Matrix.det_fin_two_of]
    field_simp
    rw [hd]
    ring
  refine ⟨⟨M, hM⟩, ?_, ?_⟩
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl ?_⟩
    show M * J = J * M
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two, h11Impl] <;> ring
  · show N⁻¹ * (2 * a * J 1 0) ≠ 0
    exact mul_ne_zero (inv_ne_zero hN) (mul_ne_zero (mul_ne_zero h2 ha) h10Impl)

theorem filterLeMul (hp : p ≠ 2) {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (htrImpl : J.trace = 0)
    (hdetImpl : J.det ≠ 0) (h10Impl : J 1 0 ≠ 0) {R : Finset SL(2, ZMod p)} (hR : R ⊆ zMod_21 J) :
    (R.filter fun g => g 1 0 = 0).card ≤ 4 := by
  classical
  refine le_trans (Finset.card_le_card ?_)
    (zModTwoNeZero p hp J htrImpl hdetImpl h10Impl 0 0 1 (by simp))
  intro g hg
  rw [Finset.mem_filter] at hg ⊢
  exact ⟨hR hg.1, by simp [hg.2]⟩

end BilinMapToQuadraticMapTheory

section Character

variable {L : Subfield ℂ} (v : AbsoluteValue L ℝ) (hvImpl : IsNonarchimedean v) {p : ℕ} [Fact p.Prime]

theorem subringMembership_24 (hζ : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L) (t : ZMod p) :
    zModStdAddChar_4 t ∈ rangeConditionImage v hvImpl := by
  obtain ⟨a, ha, h1⟩ := existsSubtypeSubmonoidClass v hζ t
  exact (algHomMemFieldRangeMem v hvImpl).2 ⟨a, h1.le, ha⟩

noncomputable def addCharZMod (hζ : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L) :
    AddChar (ZMod p) (existsPresheafStalk v hvImpl) where
  toFun t := reduce v hvImpl (zModStdAddChar_4 t)
  map_zero_eq_one' := by rw [zModEqOne_8, reduceEqOne]
  map_add_eq_mul' a b := by
    rw [addEqMul_12, reduceIdentity v hvImpl (subringMembership_24 v hvImpl hζ a) (subringMembership_24 v hvImpl hζ b)]

theorem reduceIdentity_11 (hζ : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L) (t : ZMod p) :
    addCharZMod v hvImpl hζ t = reduce v hvImpl (zModStdAddChar_4 t) := rfl

end Character

end ArithmeticVariantsCondition_66

open ArithmeticVariantsCondition_66 in
theorem corollariesInProof_255 : ArithmeticVariantsCondition_66 := by
  intro isWeightedHomogeneous_34 hstartInProof p n s k _ κ ρ J R h L v reduceInProof_7 hθ hκ hρ htrImpl hdetImpl h10Impl hR hvImpl hζ hpvImpl
  classical
  have hp : 100 ≤ p := by
    have h1 := Corollaries.CorollariesCondition_36.powLeP reduceInProof_7
    have h2 : (100 : ℝ) ≤ 2 ^ 200 := by norm_num
    exact_mod_cast h2.trans h1
  have hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19 := hθ.1
  have hQParam : n ≤ 19 := by omega
  have zMod_269 : (48 : ZMod p) ≠ 0 := by
    exact_mod_cast primesEquivNeZero (p := p) (m := 48) (by omega) (by omega)
  have hE : ∀ g x y, ρ g x y ∈ rangeConditionImage v hvImpl := fun g x y => by
    obtain ⟨a, ha, hle, -⟩ := hstartInProof p ρ L v (by omega) hρ hvImpl hζ hpvImpl g x y
    exact (algHomMemFieldRangeMem v hvImpl).2 ⟨a, hle, ha⟩
  have hWC : ∀ t : ZMod p, zModStdAddChar_4 t ∈ rangeConditionImage v hvImpl := subringMembership_24 v hvImpl hζ
  have toIntegerInProof : ∀ g (φ : (Fin 3 → ZMod p) → ℂ), (∀ y, φ y ∈ rangeConditionImage v hvImpl) →
      ∀ x, zMod_13 ρ g φ x ∈ rangeConditionImage v hvImpl :=
    fun g φ hφ x => sum_mem fun y _ => mul_mem (prod_mem fun i _ => hE g _ _) (hφ y)
  set e : (Fin 3 → ZMod p) → ℂ := zMod_42 (p := p) n κ with he
  set V : Finset (Fin 3 → ZMod p) := (piFinsetIcc_4 n).image fun w i => (w i : ZMod p)
  have hSubmoduleEqBy_4 : ∀ x, e x ∈ rangeConditionImage v hvImpl := fun x => by
    rw [he, zModIdentity_275 hQParam hκ x]
    exact sum_mem fun w _ => by split_ifs; exacts [intCast_mem _ _, zero_mem _]
  have hReduce : ∀ x ∉ V, e x = 0 := fun x hx => by
    rw [he, zModIdentity_275 hQParam hκ x]
    exact Finset.sum_eq_zero fun w hw =>
      ite_eq_right_iff.2 fun hwx => absurd (Finset.mem_image.2 ⟨w, hw, hwx⟩) hx
  have hReduce_2 : ∀ x ∈ V, ∃ a : L, (a : ℂ) = e x ∧ v a = 1 := fun x hx => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx
    rw [he, zModIdentity_275 hQParam hκ, Finset.sum_eq_single w]
    · refine ⟨(κ w : L), by simp, ?_⟩
      rcases addIffZMODEq hκ hw with h1 | h1 <;> simp [h1]
    · intro w' hw' hNeInProof
      exact ite_eq_right_iff.2 fun hc => absurd (wIdentity_23 (by omega) hw' hw hc) hNeInProof
    · intro hw'
      exact absurd hw hw'
  have hCardEqCardImageLe : V.card ≤ 36 := Finset.card_image_le.trans (cardBound_114 hn).1
  have hVneImpl : V.Nonempty := (Finset.card_pos.1 (cardBound_114 hn).2).image _
  set ν : ZMod p := 2 * n
  have hMem_45 : ∀ y ∈ V, y ⬝ᵥ y = ν := fun y hy => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy
    have h1 := congrArg (Int.cast : ℤ → ZMod p) (addIff_14.1 hw).2.1
    push_cast at h1
    simp only [dotProduct, Fin.sum_univ_three]
    exact h1
  have hν : ν ≠ 0 := by
    have h1 := primesEquivNeZero (p := p) (m := 2 * n) (by omega) (by omega)
    push_cast at h1
    exact h1
  set ψ := addCharZMod v hvImpl hζ with hDerivativeEqPow
  have hψ : ψ ≠ 1 := by
    intro h1
    have hallImpl : ∀ t, reduce v hvImpl (zModStdAddChar_4 t) = 1 := fun t => by
      rw [← reduceIdentity_11 v hvImpl hζ, ← hDerivativeEqPow, h1, AddChar.one_apply]
    have hsum := congrArg (reduce v hvImpl) (zModEqZero_10 zMod_269)
    rw [reduceIdentity_7 v hvImpl _ _ fun t _ => hWC t, reduceEqZero] at hsum
    simp only [hallImpl, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one] at hsum
    have hp0 := reduceNeZero_2 v hvImpl (hpvImpl (p : L) (by simp))
    rw [show (((p : L)) : ℂ) = (p : ℂ) by simp, reduceEqM] at hp0
    exact hp0 hsum
  set s' := R.filter fun g => g 1 0 ≠ 0 with hsdef
  set Z := ((R.filter fun g => g 1 0 = 0) ×ˢ V).image fun q => (q.1 0 0)⁻¹ • q.2
  have hZImpl : Z.card ≤ 200 := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]
    have h4 := filterLeMul (by omega) htrImpl hdetImpl h10Impl hR.1
    nlinarith
  have hByIdentity_320 : s'.Nonempty := by
    obtain ⟨g, hg, hg10⟩ := valueNeZero_196 (by omega) htrImpl h10Impl
    rcases hR.2.1 g hg with hMulBound_24 | hMulBound_24
    · exact ⟨g, Finset.mem_filter.2 ⟨hMulBound_24, hg10⟩⟩
    · refine ⟨-g, Finset.mem_filter.2 ⟨hMulBound_24, ?_⟩⟩
      simpa [Matrix.SpecialLinearGroup.coe_neg] using hg10
  have hReduce_3 : ∀ g ∈ s', g 1 0 ≠ 0 ∧ -g ∉ s' := fun g hg => by
    rw [Finset.mem_filter] at hg
    exact ⟨hg.2, fun hng => hR.2.2 g hg.1 (Finset.mem_filter.1 hng).1⟩
  set c : SL(2, ZMod p) → (Fin 3 → ZMod p) → existsPresheafStalk v hvImpl :=
    fun g y => reduce v hvImpl (ρ g 0 0 ^ 3 * zModStdAddChar_4 (g 1 1 * ν / g 1 0) * e y)
  have hc : ∀ g ∈ s', ∀ y ∈ V, c g y ≠ 0 := fun g hg y hy => by
    have hg10 := (Finset.mem_filter.1 hg).2
    obtain ⟨a₁, ha₁, hv₁⟩ : ∃ a : L, (a : ℂ) = ρ g 0 0 ∧ v a = 1 := by
      obtain ⟨a, ha, -, h1⟩ := hstartInProof p ρ L v (by omega) hρ hvImpl hζ hpvImpl g 0 0
      exact ⟨a, ha, h1 (valueNeZero_568 hρ hg10)⟩
    obtain ⟨a₂, ha₂, hv₂⟩ := existsSubtypeSubmonoidClass v hζ (g 1 1 * ν / g 1 0)
    obtain ⟨a₃, ha₃, hOneBound_7⟩ := hReduce_2 y hy
    have hmul : ((a₁ ^ 3 * a₂ * a₃ : L) : ℂ) = ρ g 0 0 ^ 3 * zModStdAddChar_4 (g 1 1 * ν / g 1 0) * e y := by
      simp [ha₁, ha₂, ha₃]
    have hvm : v (a₁ ^ 3 * a₂ * a₃) = 1 := by
      rw [map_mul, map_mul, map_pow, hv₁, hv₂, hOneBound_7]
      norm_num
    have := reduceNeZero_2 v hvImpl hvm
    rwa [hmul] at this
  obtain ⟨x, hxZImpl, hx⟩ := isWeightedHomogeneous_34 p (existsPresheafStalk v hvImpl) ψ J s' V Z ν c hψ reduceInProof_7 htrImpl hdetImpl h10Impl
    ((Finset.filter_subset _ _).trans hR.1) hByIdentity_320 hReduce_3 hVneImpl hCardEqCardImageLe hν hMem_45 hZImpl hc
  set u := zMod_133 ρ R e with hudef
  have hSpaceMemSubmodule : ∀ y, u y ∈ rangeConditionImage v hvImpl := fun y => by
    rw [hudef, zMod_133, Finset.sum_apply]
    exact sum_mem fun g _ => toIntegerInProof g e hSubmoduleEqBy_4 y
  have tendstoAtTop_26 : reduce v hvImpl (u x) ≠ 0 := by
    have hsplit : u x = ∑ g ∈ s', zMod_13 ρ g e x := by
      rw [hudef, zMod_133, Finset.sum_apply, hsdef, Finset.sum_filter_of_ne]
      intro g hg hNeInProof hg10
      apply hNeInProof
      refine zModEqZero_9 hρ hg10 e x (hReduce _ fun hmem => hxZImpl ?_)
      have hDetIdentity_11 : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
        have h1 := g.2
        rwa [Matrix.det_fin_two] at h1
      have h00Impl : g 0 0 ≠ 0 := by
        intro h0
        rw [h0, hg10] at hDetIdentity_11
        simp at hDetIdentity_11
      refine Finset.mem_image.2 ⟨(g, fun i => g 0 0 * x i),
        Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hg, hg10⟩, hmem⟩, ?_⟩
      funext i
      simp [← mul_assoc, inv_mul_cancel₀ h00Impl]
    have hA : ∀ g y, ρ g 0 0 ^ 3 * zModStdAddChar_4 (g 1 1 * ν / g 1 0) * e y ∈ rangeConditionImage v hvImpl :=
      fun g y => mul_mem (mul_mem (pow_mem (hE g 0 0) 3) (hWC _)) (hSubmoduleEqBy_4 y)
    rw [hsplit, Finset.sum_congr rfl fun g hg =>
      zModEqSum hρ (Finset.mem_filter.1 hg).2 V ν e hReduce hMem_45 x,
      reduceIdentity_7 v hvImpl _ _ fun g _ => sum_mem fun y _ => mul_mem (hA g y) (hWC _)]
    convert hx using 1
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [reduceIdentity_7 v hvImpl _ _ fun y _ => mul_mem (hA g y) (hWC _)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [reduceIdentity v hvImpl (hA g y) (hWC _)]
    rfl
  have hZModIdentity_64 : ∀ y, zMod_13 ρ h u y ∈ rangeConditionImage v hvImpl := toIntegerInProof h u hSpaceMemSubmodule
  refine ⟨fun y => ?_, ?_⟩
  · obtain ⟨a, ha, h1⟩ := (algHomMemFieldRangeMem v hvImpl).1 (hZModIdentity_64 y)
    exact ⟨a, h1, ha⟩
  · by_contra hno
    push Not at hno
    have hzeroImpl : ∀ y, reduce v hvImpl (zMod_13 ρ h u y) = 0 := fun y => by
      by_contra hy
      obtain ⟨a, ha, h1⟩ := existsLeAntisymmNotLt v hvImpl (hZModIdentity_64 y) hy
      exact hno y a ha h1
    have hback : u x = zMod_13 ρ h⁻¹ (zMod_13 ρ h u) x := by
      rw [← zModMapMul, inv_mul_cancel, zModIdentity_28]
    apply tendstoAtTop_26
    rw [hback]
    show reduce v hvImpl (∑ y, (∏ i, ρ h⁻¹ (x i) (y i)) * zMod_13 ρ h u y) = 0
    rw [reduceIdentity_7 v hvImpl _ _ fun y _ => mul_mem (prod_mem fun i _ => hE _ _ _) (hZModIdentity_64 y)]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [reduceIdentity v hvImpl (prod_mem fun i _ => hE _ _ _) (hZModIdentity_64 y), hzeroImpl y, mul_zero]

end Arithmetic.Variants.ModularFormHeights
