import P.ArithmeticHyperbolicity.SpecializationHeights.ArithmeticCondition
import P.ArithmeticHyperbolicity.BirationalValuations.AevalIdentity
import P.ArithmeticHyperbolicity.BirationalValuations.Point

noncomputable section

open MvPolynomial Arithmetic.V Arithmetic.V.SchemeSetting NumberField Module Height

namespace Arithmetic.BombieriLang.HwxValNegTheory

open Arithmetic.BombieriLang.CiSupLeHasFiniteMulSupportTheory

section PlaceValuationSubringCondition

variable {K F E : Type} [Field K] [Field F] [Field E]

theorem valueEqZero_112 (z : PointImpl K F) : z.val 0 = 0 := by
  rw [pointEq z (zero_mem _)]
  exact map_zero z.φ

theorem val_neg' (z : PointImpl K F) {a : K} (ha : a ∈ z.A) : z.val (-a) = -z.val a := by
  rw [eq_neg_iff_add_eq_zero, ← addNePadicValRat z (neg_mem ha) ha, neg_add_cancel, valueEqZero_112]

def subringInProof_443 (π : PointImpl F E) (s : PointImpl K F) : Subring K where
  carrier := {a | a ∈ s.A ∧ s.val a ∈ π.A}
  mul_mem' {a b} ha hb := ⟨mul_mem ha.1 hb.1, by rw [algebraMapInProof_2 s ha.1 hb.1]; exact mul_mem ha.2 hb.2⟩
  one_mem' := ⟨one_mem _, by rw [valuationEqOne]; exact one_mem _⟩
  add_mem' {a b} ha hb := ⟨add_mem ha.1 hb.1, by rw [addNePadicValRat s ha.1 hb.1]; exact add_mem ha.2 hb.2⟩
  zero_mem' := ⟨zero_mem _, by rw [valueEqZero_112]; exact zero_mem _⟩
  neg_mem' {a} ha := ⟨neg_mem ha.1, by rw [val_neg' s ha.1]; exact neg_mem ha.2⟩

def comp (π : PointImpl F E) (s : PointImpl K F) : PointImpl K E where
  A := subringInProof_443 π s
  φ := { toFun := fun a => π.val (s.val a)
         map_one' := by simp only [OneMemClass.coe_one, valuationEqOne]
         map_mul' := fun a b => by
           simp only [MulMemClass.coe_mul]
           rw [algebraMapInProof_2 s a.2.1 b.2.1, algebraMapInProof_2 π a.2.2 b.2.2]
         map_zero' := by simp only [ZeroMemClass.coe_zero, valueEqZero_112]
         map_add' := fun a b => by
           simp only [AddMemClass.coe_add]
           rw [addNePadicValRat s a.2.1 b.2.1, addNePadicValRat π a.2.2 b.2.2] }


theorem valueEqZero_991 (z : PointImpl K F) {a : K} (ha : a ∉ z.A) : z.val a = 0 := by
  simp [PointImpl.val, ha]

theorem nIdentity_61 (z : PointImpl K F) (n : ℤ) : z.val (n : K) = n := by
  rw [pointEq z (intCast_mem _ n)]
  exact map_intCast z.φ n

theorem iffIff_2 {π : PointImpl F E} {s : PointImpl K F} {a : K} : a ∈ (comp π s).A ↔ a ∈ s.A ∧ s.val a ∈ π.A := Iff.rfl

theorem pointEqIffIffEq (π : PointImpl F E) (s : PointImpl K F) (a : K) : (comp π s).val a = π.val (s.val a) := by
  by_cases ha : a ∈ s.A
  · by_cases hb : s.val a ∈ π.A
    · rw [pointEq (comp π s) (iffIff_2.2 ⟨ha, hb⟩)]
      rfl
    · rw [valueEqZero_991 (comp π s) (fun h => hb (iffIff_2.1 h).2), valueEqZero_991 π hb]
  · rw [valueEqZero_991 (comp π s) (fun h => ha (iffIff_2.1 h).1), valueEqZero_991 s ha, valueEqZero_112]

theorem aMembership_22 {π : PointImpl F E} (hπ : ArithmeticCondition_4 π) {s : PointImpl K F} {a : K} (ha : a ∈ s.A) (ha' : a⁻¹ ∈ s.A) :
    a ∈ (comp π s).A ∨ (a⁻¹ ∈ (comp π s).A ∧ (comp π s).val a⁻¹ = 0) := by
  rcases hπ (s.val a) with h | ⟨h1, h2⟩
  · exact Or.inl (iffIff_2.2 ⟨ha, h⟩)
  · right
    have hvImpl : s.val a⁻¹ = (s.val a)⁻¹ := eqOrNeInvZeroEq s ha ha'
    exact ⟨iffIff_2.2 ⟨ha', hvImpl ▸ h1⟩, by rw [pointEqIffIffEq, hvImpl, h2]⟩

theorem algebraMapMapRatCastMem [CharZero E] {k : Type} [Field k] [Algebra k K] [Algebra k F] {π : PointImpl F E}
    (hπ : ArithmeticCondition_4 π) {s : PointImpl K F} (hk : ∀ a : k, s.val (algebraMap k K a) = algebraMap k F a) (q : ℚ) :
    (q : K) ∈ (comp π s).A := by
  have hq : (q : K) = algebraMap k K (q : k) := (map_ratCast (algebraMap k K) q).symm
  have hmem : (q : K) ∈ s.A := hq ▸ algebraMapMemSubring_3 s hk (q : k)
  refine iffIff_2.2 ⟨hmem, ?_⟩
  rw [hq, hk, map_ratCast]
  rcases hπ ((q.den : ℕ) : F)⁻¹ with h | ⟨h1, h2⟩
  · rw [Rat.cast_def, div_eq_mul_inv]
    exact mul_mem (intCast_mem _ _) h
  · exfalso
    rw [inv_inv] at h1 h2
    rw [show (((q.den : ℕ) : F)) = ((q.den : ℤ) : F) by push_cast; rfl] at h2
    have := nIdentity_61 π (q.den : ℤ)
    rw [h2] at this
    exact (Nat.cast_ne_zero.2 q.den_nz) (by exact_mod_cast this.symm)

theorem aevalIdentity_209 {k : Type} [Field k] [Algebra k K] [Algebra k F] {M : ℕ} (s : PointImpl K F)
    (hk : ∀ a : k, s.val (algebraMap k K a) = algebraMap k F a) (x : Fin (M + 1) → K) (y : Fin (M + 1) → F)
    (hx : ∀ i, x i ∈ s.A ∧ y i = y 0 * s.val (x i)) {Q : MvPolynomial (Fin (M + 1)) k} {n : ℕ}
    (hQ : Q.IsHomogeneous n) : aeval x Q ∈ s.A ∧ aeval y Q = y 0 ^ n * s.val (aeval x Q) := by
  obtain ⟨hmem, hvalImpl⟩ := aevalIdentity_93 s hk x (fun i => (hx i).1) Q
  refine ⟨hmem, ?_⟩
  have hy : y = fun i => y 0 * s.val (x i) := funext fun i => (hx i).2
  rw [hvalImpl]
  conv_lhs => rw [hy]
  exact FractionsHomogeneousTheory.aevalEqAlgebraMap_3 hQ _ _

end PlaceValuationSubringCondition

end Arithmetic.BombieriLang.HwxValNegTheory
