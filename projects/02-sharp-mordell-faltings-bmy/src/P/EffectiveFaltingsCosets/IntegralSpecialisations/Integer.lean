module
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.Point

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.UnivConditionCondition
open Arithmetic.V MvPolynomial

variable {K F : Type} [Field K] [Field F] (z : PointImpl K F)

theorem pointEq {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := dif_pos hx

theorem valuationEqOne : z.val 1 = 1 := by
  rw [pointEq z (one_mem _)]
  exact map_one z.φ

theorem valueEqZero_2 : z.val 0 = 0 := by
  rw [pointEq z (zero_mem _)]
  exact map_zero z.φ

theorem addNePadicValRat {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y := by
  rw [pointEq z hx, pointEq z hy, pointEq z (add_mem hx hy), ← map_add]
  rfl

theorem algebraMapInProof_2 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [pointEq z hx, pointEq z hy, pointEq z (mul_mem hx hy), ← map_mul]
  rfl

theorem algebraMapEqSum {α : Type} (s : Finset α) (f : α → K) (hf : ∀ a ∈ s, f a ∈ z.A) :
    (∑ a ∈ s, f a) ∈ z.A ∧ z.val (∑ a ∈ s, f a) = ∑ a ∈ s, z.val (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨zero_mem _, by simpa using valueEqZero_2 z⟩
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    obtain ⟨h2, h3⟩ := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨add_mem h1 h2, by rw [addNePadicValRat z h1 h2, h3]⟩

theorem prodIdentity_4 {α : Type} (s : Finset α) (f : α → K) (hf : ∀ a ∈ s, f a ∈ z.A) :
    (∏ a ∈ s, f a) ∈ z.A ∧ z.val (∏ a ∈ s, f a) = ∏ a ∈ s, z.val (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨one_mem _, by simpa using valuationEqOne z⟩
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    obtain ⟨h2, h3⟩ := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact ⟨mul_mem h1 h2, by rw [algebraMapInProof_2 z h1 h2, h3]⟩

theorem valuationNeZero {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) : z.val x ≠ 0 := fun h =>
  one_ne_zero (by rw [← valuationEqOne z, ← mul_inv_cancel₀ h0, algebraMapInProof_2 z hx hx', h, zero_mul] : (1 : F) = 0)

theorem mvPolynomialIdentity_17 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) (hxy : x / y ∈ z.A) (hy0 : z.val y ≠ 0) :
    z.val (x / y) = z.val x / z.val y := by
  have hSubtypeDistinct_2 : y ≠ 0 := fun h => hy0 (by rw [h, valueEqZero_2])
  rw [eq_div_iff hy0, ← algebraMapInProof_2 z hxy hy, div_mul_cancel₀ _ hSubtypeDistinct_2]

variable {k : Type} [Field k] [Algebra k K]

def integerInProof_4 (hk : ∀ c : k, algebraMap k K c ∈ z.A) : k →+* F :=
  z.φ.comp ((algebraMap k K).codRestrict z.A hk)

theorem integerEqAlgebraMap (hk : ∀ c : k, algebraMap k K c ∈ z.A) (c : k) :
    integerInProof_4 z hk c = z.val (algebraMap k K c) := (pointEq z (hk c)).symm

theorem mvPolynomialIdentity_3 (hk : ∀ c : k, algebraMap k K c ∈ z.A) {σ : Type} (w : σ → K) (hw : ∀ l, w l ∈ z.A)
    (p : MvPolynomial σ k) :
    aeval w p ∈ z.A ∧ z.val (aeval w p) = eval₂ (integerInProof_4 z hk) (fun l => z.val (w l)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa [integerEqAlgebraMap] using hk a
  | add p q hp hq =>
    rw [map_add, eval₂_add]
    exact ⟨add_mem hp.1 hq.1, by rw [addNePadicValRat z hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p l hp =>
    rw [map_mul, eval₂_mul, aeval_X, eval₂_X]
    exact ⟨mul_mem hp.1 (hw l), by rw [algebraMapInProof_2 z hp.1 (hw l), hp.2]⟩

end Corollaries.LogCotangent.UnivConditionCondition
