module
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.MatrixIdentity
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.OnePointSumComp

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
namespace SubVecMulTheory
open RadialMetricAction IsCompleteCAT0 BinaryForms SubmoduleSystem.Sub FiniteMassSubmoduleSystem
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

abbrev IsAlgClosedCharZeroCondition : Type := Option (OnePoint (ZMod p) × ZMod p)
abbrev PointImpl : Type := OnePoint (ZMod p) ⊕ ZMod p × ZMod p

variable {p}
def onePointZMod_17 : PointImpl p → OnePoint (ZMod p) → IsAlgClosedCharZeroCondition p
  | .inl j, t => t.elim none fun a => some (j, a)
  | .inr x, t => t.elim (some (OnePoint.infty, x.2)) fun s => some (s, x.1 + s * x.2)

theorem injectiveInProof_150 (x : PointImpl p) : Function.Injective (onePointZMod_17 x) := by
  intro t t' h
  rcases x with j | ⟨a, b⟩ <;> induction t using OnePoint.rec <;> induction t' using OnePoint.rec <;>
    simp_all [onePointZMod_17]

private theorem sumEqOnePoint {β : Type} [AddCommMonoid β] (g : OnePoint (ZMod p) → β) :
    ∑ t, g t = g OnePoint.infty + ∑ a : ZMod p, g a := Fintype.sum_option g

theorem sumIdentity_388 (f : IsAlgClosedCharZeroCondition p → ℝ) : ∑ x, ∑ t, f (onePointZMod_17 x t) = (p + 1) * ∑ l, f l := by
  have shift : ∀ s b : ZMod p, ∑ a : ZMod p, f (some ((s : OnePoint (ZMod p)), a + s * b)) =
      ∑ c : ZMod p, f (some ((s : OnePoint (ZMod p)), c)) := fun s b =>
    Fintype.sum_equiv (Equiv.addRight (s * b)) _ _ fun _ => rfl
  have off : ∑ a : ZMod p, ∑ b : ZMod p, ∑ s : ZMod p, f (some ((s : OnePoint (ZMod p)), a + s * b)) =
      p * ∑ s : ZMod p, ∑ c : ZMod p, f (some ((s : OnePoint (ZMod p)), c)) := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun b _ => Finset.sum_comm]
    simp only [shift, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_option, sumEqOnePoint, onePointZMod_17,
    OnePoint.elim_infty, OnePoint.elim_some]
  simp only [Finset.sum_add_distrib, off, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  ring

variable (K) in
def matrixInProof_531 (l : IsAlgClosedCharZeroCondition p) : Matrix (Fin 3) (Fin 3) K := l.elim 1 fun x => matrixInProof_165 p x.1 x.2

theorem matrixNeZero_51 (l : IsAlgClosedCharZeroCondition p) : (matrixInProof_531 K l).det ≠ 0 := by
  rcases l with _ | ⟨j, a⟩
  · simp [matrixInProof_531]
  · induction j using OnePoint.rec <;> simp [matrixInProof_531, matrixInProof_165, Matrix.det_fin_three]

variable (K) in
def fieldIdentity : PointImpl p → Matrix (Fin 3) (Fin 3) K
  | .inl j => j.elim !![0, -1, 0; 0, 0, 1; 1, 0, 0] fun s => !![0, -1, 0; 1, 0, -algebraMap _ K s; 0, 0, 1]
  | .inr x => !![0, 0, 1; 1, 0, -algebraMap _ K x.1; 0, -1, -algebraMap _ K x.2]

theorem detIdentity_21 (x : PointImpl p) : (fieldIdentity K x).det ≠ 0 := by
  rcases x with j | ⟨a, b⟩ <;> [induction j using OnePoint.rec; skip] <;> simp [fieldIdentity, Matrix.det_fin_three]

theorem matrixEqMul_56 (x : PointImpl p) (t : OnePoint (ZMod p)) : ∃ c : K, Matrix.vecMul (matrixInProof_531 K (onePointZMod_17 x t) 0) (fieldIdentity K x) =
    ![c * toZeroMatrix (onePointEmbedding p t) 0 0, c * toZeroMatrix (onePointEmbedding p t) 0 1, 0] := by
  rcases x with j | ⟨a, b⟩ <;> [induction j using OnePoint.rec <;> induction t using OnePoint.rec;
      induction t using OnePoint.rec] <;>
    first
    | (refine ⟨-1, ?_⟩; ext i; fin_cases i <;> simp [onePointZMod_17, matrixInProof_531, matrixInProof_165, fieldIdentity, toZeroMatrix, onePointEmbedding, Matrix.vecMul,
        dotProduct, Fin.sum_univ_three]; done)
    | (refine ⟨1, ?_⟩; ext i; fin_cases i <;> simp [onePointZMod_17, matrixInProof_531, matrixInProof_165, fieldIdentity, toZeroMatrix, onePointEmbedding, Matrix.vecMul,
        dotProduct, Fin.sum_univ_three])

theorem matrixIdentity_800 {H H' : Matrix (Fin 3) (Fin 3) K} (h : ∃ i j, H i 2 * H' j 2 ≠ H j 2 * H' i 2) :
    ∃ l, Matrix.vecMul l H 2 = 1 ∧ Matrix.vecMul l H' 2 = 0 := by
  obtain ⟨i, j, hij⟩ := h
  set D := H i 2 * H' j 2 - H j 2 * H' i 2
  have hD : D ≠ 0 := sub_ne_zero.2 hij
  have ev : ∀ G : Matrix (Fin 3) (Fin 3) K,
      Matrix.vecMul (fun k => ((if k = i then H' j 2 else 0) - (if k = j then H' i 2 else 0)) / D) G 2 =
        (G i 2 * H' j 2 - G j 2 * H' i 2) / D := fun G => by
    simp only [Matrix.vecMul, dotProduct, div_mul_eq_mul_div, sub_mul, ite_mul, zero_mul, ← Finset.sum_div,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  refine ⟨_, (ev H).trans (div_self hD), (ev H').trans ?_⟩
  rw [mul_comm (H' i 2), sub_self, zero_div]

theorem matrixIdentity_581 (x y : PointImpl p) (h : x ≠ y) :
    ∃ l, Matrix.vecMul l (fieldIdentity K x) 2 = 1 ∧ Matrix.vecMul l (fieldIdentity K y) 2 = 0 := by
  apply matrixIdentity_800
  have inj := (algebraMap (ZMod p) K).injective
  rcases x with j | ⟨a, b⟩ <;> rcases y with j' | ⟨a', b'⟩
  · induction j using OnePoint.rec <;> induction j' using OnePoint.rec
    · exact absurd rfl h
    iterate 2 exact ⟨1, 2, by simp [fieldIdentity]⟩
    rename_i s' s
    have hs : s ≠ s' := fun e => h (by rw [e])
    exact ⟨1, 2, by simp [fieldIdentity, inj.eq_iff, hs.symm]⟩
  · induction j using OnePoint.rec
    exacts [⟨0, 1, by simp [fieldIdentity]⟩, ⟨0, 2, by simp [fieldIdentity]⟩]
  · induction j' using OnePoint.rec
    exacts [⟨0, 1, by simp [fieldIdentity]⟩, ⟨0, 2, by simp [fieldIdentity]⟩]
  · by_cases ha : a = a'
    · subst ha
      have hb : b ≠ b' := fun e => h (by rw [e])
      exact ⟨0, 2, by simp [fieldIdentity, inj.eq_iff, hb.symm]⟩
    · exact ⟨0, 1, by simp [fieldIdentity, inj.eq_iff, Ne.symm ha]⟩

theorem finitePlaceLeInfinitePlace [Infinite K] {z : IsAlgClosedCharZeroCondition p → M.F} {R : ℕ} (hz : ∀ l, IsIntegerStepWithin (z l) R) : ∀ᶠ n : ℕ in Filter.atTop,
    ((n + 2).choose 2 : ℕ) * M.mass - (n + 1) * ∑ l, onePoint_11 (z l) R - p * ∑ l, onePoint_10 (z l) R +
      ∑ x, onePoint_10 (onePointData (onePoint_7 p K) (onePoint_6 p fun t => z (onePointZMod_17 x t)) R OnePoint.infty) ((p + 1) * R) ≤
    rank (⨅ l, subInProof_63 (matrixInProof_531 K l) (z l) R n : M.Sub (ProjectiveVarietiesCondition n)) := by
  classical
  set q := 2 * ((p + 1) * R)
  filter_upwards [Filter.eventually_ge_atTop ((Fintype.card (PointImpl p) - 1) * (q * q) + q),
    Filter.eventually_ge_atTop (2 * R)] with n hn hn2
  obtain ⟨S, hS⟩ := matrixIdentity_353 (H := fieldIdentity K) (fun x => detIdentity_21 x) (fun x y h => matrixIdentity_581 x y h) q hn
  have loc := sumBound_66 (M := M) (fun l => subInProof_63 (matrixInProof_531 K l) (z l) R n) onePointZMod_17 injectiveInProof_150
    (fun x => matrixInProof_276 (fieldIdentity K x) q n) S hS (fun x t => subInProof_112 (toZeroMatrix (onePointEmbedding p t)) (z (onePointZMod_17 x t)) R q)
    fun x t => by
      obtain ⟨c, hc⟩ := matrixEqMul_56 (K := K) x t
      exact matrixLeSubmoduleIdentity (by rw [matrixEqOne_2]; exact one_ne_zero) hc _ R q n
  rw [Finset.sum_congr rfl fun x _ => matrixEqOnePoint (fun t => hz (onePointZMod_17 x t)) le_rfl,
    Finset.sum_sub_distrib, sumIdentity_388 fun l => onePoint_10 (z l) R] at loc
  have col : ∀ l, subInProof_50 (subInProof_63 (matrixInProof_531 K l) (z l) R n) = (n + 1) * onePoint_11 (z l) R - onePoint_10 (z l) R :=
    fun l => subEqAdd_2 (matrixNeZero_51 l) (hz l) (by omega)
  simp only [col, Finset.sum_sub_distrib, ← Finset.mul_sum] at loc
  unfold subInProof_50 at loc
  rw [rank_top_eq_card_mul_mass, cardEqAdd_3] at loc
  linarith

end SubVecMulTheory
end ArithmeticProofFramework.ResidueGeometry
