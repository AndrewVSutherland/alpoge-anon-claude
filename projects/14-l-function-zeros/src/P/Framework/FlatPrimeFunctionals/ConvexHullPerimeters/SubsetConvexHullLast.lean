module

public import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.AlgebraMapIdentity
public import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.ExistsFlat

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ArbitraryCatTheory
open Flat (Vleft)
variable {E : Finset ℝ}

structure CoeffCondition (E : Finset ℝ) (n : ℕ) (e : Fin (n + 1) → ℝ) : Prop where
  mono : StrictMono e
  zero : e 0 = 0
  image : (univ.image fun α : Fin n => e α.succ) = E

theorem strictMonoEqUniv (hE : ∀ a ∈ E, 0 < a) : ∃ n e, CoeffCondition E n e :=
  ⟨E.card, Fin.cons 0 (E.orderEmbOfFin rfl),
    Fin.strictMono_cons.2
      ⟨fun j => hE _ (E.orderEmbOfFin_mem rfl j), (E.orderEmbOfFin rfl).strictMono⟩,
    Fin.cons_zero _ _, by simpa using E.image_orderEmbOfFin_univ rfl⟩

namespace CoeffCondition
variable {n : ℕ} {e : Fin (n + 1) → ℝ} (h : CoeffCondition E n e)
include h

theorem submatrixIdentity_5 {a : ℝ} (ha : a ∈ E) : ∃ α : Fin n, e α.succ = a := by
  rw [← h.image] at ha
  simpa using ha

theorem valueNonneg_3 (k : Fin (n + 1)) : 0 ≤ e k :=
  h.zero.symm.trans_le (h.mono.monotone (Fin.zero_le _))

theorem aIdentity (a : ℝ) (ha : a ∈ E) : 0 < a := by
  obtain ⟨α, rfl⟩ := h.submatrixIdentity_5 ha
  exact h.zero.symm.trans_lt (h.mono (Fin.succ_pos α))

theorem aLeLast (a : ℝ) (ha : a ∈ E) : a ≤ e (Fin.last n) := by
  obtain ⟨α, rfl⟩ := h.submatrixIdentity_5 ha
  exact h.mono.monotone (Fin.le_last _)

theorem inlSuccMem (k : Fin (n + 1)) : e k = 0 ∨ e k ∈ E := by
  refine Fin.cases (.inl h.zero) (fun α => .inr ?_) k
  exact h.image ▸ mem_image_of_mem _ (mem_univ α)

theorem rangeIdentity_28 : ∑ α : Fin n, (e α.succ - e α.castSucc) = e (Fin.last n) := by
  rw [sum_sub_distrib]
  linarith [Fin.sum_univ_succ e, Fin.sum_univ_castSucc e, h.zero]

theorem abel (l : Fin (n + 2) → ℝ) (hl : l (Fin.last _) = 0) :
    ∑ k : Fin (n + 1), e k * (l k.castSucc - l k.succ) =
      ∑ α : Fin n, (e α.succ - e α.castSucc) * l α.succ.castSucc := by
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [h.zero, zero_mul, zero_add, Fin.succ_last, hl, mul_zero, add_zero, Fin.succ_castSucc]

end CoeffCondition

open Classical in
def rootIff_4 (E : Finset ℝ) (y : ℝ) : Finset (MoveCarrier E) :=
  {p | ∀ a, p = .inr a → (a : ℝ) ≤ y}

theorem inlMemRootIff {y : ℝ} (b : Bool) : .inl b ∈ rootIff_4 E y := by
  simp [rootIff_4]

theorem inrIff_6 {y : ℝ} {a : E} : .inr a ∈ rootIff_4 E y ↔ (a : ℝ) ≤ y := by
  simp only [rootIff_4, mem_filter, mem_univ, true_and, Sum.inr.injEq]
  exact ⟨fun h => h a rfl, fun h b hb => hb ▸ h⟩

theorem topIdentityEqRootIff (hE : ∀ a ∈ E, 0 < a) : topIdentity E = rootIff_4 E 0 := by
  ext ((_ | _) | a) <;> simp [topIdentity, inlMemRootIff, inrIff_6, hE]

theorem univEqRootIff {y : ℝ} (hy : ∀ a ∈ E, a ≤ y) : univ = rootIff_4 E y := by
  ext ((_ | _) | a) <;> simp [inlMemRootIff, inrIff_6, hy]

theorem valueNonneg_31 (j : ℕ) : 0 ≤ derivMemW j := Real.sqrt_nonneg _

private theorem segmentMembership {a y : ℝ} (ha : 0 < a) (hy : a ≤ y) (w : ℝ) :
    (!₂[a * w, 0] : EuclideanPlane) ∈ segment ℝ 0 !₂[y * w, 0] := by
  have hy0 : 0 < y := ha.trans_le hy
  refine ⟨1 - a / y, a / y, by rwa [sub_nonneg, div_le_one hy0], (div_pos ha hy0).le,
    by ring, ?_⟩
  ext i
  fin_cases i <;> simp
  field_simp

private theorem distIdentity_35 (a b c d : ℝ) :
    dist (!₂[a, b] : EuclideanPlane) !₂[c, d] = √((a - c) ^ 2 + (b - d) ^ 2) := by
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

private theorem finCasesEq_13 : (0 : EuclideanPlane) = !₂[0, 0] := by
  ext i
  fin_cases i <;> simp

variable (hE : ∀ a ∈ E, 0 < a) (j : ℕ) {L y : ℝ}
include hE

theorem vleftEqPow_3 (hL : 0 ≤ L) (hy : y = 0 ∨ y ∈ E) :
    Vleft (fun v : rootIff_4 E y => inlInr_8 E j L v) =
      (L + y * derivMemW j + √(L ^ 2 + (y * derivMemW j) ^ 2)) / 2 := by
  have hw : 0 ≤ y * derivMemW j := mul_nonneg (hy.elim (·.ge) fun h => (hE y h).le) (valueNonneg_31 j)
  trans Vleft ![(0 : EuclideanPlane), !₂[0, L], !₂[y * derivMemW j, 0]]
  · apply le_antisymm <;> apply vleftBound
    · rintro ⟨(_ | _) | a, hvImpl⟩
      · exact subset_convexHull ℝ _ ⟨0, rfl⟩
      · exact subset_convexHull ℝ _ ⟨1, rfl⟩
      · refine segment_subset_convexHull ?_ ?_ (segmentMembership (hE _ a.2) (inrIff_6.1 hvImpl) _)
        exacts [⟨0, rfl⟩, ⟨2, rfl⟩]
    · intro v
      fin_cases v
      · exact subset_convexHull ℝ _ ⟨⟨.inl false, inlMemRootIff _⟩, rfl⟩
      · exact subset_convexHull ℝ _ ⟨⟨.inl true, inlMemRootIff _⟩, rfl⟩
      · rcases hy with rfl | hy
        · refine subset_convexHull ℝ _ ⟨⟨.inl false, inlMemRootIff _⟩, ?_⟩
          simp [inlInr_8, finCasesEq_13]
        · exact subset_convexHull ℝ _ ⟨⟨.inr ⟨y, hy⟩, inrIff_6.2 le_rfl⟩, rfl⟩
  rw [vleftEqDist_2, finCasesEq_13]
  simp [distIdentity_35, Real.sqrt_sq hL, Real.sqrt_sq hw, abs_of_nonneg hL, abs_of_nonneg hw, add_comm,
    add_left_comm, add_assoc]

theorem vleftLeMul (hy0 : 0 ≤ y) (hy : ∀ a ∈ E, a ≤ y) :
    Vleft (fun v : algebraMapIdentity E => inlInr_8 E j L v) ≤ y * derivMemW j := by
  refine (vleftBound _ ![(0 : EuclideanPlane), !₂[y * derivMemW j, 0]] ?_).trans_eq ?_
  · rintro ⟨(_ | _) | a, hvImpl⟩
    · exact subset_convexHull ℝ _ ⟨0, rfl⟩
    · simp [algebraMapIdentity] at hvImpl
    · refine segment_subset_convexHull ?_ ?_ (segmentMembership (hE _ a.2) (hy _ a.2) _)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  rw [vleftEqDist, finCasesEq_13]
  simp [distIdentity_35, Real.sqrt_sq (mul_nonneg hy0 (valueNonneg_31 j))]

omit hE

def InlVleftCondition (φ : GNonnegMonoGNonnegData (MoveCarrier E)) (j : ℕ) (L : ℝ) : Prop :=
  ∀ S : Finset (MoveCarrier E), .inl false ∈ S → φ.g S = Vleft fun v : S => inlInr_8 E j L v

namespace InlVleftCondition
variable {j} {φ : GNonnegMonoGNonnegData (MoveCarrier E)} (h : InlVleftCondition φ j L) {n : ℕ} {e : Fin (n + 1) → ℝ}
  (he : CoeffCondition E n e) (hL : 0 < L)
include h he hL

theorem addLeRootIff (k : Fin (n + 1)) : L + e k * derivMemW j / 2 ≤ φ.g (rootIff_4 E (e k)) ∧
    φ.g (rootIff_4 E (e k)) ≤ L + e k * derivMemW j / 2 + (e (Fin.last n) * derivMemW j) ^ 2 / (4 * L) := by
  rw [h _ (inlMemRootIff _), vleftEqPow_3 he.aIdentity j hL.le (he.inlSuccMem k)]
  have h1 : L ≤ √(L ^ 2 + (e k * derivMemW j) ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have h2 := (powBoundInProof_105 (x := e k * derivMemW j) hL).2
  have h3 : (e k * derivMemW j) ^ 2 / (2 * L) / 2 ≤ (e (Fin.last n) * derivMemW j) ^ 2 / (4 * L) := by
    rw [div_div, show 2 * L * 2 = 4 * L by ring]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (he.valueNonneg_3 k) (valueNonneg_31 j))
      (mul_le_mul_of_nonneg_right (he.mono.monotone (Fin.le_last k)) (valueNonneg_31 j)) 2) (by linarith)
  constructor <;> linarith

theorem topIdentityEqRootIff : φ.g (topIdentity E) = L := by
  rw [ArbitraryCatTheory.topIdentityEqRootIff he.aIdentity, h _ (inlMemRootIff _), vleftEqPow_3 he.aIdentity j hL.le (.inl rfl),
    zero_mul, zero_pow two_ne_zero, add_zero, add_zero, Real.sqrt_sq hL.le]
  ring

theorem univLeLast : φ.g univ ≤ L + e (Fin.last n) * derivMemW j := by
  have hX := mul_nonneg (he.valueNonneg_3 (Fin.last n)) (valueNonneg_31 j)
  rw [ArbitraryCatTheory.univEqRootIff he.aLeLast, h _ (inlMemRootIff _),
    vleftEqPow_3 he.aIdentity j hL.le (he.inlSuccMem _)]
  have : √(L ^ 2 + (e (Fin.last n) * derivMemW j) ^ 2) ≤ L + e (Fin.last n) * derivMemW j :=
    Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  linarith

omit hL in
theorem lastBound : φ.g (algebraMapIdentity E) ≤ e (Fin.last n) * derivMemW j := by
  rw [h _ inlMembership_2]
  exact vleftLeMul he.aIdentity j (he.valueNonneg_3 _) he.aLeLast

end InlVleftCondition
end ArithmeticProofFramework.FlatRealization.ArbitraryCatTheory
