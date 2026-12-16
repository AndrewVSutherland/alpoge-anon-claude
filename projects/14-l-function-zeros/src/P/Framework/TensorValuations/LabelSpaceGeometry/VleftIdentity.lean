module

public import P.Framework.TensorValuations.LabelSpaceGeometry.FlatHG
public import P.Framework.TensorValuations.LabelSpaceGeometry.ConvexHullLeSum

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

namespace Flat
variable (F : Flat) {V V' : Type} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']

private theorem convexOnUniv_3 : ConvexOn ℝ Set.univ fun y : V → EuclideanPlane => F.g y := by
  convert (F.polynomialGt (equalityTensor (A := Bool) (univ : Finset V))).smul
    (inv_nonneg.2 (Real.log_nonneg one_le_two)) using 2 with y
  simp [TensorValuation.g, div_eq_inv_mul]

private theorem addIdentity_408 (y : V → EuclideanPlane) (c : EuclideanPlane) : F.g (fun v => y v + c) = F.g y :=
  congrArg (· / Real.log 2) (F.evalIdentity_10 (labelledTensor (equalityTensor (A := Bool) (univ : Finset V)) y) c)

private theorem addBound_276 {W Z : Type} [Fintype W] [DecidableEq W] [Fintype Z] [DecidableEq Z]
    [Nonempty Z] {y : V → EuclideanPlane} {y' : V' → EuclideanPlane} {w : W → EuclideanPlane} {z : Z → EuclideanPlane}
    (hw : Set.range w ⊆ Set.range y ∪ Set.range y')
    (hz : Set.range z ⊆ Set.range y ∩ Set.range y') : F.g w + F.g z ≤ F.g y + F.g y' := by
  classical
  let u := Sum.elim y y'
  let S := univ.filter fun a => u a ∈ Set.range y
  let T := univ.filter fun a => u a ∈ Set.range y'
  obtain ⟨i⟩ := ‹Nonempty Z›
  obtain ⟨⟨v, hvImpl⟩, hv'⟩ := hz (Set.mem_range_self i)
  refine le_trans (add_le_add (F.isEmptyOrNonemptyZeroDivLe ?_) (F.isEmptyOrNonemptyZeroDivLe ?_))
    ((F.addBound_141 u S T ⟨Sum.inl v, ?_⟩).trans (add_le_add (F.isEmptyOrNonemptyZeroDivLe ?_) (F.isEmptyOrNonemptyZeroDivLe ?_)))
  · rintro _ ⟨j, rfl⟩
    rcases hw (Set.mem_range_self j) with ⟨v, hvImpl⟩ | ⟨v, hvImpl⟩
    · exact ⟨⟨Sum.inl v, by simp [S, T, u]⟩, hvImpl⟩
    · exact ⟨⟨Sum.inr v, by simp [S, T, u]⟩, hvImpl⟩
  · rintro _ ⟨j, rfl⟩
    obtain ⟨⟨v, hvImpl⟩, hv'⟩ := hz (Set.mem_range_self j)
    refine ⟨⟨Sum.inl v, ?_⟩, hvImpl⟩
    simp only [S, T, u, mem_inter, mem_filter, mem_univ, true_and, Sum.elim_inl]
    exact ⟨Set.mem_range_self v, hvImpl ▸ hv'⟩
  · simp only [S, T, u, mem_inter, mem_filter, mem_univ, true_and, Sum.elim_inl]
    exact ⟨Set.mem_range_self v, hvImpl ▸ hv'⟩
  · rintro _ ⟨⟨a, ha⟩, rfl⟩
    exact (mem_filter.1 ha).2
  · rintro _ ⟨⟨a, ha⟩, rfl⟩
    exact (mem_filter.1 ha).2

theorem hconvConvexLe {y : V → EuclideanPlane} {y' : V' → EuclideanPlane} (h : Set.range y ⊆ convexHull ℝ (Set.range y')) :
    F.g y ≤ F.g y' := by
  refine (convexHull_min (s := Set.univ.pi fun _ : V => Set.range y') (fun x hx => ?_)
    ((F.convexOnUniv_3).convex_le (F.g y')) (mem_convexHull_pi fun v _ => h (Set.mem_range_self v))).2
  exact ⟨trivial, F.isEmptyOrNonemptyZeroDivLe (Set.range_subset_iff.2 fun v => hx v trivial)⟩

theorem addLeRange_3 (n : ℕ) (v : ℕ → EuclideanPlane) :
    2 * F.g (fun i : Fin (n + 1) => v i) ≤
      ∑ i ∈ range n, dist (v i) (v (i + 1)) + dist (v n) (v 0) := by
  induction n with
  | zero =>
    have h : F.g (fun i : Fin (0 + 1) => v i) ≤ F.d (v 0) (v 0) :=
      F.isEmptyOrNonemptyZeroDivLe (by rintro _ ⟨i, rfl⟩; exact ⟨0, by fin_cases i; rfl⟩)
    rw [F.valueEqZero_35] at h
    simp only [range_zero, sum_empty, dist_self, zero_add]
    linarith
  | succ n ih =>
    have h3 := F.mulLeAdd_17 (v 0) (v n) (v (n + 1))
    have hz : F.g ![v 0, v n] = dist (v 0) (v n) := F.d_eq_dist _ _
    rw [F.d_eq_dist, F.d_eq_dist, F.d_eq_dist] at h3
    have hs : F.g (fun i : Fin (n + 1 + 1) => v i) + F.g ![v 0, v n] ≤
        F.g (fun i : Fin (n + 1) => v i) + F.g ![v 0, v n, v (n + 1)] := by
      refine F.addBound_276 ?_ ?_
      · rintro _ ⟨i, rfl⟩
        cases i using Fin.lastCases with
        | last => exact Or.inr ⟨2, by simp⟩
        | cast j => exact Or.inl ⟨j, by simp⟩
      · rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact ⟨⟨0, by simp⟩, 0, by simp⟩
        · exact ⟨⟨Fin.last n, by simp⟩, 1, by simp⟩
    rw [sum_range_succ]
    linarith [dist_comm (v n) (v 0)]

private noncomputable def univInProof (y : V → EuclideanPlane) (s : EuclideanPlane) (n : ℕ) : ℝ :=
  F.g fun p : V × Fin (n + 1) => y p.1 + (p.2 : ℝ) • s

private theorem univBound_6 [Nonempty V] (y : V → EuclideanPlane) (s : EuclideanPlane) (n : ℕ) :
    F.univInProof y s (n + 2) + F.univInProof y s n ≤ 2 * F.univInProof y s (n + 1) := by
  have h : F.univInProof y s (n + 2) + F.g (fun p : V × Fin (n + 1) => y p.1 + (p.2 : ℝ) • s + s) ≤
      F.univInProof y s (n + 1) + F.g (fun p : V × Fin (n + 1 + 1) => y p.1 + (p.2 : ℝ) • s + s) := by
    refine F.addBound_276 (y := fun p : V × Fin (n + 1 + 1) => y p.1 + (p.2 : ℝ) • s)
      (w := fun p : V × Fin (n + 2 + 1) => y p.1 + (p.2 : ℝ) • s) ?_ ?_
    · rintro _ ⟨⟨v, j⟩, rfl⟩
      cases j using Fin.cases with
      | zero => exact Or.inl ⟨(v, 0), by simp⟩
      | succ k => exact Or.inr ⟨(v, k), by simp [add_smul, add_assoc]⟩
    · rintro _ ⟨⟨v, j⟩, rfl⟩
      exact ⟨⟨(v, j.succ), by simp [add_smul, add_assoc]⟩, (v, j.castSucc), by simp⟩
  have e1 : F.g (fun p : V × Fin (n + 1 + 1) => y p.1 + (p.2 : ℝ) • s + s) = F.univInProof y s (n + 1) :=
    F.addIdentity_408 _ s
  have e2 : F.g (fun p : V × Fin (n + 1) => y p.1 + (p.2 : ℝ) • s + s) = F.univInProof y s n :=
    F.addIdentity_408 _ s
  linarith

private theorem univBound_3 [Nonempty V] (y : V → EuclideanPlane) (s : EuclideanPlane) (n : ℕ) :
    F.univInProof y s n ≤ F.univInProof y s 0 + n * (F.univInProof y s 1 - F.univInProof y s 0) := by
  suffices h : F.univInProof y s (n + 1) - F.univInProof y s n ≤ F.univInProof y s 1 - F.univInProof y s 0 ∧
      F.univInProof y s n ≤ F.univInProof y s 0 + n * (F.univInProof y s 1 - F.univInProof y s 0) from h.2
  induction n with
  | zero => simp
  | succ n ih =>
    have h := F.univBound_6 y s n
    push_cast
    constructor <;> linarith [ih.1, ih.2]

private theorem normLeUniv [Nonempty V] (y : V → EuclideanPlane) (s : EuclideanPlane) (n : ℕ) :
    n * ‖s‖ ≤ F.univInProof y s n := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have h := F.insertSubsetIffLe (fun p : V × Fin (n + 1) => y p.1 + (p.2 : ℝ) • s) (v, Fin.last n) (v, 0)
  rw [F.d_eq_dist] at h
  simp [dist_eq_norm, norm_smul] at h
  exact h

theorem normLeAdd_8 [Nonempty V] (y : V → EuclideanPlane) (s : EuclideanPlane) :
    F.g y + ‖s‖ ≤ F.g fun p : V × Bool => y p.1 + if p.2 then s else 0 := by
  have h0 : F.g y ≤ F.univInProof y s 0 := F.isEmptyOrNonemptyZeroDivLe (by rintro _ ⟨v, rfl⟩; exact ⟨(v, 0), by simp⟩)
  have h1 : F.univInProof y s 1 ≤ F.g fun p : V × Bool => y p.1 + if p.2 then s else 0 := by
    refine F.isEmptyOrNonemptyZeroDivLe ?_
    rintro _ ⟨⟨v, j⟩, rfl⟩
    fin_cases j
    · exact ⟨(v, false), by simp⟩
    · exact ⟨(v, true), by simp⟩
  have hs : ‖s‖ ≤ F.univInProof y s 1 - F.univInProof y s 0 := by
    by_contra! hlt
    obtain ⟨n, hn⟩ := exists_nat_gt (F.univInProof y s 0 / (‖s‖ - (F.univInProof y s 1 - F.univInProof y s 0)))
    rw [div_lt_iff₀ (by linarith)] at hn
    nlinarith [F.normLeUniv y s n, F.univBound_3 y s n]
  linarith

theorem sumGt_27 {n : ℕ} (c : EuclideanPlane) (s : Fin n → EuclideanPlane) :
    ∑ i, ‖s i‖ ≤ F.g fun b : Fin n → Bool => c + ∑ i, (if b i then s i else 0) := by
  induction n with
  | zero => rw [univ_eq_empty, sum_empty]; exact F.valueNonneg_17 _
  | succ n ih =>
    calc ∑ i, ‖s i‖ = ‖s 0‖ + ∑ i : Fin n, ‖s i.succ‖ := Fin.sum_univ_succ _
      _ ≤ F.g (fun b : Fin n → Bool => c + ∑ i, (if b i then s i.succ else 0)) + ‖s 0‖ := by
        linarith [ih fun i => s i.succ]
      _ ≤ _ := F.normLeAdd_8 _ (s 0)
      _ ≤ _ := F.isEmptyOrNonemptyZeroDivLe (by
        rintro _ ⟨⟨b, t⟩, rfl⟩
        refine ⟨(Fin.cons t b : Fin (n + 1) → Bool), ?_⟩
        simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        abel)

theorem midpointLeAdd [Nonempty V] [Nonempty V'] (y : V → EuclideanPlane) (y' : V' → EuclideanPlane) :
    F.g (fun p : V × V' => midpoint ℝ (y p.1) (y' p.2)) ≤ (F.g y + F.g y') / 2 := by
  have h := (F.convexOnUniv_3 (V := V × V')).2 (Set.mem_univ fun p => y p.1)
    (Set.mem_univ fun p => y' p.2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have e : ((1 / 2 : ℝ) • (fun p : V × V' => y p.1) + (1 / 2 : ℝ) • fun p : V × V' => y' p.2) =
      fun p => midpoint ℝ (y p.1) (y' p.2) := by
    funext p
    simp [midpoint_eq_smul_add, smul_add]
  have h1 : F.g (fun p : V × V' => y p.1) ≤ F.g y :=
    F.isEmptyOrNonemptyZeroDivLe (Set.range_subset_iff.2 fun p => ⟨p.1, rfl⟩)
  have h2 : F.g (fun p : V × V' => y' p.2) ≤ F.g y' :=
    F.isEmptyOrNonemptyZeroDivLe (Set.range_subset_iff.2 fun p => ⟨p.2, rfl⟩)
  simp only [e, smul_eq_mul] at h
  linarith

theorem vleftBound_3 [Nonempty V] (y : V → EuclideanPlane) : F.g y ≤ Vleft y := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, v, hy, hvImpl⟩ := rangeLeVleft y hε
  have e : v '' Set.Iic n = Set.range fun i : Fin (n + 1) => v i := by
    ext p
    simp [Fin.exists_iff, Nat.lt_succ_iff]
  rw [e] at hy
  linarith [F.hconvConvexLe hy, F.addLeRange_3 n v]

theorem vleftIdentity [Nonempty V] (y : V → EuclideanPlane) : F.g y = Vleft y := by
  refine le_antisymm (F.vleftBound_3 y) (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨n, c, s, hs, hV⟩ := convexHullLeSum y (half_pos hε)
  have h2 := F.hconvConvexLe (Set.range_subset_iff.2 hs)
  have h4 := F.vleftBound_3 fun v => -y v
  rw [vleftIdentity_6] at h4
  linarith [F.sumGt_27 c s, F.midpointLeAdd y fun v => -y v]

end Flat

end ArithmeticProofFramework
