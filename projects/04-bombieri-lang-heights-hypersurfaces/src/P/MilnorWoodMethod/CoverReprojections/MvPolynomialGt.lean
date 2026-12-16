import P.MilnorWoodMethod.RemovableSingularities.ExpEqDetIdentity

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis
open Hyperbolic (Space detIdentity)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X n} {f g : X → ℂ}

theorem hOMono {O O' : Set (Space n)} {σ : Space n → X} (h : U.IsOpenDifferentiableOnCondition O σ) (hO' : IsOpen O') (hs : O' ⊆ O) :
    U.IsOpenDifferentiableOnCondition O' σ := ⟨hO', h.2.1.mono hs, fun ξ hξ => h.2.2 ξ (hs hξ)⟩

theorem tendstoInProof_2 {O : Set (Space n)} {σ : Space n → X} (h : U.IsOpenDifferentiableOnCondition O σ) {ξ : Space n} (hξ : ξ ∈ O) :
    Tendsto σ (𝓝 ξ) (𝓝[U.Ω] (σ ξ)) :=
  tendsto_nhdsWithin_iff.2 ⟨h.2.1.continuousAt (h.1.mem_nhds hξ),
    mem_of_superset (h.1.mem_nhds hξ) fun ζ hζ => (h.2.2 ζ hζ).1⟩

theorem arithmeticOrder_3 (hf : U.OpensDifferentiableAtToMulData f) (h : EqOn f g U.Ω) : U.OpensDifferentiableAtToMulData g := fun O σ hσ =>
  (hf O σ hσ).congr fun ξ hξ => (h (hσ.2.2 ξ hξ).1).symm

theorem cGt_3 (c : ℂ) : U.OpensDifferentiableAtToMulData fun _ => c := fun _ _ _ => differentiableOn_const c

theorem addGt_15 (hf : U.OpensDifferentiableAtToMulData f) (hg : U.OpensDifferentiableAtToMulData g) : U.OpensDifferentiableAtToMulData fun x => f x + g x := fun O σ hσ => (hf O σ hσ).add (hg O σ hσ)

theorem subGt_11 (hf : U.OpensDifferentiableAtToMulData f) (hg : U.OpensDifferentiableAtToMulData g) : U.OpensDifferentiableAtToMulData fun x => f x - g x := fun O σ hσ => (hf O σ hσ).sub (hg O σ hσ)

theorem hfMulApply (hf : U.OpensDifferentiableAtToMulData f) (hg : U.OpensDifferentiableAtToMulData g) : U.OpensDifferentiableAtToMulData fun x => f x * g x := fun O σ hσ => (hf O σ hσ).mul (hg O σ hσ)

theorem powApplyMulPow (hf : U.OpensDifferentiableAtToMulData f) (k : ℕ) : U.OpensDifferentiableAtToMulData fun x => f x ^ k := fun O σ hσ => (hf O σ hσ).pow k

theorem arithmeticGt_2 (hf : U.OpensDifferentiableAtToMulData f) (h : ∀ x ∈ U.Ω, f x ≠ 0) : U.OpensDifferentiableAtToMulData fun x => (f x)⁻¹ := fun O σ hσ =>
  (hf O σ hσ).inv fun ξ hξ => h _ (hσ.2.2 ξ hξ).1

theorem prodGt_24 {ι : Type*} {s : Finset ι} {F : ι → X → ℂ} (h : ∀ i ∈ s, U.OpensDifferentiableAtToMulData (F i)) :
    U.OpensDifferentiableAtToMulData fun x => ∏ i ∈ s, F i x := by
  induction s using Finset.cons_induction with
  | empty => simpa using cGt_3 1
  | cons i s hi ih =>
    simpa [Finset.prod_cons] using
      hfMulApply (h i (Finset.mem_cons_self _ _)) (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

theorem monoCompApplyGt {S : Set (Space n)} {u : Space n → ℂ} (hu : DifferentiableOn ℂ u S) (hS : MapsTo U.p U.Ω S) :
    U.OpensDifferentiableAtToMulData fun x => u (U.p x) := fun O σ hσ => by
  refine (hu.mono fun ξ hξ => ?_).congr fun ξ hξ => ?_
  · exact (hσ.2.2 ξ hξ).2 ▸ hS (hσ.2.2 ξ hξ).1
  · simp only [Function.comp_apply, (hσ.2.2 ξ hξ).2]

theorem analyticOnNhdGtEval (Q : MvPolynomial (Fin n) ℂ) : U.OpensDifferentiableAtToMulData fun x => MvPolynomial.eval (U.p x) Q :=
  monoCompApplyGt (differentiableGtMvPolynomial Q).differentiableOn (mapsTo_univ _ _)

omit [TopologicalSpace X] in
private theorem mvPolynomialLeDetIdentity {a m : ℕ} {C : ℝ}
    (h : ∀ x ∈ U.Ω, ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖f x‖ ≤ C * (1 + detIdentity (U.p x)) ^ m) (k : ℕ) {e : ℕ}
    (he : m + k * U.Δ.totalDegree ≤ e) : ∃ C' > (0 : ℝ), ∀ x ∈ U.Ω,
      ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (a + k) * ‖f x‖ ≤ C' * (1 + detIdentity (U.p x)) ^ e := by
  obtain ⟨K, hK, hb⟩ := spaceLeDetIdentity U.Δ
  refine ⟨K ^ k * max C 1, by positivity, fun x hx => ?_⟩
  have h1 := oneLeDetIdentity (U.p x)
  have h0 := detIdentityPos (U.p x)
  calc ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (a + k) * ‖f x‖
      = ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ k * (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖f x‖) := by ring
    _ ≤ (K * (1 + detIdentity (U.p x)) ^ U.Δ.totalDegree) ^ k * (max C 1 * (1 + detIdentity (U.p x)) ^ m) := by
        refine mul_le_mul (by gcongr; exact hb _) ((h x hx).trans ?_) (by positivity) (by positivity)
        gcongr
        exact le_max_left _ _
    _ = K ^ k * max C 1 * (1 + detIdentity (U.p x)) ^ (m + k * U.Δ.totalDegree) := by ring
    _ ≤ K ^ k * max C 1 * (1 + detIdentity (U.p x)) ^ e := by gcongr

theorem totalDegreeZeroLe (hf : U.OpensDifferentiableAtToMulData f) {a m : ℕ} {C : ℝ}
    (h : ∀ x ∈ U.Ω, ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖f x‖ ≤ C * (1 + detIdentity (U.p x)) ^ m) : U.MvPolynomialEvalCondition_3 f := by
  obtain ⟨C', -, h'⟩ := mvPolynomialLeDetIdentity h m (e := (a + m) * (U.Δ.totalDegree + 1)) (by nlinarith [Nat.zero_le a])
  exact ⟨hf, a + m, C', h'⟩

theorem mvPolynomialGt_8 (hf : U.MvPolynomialEvalCondition_3 f) : ∀ᶠ a : ℕ in atTop, ∃ C > (0 : ℝ), ∀ x ∈ U.Ω,
    ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖f x‖ ≤ C * (1 + detIdentity (U.p x)) ^ (a * (U.Δ.totalDegree + 1)) := by
  obtain ⟨-, a, C, h⟩ := hf
  filter_upwards [eventually_ge_atTop a] with b hb
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hb
  exact mvPolynomialLeDetIdentity h k (by nlinarith [Nat.zero_le k])

theorem mvPolynomialGt_9 {ι : Type*} [Finite ι] {F : ι → X → ℂ} (h : ∀ i, U.MvPolynomialEvalCondition_3 (F i)) :
    ∃ a : ℕ, ∃ C > (0 : ℝ), ∀ i, ∀ x ∈ U.Ω,
      ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖F i x‖ ≤ C * (1 + detIdentity (U.p x)) ^ (a * (U.Δ.totalDegree + 1)) := by
  obtain ⟨a, ha⟩ := (eventually_all.2 fun i => mvPolynomialGt_8 (h i)).exists
  choose C hC hb using ha
  obtain ⟨B, hB⟩ := (finite_range C).bddAbove
  refine ⟨a, max B 1, by positivity, fun i x hx => (hb i x hx).trans ?_⟩
  have h0 := detIdentityPos (U.p x)
  gcongr
  exact (hB (mem_range_self i)).trans (le_max_left _ _)

theorem arithmeticOrder_6 (hf : U.MvPolynomialEvalCondition_3 f) (h : EqOn f g U.Ω) : U.MvPolynomialEvalCondition_3 g := by
  obtain ⟨hh, a, C, hb⟩ := hf
  exact ⟨arithmeticOrder_3 hh h, a, C, fun x hx => h hx ▸ hb x hx⟩

theorem mvPolynomialGt_3 (Q : MvPolynomial (Fin n) ℂ) : U.MvPolynomialEvalCondition_3 fun x => MvPolynomial.eval (U.p x) Q := by
  obtain ⟨C, -, hb⟩ := spaceLeDetIdentity Q
  exact totalDegreeZeroLe (analyticOnNhdGtEval Q) (a := 0) (m := Q.totalDegree) (C := C) fun x _ => by simpa using hb (U.p x)

theorem cGt_2 (c : ℂ) : U.MvPolynomialEvalCondition_3 fun _ => c :=
  totalDegreeZeroLe (cGt_3 c) (a := 0) (m := 0) (C := ‖c‖) fun x _ => by simp

theorem addGt_28 (hf : U.MvPolynomialEvalCondition_3 f) (hg : U.MvPolynomialEvalCondition_3 g) : U.MvPolynomialEvalCondition_3 fun x => f x + g x := by
  obtain ⟨a, ⟨C, -, h⟩, C', -, h'⟩ := ((mvPolynomialGt_8 hf).and (mvPolynomialGt_8 hg)).exists
  refine ⟨addGt_15 hf.1 hg.1, a, C + C', fun x hx => ?_⟩
  rw [add_mul]
  refine le_trans ?_ (add_le_add (h x hx) (h' x hx))
  rw [← mul_add]
  gcongr
  exact norm_add_le _ _

theorem mulGt_5 (hf : U.MvPolynomialEvalCondition_3 f) (hg : U.MvPolynomialEvalCondition_3 g) : U.MvPolynomialEvalCondition_3 fun x => f x * g x := by
  obtain ⟨hf, a, C, h⟩ := hf
  obtain ⟨hg, b, C', h'⟩ := hg
  refine ⟨hfMulApply hf hg, a + b, C * C', fun x hx => ?_⟩
  have := mul_le_mul (h x hx) (h' x hx) (by positivity) ((by positivity : (0 : ℝ) ≤ _).trans (h x hx))
  rw [norm_mul, pow_add, add_mul, pow_add]
  linarith

theorem subGt_13 (hf : U.MvPolynomialEvalCondition_3 f) (hg : U.MvPolynomialEvalCondition_3 g) : U.MvPolynomialEvalCondition_3 fun x => f x - g x :=
  arithmeticOrder_6 (addGt_28 hf (mulGt_5 (cGt_2 (-1)) hg)) fun x _ => by ring

theorem powGt_4 (hf : U.MvPolynomialEvalCondition_3 f) (k : ℕ) : U.MvPolynomialEvalCondition_3 fun x => f x ^ k := by
  induction k with
  | zero => simpa using cGt_2 1
  | succ k ih => simpa [pow_succ] using mulGt_5 ih hf

theorem sumGt_8 {ι : Type*} {s : Finset ι} {F : ι → X → ℂ} (h : ∀ i ∈ s, U.MvPolynomialEvalCondition_3 (F i)) :
    U.MvPolynomialEvalCondition_3 fun x => ∑ i ∈ s, F i x := by
  induction s using Finset.cons_induction with
  | empty => simpa using cGt_2 0
  | cons i s hi ih =>
    simpa [Finset.sum_cons] using
      addGt_28 (h i (Finset.mem_cons_self _ _)) (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

theorem prodGt_33 {ι : Type*} {s : Finset ι} {F : ι → X → ℂ} (h : ∀ i ∈ s, U.MvPolynomialEvalCondition_3 (F i)) :
    U.MvPolynomialEvalCondition_3 fun x => ∏ i ∈ s, F i x := by
  induction s using Finset.cons_induction with
  | empty => simpa using cGt_2 1
  | cons i s hi ih =>
    simpa [Finset.prod_cons] using
      mulGt_5 (h i (Finset.mem_cons_self _ _)) (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

theorem mvPolynomialGt_17 (h : ∀ x ∈ U.Ω, MvPolynomial.eval (U.p x) U.Δ ≠ 0) :
    U.MvPolynomialEvalCondition_3 fun x => (MvPolynomial.eval (U.p x) U.Δ)⁻¹ :=
  totalDegreeZeroLe (arithmeticGt_2 (analyticOnNhdGtEval U.Δ) h) (a := 1) (m := 0) (C := 1) fun x hx => by
    simp [mul_inv_cancel₀ (norm_ne_zero_iff.2 (h x hx))]

end Arithmetic.MilnorWood.BranchedCoverAnalysis
