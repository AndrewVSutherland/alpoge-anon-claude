module

public import P.Framework.GaussianModelRealization.FlatEvaluations.SumEqSubmodule
import P.Framework.GaussianModelRealization.FlatEvaluations.ExpBound
import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.RangeLeMul

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.PropDecidableFlatTheory
open Flat (Vleft)

def mvPolynomialPolynomial (δ : ℝ) : EuclideanPlane := !₂[-δ, 0]

def expNonneg_7 (δ : ℝ) : Fin 2 → EuclideanPlane := ![mvPolynomialPolynomial δ, mvPolynomialPolynomial δ + !₂[0, 1]]

def rangeMemNonunits : Fin 2 → EuclideanPlane := ![0, 0 + !₂[0, 1]]

private theorem zeroAddEq : rangeMemNonunits = ![0, !₂[0, 1]] := by
  simp [rangeMemNonunits]

private theorem finCasesEq_8 (δ : ℝ) : expNonneg_7 δ = ![!₂[-δ, 0], !₂[-δ, 1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [expNonneg_7, mvPolynomialPolynomial]

private theorem vleftIdentity_11 {δ : ℝ} (hδ : 0 ≤ δ) : Vleft (Sum.elim rangeMemNonunits (expNonneg_7 δ)) - Vleft rangeMemNonunits = δ :=
    by
  have h : Set.range (Sum.elim rangeMemNonunits (expNonneg_7 δ)) = Set.range ![!₂[-δ, 0], !₂[0, 0], !₂[-δ, 1], !₂[0,
      1]] := by
    rw [Set.Sum.elim_range, zeroAddEq, finCasesEq_8]
    simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty]
    ext p; simp only [Set.mem_union, Set.mem_singleton_iff]
    have : (0 : EuclideanPlane) = !₂[0, 0] := by ext i; fin_cases i <;> simp
    rw [this]; tauto
  rw [vleftIdentity_2 _ _ h, vleftEqPow (by linarith) (by linarith) zero_le_one, zeroAddEq, vleftEqDist,
    dist_comm, dist_zero_right, SinCosTheory.normEqPow]
  simp; ring

private theorem vleftBound_7 {V : Type} [Fintype V] {δ : ℝ} (hδ : 0 ≤ δ) (y : V → EuclideanPlane) {u v : V} (hu
    : y u = 0)
    (hvImpl : y v = 0 + !₂[0, 1]) (hy : ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ 1) :
    δ ≤ Vleft (Sum.elim y (expNonneg_7 δ)) - Vleft y := by
  have : Nonempty V := ⟨u⟩
  have hb : ∀ {W : Type} [Fintype W] (f : W → EuclideanPlane), Bornology.IsBounded (Set.range f) :=
    fun f => (Set.finite_range f).isBounded
  refine (vleftIdentity_11 hδ).symm.trans_le ?_
  rw [vleftEqRange, vleftEqRange, vleftEqRange, vleftEqRange]
  refine SinCosTheory.subBound_13 (hb _) (hb _) (hb _) (hb _) fun θ => ?_
  have hyL : ∀ w, cosSin θ (y w) ≤ valueEqZero_7 (Set.range (Sum.elim y (expNonneg_7 δ))) θ :=
    fun w => SinCosTheory.cosSinLeRange (Sum.elim y (expNonneg_7 δ)) (Sum.inl w) θ
  rcases le_total 0 (Real.cos θ) with hc | hc
  ·
    have h1 : valueEqZero_7 (Set.range (Sum.elim rangeMemNonunits (expNonneg_7 δ))) θ ≤ valueEqZero_7 (Set.range rangeMemNonunits) θ := by
      refine SinCosTheory.rangeLeC fun w => ?_
      rcases w with i | i
      · exact SinCosTheory.cosSinLeRange _ i θ
      · refine le_trans ?_ (SinCosTheory.cosSinLeRange _ i θ)
        rw [zeroAddEq, finCasesEq_8]
        fin_cases i <;> simp [cosSin] <;> nlinarith [mul_nonneg hδ hc]
    linarith [SinCosTheory.rangeLeC hyL]
  ·
    have h1 : valueEqZero_7 (Set.range (Sum.elim rangeMemNonunits (expNonneg_7 δ))) θ ≤
        valueEqZero_7 (Set.range (Sum.elim y (expNonneg_7 δ))) θ := by
      refine SinCosTheory.rangeLeC fun w => ?_
      rcases w with i | i
      · rw [zeroAddEq]
        fin_cases i
        · simpa [hu] using hyL u
        · simpa [hvImpl] using hyL v
      · exact SinCosTheory.cosSinLeRange (Sum.elim y (expNonneg_7 δ)) (Sum.inr i) θ
    have h2 : valueEqZero_7 (Set.range y) θ ≤ valueEqZero_7 (Set.range rangeMemNonunits) θ := by
      refine SinCosTheory.rangeLeC fun w => ?_
      rw [zeroAddEq, SinCosTheory.rangeEqMax]
      exact SinCosTheory.cosSinLeMax (mul_nonpos_of_nonneg_of_nonpos (hy w).1 hc) (hy w).2.1
        (hy w).2.2
    linarith

private theorem vleftIdentity_9 {δ : ℝ} (hδ : 0 ≤ δ) {t t' : EuclideanPlane} (h : t' = mvPolynomialPolynomial δ + t) :
    Vleft (Sum.elim (fun _ : Unit => t) fun _ : Unit => t') - Vleft (fun _ : Unit => t) = δ := by
  have hr : Set.range (Sum.elim (fun _ : Unit => t) fun _ : Unit => t') = Set.range ![t, t'] := by
    simp [Set.Sum.elim_range, Matrix.range_cons, Set.union_comm]
  rw [vleftIdentity_2 _ _ hr, vleftEqDist, vleftEqZero, h, add_comm, dist_self_add_right,
    SinCosTheory.normEqPow]
  simp [mvPolynomialPolynomial, Real.sqrt_sq hδ]

private theorem segmentMembership_2 {δ x : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) :
    (0 : EuclideanPlane) ∈ segment ℝ (mvPolynomialPolynomial δ) !₂[x, 0] := by
  have hp : 0 < x + δ := by linarith
  refine ⟨x / (x + δ), δ / (x + δ), by positivity, by positivity, by field_simp, ?_⟩
  ext i; fin_cases i
  · simp [mvPolynomialPolynomial]; field_simp; ring
  · simp [mvPolynomialPolynomial]

variable (F : Flat) {q : ℕ} {n : Fin q → ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix κ ι ℚ)

def axImpl (x : Fin q → ℝ) (r : Fin q) : EuclideanPlane := !₂[x r, 0]

abbrev adjoinIdentity_12 (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (p₀ : EuclideanPlane) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι →
    Fin q → ℝ)
    (c : ι → ℝ) : kroneckerMapTraceEnd :=
  adjoinIdentity 1 (fun k => recElim n p₀ (axImpl (z k)) (d k)) (fun i => recElim n p₀ (axImpl (x i)) (c i)) m

abbrev adjoinIdentity_14 (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (p₀ : EuclideanPlane) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι
    → Fin q → ℝ)
    (c : ι → ℝ) : (κ × ι) × CMFieldPropertiesLogCastSuccFinSum n → ∀ v, (adjoinIdentity_12 n m p₀ z d x c).X v :=
  adjoinIdentity_6 1 m (fun k => recElim_3 p₀ (axImpl (z k)) (d k)) fun i => recElim_3 p₀ (axImpl (x i)) (c i)

variable (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι → Fin q → ℝ) (c : ι → ℝ)

theorem adjoinIdentityGt_3 (p₀ : EuclideanPlane) : HaveIPropDecidableCondition (adjoinIdentity_12 n m p₀ z d x c) (fun σ => m σ.1.1 σ.1.2) (adjoinIdentity_14 n m p₀
    z d x c) :=
  adjoinIdentityGt _ _ (fun _ => recElim_2 _ _ _) fun _ => recElim_2 _ _ _

theorem adjoinIdentityEqLog (p₀ : EuclideanPlane) (σ) : (adjoinIdentity_12 n m p₀ z d x c).supportLeUniv (adjoinIdentity_14 n m p₀ z d x c σ) =
    d σ.1.1 + c σ.1.2 - 1 * Real.log (Fintype.card (CMFieldPropertiesLogCastSuccFinSum n)) := by
  rw [adjoinIdentityEqInl, recElimEqC, recElimEqC]

private theorem recIdentity_4 {A : Type} {a : ι → mvPolynomialMatrix A} (ψ : ∀ i, A → ∀ l, (a i).X l) {i i' : ι} {ω
    ω' : A}
    (hi : i = i') (hω : ω = ω') (l) : recInProof_7 a ψ (i, ω) l = recInProof_7 a ψ (i', ω') l := by
  subst hi hω; rfl

private theorem labConditionGt_2 (p₀ : EuclideanPlane) :
    LabCondition (adjoinIdentity_12 n m p₀ z d x c) (adjoinIdentity_14 n m p₀ z d x c) p₀ (fun σ => (σ.1.2, σ.2)) ∧
      LabCondition (adjoinIdentity_12 n m p₀ z d x c) (adjoinIdentity_14 n m p₀ z d x c) (p₀ + !₂[0, 1]) fun σ => (σ.1.1, σ.2)
          := by
  exact ⟨labConditionGtLab (ψ := fun i => recElim_3 p₀ (axImpl (x i)) (c i)) (b := fun k => recElim n p₀ (axImpl (z k))
      (d k))
      1 m fun _ => ⟨none, rfl, fun _ _ => id⟩,
    labConditionGtLab_2 (χ := fun k => recElim_3 p₀ (axImpl (z k)) (d k)) (a := fun i => recElim n p₀ (axImpl (x i)) (c i))
      1 m fun _ => ⟨none, rfl, fun _ _ => id⟩⟩

abbrev adjoinIdentity_23 (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (δ : ℝ) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι →
    Fin q → ℝ)
    (c : ι → ℝ) : kroneckerMapTraceEnd :=
  ext (adjoinIdentity_12 n m 0 z d x c) (fun σ => m σ.1.1 σ.1.2) (adjoinIdentity_14 n m 0 z d x c) Prod.snd (expNonneg_7 δ)

instance : MulAction.IsPretransitive (∀ r, Equiv.Perm (Fin (n r))) (CMFieldPropertiesLogCastSuccFinSum n) :=
  ⟨fun ω ω' => ⟨fun r => Equiv.swap (ω r) (ω' r), funext fun _ => Equiv.swap_apply_left _ _⟩⟩

theorem adjoinIdentityBound_10 {δ : ℝ} (hδ : 0 ≤ δ) (hz : ∀ k r, 0 ≤ z k r) (hx : ∀ i r, 0 ≤ x i r) {G : ℝ}
    (hG : 0 < G) :
    (adjoinIdentity_12 n m 0 z d x c).ex F G * Real.exp (δ * Real.log (Fintype.card (CMFieldPropertiesLogCastSuccFinSum n)) / G) ≤
      (adjoinIdentity_23 n m δ z d x c).ex F G := by
  have hV := vleftBound_7 hδ (adjoinIdentity_12 n m 0 z d x c).y (u := Sum.inr none) (v := Sum.inl none) rfl rfl
      ?_
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ ?_) (HaveIPropDecidableCondition.expBound_61 (I := κ × ι) (M := CMFieldPropertiesLogCastSuccFinSum n)
      (μ := fun p => m p.1 p.2) F (Γ := ∀ r, Equiv.Perm (Fin (n r))) (adjoinIdentityGt_3 m z d x c 0) ?_ ?_
          (Sum.inr none)
      ((labConditionGt_2 (n := n) m z d x c 0).1.mono fun _ _ h => (Prod.ext_iff.1 h).2) (expNonneg_7 δ) hG)
    · gcongr
    · unfold kroneckerMapTraceEnd.ex; split_ifs <;> positivity
    · rintro ((_ | ⟨k, _ | r⟩) | (_ | ⟨i, _ | r⟩)) g s s' h <;>
        simp only [adjoinIdentity_14, adjoinIdentity_6, recInProof_7, recElim_3] at h ⊢ <;> grind [Pi.smul_apply']
    · rintro ((_ | ⟨k, l⟩) | (_ | ⟨i, l⟩)) g s
      · rfl
      · by_cases hk : k = s.1.1 <;> simp [adjoinIdentity_14, adjoinIdentity_6, recInProof_7, hk]
        rfl
      · rfl
      · by_cases hi : i = s.1.2 <;> simp [adjoinIdentity_14, adjoinIdentity_6, recInProof_7, hi]
        rfl
  rintro ((_ | ⟨k, _ | r⟩) | (_ | ⟨i, _ | r⟩)) <;> simp [adjoinIdentity_12, adjoinIdentity, integralIdentityIdentity_2, mvPolynomialMatrix.detEqFromCols, recElim, axImpl,
      kroneckerMapTraceEnd.up, hz, hx]

theorem adjoinIdentityBound_11 [Nonempty (CMFieldPropertiesLogCastSuccFinSum n)] {δ : ℝ} (hδ : 0 ≤ δ) {G : ℝ} (hG : 0 < G) :
    (adjoinIdentity_23 n m δ z d x c).ex F G ≤
      (adjoinIdentity_12 n m 0 z d x c).ex F G * Real.exp (δ * Real.log (Fintype.card (CMFieldPropertiesLogCastSuccFinSum n)) / G) := by
  have h := (adjoinIdentityGt_3 (n := n) m z d x c 0).labLeExp F Prod.snd rangeMemNonunits (fun u => ?_) (expNonneg_7 δ) hG
  · rwa [vleftIdentity_11 hδ] at h
  fin_cases u
  · exact (labConditionGt_2 (n := n) m z d x c 0).1.mono fun _ _ h => (Prod.ext_iff.1 h).2
  · exact (labConditionGt_2 (n := n) m z d x c 0).2.mono fun _ _ h => (Prod.ext_iff.1 h).2

abbrev recElim_5 (n : Fin q → ℕ) (δ : ℝ) (x : Fin q → ℝ) (c : ℝ) : mvPolynomialMatrix (CMFieldPropertiesLogCastSuccFinSum n) :=
  (recElim n (mvPolynomialPolynomial δ) (axImpl x) c).labGtRec (fun r => Fin (n r)) (fun r ω => ω r) fun _ => 0

abbrev recElim_4 (n : Fin q → ℕ) (δ : ℝ) (x : Fin q → ℝ) (c : ℝ) : CMFieldPropertiesLogCastSuccFinSum n → ∀ l, (recElim_5 n δ x c).X l
    :=
  lab_8 (fun r => Fin (n r)) (fun r ω => ω r) (fun _ => 0) (recElim_3 (mvPolynomialPolynomial δ) (axImpl x) c)

theorem zXConditionRefl [Nonempty (CMFieldPropertiesLogCastSuccFinSum n)] {δ : ℝ} (hδ : 0 < δ) {x : Fin q → ℝ} (hx : ∀ r, 0 ≤ x r)
    (c : ℝ) :
    (recElim_5 n δ x c).LabConvexHullCondition (recElim n (mvPolynomialPolynomial δ) (axImpl x) c) := by
  obtain ⟨dimInProof_29⟩ := ‹Nonempty (CMFieldPropertiesLogCastSuccFinSum n)›
  refine ⟨Fin q, inferInstance, fun r => Fin (n r), inferInstance, fun r ω => ω r, fun _ => 0,
    Relation.ReflTransGen.refl, fun r => ⟨{none, some r}, fun l => match l with
      | none => fun y => y r
      | some i => fun y => Function.update dimInProof_29 i y r, ?_, fun ω y hy l hl => ?_⟩⟩
  · refine segment_subset_convexHull ?_ ?_ (segmentMembership_2 (x := x r) hδ (hx r))
    exacts [⟨none, Or.inl rfl, rfl⟩, ⟨some r, Or.inr rfl, rfl⟩]
  · obtain rfl := (recElim_2 (mvPolynomialPolynomial δ) (axImpl x) c).eq hy
    obtain rfl | rfl := hl
    · rfl
    · simp [recElim_3]

theorem adjoinIdentityLeExp_2 [Nonempty (CMFieldPropertiesLogCastSuccFinSum n)] {δ : ℝ} (hδ : 0 < δ) (hz : ∀ k r, 0 ≤ z k r) (hx :
    ∀ i r, 0 ≤ x i r)
    (e : ℝ) {G : ℝ} (hG : 0 < G) : (adjoinIdentity_23 n m δ z d x c).ex F G ≤
      Real.exp (2 * e / G) * (adjoinIdentity_12 n m (mvPolynomialPolynomial δ) z (fun k => d k - e) x fun i => c i - e).ex F G := by
  let recElim_6 := fun k => recElim_4 n δ (z k) (d k - e)
  let placeInProof_31 := fun i => recElim_4 n δ (x i) (c i - e)
  have hcol : LabCondition _ (adjoinIdentity_6 1 m recElim_6 placeInProof_31) 0 fun σ => (σ.1.2, σ.2) := fun s s' h =>
    Prod.ext (labConditionGt (φ := adjoinIdentity_6 1 m recElim_6 placeInProof_31) (Sum.inr none) s s' h) (funext fun r =>
      congrArg Prod.snd (labConditionGtLab (χ := recElim_6) (ψ := placeInProof_31) (lab := fun ω => ω r) 1 m
        (fun _ => ⟨Sum.inr r, rfl, fun _ _ => id⟩) s s' h))
  have mulLeAdd : LabCondition _ (adjoinIdentity_6 1 m recElim_6 placeInProof_31) (0 + !₂[0, 1]) fun σ => (σ.1.1, σ.2) := fun s s' h =>
    Prod.ext (labConditionGt (φ := adjoinIdentity_6 1 m recElim_6 placeInProof_31) (Sum.inl none) s s' h) (funext fun r =>
      congrArg Prod.snd (labConditionGtLab_2 (χ := recElim_6) (ψ := placeInProof_31) (lab := fun ω => ω r) 1 m
        (fun _ => ⟨Sum.inr r, rfl, fun _ _ => id⟩) s s' h))
  have h1 := (lab_4 (μ := fun σ => m σ.1.1 σ.1.2) (φ := adjoinIdentity_14 n m 0 z d x c)
    Prod.snd (expNonneg_7 δ)).sumLeCard (adjoinIdentityGt 1 m (χ := recElim_6) (ψ := placeInProof_31) (fun _ => (recElim_2 _ _
        _).labGtRec _ _ _)
      fun _ => (recElim_2 _ _ _).labGtRec _ _ _) ?_ (c := 2 * e) ?_ F hG
  · refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    exact expIdentityMulLeMulOfNonnegLeftLe F hG (fun k => zXConditionRefl hδ (hz k) _) (fun i => zXConditionRefl hδ (hx
        i) _) m
  · rintro (((_ | ⟨k, _ | r⟩) | (_ | ⟨i, _ | r⟩)) | j)
    · exact mulLeAdd.mono fun _ _ h => (Prod.ext_iff.1 h).1
    · exact mulLeAdd.mono fun _ _ h => recIdentity_4 (a := fun k => recElim n 0 (axImpl (z k)) (d k))
        (fun k => recElim_3 0 (axImpl (z k)) (d k)) (Prod.ext_iff.1 h).1 (Prod.ext_iff.1 h).2 (some ⟨k,
            none⟩)
    · exact (labConditionGt (φ := adjoinIdentity_6 1 m recElim_6 placeInProof_31) (Sum.inl (some ⟨k, Sum.inl (some r)⟩))).mono
        fun _ _ => id
    · exact hcol.mono fun _ _ h => (Prod.ext_iff.1 h).1
    · exact hcol.mono fun _ _ h => recIdentity_4 (a := fun i => recElim n 0 (axImpl (x i)) (c i))
        (fun i => recElim_3 0 (axImpl (x i)) (c i)) (Prod.ext_iff.1 h).1 (Prod.ext_iff.1 h).2 (some ⟨i,
            none⟩)
    · exact (labConditionGt (φ := adjoinIdentity_6 1 m recElim_6 placeInProof_31) (Sum.inr (some ⟨i, Sum.inl (some r)⟩))).mono
        fun _ _ => id
    · fin_cases j
      · exact (labConditionGtLab (χ := recElim_6) (ψ := placeInProof_31) (lab := id) 1 m fun _ => ⟨Sum.inl none, rfl, fun _ _
          => id⟩).mono
          fun _ _ h => (Prod.ext_iff.1 h).2
      · exact (labConditionGtLab_2 (χ := recElim_6) (ψ := placeInProof_31) (lab := id) 1 m fun _ => ⟨Sum.inl none, rfl, fun _ _
          => id⟩).mono
          fun _ _ h => (Prod.ext_iff.1 h).2
  · intro s
    simp only [recElim_6, placeInProof_31, labIdentity_6, adjoinIdentityEqInl, labEqInl_2, recElimEqC]
    linarith

theorem adjoinIdentityLeExp_3 {δ : ℝ} (hδ : 0 ≤ δ) (e : ℝ) {G : ℝ} (hG : 0 < G) :
    (adjoinIdentity_12 n m (mvPolynomialPolynomial δ) z (fun k => d k - e) x fun i => c i - e).ex F G ≤
      Real.exp (-(2 * e) / G) * ((adjoinIdentity_23 n m δ z d x c).ex F G *
        Real.exp (δ * Real.log (Fintype.card (Option ι)) / G) *
          Real.exp (δ * Real.log (Fintype.card (Option κ)) / G)) := by
  let μ : (κ × ι) × CMFieldPropertiesLogCastSuccFinSum n → ℚ := fun σ => m σ.1.1 σ.1.2
  let φ₁ := lab_6 (adjoinIdentity_12 n m 0 z d x c) μ (adjoinIdentity_14 n m 0 z d x c) Prod.snd (expNonneg_7 δ)
  let a₂ := ext (adjoinIdentity_23 n m δ z d x c) μ φ₁ (fun σ => some σ.1.2) fun _ : Unit => mvPolynomialPolynomial δ
  let φ₂ := lab_6 (adjoinIdentity_23 n m δ z d x c) μ φ₁ (fun σ => some σ.1.2) fun _ : Unit => mvPolynomialPolynomial δ
  let φ₃ := lab_6 a₂ μ φ₂ (fun σ => some σ.1.1) fun _ : Unit => mvPolynomialPolynomial δ + !₂[0, 1]
  have k₀ := labConditionGt_2 (n := n) m z d x c 0
  have e₂ := (lab_4 (μ := μ) (φ := adjoinIdentity_14 n m 0 z d x c) Prod.snd
    (expNonneg_7 δ)).labLeExp F (fun σ => some σ.1.2) (fun _ : Unit => 0)
      (fun _ => (k₀.1.ext _ _).mono fun _ _ h => congrArg some (Prod.ext_iff.1 h).1) (fun _ : Unit
          => mvPolynomialPolynomial δ) hG
  have e₃ := (lab_4 (μ := μ) (φ := φ₁) (fun σ => some σ.1.2)
    fun _ : Unit => mvPolynomialPolynomial δ).labLeExp F (fun σ => some σ.1.1) (fun _ : Unit => 0 + !₂[0, 1])
      (fun _ => ((k₀.2.ext _ _).ext _ _).mono fun _ _ h => congrArg some (Prod.ext_iff.1 h).1)
      (fun _ : Unit => mvPolynomialPolynomial δ + !₂[0, 1]) hG
  have hA0Impl : LabCondition _ φ₃ (mvPolynomialPolynomial δ) Prod.snd := ((labConditionLab _ _ 0).ext _ _).ext _ _
  have hA1 : LabCondition _ φ₃ (mvPolynomialPolynomial δ + !₂[0, 1]) Prod.snd :=
    ((labConditionLab _ _ 1).ext _ _).ext _ _
  have hB0 : LabCondition _ φ₃ (mvPolynomialPolynomial δ) fun σ => some σ.1.2 := (labConditionLab _ _ ()).ext _ _
  have hB1 : LabCondition _ φ₃ (mvPolynomialPolynomial δ + !₂[0, 1]) fun σ => some σ.1.1 := labConditionLab _ _ ()
  rw [vleftIdentity_9 hδ (add_zero _).symm] at e₂
  rw [vleftIdentity_9 hδ (congrArg (mvPolynomialPolynomial δ + ·) (zero_add _).symm)] at e₃
  have e₄ := (adjoinIdentityGt_3 m z (fun k => d k - e) x (fun i => c i - e) (mvPolynomialPolynomial δ)).sumLeCard
    (lab_4 (a := a₂) (μ := μ) (φ := φ₂) (fun σ => some σ.1.1) fun _ : Unit => mvPolynomialPolynomial δ + !₂[0, 1])
        ?_ (c := -(2 * e)) ?_ F hG
  · exact e₄.trans (mul_le_mul_of_nonneg_left (e₃.trans (mul_le_mul_of_nonneg_right e₂
      (Real.exp_pos _).le))
      (Real.exp_pos _).le)
  · rintro ((_ | ⟨k, _ | r⟩) | (_ | ⟨i, _ | r⟩))
    · exact (((k₀.2.ext _ _).ext _ _).ext _ _).mono fun _ _ h => (Prod.ext_iff.1 h).1
    · exact fun s s' h => recIdentity_4 (a := fun k => recElim n (mvPolynomialPolynomial δ) (axImpl (z k)) (d k - e))
        (fun k => recElim_3 (mvPolynomialPolynomial δ) (axImpl (z k)) (d k - e)) (Option.some.inj (hB1 s s' h)) (hA1 s s' h)
            (some ⟨k, none⟩)
    · exact ((((labConditionGt (φ := adjoinIdentity_14 n m 0 z d x c) (Sum.inl (some ⟨k, some r⟩))).ext _ _).ext
        _ _).ext _ _).mono
        fun _ _ => id
    · exact (((k₀.1.ext _ _).ext _ _).ext _ _).mono fun _ _ h => (Prod.ext_iff.1 h).1
    · exact fun s s' h => recIdentity_4 (a := fun i => recElim n (mvPolynomialPolynomial δ) (axImpl (x i)) (c i - e))
        (fun i => recElim_3 (mvPolynomialPolynomial δ) (axImpl (x i)) (c i - e)) (Option.some.inj (hB0 s s' h)) (hA0Impl s s' h)
            (some ⟨i, none⟩)
    · exact ((((labConditionGt (φ := adjoinIdentity_14 n m 0 z d x c) (Sum.inr (some ⟨i, some r⟩))).ext _ _).ext
        _ _).ext _ _).mono
        fun _ _ => id
  · intro s
    simp only [a₂, φ₂, φ₁, μ, adjoinIdentity_23, labIdentity_6, adjoinIdentityEqLog]
    linarith

theorem logCard_12 [Nonempty (CMFieldPropertiesLogCastSuccFinSum n)] {δ : ℝ} (hδ : 0 < δ) (hz : ∀ k r, 0 ≤ z k r) (hx : ∀ i r,
    0 ≤ x i r) :
    let e := δ / 2 * Real.log (Fintype.card (CMFieldPropertiesLogCastSuccFinSum n))
    let L := (adjoinIdentity_12 n m (mvPolynomialPolynomial δ) z (fun k => d k - e) x fun i => c i - e).ex F 1
    let H := (adjoinIdentity_12 n m 0 z d x c).ex F 1
    H ≤ L ∧ L * Real.exp (-(δ * (Real.log (Fintype.card (Option ι)) + Real.log (Fintype.card
        (Option κ))))) ≤ H := by
  intro e L H
  have hΛ : 2 * e = δ * Real.log (Fintype.card (CMFieldPropertiesLogCastSuccFinSum n)) := by simp only [e]; ring
  have h1 := adjoinIdentityBound_10 (n := n) F m z d x c hδ.le hz hx one_pos
  have h2 := adjoinIdentityLeExp_2 (n := n) F m z d x c hδ hz hx e one_pos
  have h3 := adjoinIdentityBound_11 (n := n) F m z d x c hδ.le one_pos
  have h4 := adjoinIdentityLeExp_3 (n := n) F m z d x c hδ.le e one_pos
  simp only [div_one, hΛ] at h1 h2 h3 h4
  refine ⟨le_of_mul_le_mul_right (h1.trans (h2.trans_eq (mul_comm _ _))) (Real.exp_pos _), ?_⟩
  have hL : L ≤ H * (Real.exp (δ * Real.log (Fintype.card (Option ι))) *
      Real.exp (δ * Real.log (Fintype.card (Option κ)))) := by
    refine h4.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h3
      (Real.exp_pos _).le) (Real.exp_pos _).le) (Real.exp_pos _).le).trans_eq ?_)
    rw [Real.exp_neg]
    field_simp
    rfl
  rwa [mul_add, neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, ← mul_inv, ← div_eq_mul_inv,
    div_le_iff₀ (by positivity)]

end ArithmeticProofFramework.FlatRealization.PropDecidableFlatTheory
