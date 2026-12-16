module
public import P.Framework.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.NormedAddCommGroupNormedSpace_2
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
noncomputable section
variable [Val]
variable {ι : Type} {T s s' : ℕ}

lemma cardGt_7 {B : Type} [Fintype B] {p : (zMod T → ι ⊕ B → F) → Prop} {q : (zMod T → ι → F) → Prop}
    (h : subalgebraInProof_7 s fun x => adjoinEqTop (p x)) (f : (zMod T → ι → F) → zMod T → B → F)
    (e : ∀ x b, p (fun g => Sum.elim (x g) (b g)) ↔ b = f x ∧ q x) : subalgebraInProof_7 (card B + s) fun x => adjoinEqTop (q x) := by
  exact submoduleArg (elimGt_2 h) le_rfl fun x => (submoduleSubmoduleGt_5.sumEqCountP (f x) (e x)).symm

lemma addGt_40 {p q : (zMod T → ι → F) → Prop} (h : subalgebraInProof_7 s fun x => adjoinEqTop (p x)) (h' : subalgebraInProof_7 s' fun x => adjoinEqTop (q x)) :
    subalgebraInProof_7 (s + s') fun x => adjoinEqTop (p x ∧ q x) := by
  exact submoduleArg (matrixIdentity_25 h h') le_rfl fun x => submoduleEqMul _ _

lemma subalgebraGtProd {J : Type} [Fintype J] {Θ : J → (zMod T → ι → F) → submoduleInProof_3} (h : ∀ j, subalgebraInProof_7 s (Θ j)) :
    subalgebraInProof_7 (card J * s) fun x => ∏ j, Θ j x := by
  have key : ∀ S : Finset J, subalgebraInProof_7 (#S * s) fun x => ∏ j ∈ S, Θ j x := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact submoduleArg (matrixInProof_12.loc (oneGt (ι := ι) (s := 0))) (by simp) fun x => by simp
    | insert j S hj ih =>
      exact submoduleArg (matrixIdentity_25 (h j) ih) (by rw [card_insert_of_notMem hj]; nlinarith)
        fun x => prod_insert hj
  simpa using key univ

lemma cardGt_8 {J : Type} [Fintype J] {p : J → (zMod T → ι → F) → Prop} (h : ∀ j, subalgebraInProof_7 s fun x => adjoinEqTop (p j x)) :
    subalgebraInProof_7 (card J * s) fun x => adjoinEqTop (∀ j, p j x) := by
  exact submoduleArg (subalgebraGtProd h) le_rfl fun x => submoduleEqProd _

lemma subalgebraInProof_81 {p : (ι → F) → Prop} (h : submoduleInProof_14 s fun x => adjoinEqTop (p x)) :
    subalgebraInProof_7 s fun x : zMod T → ι → F => adjoinEqTop (∀ g, p (x g)) := by
  exact submoduleArg (matrixInProof_12.loc h) le_rfl fun x => submoduleEqProd _

lemma addGt_33 {p : (zMod T × ι → F) → Prop} (h : submoduleInProof_14 s fun x => adjoinEqTop (p x)) :
    subalgebraInProof_7 s fun x : zMod T → ι → F => adjoinEqTop (∀ g, p fun q => x (g + q.1) q.2) := by
  exact submoduleArg (prodGt_3 h) le_rfl fun x => submoduleEqProd _

def powersetSingle (f : zMod T → ℕ) (S : Finset (Fin T)) (g : zMod T) : ℕ :=
  ∑ U ∈ S.powerset, f (g + ∑ i ∈ U, Pi.single i 1)

omit [Val] in
lemma powersetSingleIdentity_2 (f : zMod T → ℕ) (g : zMod T) : powersetSingle f ∅ g = f g := by
  simp [powersetSingle]

omit [Val] in
lemma powersetSingleIdentity (f : zMod T → ℕ) {S : Finset (Fin T)} {i : Fin T} (hi : i ∉ S) (g : zMod T) :
    powersetSingle f (insert i S) g = powersetSingle f S g + powersetSingle f S (g + Pi.single i 1) := by
  unfold powersetSingle
  rw [sum_powerset_insert hi]
  congr 1
  refine sum_congr rfl fun U hU => ?_
  have : i ∉ U := fun h => hi (mem_powerset.1 hU h)
  rw [sum_insert this, add_assoc]

omit [Val] in
lemma powersetSingleEqSum (f : zMod T → ℕ) (g : zMod T) : powersetSingle f univ g = ∑ g', f g' := by
  unfold powersetSingle
  rw [powerset_univ]
  have hinj : Function.Injective fun U : Finset (Fin T) => g + ∑ i ∈ U, (Pi.single i 1 : zMod T) := by
    intro U U' hU
    have h2 := add_left_cancel hU
    ext j
    have := congrFun h2 j
    simp only [Finset.sum_apply, Pi.single_apply, sum_ite_eq', eq_comm (a := j)] at this
    by_cases a : j ∈ U <;> by_cases b : j ∈ U' <;> simp_all
  have hbij : Function.Bijective fun U : Finset (Fin T) => g + ∑ i ∈ U, (Pi.single i 1 : zMod T) :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by simp⟩
  exact Fintype.sum_bijective _ hbij _ _ fun _ => rfl

lemma powersetSingleGt {w : ℕ} (S : Finset (Fin T)) : ∀ {ι : Type} [Nonempty ι] {a o : (ι → F) → Fin w → F},
    (∀ i, CompCondition (a · i)) → (∀ i, CompCondition (o · i)) → subalgebraInProof_7 (#S * (7 * w + 1) + w) fun x : zMod T → ι → F =>
      adjoinEqTop (∀ g, normedFieldEqNorm (o (x g)) = powersetSingle (fun g => normedFieldEqNorm (a (x g))) S g) := by
  induction S using Finset.induction_on with
  | empty =>
    intro ι _ a o ha ho
    refine submoduleArg (subalgebraInProof_81 (submoduleGt_8 ho ha)) (by simp) fun x => propextExactsEq ?_
    simp only [powersetSingleIdentity_2]
    exact forall_congr' fun g => injectiveInProof.eq_iff
  | insert i S hi ih =>
    intro ι _ a o ha ho
    have h1 := ih (ι := ι ⊕ Fin w) (a := fun y => a fun j => y (.inl j)) (o := fun y k => y (.inr k))
      (fun k => (ha k).supportEqAlgebraMap _) (fun k => CompCondition.existsArithmeticAbelianHeights _)
    have h2 := addGt_33 (T := T) (submoduleGtAdd w (ι := zMod T × (ι ⊕ Fin w))
      (a := fun y k => y (0, .inr k)) (b := fun y k => y (Pi.single i 1, .inr k))
      (c := fun y k => o (fun j => y (0, .inl j)) k) (ci := fun _ => 0)
      (fun k => CompCondition.existsArithmeticAbelianHeights _) (fun k => CompCondition.existsArithmeticAbelianHeights _) (fun k => (ho k).supportEqAlgebraMap _) (CompCondition.const 0))
    refine submoduleArg (cardGt_7 (q := fun x => ∀ g, normedFieldEqNorm (o (x g)) = powersetSingle (fun g => normedFieldEqNorm (a (x g))) (insert i S) g)
      (addGt_40 h1 h2) (fun x g => valuationLeOne w (powersetSingle (fun g => normedFieldEqNorm (a (x g))) S g)) ?_)
      (by rw [card_insert_of_notMem hi, Fintype.card_fin]; ring_nf; omega) fun _ => rfl
    intro x b
    simp only [Sum.elim_inl, Sum.elim_inr, add_zero, ZMod.val_zero]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨funext fun g => aIdentity_2 (h1 g), fun g => ?_⟩
      rw [h2 g, powersetSingleIdentity _ hi, h1, h1]
    · rintro ⟨rfl, hq⟩
      have hlt : ∀ g, powersetSingle (fun g => normedFieldEqNorm (a (x g))) S g < 2 ^ w := fun g => by
        have h3 := hq g
        rw [powersetSingleIdentity _ hi] at h3
        have := powStrictBound (o (x g))
        omega
      refine ⟨fun g => kIdentity (hlt g), fun g => ?_⟩
      rw [kIdentity (hlt _), kIdentity (hlt _), ← powersetSingleIdentity _ hi, hq]

lemma sumGt_26 [Nonempty ι] {w : ℕ} {a o : (ι → F) → Fin w → F} (ha : ∀ i, CompCondition (a · i)) (ho : ∀ i, CompCondition (o · i)) :
    subalgebraInProof_7 (T * (7 * w + 1) + w) fun x : zMod T → ι → F => adjoinEqTop (∀ g, normedFieldEqNorm (o (x g)) = ∑ g', normedFieldEqNorm (a (x g'))) := by
  exact submoduleArg (powersetSingleGt univ ha ho) (by simp) fun x => propextExactsEq (forall_congr' fun g => by rw [powersetSingleEqSum])

variable {C : Type} [Fintype C] {r v w : ℕ}

omit [Val] in
lemma sumIdentity_296 (vr : C → Fin r) (n : C → ℕ) (j : Fin r) :
    ∑ k : {k // k ≤ j}, ∑ c : {c // vr c = k.1}, n c = ∑ c with vr c ≤ j, n c := by
  rw [← sum_fiberwise_of_maps_to (s := {c | vr c ≤ j}) (t := {k | k ≤ j}) (g := vr) (by simp)]
  rw [sum_subtype ({k | k ≤ j} : Finset (Fin r)) (p := fun k => k ≤ j) (by simp)]
  refine sum_congr rfl fun k _ => (sum_subtype _ (fun c => ?_) n).symm
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ k.2, h⟩⟩

lemma submoduleGtSum_4 [Nonempty ι] (vr : C → Fin r) {y : (ι → F) → C → Fin v → F} {o : (ι → F) → Fin r → Fin w → F}
    (hy : ∀ c i, CompCondition (y · c i)) (ho : ∀ k i, CompCondition (o · k i)) : submoduleInProof_14 (1000 * (card C * (v + 1) + r * (w + 1))) fun x =>
      adjoinEqTop (∀ k, normedFieldEqNorm (o x k) = ∑ c : {c // vr c = k}, normedFieldEqNorm (y x c)) := by
  have hk : ∀ k : Fin r, submoduleInProof_14 (1000 * (card {c // vr c = k} * (v + 1) + w + 1))
      fun x => adjoinEqTop (normedFieldEqNorm (o x k) = ∑ c : {c // vr c = k}, normedFieldEqNorm (y x c)) := fun k =>
    submoduleGtSum_2 (J := {c // vr c = k}) (a := fun x c => y x c.1) (o := fun x => o x k) (fun c i => hy c i)
      (fun i => ho k i)
  have hC : ∑ k : Fin r, card {c // vr c = k} = card C := by
    rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv vr)]
  refine submoduleInProof_14.mono (submoduleInProof_14.prodMemCard hk) ?_ fun x => (submoduleEqProd _).symm
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← sum_mul, hC]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring_nf; omega

lemma submoduleGtSum_6 [Nonempty ι] (vr : C → Fin r) {y : (ι → F) → C → Fin v → F} {o : (ι → F) → Fin r → Fin w → F}
    (hy : ∀ c i, CompCondition (y · c i)) (ho : ∀ k i, CompCondition (o · k i)) :
    submoduleInProof_14 (1000 * (card C * (v + 1) + r * (r + 3) * (w + 1))) fun x =>
      adjoinEqTop (∀ j, normedFieldEqNorm (o x j) = ∑ c with vr c ≤ j, normedFieldEqNorm (y x c)) := by
  have hf := submoduleGtSum_4 vr (ι := ι ⊕ (Fin r × Fin w)) (v := v) (w := w)
    (y := fun (x : ι ⊕ (Fin r × Fin w) → F) c i => y (fun j => x (.inl j)) c i)
    (o := fun (x : ι ⊕ (Fin r × Fin w) → F) (k : Fin r) (i : Fin w) => x (.inr (k, i))) (fun c i => (hy c i).supportEqAlgebraMap _) (fun k i => CompCondition.existsArithmeticAbelianHeights _)
  have ht : ∀ j : Fin r, submoduleInProof_14 (1000 * (r * (w + 1) + w + 1)) fun x : ι ⊕ (Fin r × Fin w) → F =>
      adjoinEqTop (normedFieldEqNorm (fun i => o (fun l => x (.inl l)) j i) = ∑ k : {k // k ≤ j}, normedFieldEqNorm fun i => x (.inr (k.1, i))) := fun j =>
    submoduleInProof_27 (submoduleGtSum_2 (ι := ι ⊕ (Fin r × Fin w)) (J := {k // k ≤ j}) (v := w) (w := w)
      (a := fun (x : ι ⊕ (Fin r × Fin w) → F) (k : {k // k ≤ j}) (i : Fin w) => x (.inr (k.1, i)))
      (o := fun (x : ι ⊕ (Fin r × Fin w) → F) i => o (fun l => x (.inl l)) j i) (fun k i => CompCondition.existsArithmeticAbelianHeights _) (fun i => (ho j i).supportEqAlgebraMap _))
      (by have := Fintype.card_subtype_le (fun k : Fin r => k ≤ j); simp only [Fintype.card_fin] at this; nlinarith)
  refine submoduleInProof_27 (submoduleGt_6 (q := fun x => ∀ j, normedFieldEqNorm (o x j) = ∑ c with vr c ≤ j, normedFieldEqNorm (y x c)) (submoduleGt_3 hf (submoduleGt ht))
    (fun x p => valuationLeOne w (∑ c : {c // vr c = p.1}, normedFieldEqNorm (y x c)) p.2) ?_) (by simp only [Fintype.card_prod, Fintype.card_fin]; ring_nf; omega)
  intro x b
  simp only [Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨funext fun p => congrFun (aIdentity_2 (h1 p.1)) p.2, fun j => ?_⟩
    rw [h2 j, ← sumIdentity_296 vr (fun c => normedFieldEqNorm (y x c)) j]
    exact sum_congr rfl fun k _ => h1 k.1
  · rintro ⟨rfl, hq⟩
    have hlt : ∀ k, ∑ c : {c // vr c = k}, normedFieldEqNorm (y x c) < 2 ^ w := fun k => by
      have h3 : ∑ c : {c // vr c = k}, normedFieldEqNorm (y x c) ≤ ∑ c with vr c ≤ k, normedFieldEqNorm (y x c) := by
        rw [← sumIdentity_296 vr (fun c => normedFieldEqNorm (y x c)) k]
        exact single_le_sum (f := fun k' : {k' // k' ≤ k} => ∑ c : {c // vr c = k'.1}, normedFieldEqNorm (y x c))
          (fun _ _ => Nat.zero_le _) (mem_univ ⟨k, le_rfl⟩)
      have := powStrictBound (o x k)
      rw [hq k] at this
      omega
    refine ⟨fun k => kIdentity (hlt k), fun j => ?_⟩
    rw [hq j, ← sumIdentity_296 vr (fun c => normedFieldEqNorm (y x c)) j]
    exact sum_congr rfl fun k _ => (kIdentity (hlt k.1)).symm

lemma sumGt_14 [Nonempty ι] (vr : C → Fin r) {y : (ι → F) → C → Fin v → F} {o : (ι → F) → Fin r → Fin w → F}
    (hy : ∀ c i, CompCondition (y · c i)) (ho : ∀ k i, CompCondition (o · k i)) :
    subalgebraInProof_7 (1000 * (card C * (v + 1) + r * (T + r + 4) * (w + 1))) fun x : zMod T → ι → F =>
      adjoinEqTop (∀ j g, normedFieldEqNorm (o (x g) j) = ∑ g', ∑ c with vr c ≤ j, normedFieldEqNorm (y (x g') c)) := by
  have hl := subalgebraInProof_81 (T := T) (submoduleGtSum_6 vr (ι := ι ⊕ (Fin r × Fin w))
    (v := v) (w := w) (y := fun (x : ι ⊕ (Fin r × Fin w) → F) c i => y (fun j => x (.inl j)) c i)
    (o := fun (x : ι ⊕ (Fin r × Fin w) → F) (j : Fin r) (i : Fin w) => x (.inr (j, i)))
    (fun c i => (hy c i).supportEqAlgebraMap _) (fun k i => CompCondition.existsArithmeticAbelianHeights _))
  have ht := cardGt_8 (T := T) fun j : Fin r => sumGt_26 (ι := ι ⊕ (Fin r × Fin w)) (T := T) (w := w)
    (a := fun (x : ι ⊕ (Fin r × Fin w) → F) (i : Fin w) => x (.inr (j, i)))
    (o := fun (x : ι ⊕ (Fin r × Fin w) → F) (i : Fin w) => o (fun k => x (.inl k)) j i) (fun i => CompCondition.existsArithmeticAbelianHeights _)
    (fun i => (ho j i).supportEqAlgebraMap _)
  refine submoduleArg (cardGt_7 (q := fun x => ∀ j g, normedFieldEqNorm (o (x g) j) = ∑ g', ∑ c with vr c ≤ j, normedFieldEqNorm (y (x g') c))
    (addGt_40 hl ht) (fun x g p => valuationLeOne w (∑ c with vr c ≤ p.1, normedFieldEqNorm (y (x g) c)) p.2) ?_)
    (by simp only [Fintype.card_prod, Fintype.card_fin]; ring_nf; omega) fun _ => rfl
  intro x b
  simp only [Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨funext fun g => funext fun p => congrFun (aIdentity_2 (h1 g p.1)) p.2, fun j g => ?_⟩
    rw [h2 j g]
    exact sum_congr rfl fun g' _ => h1 g' j
  · rintro ⟨rfl, hq⟩
    have hlt : ∀ g j, ∑ c with vr c ≤ j, normedFieldEqNorm (y (x g) c) < 2 ^ w := fun g j => by
      have h3 := single_le_sum (f := fun g' => ∑ c with vr c ≤ j, normedFieldEqNorm (y (x g') c))
        (fun _ _ => Nat.zero_le _) (mem_univ g)
      have := powStrictBound (o (x g) j)
      rw [hq j g] at this
      omega
    refine ⟨fun g j => kIdentity (hlt g j), fun j g => ?_⟩
    rw [hq j g]
    exact sum_congr rfl fun g' _ => (kIdentity (hlt g' j)).symm

end
end ArithmeticProofFramework.DyadicCycleBound.NormedAddCommGroupNormedSpace_2
