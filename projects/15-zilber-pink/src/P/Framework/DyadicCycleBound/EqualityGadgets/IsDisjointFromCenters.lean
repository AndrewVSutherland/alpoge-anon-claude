module
public import P.Framework.DyadicCycleBound.EqualityGadgets.ComapEqValuation
public import P.Framework.DyadicCycleBound.EqualityGadgets.ExtendSupp

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.matrixAddSubgroup
open Finset hPowIdentity_7 Classical
open W (F)
open Comp (CompCondition)
open Fintype (card)
noncomputable section
set_option linter.unusedSectionVars false
variable [Val] {D i x w s : ℕ} {p : AddMonoidAlgebraData} {ι : Type}

def addSubgroupInProof_41 (y : Bool → addSubgroupInProof x w → F) (t : Bool × addSubgroupInProof x w → F) : Fin 4 → addSubgroupInProof x w → F :=
  ![y false, fun q => t (false, q), y true, fun q => t (true, q)]

def submoduleInProof_371 (S : subalgebraInProof_3 D i p x w s) (c : Fin (x + 1)) (b : Bool) (θ : Unit × Fin w → F) (y : addSubgroupInProof x w → F)
    (f₁ : addSubgroupInProof c w → F) (t₁ : addSubgroupInProof (x + 1 - c) w → F) (t : Bool × addSubgroupInProof x w → F) : submoduleInProof_3 :=
  cond b (S.P c 2 (fun k => θ ((), k)) y f₁ t₁) (∑ f₀, ∑ t₀, S.P c 0 (fun k => θ ((), k)) y f₀ t₀ *
    S.P c 1 (fun k => θ ((), k)) (fun q => t (false, q)) f₀ t₁ *
    S.P c 3 (fun k => θ ((), k)) (fun q => t (true, q)) f₁ t₀)

def submoduleInProof_479 (S : subalgebraInProof_3 D i p x w s) (h b : Bool) (z y : addSubgroupInProof x w → F) (t : Bool × addSubgroupInProof x w → F) : submoduleInProof_3 :=
  cond b (adjoinEqTop (z = y)) (S.G h ![y, fun q => t (false, q), z, fun q => t (true, q)])

variable (S : subalgebraInProof_3 D i p x w s)

lemma subgroupGtSubmodule_2 [Nonempty ι] (hs : w ≤ s) (c : Fin (x + 1)) (b : Bool) {θ : (ι → F) → Unit × Fin w → F}
    {y : (ι → F) → addSubgroupInProof x w → F} {f₁ : (ι → F) → addSubgroupInProof c w → F} {t₁ : (ι → F) → addSubgroupInProof (x + 1 - c) w → F}
    {t : (ι → F) → Bool × addSubgroupInProof x w → F} (hθ : ∀ k, CompCondition (θ · k)) (hy : ∀ k, CompCondition (y · k)) (hf : ∀ k, CompCondition (f₁ · k))
    (ht₁ : ∀ k, CompCondition (t₁ · k)) (ht : ∀ k, CompCondition (t · k)) :
    subgroupInProof_3 D i ((x + 4) * s) fun u => submoduleInProof_371 S c b (θ u) (y u) (f₁ u) (t₁ u) (t u) := by
  cases b
  · have hΨ : subgroupInProof_3 D i (s + s + s) fun v : (ι ⊕ addSubgroupInProof c w) ⊕ addSubgroupInProof (x + 1 - c) w → F =>
        S.P c 0 (fun k => θ (fun j => v (.inl (.inl j))) ((), k)) (y fun j => v (.inl (.inl j)))
          (fun q => v (.inl (.inr q))) (fun q => v (.inr q)) *
        S.P c 1 (fun k => θ (fun j => v (.inl (.inl j))) ((), k)) (fun q => t (fun j => v (.inl (.inl j))) (false, q))
          (fun q => v (.inl (.inr q))) (t₁ fun j => v (.inl (.inl j))) *
        S.P c 3 (fun k => θ (fun j => v (.inl (.inl j))) ((), k)) (fun q => t (fun j => v (.inl (.inl j))) (true, q))
          (f₁ fun j => v (.inl (.inl j))) (fun q => v (.inr q)) :=
      ((S.addSubgroupInProof_23 c 0 (fun k => (hθ ((), k)).supportEqAlgebraMap _) (fun k => (hy k).supportEqAlgebraMap _) (fun q => CompCondition.existsArithmeticAbelianHeights _) fun q => CompCondition.existsArithmeticAbelianHeights _).mul
        (S.addSubgroupInProof_23 c 1 (fun k => (hθ ((), k)).supportEqAlgebraMap _) (fun k => (ht (false, k)).supportEqAlgebraMap _) (fun q => CompCondition.existsArithmeticAbelianHeights _)
          fun k => (ht₁ k).supportEqAlgebraMap _)).mul
        (S.addSubgroupInProof_23 c 3 (fun k => (hθ ((), k)).supportEqAlgebraMap _) (fun k => (ht (true, k)).supportEqAlgebraMap _) (fun k => (hf k).supportEqAlgebraMap _)
          fun q => CompCondition.existsArithmeticAbelianHeights _)
    refine hΨ.mprInProof.mprInProof.mono ?_ fun u => rfl
    simp only [addSubgroupInProof, Fintype.card_prod, Fintype.card_fin]
    have : c * w + (x + 1 - c) * w = (x + 1) * w := by rw [← add_mul]; congr 1; omega
    nlinarith [Nat.mul_le_mul_left (x + 1) hs]
  · exact (S.addSubgroupInProof_23 c 2 (fun k => hθ ((), k)) hy hf ht₁).mono (by nlinarith) fun u => rfl

lemma subgroupGtSubmodule (hs : w ≤ s) (h b : Bool) {z y : (ι → F) → addSubgroupInProof x w → F} {t : (ι → F) → Bool × addSubgroupInProof x w → F}
    (hz : ∀ k, CompCondition (z · k)) (hy : ∀ k, CompCondition (y · k)) (ht : ∀ k, CompCondition (t · k)) :
    subgroupInProof_3 D i ((x + 4) * s) fun u => submoduleInProof_479 S h b (z u) (y u) (t u) := by
  cases b
  · refine (S.subgroupGt h (X := fun u => ![y u, fun q => t u (false, q), z u, fun q => t u (true, q)]) fun v k => ?_).mono
      (by nlinarith) fun u => rfl
    fin_cases v
    exacts [hy k, ht (false, k), hz k, ht (true, k)]
  · exact (subgroupInProof_3.fderivBound (submoduleGt_8 hz hy)).mono (by simp only [addSubgroupInProof, Fintype.card_prod, Fintype.card_fin]; nlinarith) fun u => rfl

lemma submoduleEqAddSubgroup_3 (c : Fin (x + 1)) (y : Bool → addSubgroupInProof x w → F) (t : Bool × addSubgroupInProof x w → F) :
    ∑ θ, ∑ f₁, ∑ t₁, ∏ b, submoduleInProof_371 S c b θ (y b) f₁ t₁ t = hat S.P c (addSubgroupInProof_41 y t) := by
  simp only [hat, Fintype.prod_bool, submoduleInProof_371, Bool.cond_true, Bool.cond_false, Finset.mul_sum]
  refine Fintype.sum_equiv ((Equiv.uniqueProd (Fin w) Unit).arrowCongr (Equiv.refl F)) _ _ fun θ => ?_
  conv_lhs => enter [2, f₁]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f₀ _ => Finset.sum_congr rfl fun f₁ _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t₀ _ => Finset.sum_congr rfl fun t₁ _ => ?_
  show _ = S.P c 0 (fun k => θ ((), k)) (y false) f₀ t₀ * S.P c 1 (fun k => θ ((), k)) (fun q => t (false, q)) f₀ t₁ *
    S.P c 2 (fun k => θ ((), k)) (y true) f₁ t₁ * S.P c 3 (fun k => θ ((), k)) (fun q => t (true, q)) f₁ t₀
  ring

lemma submoduleEqAddSubgroup_5 (h : Bool) (y : Bool → addSubgroupInProof x w → F) (t : Bool × addSubgroupInProof x w → F) :
    ∑ z, ∏ b, submoduleInProof_479 S h b z (y b) t = S.G h (addSubgroupInProof_41 y t) := by
  simp only [Fintype.prod_bool, submoduleInProof_479, Bool.cond_true, Bool.cond_false, sumIdentity_4]
  rfl

def idealInclusion (c : Fin (x + 1)) (h : Bool) : Fin (x + 2) := cond h ⟨c, by omega⟩ ⟨x + 1 - c, by omega⟩
def idealInclusionIsDisjointFrom (c : Fin (x + 1)) (q : Bool × Fin (x + 2)) : F := adjoinEqTop (idealInclusion c q.1 = q.2)
def IsDisjointFromCenters (m : Bool × Fin (x + 2) → F) (σ : submoduleInProof_7 x w → F) : Prop := ∀ q : submoduleInProof_7 x w, m (q.1, q.2.1) = 0 → σ q = 0
def depInProof_11 (c : Fin (x + 1)) (q : addSubgroupInProof c w) : submoduleInProof_7 x w := (true, ⟨idealInclusion c true, q⟩)
def submoduleInProof_422 (c : Fin (x + 1)) (q : addSubgroupInProof (x + 1 - c) w) : submoduleInProof_7 x w := (false, ⟨idealInclusion c false, q⟩)

lemma elimEqCard_2 (c : Fin (x + 1)) (H : (addSubgroupInProof c w → F) → (addSubgroupInProof (x + 1 - c) w → F) → submoduleInProof_3) :
    ∑ σ : submoduleInProof_7 x w → F, adjoinEqTop (IsDisjointFromCenters (idealInclusionIsDisjointFrom c) σ) * H (fun q => σ (depInProof_11 c q)) (fun q => σ (submoduleInProof_422 c q)) =
      ∑ f, ∑ t, H f t := by
  have hp : (Sum.elim (depInProof_11 (w := w) c) (submoduleInProof_422 c)).Injective := by
    rintro (k | k) (k' | k') e <;> simp_all [depInProof_11, submoduleInProof_422] <;> exact eq_of_heq (Sigma.mk.inj e).2
  have key : ∀ σ : submoduleInProof_7 x w → F,
      IsDisjointFromCenters (idealInclusionIsDisjointFrom c) σ ↔ ∀ q, (¬ ∃ a, Sum.elim (depInProof_11 c) (submoduleInProof_422 c) a = q) → σ q = 0 := by
    refine fun σ => forall_congr' fun q => imp_congr ?_ Iff.rfl
    rw [idealInclusionIsDisjointFrom, iffR, not_iff_not]
    obtain ⟨h, c', k⟩ := q
    dsimp only
    constructor
    · rintro rfl
      cases h
      · exact ⟨.inr k, rfl⟩
      · exact ⟨.inl k, rfl⟩
    · rintro ⟨a | a, e⟩ <;> cases e <;> rfl
  calc _ = ∑ σ : submoduleInProof_7 x w → F, adjoinEqTop (∀ q, (¬ ∃ a, Sum.elim (depInProof_11 c) (submoduleInProof_422 c) a = q) → σ q = 0) *
        (fun g : addSubgroupInProof c w ⊕ addSubgroupInProof (x + 1 - c) w → F => H (fun q => g (.inl q)) fun q => g (.inr q))
          fun a => σ (Sum.elim (depInProof_11 c) (submoduleInProof_422 c) a) :=
        Finset.sum_congr rfl fun σ _ => by rw [propextExactsEq (key σ)]; rfl
    _ = ∑ g : addSubgroupInProof c w ⊕ addSubgroupInProof (x + 1 - c) w → F, H (fun q => g (.inl q)) fun q => g (.inr q) := 
        rangeIdentity_6 (0 : F) _ hp fun g : addSubgroupInProof c w ⊕ addSubgroupInProof (x + 1 - c) w → F => H (fun q => g (.inl q)) fun q => g (.inr q)
    _ = _ := by rw [inlEqSum]; rfl
lemma isDisjointFromCentersEqR (r : submoduleInProof_3) : ∑ σ : submoduleInProof_7 x w → F, adjoinEqTop (IsDisjointFromCenters 0 σ) * r = r := by
  calc ∑ σ : submoduleInProof_7 x w → F, adjoinEqTop (IsDisjointFromCenters 0 σ) * r = ∑ σ : submoduleInProof_7 x w → F, adjoinEqTop (σ = 0) * r :=
        Finset.sum_congr rfl fun σ _ => by
          rw [propextExactsEq (show IsDisjointFromCenters 0 σ ↔ σ = 0 from ⟨fun h => funext fun q => h q rfl, fun h q _ => by simp [h]⟩)]
    _ = r := sumIdentity_4 0 fun _ => r
lemma cardLeAdd_13 : card (submoduleInProof_7 x w) ≤ 2 * ((x + 2) * ((x + 2) * w)) := by
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma]
  gcongr
  calc ∑ c : Fin (x + 2), card (addSubgroupInProof c w) ≤ ∑ _c : Fin (x + 2), (x + 2) * w :=
        Finset.sum_le_sum fun c _ => by simp only [addSubgroupInProof, Fintype.card_prod, Fintype.card_fin]; gcongr; exact c.2.le
    _ = _ := by simp

def elimLast_2 : Fin (x + 1) ⊕ Bool → (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F :=
  Sum.elim (fun c => Sum.elim (elimInProof_36 none fun _ : Unit => Fin.last x) (idealInclusionIsDisjointFrom c))
    fun h => Sum.elim (elimInProof_36 (some h) Fin.castSucc) 0
lemma aIdentity_87 {A B : Type} {a a' : A → F} {b b' : B → F} (h : Sum.elim a b = Sum.elim a' b') : a = a' ∧ b = b' := ⟨funext fun q => congrFun h (.inl q), funext fun q => congrFun h (.inr q)⟩
lemma elimLast : (elimLast_2 (x := x)).Injective := by
  rintro (c | h) (c' | h') e <;> simp only [elimLast_2, Sum.elim_inl, Sum.elim_inr] at e <;> obtain ⟨e1, e2⟩ := aIdentity_87 e
  · have h1 := congrFun e2 (true, idealInclusion c true)
    simp only [idealInclusionIsDisjointFrom, oneIdentity_4] at h1
    have h2 := pIff_2.1 h1.symm
    simp only [idealInclusion, Bool.cond_true, Fin.mk.injEq] at h2
    exact congrArg Sum.inl (Fin.ext h2.symm)
  · exact absurd (tIdentity_4 e1) (by simp)
  · exact absurd (tIdentity_4 e1) (by simp)
  · exact congrArg Sum.inr (Option.some_injective _ (tIdentity_4 e1))

def submoduleInProof_511 (b : Bool) (u : (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F) (θ : (Bool ⊕ Fin (x + 1)) × Fin w → F)
    (y : addSubgroupInProof x w → F) (σ : submoduleInProof_7 x w → F) (t : Bool × addSubgroupInProof x w → F) : submoduleInProof_3 :=
  adjoinEqTop (IsLeftCondition (fun j => u (.inl j)) θ) * adjoinEqTop (IsDisjointFromCenters (fun j => u (.inr j)) σ) * comapEqValuation elimLast_2 u
    (Sum.elim (fun c => submoduleInProof_371 S c b (inrInProof_2 (fun _ => Fin.last x) θ) y (fun q => σ (depInProof_11 c q)) (fun q => σ (submoduleInProof_422 c q)) t)
      fun h => submoduleInProof_479 S h b (inrInProof_2 Fin.castSucc θ) y t)

lemma inlEqElimLast {b u θ y σ t} (h : submoduleInProof_511 S b u θ y σ t ≠ 0) :
    IsLeftCondition (fun j => u (.inl j)) θ ∧ IsDisjointFromCenters (fun j => u (.inr j)) σ ∧ ∃ m, u = elimLast_2 m := by
  unfold submoduleInProof_511 at h
  exact ⟨prodIdentityIndep (left_ne_zero_of_mul (left_ne_zero_of_mul h)), prodIdentityIndep (right_ne_zero_of_mul (left_ne_zero_of_mul h)),
    aEqMaskSubmodule (right_ne_zero_of_mul h)⟩

variable (y : Bool → addSubgroupInProof x w → F) (σ : Bool → submoduleInProof_7 x w → F) (t : Bool × addSubgroupInProof x w → F)
lemma submoduleEqIsDisjointFromCenters_2 (c) : ∑ θ, ∏ b, submoduleInProof_511 S b (elimLast_2 (.inl c)) θ (y b) (σ b) t =
    (∏ b, adjoinEqTop (IsDisjointFromCenters (idealInclusionIsDisjointFrom c) (σ b))) *
      ∑ θ, ∏ b, submoduleInProof_371 S c b θ (y b) (fun q => σ b (depInProof_11 c q)) (fun q => σ b (submoduleInProof_422 c q)) t := by
  have he : (fun _ : Unit => Fin.last x).Injective := fun _ _ _ => rfl
  rw [← elimEqSum (w := w) none he fun z => ∏ b, submoduleInProof_371 S c b z (y b) (fun q => σ b (depInProof_11 c q)) (fun q => σ b (submoduleInProof_422 c q)) t,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun θ _ => ?_
  have e : ∀ b, submoduleInProof_511 S b (elimLast_2 (.inl c)) θ (y b) (σ b) t = adjoinEqTop (IsLeftCondition (elimInProof_36 none fun _ : Unit => Fin.last x) θ) *
      adjoinEqTop (IsDisjointFromCenters (idealInclusionIsDisjointFrom c) (σ b)) *
        submoduleInProof_371 S c b (inrInProof_2 (fun _ => Fin.last x) θ) (y b) (fun q => σ b (depInProof_11 c q)) (fun q => σ b (submoduleInProof_422 c q)) t := by
    intro b; rw [submoduleInProof_511, maskSubmoduleIdentity elimLast]; rfl
  have hJImpl : (adjoinEqTop (IsLeftCondition (elimInProof_36 none fun _ : Unit => Fin.last x) θ) : submoduleInProof_3) =
      adjoinEqTop (IsLeftCondition (elimInProof_36 none fun _ : Unit => Fin.last x) θ) * adjoinEqTop (IsLeftCondition (elimInProof_36 none fun _ : Unit => Fin.last x) θ) := by
    rw [mulIdentity_11, and_self]
  simp only [e, Fintype.prod_bool]
  conv_rhs => rw [hJImpl]
  ring
lemma submoduleEqIsDisjointFromCenters (h) : ∑ θ, ∏ b, submoduleInProof_511 S b (elimLast_2 (.inr h)) θ (y b) (σ b) t =
    (∏ b, adjoinEqTop (IsDisjointFromCenters 0 (σ b))) * S.G h (addSubgroupInProof_41 y t) := by
  rw [← submoduleEqAddSubgroup_5, ← elimEqSum (w := w) (some h) (Fin.castSucc_injective x) fun z => ∏ b, submoduleInProof_479 S h b z (y b) t,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun θ _ => ?_
  have e : ∀ b, submoduleInProof_511 S b (elimLast_2 (.inr h)) θ (y b) (σ b) t = adjoinEqTop (IsLeftCondition (elimInProof_36 (some h) Fin.castSucc) θ) *
      adjoinEqTop (IsDisjointFromCenters 0 (σ b)) * submoduleInProof_479 S h b (inrInProof_2 Fin.castSucc θ) (y b) t := by
    intro b; rw [submoduleInProof_511, maskSubmoduleIdentity elimLast]; rfl
  have hJImpl : (adjoinEqTop (IsLeftCondition (elimInProof_36 (some h) Fin.castSucc) θ) : submoduleInProof_3) =
      adjoinEqTop (IsLeftCondition (elimInProof_36 (some h) Fin.castSucc) θ) * adjoinEqTop (IsLeftCondition (elimInProof_36 (some h) Fin.castSucc) θ) := by
    rw [mulIdentity_11, and_self]
  simp only [e, Fintype.prod_bool]
  conv_rhs => rw [hJImpl]
  ring

lemma submoduleEqElim_9 (m) : ∑ θ, ∑ σ, ∏ b, submoduleInProof_511 S b (elimLast_2 m) θ (y b) σ t =
    m.elim (hat S.P · (addSubgroupInProof_41 y t)) (S.G · (addSubgroupInProof_41 y t)) := by
  rw [Finset.sum_comm]
  rcases m with c | h
  · have e : ∀ σ₀ : submoduleInProof_7 x w → F, ∑ θ, ∏ b, submoduleInProof_511 S b (elimLast_2 (.inl c)) θ (y b) σ₀ t = adjoinEqTop (IsDisjointFromCenters (idealInclusionIsDisjointFrom c) σ₀) *
        ∑ θ, ∏ b, submoduleInProof_371 S c b θ (y b) (fun q => σ₀ (depInProof_11 c q)) (fun q => σ₀ (submoduleInProof_422 c q)) t := fun σ₀ => by
      rw [submoduleEqIsDisjointFromCenters_2 S y (fun _ => σ₀) t c, Fintype.prod_bool, mulIdentity_11, and_self]
    rw [Finset.sum_congr rfl fun σ₀ _ => e σ₀, elimEqCard_2 c fun f t₁ => ∑ θ, ∏ b, submoduleInProof_371 S c b θ (y b) f t₁ t,
      Sum.elim_inl, ← submoduleEqAddSubgroup_3]
    exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
  · have e : ∀ σ₀ : submoduleInProof_7 x w → F, ∑ θ, ∏ b, submoduleInProof_511 S b (elimLast_2 (.inr h)) θ (y b) σ₀ t =
        adjoinEqTop (IsDisjointFromCenters 0 σ₀) * S.G h (addSubgroupInProof_41 y t) := fun σ₀ => by
      rw [submoduleEqIsDisjointFromCenters S y (fun _ => σ₀) t h, Fintype.prod_bool, mulIdentity_11, and_self]
    rw [Finset.sum_congr rfl fun σ₀ _ => e σ₀, isDisjointFromCentersEqR, Sum.elim_inr]

abbrev addSubgroupSubmodule_2 (x w : ℕ) (h : Bool) : Bool × (addSubgroupInProof x w ⊕ submoduleInProof_7 x w) ⊕ Bool × addSubgroupInProof x w → Bool :=
  Sum.elim (fun q => q.2.elim (fun _ => false) fun r => !q.1 && r.1 == h) fun q => q.1 == h

lemma cutOutInWeightGtIsDisjointFrom (h : Bool) (m : Bool × Fin (x + 2) → F) :
    CutOutInWeightImpl (addSubgroupSubmodule_2 x w h) 0 fun Y => ∏ b, adjoinEqTop (IsDisjointFromCenters m fun q => Y (.inl (b, .inr q))) := by
  refine (CutOutInWeightImpl.inlMemInr (b := fun _ => 0) fun b => ?_).mono (by simp)
  refine CutOutInWeightImpl.congr ((CutOutInWeightImpl.inlMemInr (b := fun _ => 0) fun q : submoduleInProof_7 x w =>
    CutOutInWeightImpl.detLog (T := fun Y => adjoinEqTop (m (q.1, q.2.1) = 0 → Y (.inl (b, .inr q)) = 0))
      (addSubgroupSubmodule_2 x w h (.inl (b, .inr q))) fun Y Y' e => by simp only [e _ rfl]).mono (by simp)) fun Y => ?_
  rw [prodIdentity]; rfl

lemma cutOutInWeightGtSubmodule_4 (h : Bool) (c : Fin (x + 1)) : CutOutInWeightImpl (addSubgroupSubmodule_2 x w h) ((x + 1 - idealInclusion c h) * w + w) fun Y =>
    ∑ θ, ∏ b, submoduleInProof_371 S c b θ (fun q => Y (.inl (b, .inl q))) (fun q => Y (.inl (b, .inr (depInProof_11 c q))))
      (fun q => Y (.inl (b, .inr (submoduleInProof_422 c q)))) fun q => Y (.inr q) := by
  refine (cutOutInWeightGtSum (b := (↑x + 1 - ↑↑(idealInclusion c h)) * ↑w) fun θ => ?_).mono (by simp)
  have B := cutOutInWeightGtR (sd := addSubgroupSubmodule_2 x w h) (fun q => .inl (true, .inl q)) (fun q => .inl (true, .inr (depInProof_11 c q)))
    (fun q => .inl (true, .inr (submoduleInProof_422 c q))) false (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    fun a b d => S.P c 2 (fun k => θ ((), k)) a b d
  cases h
  · have A := fun f₀ : addSubgroupInProof c w → F =>
      (cutOutInWeightGt_3 (sd := addSubgroupSubmodule_2 x w false) (fun q => .inr (false, q)) (fun q => .inl (false, .inr (submoduleInProof_422 c q))) true
        (fun _ => rfl) (fun _ => rfl) fun a d => S.P c 1 (fun k => θ ((), k)) a f₀ d).mul
      (cutOutInWeightGtR (sd := addSubgroupSubmodule_2 x w false) (fun q => .inl (false, .inl q)) (fun q => .inr (true, q))
        (fun q => .inl (false, .inr (depInProof_11 c q))) false (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        fun a b d => ∑ t₀ : addSubgroupInProof (x + 1 - c) w → F, S.P c 0 (fun k => θ ((), k)) a f₀ t₀ * S.P c 3 (fun k => θ ((), k)) b d t₀)
    refine CutOutInWeightImpl.congr (((cutOutInWeightGtSum A).mul B).mono ?_) fun Y => ?_
    · simp only [idealInclusion, Bool.cond_false, addSubgroupInProof, Fintype.card_prod, Fintype.card_fin]
      push_cast [Nat.cast_sub (show (c : ℕ) ≤ x + 1 by omega)]
      exact le_of_eq (by ring)
    · simp only [Fintype.prod_bool, submoduleInProof_371, Bool.cond_true, Bool.cond_false, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun f₀ _ => Finset.sum_congr rfl fun t₀ _ => by ring
  · have A := fun t₀ : addSubgroupInProof (x + 1 - c) w → F =>
      (cutOutInWeightGt_3 (sd := addSubgroupSubmodule_2 x w true) (fun q => .inr (true, q)) (fun q => .inl (false, .inr (depInProof_11 c q))) true
        (fun _ => rfl) (fun _ => rfl) fun a d => S.P c 3 (fun k => θ ((), k)) a d t₀).mul
      (cutOutInWeightGtR (sd := addSubgroupSubmodule_2 x w true) (fun q => .inl (false, .inl q)) (fun q => .inr (false, q))
        (fun q => .inl (false, .inr (submoduleInProof_422 c q))) false (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        fun a b d => ∑ f₀ : addSubgroupInProof c w → F, S.P c 0 (fun k => θ ((), k)) a f₀ t₀ * S.P c 1 (fun k => θ ((), k)) b f₀ d)
    refine CutOutInWeightImpl.congr (((cutOutInWeightGtSum A).mul B).mono ?_) fun Y => ?_
    · simp only [idealInclusion, Bool.cond_true, addSubgroupInProof, Fintype.card_prod, Fintype.card_fin]
      push_cast [Nat.cast_sub (show (c : ℕ) ≤ x + 1 by omega)]
      exact le_of_eq (by ring)
    · simp only [Fintype.prod_bool, submoduleInProof_371, Bool.cond_true, Bool.cond_false, Finset.mul_sum, Finset.sum_mul]
      conv_rhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun f₀ _ => Finset.sum_congr rfl fun t₀ _ => by ring

lemma cutOutInWeightGtAddSubgroup (h : Bool) (G : (Fin 4 → addSubgroupInProof x w → F) → submoduleInProof_3) : CutOutInWeightImpl (addSubgroupSubmodule_2 x w h) (x * w) fun Y =>
    G (addSubgroupInProof_41 (fun b q => Y (.inl (b, .inl q))) fun q => Y (.inr q)) := by
  refine (CutOutInWeightImpl.congr (cutOutInWeightGt_2 (T := fun u Y => G (addSubgroupInProof_41 (fun b q => Y (.inl (b, .inl q)))
      fun q => if q.1 = h then u q.2 else Y (.inr q))) (fun q : addSubgroupInProof x w => .inr (h, q)) true (by simp [addSubgroupSubmodule_2])
      fun u => CutOutInWeightImpl.detLog false fun Y Y' e => ?_) fun Y => ?_).mono (by simp [addSubgroupInProof])
  · have e1 : (fun b q => Y (.inl (b, .inl q))) = fun b q => Y' (.inl (b, .inl q)) :=
      funext₂ fun b q => e _ rfl
    have e2 : (fun q : Bool × addSubgroupInProof x w => if q.1 = h then u q.2 else Y (.inr q)) =
        fun q => if q.1 = h then u q.2 else Y' (.inr q) :=
      funext fun q => by
        by_cases hq : q.1 = h
        · simp [hq]
        · simp only [hq, ↓reduceIte]; exact e _ (by simp [addSubgroupSubmodule_2, hq])
    simp only [e1, e2]
  · congr 2
    funext q
    split_ifs with hq
    · subst hq; rfl
    · rfl

lemma subgroupGtSubmodule_5 [Nonempty ι] (hs : w ≤ s) (b : Bool) {u : (ι → F) → (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F}
    {θ : (ι → F) → (Bool ⊕ Fin (x + 1)) × Fin w → F} {y : (ι → F) → addSubgroupInProof x w → F} {σ : (ι → F) → submoduleInProof_7 x w → F}
    {t : (ι → F) → Bool × addSubgroupInProof x w → F} (hu : ∀ k, CompCondition (u · k)) (hθ : ∀ k, CompCondition (θ · k)) (hy : ∀ k, CompCondition (y · k))
    (hσ : ∀ k, CompCondition (σ · k)) (ht : ∀ k, CompCondition (t · k)) :
    subgroupInProof_3 D i (1000 * (x + 2) ^ 2 * (s + 1)) fun z => submoduleInProof_511 S b (u z) (θ z) (y z) (σ z) (t z) := by
  refine (((subgroupGt_2 (a := fun z j => u z (.inl j)) (fun k => hu _) hθ).mul
    (subgroupInProof_3.fderivBound (submoduleGt fun q : submoduleInProof_7 x w => submoduleGt_2 (hu (.inr (q.1, q.2.1))) (hσ q) (hu (.inr (q.1, q.2.1)))
      fun a b _ => a = 0 → b = 0))).mul (subgroupGtMaskSubmodule (s := (x + 4) * s) (maskSubmodule := elimLast_2) hu fun m => ?_)).mono ?_ fun z => rfl
  · rcases m with c | h
    · exact subgroupGtSubmodule_2 S hs c b (fun k => hθ (.inr (Fin.last x), k.2)) hy (fun k => hσ _) (fun k => hσ _) ht
    · exact subgroupGtSubmodule S hs h b (fun k => hθ (.inr k.1.castSucc, k.2)) hy ht
  · have := cardLeAdd_13 (x := x) (w := w)
    simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_fin, Fintype.card_prod] at this ⊢
    generalize Fintype.card ((c : Fin (x + 2)) × addSubgroupInProof c w) = K at this ⊢
    nlinarith [Nat.mul_le_mul_left ((x + 2) * (x + 2)) hs, Nat.mul_le_mul_left (x + 3) hs, Nat.zero_le (x * x * s),
      Nat.zero_le (x * s), Nat.zero_le (x * x)]

lemma oneBound_178 (c : Fin (x + 1)) (h : Bool) : wt (fun c' => idealInclusionIsDisjointFrom c (h, c')) ≤ 1 := by
  refine Finset.card_le_one.2 fun a ha b hb => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, idealInclusionIsDisjointFrom, pIff_2] at ha hb
  exact ha.symm.trans hb

private lemma submoduleIdentity_186 {c θ y f₁ t₁ t} :
    submoduleInProof_371 S c true θ y f₁ t₁ t = S.P c 2 (fun k => θ ((), k)) y f₁ t₁ := (rfl)
private lemma submoduleIdentity_143 {h z y t} : submoduleInProof_479 S h true z y t = adjoinEqTop (z = y) := (rfl)
private lemma submoduleIdentity_182 {u θ y σ t t'} : submoduleInProof_511 S true u θ y σ t = submoduleInProof_511 S true u θ y σ t' := by
  simp only [submoduleInProof_511, submoduleIdentity_186, submoduleIdentity_143]

include S in
theorem inlGtInl (hs : w ≤ s) : AddSubgroupSubmoduleCondition_3 D i p x w (1000 * (x + 2) ^ 2 * (s + 1)) := by
  have G : ∀ b, subgroupInProof_3 D i (1000 * (x + 2) ^ 2 * (s + 1)) fun v : (((Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2)) ⊕
      (Bool ⊕ Fin (x + 1)) × Fin w) ⊕ (addSubgroupInProof x w ⊕ submoduleInProof_7 x w) ⊕ Bool × addSubgroupInProof x w → F =>
      submoduleInProof_511 S b (fun j => v (.inl (.inl j))) (fun j => v (.inl (.inr j))) (fun q => v (.inr (.inl (.inl q))))
        (fun q => v (.inr (.inl (.inr q)))) fun q => v (.inr (.inr q)) :=
    fun b => subgroupGtSubmodule_5 S hs b (fun _ => CompCondition.existsArithmeticAbelianHeights _) (fun _ => CompCondition.existsArithmeticAbelianHeights _) (fun _ => CompCondition.existsArithmeticAbelianHeights _) (fun _ => CompCondition.existsArithmeticAbelianHeights _)
      fun _ => CompCondition.existsArithmeticAbelianHeights _
  refine ⟨fun b v => submoduleInProof_511 S b (fun j => v (.inl (.inl j))) (fun j => v (.inl (.inr j))) (fun q => v (.inr (.inl (.inl q))))
    (fun q => v (.inr (.inl (.inr q)))) fun q => v (.inr (.inr q)), fun b => (G b).1, fun b v => (G b).2 v,
    fun u y t t' => submoduleIdentity_182 S, fun b a m θ y σ t hA => ?_, fun y t => ?_, fun h a m => ?_⟩
  · change submoduleInProof_511 S b (Sum.elim a m) θ y σ t ≠ 0 at hA
    obtain ⟨hJImpl, hD, finsuppAntidiagIffDegree, hmo⟩ := inlEqElimLast S hA
    refine ⟨fun j k hj => hJImpl (j, k) (.inl hj), fun h c k hm => hD (h, ⟨c, k⟩) hm, ?_⟩
    rcases finsuppAntidiagIffDegree with c | h <;> obtain ⟨rfl, rfl⟩ := aIdentity_87 hmo
    · exact ⟨oneBound_178 c, by rw [elimEqZero_3]; omega, by rw [elimIdentity_10 none (fun _ _ _ => rfl), elimEqZero_3]; simp⟩
    · exact ⟨fun _ => by simp [wt], by rw [elimEqOne], by rw [elimIdentity_10 (some h) (Fin.castSucc_injective x), elimEqOne]; simp⟩
  · have hI : (y false = y true ∧ ∀ k, t (false, k) = t (true, k)) ↔ (addSubgroupInProof_41 y t 0 = addSubgroupInProof_41 y t 2 ∧ addSubgroupInProof_41 y t 1 = addSubgroupInProof_41 y t 3) :=
      ⟨fun ⟨h1, h2⟩ => ⟨h1, funext h2⟩, fun ⟨h1, h2⟩ => ⟨h1, congrFun h2⟩⟩
    rw [propext hI]
    refine (congrArg (ConstVarSaturationData D i p _) (funext fun st => ?_)).mpr (S.triImpl (addSubgroupInProof_41 y t))
    calc _ = ∑ a, ∑ m, adjoinEqTop (InlCondition_2 a st) * ∑ θ, ∑ σ, ∏ b, submoduleInProof_511 S b (Sum.elim a m) θ (y b) σ t :=
          Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]; rfl
      _ = ∑ u : (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F,
          adjoinEqTop (InlCondition_2 (fun j => u (.inl j)) st) * ∑ θ, ∑ σ, ∏ b, submoduleInProof_511 S b u θ (y b) σ t :=
          (inlEqSum fun u => adjoinEqTop (InlCondition_2 (fun j => u (.inl j)) st) * ∑ θ, ∑ σ, ∏ b, submoduleInProof_511 S b u θ (y b) σ t).symm
      _ = ∑ finsuppAntidiagIffDegree, adjoinEqTop (InlCondition_2 (fun j => elimLast_2 finsuppAntidiagIffDegree (.inl j)) st) * ∑ θ, ∑ σ, ∏ b, submoduleInProof_511 S b (elimLast_2 finsuppAntidiagIffDegree) θ (y b) σ t :=
          sumEqMaskSubmodule elimLast fun u hu => by
            obtain ⟨θ, -, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hu)
            obtain ⟨σ, -, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
            obtain ⟨-, -, finsuppAntidiagIffDegree, hmo⟩ := inlEqElimLast S (Finset.prod_ne_zero_iff.1 h2 true (Finset.mem_univ _))
            exact ⟨finsuppAntidiagIffDegree, hmo⟩
      _ = ∑ c, adjoinEqTop (none = st) * hat S.P c (addSubgroupInProof_41 y t) + ∑ h, adjoinEqTop (some h = st) * S.G h (addSubgroupInProof_41 y t) := by
          rw [Fintype.sum_sum_type]
          congr 1
          · refine Finset.sum_congr rfl fun c _ => ?_
            rw [submoduleEqElim_9]
            exact congrArg (· * _) (propextExactsEq (elimIff_3 (t := none) (e := fun _ : Unit => Fin.last x)))
          · refine Finset.sum_congr rfl fun h _ => ?_
            rw [submoduleEqElim_9]
            exact congrArg (· * _) (propextExactsEq (elimIff_3 (t := some h) (e := Fin.castSucc)))
      _ = _ := sumEqElim_2 st _ _
  · by_cases hu : ∃ finsuppAntidiagIffDegree, Sum.elim a m = elimLast_2 finsuppAntidiagIffDegree
    · obtain ⟨c | h', hmo⟩ := hu <;> obtain ⟨rfl, rfl⟩ := aIdentity_87 hmo
      · refine CutOutInWeightImpl.congr (((cutOutInWeightGtIsDisjointFrom h (idealInclusionIsDisjointFrom c)).mul (cutOutInWeightGtSubmodule_4 S h c)).mono ?_) fun Y =>
          submoduleEqIsDisjointFromCenters_2 S (fun b q => Y (.inl (b, .inl q))) (fun b q => Y (.inl (b, .inr q))) (fun q => Y (.inr q)) c
        have e : (∑ c' : Fin (x + 2), if idealInclusionIsDisjointFrom c (h, c') = 1 then ((c' : ℕ) * w : ℝ) else 0) = (idealInclusion c h : ℕ) * w := by
          simp only [idealInclusionIsDisjointFrom, pIff_2]
          rw [Finset.sum_ite_eq]
          simp
        rw [e]
        exact le_of_eq (by ring)
      · refine CutOutInWeightImpl.congr (((cutOutInWeightGtIsDisjointFrom h 0).mul (cutOutInWeightGtAddSubgroup h (S.G h'))).mono ?_) fun Y =>
          submoduleEqIsDisjointFromCenters S (fun b q => Y (.inl (b, .inl q))) (fun b q => Y (.inl (b, .inr q))) (fun q => Y (.inr q)) h'
        simp
    · refine CutOutInWeightImpl.congr CutOutInWeightImpl.aevalIff fun Y => Finset.sum_eq_zero fun θ _ => Finset.prod_eq_zero (Finset.mem_univ true) ?_
      by_contra hNeInProof
      exact hu (inlEqElimLast S hNeInProof).2.2

end
end ArithmeticProofFramework.DyadicCycleBound.matrixAddSubgroup
