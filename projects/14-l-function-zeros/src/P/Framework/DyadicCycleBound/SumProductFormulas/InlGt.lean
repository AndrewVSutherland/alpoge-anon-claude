module
public import P.Framework.DyadicCycleBound.SumProductFormulas.OwnBoth
public import P.Framework.DyadicCycleBound.SortingByKeys.InlIdentityInlCondition

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace CompUnusedVariablesTheory_2
variable [Val] {J J' submoduleSubmonoidEnd P Y W₀ W₁ : Type} [Fintype J] [Fintype J']

def equivFinInProof_3 (j : J') : ℕ := Fintype.equivFin J' j

lemma equivFinLtCard_2 (j : J') : equivFinInProof_3 j < card J' := by
  exact (Fintype.equivFin J' j).2
lemma iEqJ_8 {i j : J'} (h : equivFinInProof_3 i = equivFinInProof_3 j) : i = j := by
  exact (Fintype.equivFin J').injective (Fin.ext h)
lemma equivFinEqN {n : ℕ} (h : n < card J') : ∃ j : J', equivFinInProof_3 j = n := by
  exact ⟨(Fintype.equivFin J').symm ⟨n, h⟩, by simp [equivFinInProof_3]⟩

def elimCond_4 (cd : ℕ → submoduleSubmonoidEnd → F) (S : J → Prop) (j : J) : Bool ⊕ submoduleSubmonoidEnd → F :=
  Sum.elim (fun b => cond b (adjoinEqTop (S j)) 0) (cd (finrankLeMinpoly S j))
def elimCond_3 (cd : ℕ → submoduleSubmonoidEnd → F) (S : J → Prop) (j : J') : Bool ⊕ submoduleSubmonoidEnd → F :=
  Sum.elim (fun b => cond b (adjoinEqTop (equivFinInProof_3 j < distBound_5 S)) 1) (cd (equivFinInProof_3 j))
def ElimCondInlCondition (cd : ℕ → submoduleSubmonoidEnd → F) (c : J → Bool ⊕ submoduleSubmonoidEnd → F) (c' : J' → Bool ⊕ submoduleSubmonoidEnd → F) : Prop :=
  c = elimCond_4 cd (fun j => c j (.inl true) = 1) ∧ c' = elimCond_3 cd fun j => c j (.inl true) = 1
def ElimInlCondition_2 (c : J → Bool ⊕ submoduleSubmonoidEnd → F) (c' : J' → Bool ⊕ submoduleSubmonoidEnd → F) (v : J → Y) (v' : J' → Y) : Prop :=
  InlIdentityInlCondition (fun i => Sum.elim c c' i (.inl true) = 1) (fun i => Sum.elim c c' i (.inl false))
    (fun i k => Sum.elim c c' i (.inr k)) (Sum.elim v v')

variable {cd : ℕ → submoduleSubmonoidEnd → F} {S : J → Prop}

lemma inlIffElimCond (c : J → Bool ⊕ submoduleSubmonoidEnd → F) (c' : J' → Bool ⊕ submoduleSubmonoidEnd → F) :
    ElimCondInlCondition cd c c' ∧ (∀ j, c j (.inl true) = 1 ↔ S j) ↔ c = elimCond_4 cd S ∧ c' = elimCond_3 cd S := by
  have key : ∀ c : J → Bool ⊕ submoduleSubmonoidEnd → F, (∀ j, c j (.inl true) = 1 ↔ S j) → (fun j => c j (.inl true) = 1) = S :=
    fun c h => funext fun j => propext (h j)
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rw [key c h3] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨rfl, rfl⟩
    have h3 : ∀ j, elimCond_4 cd S j (.inl true) = 1 ↔ S j := fun j => by simp [elimCond_4, pIdentity_11]
    exact ⟨⟨by rw [key _ h3], by rw [key _ h3]⟩, h3⟩

lemma iffElimCondEquivFin (hS : distBound_5 S ≤ card J') (hcd : ∀ a < card J', ∀ b < card J', cd a = cd b → a = b) (v : J → Y)
    (v' : J' → Y) : ElimInlCondition_2 (elimCond_4 cd S) (elimCond_3 cd S) v v' ↔ ∀ j j', S j → finrankLeMinpoly S j = equivFinInProof_3 j' → v j = v' j' := by
  have act : ∀ q : Prop, (adjoinEqTop q : F) = 1 → q := fun q h => by rwa [pIdentity_11] at h
  have hN : ∀ j, S j → finrankLeMinpoly S j < card J' := fun j hj => (cardLtCardEquivFinLt hj).trans_le hS
  constructor
  · intro H j j' hj e
    obtain ⟨i, -, ht, hr, hvImpl, -⟩ := H (.inl j) (show (adjoinEqTop (S j) : F) = 1 from oneIdentity_2 hj)
    rcases i with i | i
    · exact (hr rfl).elim
    · have ht' : cd (finrankLeMinpoly S j) = cd (equivFinInProof_3 i) := ht
      obtain rfl : i = j' := iEqJ_8 ((hcd _ (hN j hj) _ (equivFinLtCard_2 i) ht').symm.trans e)
      exact hvImpl
  · intro H i hi
    rcases i with j | j'
    · have hj : S j := act (S j) hi
      obtain ⟨j', hj'⟩ := equivFinEqN (hN j hj)
      refine ⟨.inr j', show (adjoinEqTop (equivFinInProof_3 j' < distBound_5 S) : F) = 1 from oneIdentity_2 (hj' ▸ cardLtCardEquivFinLt hj),
        show cd (finrankLeMinpoly S j) = cd (equivFinInProof_3 j') by rw [hj'], show (0 : F) ≠ 1 from zero_ne_one, H j j' hj hj'.symm, ?_⟩
      rintro (k | k) hk ht
      · have hk' : S k := act (S k) hk
        have ht' : cd (finrankLeMinpoly S j) = cd (finrankLeMinpoly S k) := ht
        exact .inl (congrArg _ (iEqJ hk' hj (hcd _ (hN j hj) _ (hN k hk') ht').symm))
      · have ht' : cd (finrankLeMinpoly S j) = cd (equivFinInProof_3 k) := ht
        exact .inr (congrArg _ (iEqJ_8 ((hcd _ (hN j hj) _ (equivFinLtCard_2 k) ht').symm.trans hj'.symm)))
    · obtain ⟨j, hj, e⟩ := nIdentity_5 (act (equivFinInProof_3 j' < distBound_5 S) hi)
      refine ⟨.inl j, show (adjoinEqTop (S j) : F) = 1 from oneIdentity_2 hj,
        show cd (equivFinInProof_3 j') = cd (finrankLeMinpoly S j) by rw [e], show (1 : F) ≠ 0 from one_ne_zero, (H j j' hj e).symm, ?_⟩
      rintro (k | k) hk ht
      · have hk' : S k := act (S k) hk
        have ht' : cd (equivFinInProof_3 j') = cd (finrankLeMinpoly S k) := ht
        exact .inr (congrArg _ (iEqJ hk' hj ((hcd _ (equivFinLtCard_2 j') _ (hN k hk') ht').symm.trans e.symm)))
      · have ht' : cd (equivFinInProof_3 j') = cd (equivFinInProof_3 k) := ht
        exact .inl (congrArg _ (iEqJ_8 (hcd _ (equivFinLtCard_2 j') _ (equivFinLtCard_2 k) ht').symm))

lemma equivFinIdentity_6 [Fintype Y] [Zero Y] (hS : distBound_5 S ≤ card J') (p : J → Y) (V : Y → submoduleInProof_3) :
    ∑ y : J' → Y, adjoinEqTop (∀ j j', S j → finrankLeMinpoly S j = equivFinInProof_3 j' → p j = y j') *
      ∏ j', (if equivFinInProof_3 j' < distBound_5 S then V (y j') else adjoinEqTop (y j' = 0)) = ∏ j, if S j then V (p j) else 1 := by
  have hQ : ∀ y : J' → Y, (∀ j j', S j → finrankLeMinpoly S j = equivFinInProof_3 j' → p j = y j') ↔
      ∀ j', ∀ j, canonicalHeights_9 S (equivFinInProof_3 j') = some j → p j = y j' := fun y => by
    simp only [canonicalHeightsIff]
    exact ⟨fun h j' j hj => h j j' hj.1 hj.2, fun h j j' hj e => h j' j ⟨hj, e⟩⟩
  have e1 : ∀ y : J' → Y, adjoinEqTop (∀ j j', S j → finrankLeMinpoly S j = equivFinInProof_3 j' → p j = y j') *
      ∏ j', (if equivFinInProof_3 j' < distBound_5 S then V (y j') else adjoinEqTop (y j' = 0)) =
      ∏ j', (adjoinEqTop (∀ j, canonicalHeights_9 S (equivFinInProof_3 j') = some j → p j = y j') *
        (if equivFinInProof_3 j' < distBound_5 S then V (y j') else adjoinEqTop (y j' = 0))) := fun y => by
    rw [propextExactsEq (hQ y), ← prodIdentity (fun j' => ∀ j, canonicalHeights_9 S (equivFinInProof_3 j') = some j → p j = y j'),
      ← Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl fun y _ => e1 y, sumIdentity_8 (X := fun _ : J' => Y) (fun j' y => adjoinEqTop (∀ j, canonicalHeights_9 S (equivFinInProof_3 j') = some j → p j = y) *
    (if equivFinInProof_3 j' < distBound_5 S then V y else adjoinEqTop (y = 0)))]
  rw [← elimEqProd_2 (fun j' : J' => canonicalHeights_9 S (equivFinInProof_3 j')) (fun j => if S j then V (p j) else 1) ?_]
  · refine Finset.prod_congr rfl fun j' _ => ?_
    rcases hn : canonicalHeights_9 S (equivFinInProof_3 j') with _ | j
    · have hc : ¬ equivFinInProof_3 j' < distBound_5 S := not_lt.2 (canonicalHeightsIffDistBound.1 hn)
      simp [hc, indepInProof_5]
    · obtain ⟨hj, e⟩ := canonicalHeightsIff.1 hn
      have hc : equivFinInProof_3 j' < distBound_5 S := e ▸ cardLtCardEquivFinLt hj
      have hi : ∀ y, (∀ j₀, some j = some j₀ → p j₀ = y) ↔ p j = y := fun y => by simp
      simp only [hc, ↓reduceIte, hi, sumEqCountP, Option.elim, hj]
  · intro j hj
    have hS' : S j := by by_contra h; exact hj (by simp [h])
    obtain ⟨j', hj'⟩ := equivFinEqN ((cardLtCardEquivFinLt hS').trans_le hS)
    refine ⟨j', canonicalHeightsIff.2 ⟨hS', hj'.symm⟩, fun i hi => iEqJ_8 ((canonicalHeightsIff.1 hi).2.symm.trans hj'.symm)⟩

def submoduleInProof_46 (recInl : (P ⊕ W₀ → F) → submoduleInProof_3) (a : F) (p : P → F) (w : W₀ → F) : submoduleInProof_3 :=
  if a = 1 then adjoinEqTop (w = 0) else recInl (Sum.elim p w)
def submoduleInProof_175 (recInl : (P ⊕ W₀ → F) → submoduleInProof_3) (a : F) (p : P → F) (w : W₀ → F) : submoduleInProof_3 :=
  if a = 1 then recInl (Sum.elim p w) else adjoinEqTop (p = 0 ∧ w = 0)

variable [Fintype P] [Fintype W₀] [Fintype W₁] [Fintype submoduleSubmonoidEnd]

lemma submoduleEqElim_4 (recInl : (P ⊕ W₀ → F) → submoduleInProof_3) {E : (W₀ → F) → submoduleInProof_3} (h : E 0 = 1) (s : Prop) [Decidable s]
    (p : P → F) :
    ∑ w, submoduleInProof_46 recInl (adjoinEqTop s) p w * E w = if s then 1 else ∑ w, recInl (Sum.elim p w) * E w := by
  by_cases hs : s
  · simp [submoduleInProof_46, hs, sumIdentity_4, h]
  · simp [submoduleInProof_46, hs]
lemma submoduleEqElim_2 (recInl : (P ⊕ W₀ → F) → submoduleInProof_3) {E : (W₀ → F) → submoduleInProof_3} (h : E 0 = 1) (s : Prop) [Decidable s]
    (p : P → F) :
    ∑ w, submoduleInProof_175 recInl (adjoinEqTop s) p w * E w = if s then ∑ w, recInl (Sum.elim p w) * E w else adjoinEqTop (p = 0) := by
  by_cases hs : s
  · simp [submoduleInProof_175, hs]
  · rw [valueEqZero_9 hs]
    simp only [submoduleInProof_175, hs, zero_ne_one, ↓reduceIte, ← mulIdentity_11, mul_assoc]
    rw [← Finset.mul_sum, sumIdentity_4, h, mul_one]

def inlGt (cd : ℕ → submoduleSubmonoidEnd → F) (R₀ : (P ⊕ W₀ → F) → submoduleInProof_3) (R₁ : (P ⊕ W₁ → F) → submoduleInProof_3) (S : J → Prop) (p : J → P → F)
    (c : J → Bool ⊕ submoduleSubmonoidEnd → F) (c' : J' → Bool ⊕ submoduleSubmonoidEnd → F) (y : J' → P → F) (w : J → W₀ → F) (w' : J' → W₁ → F) : submoduleInProof_3 :=
  adjoinEqTop (ElimCondInlCondition cd c c') * ((∏ j, adjoinEqTop (c j (.inl true) = 1 ↔ S j) * submoduleInProof_46 R₀ (c j (.inl true)) (p j) (w j)) *
    ∏ j', submoduleInProof_175 R₁ (c' j' (.inl true)) (y j') (w' j'))

theorem inlGtEqElim (hS : distBound_5 S ≤ card J') (hcd : ∀ a < card J', ∀ b < card J', cd a = cd b → a = b)
    (R₀ : (P ⊕ W₀ → F) → submoduleInProof_3) (R₁ : (P ⊕ W₁ → F) → submoduleInProof_3) {E₀ : (W₀ → F) → submoduleInProof_3} {E₁ : (W₁ → F) → submoduleInProof_3} (h₀ : E₀ 0 = 1)
    (h₁ : E₁ 0 = 1) {elimExtend : (P → F) → Y} (hp : elimExtend.Injective) (p : J → P → F) :
    ∑ c, ∑ c' : J' → Bool ⊕ submoduleSubmonoidEnd → F, ∑ y, ∑ w, ∑ w', inlGt cd R₀ R₁ S p c c' y w w' *
      (adjoinEqTop (ElimInlCondition_2 c c' (fun j => elimExtend (p j)) fun j => elimExtend (y j)) * ((∏ j, E₀ (w j)) * ∏ j, E₁ (w' j))) =
      ∏ j, if S j then ∑ w, R₁ (Sum.elim (p j) w) * E₁ w else ∑ w, R₀ (Sum.elim (p j) w) * E₀ w := by
  classical
  have hDistEqHcover : ∀ (c : J → Bool ⊕ submoduleSubmonoidEnd → F) (c' : J' → Bool ⊕ submoduleSubmonoidEnd → F) (y : J' → P → F) (w : J → W₀ → F)
      (w' : J' → W₁ → F), inlGt cd R₀ R₁ S p c c' y w w' = adjoinEqTop (c = elimCond_4 cd S) * adjoinEqTop (c' = elimCond_3 cd S) *
      ((∏ j, submoduleInProof_46 R₀ (c j (.inl true)) (p j) (w j)) * ∏ j', submoduleInProof_175 R₁ (c' j' (.inl true)) (y j') (w' j')) := by
    intro c c' y w w'
    have key : adjoinEqTop (ElimCondInlCondition cd c c') * adjoinEqTop (∀ j, c j (.inl true) = 1 ↔ S j) = (adjoinEqTop (c = elimCond_4 cd S) * adjoinEqTop (c' = elimCond_3 cd S) : submoduleInProof_3) := by
      rw [mulIdentity_11, propextExactsEq (inlIffElimCond c c'), ← mulIdentity_11]
    rw [inlGt, Finset.prod_mul_distrib, prodIdentity, ← key]
    ring
  rw [Finset.sum_eq_single (elimCond_4 cd S) (fun c _ hc => by simp [hDistEqHcover, hc]) (by simp),
    Finset.sum_eq_single (elimCond_3 cd S) (fun c _ hc => by simp [hDistEqHcover, hc]) (by simp)]
  simp only [hDistEqHcover, propextExactsEq (iffElimCondEquivFin hS hcd _ _), hp.eq_iff, oneIdentity_4, one_mul]
  simp only [elimCond_4, elimCond_3, Sum.elim_inl, Bool.cond_true]
  calc _ = ∑ y : J' → P → F, adjoinEqTop (∀ j j', S j → finrankLeMinpoly S j = equivFinInProof_3 j' → p j = y j') *
          ((∏ j, ∑ x, submoduleInProof_46 R₀ (adjoinEqTop (S j)) (p j) x * E₀ x) *
            ∏ j', ∑ x, submoduleInProof_175 R₁ (adjoinEqTop (equivFinInProof_3 j' < distBound_5 S)) (y j') x * E₁ x) := Finset.sum_congr rfl fun y _ => by
        rw [← sumIdentity_8 (X := fun _ : J => W₀ → F) (fun j x => submoduleInProof_46 R₀ (adjoinEqTop (S j)) (p j) x * E₀ x),
          ← sumIdentity_8 (X := fun _ : J' => W₁ → F) (fun j' x => submoduleInProof_175 R₁ (adjoinEqTop (equivFinInProof_3 j' < distBound_5 S)) (y j') x * E₁ x),
          Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w' _ => ?_
        simp only [Finset.prod_mul_distrib]
        ring
    _ = (∑ y : J' → P → F, adjoinEqTop (∀ j j', S j → finrankLeMinpoly S j = equivFinInProof_3 j' → p j = y j') *
          ∏ j', (if equivFinInProof_3 j' < distBound_5 S then ∑ w, R₁ (Sum.elim (y j') w) * E₁ w else adjoinEqTop (y j' = 0))) *
        ∏ j, (if S j then 1 else ∑ w, R₀ (Sum.elim (p j) w) * E₀ w) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [submoduleEqElim_4 R₀ h₀, submoduleEqElim_2 R₁ h₁]
      ring
    _ = _ := by
      have hs := equivFinIdentity_6 (J' := J') hS p (fun x => ∑ w, R₁ (Sum.elim x w) * E₁ w)
      rw [hs, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      split_ifs <;> simp

end CompUnusedVariablesTheory_2
end
end ArithmeticProofFramework.DyadicCycleBound
