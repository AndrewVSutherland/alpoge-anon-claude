module

public import P.Framework.DyadicCycleBound.SumProductFormulas.LowOrbitRangeActionData

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition)
open Fintype (card)
noncomputable section

lemma DepSubmoduleSubgroupEquivDepData.isomorphicImpl_2 {p : FrameFrameNormData} {k : ℕ} {X X' R : Type} [Fintype X] [Fintype X'] [Fintype R]
    {f : X → submoduleInProof_3} {lab : R → Option (ℕ × Bool)} {V : (R → F) → X → submoduleInProof_3} (H : DepSubmoduleSubgroupEquivDepData p k f lab V)
    (e : X' ≃ X) :
    DepSubmoduleSubgroupEquivDepData p k (fun x => f (e x)) lab fun κ x => V κ (e x) := by
  unfold DepSubmoduleSubgroupEquivDepData at H ⊢
  refine ⟨H.1, fun Q _ hQ L hL hn => ?_⟩
  have e1 : ∀ {M : Type} [AddCommMonoid M] (g : (Q → X) → M),
      ∑ y, g y = ∑ x : Q → X', g fun q => e (x q) := fun g =>
    (Fintype.sum_equiv (.piCongrRight fun _ => e) _ g fun _ => rfl).symm
  simpa only [e1, Equiv.symm_apply_apply] using H.2 Q hQ (fun y => L fun q => e.symm (y q))
    (fun _ => hL _) (by simpa only [e1, Equiv.symm_apply_apply])

namespace GetRightGetLeftTheory
variable {submoduleInProof_23 submoduleInProof_49 S inrInl subgroupInProof : Type} {l : ℕ}

abbrev ExplicitConstantsFormCarrier (S submoduleInProof_23 : Type) (l : ℕ) := Bool × S × zMod l ⊕ submoduleInProof_23 × zMod l

def name (nm : S → Option (submoduleInProof_23 ⊕ submoduleInProof_49)) : ExplicitConstantsFormCarrier S submoduleInProof_23 l → Option (submoduleInProof_23 ⊕ submoduleInProof_49) × zMod l :=
  Sum.elim (fun a => (cond a.1 (nm a.2.1) none, a.2.2)) fun a => (some (.inl a.1), a.2)

def pairIndicatorIdentity (v : S → submoduleInProof_6 l) (x : submoduleInProof_23 → submoduleInProof_6 l) : ExplicitConstantsFormCarrier S submoduleInProof_23 l → F :=
  Sum.elim (fun a => cond a.1 (v a.2.1 a.2.2) 0) fun a => x a.1 a.2

def DeductionImpl (nm : S → Option (submoduleInProof_23 ⊕ submoduleInProof_49)) (v : S → submoduleInProof_6 l) (x : submoduleInProof_23 → submoduleInProof_6 l) : Prop :=
  ∀ a b : ExplicitConstantsFormCarrier S submoduleInProof_23 l, name nm a = name nm b → pairIndicatorIdentity v x a = pairIndicatorIdentity v x b

lemma deductionGtElim (nm : S → Option (submoduleInProof_23 ⊕ submoduleInProof_49)) (x : submoduleInProof_23 → submoduleInProof_6 l) (y : submoduleInProof_49 → submoduleInProof_6 l) :
    DeductionImpl nm (fun s => (nm s).elim 0 (Sum.elim x y)) x := by
  rintro (⟨_ | _, s, p⟩ | ⟨o, p⟩) (⟨_ | _, t, q⟩ | ⟨o', q⟩) h <;> simp_all [name, pairIndicatorIdentity] <;>
    simp [← h.1]

lemma DeductionImpl.inlMemCone {nm : S → Option (submoduleInProof_23 ⊕ submoduleInProof_49)} {v : S → submoduleInProof_6 l} {x : submoduleInProof_23 → submoduleInProof_6 l} (h : DeductionImpl nm v x) :
    ∃ y : submoduleInProof_49 → submoduleInProof_6 l, (∀ t, (∀ s, nm s ≠ some (.inr t)) → y t = 0) ∧
      ∀ s, v s = (nm s).elim 0 (Sum.elim x y) := by
  refine ⟨fun t => if h : ∃ s, nm s = some (.inr t) then v h.choose else 0,
    fun t ht => dif_neg fun ⟨s, hs⟩ => ht s hs, fun s => funext fun p => ?_⟩
  rcases hs : nm s with _ | o | t
  · exact h (.inl (true, s, p)) (.inl (false, s, p)) (by simp [name, hs])
  · exact h (.inl (true, s, p)) (.inr (o, p)) (by simp [name, hs])
  · have hx : ∃ s, nm s = some (.inr t) := ⟨s, hs⟩
    simp only [Option.elim_some, Sum.elim_inr, dif_pos hx]
    exact h (.inl (true, s, p)) (.inl (true, hx.choose, p)) (by simp [name, hs, hx.choose_spec])

def encodeBound_2 (algebraMapInProof : Option submoduleInProof_23 → inrInl → F) (padicIntDistinct : Option submoduleInProof_49 → subgroupInProof → F) (n : Option (submoduleInProof_23 ⊕ submoduleInProof_49) × zMod l) :
    (inrInl ⊕ subgroupInProof) ⊕ Fin l → F :=
  Sum.elim (Sum.elim (algebraMapInProof (n.1.bind Sum.getLeft?)) (padicIntDistinct (n.1.bind Sum.getRight?))) n.2

lemma injectiveEncodeBound (algebraMapInProof : Option submoduleInProof_23 ↪ (inrInl → F)) (padicIntDistinct : Option submoduleInProof_49 ↪ (subgroupInProof → F)) :
    (encodeBound_2 (l := l) algebraMapInProof padicIntDistinct).Injective := by
  rintro ⟨a, p⟩ ⟨b, q⟩ h
  have h1 := algebraMapInProof.injective (funext fun k => congrFun h (.inl (.inl k)))
  have h2 := padicIntDistinct.injective (funext fun k => congrFun h (.inl (.inr k)))
  obtain rfl : p = q := funext fun k => congrFun h (.inr k)
  clear h
  rcases a with _ | a | a <;> rcases b with _ | b | b <;> simp_all

variable {matrixSubmodule_2 Ls submoduleInProof_25 : Type}

def submoduleInProof_425 (tg : matrixSubmodule_2 → submoduleInProof_25 → Option (submoduleInProof_23 ⊕ submoduleInProof_49 × Bool)) (s : matrixSubmodule_2 × submoduleInProof_25) : Option (submoduleInProof_23 ⊕ submoduleInProof_49) :=
  (tg s.1 s.2).map (Sum.map id Prod.fst)

lemma submoduleIffInr {tg : matrixSubmodule_2 → submoduleInProof_25 → Option (submoduleInProof_23 ⊕ submoduleInProof_49 × Bool)} {t : submoduleInProof_49} :
    (∀ s, submoduleInProof_425 tg s ≠ some (.inr t)) ↔ ∀ b j s, tg j s ≠ some (.inr (t, b)) := by
  refine ⟨fun h b j s e => h (j, s) (by simp [submoduleInProof_425, e]), fun h ⟨j, s⟩ e => ?_⟩
  rcases hj : tg j s with _ | o | ⟨t', b⟩ <;> simp [submoduleInProof_425, hj] at e
  exact h b j s (e ▸ hj)

lemma submoduleEqElim_5 (tg : matrixSubmodule_2 → submoduleInProof_25 → Option (submoduleInProof_23 ⊕ submoduleInProof_49 × Bool)) (x : submoduleInProof_23 → submoduleInProof_6 l) (y : submoduleInProof_49 → submoduleInProof_6 l)
    (j : matrixSubmodule_2) (s : submoduleInProof_25) :
    (submoduleInProof_425 tg (j, s)).elim 0 (Sum.elim x y) = (tg j s).elim 0 (Sum.elim x fun t => y t.1) := by
  simp only [submoduleInProof_425]
  rcases tg j s with _ | o | ⟨t, b⟩ <;> rfl

def cardLeN (w : matrixSubmodule_2 × (Ls ⊕ submoduleInProof_25 × zMod l) → F) (s : matrixSubmodule_2 × submoduleInProof_25) : submoduleInProof_6 l := fun p => w (s.1, .inr (s.2, p))

def combBoxCondition (leCiSupBddAboveRangeLe : matrixSubmodule_2 → Ls → F) (tg : matrixSubmodule_2 → submoduleInProof_25 → Option (submoduleInProof_23 ⊕ submoduleInProof_49 × Bool)) (x : submoduleInProof_23 → submoduleInProof_6 l)
    (w : matrixSubmodule_2 × (Ls ⊕ submoduleInProof_25 × zMod l) → F) : Prop :=
  (∀ k : matrixSubmodule_2 × Ls, w (k.1, .inl k.2) = leCiSupBddAboveRangeLe k.1 k.2) ∧ DeductionImpl (submoduleInProof_425 tg) (cardLeN w) x

lemma sumIdentity_167 [Fintype submoduleInProof_49] [Fintype matrixSubmodule_2] [Fintype Ls] [Fintype submoduleInProof_25]
    {E : (Ls ⊕ submoduleInProof_25 × zMod l → F) → submoduleInProof_3} {leCiSupBddAboveRangeLe : matrixSubmodule_2 → Ls → F} {tg : matrixSubmodule_2 → submoduleInProof_25 → Option (submoduleInProof_23 ⊕ submoduleInProof_49 × Bool)}
    {v : (submoduleInProof_23 → submoduleInProof_6 l) → submoduleInProof_3} (h : MatrixSubmoduleSubmoduleCondition E leCiSupBddAboveRangeLe tg v) (x : submoduleInProof_23 → submoduleInProof_6 l) :
    v x = ∑ w, adjoinEqTop (combBoxCondition leCiSupBddAboveRangeLe tg x w) * ∏ j, E fun i => w (j, i) := by
  rw [h.2.2 x]
  refine sumIdentity_68 (fun y k => Sum.elim (leCiSupBddAboveRangeLe k.1)
    (fun p => (tg k.1 p.1).elim 0 (Sum.elim x fun t => y t.1) p.2) k.2) ?_ ?_ ?_
  · intro y _
    refine ⟨⟨fun _ => rfl, ?_⟩, rfl⟩
    convert deductionGtElim (submoduleInProof_425 tg) x y using 1
    exact funext fun s => (submoduleEqElim_5 tg x y s.1 s.2).symm
  · intro a b ha hb he
    funext t
    by_cases ht : ∀ c j s, tg j s ≠ some (.inr (t, c))
    · rw [ha t ht, hb t ht]
    · push_neg at ht
      obtain ⟨c, j, s, hjs⟩ := ht
      exact funext fun p => by simpa [hjs] using congrFun he (j, .inr (s, p))
  · intro w hw
    obtain ⟨y, hy0, hy⟩ := hw.2.inlMemCone
    refine ⟨y, fun t ht => hy0 t (submoduleIffInr.2 ht), funext fun ⟨j, k⟩ => ?_⟩
    rcases k with a | ⟨s, p⟩
    · exact (hw.1 (j, a)).symm
    · have e := congrFun (hy (j, s)) p
      rw [submoduleEqElim_5] at e
      exact e.symm

abbrev ElimCondInlCondition (matrixSubmodule_2 Ls submoduleInProof_25 inrInl subgroupInProof : Type) := matrixSubmodule_2 × (Ls ⊕ submoduleInProof_25 × (inrInl ⊕ subgroupInProof ⊕ Unit))

def subInProof_69 (algebraMapInProof : Option submoduleInProof_23 → inrInl → F) (c : ElimCondInlCondition matrixSubmodule_2 Ls submoduleInProof_25 inrInl subgroupInProof → F) :
    ExplicitConstantsFormCarrier (matrixSubmodule_2 × submoduleInProof_25) submoduleInProof_23 l → (inrInl ⊕ subgroupInProof) ⊕ Fin l → F :=
  Sum.elim (fun a => Sum.elim (fun k => cond a.1 (c (a.2.1.1, .inr (a.2.1.2, k.map id .inl))) 0)
    a.2.2) fun a => Sum.elim (Sum.elim (algebraMapInProof (some a.1)) 0) a.2

lemma algebraMapEqEncodeBound {algebraMapInProof : Option submoduleInProof_23 → inrInl → F} {padicIntDistinct : Option submoduleInProof_49 → subgroupInProof → F} (h0 : algebraMapInProof none = 0)
    (h0Impl : padicIntDistinct none = 0) (leCiSupBddAboveRangeLe : matrixSubmodule_2 → Ls → F) (tg : matrixSubmodule_2 → submoduleInProof_25 → Option (submoduleInProof_23 ⊕ submoduleInProof_49 × Bool))
    (a : ExplicitConstantsFormCarrier (matrixSubmodule_2 × submoduleInProof_25) submoduleInProof_23 l) :
    subInProof_69 algebraMapInProof (elimAlgebraMap_3 algebraMapInProof padicIntDistinct leCiSupBddAboveRangeLe tg) a = encodeBound_2 algebraMapInProof padicIntDistinct (name (submoduleInProof_425 tg) a) := by
  rcases a with ⟨_ | _, ⟨j, s⟩, p⟩ | ⟨o, p⟩ <;> ext ((k | k) | k) <;>
    simp [subInProof_69, elimAlgebraMap_3, encodeBound_2, name, submoduleInProof_425, *] <;>
    rcases tg j s with _ | o | ⟨t, b⟩ <;> simp [*]

def MatrixSubmoduleInlCondition (algebraMapInProof : Option submoduleInProof_23 → inrInl → F) (c : ElimCondInlCondition matrixSubmodule_2 Ls submoduleInProof_25 inrInl subgroupInProof → F) (x : submoduleInProof_23 → submoduleInProof_6 l)
    (w : matrixSubmodule_2 × (Ls ⊕ submoduleInProof_25 × zMod l) → F) : Prop :=
  (∀ k : matrixSubmodule_2 × Ls, w (k.1, .inl k.2) = c (k.1, .inl k.2)) ∧
    ∀ a b : ExplicitConstantsFormCarrier (matrixSubmodule_2 × submoduleInProof_25) submoduleInProof_23 l, subInProof_69 algebraMapInProof c a = subInProof_69 algebraMapInProof c b → pairIndicatorIdentity (cardLeN w) x a = pairIndicatorIdentity (cardLeN w) x b

lemma algebraMapIff_25 {algebraMapInProof : Option submoduleInProof_23 ↪ (inrInl → F)} {padicIntDistinct : Option submoduleInProof_49 ↪ (subgroupInProof → F)} (h0 : algebraMapInProof none = 0)
    (h0Impl : padicIntDistinct none = 0) (leCiSupBddAboveRangeLe : matrixSubmodule_2 → Ls → F) (tg : matrixSubmodule_2 → submoduleInProof_25 → Option (submoduleInProof_23 ⊕ submoduleInProof_49 × Bool))
    (x : submoduleInProof_23 → submoduleInProof_6 l) (w : matrixSubmodule_2 × (Ls ⊕ submoduleInProof_25 × zMod l) → F) :
    MatrixSubmoduleInlCondition algebraMapInProof (elimAlgebraMap_3 algebraMapInProof padicIntDistinct leCiSupBddAboveRangeLe tg) x w ↔ combBoxCondition leCiSupBddAboveRangeLe tg x w := by
  simp [MatrixSubmoduleInlCondition, combBoxCondition, DeductionImpl, elimAlgebraMap_3, algebraMapEqEncodeBound h0 h0Impl, (injectiveEncodeBound algebraMapInProof padicIntDistinct).eq_iff]

lemma algebraMapGt_20 [Fintype submoduleInProof_23] [Fintype matrixSubmodule_2] [Fintype Ls] [Fintype submoduleInProof_25] [Fintype inrInl] [Fintype subgroupInProof]
    {ι : Type} {σ : ℕ} (algebraMapInProof : Option submoduleInProof_23 → inrInl → F) (rc : ElimCondInlCondition matrixSubmodule_2 Ls submoduleInProof_25 inrInl subgroupInProof → ι)
    (submatrixInProof : submoduleInProof_23 × zMod l → ι) (rw : matrixSubmodule_2 × (Ls ⊕ submoduleInProof_25 × zMod l) → ι)
    (hσ : card (ExplicitConstantsFormCarrier (matrixSubmodule_2 × submoduleInProof_25) submoduleInProof_23 l) ≤ 2 ^ σ) :
    SubmoduleValCondition (card (matrixSubmodule_2 × Ls) + 1000 * card (ExplicitConstantsFormCarrier (matrixSubmodule_2 × submoduleInProof_25) submoduleInProof_23 l) * (card inrInl + card subgroupInProof + l + 2) *
      (σ + 1) ^ 2)
      fun z : ι → F =>
        adjoinEqTop (MatrixSubmoduleInlCondition algebraMapInProof (fun k => z (rc k)) (fun o p => z (submatrixInProof (o, p))) fun k => z (rw k)) := by
  letI : Val := Val.aevalEqZero_2
  have hι : ∀ a : ExplicitConstantsFormCarrier (matrixSubmodule_2 × submoduleInProof_25) submoduleInProof_23 l, Nonempty ι := by
    rintro (⟨_, s, p⟩ | a)
    exacts [⟨rw (s.1, .inr (s.2, p))⟩, ⟨submatrixInProof a⟩]
  have hA := submoduleGt fun k : matrixSubmodule_2 × Ls => submoduleGt_2 (CompCondition.existsArithmeticAbelianHeights (rw (k.1, .inl k.2)))
    (CompCondition.existsArithmeticAbelianHeights (rc (k.1, .inl k.2))) (CompCondition.existsArithmeticAbelianHeights (rc (k.1, .inl k.2))) fun a b _ => a = b
  have hB := consMvPolynomial _ _ _ Unit σ (fun z a => subInProof_69 algebraMapInProof (fun k => z (rc k)) a)
    (fun z a _ => pairIndicatorIdentity (cardLeN fun k => z (rw k)) (fun o p => z (submatrixInProof (o, p))) a) hσ
    (fun a k => by
      haveI := hι a
      rcases a with ⟨_ | _, s, p⟩ | ⟨o, p⟩ <;> rcases k with (k | k) | k <;> dsimp [subInProof_69] <;>
        first | exact CompCondition.existsArithmeticAbelianHeights _ | exact CompCondition.const _)
    (fun a _ => by
      haveI := hι a
      rcases a with ⟨_ | _, s, p⟩ | ⟨o, p⟩ <;> dsimp [pairIndicatorIdentity, cardLeN] <;>
        first | exact CompCondition.existsArithmeticAbelianHeights _ | exact CompCondition.const _)
  refine submoduleInProof_40 (submoduleInProof_27 (submoduleGt_3 hA hB) ?_) fun z => propextExactsEq ?_
  · simp [add_assoc]
  · simp only [MatrixSubmoduleInlCondition, funext_iff, forall_const]

lemma cardBound_71 [Fintype submoduleInProof_23] [Fintype matrixSubmodule_2] [Fintype Ls] [Fintype submoduleInProof_25] :
    card (ExplicitConstantsFormCarrier (matrixSubmodule_2 × submoduleInProof_25) submoduleInProof_23 l) ≤ 2 * (card matrixSubmodule_2 * card (Ls ⊕ submoduleInProof_25 × zMod l) + card (submoduleInProof_23 × zMod l)) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
  nlinarith

lemma cardBound_217 [Fintype matrixSubmodule_2] [Fintype Ls] [Fintype submoduleInProof_25] (Λ : ℕ) :
    card (ElimCondInlCondition matrixSubmodule_2 Ls submoduleInProof_25 (Fin Λ) (Fin Λ)) ≤ card matrixSubmodule_2 * card (Ls ⊕ submoduleInProof_25 × zMod l) * (2 * Λ + 1) := by
  have hB : 1 ≤ card (zMod l) := Fintype.card_pos
  simp only [ElimCondInlCondition, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  nlinarith [Nat.zero_le (card matrixSubmodule_2 * card Ls * Λ),
    Nat.mul_le_mul_left (card matrixSubmodule_2 * card submoduleInProof_25 * (2 * Λ + 1)) hB]

lemma cardLePow [Fintype submoduleInProof_23] [Fintype matrixSubmodule_2] [Fintype Ls] [Fintype submoduleInProof_25] (Λ : ℕ) :
    card (ElimCondInlCondition matrixSubmodule_2 Ls submoduleInProof_25 (Fin Λ) (Fin Λ)) + (card (matrixSubmodule_2 × Ls) +
      1000 * card (ExplicitConstantsFormCarrier (matrixSubmodule_2 × submoduleInProof_25) submoduleInProof_23 l) * (Λ + Λ + l + 2) * (Λ + 1) ^ 2) ≤
      10 ^ 6 * (card matrixSubmodule_2 * card (Ls ⊕ submoduleInProof_25 × zMod l) + card (submoduleInProof_23 × zMod l) + 1) * (Λ + l + 1) ^ 3 := by
  have h1 := cardBound_217 (matrixSubmodule_2 := matrixSubmodule_2) (Ls := Ls) (submoduleInProof_25 := submoduleInProof_25) (l := l) Λ
  have h2 := cardBound_71 (matrixSubmodule_2 := matrixSubmodule_2) (Ls := Ls) (submoduleInProof_25 := submoduleInProof_25) (submoduleInProof_23 := submoduleInProof_23) (l := l)
  have h3 : card (matrixSubmodule_2 × Ls) ≤ card matrixSubmodule_2 * card (Ls ⊕ submoduleInProof_25 × zMod l) := by
    simp only [Fintype.card_prod, Fintype.card_sum]
    exact Nat.mul_le_mul_left _ (by omega)
  generalize card matrixSubmodule_2 * card (Ls ⊕ submoduleInProof_25 × zMod l) = A at *
  generalize card (submoduleInProof_23 × zMod l) = G at *
  have h4 : A * (2 * Λ + 2) ≤ (A + G + 1) * (3 * (Λ + l + 1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h5 : 1000 * card (ExplicitConstantsFormCarrier (matrixSubmodule_2 × submoduleInProof_25) submoduleInProof_23 l) * (Λ + Λ + l + 2) * (Λ + 1) ^ 2 ≤
      1000 * (2 * (A + G + 1)) * (2 * (Λ + l + 1)) * (Λ + l + 1) ^ 2 := by
    gcongr <;> omega
  linarith [Nat.zero_le ((A + G + 1) * (Λ + l + 1) ^ 3), Nat.mul_le_mul_left
    ((A + G + 1) * (3 * (Λ + l + 1))) (Nat.one_le_pow 2 (Λ + l + 1) (by omega))]

lemma inlGt [Fintype submoduleInProof_23] [Fintype submoduleInProof_49] [Fintype matrixSubmodule_2] [Fintype Ls] [Fintype submoduleInProof_25] {R X : Type} {Λ s : ℕ}
    (e : X ≃ submoduleInProof_23 × zMod l) {algebraMapInProof : Option submoduleInProof_23 ↪ (Fin Λ → F)} {padicIntDistinct : Option submoduleInProof_49 ↪ (Fin Λ → F)}
    (h0 : algebraMapInProof none = 0) (h0Impl : padicIntDistinct none = 0) {leCiSupBddAboveRangeLe : (R → F) → matrixSubmodule_2 → Ls → F}
    {tg : (R → F) → matrixSubmodule_2 → submoduleInProof_25 → Option (submoduleInProof_23 ⊕ submoduleInProof_49 × Bool)}
    (hF : submoduleInProof_4 s fun κ => elimAlgebraMap_3 algebraMapInProof padicIntDistinct (leCiSupBddAboveRangeLe κ) (tg κ)) (hΛ : card (ExplicitConstantsFormCarrier (matrixSubmodule_2 × submoduleInProof_25) submoduleInProof_23 l) ≤ 2 ^ Λ) :
    SubmoduleValCondition (s + 10 ^ 6 * (card matrixSubmodule_2 * card (Ls ⊕ submoduleInProof_25 × zMod l) + card (submoduleInProof_23 × zMod l) + 1) *
      (Λ + l + 1) ^ 3)
      fun z : (R ⊕ X) ⊕ matrixSubmodule_2 × (Ls ⊕ submoduleInProof_25 × zMod l) → F => adjoinEqTop (combBoxCondition (leCiSupBddAboveRangeLe fun r => z (.inl (.inl r)))
        (tg fun r => z (.inl (.inl r))) (fun o p => z (.inl (.inr (e.symm (o, p)))))
        fun k => z (.inr k)) := by
  letI : Val := Val.aevalEqZero_2
  have h := submoduleInProof_4.use (hF.supportEqAlgebraMap (Sum.inl ∘ Sum.inl)) (algebraMapGt_20 algebraMapInProof Sum.inr
    (fun o => Sum.inl (Sum.inl (Sum.inr (e.symm o)))) (fun k => Sum.inl (Sum.inr k)) hΛ)
  refine submoduleInProof_40 (submoduleInProof_27 h ?_) fun z =>
    propextExactsEq (algebraMapIff_25 h0 h0Impl _ _ _ _).symm
  simp only [Fintype.card_fin]
  linarith [cardLePow (matrixSubmodule_2 := matrixSubmodule_2) (Ls := Ls) (submoduleInProof_25 := submoduleInProof_25) (submoduleInProof_23 := submoduleInProof_23) (l := l) Λ]

end GetRightGetLeftTheory
end
end ArithmeticProofFramework.DyadicCycleBound
