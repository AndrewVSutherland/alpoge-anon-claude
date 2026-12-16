module
public import P.Framework.DyadicCycleBound.SumProductFormulas.CenterInvariant
public import P.Framework.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono
import P.Framework.DyadicCycleBound.SumProductFormulas.Index
import P.Framework.DyadicCycleBound.SumProductFormulas.ToFunInl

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

variable {ι κ κ' : Type} {T : ℕ}

def submoduleInProof_22 [Val] (frameInProof : Frame) (i c : ℕ) (p : AddBoxData) [Fintype ι] (f : (zMod T → ι → F) → submoduleInProof_3)
    (g : (zMod T → κ → F) → submoduleInProof_3) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (L : (zMod T → ι ⊕ A → F) → submoduleInProof_3) (r : (ι ⊕ A → F) → κ → F), card A ≤ p.S ∧
    ArgCondition p.s p.α L ∧ (∀ x, idealEqLog frameInProof.D (L x) ≤ 2 ^ (p.cm * 2 ^ T) ∧ CoeffSupportCondition 0 (i + p.epImpl) (L x)) ∧ (∀ k, CompCondition (r · k)) ∧
    ∀ h, SubmoduleSpanCondition_3 frameInProof h i p.epImpl c (fun z (_ _ : Unit) => f z) fun z _ _ => ∑ u : zMod T → A → F,
      L (fun g => Sum.elim (z g) (u g)) * g fun h => r (Sum.elim (z h) (u h))

private lemma ownGt {φ : (κ → F) → F} {r : (ι → F) → κ → F} (hφ : CompCondition φ) (hr : ∀ k, CompCondition (r · k)) :
    CompCondition fun x => φ (r x) := by
  obtain ⟨k, ψ, hψ⟩ := hφ
  obtain ⟨i, χ, hχ⟩ := hr k
  exact ⟨i, ψ ∘ χ, fun x => by simp [hψ, hχ]⟩

private lemma sumLePow_19 {A : Type} [Fintype A] {D a m : ℕ} (h : card A ≤ a) {w : (zMod T → A → F) → submoduleInProof_3}
    (hw : ∀ u, idealEqLog D (w u) ≤ 2 ^ (m * 2 ^ T)) : ∑ u, idealEqLog D (w u) ≤ 2 ^ ((a + m) * 2 ^ T) := by
  exact (sumLeCard_8 hw).trans (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (by omega)))

private lemma powBoundInProof_166 {m m' : ℕ} (h : m ≤ m') : (2 : ℝ) ^ (m * 2 ^ T) ≤ 2 ^ (m' * 2 ^ T) := by
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ h)

private lemma SubmoduleSpanCondition_3.frameGtSum_2 {frameInProof : Frame} {h i k c m : ℕ} {Z Z' A : Type} [Fintype Z] [Fintype Z'] [Fintype A]
    {Φ Φ' : Z → submoduleInProof_3} (H : SubmoduleSpanCondition_3 frameInProof h i k (c + m) (fun z (_ _ : Unit) => Φ z) fun z _ _ => Φ' z) (M : Z' → A → submoduleInProof_3)
    (r : Z' → A → Z) (he : ∀ z y, CoeffSupportCondition 0 i (M z y)) (hn : ∀ z, ∑ y, idealEqLog frameInProof.D (M z y) ≤ 2 ^ m) :
    SubmoduleSpanCondition_3 frameInProof h i k c (fun z (_ _ : Unit) => ∑ y, M z y * Φ (r z y)) fun z _ _ => ∑ y, M z y * Φ' (r z y) := by
  exact ((H.comapAlgebraMap (fun z (_ _ : Unit) y => M z y) (fun z _ _ y => r z y) (fun z _ _ y => he z y)
    (fun z _ _ => hn z)).frameGt (Equiv.punitProd Unit).symm).congr (fun _ _ _ => rfl) fun _ _ _ => rfl

private lemma Box.monoEqSubmodule [Val] [Fintype ι] {frameInProof : Frame} {h i : ℕ} {p q : AddBoxData} {f : (zMod T → ι → F) → submoduleInProof_3}
    (H : Box frameInProof h i p f) (h0 : p.epImpl = q.epImpl) (e : p.Le q) : Box frameInProof h i q f := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  obtain ⟨e1, e2, e3Impl, e4, e5⟩ := e
  refine ⟨S, inferInstance, B, hS.trans e5, StarCastGtCondition.mono hB e3Impl e4 fun _ _ => rfl,
    fun x => ⟨(hn x).1.trans (powBoundInProof_166 e2), h0 ▸ (hn x).2⟩, fun c hc => ?_⟩
  rw [← h0]
  exact hR c (le_trans (by have := Nat.mul_le_mul_right (2 ^ T) e2; omega) hc)

section
variable [V : Val] [Fintype ι] [Fintype κ] [Fintype κ'] {frameInProof : Frame} {i c c' s α a : ℕ} {p q : AddBoxData}
  {f : (zMod T → ι → F) → submoduleInProof_3} {g : (zMod T → κ → F) → submoduleInProof_3} {k : (zMod T → κ' → F) → submoduleInProof_3}
lemma submoduleInProof_22.mono (H : submoduleInProof_22 frameInProof i c p f g) (hc : c' ≤ c) (h0 : p.epImpl = q.epImpl) (h : p.Le q) : submoduleInProof_22 frameInProof i c' q f g := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  obtain ⟨e1, e2, e3Impl, e4, e5⟩ := h
  refine ⟨A, inferInstance, L, r, hA.trans e5, StarCastGtCondition.mono hL e3Impl e4 fun _ _ => rfl,
    fun x => ⟨(hn x).1.trans (powBoundInProof_166 e2), h0 ▸ (hn x).2⟩, hr, fun h => ?_⟩
  rw [← h0]
  exact (hR h).mono hc

lemma submoduleInProof_22.subringLinearMap (H : SubmoduleCardCondition_4 s α a f g) : submoduleInProof_22 frameInProof i c ⟨0, 0, s, α, a⟩ f g := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  refine ⟨A, inferInstance, L, r, hA, StarCastGtCondition.liftVal hL, fun x => ⟨by simpa using (hs x).filterLeB, (hs x).epImpl⟩, hr,
    fun h => (SubmoduleSpanCondition_3.reflImpl _).congr (fun z _ _ => e z) fun _ _ _ => rfl⟩

lemma submoduleInProof_22.trans (H : submoduleInProof_22 frameInProof i c p f g) (H' : submoduleInProof_22 frameInProof (i + p.epImpl) (c + (p.S + p.cm) * 2 ^ T) q g k) :
    submoduleInProof_22 frameInProof i c (p + q) f k := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  obtain ⟨A', _, L', r', hA', hL', hn', hr', hR'⟩ := H'
  let f1 : (ι ⊕ (A ⊕ A') → F) → ι ⊕ A → F := fun y => Sum.elim (fun j => y (.inl j)) fun a => y (.inr (.inl a))
  let f2 : (ι ⊕ (A ⊕ A') → F) → κ ⊕ A' → F := fun y => Sum.elim (r (f1 y)) fun a => y (.inr (.inr a))
  have l1 : ∀ j, CompCondition (f1 · j) := by rintro (j | a) <;> exact ⟨_, id, fun _ => rfl⟩
  have l2Impl : ∀ j, CompCondition (f2 · j) := by
    rintro (j | a)
    exacts [ownGt (hr j) l1, ⟨_, id, fun _ => rfl⟩]
  refine ⟨A ⊕ A', inferInstance, fun x => L (fun g => f1 (x g)) * L' (fun g => f2 (x g)), fun y => r' (f2 y),
    ?_, (hL.comp f1 l1).mul (hL'.comp f2 l2Impl), fun x => ⟨?_, ?_⟩, fun j => ownGt (hr' j) l2Impl, fun h => ?_⟩
  · simp only [Fintype.card_sum]
    exact Nat.add_le_add hA hA'
  · have := mulLePow_9 (hn fun g => f1 (x g)).1 (hn' fun g => f2 (x g)).1
    rwa [← add_mul] at this
  · exact ((hn _).2.mono le_rfl (by change i + p.epImpl ≤ i + (p.epImpl + q.epImpl); omega)).mul
      ((hn' _).2.mono le_rfl (by change i + p.epImpl + q.epImpl ≤ i + (p.epImpl + q.epImpl); omega))
  · have H2 := SubmoduleSpanCondition_3.frameGtSum_2 (hR' h) (fun (z : zMod T → ι → F) (u : zMod T → A → F) => L fun g => Sum.elim (z g) (u g))
      (fun (z : zMod T → ι → F) (u : zMod T → A → F) g => r (Sum.elim (z g) (u g))) (fun z u => (hn _).2) fun z => sumLePow_19 hA fun u => (hn _).1
    refine ((hR h).trans H2).congr (fun _ _ _ => rfl) fun z _ _ => ?_
    rw [elimGt_4]
    simp only [Finset.mul_sum, mul_assoc]
    rfl

lemma submoduleInProof_22.both (H : submoduleInProof_22 frameInProof i c p f g) (hk : ∀ x, SignTypeExactsCondition (k x)) : submoduleInProof_22 frameInProof i c p (both k f) (both k g) := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  let f1 : ((κ' ⊕ ι) ⊕ A → F) → ι ⊕ A → F := fun y => Sum.elim (fun j => y (.inl (.inr j))) fun a => y (.inr a)
  have l1 : ∀ j, CompCondition (f1 · j) := by rintro (j | a) <;> exact ⟨_, id, fun _ => rfl⟩
  have l2Impl : ∀ j, CompCondition fun y : (κ' ⊕ ι) ⊕ A → F => Sum.elim (fun j => y (.inl (.inl j))) (r (f1 y)) j := by
    rintro (j | j)
    exacts [⟨_, id, fun _ => rfl⟩, ownGt (hr j) l1]
  refine ⟨A, inferInstance, fun x => L fun g => f1 (x g),
    fun y => Sum.elim (fun j => y (.inl (.inl j))) (r (f1 y)), hA, hL.comp f1 l1, fun x => hn _, l2Impl, fun h => ?_⟩
  refine (SubmoduleSpanCondition_3.frameGtSum_2 (m := 0) (hR h) (fun (z : zMod T → κ' ⊕ ι → F) (_ : Unit) => k fun g j => z g (.inl j))
    (fun z _ g j => z g (.inr j)) (fun _ _ => (hk _).epImpl) fun _ => ?_).congr (fun z _ _ => ?_) fun z _ _ => ?_
  · simpa using (hk _).filterLeB
  · rw [Fintype.sum_unique]
    rfl
  · simp only [Fintype.sum_unique, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => mul_left_comm _ _ _
end

lemma cardSubmodule_3 (𝓛 : MatrixSubmoduleSrcData) (Φ : (zMod 𝓛.T → 𝓛.TwoNegCondition × 𝓛.submoduleInProof_38 → F) → submoduleInProof_3) :
    SubmoduleCardCondition_4 (card 𝓛.TwoNegCondition * card 𝓛.submoduleInProof_25 * 2 ^ (𝓛.l + 1)) 0 (card 𝓛.TwoNegCondition * card 𝓛.submoduleInProof_25 * 2 ^ (𝓛.l + 1)) (𝓛.oneLeValuation Φ)
      (both (submoduleInProof_93 (J := 𝓛.ValuationSubringValuationCondition) (submoduleSubmonoidEnd := 𝓛.submoduleSubmonoidEnd) (Kv := zMod (𝓛.l + 1))) Φ) := by
  let _ : Val := Val.aevalEqZero_2
  let P : (𝓛.submonoidEnd_2 ⊕ (𝓛.TwoNegCondition × 𝓛.submoduleInProof_25) × zMod (𝓛.l + 1) → F) → Prop :=
    fun z => ∀ s j, z (.inl (.inl (.inr (.inl s, .inl true)))) = 0 → z (.inr (s, j)) = 0
  have hP : submoduleInProof_14 (card 𝓛.TwoNegCondition * card 𝓛.submoduleInProof_25 * 2 ^ (𝓛.l + 1)) fun z => adjoinEqTop (P z) := by
    refine submoduleInProof_27 (submoduleGt fun s => submoduleGt fun j => submoduleGt_2
      (f := fun z : 𝓛.submonoidEnd_2 ⊕ (𝓛.TwoNegCondition × 𝓛.submoduleInProof_25) × zMod (𝓛.l + 1) → F => z (.inl (.inl (.inr (.inl s, .inl true)))))
      (g := fun z : 𝓛.submonoidEnd_2 ⊕ (𝓛.TwoNegCondition × 𝓛.submoduleInProof_25) × zMod (𝓛.l + 1) → F => z (.inr (s, j)))
      (k := fun z : 𝓛.submonoidEnd_2 ⊕ (𝓛.TwoNegCondition × 𝓛.submoduleInProof_25) × zMod (𝓛.l + 1) → F => z (.inr (s, j))) ⟨_, id, fun _ => rfl⟩ ⟨_, id, fun _ => rfl⟩
      ⟨_, id, fun _ => rfl⟩ fun a b _ => a = 0 → b = 0) (le_of_eq ?_)
    simp [Fintype.card_prod, ZMod.card, mul_assoc]
  let r : (𝓛.submonoidEnd_2 ⊕ (𝓛.TwoNegCondition × 𝓛.submoduleInProof_25) × zMod (𝓛.l + 1) → F) →
      (𝓛.ValuationSubringValuationCondition × ((Bool ⊕ 𝓛.submoduleSubmonoidEnd) ⊕ zMod (𝓛.l + 1))) ⊕ 𝓛.TwoNegCondition × 𝓛.submoduleInProof_38 → F := fun y =>
    Sum.elim (fun p => p.2.elim (fun k => y (.inl (.inl (.inr (p.1, k))))) (𝓛.elimExtend (fun c => y (.inl c)) (fun a => y (.inr a)) p.1))
      fun p => p.2.elim (fun k => y (.inl (.inl (.inl (p.1, k))))) fun s => y (.inr ((p.1, s.1), s.2))
  have hr : ∀ k, CompCondition (r · k) := by
    rintro (⟨i, k | j⟩ | ⟨w, k | s⟩)
    · exact ⟨_, id, fun _ => rfl⟩
    · rcases i with s | p | u <;> exact ⟨_, id, fun _ => rfl⟩
    · exact ⟨_, id, fun _ => rfl⟩
    · exact ⟨_, id, fun _ => rfl⟩
  refine ⟨(𝓛.TwoNegCondition × 𝓛.submoduleInProof_25) × zMod (𝓛.l + 1), inferInstance, fun x => ∏ g, adjoinEqTop (P (x g)), r, le_of_eq ?_, StarCastGtCondition.detLog hP,
    fun x => SignTypeExactsCondition.inlMemInr fun _ => SignTypeExactsCondition.adjoinEqTop _, hr, fun x => ?_⟩
  · simp [Fintype.card_prod, ZMod.card]
  simp only [prodIdentity]
  exact Finset.sum_congr rfl fun u _ => rfl

def MidSubmonoidEndCondition [Val] (frameInProof : Frame) (𝓛 : MatrixSubmoduleSrcData) (E : (𝓛.submoduleInProof_38 → F) → submoduleInProof_3) (h i₁ k₁ c m i₂ r : ℕ) (p : AddBoxData) : Prop :=
  ∃ mid : (zMod 𝓛.T → 𝓛.submonoidEnd_2 → F) → submoduleInProof_3,
    SubmoduleSpanCondition_3 frameInProof h i₁ k₁ c (fun z (_ _ : Unit) => 𝓛.oneLeValuation (submoduleInProof_98 E) z) (fun z _ _ => mid z) ∧
    (∀ x, idealEqLog frameInProof.D (mid x) ≤ 2 ^ (m * 2 ^ 𝓛.T) ∧ CoeffSupportCondition 0 (i₁ + k₁) (mid x)) ∧
    ∀ i, i₂ ≤ i → i + p.epImpl ≤ r → Box frameInProof h i p mid

theorem frameInProof_50 [Val] {frameInProof : Frame} {𝓛 : MatrixSubmoduleSrcData} {E : (𝓛.submoduleInProof_38 → F) → submoduleInProof_3} [Fintype κ] {g : (zMod 𝓛.T → κ → F) → submoduleInProof_3}
    {h i₁ c i₂ r : ℕ} {p q : AddBoxData} (H : submoduleInProof_22 frameInProof i₁ c p (𝓛.oneLeValuation (submoduleInProof_98 E)) g) (hg : ∀ x, SignTypeExactsCondition (g x))
    (hi : i₁ + p.epImpl ≤ i₂) (B : ∀ i, i₂ ≤ i → i + q.epImpl ≤ r → Box frameInProof h i q g) :
    MidSubmonoidEndCondition frameInProof 𝓛 E h i₁ p.epImpl c (p.S + p.cm) i₂ r (q + ⟨0, p.S + p.cm, p.s + p.S, p.α, 0⟩) := by
  obtain ⟨A, _, L, r', hA, hL, hn, hr, hR⟩ := H
  let mid : (zMod 𝓛.T → 𝓛.submonoidEnd_2 → F) → submoduleInProof_3 :=
    fun z => ∑ u : zMod 𝓛.T → A → F, L (fun g => Sum.elim (z g) (u g)) * g fun h => r' (Sum.elim (z h) (u h))
  refine ⟨mid, hR h, fun x => ⟨?_, CoeffSupportCondition.mprInProof fun u _ => (hn _).2.mul (hg _).epImpl⟩, fun i hi2Impl hir => ?_⟩
  · calc _ ≤ _ := sumBound_2 _ _
      _ ≤ _ := Finset.sum_le_sum fun u _ => mulLeCard.trans (mul_le_of_le_one_right (valueNonneg _ _) (hg _).filterLeB)
      _ ≤ _ := sumLePow_19 hA fun u => (hn _).1
  let f1 : ((𝓛.submonoidEnd_2 ⊕ Bool × Empty) ⊕ A → F) → 𝓛.submonoidEnd_2 ⊕ A → F :=
    fun y => Sum.elim (fun j => y (.inl (.inl j))) fun a => y (.inr a)
  have l1 : ∀ j, CompCondition (f1 · j) := by rintro (j | a) <;> exact ⟨_, id, fun _ => rfl⟩
  have := Box.primesENNRealLeX (f := mid) (S := Empty) (e := 0) (m := p.cm) (fun x => L fun g => f1 (x g)) (fun y => r' (f1 y))
    (fun j => ownGt (hr j) l1) (hL.comp f1 l1)
    (fun x => ⟨(hn _).1, (hn _).2.mono le_rfl (by omega)⟩) (fun c' _ => (SubmoduleSpanCondition_3.reflImpl _).congr (fun z a b => by
      rw [Subsingleton.elim a b, oneIdentity_2 rfl, mul_one]; rfl) fun _ _ _ => rfl) (B i hi2Impl (le_trans (by show i + q.epImpl ≤ i + (q.epImpl + 0); omega) hir))
  refine Box.monoEqSubmodule this (by show 0 + q.epImpl = q.epImpl + 0; omega) ?_
  show 0 + q.epImpl ≤ q.epImpl + 0 ∧ p.cm + card A + q.cm ≤ q.cm + (p.S + p.cm) ∧ p.s + card A + q.s ≤ q.s + (p.s + p.S) ∧
    p.α + q.α ≤ q.α + p.α ∧ card Empty + q.S ≤ q.S + 0
  simp only [Fintype.card_empty]
  omega

lemma submoduleInProof_249 {Q submoduleInProof_38 : Type} [Fintype Q] {t : ℕ} (E : (submoduleInProof_38 → F) → submoduleInProof_3) :
    SubmoduleCardCondition_4 0 0 0 (submoduleInProof_98 (T := T) (J := Q × zMod t) E)
      (submoduleInProof_98 (J := Q) fun x : zMod t × submoduleInProof_38 → F => ∏ g, E fun k => x (g, k)) := by
  have hr : ∀ j : Q × zMod t × submoduleInProof_38, CompCondition fun y : (Q × zMod t) × submoduleInProof_38 → F => y ((j.1, j.2.1), j.2.2) :=
    fun j => ⟨_, id, fun _ => rfl⟩
  convert SubmoduleCardCondition_4.comp (T := T) (g := submoduleInProof_98 (J := Q) fun x : zMod t × submoduleInProof_38 → F => ∏ g, E fun k => x (g, k))
    (fun y j => y ((j.1, j.2.1), j.2.2)) hr using 1
  funext x
  simp only [submoduleInProof_98, Fintype.prod_prod_type]

end
end ArithmeticProofFramework.DyadicCycleBound
