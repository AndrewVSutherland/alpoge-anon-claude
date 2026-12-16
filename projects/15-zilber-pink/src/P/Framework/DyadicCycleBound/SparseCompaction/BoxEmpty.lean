module

public import P.Framework.DyadicCycleBound.SparseCompaction.Deduction
public import P.Framework.DyadicCycleBound.SumProductFormulas.FibreNofun
public import P.Framework.DyadicCycleBound.EqualityGadgets.ImpIntermediateField
import P.Framework.DyadicCycleBound.SumProductFormulas.ToFunInl
import P.Framework.DyadicCycleBound.SumProductFormulas.Index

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

structure AddBoxData where
  epImpl : ℕ
  cm : ℕ
  s : ℕ
  α : ℕ
  S : ℕ
instance : Add AddBoxData := ⟨fun p q => ⟨p.epImpl + q.epImpl, p.cm + q.cm, p.s + q.s, p.α + q.α, p.S + q.S⟩⟩
def AddBoxData.Le (p q : AddBoxData) : Prop := p.epImpl ≤ q.epImpl ∧ p.cm ≤ q.cm ∧ p.s ≤ q.s ∧ p.α ≤ q.α ∧ p.S ≤ q.S

def algebraicIndependentAlgebraic {S : Type} (z : zMod T → ι → F) (a b : zMod T → S → F) : zMod T → ι ⊕ Bool × S → F :=
  fun g => Sum.elim (z g) fun p => cond p.1 (b g p.2) (a g p.2)

def Box [Val] (frameInProof : Frame) (h i : ℕ) (p : AddBoxData) [Fintype ι] (f : (zMod T → ι → F) → submoduleInProof_3) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (B : (zMod T → ι ⊕ Bool × S → F) → submoduleInProof_3),
    card S ≤ p.S ∧ ArgCondition p.s p.α B ∧
    (∀ x, idealEqLog frameInProof.D (B x) ≤ 2 ^ (p.cm * 2 ^ T) ∧ CoeffSupportCondition 0 (i + p.epImpl) (B x)) ∧
    ∀ c, c + p.cm * 2 ^ T + frameInProof.s ≤ h →
      SubmoduleSpanCondition_3 frameInProof h i p.epImpl c (fun z (a b : zMod T → S → F) => f z * adjoinEqTop (a = b))
        fun z a b => B (algebraicIndependentAlgebraic z a b)

def SubmoduleCardCondition_4 (s α a : ℕ) (f : (zMod T → ι → F) → submoduleInProof_3) (g : (zMod T → κ → F) → submoduleInProof_3) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (L : (zMod T → ι ⊕ A → F) → submoduleInProof_3) (r : (ι ⊕ A → F) → κ → F),
    card A ≤ a ∧
    @ArgCondition Val.aevalEqZero_2 _ _ s α L ∧ (∀ x, SignTypeExactsCondition (L x)) ∧ (∀ k, CompCondition (r · k)) ∧
    ∀ x, f x = ∑ u : zMod T → A → F,
      L (fun g => Sum.elim (x g) (u g)) * g fun h => r (Sum.elim (x h) (u h))

def submoduleInProof_87 {Q J submoduleSubmonoidEnd Kv : Type} [Fintype Q] (x : zMod T → Q × J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) → F) : submoduleInProof_3 :=
  ∏ g, ∏ q, PrImpl fun p => x g (q, p)
def submoduleInProof_148 {Q J submoduleSubmonoidEnd Kv : Type} [Fintype Q] (x : zMod T → Q × J × (submoduleSubmonoidEnd ⊕ Kv) → F) : submoduleInProof_3 :=
  ∏ g, ∏ q, DeductionImpl fun p => x g (q, p)
def submoduleInProof_93 {J submoduleSubmonoidEnd Kv : Type} (x : zMod T → J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) → F) : submoduleInProof_3 :=
  PrImpl (J := zMod T × J) fun p => x p.1.1 (p.1.2, p.2)
def both (f : (zMod T → ι → F) → submoduleInProof_3) (g : (zMod T → κ → F) → submoduleInProof_3) (x : zMod T → ι ⊕ κ → F) : submoduleInProof_3 :=
  f (fun h i => x h (.inl i)) * g fun h i => x h (.inr i)

section
variable [V : Val] (frameInProof : Frame) (T h i : ℕ) (p : AddBoxData)
def HFCondition (W N τ v : ℕ) : Prop :=
  ∀ (Q J submoduleSubmonoidEnd Kv : Type) [Fintype Q] [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype Kv],
  card Q ≤ W → card J ≤ N → card submoduleSubmonoidEnd ≤ τ → card Kv ≤ v →
    Box frameInProof h i p (submoduleInProof_87 (T := T) (Q := Q) (J := J) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv))
def CardBoxCondition (W N b : ℕ) : Prop := ∀ (Q J submoduleSubmonoidEnd Kv : Type) [Fintype Q] [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype Kv],
  card Q ≤ W → card J ≤ N → card submoduleSubmonoidEnd + card Kv ≤ b →
    Box frameInProof h i p (submoduleInProof_148 (T := T) (Q := Q) (J := J) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv))
def XB (N τ v : ℕ) : Prop := ∀ (J submoduleSubmonoidEnd Kv : Type) [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype Kv],
  card J ≤ N → card submoduleSubmonoidEnd ≤ τ → card Kv ≤ v →
    Box frameInProof h i p (submoduleInProof_93 (T := T) (J := J) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv))
end

def FrameFlatCondition (V : Val) (frameInProof : Frame) (x C T h i₀ i₁ v₀ K n : ℕ) : Prop :=
  frameInProof.Flat i₀ i₁ h ∧ frameInProof.Δ ≤ v₀ * 2 ^ T ∧ 10 ^ 8 ≤ T ∧ 0 < n ∧ n ≤ T ∧ 0 < K ∧
    ∃ C₀ C₀' β φ, ValCondition_2 (x + 1) K C₀ C₀' β n φ ∧
    (∀ j, i₀ ≤ j → j < i₁ → V.SrcCompatAevalIffTgtData j φ) ∧ 256 * C * h ≤ C₀ * v₀ * 2 ^ T ∧ 512 * C ^ 2 ≤ C₀ ∧
    256 * C ^ 2 * (x + 2) * (C₀ + β) ≤ C₀' ∧ (C₀ + C₀' + β) * n ≤ frameInProof.D

private lemma AddBoxData.addEqDep_2 (p q : AddBoxData) :
    p + q = ⟨p.epImpl + q.epImpl, p.cm + q.cm, p.s + q.s, p.α + q.α, p.S + q.S⟩ := rfl

section
variable {s s' α α' a a' : ℕ} {f : (zMod T → ι → F) → submoduleInProof_3} {g : (zMod T → κ → F) → submoduleInProof_3}
  {k : (zMod T → κ' → F) → submoduleInProof_3}
lemma SubmoduleCardCondition_4.mono (H : SubmoduleCardCondition_4 s α a f g) (h1 : s ≤ s') (h2 : α ≤ α') (h3 : a ≤ a') :
    SubmoduleCardCondition_4 s' α' a' f g := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  letI := Val.aevalEqZero_2
  exact ⟨A, _, L, r, hA.trans h3, hL.mono h1 h2 fun _ _ => rfl, hs, hr, e⟩
lemma SubmoduleCardCondition_4.trans (H : SubmoduleCardCondition_4 s α a f g) (H' : SubmoduleCardCondition_4 s' α' a' g k) :
    SubmoduleCardCondition_4 (s + s') (α + α') (a + a') f k := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  obtain ⟨A', _, L', r', hA', hL', hs', hr', e'⟩ := H'
  letI := Val.aevalEqZero_2
  have hφ : ∀ j, CompCondition ((fun y : ι ⊕ A ⊕ A' → F =>
      Sum.elim (r (y ∘ Sum.map id .inl)) ((y ∘ Sum.inr) ∘ Sum.inr)) · j) := fun
    | .inl j => (hr j).supportEqAlgebraMap _
    | .inr b => CompCondition.existsArithmeticAbelianHeights (Sum.inr (Sum.inr b) : ι ⊕ A ⊕ A')
  have hX : ∀ (x : ι → F) (u : A → F) (u' : A' → F),
      Sum.elim x (Sum.elim u u') ∘ Sum.map id .inl = Sum.elim x u := fun x u u' => by
    funext j; rcases j with _ | _ <;> rfl
  refine ⟨A ⊕ A', inferInstance, fun z => L (fun g => z g ∘ Sum.map id .inl) *
      L' fun g => Sum.elim (r (z g ∘ Sum.map id .inl)) ((z g ∘ Sum.inr) ∘ Sum.inr),
    fun y => r' (Sum.elim (r (y ∘ Sum.map id .inl)) ((y ∘ Sum.inr) ∘ Sum.inr)),
    by rw [Fintype.card_sum]; omega, (hL.supportEqAlgebraMap _).mul (hL'.comp _ hφ), fun x => (hs _).mul (hs' _),
    fun j => valGt_2 (hr' j) hφ, fun x => ?_⟩
  rw [e, elimGt_4]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [e', Finset.mul_sum]
  refine Finset.sum_congr rfl fun u' _ => ?_
  simp only [hX, mul_assoc]
  rfl
lemma SubmoduleCardCondition_4.comp (r : (ι → F) → κ → F) (hr : ∀ j, CompCondition (r · j)) :
    SubmoduleCardCondition_4 0 0 0 (fun x => g fun h => r (x h)) g := by
  letI := Val.aevalEqZero_2
  refine ⟨Empty, inferInstance, fun x => ∏ g : zMod T, (1 : submoduleInProof_3), fun y => r (y ∘ Sum.inl), by simp,
    StarCastGtCondition.detLog oneGt, fun _ => SignTypeExactsCondition.inlMemInr fun _ => SignTypeExactsCondition.ackMembership, fun k => (hr k).supportEqAlgebraMap _, fun x => ?_⟩
  simp [Fintype.sum_unique]
variable [V : Val] [Fintype ι] [Fintype κ] {frameInProof : Frame} {h i i₁ : ℕ} {p q : AddBoxData}
private lemma Box.boxFrame_2 (H : Box frameInProof h i p f) (e : p.Le q) (he : q.epImpl = p.epImpl) : Box frameInProof h i q f := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  have hc : p.cm * 2 ^ T ≤ q.cm * 2 ^ T := Nat.mul_le_mul_right _ e.2.1
  exact ⟨S, _, B, hS.trans e.2.2.2.2, hB.mono e.2.2.1 e.2.2.2.1 fun _ _ => rfl, fun x =>
    ⟨(hn x).1.trans (pow_le_pow_right₀ (by norm_num) hc), he ▸ (hn x).2⟩,
    fun c hc' => he ▸ hR c (by omega)⟩
lemma Box.mono (H : Box frameInProof h i p f) (e : p.Le q) (hF : frameInProof.Flat i (i + q.epImpl) h) :
    Box frameInProof h i q f := by
  have e1 := e.1
  refine Box.boxFrame_2 (p := {p with epImpl := q.epImpl}) ?_ ⟨le_rfl, e.2⟩ rfl
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  refine ⟨S, _, B, hS, hB, fun x => ⟨(hn x).1, (hn x).2.mono le_rfl (by dsimp only; omega)⟩,
    fun c hc => ?_⟩
  have hk : q.epImpl = p.epImpl + (q.epImpl - p.epImpl) := by omega
  show SubmoduleSpanCondition_3 frameInProof h i q.epImpl c _ _
  rw [hk]
  exact (hR c hc).trans (SubmoduleSpanCondition_3.sumSmallGt (hF.intermediateFieldGt (by omega) (by omega) (by omega)) fun z a b => (hn _).2)
lemma Box.congr {f'} (H : Box frameInProof h i p f) (e : ∀ x, f' x = f x) : Box frameInProof h i p f' := by
  rwa [show f' = f from funext e]
lemma Box.subringLinearMap (H : @ArgCondition Val.aevalEqZero_2 _ _ s α f) (hf : ∀ x, SignTypeExactsCondition (f x)) :
    Box frameInProof h i ⟨0, 0, s, α, 0⟩ f := by
  refine ⟨Empty, inferInstance, fun z => f fun g i => z g (.inl i), by simp, (StarCastGtCondition.liftVal H).supportEqAlgebraMap _,
    fun x => ⟨by simpa using (hf _).filterLeB, (hf _).epImpl⟩, fun c _ =>
      (SubmoduleSpanCondition_3.reflImpl (fun z (a b : zMod T → Empty → F) => f z)).congr
        (fun z a b => by simp [Subsingleton.elim a b]) fun _ _ _ => rfl⟩

section
variable {S S' : Type}
private def inlInProof_37 : ι ⊕ Bool × S → ι ⊕ Bool × (S ⊕ S') := Sum.map id (Prod.map id .inl)
omit V in
private lemma inlIdentity_74 (z : zMod T → ι → F) (a b : zMod T → S ⊕ S' → F) (g : zMod T) :
    algebraicIndependentAlgebraic z a b g ∘ inlInProof_37 = algebraicIndependentAlgebraic z (toFunInl_2 _ S S' a).1 (toFunInl_2 _ S S' b).1 g := by
  funext j; rcases j with _ | ⟨_ | _, _⟩ <;> rfl
omit V in
private lemma elimIdentity_78 (w : zMod T → κ → F) (z : zMod T → ι → F) (a b : zMod T → S ⊕ S' → F) :
    (fun g => Sum.elim (w g) fun p : Bool × S' => algebraicIndependentAlgebraic z a b g (.inr (p.1, .inr p.2))) =
      algebraicIndependentAlgebraic w (toFunInl_2 _ S S' a).2 (toFunInl_2 _ S S' b).2 := by
  funext g j; rcases j with _ | ⟨_ | _, _⟩ <;> rfl
end

lemma Box.primesENNRealLeX {S A : Type} [Fintype S] [Fintype A] {e m : ℕ}
    (L : (zMod T → (ι ⊕ Bool × S) ⊕ A → F) → submoduleInProof_3)
    (r : ((ι ⊕ Bool × S) ⊕ A → F) → κ → F) (hr : ∀ j, CompCondition (r · j)) (hL : ArgCondition s α L)
    (hn : ∀ x, idealEqLog frameInProof.D (L x) ≤ 2 ^ (m * 2 ^ T) ∧ CoeffSupportCondition 0 (i + e) (L x))
    (H : ∀ c, c + m * 2 ^ T + frameInProof.s ≤ h →
      SubmoduleSpanCondition_3 frameInProof h i e c (fun z (a b : zMod T → S → F) => f z * adjoinEqTop (a = b))
      fun z a b => ∑ u : zMod T → A → F, L (fun g => Sum.elim (algebraicIndependentAlgebraic z a b g) (u g)) *
        g fun h => r (Sum.elim (algebraicIndependentAlgebraic z a b h) (u h))) (H' : Box frameInProof h (i + e) p g) :
    Box frameInProof h i (⟨e, m + card A, s + card A, α, card S⟩ + p) f := by
  obtain ⟨S', _, B, hS', hB, hn', hR⟩ := H'
  have hφ : ∀ j, CompCondition ((fun y : (ι ⊕ Bool × (S ⊕ S')) ⊕ A → F =>
      Sum.elim (r (y ∘ Sum.map inlInProof_37 id)) fun q : Bool × S' => y (.inl (.inr (q.1, .inr q.2))))
        · j) := fun
    | .inl j => (hr j).supportEqAlgebraMap _
    | .inr q => CompCondition.existsArithmeticAbelianHeights (Sum.inl (.inr (q.1, .inr q.2)) : (ι ⊕ Bool × (S ⊕ S')) ⊕ A)
  have e1 : (m + card A + p.cm) * 2 ^ T = m * 2 ^ T + card A * 2 ^ T + p.cm * 2 ^ T := by ring
  have e2 : (m + card A) * 2 ^ T = m * 2 ^ T + card A * 2 ^ T := by ring
  refine ⟨S ⊕ S', inferInstance, fun x => ∑ u : zMod T → A → F,
      L (fun g => Sum.elim (x g) (u g) ∘ Sum.map inlInProof_37 id) *
      B fun g => Sum.elim (r (Sum.elim (x g) (u g) ∘ Sum.map inlInProof_37 id))
        fun q => x g (.inr (q.1, .inr q.2)),
    by simp only [AddBoxData.addEqDep_2, Fintype.card_sum]; omega,
    ((hL.supportEqAlgebraMap _).mul (hB.comp _ hφ)).mprInProof.mono (by simp only [AddBoxData.addEqDep_2]; omega)
      (by simp only [AddBoxData.addEqDep_2]; omega) fun _ _ => rfl,
    fun x => ⟨?_, CoeffSupportCondition.mprInProof fun u _ => ((hn _).2.mono le_rfl (by simp only [AddBoxData.addEqDep_2]; omega)).mul
      ((hn' _).2.mono le_rfl (by simp only [AddBoxData.addEqDep_2]; omega))⟩, fun c hc => ?_⟩
  · refine (sumBound_2 _ _).trans ((sumLeCard_8 (m := m + p.cm) fun u =>
      (mulLePow_9 (hn _).1 (hn' _).1).trans_eq (by rw [add_mul])).trans_eq ?_)
    simp only [AddBoxData.addEqDep_2]
    rw [Nat.add_right_comm m]
  have hc' : c + (m + card A + p.cm) * 2 ^ T + frameInProof.s ≤ h := by simpa only [AddBoxData.addEqDep_2] using hc
  have h1 := ((H c (by omega)).mvPolynomialIdentity_6 (zMod T → S' → F)).frameGt (toFunInl_2 (zMod T) S S')
  have h2 := ((hR (c + (m + card A) * 2 ^ T) (by omega)).comapAlgebraMap
    (fun z (a b : zMod T → S → F) (u : zMod T → A → F) => L fun g => Sum.elim (algebraicIndependentAlgebraic z a b g) (u g))
    (fun z a b u g => r (Sum.elim (algebraicIndependentAlgebraic z a b g) (u g))) (fun _ _ _ _ => (hn _).2)
    fun _ _ _ => sumLeCard_8 fun _ => (hn _).1).frameGt (toFunInl_2 (zMod T) S S')
  refine (h1.trans (h2.congr (fun z a b => by simp only [Finset.sum_mul, mul_assoc])
    fun _ _ _ => rfl)).congr
    (fun z a b => by rw [submoduleIdentity_58, mul_assoc]) fun z a b => ?_
  have hX : ∀ g (u : A → F), Sum.elim (algebraicIndependentAlgebraic z a b g) u ∘ Sum.map inlInProof_37 id =
      Sum.elim (algebraicIndependentAlgebraic z (toFunInl_2 _ S S' a).1 (toFunInl_2 _ S S' b).1 g) u := fun g u => by
    funext j; rcases j with (_ | ⟨_ | _, _⟩) | _ <;> rfl
  simp only [hX]
  rfl
lemma Box.use (H : SubmoduleCardCondition_4 s α a f g) (H' : Box frameInProof h i p g) :
    Box frameInProof h i (p + ⟨0, a, s + a, α, 0⟩) f := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  refine Box.boxFrame_2 (Box.primesENNRealLeX (S := Empty) (e := 0) (m := 0)
    (fun x => L fun g => x g ∘ Sum.map Sum.inl id)
    (fun y => r (y ∘ Sum.map Sum.inl id)) (fun j => (hr j).supportEqAlgebraMap _) ((StarCastGtCondition.liftVal hL).supportEqAlgebraMap _)
    (fun x => ⟨by simpa using (hs _).filterLeB, (hs _).epImpl⟩)
    (fun c _ => (SubmoduleSpanCondition_3.reflImpl _).congr (fun z a b => ?_) fun _ _ _ => rfl) H') ?_ ?_
  · have hX : ∀ g (u : A → F), Sum.elim (algebraicIndependentAlgebraic z a b g) u ∘ Sum.map Sum.inl id = Sum.elim (z g) u :=
        fun g u => by
      funext j; rcases j with _ | _ <;> rfl
    simp only [hX]
    rw [e, Subsingleton.elim a b]
    simp
  · simp only [AddBoxData.Le, AddBoxData.addEqDep_2, Fintype.card_empty]; omega
  · simp only [AddBoxData.addEqDep_2]; omega
lemma Box.both (H : Box frameInProof h i p f) (H' : Box frameInProof h (i + p.epImpl) q g) (hf : ∀ x, SignTypeExactsCondition (f x))
    (hg : ∀ x, SignTypeExactsCondition (g x)) (hF : frameInProof.Flat i (i + (p.epImpl + q.epImpl)) h) :
    Box frameInProof h i (p + q) (both f g) := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  refine Box.boxFrame_2 (Box.primesENNRealLeX (A := Empty) (S := S) (e := p.epImpl) (m := p.cm)
    (fun x => B fun g => (x g ∘ Sum.inl) ∘ Sum.map Sum.inl id) (fun y k => y (.inl (.inl (.inr k))))
    (fun k => CompCondition.existsArithmeticAbelianHeights _) (hB.supportEqAlgebraMap _) (fun x => hn _)
    (fun c hc => ((hR c hc).iccBound (fun z g i => z g (.inl i))
      (M := fun z => g fun g' k => z g' (.inr k))
      fun _ => hg _).congr (fun z a b => ?_) fun z a b => ?_) H') ?_ ?_
  all_goals first
    | (simp only [DyadicCycleBound.both]; exact mul_right_comm _ _ _)
    | (simp only [AddBoxData.Le, AddBoxData.addEqDep_2, Fintype.card_empty]; omega)
    | (simp only [AddBoxData.addEqDep_2]; done)
    | (rw [Fintype.sum_unique]; congr 2; funext g j; rcases j with _ | _ <;> rfl)
lemma Box.mvPolynomialIdentity_6 (H : Box frameInProof h i p f) (S : Type) [Fintype S] (hS : p.S ≤ card S) :
    ∃ B : (zMod T → ι ⊕ Bool × S → F) → submoduleInProof_3, ArgCondition (p.s + card S) p.α B ∧
    (∀ x, idealEqLog frameInProof.D (B x) ≤ 2 ^ (p.cm * 2 ^ T) ∧ CoeffSupportCondition 0 (i + p.epImpl) (B x)) ∧
    ∀ c, c + p.cm * 2 ^ T + frameInProof.s ≤ h →
      SubmoduleSpanCondition_3 frameInProof h i p.epImpl c (fun z (a b : zMod T → S → F) => f z * adjoinEqTop (a = b))
        fun z a b => B (algebraicIndependentAlgebraic z a b) := by
  obtain ⟨S₀, _, B, hCardIdentity_4, hB, hn, hR⟩ := H
  obtain ⟨em⟩ := Function.Embedding.nonempty_of_card_le (hCardIdentity_4.trans hS)
  let E : (zMod T → S → F) ≃ (zMod T → S₀ → F) × (zMod T → {s // s ∉ Set.range em} → F) :=
    (Equiv.piCongrRight fun _ => Equiv.arrowCongr ((Equiv.sumCongr em.toEquivRange
      (Equiv.refl _)).trans (Equiv.sumCompl _)).symm (Equiv.refl F)).trans (toFunInl_2 _ _ _)
  refine ⟨fun x => B (fun g => x g ∘ Sum.map id (Prod.map id em)) *
      adjoinEqTop ((fun g (s : {s // s ∉ Set.range em}) => x g (.inr (false, s.1))) =
        fun g s => x g (.inr (true, s.1))),
    ((hB.supportEqAlgebraMap _).mul (cardInProof_62 _ _)).mono
      (by have := Fintype.card_subtype_le (· ∉ Set.range em); omega) le_rfl fun _ _ => rfl,
    fun x => ⟨(mulLePow_9 (hn _).1 ((oneBound_3 _).trans_eq (pow_zero (2 : ℝ)).symm)).trans_eq
      (by rw [add_zero]), (hn _).2.mul (SignTypeExactsCondition.adjoinEqTop _).epImpl⟩,
    fun c hc => (((hR c hc).mvPolynomialIdentity_6 (zMod T → {s // s ∉ Set.range em} → F)).frameGt E).congr
      (fun z a b => ?_) fun z a b => ?_⟩
  · simp only [E, Equiv.trans_apply]
    rw [mul_assoc, ← submoduleIdentity_58, EmbeddingLike.apply_eq_iff_eq]
  · dsimp only
    congr 2
    funext g j; rcases j with _ | ⟨_ | _, _⟩ <;> rfl
end

end
end ArithmeticProofFramework.DyadicCycleBound
