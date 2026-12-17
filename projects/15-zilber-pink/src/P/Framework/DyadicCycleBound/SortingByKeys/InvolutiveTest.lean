module
public import P.Framework.DyadicCycleBound.SortingByKeys.SubmoduleSystem
public import P.Framework.DyadicCycleBound.SortingByKeys.InlIdentityInlCondition

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.GalIsDedekindDomainTheory
open Finset hPowIdentity_7 Classical
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
noncomputable section
attribute [local instance] Val.aevalEqZero_2

variable {ι X submoduleSubmonoidEnd subringInProof_43 : Type} [Fintype X]

def ixImpl (z : X) : ℕ := Fintype.equivFin X z
lemma injectiveInProof_18 : (ixImpl : X → ℕ).Injective :=
  Fin.val_injective.comp (Fintype.equivFin X).injective
lemma cardStrictBound_3 (z : X) : ixImpl z < card X :=
  (Fintype.equivFin X z).isLt

def epsilonInProof_3 (ρ : X → X) : X → Fin 3 → ℕ := Classical.epsilon fun a => ∀ y, ComplIsComplStepRevData (ixImpl y) (a (ρ y)) (a y)

lemma iffEpsilonCard (ρ : Equiv.Perm X) : (∀ y i, epsilonInProof_3 ρ y i < card X) ∧
    (∀ b : X → Fin 3 → ℕ, (∀ y, ComplIsComplStepRevData (ixImpl y) (b (ρ y)) (b y)) ↔ b = epsilonInProof_3 ρ) ∧
    ∀ y z, epsilonInProof_3 ρ y 0 = epsilonInProof_3 ρ z 0 → ρ.SameCycle y z := by
  obtain ⟨a, -, hlt, hiff, huniq, -, -⟩ := existsEquivPerm ρ⁻¹ ixImpl injectiveInProof_18 cardStrictBound_3
  have key : ∀ b : X → Fin 3 → ℕ, (∀ y, ComplIsComplStepRevData (ixImpl y) (b (ρ y)) (b y)) ↔ b = a := by
    intro b
    rw [← hiff b]
    constructor
    · intro h y; simpa using h (ρ⁻¹ y)
    · intro h y; simpa using h (ρ y)
  have hl : epsilonInProof_3 ρ = a := (key _).1 (Classical.epsilon_spec (p := fun a => ∀ y, ComplIsComplStepRevData (ixImpl y) (a (ρ y)) (a y))
    ⟨a, (key a).2 rfl⟩)
  subst hl
  have hL := (key (epsilonInProof_3 ρ)).2 rfl
  have cardEqPos : ∀ n y, epsilonInProof_3 ρ y 1 = n → ∃ s, ρ.SameCycle y s ∧ epsilonInProof_3 ρ s 1 = 0 ∧ epsilonInProof_3 ρ s 0 = epsilonInProof_3 ρ y 0 := by
    intro n
    induction n with
    | zero => exact fun y h => ⟨y, .refl _ _, h, rfl⟩
    | succ n ih =>
      intro y hy
      obtain ⟨h0, -, h2, h3⟩ := hL y
      by_cases e : epsilonInProof_3 ρ y 0 = ixImpl y
      · have := (h2 e).1; omega
      obtain ⟨s, hs, hs1, hs0⟩ := ih (ρ y) (by have := (h3 e).1; omega)
      exact ⟨s, (Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)).trans hs, hs1, hs0.trans h0.symm⟩
  refine ⟨hlt, key, fun y z h => ?_⟩
  obtain ⟨s, hs, hs1, hs0⟩ := cardEqPos _ y rfl
  obtain ⟨t, ht, ht1Impl, ht0Impl⟩ := cardEqPos _ z rfl
  obtain rfl : s = t := huniq s t (by rw [hs0, ht0Impl, h]) (by rw [hs1, ht1Impl])
  exact hs.trans ht.symm

omit [Fintype X] in
lemma powDistinct_9 {μ σ : X → X} (hμ : μ.Involutive) (hZDistinct_2 : ∀ z, μ z ≠ z) (hZDistinct : ∀ z, σ z ≠ z) (hσ : σ.Involutive)
    (n : ℕ) : ∀ z, (μ ∘ σ)^[n] z ≠ μ z := by
  induction n using Nat.twoStepInduction with
  | zero => exact fun z h => hZDistinct_2 z h.symm
  | one => exact fun z h => hZDistinct z (hμ.injective h)
  | more n ih _ =>
    intro z h
    rw [Function.iterate_succ', Function.iterate_succ] at h
    simp only [Function.comp_apply] at h
    have h' := congrArg σ (hμ.injective h)
    rw [hσ] at h'
    exact ih (μ (σ z)) (by rw [h', hμ])

def resultantIffRoots (μ σ : X → X) (z : X) : F := adjoinEqTop (epsilonInProof_3 (μ ∘ σ) z 0 < epsilonInProof_3 (μ ∘ σ) (μ z) 0)

lemma addIdentity_253 {μ σ : X → X} (hμ : μ.Involutive) (hZDistinct_2 : ∀ z, μ z ≠ z) (hσ : σ.Involutive) (hZDistinct : ∀ z, σ z ≠ z)
    (z : X) : resultantIffRoots μ σ (μ z) = resultantIffRoots μ σ z + 1 ∧ resultantIffRoots μ σ (σ z) = resultantIffRoots μ σ z + 1 := by
  let ρ : Equiv.Perm X := (hσ.toPerm σ).trans (hμ.toPerm μ)
  obtain ⟨-, hiff, hscImpl⟩ := iffEpsilonCard ρ
  have hL := (hiff (epsilonInProof_3 ρ)).2 rfl
  change (∀ y, ComplIsComplStepRevData (ixImpl y) (epsilonInProof_3 (μ ∘ σ) (μ (σ y))) (epsilonInProof_3 (μ ∘ σ) y)) at hL
  have inv : ∀ y, epsilonInProof_3 (μ ∘ σ) (μ (σ y)) 0 = epsilonInProof_3 (μ ∘ σ) y 0 := fun y => (hL y).1.symm
  have aevalDistinct : epsilonInProof_3 (μ ∘ σ) z 0 ≠ epsilonInProof_3 (μ ∘ σ) (μ z) 0 := fun h => by
    obtain ⟨k, -, hk⟩ := (hscImpl z (μ z) h).exists_pow_eq'
    rw [Equiv.Perm.coe_pow] at hk
    exact powDistinct_9 hμ hZDistinct_2 hZDistinct hσ k z hk
  have e1 : epsilonInProof_3 (μ ∘ σ) (σ z) 0 = epsilonInProof_3 (μ ∘ σ) (μ z) 0 := by rw [← inv (σ z), hσ]
  have e2 := inv z
  simp only [resultantIffRoots, hμ z, e1, e2]
  rcases lt_or_gt_of_ne aevalDistinct with h | h
  · rw [oneIdentity_2 h, valueEqZero_9 (lt_asymm h)]; exact ⟨by decide, by decide⟩
  · rw [valueEqZero_9 (lt_asymm h), oneIdentity_2 h]; exact ⟨by decide, by decide⟩

private lemma iffArbitraryKIdentity {κ : Type} [Nonempty κ] {w e : ℕ} (he : e < 2 ^ w) {a b : (κ → F) → Fin 3 → Fin w → F}
    {c : (κ → F) → F} (ha : ∀ j t, CompCondition (a · j t)) (hb : ∀ j t, CompCondition (b · j t)) (hc : CompCondition c) :
    SubmoduleValCondition (311 * w + 52) fun y => adjoinEqTop ((c y = 1 ↔ normedFieldEqNorm (a y 0) < e) ∧ normedFieldEqNorm (a y 0) = normedFieldEqNorm (b y 0) ∧
      ((c y = 1 → normedFieldEqNorm (a y 1) = normedFieldEqNorm (b y 1) + 1 ∧ normedFieldEqNorm (b y 2) = normedFieldEqNorm (a y 2) + 1) ∧
        (¬ c y = 1 → normedFieldEqNorm (a y 0) = e ∧ normedFieldEqNorm (a y 1) = 0 ∧ normedFieldEqNorm (b y 2) = 0))) := by
  have lc : ∀ r : F, CompCondition fun _ : κ → F => r := fun r => ⟨Classical.arbitrary κ, fun _ => r, fun _ => rfl⟩
  have hZImpl : normedFieldEqNorm (valuationLeOne w 0) = 0 := kIdentity (by positivity)
  have hv0Impl : (0 : F).val = 0 := rfl
  have hv1 : (1 : F).val = 1 := rfl
  have hNeInProof : ¬ (0 : F) = 1 := by decide
  have add : ∀ (p q : (κ → F) → Fin w → F) (k : ℕ) (r : F), k < 2 ^ w → (∀ t, CompCondition (p · t)) → (∀ t, CompCondition (q · t)) →
      SubmoduleValCondition (6 * w + 1) fun y => adjoinEqTop (normedFieldEqNorm (p y) = normedFieldEqNorm (q y) + k + r.val) := fun p q k r hk hp hq =>
    submoduleInProof_40 (submoduleGtAdd w (a := q) (b := fun _ => valuationLeOne w k) (c := p) (ci := fun _ => r) hq (fun t => lc _) hp (lc r))
      fun y => by rw [kIdentity hk]
  have cmp := submoduleSubmoduleGt_5.submoduleGt_7 w (a := (a · 0)) (b := fun _ => valuationLeOne w e) (ci := fun _ => 0) (co := c) (ha 0)
    (fun t => lc _) (lc 0) hc
  have z := fun t => lc (valuationLeOne w 0 t)
  have h3 := submoduleGt_3 (add (a · 1) (b · 1) 0 1 (by positivity) (ha 1) (hb 1))
    (add (b · 2) (a · 2) 0 1 (by positivity) (hb 2) (ha 2))
  have h4 := submoduleGt_3 (add (a · 0) (fun _ => valuationLeOne w 0) e 0 he (ha 0) z)
    (submoduleGt_3 (add (a · 1) (fun _ => valuationLeOne w 0) 0 0 (by positivity) (ha 1) z)
      (add (b · 2) (fun _ => valuationLeOne w 0) 0 0 (by positivity) (hb 2) z))
  have hif := submoduleIdentity_8 hc h3 h4
  simp only [submoduleInProof_163] at hif
  have h0 := add (a · 0) (b · 0) 0 0 (by positivity) (ha 0) (hb 0)
  refine submoduleInProof_27 (submoduleInProof_40 (submoduleGt_3 cmp (submoduleGt_3 h0 hif)) fun y => propextExactsEq ?_) (by omega)
  simp only [kIdentity he, hZImpl, hv0Impl, hv1, hNeInProof, and_false, or_false, Nat.add_zero, Nat.zero_add]

lemma submoduleEqPowIdentity [Nonempty ι] {w e : ℕ} (he : e < 2 ^ w) {a b : (ι → F) → Fin 3 × Fin w → F} (ha : ∀ i, CompCondition (a · i))
    (hb : ∀ i, CompCondition (b · i)) : SubmoduleValCondition (400 * (w + 1)) fun x =>
      adjoinEqTop (ComplIsComplStepRevData e (fun i => normedFieldEqNorm fun t => b x (i, t)) fun i => normedFieldEqNorm fun t => a x (i, t)) := by
  have lit : ∀ {g : (ι → F) → F}, CompCondition g → CompCondition fun y : ι ⊕ Unit → F => g fun i => y (.inl i) := fun {g} hg => by
    obtain ⟨i, φ, h⟩ := hg; exact ⟨.inl i, φ, fun y => h _⟩
  have hc : CompCondition fun y : ι ⊕ Unit → F => y (.inr ()) := ⟨.inr (), id, fun _ => rfl⟩
  refine submoduleInProof_27 (submoduleGt_6 (iffArbitraryKIdentity he (a := fun y j t => a (fun i => y (.inl i)) (j, t))
    (b := fun y j t => b (fun i => y (.inl i)) (j, t)) (fun j t => lit (ha (j, t))) (fun j t => lit (hb (j, t))) hc)
    (fun x _ => adjoinEqTop (normedFieldEqNorm (fun t => a x (0, t)) < e)) fun x u => ?_) (by simp only [Fintype.card_unit]; omega)
  have hu : ∀ v : F, u = (fun _ => v) ↔ u () = v := fun v => ⟨fun h => h ▸ rfl, fun h => funext fun _ => h⟩
  simp only [Sum.elim_inl, Sum.elim_inr, ComplIsComplStepRevData, hu]
  generalize normedFieldEqNorm (fun t => a x (0, t)) = A0Impl
  generalize normedFieldEqNorm (fun t => a x (1, t)) = A1
  generalize normedFieldEqNorm (fun t => a x (2, t)) = A2
  generalize normedFieldEqNorm (fun t => b x (0, t)) = constantZeroImpl
  generalize normedFieldEqNorm (fun t => b x (1, t)) = B1Impl
  generalize normedFieldEqNorm (fun t => b x (2, t)) = B2Impl
  rcases aIdentity_3 (u ()) with h | h <;> by_cases hlt : A0Impl < e <;> simp [h, hlt, adjoinEqTop] <;> omega

private lemma epsilonIff {w : ℕ} (hX : card X < 2 ^ w) {μ σ : X → X} (hμ : μ.Involutive) (hσ : σ.Involutive)
    (o : X → F) (b : Fin 3 × X × Fin 3 × Fin w → F) :
    (((∀ z, (fun q : Fin 3 × Fin w => b (1, z, q.1, q.2)) = fun q => b (0, μ z, q.1, q.2)) ∧
        ∀ z, (fun q : Fin 3 × Fin w => b (2, z, q.1, q.2)) = fun q => b (1, σ z, q.1, q.2)) ∧
      ∀ j, ComplIsComplStepRevData (ixImpl j) (fun i => normedFieldEqNorm fun t => b (2, j, i, t)) (fun i => normedFieldEqNorm fun t => b (0, j, i, t)) ∧
        (o j = 1 ↔ (normedFieldEqNorm fun t => b (0, j, 0, t)) < (normedFieldEqNorm fun t => b (1, j, 0, t)) ∨
          (normedFieldEqNorm fun t => b (0, j, 0, t)) = (normedFieldEqNorm fun t => b (1, j, 0, t)) ∧ (0 : F) = 1)) ↔
      (b = fun q => valuationLeOne w (epsilonInProof_3 (μ ∘ σ) (![q.2.1, μ q.2.1, μ (σ q.2.1)] q.1) q.2.2.1) q.2.2.2) ∧
        ∀ z, o z = resultantIffRoots μ σ z := by
  obtain ⟨hlt, hiff, -⟩ := iffEpsilonCard ((hσ.toPerm σ).trans (hμ.toPerm μ))
  change ∀ y i, epsilonInProof_3 (μ ∘ σ) y i < card X at hlt
  change ∀ c : X → Fin 3 → ℕ, (∀ y, ComplIsComplStepRevData (ixImpl y) (c (μ (σ y))) (c y)) ↔ c = epsilonInProof_3 (μ ∘ σ) at hiff
  have hNeInProof : ¬ (0 : F) = 1 := by decide
  have hne' : ¬ (1 : F) = 0 := by decide
  have hvImpl : ∀ y i, (normedFieldEqNorm fun t => valuationLeOne w (epsilonInProof_3 (μ ∘ σ) y i) t) = epsilonInProof_3 (μ ∘ σ) y i :=
    fun y i => kIdentity ((hlt y i).trans hX)
  have ho : ∀ z, (o z = 1 ↔ epsilonInProof_3 (μ ∘ σ) z 0 < epsilonInProof_3 (μ ∘ σ) (μ z) 0) ↔ o z = resultantIffRoots μ σ z := by
    intro z
    unfold resultantIffRoots
    rcases aIdentity_3 (o z) with h | h <;> by_cases c : epsilonInProof_3 (μ ∘ σ) z 0 < epsilonInProof_3 (μ ∘ σ) (μ z) 0 <;> simp [h, c, adjoinEqTop, hNeInProof, hne']
  constructor
  · rintro ⟨⟨f1, f2⟩, ringHomDFunLike⟩
    have e1 : ∀ z i t, b (1, z, i, t) = b (0, μ z, i, t) := fun z i t => congrFun (f1 z) (i, t)
    have e2 : ∀ z i t, b (2, z, i, t) = b (0, μ (σ z), i, t) :=
      fun z i t => (congrFun (f2 z) (i, t)).trans (e1 _ _ _)
    have hN : (fun z i => normedFieldEqNorm fun t => b (0, z, i, t)) = epsilonInProof_3 (μ ∘ σ) :=
      (hiff _).1 fun y => by simpa only [e2] using (ringHomDFunLike y).1
    have h0 : ∀ z i, (fun t => b (0, z, i, t)) = valuationLeOne w (epsilonInProof_3 (μ ∘ σ) z i) :=
      fun z i => aIdentity_2 (congrFun (congrFun hN z) i)
    refine ⟨funext fun ⟨k, z, i, t⟩ => ?_, fun z => (ho z).1 ?_⟩
    · fin_cases k
      · exact congrFun (h0 z i) t
      · exact (e1 z i t).trans (congrFun (h0 _ i) t)
      · exact (e2 z i t).trans (congrFun (h0 _ i) t)
    · have := (ringHomDFunLike z).2
      simp only [e1, congrFun (congrFun hN z) 0, congrFun (congrFun hN (μ z)) 0, hNeInProof, and_false, or_false] at this
      exact this
  · rintro ⟨rfl, ho'⟩
    refine ⟨⟨fun z => rfl, fun z => rfl⟩, fun j => ⟨?_, ?_⟩⟩
    · show ComplIsComplStepRevData (ixImpl j) (fun i => normedFieldEqNorm fun t => valuationLeOne w (epsilonInProof_3 (μ ∘ σ) (μ (σ j)) i) t)
        (fun i => normedFieldEqNorm fun t => valuationLeOne w (epsilonInProof_3 (μ ∘ σ) j i) t)
      simp only [hvImpl]
      exact (hiff _).2 rfl j
    · show o j = 1 ↔ (normedFieldEqNorm fun t => valuationLeOne w (epsilonInProof_3 (μ ∘ σ) j 0) t) < (normedFieldEqNorm fun t => valuationLeOne w (epsilonInProof_3 (μ ∘ σ) (μ j) 0) t) ∨
        (normedFieldEqNorm fun t => valuationLeOne w (epsilonInProof_3 (μ ∘ σ) j 0) t) = (normedFieldEqNorm fun t => valuationLeOne w (epsilonInProof_3 (μ ∘ σ) (μ j) 0) t) ∧ (0 : F) = 1
      simp only [hvImpl, hNeInProof, and_false, or_false]
      exact (ho j).2 (ho' j)

lemma submoduleSystemIdentity_17 [Fintype submoduleSubmonoidEnd] [Fintype subringInProof_43] {w : ℕ} (hX : card X < 2 ^ w) {T : (ι → F) → X → submoduleSubmonoidEnd → F}
    {S : (ι → F) → X → subringInProof_43 → F} {r r' o : (ι → F) → X → F} (hT : ∀ z k, CompCondition (T · z k)) (hS : ∀ z k, CompCondition (S · z k))
    (hr : ∀ z, CompCondition (r · z)) (hr' : ∀ z, CompCondition (r' · z)) (ho : ∀ z, CompCondition (o · z)) (μ σ : (ι → F) → X → X) :
    SumProductDefinableOn (fun x => FlipCondition (T x) (r x) (μ x) ∧ FlipCondition (S x) (r' x) (σ x))
      (20000 * card X * (card submoduleSubmonoidEnd + card subringInProof_43 + w + 1) * (w + 2) ^ 2) fun x => ∀ z, o x z = resultantIffRoots (μ x) (σ x) z := by
  rcases isEmpty_or_nonempty X with hXe | hValuePos_32
  · exact SumProductDefinableOn.mono (SumProductDefinableOn.subringLinearMap (submoduleGt (s := 0) (p := fun z x => o x z = resultantIffRoots (μ x) (σ x) z) fun z => isEmptyElim z)
      fun _ _ => Iff.rfl) (by simp) (fun _ _ => trivial) fun _ _ => Iff.rfl
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with rfl | h
    · have := Fintype.card_pos (α := X); rw [pow_zero] at hX; omega
    · exact h
  have hB : Nonempty (ι ⊕ Fin 3 × X × Fin 3 × Fin w) := ⟨.inr (0, Classical.arbitrary X, 0, ⟨0, hw⟩)⟩
  have lit : ∀ {g : (ι → F) → F}, CompCondition g → CompCondition fun y : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F => g fun i => y (.inl i) :=
    fun {g} hg => by obtain ⟨i, φ, h⟩ := hg; exact ⟨.inl i, φ, fun y => h _⟩
  have lb : ∀ q, CompCondition fun y : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F => y (.inr q) := fun q => ⟨.inr q, id, fun _ => rfl⟩
  have lc : ∀ c : F, CompCondition fun _ : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F => c :=
    fun c => ⟨Classical.arbitrary _, fun _ => c, fun _ => rfl⟩
  have H1 := submoduleSystemIdentity_21 hX.le (T := fun (y : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F) => T fun i => y (.inl i)) (r := fun y => r fun i => y (.inl i))
    (v := fun y z (q : Fin 3 × Fin w) => y (.inr (0, z, q.1, q.2))) (o := fun y z q => y (.inr (1, z, q.1, q.2)))
    (fun z k => lit (hT z k)) (fun z => lit (hr z)) (fun _ _ => lb _) (fun _ _ => lb _) fun y => μ fun i => y (.inl i)
  have H2 := submoduleSystemIdentity_21 hX.le (T := fun (y : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F) => S fun i => y (.inl i)) (r := fun y => r' fun i => y (.inl i))
    (v := fun y z (q : Fin 3 × Fin w) => y (.inr (1, z, q.1, q.2))) (o := fun y z q => y (.inr (2, z, q.1, q.2)))
    (fun z k => lit (hS z k)) (fun z => lit (hr' z)) (fun _ _ => lb _) (fun _ _ => lb _) fun y => σ fun i => y (.inl i)
  have H3Impl := submoduleGt fun z => submoduleGt_3 (submoduleEqPowIdentity ((cardStrictBound_3 z).trans hX) (a := fun (y : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F) q => y (.inr (0, z, q.1, q.2)))
    (b := fun y q => y (.inr (2, z, q.1, q.2))) (fun _ => lb _) (fun _ => lb _))
    (submoduleSubmoduleGt_5.submoduleGt_7 w (a := fun (y : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F) t => y (.inr (0, z, 0, t))) (b := fun y t => y (.inr (1, z, 0, t)))
      (ci := fun _ => 0) (co := fun y => o (fun i => y (.inl i)) z) (fun _ => lb _) (fun _ => lb _) (lc 0) (lit (ho z)))
  have H := SumProductDefinableOn.depGt (P := fun y => FlipCondition (T fun i => y (.inl i)) (r fun i => y (.inl i)) (μ fun i => y (.inl i)) ∧
      FlipCondition (S fun i => y (.inl i)) (r' fun i => y (.inl i)) (σ fun i => y (.inl i)))
    (SumProductDefinableOn.depGt (SumProductDefinableOn.mono H1 le_rfl (fun _ h => h.1) fun _ _ => Iff.rfl) (SumProductDefinableOn.mono H2 le_rfl (fun _ h => h.1.2) fun _ _ => Iff.rfl))
    (SumProductDefinableOn.subringLinearMap H3Impl fun _ _ => Iff.rfl)
  refine SumProductDefinableOn.mono (SumProductDefinableOn.elim H (fun x q => valuationLeOne w (epsilonInProof_3 (μ x ∘ σ x) (![q.2.1, μ x q.2.1, μ x (σ x q.2.1)] q.1) q.2.2.1) q.2.2.2)
    ?_) ?_ (fun _ h => h) fun _ _ => Iff.rfl
  · intro x b hP
    simp only [Sum.elim_inl, Sum.elim_inr]
    exact epsilonIff hX (fun z => hP.1.xIdentity_14 z) (fun z => hP.2.xIdentity_14 z) (o x) b
  · simp only [Fintype.card_prod, Fintype.card_fin]
    have h1 : 1 ≤ (w + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have key : card X * (414 * w + 401) ≤ card X * (w + 2) ^ 2 * (8000 * w + 12000) := by
      calc card X * (414 * w + 401) ≤ card X * 1 * (8000 * w + 12000) := by rw [mul_one]; gcongr <;> omega
        _ ≤ _ := by gcongr
    nlinarith [key, Nat.zero_le (card X * (w + 2) ^ 2 * card submoduleSubmonoidEnd), Nat.zero_le (card X * (w + 2) ^ 2 * card subringInProof_43)]

end
end ArithmeticProofFramework.DyadicCycleBound.GalIsDedekindDomainTheory
