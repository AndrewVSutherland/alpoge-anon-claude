module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.IntegralIdentity

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.SetoidSubsetConvexHullTheory
open Flat (Vleft)
variable {Ω P : Type} [Fintype Ω] [Fintype P] [DecidableEq P] (G : Flat) (w : Ω → ℚ)
  (y : P → EuclideanPlane) {κ : P → Setoid Ω} {σ : Setoid Ω}

omit [Fintype Ω] in
private theorem quotientIdentity_3 {s : Setoid Ω} (h : s ≤ σ) (x : Ω) :
    Quotient.mk σ (Quotient.mk s x).out = Quotient.mk σ x :=
  Quotient.sound (h (Quotient.mk_out x))

open Classical in
private theorem quotientIdentity_2 {S : Finset P} (hS : S.Nonempty) (h : ∀ u ∈ S, κ u ≤ σ) (q : P)
    (z : ∀ p, Quotient (κ p) × Quotient σ) :
    rationalInProof S q (fun _ a => Quotient.mk σ a.out) (elimPos w fun p => Quotient.mk (κ p)) z =
      ∑ x, if ∀ p, (z p).1 = Quotient.mk (κ p) x ∧ (p = q → (z p).2 = Quotient.mk σ x)
        then w x else 0 := by
  obtain ⟨o, ho⟩ := hS
  simp only [rationalInProof, elimPos]
  split_ifs with hA
  · refine sum_congr rfl fun x _ => hqEq ⟨fun hx p => ⟨hx p, fun hp => ?_⟩, fun hx p => (hx p).1⟩
    subst hp
    rw [← hA o ho, hx o, quotientIdentity_3 (h o ho)]
  · refine (sum_eq_zero fun x _ => ite_eq_right fun hx => hA fun u hu => ?_).symm
    rw [(hx u).1, quotientIdentity_3 (h u hu), (hx q).2 rfl]

omit [Fintype P] in
theorem integralIdentityIdentity_15 {S : Finset P} (hS : S.Nonempty) : (G.g fun v : S => y v) = integralIdentity y S := by
  haveI := hS.to_subtype
  exact (G.vleftIdentity _).trans (vleftEqIntegralIdentity y S)

omit [Fintype Ω] [Fintype P] in
private theorem setoidBound_7 {N : Finset P} {u : P} (h : u ∉ N → κ u ≤ σ) :
    setoidInProof_8 κ N σ u ≤ σ := by
  by_cases hN : u ∈ N
  · rw [setoidIdentity_8 κ σ hN]; exact inf_le_right
  · rw [setoidIdentity_3 κ σ hN]; exact h hN

private theorem integralIdentityBound_4 {S : Finset P} (hS : S.Nonempty) (h : ∀ u ∈ S, κ u ≤ σ) (q : P) :
    polynomialElimPos G w y (setoidInProof_8 κ {q} σ) ≤ polynomialElimPos G w y κ + (integralIdentity y (insert q S) - integralIdentity y S) * submoduleCard_2 σ := by
  classical
  have key := TensorValuation.polynomialBound G.toTensorValuation (elimPos w fun p => Quotient.mk (κ p)) y S hS
    (fun p (a : Quotient (κ p)) => Quotient.mk σ a.out) (fun x hx u hu v hvImpl => by
      obtain ⟨x₀, hx₀⟩ := existsExistsNeZeroOfSumNeZeroIteEq hx
      simp only [hx₀, quotientIdentity_3 (h u hu), quotientIdentity_3 (h v hvImpl)]) q
  rw [integralIdentityIdentity_15 G y (insert_nonempty q S), integralIdentityIdentity_15 G y hS, Fintype.card_eq_nat_card] at key
  refine (G.finrankBound (IsRationalTensorRestriction.sub' (fun p a => (Quotient.mk (κ p) a.out, Quotient.mk σ a.out))
    fun z => ?_) y).trans key
  refine Eq.trans ?_ (quotientIdentity_2 w hS h q _).symm
  refine sum_congr rfl fun x _ => hqEq (forall_congr' fun p => ?_)
  rw [Quotient.eq_mk_iff_out, Quotient.eq, Quotient.eq]
  generalize (z p).out = a
  by_cases hp : p = q
  · subst hp
    rw [setoidIdentity_8 κ σ (mem_singleton_self p)]
    exact Setoid.inf_iff_and.trans (by simp)
  · rw [setoidIdentity_3 κ σ (by simpa using hp)]
    exact (and_iff_left fun hq => (hp hq).elim).symm

theorem integralIdentityBound_2 {S : Finset P} (hS : S.Nonempty) (h : ∀ u ∈ S, κ u ≤ σ) (N : Finset P) :
    polynomialElimPos G w y (setoidInProof_8 κ N σ) ≤ polynomialElimPos G w y κ + (integralIdentity y (N ∪ S) - integralIdentity y S) * submoduleCard_2 σ := by
  induction N using Finset.induction_on with
  | empty => simp [setoidIdentity_12]
  | insert q N hq ih =>
    have step := integralIdentityBound_4 G w y (κ := setoidInProof_8 κ N σ) (hS.mono subset_union_right)
      (fun u hu => setoidBound_7 fun hN => h u ((mem_union.1 hu).resolve_left hN)) q
    rw [← setoidIdentity_15, ← insert_union] at step
    linarith

variable {Γ : Type} [Group Γ] [MulAction Γ Ω]

def TellCondition (Γ : Type) [Group Γ] [MulAction Γ Ω] (s : Setoid Ω) : Prop :=
  ∀ (g : Γ) x x', s x x' → s (g • x) (g • x')

def TellCondition_2 (Γ : Type) [Group Γ] [MulAction Γ Ω] (s : Setoid Ω) : Prop :=
  ∀ x x', ∃ g : Γ, s (g • x) x'

omit [Fintype Ω] in
theorem setoidInProof_11 : TellCondition Γ (⊤ : Setoid Ω) := fun _ _ _ _ => trivial

omit [Fintype Ω] [Fintype P] in
theorem TellCondition.setoidInProof_8 (h : ∀ p, TellCondition Γ (κ p)) (hσ : TellCondition Γ σ) (N : Finset P) (p : P) :
    TellCondition Γ (setoidInProof_8 κ N σ p) := by
  unfold SetoidSubsetConvexHullTheory.setoidInProof_8
  split_ifs
  · exact fun g x x' hx => Setoid.inf_iff_and.2
      ⟨h p g x x' (Setoid.inf_iff_and.1 hx).1, hσ g x x' (Setoid.inf_iff_and.1 hx).2⟩
  · exact h p

omit [Fintype Ω] in
theorem TellCondition_2.mono {s s' : Setoid Ω} (h : TellCondition_2 Γ s) (hs : s ≤ s') : TellCondition_2 Γ s' :=
  fun x x' => let ⟨g, hg⟩ := h x x'; ⟨g, hs hg⟩

@[reducible] def TellCondition.mulActionQuotient {s : Setoid Ω} (h : TellCondition Γ s) : MulAction Γ (Quotient s) where
  smul g := Quotient.map (g • ·) (h g)
  one_smul a := Quotient.inductionOn a fun x => congrArg (Quotient.mk s) (one_smul Γ x)
  mul_smul g g' a := Quotient.inductionOn a fun x => congrArg (Quotient.mk s) (mul_smul g g' x)

def TellCondition.cardLeFactorial {s : Setoid Ω} (h : TellCondition Γ s) : Γ →* Equiv.Perm (Quotient s) :=
  letI := h.mulActionQuotient
  MulAction.toPermHom Γ (Quotient s)

omit [Fintype Ω] in
theorem TellCondition.quotientIdentity {s : Setoid Ω} (h : TellCondition Γ s) (g : Γ) (x : Ω) :
    h.cardLeFactorial g (Quotient.mk s x) = Quotient.mk s (g • x) := rfl

variable {w}

private theorem integralIdentityLeSetoid_2 (hw : ∀ (g : Γ) x, w (g • x) = w x) (h0 : w ≠ 0)
    (hκ : ∀ p, TellCondition Γ (κ p)) (hsep : ∀ x x', (∀ p, κ p x x') → x = x') (hσ : TellCondition Γ σ)
    (hσ' : TellCondition_2 Γ σ) {S : Finset P} (hS : ∀ p ∉ S, κ p = ⊤) {u : P} (hu : u ∈ S) (h : κ u ≤ σ)
    (q : P) :
    polynomialElimPos G w y κ + (integralIdentity y (insert q S) - integralIdentity y S) * submoduleCard_2 σ ≤ polynomialElimPos G w y (setoidInProof_8 κ {q} σ) := by
  classical
  letI := hσ.mulActionQuotient
  haveI : MulAction.IsPretransitive Γ (Quotient σ) :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun x x' =>
      let ⟨g, hg⟩ := hσ' x x'; ⟨g, Quotient.sound hg⟩⟩
  have hg := polynomialBound_4 G (fun p => (hκ p).cardLeFactorial) (elimPos w fun p => Quotient.mk (κ p))
    (elimPosNeZero h0 fun x x' hx => hsep x x' fun p => Quotient.exact (hx p)) (fun g x => by
    unfold elimPos
    rw [← Equiv.sum_comp (MulAction.toPerm g)]
    refine sum_congr rfl fun x' _ => ?_
    simp only [MulAction.toPerm_apply, hw, ← TellCondition.quotientIdentity (hκ _), EmbeddingLike.apply_eq_iff_eq]
    exact hqEq Iff.rfl) S (fun v hvImpl x a => by
    rw [Function.update_eq_self_iff.2 (Quotient.inductionOn₂ (motive := (· = ·)) a (x v) fun b c =>
      Quotient.sound (Setoid.eq_top_iff.1 (hS v hvImpl) b c))]) hu
    (fun p (a : Quotient (κ p)) => Quotient.mk σ a.out) (fun g x => Quotient.inductionOn x fun b =>
      (quotientIdentity_3 h (g • b)).trans (congrArg (g • ·) (quotientIdentity_3 h b)).symm) y q
  rw [vleftEqIntegralIdentity, vleftEqIntegralIdentity, Fintype.card_eq_nat_card] at hg
  refine hg.trans (G.finrankBound (elimPos_6 w _ (fun p (z : Quotient (κ p) × Quotient σ) x =>
    z.1 = Quotient.mk (κ p) x ∧ (p = q → z.2 = Quotient.mk σ x)) (fun p z x x' e hz => ?_)
    fun z => (quotientIdentity_2 w (singleton_nonempty u)
      (fun v hvImpl => by rw [mem_singleton.1 hvImpl]; exact h) q z).trans
        (sum_congr rfl fun _ _ => hqEq Iff.rfl)) y)
  have hl := Quotient.exact e
  refine ⟨hz.1.trans (Quotient.sound (setoidBound_3 κ {q} σ p hl)), fun hp => (hz.2 hp).trans ?_⟩
  rw [setoidIdentity_8 κ σ (mem_singleton.2 hp)] at hl
  exact Quotient.sound (Setoid.inf_iff_and.1 hl).2

theorem integralIdentityLeSetoid (hw : ∀ (g : Γ) x, w (g • x) = w x) (h0 : w ≠ 0)
    (hκ : ∀ p, TellCondition Γ (κ p)) (hsep : ∀ x x', (∀ p, κ p x x') → x = x') (hσ : TellCondition Γ σ)
    (hσ' : TellCondition_2 Γ σ) {S : Finset P} (hS : ∀ p ∉ S, κ p = ⊤) {u : P} (hu : u ∈ S) (h : κ u ≤ σ)
    (N : Finset P) :
    polynomialElimPos G w y κ + (integralIdentity y (N ∪ S) - integralIdentity y S) * submoduleCard_2 σ ≤ polynomialElimPos G w y (setoidInProof_8 κ N σ) := by
  induction N using Finset.induction_on with
  | empty => simp [setoidIdentity_12]
  | insert q N hq ih =>
    have step := integralIdentityLeSetoid_2 G y hw h0 (TellCondition.setoidInProof_8 hκ hσ N) (fun x x' hx =>
      hsep x x' fun p => setoidBound_3 κ N σ p (hx p)) hσ hσ' (S := N ∪ S) (fun p hp => by
        rw [mem_union, not_or] at hp; rw [setoidIdentity_3 κ σ hp.1, hS p hp.2])
      (mem_union_right N hu) (setoidBound_7 fun _ => h) q
    rw [← setoidIdentity_15, ← insert_union] at step
    linarith

end ArithmeticProofFramework.FlatRealization.SetoidSubsetConvexHullTheory
