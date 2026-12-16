module

public import P.Framework.TensorValuations.DyadicCycleApproximation.SubmoduleSpanCondition
public import P.Framework.TensorValuations.LabelledTensors.OfIsomorphic

@[expose] public section

open Finset

namespace ArithmeticProofFramework.ForAllDataTranscendentalCondition.UnusedVariablesUnusedSectionVarsTheory

open DyadicCycleBound

variable {V P Y Y' : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype Y]
  [Fintype Y'] {weierstrassCurveSubmodule : V → Type} {en : P → Bool → V}

def ToGrpAlgebraicCondition (en : P → Bool → V) (Y : Type) [Fintype Y] (t : (∀ v, weierstrassCurveSubmodule v) → ℤ) : Prop :=
  ∃ A : ∀ v, weierstrassCurveSubmodule v → (P → Y) → SignType,
    (∀ v x y y', (∀ p, (∃ b, en p b = v) → y p = y' p) → A v x y = A v x y') ∧
    ∀ x, t x = ∑ y : P → Y, ∏ v, (A v (x v) y : ℤ)

omit [DecidableEq V] in
theorem ToGrpAlgebraicCondition.equivOfCardEqSumEquiv {t : (∀ v, weierstrassCurveSubmodule v) → ℤ} (h : ToGrpAlgebraicCondition en Y t)
    (hY : Fintype.card Y' = Fintype.card Y) : ToGrpAlgebraicCondition en Y' t := by
  obtain ⟨A, hA, ht⟩ := h
  let e : Y' ≃ Y := Fintype.equivOfCardEq hY
  refine ⟨fun v x y => A v x (e ∘ y), fun v x y y' hy => hA v x _ _ fun p hp =>
    congrArg e (hy p hp), fun x =>
    (ht x).trans (Fintype.sum_equiv ((Equiv.refl P).arrowCongr e) _ _ fun _ => rfl).symm⟩

theorem powIff_5 {l : ℕ} {t : (∀ v, weierstrassCurveSubmodule v) → ℤ} :
    SignTypeCondition en (fun _ => l) t ↔ ToGrpAlgebraicCondition en (Fin (2 ^ l)) t :=
  Iff.rfl

omit [DecidableEq V] in
theorem edgeInProof_2 [Nonempty V] : ToGrpAlgebraicCondition (weierstrassCurveSubmodule := weierstrassCurveSubmodule) en Y 0 :=
  ⟨fun _ _ _ => 0, fun _ _ _ _ _ => rfl, fun x => by simp⟩

omit [DecidableEq V] in
theorem ToGrpAlgebraicCondition.eqOrNeAbsZero {t : (∀ v, weierstrassCurveSubmodule v) → ℤ} (h : ToGrpAlgebraicCondition en Y t) (x : ∀ v, weierstrassCurveSubmodule v) :
    |t x| ≤ Fintype.card Y ^ Fintype.card P := by
  obtain ⟨A, -, ht⟩ := h
  rw [ht x]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 fun y _ => ?_).trans (by simp))
  rw [abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun v _ => by cases A v (x v) y <;> simp

omit [DecidableEq V] in
theorem edgeVIdentity {N : Type} [Fintype N] [Nonempty P]
    (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v)
    {t : N → (∀ v, weierstrassCurveSubmodule v) → ℤ} (ht : ∀ c, ToGrpAlgebraicCondition en Y (t c)) : ToGrpAlgebraicCondition en (Y × N) (∑ c, t c) := by
  classical
  choose A hA ht using ht
  obtain ⟨p₀⟩ := ‹Nonempty P›
  choose q b hq using fun v => hc (fun u => ∃ p b, en p b = u)
    (fun p => ⟨fun _ => ⟨p, true, rfl⟩, fun _ => ⟨p, false, rfl⟩⟩) _ v ⟨p₀, false, rfl⟩
  let B : ∀ v, weierstrassCurveSubmodule v → (P → Y × N) → SignType := fun v x y =>
    if ∀ p, (∃ b, en p b = v) → (y p).2 = (y (q v)).2 then A (y (q v)).2 v x (Prod.fst ∘ y) else 0
  refine ⟨B, fun v x y y' hy => ?_, fun x => ?_⟩
  · simp only [B, hy _ ⟨_, hq v⟩]
    exact if_congr (forall_congr' fun p => imp_congr_right fun hp => by rw [hy p hp])
      (hA _ v x _ _ fun p hp => congrArg Prod.fst (hy p hp)) rfl
  simp only [Finset.sum_apply, ht, ← Fintype.sum_prod_type']
  refine Fintype.sum_of_injective (fun a p => (a.2 p, a.1)) (fun a a' h => Prod.ext
    (congrArg Prod.snd (congrFun h p₀)) (funext fun p => congrArg Prod.fst (congrFun h p))) _ _
    (fun z hz => ?_) fun a => prod_congr rfl fun v _ => by simp [B, Function.comp_def]
  by_contra h0
  have hvImpl : ∀ v p, (∃ b, en p b = v) → (z p).2 = (z (q v)).2 := fun v => by_contra fun hn =>
    prod_ne_zero_iff.1 h0 v (mem_univ _) (by simp only [B, if_neg hn, SignType.coe_zero])
  have key : ∀ u, (z (q u)).2 = (z p₀).2 := fun u => hc (fun u => (z (q u)).2 = (z p₀).2)
    (fun p => by rw [← hvImpl _ p ⟨false, rfl⟩, ← hvImpl _ p ⟨true, rfl⟩]) _ u (hvImpl _ p₀ ⟨false, rfl⟩).symm
  exact hz ⟨((z p₀).2, Prod.fst ∘ z), funext fun p =>
    Prod.ext rfl ((key (en p false)).symm.trans (hvImpl _ p ⟨false, rfl⟩).symm)⟩

theorem sumGt_15 [Nonempty P]
    (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v)
    {l w J : ℕ} (hJImpl : J ≤ 2 ^ w) (t : Fin J → (∀ v, weierstrassCurveSubmodule v) → ℤ) (s : Finset (Fin J))
    (ht : ∀ j, SignTypeCondition en (fun _ => l) (t j)) :
    SignTypeCondition en (fun _ => l + w) (∑ j ∈ s, t j) := by
  classical
  have : Nonempty V := ⟨en (Classical.arbitrary P) false⟩
  let u : Fin (2 ^ w) → (∀ v, weierstrassCurveSubmodule v) → ℤ := fun k =>
    if h : (k : ℕ) < J then (if ⟨k, h⟩ ∈ s then t ⟨k, h⟩ else 0) else 0
  rw [powIff_5, ← Fintype.sum_ite_mem, Fintype.sum_of_injective (Fin.castLE hJImpl)
    (Fin.castLE_injective hJImpl) _ u (fun k hk => dif_neg fun h => hk ⟨⟨k, h⟩, rfl⟩)
    fun j => by simp [u]]
  exact (edgeVIdentity hc fun k => by simp only [u]; split_ifs; exacts [ht _, edgeInProof_2, edgeInProof_2]
    ).equivOfCardEqSumEquiv (by simp [pow_add])

abbrev ArithmeticHyperbolicCarrier (en : P → Bool → V) (v : V) : Type := {q : P × Bool // en q.1 q.2 = v}

def edgeInProof (en : P → Bool → V) (Y : Type) [DecidableEq Y] (z : ∀ v, ArithmeticHyperbolicCarrier en v → Y) : ℚ :=
  if ∀ p, z (en p false) ⟨(p, false), rfl⟩ = z (en p true) ⟨(p, true), rfl⟩ then 1 else 0

variable [DecidableEq Y]

omit [Fintype V] [DecidableEq V] [DecidableEq P] [Fintype Y] in
theorem integralInProof_13 : Integral (edgeInProof en Y) := fun z => by
  unfold edgeInProof
  split_ifs
  exacts [⟨1, Int.cast_one.symm⟩, ⟨0, Int.cast_zero.symm⟩]

omit [Fintype V] [DecidableEq V] [DecidableEq P] [Fintype Y] in
theorem valueNeZero_144 [Nonempty Y] : edgeInProof en Y ≠ 0 := fun h => by
  simpa [edgeInProof] using congrFun h fun _ _ => Classical.arbitrary Y

theorem logIdentityGt : MaxCondition (logIdentity en fun _ => Y) (edgeInProof en Y) :=
  MaxCondition.sub' (fun _ a q => a q.1.1) fun _ => rfl

theorem existsSumOfInjective {X : V → Type} {n : ℕ}
    (A : ∀ v, X v → (Fin n → ArithmeticHyperbolicCarrier en v → Y) → SignType) (r : ∀ v, weierstrassCurveSubmodule v → X v) :
    ∃ t : (∀ v, weierstrassCurveSubmodule v) → ℤ, ToGrpAlgebraicCondition en (Fin n → Y) t ∧
      ∀ x, cardInProof_7 A (tensorPower n (edgeInProof en Y)) (fun v => r v (x v)) = t x := by
  classical
  let e : (P → Fin n → Y) → ∀ v, Fin n → ArithmeticHyperbolicCarrier en v → Y := fun y _ i q => y q.1.1 i
  refine ⟨fun x => ∑ y, ∏ v, (A v (r v (x v)) (e y v) : ℤ), ⟨fun v x y => A v (r v x) (e y v),
    fun v x y y' hy => congrArg (A v (r v x)) (funext fun i => funext fun q =>
      congrFun (hy q.1.1 ⟨q.1.2, q.2⟩) i), fun _ => rfl⟩, fun x => ?_⟩
  unfold cardInProof_7 applyTensorMaps
  push_cast
  refine (Fintype.sum_of_injective e (fun y y' h => funext fun p => funext fun i =>
    congrFun (congrFun (congrFun h (en p false)) i) ⟨(p, false), rfl⟩) _ _ (fun z hz => ?_)
    fun y => ?_).symm
  · by_contra h0
    have hz' : ∀ i p, z (en p false) i ⟨(p, false), rfl⟩ = z (en p true) i ⟨(p, true), rfl⟩ :=
      fun i p => by_contra fun hn =>
        prod_ne_zero_iff.1 (right_ne_zero_of_mul h0) i (mem_univ _) (if_neg fun h => hn (h p))
    exact hz ⟨fun p i => z (en p false) i ⟨(p, false), rfl⟩, funext fun v => funext fun i =>
      funext fun ⟨⟨p, b⟩, hq⟩ => by subst hq; cases b; exacts [rfl, hz' i p]⟩
  · simp [tensorPower, edgeInProof, e]

end ArithmeticProofFramework.ForAllDataTranscendentalCondition.UnusedVariablesUnusedSectionVarsTheory
