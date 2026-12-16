import P.BombieriLangHeights.SearchProcedures.SearchProcedure2

noncomputable section

namespace Arithmetic.SearchHeights

open MvPolynomial V.SchemeSetting Encodable

namespace ArithmeticSearchHeightsCondition_2

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem computableGtDsimpGt {R : β → (ℕ → ℂ) → Prop} {f : α → β} {v : α × ℕ → ℕ} (hR : ComputableEncodeBoundCondition R)
    (hf : Computable f) (hvImpl : Computable v) : ComputableEncodeBoundCondition fun a x => R (f a) fun i => x (v (a, i)) := by
  obtain ⟨E, hE, hAlgebraMapMembership⟩ := hR
  refine ⟨fun a => (E (f a)).map (supportEqAlgebraMap (evenOrOdd fun i => v (a, i))),
    computableGt_56 (ρ := fun p : α × ℕ => evenOrOdd (fun i => v (p.1, i)) p.2) (computableGt_59 hvImpl)
      (hE.comp hf), fun a x => ?_⟩
  dsimp only
  rw [hAlgebraMapMembership]
  refine exists_congr fun y => ?_
  show IsSaturatedImpl _ _ ↔ IsSaturatedImpl _ _
  rw [isSaturatedIff_4, evenOrOddCompApplyGt]

theorem bifAckMembershipGt {P : α → Prop} (hP : ComputablePred P) : ComputableEncodeBoundCondition fun a (_ : ℕ → ℂ) => P a := by
  obtain ⟨inst, hP⟩ := hP
  refine ⟨fun a => bif decide (P a) then [] else [ackMembership], Computable.cond hP (Computable.const _)
    (Computable.const _), fun a x => ?_⟩
  by_cases h : P a
  · simp only [h, decide_true, Bool.cond_true, true_iff]
    exact ⟨0, isSaturated_9 _⟩
  · simp only [h, decide_false, Bool.cond_false, false_iff]
    rintro ⟨y, hy⟩
    have h1 := hy ackMembership (List.mem_singleton_self _)
    rw [valuationEqOne] at h1
    exact one_ne_zero h1

theorem aevalEqZero_104 {p : α → MvPolynomial ℕ ℤ} (hp : SearchProcedureComputableCondition p) : MvPolynomialIdealCondition_2 fun a x => aeval x (p a) = 0 := by
  obtain ⟨c, hc, hcvImpl⟩ := hp
  have key : ∀ a (x y : ℕ → ℂ), (supportEqAlgebraMap (fun j => 2 * j) (c a)).val (normLeBoundedContinuousFunction x y) = aeval x (p a) := by
    intro a x y
    rw [searchProcedureCompDefEq, ← hcvImpl, polynomialIdentity_19]
    congr 1
    funext j
    exact mulIdentity_58 x y j
  have hr : Computable fun a => supportEqAlgebraMap (fun j => 2 * j) (c a) :=
    computableGt_98 (ρ := fun p : α × ℕ => 2 * p.2) (by fun_prop) hc
  refine ⟨⟨fun a => [supportEqAlgebraMap (fun j => 2 * j) (c a)], ComputableAlgebraicNumbers.affineHeightIdeal.logGtRec (Computable.const []) hr, fun a x => ?_⟩,
    ⟨fun a => [pre 1 (supportEqAlgebraMap (fun j => 2 * j) (c a)) ++ [(true, [])]],
      ComputableAlgebraicNumbers.affineHeightIdeal.logGtRec (Computable.const []) (ComputableAlgebraicNumbers.affineHeightIdeal.appendImpl_2 (computableGtPre hr) (Computable.const _)), fun a x => ?_⟩⟩
  · show _ ↔ ∃ y, IsSaturatedImpl _ _
    simp only [isSaturatedIff_6, key, exists_const]
  · show _ ↔ ∃ y, IsSaturatedImpl _ _
    simp only [isSaturatedIff_6, searchProcedureIdentity_2, preEqMul, key, searchProcedureIdentity_3, yIdentity]
    constructor
    · intro h
      exact ⟨fun _ => (aeval x (p a))⁻¹, by simp [h]⟩
    · rintro ⟨y, hy⟩ h
      rw [h, mul_zero, zero_add] at hy
      exact absurd hy (by norm_num)

theorem mapZeroMap {R : α → (ℕ → ℂ) → Prop} (hR : ComputableEncodeBoundCondition R) :
    ∀ a x (σ : ℂ →+* ℂ), R a x → R a (σ ∘ x) := by
  obtain ⟨E, -, hAlgebraMapMembership⟩ := hR
  intro a x σ h
  obtain ⟨y, hy⟩ := (hAlgebraMapMembership a x).1 h
  refine (hAlgebraMapMembership a _).2 ⟨σ ∘ y, fun c hc => ?_⟩
  rw [unfoldEqInProof_18, ← submonoidEndAppEq, hy c hc, map_zero]

theorem computableGtMulIdentityGt {R : α → (ℕ → ℂ) → (ℕ → ℂ) → Prop}
    (hR : ComputableEncodeBoundCondition fun a z => R a (fun i => z (2 * i)) fun i => z (2 * i + 1)) :
    ComputableEncodeBoundCondition fun a x => ∃ y, R a x y := by
  obtain ⟨E, hE, hAlgebraMapMembership⟩ := hR
  refine ⟨fun a => (E a).map (supportEqAlgebraMap evenOrOdd_2), computableGt_56 (ρ := fun p : α × ℕ => evenOrOdd_2 p.2) computableGt_68 hE,
    fun a x => ⟨?_, ?_⟩⟩
  · rintro ⟨y, hy⟩
    obtain ⟨w, hw⟩ := (hAlgebraMapMembership a (normLeBoundedContinuousFunction x y)).1 (by simpa only [mulIdentity_58, addIdentity_38] using hy)
    refine ⟨normLeBoundedContinuousFunction y w, ?_⟩
    show IsSaturatedImpl _ _
    rw [isSaturatedIff_4, evenOrOddCompApplyEq]
    exact hw
  · rintro ⟨u, hu⟩
    refine ⟨fun i => u (2 * i), ?_⟩
    have hu' : IsSaturatedImpl (E a) (normLeBoundedContinuousFunction (normLeBoundedContinuousFunction x fun i => u (2 * i)) fun i => u (2 * i + 1)) := by
      rw [← evenOrOddCompApplyEq, addIdentity_179]
      exact (isSaturatedIff_4 _ _ _).1 hu
    simpa only [mulIdentity_58, addIdentity_38] using (hAlgebraMapMembership a _).2 ⟨_, hu'⟩

theorem flatMapPairMem {R : α × β → (ℕ → ℂ) → Prop} {l : α → List β} (hR : ComputableEncodeBoundCondition R) (hl : Computable l) :
    ComputableEncodeBoundCondition fun a x => ∀ b ∈ l a, R (a, b) x := by
  classical
  obtain ⟨E, hE, hAlgebraMapMembership⟩ := hR
  refine ⟨fun a => (l a).flatMap fun b => (E (a, b)).map (supportEqAlgebraMap (pairInProof_11 (encode b))),
    ComputableAlgebraicNumbers.affineHeightIdeal.computableGtFlatMap hl (h := fun a b => (E (a, b)).map (supportEqAlgebraMap (pairInProof_11 (encode b))))
      (computableGt_56 (ρ := fun p : (α × β) × ℕ => pairInProof_11 (encode p.1.2) p.2)
        (computableGtPair_2 (k := fun p : α × β => encode p.2) (Computable.encode.comp Computable.snd)) hE),
    fun a x => ?_⟩
  simp only [hAlgebraMapMembership]
  show (∀ b ∈ l a, ∃ y, IsSaturatedImpl (E (a, b)) (normLeBoundedContinuousFunction x y)) ↔ ∃ y, IsSaturatedImpl _ (normLeBoundedContinuousFunction x y)
  simp only [isSaturatedIff_5, isSaturatedIff_4, pairIdentity_9]
  constructor
  · intro h
    choose! Y hY using h
    refine ⟨fun n => (decode (α := β) n.unpair.1).elim 0 fun b => Y b n.unpair.2, fun b hb => ?_⟩
    simpa [Nat.unpair_pair, encodek] using hY b hb
  · rintro ⟨y, hy⟩ b hb
    exact ⟨_, hy b hb⟩

theorem computablePair : Computable pairInProof_15 :=
  (by fun_prop : Computable fun e : ℕ => 2 * (1 + Nat.pair e 0) + 1)

theorem computableGtPre_2 {γ : Type} [Primcodable γ] {t : γ → ℕ} {c : γ → SearchProcedure} (ht : Computable t)
    (hc : Computable c) : Computable fun a => pre (t a) (c a) := by
  unfold pre
  exact ComputableAlgebraicNumbers.affineHeightIdeal.map hc (h := fun a m => (m.1, t a :: m.2))
    ((Computable.fst.comp Computable.snd).pair
      (ComputableAlgebraicNumbers.affineHeightIdeal.logGtRec (Computable.snd.comp Computable.snd) (ht.comp Computable.fst)))

theorem computableGtSearchProcedure_6 {E : α × β → List SearchProcedure} (hE : Computable E) :
    Computable fun p : α × β => searchProcedure_5 (E p) (encode p.2) := by
  have h1 : Computable fun q : (α × β) × SearchProcedure => supportEqAlgebraMap (fun j => pairInProof_13 (encode q.1.2) j) q.2 :=
    computableGt_98 (ρ := fun q : ((α × β) × SearchProcedure) × ℕ => pairInProof_13 (encode q.1.1.2) q.2)
      (computableGtPair_3 (k := fun q : (α × β) × SearchProcedure => encode q.1.2)
        (Computable.encode.comp (Computable.snd.comp Computable.fst))) Computable.snd
  have h2 : Computable fun q : (α × β) × SearchProcedure =>
      pre (pairInProof_15 (encode q.1.2)) (supportEqAlgebraMap (pairInProof_13 (encode q.1.2)) q.2) :=
    computableGtPre_2 (computablePair.comp (Computable.encode.comp (Computable.snd.comp Computable.fst))) h1
  unfold searchProcedure_5
  exact ComputableAlgebraicNumbers.affineHeightIdeal.map hE (h := fun p c => pre (pairInProof_15 (encode p.2)) (supportEqAlgebraMap (pairInProof_13 (encode p.2)) c)) h2

theorem computableGtSearchProcedure_10 {l : α → List β} (hl : Computable l) :
    Computable fun a => searchProcedure_8 ((l a).map encode) := by
  unfold searchProcedure_8
  exact ComputableAlgebraicNumbers.affineHeightIdeal.appendImpl_2 (ComputableAlgebraicNumbers.affineHeightIdeal.map (ComputableAlgebraicNumbers.affineHeightIdeal.map hl (h := fun _ b => encode b) (Computable.encode.comp Computable.snd))
      (h := fun _ e => (false, [1, pairInProof_15 e]))
      ((Computable.const false).pair (ComputableAlgebraicNumbers.affineHeightIdeal.logGtRec (ComputableAlgebraicNumbers.affineHeightIdeal.logGtRec (Computable.const [])
        (computablePair.comp Computable.snd)) (Computable.const 1)))) (Computable.const _)

theorem searchProcedureEncodeMem {R : α × β → (ℕ → ℂ) → Prop} {l : α → List β} (hR : ComputableEncodeBoundCondition R) (hl : Computable l) :
    ComputableEncodeBoundCondition fun a x => ∃ b ∈ l a, R (a, b) x := by
  classical
  obtain ⟨E, hE, hAlgebraMapMembership⟩ := hR
  refine ⟨fun a => searchProcedure_8 ((l a).map encode) :: (l a).flatMap fun b => searchProcedure_5 (E (a, b)) (encode b),
    ComputableAlgebraicNumbers.affineHeightIdeal.logGtRec (ComputableAlgebraicNumbers.affineHeightIdeal.computableGtFlatMap hl (h := fun a b => searchProcedure_5 (E (a, b)) (encode b)) (computableGtSearchProcedure_6 hE))
      (computableGtSearchProcedure_10 hl), fun a x => ?_⟩
  simp only [hAlgebraMapMembership]
  show (∃ b ∈ l a, ∃ y, IsSaturatedImpl (E (a, b)) (normLeBoundedContinuousFunction x y)) ↔ ∃ y, IsSaturatedImpl _ (normLeBoundedContinuousFunction x y)
  simp only [iffIsSaturated, searchProcedureEqPair, isSaturatedIff_5, isSaturatedIffPair, yIdentity, pairIdentity_11, pairIdentity_7]
  simp only [List.map_map, Function.comp_def]
  constructor
  · rintro ⟨b, hb, y0Impl, hy0⟩
    let Y : ℕ → ℂ := fun i => if i = 0 then (((l a).filter fun b' => decide (b' = b)).length : ℂ)⁻¹ else
      if (i - 1).unpair.1 = encode b then (if (i - 1).unpair.2 = 0 then 1 else y0Impl ((i - 1).unpair.2 - 1)) else 0
    have hY : ∀ e j, Y (1 + Nat.pair e j) = if e = encode b then (if j = 0 then 1 else y0Impl (j - 1)) else 0 := by
      intro e j
      simp [Y, Nat.unpair_pair]
    have hlen : (((l a).filter fun b' => decide (b' = b)).length : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 (List.length_pos_of_mem (List.mem_filter.2 ⟨hb, by simp⟩)).ne'
    refine ⟨Y, ?_, fun b' hb' c hc => ?_⟩
    · simp only [hY, encode_inj, ↓reduceIte]
      rw [sumEqFilter]
      simp [Y, hlen]
    · by_cases h : b' = b
      · subst h
        have hy : (fun j => Y (1 + Nat.pair (encode b') (j + 1))) = y0Impl := by
          funext j
          simp [hY]
        rw [hy, hy0 c hc, mul_zero]
      · simp [hY, h]
  · rintro ⟨y, h1, h2⟩
    have hS : ((l a).map fun b => y (1 + Nat.pair (encode b) 0)).sum ≠ 0 := by
      intro h
      rw [h, mul_zero, zero_sub] at h1
      exact neg_ne_zero.2 one_ne_zero h1
    obtain ⟨b, hb, hNeInProof⟩ : ∃ b ∈ l a, y (1 + Nat.pair (encode b) 0) ≠ 0 := by
      by_contra hc
      simp only [not_exists, not_and, ne_eq, not_not] at hc
      exact hS (List.sum_eq_zero (by simpa using hc))
    exact ⟨b, hb, fun j => y (1 + Nat.pair (encode b) (j + 1)), fun c hc => (mul_eq_zero.1 (h2 b hb c hc)).resolve_left hNeInProof⟩

theorem bifGt_2 {R S : α → (ℕ → ℂ) → Prop} (hR : ComputableEncodeBoundCondition R) (hS : ComputableEncodeBoundCondition S) :
    ComputableEncodeBoundCondition fun (p : α × Bool) x => bif p.2 then R p.1 x else S p.1 x := by
  obtain ⟨E, hE, hAlgebraMapMembership⟩ := hR
  obtain ⟨F, hF, flatAlgebraMap⟩ := hS
  refine ⟨fun p => bif p.2 then E p.1 else F p.1,
    Computable.cond Computable.snd (hE.comp Computable.fst) (hF.comp Computable.fst), fun p x => ?_⟩
  obtain ⟨a, _ | _⟩ := p <;> simp [hAlgebraMapMembership, flatAlgebraMap]

theorem andNotAndOrGt {R S : α → (ℕ → ℂ) → Prop} (hR : ComputableEncodeBoundCondition R) (hS : ComputableEncodeBoundCondition S) :
    ComputableEncodeBoundCondition fun a x => R a x ∧ S a x :=
  encodeInProof_2 (flatMapPairMem (l := fun _ => [true, false]) (bifGt_2 hR hS) (Computable.const _)) fun a x => by simp [and_comm]

theorem andNotOrGt {R S : α → (ℕ → ℂ) → Prop} (hR : ComputableEncodeBoundCondition R) (hS : ComputableEncodeBoundCondition S) :
    ComputableEncodeBoundCondition fun a x => R a x ∨ S a x :=
  encodeInProof_2 (searchProcedureEncodeMem (l := fun _ => [true, false]) (bifGt_2 hR hS) (Computable.const _)) fun a x => by simp [or_comm]

end ArithmeticSearchHeightsCondition_2

theorem pureAnd : ArithmeticSearchHeightsCondition_2 := fun _ _ =>
  { comp := fun hR hf hvImpl => ArithmeticSearchHeightsCondition_2.computableGtDsimpGt hR hf hvImpl
    pure := fun hP => ArithmeticSearchHeightsCondition_2.bifAckMembershipGt hP
    zero := fun hp => ArithmeticSearchHeightsCondition_2.aevalEqZero_104 hp
    and := fun hR hS => ArithmeticSearchHeightsCondition_2.andNotAndOrGt hR hS
    or := fun hR hS => ArithmeticSearchHeightsCondition_2.andNotOrGt hR hS
    all := fun hR hl => ArithmeticSearchHeightsCondition_2.flatMapPairMem hR hl
    any := fun hR hl => ArithmeticSearchHeightsCondition_2.searchProcedureEncodeMem hR hl
    ex := fun hR => ArithmeticSearchHeightsCondition_2.computableGtMulIdentityGt hR
    map := fun hR => ArithmeticSearchHeightsCondition_2.mapZeroMap hR }

end Arithmetic.SearchHeights
