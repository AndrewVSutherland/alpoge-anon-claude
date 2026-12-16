import Mathlib
import P.EllipticTranscendence.UnlikelyIntersections.PhiPiecewise
import P.EllipticTranscendence.UnlikelyIntersections.RamanujanTrdegSum
import P.EllipticTranscendence.UnlikelyIntersections.MvPolynomialAlgebraMap
import P.EllipticTranscendence.UnlikelyIntersections.ValuationBound
import P.EllipticTranscendence.PeriodLattices.ArithmeticAbelianHeights
import P.EllipticTranscendence.UnlikelyIntersections.UnfoldENNReal
import P.EllipticTranscendence.UnlikelyIntersections.OfFunGerm
import P.EllipticTranscendence.UnlikelyIntersections.IsNoetherianNoetherian
import P.EllipticTranscendence.UnlikelyIntersections.NBound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularOptimalSubvarieties.C

open JInvariantUnlikelyIntersections UnlikelyIntersections ModularRelationBounds MvPolynomial
open DimFinrankCondition_2 (aevalLeMul)

noncomputable section

def IntermediateFieldCountableCondition_4 : Prop :=
  ∀ (K : IntermediateField ℚ ℂ), Countable K → ∀ (ι : Type) (δ : ℕ) (ξ : ι → ℂ), 1 ≤ δ →
    (∀ S : Finset ι, AlgebraicIndependent K (fun i : S => ξ i) ∨ subalgebraInProof_9 K δ ξ S) → ∀ i a : ι,
      Transcendental K (ξ i) → ∀ N : ℕ, DiscriminantCondition N (ξ i) (ξ a) → N ≤ δ

def IntermediateFieldDerivationCondition_2 : Prop :=
  ∀ (n δ : ℕ) (K k : IntermediateField ℚ ℂ) (x : Fin n → ℂ)
    (J T1 I : Finset (Fin n)), K ≤ k → ElimInrCondition_2 k x J T1 I → 2 ≤ δ →
    ∃ (naturalInProof_38 : ℕ) (C : IntermediateField ℚ ℂ) (D : Derivation C ℂ ℂ) (t P Q R : Fin n → ℂ)
      (w : Option (Fin n) → ℂ) (a : Fin n → Option (Fin n)) (ξ : Fin n → ℂ),
      naturalInProof_38 ≤ δ ^ ex n ∧ (∀ z, z ∈ C ↔ D z = 0) ∧ IsAlgClosed C ∧ (∀ c : K, (c : ℂ) ∈ C) ∧
      MvPolynomialAevalCondition_37 K naturalInProof_38 δ ξ x ∧ ξ = jInvariant Q R ∧ (∀ i, i ∉ J → D (t i) ≠ 0) ∧ (∀ i, Q i ^ 3 ≠ R i ^ 2) ∧
      (∀ i, D (P i) = D (t i) * (P i ^ 2 - Q i) ∧ D (Q i) = D (t i) * (4 * (P i * Q i - R i)) ∧
        D (R i) = D (t i) * (6 * (P i * R i - Q i ^ 2))) ∧
      (∀ i, i ∈ J → ξ i ∈ C) ∧
      ∀ i, i ∉ J → (∀ b, a i = some b → b ∈ T1 \ I) ∧ t i ∈ IntermediateField.adjoin C {w (a i)}

theorem ratLog (rat : MvPolynomialAnalyticOnNhdCondition) (log : EncArrCondition) (phi : MvPolynomialAevalCondition_5) : IntermediateFieldCountableCondition_4 :=
  fun K hK _ _ _ h1 c i a tr N h => @ModularOptimalSubvarieties.R.nBound_8 rat log phi K hK _ _ _ h1 c i a tr N h

theorem impInProof_22 {K : IntermediateField ℚ ℂ} {n : ℕ} {d d' e : ℕ} {ξ x : Fin n → ℂ} (h : MvPolynomialAevalCondition_37 K d e ξ x)
    (hd : d ≤ d') : MvPolynomialAevalCondition_37 K d' e ξ x := by
  refine ⟨h.1, h.2.1, fun S => (h.2.2 S).imp id fun ⟨G, h1, h2, h3, h4⟩ => ⟨G, h1, h2.trans hd, h3, h4⟩⟩

theorem transcendentalInProof_48 {n : ℕ} {K k : IntermediateField ℚ ℂ} (hKBound_3 : K ≤ k) {x ξ : Fin n → ℂ} {d e : ℕ}
    (h : MvPolynomialAevalCondition_37 K d e ξ x) {i : Fin n} (hi : ¬ IsAlgebraic k (x i)) : Transcendental K (ξ i) := by
  rintro ⟨p, hp0, hp⟩
  apply hi
  have h1 : aeval ξ (Polynomial.aeval (X i : MvPolynomial (Fin n) K) p) = 0 := by
    rw [← Polynomial.aeval_algHom_apply, aeval_X]
    exact hp
  have h2 := h.1 _ h1
  rw [← Polynomial.aeval_algHom_apply, aeval_X] at h2
  let φ : K →+* k := IntermediateField.inclusion hKBound_3
  exact isAlgebraicAdjoin_3 φ (fun _ => rfl) ⟨p, hp0, h2⟩

theorem hNeAeval {C : IntermediateField ℚ ℂ} {u v : ℂ} (h : setTrdeg C {u, v} ≤ 1) :
    ∃ H : MvPolynomial (Fin 2) C, H ≠ 0 ∧ aeval ![u, v] H = 0 := by
  by_cases huv : u = v
  · refine ⟨X 0 - X 1, ?_, by simp [huv]⟩
    intro h0
    have h2 := congrArg (MvPolynomial.eval (fun j : Fin 2 => if j = 0 then (1 : C) else 0)) h0
    simp at h2
  · by_contra hno
    push Not at hno
    have hind : AlgebraicIndependent C ![u, v] := by
      rw [algebraicIndependent_iff]
      intro H hH
      by_contra h0
      exact hno H h0 hH
    have h1 : (AlgebraicIndependent.matroid C ℂ).Indep {u, v} := by
      rw [AlgebraicIndependent.matroid_indep_iff]
      have := hind.to_subtype_range
      have e : Set.range ![u, v] = {u, v} := by
        ext z
        simp [Matrix.range_cons, Set.mem_insert_iff, eq_comm]
        exact or_comm
      rw [e] at this
      exact this
    have h2 := h1.eRk_eq_encard
    rw [Set.encard_pair huv] at h2
    have h3 : setTrdeg C {u, v} = 2 := h2
    rw [h3] at h
    exact absurd h (by decide)

theorem algebraicIndependentMatroidLe {L1 L2 : Type} [Field L1] [Field L2] [Algebra L1 ℂ] [Algebra L2 ℂ] (φ : L1 →+* L2)
    (hφ : ∀ c, algebraMap L2 ℂ (φ c) = algebraMap L1 ℂ c) (A : Set ℂ) : setTrdeg L2 A ≤ setTrdeg L1 A := by
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid L2 ℂ).exists_isBasis' A
  show (AlgebraicIndependent.matroid L2 ℂ).eRk A ≤ (AlgebraicIndependent.matroid L1 ℂ).eRk A
  rw [← hB.encard_eq_eRk]
  have h1 := hB.indep
  rw [AlgebraicIndependent.matroid_indep_iff] at h1
  have hind : (AlgebraicIndependent.matroid L1 ℂ).Indep B := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    unfold AlgebraicIndepOn at h1 ⊢
    rw [algebraicIndependent_iff] at h1 ⊢
    intro p hp
    have e : (algebraMap L2 ℂ).comp φ = algebraMap L1 ℂ := RingHom.ext hφ
    have h2 := h1 (MvPolynomial.map φ p) (by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, e, ← MvPolynomial.aeval_def]
      exact hp)
    exact MvPolynomial.map_injective φ φ.injective (by rw [h2, map_zero])
  exact hind.encard_le_eRk_of_subset hB.subset

theorem cardBound_35 {n : ℕ} {K C : IntermediateField ℚ ℂ} (hKC : ∀ c : K, (c : ℂ) ∈ C) {J T1 I S : Finset (Fin n)}
    (hIT : I ⊆ T1) (disjointInProof_22 : Disjoint S J) {t ξ : Fin n → ℂ} {w : Option (Fin n) → ℂ} {a : Fin n → Option (Fin n)}
    (hJC : ∀ i, i ∈ J → ξ i ∈ C)
    (addBoundCls : ∀ i, i ∉ J → (∀ b, a i = some b → b ∈ T1 \ I) ∧ t i ∈ IntermediateField.adjoin C {w (a i)})
    (h : (S.card : ℕ∞) + 1 ≤ setTrdeg C (Set.range fun i : S => t i) + setTrdeg C (Set.range fun i : S => ξ i)) :
    S.card + aevalLeMul K (fun i : J => ξ i) + I.card ≤ T1.card + aevalLeMul K ξ := by
  classical
  let Wf : Finset (Option (Fin n)) := insert none ((T1 \ I).image some)
  have ht1Impl : setTrdeg C (Set.range fun i : S => t i) ≤ (((T1 \ I).card + 1 : ℕ) : ℕ∞) := by
    have hsub : ∀ z ∈ Set.range (fun i : S => t i),
        IsAlgebraic (IntermediateField.adjoin C (w '' (Wf : Set (Option (Fin n))))) z := by
      rintro _ ⟨i, rfl⟩
      have hi : (i : Fin n) ∉ J := fun h => Finset.disjoint_left.mp disjointInProof_22 i.2 h
      obtain ⟨ha, hti⟩ := addBoundCls i hi
      have hw : w (a i) ∈ w '' (Wf : Set (Option (Fin n))) := by
        refine ⟨a i, ?_, rfl⟩
        cases hai : a i with
        | none => simp [Wf]
        | some b => simpa [Wf] using ha b hai
      have hmem : t i ∈ IntermediateField.adjoin C (w '' (Wf : Set (Option (Fin n)))) :=
        IntermediateField.adjoin.mono C _ _ (Set.singleton_subset_iff.mpr hw) hti
      exact isAlgebraic_algebraMap (R := IntermediateField.adjoin C (w '' (Wf : Set (Option (Fin n)))))
        (A := ℂ) ⟨t i, hmem⟩
    have h1 := UnlikelyIntersections.S.ERkEqToENatCRankEqTheory.algebraicIndependentMatroid C ℂ _ _ hsub
    calc setTrdeg C (Set.range fun i : S => t i)
        ≤ setTrdeg C ((Set.range fun i : S => t i) ∪ w '' (Wf : Set (Option (Fin n)))) :=
          (AlgebraicIndependent.matroid C ℂ).eRk_mono Set.subset_union_left
      _ = setTrdeg C (w '' (Wf : Set (Option (Fin n)))) := h1
      _ ≤ (w '' (Wf : Set (Option (Fin n)))).encard := (AlgebraicIndependent.matroid C ℂ).eRk_le_encard _
      _ ≤ (Wf : Set (Option (Fin n))).encard := Set.encard_image_le _ _
      _ = (Wf.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
      _ ≤ (((T1 \ I).card + 1 : ℕ) : ℕ∞) := by
        have h2 : Wf.card ≤ (T1 \ I).card + 1 := by
          refine (Finset.card_insert_le _ _).trans ?_
          rw [Finset.card_image_of_injective _ (Option.some_injective _)]
        exact_mod_cast h2
  set A : Set ℂ := Set.range ξ with hAEqAdd
  set B : Set ℂ := Set.range fun i : J => ξ i with hBdefImpl
  have hBA : A ∪ B = A := Set.union_eq_left.mpr (by rintro _ ⟨j, rfl⟩; exact ⟨j, rfl⟩)
  have hc := UnlikelyIntersections.S.ERkEqToENatCRankEqTheory.algebraicIndependentMatroid_3 K ℂ A B
  rw [hBA] at hc
  have hsub : ∀ z ∈ IntermediateField.adjoin K B, z ∈ C := by
    intro z hz
    have h1 : (IntermediateField.adjoin K B).toSubfield ≤ C.toSubfield := by
      rw [IntermediateField.adjoin_toSubfield]
      apply Subfield.closure_le.mpr
      rintro _ (⟨c, rfl⟩ | ⟨j, rfl⟩)
      · exact hKC c
      · exact hJC j j.2
    exact h1 hz
  let φ : IntermediateField.adjoin K B →+* C :=
    { toFun := fun c => ⟨c, hsub c c.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have h2 : setTrdeg C A ≤ setTrdeg (IntermediateField.adjoin K B) A := algebraicIndependentMatroidLe φ (fun _ => rfl) A
  have h3 : setTrdeg C (Set.range fun i : S => ξ i) ≤ setTrdeg C A :=
    (AlgebraicIndependent.matroid C ℂ).eRk_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i, rfl⟩)
  have hξ : ((aevalLeMul K ξ : ℕ) : ℕ∞) = setTrdeg K A := DimFinrankCondition_2.subIff.rangeIdentity_34 ξ
  have hSupportEqHCJ : ((aevalLeMul K (fun i : J => ξ i) : ℕ) : ℕ∞) = setTrdeg K B := DimFinrankCondition_2.subIff.rangeIdentity_34 _
  have key : ((S.card + 1 + aevalLeMul K (fun i : J => ξ i) : ℕ) : ℕ∞) ≤
      (((T1 \ I).card + 1 + aevalLeMul K ξ : ℕ) : ℕ∞) := by
    have e1 : ((S.card + 1 + aevalLeMul K (fun i : J => ξ i) : ℕ) : ℕ∞) = (S.card : ℕ∞) + 1 + setTrdeg K B := by
      push_cast
      rw [hSupportEqHCJ]
    have e2 : (((T1 \ I).card + 1 + aevalLeMul K ξ : ℕ) : ℕ∞) = (((T1 \ I).card + 1 : ℕ) : ℕ∞) + setTrdeg K A := by
      push_cast
      rw [hξ]
    rw [e1, e2]
    calc (S.card : ℕ∞) + 1 + setTrdeg K B
        ≤ setTrdeg C (Set.range fun i : S => t i) + setTrdeg C (Set.range fun i : S => ξ i) + setTrdeg K B := add_le_add h le_rfl
      _ ≤ (((T1 \ I).card + 1 : ℕ) : ℕ∞) + setTrdeg (IntermediateField.adjoin K B) A + setTrdeg K B :=
          add_le_add (add_le_add ht1Impl (h3.trans h2)) le_rfl
      _ = (((T1 \ I).card + 1 : ℕ) : ℕ∞) + setTrdeg K A := by
          rw [hc]
          ring
  have keyImpl : S.card + 1 + aevalLeMul K (fun i : J => ξ i) ≤ (T1 \ I).card + 1 + aevalLeMul K ξ := by exact_mod_cast key
  have hsdImpl : (T1 \ I).card = T1.card - I.card := Finset.card_sdiff_of_subset hIT
  have hle : I.card ≤ T1.card := Finset.card_le_card hIT
  omega

theorem posCountable_2 (hL : IntermediateFieldCountableCondition_4) (hW : IntermediateFieldDerivationCondition_2) (logHeightLeNum : MvPolynomialAnalyticOnNhdCondition) : IntermediateFieldDisjointCondition := by
  intro n δ K k x J T1 I hKBound_3 pos hδ
  classical
  have hKc : Countable K := by
    have := pos.logLeFinrank
    exact Function.Injective.countable (f := fun c : K => (⟨c, hKBound_3 c.2⟩ : k))
      (fun a b h => Subtype.ext (congrArg (fun z : k => (z : ℂ)) h))
  obtain ⟨naturalInProof_38, C, D, t, P, Q, R, w, a, ξ, hMatroid_4, hCD, hMatroid_2, hKC, hMatroid_3, hξ, hDt, hQR, discrInProof_3, hJC, addBoundCls⟩ :=
    hW n δ K k x J T1 I hKBound_3 pos hδ
  have hPowEqImp : MvPolynomialAevalCondition_37 K (δ ^ ex n) δ ξ x := impInProof_22 hMatroid_3 hMatroid_4
  refine ⟨ξ, hPowEqImp, ?_, ?_⟩
  · intro i a' N hi h
    have hi' : ¬ IsAlgebraic k (x i) := fun h' => hi ((pos.mem i).mpr h')
    exact hL K hKc (Fin n) (δ ^ ex n) ξ (Nat.one_le_pow _ _ (by omega)) hPowEqImp.2.2 i a'
      (transcendentalInProof_48 hKBound_3 hPowEqImp hi') N h
  · intro S disjointInProof_22 hunImpl
    by_cases hS : S = ∅
    · subst hS
      have h1 : aevalLeMul K (fun i : J => ξ i) ≤ aevalLeMul K ξ :=
        ExpConditionCondition_2.hMulEqMulLeMulOfNonnegLeft.rangeRangeIdentityLe _ _ fun j => isAlgebraic_algebraMap (R := IntermediateField.adjoin K (Set.range ξ))
          (A := ℂ) ⟨ξ j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩
      have h2 : I.card ≤ T1.card := Finset.card_le_card pos.sub
      simp only [Finset.card_empty]
      omega
    · have hNeInProof : Nonempty S := by
        obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
        exact ⟨⟨i, hi⟩⟩
      have realInProof_56 : ∀ i ∈ S, i ∉ J := fun i hi hIMemRange => Finset.disjoint_left.mp disjointInProof_22 hi hIMemRange
      have hconst : ∀ f : ℂ, D f = 0 → ∃ c : C, algebraMap C ℂ c = f := fun f hf =>
        ⟨⟨f, (hCD f).mpr hf⟩, rfl⟩
      have hA := UnlikelyIntersections.ArithmeticCondition_6.ramanujanTrdegSum C ℂ D hconst S (fun i : S => t i) (fun i => P i) (fun i => Q i) (fun i => R i)
        (fun i => hDt i (realInProof_56 i i.2)) (fun i => hQR i) (fun i => discrInProof_3 i)
      rcases hA with hrk | ⟨i, k', hik, ht2Impl, hx2⟩
      · apply cardBound_35 hKC pos.sub disjointInProof_22 hJC addBoundCls
        have e : (jInvariant (fun i : S => Q i) (fun i : S => R i)) = fun i : S => ξ i := by
          funext i
          rw [hξ]
          rfl
        rw [e] at hrk
        simpa using hrk
      · exfalso
        obtain ⟨H, hH0, hH⟩ := hNeAeval ht2Impl
        obtain ⟨G, hG0Impl, hG⟩ := hNeAeval hx2
        have hR := logHeightLeNum C D ![t i, t k'] ![P i, P k'] ![Q i, Q k'] ![R i, R k'] H G
          (fun j => by
            fin_cases j
            · exact ⟨hDt i (realInProof_56 i i.2), hQR i, (discrInProof_3 i).1, (discrInProof_3 i).2.1, (discrInProof_3 i).2.2⟩
            · exact ⟨hDt k' (realInProof_56 k' k'.2), hQR k', (discrInProof_3 k').1, (discrInProof_3 k').2.1, (discrInProof_3 k').2.2⟩)
          hH0 hG0Impl (by simpa using hH) (by
            have e : jInvariant ![Q i, Q k'] ![R i, R k'] = ![jInvariant Q R i, jInvariant Q R k'] := by
              funext j
              fin_cases j <;> rfl
            rw [e]
            exact hG)
        obtain ⟨N, -, hN⟩ := hR
        have e0 : jInvariant ![Q i, Q k'] ![R i, R k'] 0 = ξ i := by rw [hξ]; rfl
        have e1 : jInvariant ![Q i, Q k'] ![R i, R k'] 1 = ξ k' := by rw [hξ]; rfl
        rw [e0, e1] at hN
        exact hunImpl i i.2 k' k'.2 (fun h => hik (Subtype.ext h)) N hN

theorem posCountableRatLogMap (hW : IntermediateFieldDerivationCondition → EncArrCondition → IntermediateFieldDerivationCondition_2) : IntermediateFieldDerivationCondition → MvPolynomialAnalyticOnNhdCondition → EncArrCondition → MvPolynomialAevalCondition_5 → IntermediateFieldDisjointCondition :=
  fun d r l p => posCountable_2 (ratLog r l p) (hW d l) r

end

end ModularOptimalSubvarieties.C
