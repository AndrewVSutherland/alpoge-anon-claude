module
public import P.EffectiveVojtaInequality.HeightBounds.OfBlowupDataOfSeq
public import P.EffectiveVojtaInequality.HeightBounds.Rhs
public import P.EffectiveVojtaInequality.HeightBounds.PderivCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.PderivCondition
open IsWeightedHomogeneousLogHeightTheory NumberField Height MvPolynomial Module Arithmetic.V.valuationInProof

theorem NumberFieldFinrankCondition_5.mono {S : System} {d : ℕ} {ε : ℝ} {e e' : ℕ} {C C' : ℝ} (h : NumberFieldFinrankCondition_5 S d ε e C) (he : e ≤ e')
    (hC : C ≤ C') : NumberFieldFinrankCondition_5 S d ε e' C' := by
  intro F _ _ hd x v hx
  rcases h F hd x v hx with ⟨H, hNeInProof, hs, hz⟩ | hle
  · exact Or.inl ⟨H, hNeInProof, sizeInProof_2 he hs, hz⟩
  · exact Or.inr (hle.trans (add_le_add le_rfl (add_le_add le_rfl hC)))

theorem NumberFieldFinrankCondition_5.equivSumCongr {S T : System} (hEquiv : S.σ ≃ T.σ) (hEquiv_2 : S.ν ≃ T.ν) (eB : Set.range S.β ≃ T.B)
    (hβ : ∀ l, T.β (Equiv.sumCongr hEquiv hEquiv_2 l) = eB ⟨S.β l, Set.mem_range_self l⟩)
    (hρ : ∀ i, T.ρ (hEquiv_2 i) = rename (Equiv.sumCongr hEquiv hEquiv_2) (S.ρ i)) {ε : ℝ} (hε : 0 ≤ ε) {d e : ℕ}
    {C : ℝ} (hT : NumberFieldFinrankCondition_5 T d ε e C) : NumberFieldFinrankCondition_5 S d ε e C := by
  set E := Equiv.sumCongr hEquiv hEquiv_2 with hE
  have hNormLeMul : ∀ s, E (.inl s) = .inl (hEquiv s) := fun _ => rfl
  have hInlIdentity_25 : ∀ t, E.symm (.inl t) = .inl (hEquiv.symm t) := fun _ => rfl
  have hInrIdentity_29 : ∀ j, E.symm (.inr j) = .inr (hEquiv_2.symm j) := fun _ => rfl
  have hLamBound_4 : ∀ i, T.ρ i = rename E (S.ρ (hEquiv_2.symm i)) := fun i => by
    rw [← hρ, Equiv.apply_symm_apply]
  have hβ' : ∀ l, T.β l = eB ⟨S.β (E.symm l), Set.mem_range_self _⟩ := fun l => by
    rw [← hβ, Equiv.apply_symm_apply]
  have hInlIdentity_21 : ∀ s, T.β (.inl (hEquiv s)) = eB ⟨S.β (.inl s), Set.mem_range_self _⟩ := fun s => by
    rw [← hNormLeMul, hβ]
  have hSubmoduleLeH : ∀ t, T.β (.inl t) = eB ⟨S.β (.inl (hEquiv.symm t)), Set.mem_range_self _⟩ := fun t => by
    rw [← hInlIdentity_21, Equiv.apply_symm_apply]
  intro F _ _ hd x v hx
  obtain ⟨h0, hdetImpl, hSpanGtWithLp, htan⟩ := hx
  obtain ⟨x', hx'⟩ : ∃ x' : T.σ ⊕ T.ν → F, x' = x ∘ E.symm := ⟨_, rfl⟩
  obtain ⟨v', hv'⟩ : ∃ v' : T.σ → T.σ ⊕ T.ν → F, ∀ s l, v' s l = v (hEquiv.symm s) (E.symm l) :=
    ⟨_, fun _ _ => rfl⟩
  have hxE : x' ∘ E = x := by
    rw [hx']
    funext l
    simp
  have hpd : ∀ i l, aeval x' (pderiv l (T.ρ i)) = aeval x (pderiv (E.symm l) (S.ρ (hEquiv_2.symm i))) := by
    intro i l
    obtain ⟨l, rfl⟩ := E.surjective l
    rw [hLamBound_4 i, pderiv_rename E.injective, aeval_rename, hxE, E.symm_apply_apply]
  have hxTImpl : T.OrderReductionHypotheses x' v' := by
    refine ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩
    · rw [hLamBound_4 i, aeval_rename, hxE]
      exact h0 _
    · have hm : (Matrix.of fun i j => aeval x' (pderiv (.inr j) (T.ρ i))) =
          (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))).submatrix hEquiv_2.symm hEquiv_2.symm := by
        ext i j
        simp [hpd, hInrIdentity_29]
      rw [hm, Matrix.det_submatrix_equiv_self]
      exact hdetImpl
    · rw [hv', hInlIdentity_25, hSpanGtWithLp]
      simp
    · calc ∑ l, v' s l * aeval x' (pderiv l (T.ρ i))
          = ∑ l, v (hEquiv.symm s) (E.symm l) * aeval x (pderiv (E.symm l) (S.ρ (hEquiv_2.symm i))) := by
            simp only [hv', hpd]
        _ = ∑ l, v (hEquiv.symm s) l * aeval x (pderiv l (S.ρ (hEquiv_2.symm i))) :=
            Equiv.sum_comp E.symm (fun l => v (hEquiv.symm s) l * aeval x (pderiv l (S.ρ (hEquiv_2.symm i))))
        _ = 0 := htan _ _
  rcases hT F hd x' v' hxTImpl with ⟨H, hNeInProof, hs, hz⟩ | hle
  · left
    have hL : ∀ t, toFunRange S.β eB (Pi.single (T.β (.inl t)) 1) =
        Pi.single (S.β (.inl (hEquiv.symm t))) 1 := by
      intro t
      funext b
      rw [rangeIdentity_79, hSubmoduleLeH]
      by_cases hb : b ∈ Set.range S.β
      · rw [dif_pos hb, Pi.single_apply, Pi.single_apply]
        simp only [eB.apply_eq_iff_eq, Subtype.mk.injEq]
      · rw [dif_neg hb, Pi.single_apply, if_neg]
        rintro rfl
        exact hb ⟨_, rfl⟩
    refine ⟨rename hEquiv.symm H, fun h => hNeInProof (rename_injective _ hEquiv.symm.injective (by rw [h, map_zero])),
      submoduleMatrixRename hEquiv.symm (toFunRange S.β eB) hL hs, ?_⟩
    have hc : (x ∘ Sum.inl) ∘ hEquiv.symm = x' ∘ Sum.inl := by
      funext t
      simp [hx', hInlIdentity_25]
    rw [aeval_rename, hc]
    exact hz
  · right
    have hJ1 : ∀ I : {I : S.σ → S.σ ⊕ S.ν // S.β ∘ I = S.β ∘ Sum.inl},
        T.β ∘ (E ∘ I.1 ∘ hEquiv.symm) = T.β ∘ Sum.inl := by
      intro I
      funext t
      have h1 := congrFun I.2 (hEquiv.symm t)
      simp only [Function.comp_apply] at h1 ⊢
      rw [hβ, hSubmoduleLeH]
      exact congrArg eB (Subtype.ext h1)
    have hJ2 : ∀ I : {I : T.σ → T.σ ⊕ T.ν // T.β ∘ I = T.β ∘ Sum.inl},
        S.β ∘ (E.symm ∘ I.1 ∘ hEquiv) = S.β ∘ Sum.inl := by
      intro I
      funext s
      have h1 := congrFun I.2 (hEquiv s)
      simp only [Function.comp_apply] at h1 ⊢
      rw [hβ' (I.1 (hEquiv s)), hInlIdentity_21] at h1
      have h2 := congrArg Subtype.val (eB.injective h1)
      simpa using h2
    let J : {I : S.σ → S.σ ⊕ S.ν // S.β ∘ I = S.β ∘ Sum.inl} ≃
        {I : T.σ → T.σ ⊕ T.ν // T.β ∘ I = T.β ∘ Sum.inl} :=
      { toFun := fun I => ⟨E ∘ I.1 ∘ hEquiv.symm, hJ1 I⟩
        invFun := fun I => ⟨E.symm ∘ I.1 ∘ hEquiv, hJ2 I⟩
        left_inv := fun I => Subtype.ext (funext fun s => by simp)
        right_inv := fun I => Subtype.ext (funext fun t => by simp) }
    have hJImpl : ∀ I, (J I).1 = E ∘ I.1 ∘ hEquiv.symm := fun _ => rfl
    have hplImpl : T.inlInProof_3 v' ∘ J = S.inlInProof_3 v := by
      funext I
      simp only [Function.comp_apply]
      unfold System.inlInProof_3
      rw [← Matrix.det_submatrix_equiv_self hEquiv.symm (Matrix.of fun s t => v s (I.1 t))]
      congr 1
      ext s t
      simp [hJImpl, hv']
    have hlh : logHeight (S.inlInProof_3 v) = logHeight (T.inlInProof_3 v') := by
      rw [← hplImpl, logHeight_comp_equiv]
    have hSumEqZero : ∀ b (hb : b ∈ Set.range S.β), logHeightInProof T.β x' (eB ⟨b, hb⟩) = logHeightInProof S.β x b := by
      intro b hb
      unfold IsWeightedHomogeneousLogHeightTheory.logHeightInProof
      let K : {l // S.β l = b} ≃ {l // T.β l = eB ⟨b, hb⟩} :=
        E.subtypeEquiv fun l => by rw [hβ, eB.apply_eq_iff_eq, Subtype.mk.injEq]
      rw [← logHeight_comp_equiv K]
      congr 1
      funext l
      simp [K, hx']
    have hInrMembership : ∑ t, logHeightInProof T.β x' (T.β (.inl t)) = ∑ s, logHeightInProof S.β x (S.β (.inl s)) := by
      rw [← Equiv.sum_comp hEquiv]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hInlIdentity_21, hSumEqZero]
    have hsum2 : ∑ b, logHeightInProof T.β x' b ≤ ∑ b, logHeightInProof S.β x b := by
      rw [← Equiv.sum_comp eB]
      calc ∑ r : Set.range S.β, logHeightInProof T.β x' (eB r)
          = ∑ r : Set.range S.β, logHeightInProof S.β x r.1 := Finset.sum_congr rfl fun r _ => hSumEqZero r.1 r.2
        _ = ∑ b ∈ Finset.univ.map (Function.Embedding.subtype _), logHeightInProof S.β x b :=
            (Finset.sum_map Finset.univ (Function.Embedding.subtype (· ∈ Set.range S.β))
              (logHeightInProof S.β x)).symm
        _ ≤ ∑ b, logHeightInProof S.β x b :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => logHeight_nonneg _
    rw [hlh]
    refine hle.trans ?_
    unfold rhs
    rw [hInrMembership]
    have h3 := mul_le_mul_of_nonneg_left hsum2 hε
    linarith

theorem existsKeyMvPolynomial {d : ℕ} (hFV : PairNumberFieldCondition_2 {d} fun C L => L + C) : ∃ e C, MvPolynomialCardCondition_16 d e C := by
  have key : ∀ (n a c m : ℕ) (p : (Fin a ⊕ Fin c → Fin m) × (Fin c → MvPolynomial (Fin a ⊕ Fin c) ℤ))
      (hp : p ∈ mvPolynomialInProof_416 n a c m), ∃ (e : ℕ) (C : ℝ), NumberFieldFinrankCondition_5 (System.ofBlowupDataOfSeq p hp) d (1 / ((n : ℝ) + 1)) e C :=
    fun n a c m p hp => ptsLeEval hFV _ (by positivity)
  choose E Cb hECImpl using key
  obtain ⟨evalIdentity, getDInProof_2⟩ : ∃ evalIdentity : ℕ → ℕ, ∀ n a c m p hp, a ≤ n → c ≤ n → m ≤ n → E n a c m p hp ≤ evalIdentity n := by
    refine ⟨fun n => ∑ a ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
      ∑ q ∈ (mvPolynomialInProof_426 n a c m).toFinset.attach,
        E n a c m q.1 ((mvPolynomialInProof_426 n a c m).mem_toFinset.mp q.2), fun n a c m p hp ha hc hm => ?_⟩
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le ha)))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hc)))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))
    exact Finset.single_le_sum (f := fun q : (mvPolynomialInProof_426 n a c m).toFinset =>
      E n a c m q.1 ((mvPolynomialInProof_426 n a c m).mem_toFinset.mp q.2)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_attach _ ⟨p, (mvPolynomialInProof_426 n a c m).mem_toFinset.mpr hp⟩)
  obtain ⟨addSubgroupLam, shortInProof_3⟩ : ∃ addSubgroupLam : ℕ → ℕ, ∀ n a c m p hp, a ≤ n → c ≤ n → m ≤ n → Cb n a c m p hp ≤ (addSubgroupLam n : ℝ) := by
    refine ⟨fun n => ⌈∑ a ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
      ∑ q ∈ (mvPolynomialInProof_426 n a c m).toFinset.attach,
        |Cb n a c m q.1 ((mvPolynomialInProof_426 n a c m).mem_toFinset.mp q.2)|⌉₊,
      fun n a c m p hp ha hc hm => ?_⟩
    refine (le_abs_self _).trans (le_trans ?_ (Nat.le_ceil _))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le ha)))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hc)))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))
    exact Finset.single_le_sum (f := fun q : (mvPolynomialInProof_426 n a c m).toFinset =>
      |Cb n a c m q.1 ((mvPolynomialInProof_426 n a c m).mem_toFinset.mp q.2)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_attach _ ⟨p, (mvPolynomialInProof_426 n a c m).mem_toFinset.mpr hp⟩)
  refine ⟨evalIdentity, addSubgroupLam, ?_⟩
  intro n σ ν B _ _ _ _ _ _ β ρ hcard finsuppSingle_53 F _ _ hd x v h0 hdetImpl hSpanGtWithLp htan
  let S : System :=
    { σ := σ, ν := ν, B := B, β := β, ρ := ρ
      homogeneous := fun i => by
        have hs := finsuppSingle_53 i
        unfold IsWeightedHomogeneousLogHeightTheory.MatrixDerivationCondition at hs
        exact hs.1 }
  obtain ⟨hEquiv⟩ : Nonempty (σ ≃ Fin (Fintype.card σ)) := ⟨Fintype.equivFin σ⟩
  obtain ⟨hEquiv_2⟩ : Nonempty (ν ≃ Fin (Fintype.card ν)) := ⟨Fintype.equivFin ν⟩
  obtain ⟨eB⟩ : Nonempty (Set.range β ≃ Fin (Fintype.card (Set.range β))) := ⟨Fintype.equivFin _⟩
  have hcards : Fintype.card σ + Fintype.card ν ≤ n := by
    rw [← Fintype.card_sum]
    exact hcard
  have hm : Fintype.card (Set.range β) ≤ n := (Fintype.card_range_le β).trans hcard
  obtain ⟨β', hβ'⟩ : ∃ β' : Fin (Fintype.card σ) ⊕ Fin (Fintype.card ν) → Fin (Fintype.card (Set.range β)),
      ∀ l, β' l = eB ⟨β ((Equiv.sumCongr hEquiv hEquiv_2).symm l), Set.mem_range_self _⟩ := ⟨_, fun _ => rfl⟩
  obtain ⟨ρ', hLamBound_4⟩ : ∃ ρ' : Fin (Fintype.card ν) → MvPolynomial (Fin (Fintype.card σ) ⊕ Fin (Fintype.card ν)) ℤ,
      ∀ i, ρ' i = rename (Equiv.sumCongr hEquiv hEquiv_2) (ρ (hEquiv_2.symm i)) := ⟨_, fun _ => rfl⟩
  have hp : (β', ρ') ∈ mvPolynomialInProof_416 n _ _ _ := by
    rw [mvPolynomialInProof_416, Set.mem_setOf_eq]
    intro i
    show IsWeightedHomogeneousLogHeightTheory.MatrixDerivationCondition β' n (ρ' i)
    rw [hLamBound_4 i]
    refine submoduleMatrixRename _ (toFunMapZero_2 (Set.range β) eB) (fun l => ?_) (finsuppSingle_53 (hEquiv_2.symm i))
    have hb : β' (Equiv.sumCongr hEquiv hEquiv_2 l) = eB ⟨β l, Set.mem_range_self l⟩ := by
      rw [hβ', Equiv.symm_apply_apply]
    rw [hb]
    funext j
    rw [arithmeticValuationEq, Pi.single_apply, Pi.single_apply]
    by_cases hj : j = eB ⟨β l, Set.mem_range_self l⟩
    · subst hj
      simp
    · rw [if_neg hj, if_neg]
      intro h1
      exact hj ((Equiv.symm_apply_eq eB).mp (Subtype.ext h1))
  have hS : NumberFieldFinrankCondition_5 S d (1 / ((n : ℝ) + 1)) (E n _ _ _ (β', ρ') hp) (Cb n _ _ _ (β', ρ') hp) :=
    NumberFieldFinrankCondition_5.equivSumCongr (S := S) (T := System.ofBlowupDataOfSeq (β', ρ') hp) hEquiv hEquiv_2 eB
      (fun l => (hβ' (Equiv.sumCongr hEquiv hEquiv_2 l)).trans
        (congrArg eB (Subtype.ext (congrArg β (Equiv.symm_apply_apply _ l)))))
      (fun i => (hLamBound_4 (hEquiv_2 i)).trans (congrArg (rename _) (congrArg ρ (Equiv.symm_apply_apply hEquiv_2 i))))
      (by positivity) (hECImpl n _ _ _ (β', ρ') hp)
  have hS' := hS.mono (getDInProof_2 n _ _ _ _ hp (by omega) (by omega) hm)
    (shortInProof_3 n _ _ _ _ hp (by omega) (by omega) hm)
  have hx : S.OrderReductionHypotheses x v := ⟨h0, hdetImpl, hSpanGtWithLp, htan⟩
  exact hS' F hd x v hx

end Arithmetic.V.PderivCondition
