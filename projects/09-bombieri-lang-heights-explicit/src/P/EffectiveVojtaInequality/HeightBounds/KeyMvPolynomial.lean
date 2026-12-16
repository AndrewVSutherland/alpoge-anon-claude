import P.EffectiveVojtaInequality.HeightBounds.ExplicitInequalities
import P.EffectiveVojtaInequality.HeightBounds.OfBlowupDataOfSeq

noncomputable section
namespace Arithmetic.TangentFormHeights
open IsWeightedHomogeneousLogHeightTheory AbcStatement NumberField Height MvPolynomial Module V V.valuationInProof

open Classical in
private theorem exceptionalLeLogHeight_6 {S T : System} (hEquiv : S.σ ≃ T.σ) (hEquiv_2 : S.ν ≃ T.ν)
    (eB : Set.range S.β ≃ T.B) (hβ : ∀ l, T.β (Equiv.sumCongr hEquiv hEquiv_2 l) = eB ⟨S.β l, Set.mem_range_self l⟩)
    (hρ : ∀ i, T.ρ (hEquiv_2 i) = rename (Equiv.sumCongr hEquiv hEquiv_2) (S.ρ i)) {Λ : Set (S.σ ⊕ S.ν)}
    {Λ' : Set (T.σ ⊕ T.ν)} (hΛ : ∀ l, Equiv.sumCongr hEquiv hEquiv_2 l ∈ Λ' ↔ l ∈ Λ) {𝒟 : Set ℕ} {a b : ℕ} {ε : ℝ}
    (hε : 0 ≤ ε) {e : ℕ} {C : ℕ → ℝ}
    (hT : ∀ (F : Type) [Field F] [NumberField F] (x : T.σ ⊕ T.ν → F) (v : T.σ → T.σ ⊕ T.ν → F),
      finrank ℚ F ∈ 𝒟 → (∀ l ∈ Λ', x l ≠ 0) → T.OrderReductionHypotheses x v → T.ExceptionalImpl e x ∨
        logHeightSubmatrix T Λ' x v ≤ ∑ s, logHeightInProof T.β x (T.β (.inl s)) + ε * ∑ k, logHeightInProof T.β x k +
          finitePlaceLog T.β Λ' x + a * Real.log |(discr F : ℝ)| + C (finrank ℚ F) * (1 + b * Real.log |(discr F : ℝ)|))
    (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F)
    (hd : finrank ℚ F ∈ 𝒟) (hx : ∀ l ∈ Λ, x l ≠ 0) (hyp : S.OrderReductionHypotheses x v) : S.ExceptionalImpl e x ∨
      logHeightSubmatrix S Λ x v ≤ ∑ s, logHeightInProof S.β x (S.β (.inl s)) + ε * ∑ k, logHeightInProof S.β x k +
        finitePlaceLog S.β Λ x + a * Real.log |(discr F : ℝ)| + C (finrank ℚ F) * (1 + b * Real.log |(discr F : ℝ)|) := by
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
  obtain ⟨h0, hdetImpl, hSpanGtWithLp, htan⟩ := hyp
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
  have hSumCongr : ∀ l ∈ Λ', x' l ≠ 0 := by
    intro l hl
    rw [hx', Function.comp_apply]
    exact hx _ ((hΛ _).mp (by rwa [Equiv.apply_symm_apply]))
  rcases hT F x' v' hd hSumCongr hxTImpl with ⟨H, hNeInProof, hs, hz⟩ | hle
  · left
    have hL : ∀ t, toFunRange S.β eB (Pi.single (T.β (.inl t)) 1) =
        Pi.single (S.β (.inl (hEquiv.symm t))) 1 := by
      intro t
      funext b
      rw [rangeIdentity_79, hSubmoduleLeH]
      by_cases hb : b ∈ Set.range S.β
      · simp only [hb, ↓reduceDIte, Pi.single_apply, eB.apply_eq_iff_eq, Subtype.mk.injEq]
      · have hNeInProof : b ≠ S.β (.inl (hEquiv.symm t)) := fun h => hb (h ▸ Set.mem_range_self _)
        simp only [hb, ↓reduceDIte, Pi.single_apply, hNeInProof, ↓reduceIte]
    refine ⟨rename hEquiv.symm H, fun h => hNeInProof (rename_injective _ hEquiv.symm.injective (by rw [h, map_zero])),
      submoduleMatrixRename hEquiv.symm (toFunRange S.β eB) hL hs, ?_⟩
    have hc : (x ∘ Sum.inl) ∘ hEquiv.symm = x' ∘ Sum.inl := by
      funext t
      simp [hx', hInlIdentity_25]
    rw [aeval_rename, hc]
    exact hz
  · right
    have hJ1 : ∀ I : S.σ → S.σ ⊕ S.ν, S.β ∘ I = S.β ∘ Sum.inl → T.β ∘ (E ∘ I ∘ hEquiv.symm) = T.β ∘ Sum.inl := by
      intro I hI
      funext t
      have h1 := congrFun hI (hEquiv.symm t)
      simp only [Function.comp_apply] at h1 ⊢
      rw [hβ, hSubmoduleLeH]
      exact congrArg eB (Subtype.ext h1)
    have hJ2 : ∀ I : T.σ → T.σ ⊕ T.ν, T.β ∘ I = T.β ∘ Sum.inl → S.β ∘ (E.symm ∘ I ∘ hEquiv) = S.β ∘ Sum.inl := by
      intro I hI
      funext s
      have h1 := congrFun hI (hEquiv s)
      simp only [Function.comp_apply] at h1 ⊢
      rw [hβ' (I (hEquiv s)), hInlIdentity_21] at h1
      have h2 := congrArg Subtype.val (eB.injective h1)
      simpa using h2
    let J : {p : (S.σ → S.σ ⊕ S.ν) × (S.σ → S.σ ⊕ S.ν) // S.β ∘ p.1 = S.β ∘ .inl ∧ S.β ∘ p.2 = S.β ∘ .inl} ≃
        {p : (T.σ → T.σ ⊕ T.ν) × (T.σ → T.σ ⊕ T.ν) // T.β ∘ p.1 = T.β ∘ .inl ∧ T.β ∘ p.2 = T.β ∘ .inl} :=
      { toFun := fun p => ⟨(E ∘ p.1.1 ∘ hEquiv.symm, E ∘ p.1.2 ∘ hEquiv.symm), hJ1 _ p.2.1, hJ1 _ p.2.2⟩
        invFun := fun p => ⟨(E.symm ∘ p.1.1 ∘ hEquiv, E.symm ∘ p.1.2 ∘ hEquiv), hJ2 _ p.2.1, hJ2 _ p.2.2⟩
        left_inv := fun p => Subtype.ext (Prod.ext (funext fun s => by simp) (funext fun s => by simp))
        right_inv := fun p => Subtype.ext (Prod.ext (funext fun t => by simp) (funext fun t => by simp)) }
    have hMatrixGt : (fun p : {p : (T.σ → T.σ ⊕ T.ν) × (T.σ → T.σ ⊕ T.ν) //
        T.β ∘ p.1 = T.β ∘ .inl ∧ T.β ∘ p.2 = T.β ∘ .inl} => matrixInProof_80 Λ' x' v' p.1.1 p.1.2) ∘ J =
        fun p => matrixInProof_80 Λ x v p.1.1 p.1.2 := by
      funext p
      simp only [Function.comp_apply, J, Equiv.coe_fn_mk]
      unfold matrixInProof_80
      congr 1
      · rw [← Matrix.det_submatrix_equiv_self hEquiv.symm (Matrix.of fun s t => v s (p.1.1 t))]
        congr 1
        ext s t
        simp [hv']
      · refine (Finset.prod_congr rfl fun t _ => ?_).trans (Equiv.prod_comp hEquiv.symm
          fun s => if p.1.1 s ∈ Λ then x (p.1.2 s) / x (p.1.1 s) else 1)
        simp only [Function.comp_apply, hΛ, hx', Equiv.symm_apply_apply]
    have houseInProof_8 : logHeightSubmatrix S Λ x v = logHeightSubmatrix T Λ' x' v' := by
      unfold logHeightSubmatrix
      rw [← hMatrixGt, logHeight_comp_equiv]
    have valuationWithZero_4 : finitePlaceLog T.β Λ' x' = finitePlaceLog S.β Λ x := by
      unfold finitePlaceLog
      refine finsum_congr fun w => ?_
      congr 1
      refine propext ⟨?_, ?_⟩
      · rintro ⟨l, hl, l', hb, hw⟩
        refine ⟨E.symm l, (hΛ _).mp (by rwa [Equiv.apply_symm_apply]), E.symm l', ?_, by simpa [hx'] using hw⟩
        rw [hβ' l', hβ' l] at hb
        simpa using congrArg Subtype.val (eB.injective hb)
      · rintro ⟨l, hl, l', hb, hw⟩
        refine ⟨E l, (hΛ l).mpr hl, E l', ?_, by simpa [hx'] using hw⟩
        rw [hβ, hβ]
        simp only [hb]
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
    rw [houseInProof_8, ← valuationWithZero_4]
    refine hle.trans ?_
    rw [hInrMembership]
    have h3 := mul_le_mul_of_nonneg_left hsum2 hε
    linarith

theorem keyMvPolynomial_7 : ArithmeticCondition_212 := by
  classical
  intro 𝒟 a b h
  have key : ∀ (n r c m : ℕ) (p : (Fin r ⊕ Fin c → Fin m) × (Fin c → MvPolynomial (Fin r ⊕ Fin c) ℤ))
      (hp : p ∈ mvPolynomialInProof_416 n r c m) (Λ : Finset (Fin r ⊕ Fin c)),
      NumberFieldFinrankCondition_193 (System.ofBlowupDataOfSeq p hp) (Λ : Set (Fin r ⊕ Fin c)) 𝒟 a b (1 / ((n : ℝ) + 1)) fun _ _ _ => True :=
    fun n r c m p hp Λ => h _ _ _ (by positivity)
  unfold NumberFieldFinrankCondition_193 at key
  choose E Cb hECImpl using key
  obtain ⟨evalIdentity, getDInProof_2⟩ : ∃ evalIdentity : ℕ → ℕ, ∀ n r c m p hp Λ, r ≤ n → c ≤ n → m ≤ n → E n r c m p hp Λ ≤ evalIdentity n := by
    refine ⟨fun n => ∑ r ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
      ∑ q ∈ (mvPolynomialInProof_426 n r c m).toFinset.attach, ∑ Λ : Finset (Fin r ⊕ Fin c),
        E n r c m q.1 ((mvPolynomialInProof_426 n r c m).mem_toFinset.mp q.2) Λ, fun n r c m p hp Λ hr hc hm => ?_⟩
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hc)))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))
    refine le_trans ?_ (Finset.single_le_sum (f := fun q : (mvPolynomialInProof_426 n r c m).toFinset =>
      ∑ Λ : Finset (Fin r ⊕ Fin c), E n r c m q.1 ((mvPolynomialInProof_426 n r c m).mem_toFinset.mp q.2) Λ)
      (fun _ _ => Nat.zero_le _) (Finset.mem_attach _ ⟨p, (mvPolynomialInProof_426 n r c m).mem_toFinset.mpr hp⟩))
    exact Finset.single_le_sum (f := fun Λ => E n r c m p hp Λ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ Λ)
  obtain ⟨addSubgroupLam, shortInProof_3⟩ : ∃ addSubgroupLam : ℕ → ℕ → ℕ, ∀ n r c m p hp Λ d, r ≤ n → c ≤ n → m ≤ n →
      Cb n r c m p hp Λ d ≤ (addSubgroupLam n d : ℝ) := by
    refine ⟨fun n d => ⌈∑ r ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
      ∑ q ∈ (mvPolynomialInProof_426 n r c m).toFinset.attach, ∑ Λ : Finset (Fin r ⊕ Fin c),
        |Cb n r c m q.1 ((mvPolynomialInProof_426 n r c m).mem_toFinset.mp q.2) Λ d|⌉₊,
      fun n r c m p hp Λ d hr hc hm => ?_⟩
    refine (le_abs_self _).trans (le_trans ?_ (Nat.le_ceil _))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hc)))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))
    refine le_trans ?_ (Finset.single_le_sum (f := fun q : (mvPolynomialInProof_426 n r c m).toFinset =>
      ∑ Λ : Finset (Fin r ⊕ Fin c), |Cb n r c m q.1 ((mvPolynomialInProof_426 n r c m).mem_toFinset.mp q.2) Λ d|)
      (fun _ _ => by positivity) (Finset.mem_attach _ ⟨p, (mvPolynomialInProof_426 n r c m).mem_toFinset.mpr hp⟩))
    exact Finset.single_le_sum (f := fun Λ => |Cb n r c m p hp Λ d|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ Λ)
  refine ⟨evalIdentity, addSubgroupLam, ?_⟩
  intro n σ ν L _ _ _ _ _ _ β ρ Λ _ hcard finsuppSingle_53 F _ _ x v hd hx h0 hdetImpl hSpanGtWithLp htan
  let S : System :=
    { σ := σ, ν := ν, B := L, β := β, ρ := ρ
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
    rw [mvPolynomialInProof_416, Set.mem_ofPred_eq]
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
    · have hj' : (eB.symm j).1 ≠ β l := fun h1 => hj ((Equiv.symm_apply_eq eB).mp (Subtype.ext h1))
      simp only [hj, hj', ↓reduceIte]
  let setInProof_14 : Finset (Fin (Fintype.card σ) ⊕ Fin (Fintype.card ν)) :=
    Finset.univ.filter fun l => (Equiv.sumCongr hEquiv hEquiv_2).symm l ∈ Λ
  have hΛ : ∀ l, Equiv.sumCongr hEquiv hEquiv_2 l ∈ (setInProof_14 : Set _) ↔ l ∈ Λ := fun l => by
    simp only [setInProof_14, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Equiv.symm_apply_apply]
  have hS := exceptionalLeLogHeight_6 (S := S) (T := System.ofBlowupDataOfSeq (β', ρ') hp) hEquiv hEquiv_2 eB
    (fun l => (hβ' (Equiv.sumCongr hEquiv hEquiv_2 l)).trans
      (congrArg eB (Subtype.ext (congrArg β (Equiv.symm_apply_apply _ l)))))
    (fun i => (hLamBound_4 (hEquiv_2 i)).trans (congrArg (rename _) (congrArg ρ (Equiv.symm_apply_apply hEquiv_2 i))))
    hΛ (by positivity) (fun F _ _ x v hd hx hyp => (hECImpl n _ _ _ (β', ρ') hp setInProof_14 F x v hd hx hyp trivial))
    F x v hd hx ⟨h0, hdetImpl, hSpanGtWithLp, htan⟩
  rcases hS with ⟨H, hNeInProof, hs, hz⟩ | hle
  · exact Or.inl ⟨H, hNeInProof, sizeInProof_2 (getDInProof_2 n _ _ _ _ hp setInProof_14 (by omega) (by omega) hm) hs, hz⟩
  · refine Or.inr (hle.trans ?_)
    have hC := shortInProof_3 n _ _ _ _ hp setInProof_14 (finrank ℚ F) (by omega) (by omega) hm
    have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      have h1 := Int.one_le_abs (discr_ne_zero F)
      exact_mod_cast h1
    have hL := Real.log_nonneg hD
    have h0Impl : 0 ≤ 1 + (b : ℝ) * Real.log |(discr F : ℝ)| := by positivity
    have h3 := mul_le_mul_of_nonneg_right hC h0Impl
    push_cast
    dsimp only [S]
    linarith

end Arithmetic.TangentFormHeights
