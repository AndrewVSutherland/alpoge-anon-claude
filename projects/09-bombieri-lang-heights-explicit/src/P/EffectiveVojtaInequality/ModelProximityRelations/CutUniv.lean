module
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.VojtaBound
public import P.EffectiveVojtaInequality.ModelProximityRelations.PderivInlMemDisjSum

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm
open AbcStatement MvPolynomial EvaluationFoldrAppendTheory
private theorem powBoundInProof_1045 {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) :
    3 * (g + 2) ^ (g + 2) ≤ G' g := by
  have hle : ∀ b, b ≤ G b := fun b =>
    (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (h.1.2 b))
  have h2 : G (G g) ≤ G' g :=
    (h.1.1.monotone_iterate_of_le_map (hle g) (by norm_num : 2 ≤ 99)).trans (h.2 g)
  have hA : (g + 2) ^ (g + 2) ≤ G g := h.1.2 g
  have hB : (G g + 2) ^ 2 ≤ G (G g) :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (h.1.2 (G g))
  nlinarith

private theorem supportLeTotalDegree {τ R : Type} [Fintype τ] [CommSemiring R] {P : MvPolynomial τ R}
    {g : ℕ} (h : P.totalDegree ≤ g) : P.support.card ≤ (g + 1) ^ Fintype.card τ := by
  classical
  let e : (τ → Fin (g + 1)) → τ →₀ ℕ := fun α => Finsupp.equivFunOnFinite.symm fun s => α s
  calc P.support.card ≤ (Finset.univ.image e).card := Finset.card_le_card fun m hm =>
        Finset.mem_image.2 ⟨fun s => ⟨m s, Nat.lt_succ_of_le
          ((sumBound_93 m s).trans ((le_totalDegree hm).trans h))⟩,
          Finset.mem_univ _, by ext s; simp [e]⟩
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = (g + 1) ^ Fintype.card τ := by simp

private theorem aevalEqRename_2 {τ σ F : Type} [Field F] (f : τ → σ) (m : τ →₀ ℕ) (a : F) :
    C a * (aeval (fun s => X (f s)) (monomial m (1 : ℤ)) : MvPolynomial σ F) =
      rename f (monomial m a) := by
  rw [aeval_monomial, map_one, one_mul, rename_monomial, monomial_eq, Finsupp.prod_mapDomain_index
    (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]

private theorem relativeInequalityAtEqCard {σ F : Type} [Fintype σ] [Field F] [CharZero F]
    (S : MvPolynomialSmallAevalIsLeftData σ) (c : S.γ → F) (t : σ → F) {g b : ℕ} (hb : g + 2 * (g * g) ≤ b)
    (hS : S.CardNatAbsCondition g) (isIntegralInProof_181 : S.RelativeInequalityAt c t) (hE : Exceptional g (S.vEqAlgebraicIndependent c t)) :
    ∃ (S' : MvPolynomialSmallAevalIsLeftData σ) (c' : S'.γ → F), S'.CardNatAbsCondition b ∧ S'.RelativeInequalityAt c' t ∧ (∀ j', ∃ j, c' j' = c j) ∧
      (S'.T.card < S.T.card ∨ S'.T = S.T ∧ S'.U.card < S.U.card) := by
  classical
  obtain ⟨H, hH0, boundedDegree_138, cardFinset⟩ := hE
  have hinj : Function.Injective (Sum.map (Subtype.val : S.U → S.γ) (Subtype.val : S.T → σ)) :=
    Sum.map_injective.2 ⟨Subtype.val_injective, Subtype.val_injective⟩
  set K := rename (Sum.map (Subtype.val : S.U → S.γ) (Subtype.val : S.T → σ)) H with hLogIdentity_4
  have hK : Bounded g K := (boundedDegreeIff hinj).2 boundedDegree_138
  have hK0 : K ≠ 0 := fun h => hH0 (rename_injective _ hinj (h.trans (map_zero _).symm))
  have hValuationIdentity_8 : aeval (Sum.elim c t) K = 0 := by
    rw [hLogIdentity_4, aeval_rename, Sum.elim_comp_map]
    exact cardFinset
  have hKU : ∀ u ∉ S.U, pderiv (Sum.inl u) K = 0 := fun u hu => pderivEqZero_3
    (by rintro (a | a) h; exacts [hu (Sum.inl_injective h ▸ a.2), Sum.inr_ne_inl h]) H
  have hOneLeMul_2 : ∀ l ∉ S.T, pderiv (Sum.inr l) K = 0 := fun l hl => pderivEqZero_3
    (by rintro (a | a) h; exacts [Sum.inl_ne_inr h, hl (Sum.inr_injective h ▸ a.2)]) H
  have hBoundedDegreeIdentity_11 : ∀ ℓ : List (S.γ ⊕ σ), mvPolynomialInProof_99 ℓ K ≠ 0 → Bounded (g + g * g) (mvPolynomialInProof_99 ℓ K) :=
    fun ℓ h => boundedDegree (Nat.add_le_add_left (Nat.mul_le_mul_left _
      ((totalDegreeBound_22 h).trans hK.1)) _) (boundedDegreeMvPolynomial_43 hK hK.1 ℓ)
  by_cases hμ : (aeval (Sum.elim (fun j => C (c j)) X) K : MvPolynomial σ F) = 0
  ·
    obtain ⟨ℓ, hConstantCoeffEqZero_2, hLogLePow_13⟩ := mvPolynomialNePderiv hK0
    have hVarsSubsetUniv : ((mvPolynomialInProof_99 (ℓ.map Sum.inr) K).vars : Set (S.γ ⊕ σ)) ⊆ Set.range Sum.inl := by
      rintro (u | s) hvImpl
      · exact ⟨u, rfl⟩
      · exact absurd (hLogLePow_13 s) (pderivNeZero_3 (Finset.mem_coe.1 hvImpl))
    obtain ⟨q, hq⟩ := exists_rename_eq_of_vars_subset_range _ Sum.inl Sum.inl_injective hVarsSubsetUniv
    have hqb : Bounded (g + g * g) q :=
      (boundedDegreeIff Sum.inl_injective).1 (hq ▸ hBoundedDegreeIdentity_11 _ hConstantCoeffEqZero_2)
    have hPolynomialIntegral : q.totalDegree ≤ g := by
      rw [← renameEqTotalDegree_2 Sum.inl_injective, hq]
      exact (mvPolynomialLeTotalDegree_16 _ _).trans hK.1
    have hq0Impl : q ≠ 0 := by
      rintro rfl
      rw [map_zero] at hq
      exact hConstantCoeffEqZero_2 hq.symm
    have hLogLeU : ∀ u ∉ S.U, pderiv u q = 0 := fun u hu => rename_injective _ Sum.inl_injective (by
      rw [← pderiv_rename Sum.inl_injective, hq, pderivEqMvPolynomial_5, hKU u hu, mvPolynomialEqZero_63,
        map_zero])
    have hqz : aeval c q = 0 := by
      have : aeval (Sum.elim c t) (mvPolynomialInProof_99 (ℓ.map Sum.inr) K) = 0 := by
        rw [← aevalIdentity_67, aevalEqMvPolynomial_4, hμ, mvPolynomialEqZero_63, map_zero]
      rwa [← hq, aeval_rename, Sum.elim_comp_inl] at this
    obtain ⟨hCardEraseLtOfMem_2, a, ha, hCardEraseLtOfMem_3⟩ := aNeMvPolynomial_3 hq0Impl
    obtain ⟨hMap_8, u, hu, hU', h0, h1⟩ := pderivEqAeval hLogLeU hqz (ℓ := hCardEraseLtOfMem_2) (by
      rw [hCardEraseLtOfMem_3, aeval_C]
      simpa using ha)
    have hAevalGtElim : mvPolynomialInProof_99 hMap_8 q ≠ 0 := by
      intro h
      rw [h, map_zero, map_zero] at h1
      exact h1 rfl
    have hQb : Bounded b (mvPolynomialInProof_99 hMap_8 q) := boundedDegree (by
      have := Nat.mul_le_mul_left g ((totalDegreeBound_22 hAevalGtElim).trans hPolynomialIntegral)
      omega) (boundedDegreeMvPolynomial_43 hqb hPolynomialIntegral hMap_8)
    refine ⟨⟨S.γ, S.U.erase u, Function.update S.H u (mvPolynomialInProof_99 hMap_8 q), S.T, S.R⟩, c,
      ⟨hS.1.trans (by omega), fun i => ?_, fun i => boundedDegree (by omega) (hS.2.2 i)⟩,
      ⟨eraseUpdate isIntegralInProof_181.1 hu hU' h0 h1, isIntegralInProof_181.2⟩, fun j' => ⟨j', rfl⟩,
      Or.inr ⟨rfl, Finset.card_erase_lt_of_mem hu⟩⟩
    by_cases hi : i = u
    · rw [hi]
      simpa using hQb
    · simpa [Function.update_of_ne hi] using boundedDegree (by omega) (hS.2.1 i)
  ·
    obtain ⟨ℓ, a, ha, hℓ⟩ := aNeMvPolynomial_3 hμ
    have hPderivIdentity_2 : ∀ l ∉ S.T,
        pderiv l (aeval (Sum.elim (fun j => C (c j)) X) K : MvPolynomial σ F) = 0 :=
      fun l hl => by rw [← aevalElim_2, hOneLeMul_2 l hl, map_zero]
    have hAevalGt_4 : aeval t (aeval (Sum.elim (fun j => C (c j)) X) K : MvPolynomial σ F) = 0 := by
      rw [aevalIdentity_67, hValuationIdentity_8]
    have hvalImpl : aeval t (mvPolynomialInProof_99 ℓ
        (aeval (Sum.elim (fun j => C (c j)) X) K : MvPolynomial σ F)) ≠ 0 := by
      rw [hℓ, aeval_C]
      exact ha
    obtain ⟨hMap_8, j, hj, hT', h0, h1⟩ := pderivEqAeval hPderivIdentity_2 hAevalGt_4 hvalImpl
    rw [← aevalEqMvPolynomial_4] at hT' h0 h1
    have hR0Impl : mvPolynomialInProof_99 (hMap_8.map Sum.inr) K ≠ 0 := by
      intro h
      rw [h, map_zero, map_zero, map_zero] at h1
      exact h1 rfl
    refine ⟨⟨S.γ, S.U, S.H, S.T.erase j, Function.update S.R j (mvPolynomialInProof_99 (hMap_8.map Sum.inr) K)⟩,
      c, ⟨hS.1.trans (by omega), fun i => boundedDegree (by omega) (hS.2.1 i), fun i => ?_⟩,
      ⟨isIntegralInProof_181.1, ?_⟩, fun j' => ⟨j', rfl⟩, Or.inl (Finset.card_erase_lt_of_mem hj)⟩
    · by_cases hi : i = j
      · rw [hi]
        simpa using boundedDegree (by omega) (hBoundedDegreeIdentity_11 _ hR0Impl)
      · simpa [Function.update_of_ne hi] using boundedDegree (by omega) (hS.2.2 i)
    · have e : (fun i => (aeval (Sum.elim (fun k => C (c k)) X)
            (Function.update S.R j (mvPolynomialInProof_99 (hMap_8.map Sum.inr) K) i) : MvPolynomial σ F)) =
          Function.update (fun i => aeval (Sum.elim (fun k => C (c k)) X) (S.R i)) j
            (aeval (Sum.elim (fun k => C (c k)) X) (mvPolynomialInProof_99 (hMap_8.map Sum.inr) K)) := by
        funext i
        by_cases hi : i = j
        · rw [hi, Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hi, Function.update_of_ne hi]
      change AevalPderivCondition (S.T.erase j) (fun i => (aeval (Sum.elim (fun k => C (c k)) X)
        (Function.update S.R j (mvPolynomialInProof_99 (hMap_8.map Sum.inr) K) i) : MvPolynomial σ F)) t
      rw [e]
      exact eraseUpdate isIntegralInProof_181.2 hj hT' h0 h1

private theorem relativeInequalityAtLtCard {σ F : Type} [Fintype σ] [Field F] [NumberField F]
    (S : MvPolynomialSmallAevalIsLeftData σ) (c : S.γ → F) (t : σ → F) {g b : ℕ}
    (hb : (g + 1) ^ g + g + 1 + (g + 1) * (g + 1) ≤ b) (hσ : Fintype.card σ ≤ g)
    (hS : S.CardNatAbsCondition g) (isIntegralInProof_181 : S.RelativeInequalityAt c t) {r : ℝ} (hr : MvPolynomialAevalCondition_2 g r fun i : S.T => t i) :
    ∃ (S' : MvPolynomialSmallAevalIsLeftData σ) (c' : S'.γ → F), S'.CardNatAbsCondition b ∧ S'.RelativeInequalityAt c' t ∧
      (∀ j', (∃ j, c' j' = c j) ∨ ht (c' j') ≤ r) ∧ S'.T.card < S.T.card := by
  classical
  obtain ⟨H, hH0, coeffInProof_60, hSumElim_2, cardFinset⟩ := hr
  have hT : Fintype.card S.T ≤ g := (Fintype.card_coe S.T ▸ Finset.card_le_univ S.T).trans hσ
  have hcard : H.support.card ≤ (g + 1) ^ g :=
    (supportLeTotalDegree coeffInProof_60).trans (Nat.pow_le_pow_right (by omega) hT)
  let c' : S.γ ⊕ H.support → F := Sum.elim c fun m => H.coeff m
  let P : MvPolynomial ((S.γ ⊕ H.support) ⊕ σ) ℤ := ∑ m : H.support,
    X (Sum.inl (Sum.inr m)) * rename (Sum.inr ∘ Subtype.val) (monomial (m : S.T →₀ ℕ) (1 : ℤ))
  have hPdeg : P.totalDegree ≤ g + 1 := by
    refine totalDegree_finsetSum_le fun m _ => (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, add_comm]
    refine Nat.add_le_add_right ((totalDegree_rename_le _ _).trans ?_) 1
    rw [totalDegree_monomial _ one_ne_zero]
    exact (le_totalDegree m.2).trans coeffInProof_60
  have hPb : Bounded ((g + 1) ^ g + g + 1) P := by
    refine ⟨hPdeg.trans (by omega), (supportBound_2 _ _).trans ?_⟩
    have h1 : ∀ m : H.support, l1InProof (X (Sum.inl (Sum.inr m)) *
        rename (Sum.inr ∘ Subtype.val) (monomial (m : S.T →₀ ℕ) (1 : ℤ)) :
          MvPolynomial ((S.γ ⊕ H.support) ⊕ σ) ℤ) = 1 := fun m => by
      rw [rename_monomial, X, monomial_mul_monomial, one_mul, monomialEqOne]
    simp only [h1, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_coe]
    exact (hcard.trans Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_right two_pos (by omega))
  have hPc : (aeval (Sum.elim (fun k => C (c' k)) X) P : MvPolynomial σ F) =
      rename Subtype.val H := by
    conv_rhs => rw [H.as_sum, map_sum, ← Finset.sum_coe_sort H.support]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, aeval_X, aeval_rename, ← aevalEqRename_2]
    rfl
  have hμ0 : rename Subtype.val H ≠ 0 := fun h =>
    hH0 (rename_injective _ Subtype.val_injective (h.trans (map_zero _).symm))
  have hAevalGt_4 : aeval t (rename Subtype.val H) = 0 := by
    rw [aeval_rename]
    exact cardFinset
  have hPderivIdentity_2 : ∀ l ∉ S.T, pderiv l (rename Subtype.val H) = 0 := fun l hl =>
    pderivEqZero_3 (f := (Subtype.val : S.T → σ)) (k := l)
      (fun s h => hl (h ▸ s.2)) H
  obtain ⟨ℓ, a, ha, hℓ⟩ := aNeMvPolynomial_3 hμ0
  have hvalImpl : aeval t (mvPolynomialInProof_99 ℓ (rename Subtype.val H)) ≠ 0 := by
    rw [hℓ, aeval_C]
    exact ha
  obtain ⟨hMap_8, j, hj, hT', h0, h1⟩ := pderivEqAeval hPderivIdentity_2 hAevalGt_4 hvalImpl
  rw [← hPc, ← aevalEqMvPolynomial_4] at hT' h0 h1
  have hR0Impl : mvPolynomialInProof_99 (hMap_8.map Sum.inr) P ≠ 0 := by
    intro h
    rw [h, map_zero, map_zero, map_zero] at h1
    exact h1 rfl
  have hRb : Bounded b (mvPolynomialInProof_99 (hMap_8.map Sum.inr) P) := boundedDegree (by
    have := Nat.mul_le_mul_left (g + 1) ((totalDegreeBound_22 hR0Impl).trans hPdeg)
    omega) (boundedDegreeMvPolynomial_43 hPb hPdeg _)
  have hmapImpl : Function.Injective (Sum.map (Sum.inl : S.γ → S.γ ⊕ H.support) (id : σ → σ)) :=
    Sum.map_injective.2 ⟨Sum.inl_injective, Function.injective_id⟩
  refine ⟨⟨S.γ ⊕ H.support, S.U.disjSum Finset.univ,
      Sum.elim (fun k => rename Sum.inl (S.H k)) fun _ => 0, S.T.erase j,
      Function.update (fun i => rename (Sum.map Sum.inl id) (S.R i)) j
        (mvPolynomialInProof_99 (hMap_8.map Sum.inr) P)⟩, c', ⟨?_, ?_, fun i => ?_⟩,
    ⟨disjSumGtElim isIntegralInProof_181.1 _, ?_⟩, ?_, Finset.card_erase_lt_of_mem hj⟩
  · change Fintype.card (S.γ ⊕ H.support) ≤ b
    rw [Fintype.card_sum, Fintype.card_coe]
    have := hS.1
    omega
  · rintro (k | k)
    · exact (boundedDegreeIff Sum.inl_injective).2 (boundedDegree (by omega) (hS.2.1 k))
    · exact boundedDegreeMvPolynomial_3 b
  · by_cases hi : i = j
    · rw [hi]
      simpa using hRb
    · simpa [Function.update_of_ne hi] using
        (boundedDegreeIff hmapImpl).2 (boundedDegree (by omega) (hS.2.2 i))
  · have e : (fun i => (aeval (Sum.elim (fun k => C (c' k)) X) (Function.update
          (fun i => rename (Sum.map Sum.inl id) (S.R i)) j (mvPolynomialInProof_99 (hMap_8.map Sum.inr) P) i) :
            MvPolynomial σ F)) =
        Function.update (fun i => aeval (Sum.elim (fun k => C (c k)) X) (S.R i)) j
          (aeval (Sum.elim (fun k => C (c' k)) X) (mvPolynomialInProof_99 (hMap_8.map Sum.inr) P)) := by
      funext i
      by_cases hi : i = j
      · rw [hi, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hi, Function.update_of_ne hi, aeval_rename, Sum.elim_comp_map]
        rfl
    change AevalPderivCondition (S.T.erase j) (fun i => (aeval (Sum.elim (fun k => C (c' k)) X) (Function.update
      (fun i => rename (Sum.map Sum.inl id) (S.R i)) j (mvPolynomialInProof_99 (hMap_8.map Sum.inr) P) i) :
        MvPolynomial σ F)) t
    rw [e]
    exact eraseUpdate isIntegralInProof_181.2 hj hT' h0 h1
  · rintro (k | m)
    · exact Or.inl ⟨k, rfl⟩
    · exact Or.inr (hSumElim_2 m)

theorem cutUniv : LiftCardConditionCondition := by
  intro G G' hG g σ F _ _ _ S c t hσ hS isIntegralInProof_181
  have hb := powBoundInProof_1045 hG g
  have h1 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (g + 1) ^ g ≤ (g + 2) ^ (g + 2) :=
    (Nat.pow_le_pow_left (by omega) g).trans (Nat.pow_le_pow_right (by omega) (by omega))
  exact ⟨fun hE => relativeInequalityAtEqCard S c t (by nlinarith) hS isIntegralInProof_181 hE,
    fun r hr => relativeInequalityAtLtCard S c t (by nlinarith) hσ hS isIntegralInProof_181 hr⟩

end Arithmetic.V.EffectiveForm
