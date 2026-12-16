module
public import P.BombieriLangHeights.ExplicitHeights.ExistsHIAbsurd
public import P.BombieriLangHeights.ExplicitHeights.AevalDistinct

@[expose] public section

noncomputable section
namespace Arithmetic.ExplicitHeights.LiftHeightTransferCondition
open AbcStatement NumberField MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.UltrafilterLogDerivatives
variable {G : ℕ → ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

private theorem valueEqZero_300 {K F' : Type} [Field K] [Field F'] (z : PointImpl K F') :
    z.val 0 = 0 := by
  simp only [PointImpl.val, z.A.zero_mem, ↓reduceDIte]
  exact map_zero z.φ

theorem matrixDetDistinct_4 (hG : ValuationCondition G) (hNormLeT_2 : HeightTransferImpl.FamValuationSubringCondition G)
    (hind : AlgebraicIndependent ℚ (P.x ∘ T)) {g₁ m k t N : ℕ} {u : Fin t → P.K} {f : Fin N → P.K}
    (hF : EqnCondition_2 P m k u f) (heightLeFinrank : SizedImpl P T g₁ m k u f) {F : Type} [Field F] [NumberField F]
    (z : PointImpl P.K F) (hz : AlgOfSizeCondition (G g₁) (P.x ∘ T) z) (w : FinitePlace F)
    (hN : ∀ N' : ℕ, 0 < N' → N' ≤ G g₁ → w (N' : F) = 1)
    (hD : ¬ PairForm.AevalDegCondition P (fun b => z.val (P.x b)) w) :
    ∃ I : Fin P.n → Fin t, P.matrixDet (u ∘ I) ≠ 0 ∧ ∀ l, w (z.val (u (I l))) = 1 := by
  classical
  obtain ⟨b, hb⟩ := Finite.exists_max fun b => w (z.val (P.x b))
  obtain ⟨j, hj0, hj1⟩ := aevalDistinct_14 hG heightLeFinrank z hz w hD b hb
  by_contra hcon
  set U : Set (Fin t) := {l | w (z.val (u l)) = 1} with hUdef
  have hU : ∀ I : Fin P.n → Fin t, (∀ l, I l ∈ U) → P.matrixDet (u ∘ I) = 0 := by
    intro I hI
    by_contra hJImpl
    exact hcon ⟨I, hJImpl, hI⟩
  have hUc : Fintype.card U ≤ t := by
    exact (Fintype.card_le_of_injective (Subtype.val : U → Fin t) Subtype.val_injective).trans
      (Fintype.card_fin t).le
  have hcard := heightLeFinrank.card
  let a : Fin (P.M + 1) ⊕ Unit ⊕ U ⊕ U → P.K :=
    Sum.elim (fun i => P.x i / P.x b)
      (Sum.elim (fun _ => (aeval (fun i => P.x i / P.x b) (P.g j))⁻¹)
        (Sum.elim (fun l => u l) fun l => (u l)⁻¹))
  let c : ↥Uᶜ → P.K := fun l => if w (z.val (u l)) < 1 then u l else (u l)⁻¹
  have hFa : (indepInProof_9 P T hind).FamImpl g₁ a := by
    refine ⟨?_, ?_, ?_⟩
    · change Fintype.card (Fin P.n) ≤ g₁
      simp only [Fintype.card_fin]
      omega
    · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
      omega
    · rintro (i | _ | l | l)
      · exact heightLeFinrank.ratio i b
      · exact (heightLeFinrank.form j b).2
      · exact (heightLeFinrank.unit l).1
      · exact (heightLeFinrank.unit l).2
  have hFc : (indepInProof_9 P T hind).FamImpl g₁ c := by
    refine ⟨?_, ?_, ?_⟩
    · change Fintype.card (Fin P.n) ≤ g₁
      simp only [Fintype.card_fin]
      omega
    · have : Fintype.card ↥Uᶜ ≤ t := by
        exact (Fintype.card_le_of_injective (Subtype.val : ↥Uᶜ → Fin t) Subtype.val_injective).trans
          (Fintype.card_fin t).le
      omega
    · intro l
      change AlgOfSize g₁ (P.x ∘ T) (if w (z.val (u l)) < 1 then u l else (u l)⁻¹)
      split_ifs
      · exact (heightLeFinrank.unit l).1
      · exact (heightLeFinrank.unit l).2
  have hvalImpl : ∀ O : ValuationSubring (AlgebraicClosure P.K),
      (∀ q : ℚ, (q : AlgebraicClosure P.K) ∈ O) → (∀ i, algebraMap P.K _ (a i) ∈ O) →
      ∃ k, 1 ≤ O.valuation (algebraMap P.K _ (c k)) := by
    intro O hQ ha
    let valuationSubringRatFunc_4 : ValuationSubring P.K := O.comap (algebraMap P.K (AlgebraicClosure P.K))
    have hmem : ∀ d : P.K, d ∈ valuationSubringRatFunc_4 ↔ algebraMap P.K _ d ∈ O := fun d => ValuationSubring.mem_comap
    have inrInProof_38 : ∀ q : ℚ, (q : P.K) ∈ valuationSubringRatFunc_4 := fun q => by
      rw [hmem, map_ratCast]
      exact hQ q
    have hb₀ : ∀ i, P.x i / P.x b ∈ valuationSubringRatFunc_4 := fun i => (hmem _).2 (ha (Sum.inl i))
    have hMulLeAdd : (aeval (fun i => P.x i / P.x b) (P.g j))⁻¹ ∈ valuationSubringRatFunc_4 :=
      (hmem _).2 (ha (Sum.inr (Sum.inl ())))
    obtain ⟨l, hLLeU, hAlgebraMapNeZero, hl1Impl, hl2Impl⟩ := existsHIAbsurd hF valuationSubringRatFunc_4 inrInProof_38 b hb₀ j hj0 hMulLeAdd U hU
    have key : ∀ d : P.K, d ≠ 0 → d ∈ valuationSubringRatFunc_4 → d⁻¹ ∈ valuationSubringRatFunc_4 → 1 ≤ O.valuation (algebraMap P.K _ d) := by
      intro d hd h1 h2
      rw [valuationEqOne_44 O ((map_ne_zero _).2 hd) ((hmem _).1 h1)
        (by rw [← map_inv₀ (algebraMap P.K _)]; exact (hmem _).1 h2)]
    refine ⟨⟨l, hLLeU⟩, ?_⟩
    change 1 ≤ O.valuation (algebraMap P.K _ (if w (z.val (u l)) < 1 then u l else (u l)⁻¹))
    split_ifs
    · exact key _ hAlgebraMapNeZero hl1Impl hl2Impl
    · exact key _ (inv_ne_zero hAlgebraMapNeZero) hl2Impl (by rwa [inv_inv])
  have ha : ∀ i, w.1 (z.val (a i)) ≤ 1 := by
    rintro (i | _ | l | l)
    · change w (z.val (P.x i / P.x b)) ≤ 1
      by_cases hxb : P.x b = 0
      · simp [hxb, valueEqZero_300]
      · obtain ⟨hinv, -⟩ := cMembershipNe z hG hz (heightLeFinrank.coord b).1 (heightLeFinrank.coord b).2 hxb
        rw [div_eq_mul_inv, mulIdentity_588 z hG hz (heightLeFinrank.coord i).1 (heightLeFinrank.coord b).2, hinv,
          map_mul, map_inv₀, ← div_eq_mul_inv]
        exact div_le_one_of_le₀ (hb i) (apply_nonneg w _)
    · exact hj1
    · exact (show w (z.val (u l)) = 1 from l.2).le
    · have hAlgebraMapNeZero : u l ≠ 0 := by
        intro h
        have h1 : w (z.val (u l)) = 1 := l.2
        rw [h, valueEqZero_300, map_zero] at h1
        exact zero_ne_one h1
      change w (z.val (u l)⁻¹) ≤ 1
      rw [(cMembershipNe z hG hz (heightLeFinrank.unit l).1 (heightLeFinrank.unit l).2 hAlgebraMapNeZero).1, map_inv₀,
        show w (z.val (u l)) = 1 from l.2, inv_one]
  obtain ⟨N₀, hN₀, hProdNeZeroIffDistinct_3, k, hk⟩ := hNormLeT_2 (indepInProof_9 P T hind) g₁ _ _ a c hFa hFc hvalImpl F z w.1 hz ha
  rw [oneIdentity_107, one_mul] at hk
  have h1 : 1 ≤ w (z.val (if w (z.val (u k)) < 1 then u k else (u k)⁻¹)) := by
    have hN1 : w.1 (N₀ : F) = 1 := hN N₀ hProdNeZeroIffDistinct_3 hN₀
    rw [hN1] at hk
    exact hk
  have hk1Impl : w (z.val (u k)) ≠ 1 := k.2
  split_ifs at h1 with hlt
  · linarith
  · have hgt : 1 < w (z.val (u k)) := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hk1Impl)
    have hk0Impl : u k ≠ 0 := by
      intro h
      rw [h, valueEqZero_300, map_zero] at hgt
      linarith
    rw [(cMembershipNe z hG hz (heightLeFinrank.unit k).1 (heightLeFinrank.unit k).2 hk0Impl).1, map_inv₀] at h1
    exact absurd h1 (not_le.2 (inv_lt_one_of_one_lt₀ hgt))

end Arithmetic.ExplicitHeights.LiftHeightTransferCondition
