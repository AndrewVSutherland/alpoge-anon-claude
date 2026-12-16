import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.FoundationsLemmas

namespace BotLtDvdMulTheory

open AlgebraicNumberSetting AllData ComplexTori.T ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 Matrix Module ThetaConstants ThetaConstants.repEqZero IntermediateField

variable {K M L : snocLast} [NumberField K] [NumberField M] [NumberField L]

open PadicAlgClNormedFieldTheory in
theorem yIdentity_2 {C : Type} [AddCommGroup C] (w : DualCondition K →* AddMonoid.End C) {N c : ℕ}
    (hf : {y : C | N • y = 0}.Finite) (hc : {y : C | N • y = 0}.ncard ≤ c)
    (ho : ∃ S : Finset AlgebraicNumbers, ∀ γ : DualCondition K, (∀ z ∈ S, γ.1 z = z) → ∀ y, N • y = 0 → w γ y = y) :
    ∃ (L : snocLast) (_ : NumberField L), K ≤ L ∧ finrank ℚ L ≤ c.factorial * finrank ℚ K ∧
      ∀ γ : DualCondition K, (∀ z ∈ L, γ.1 z = z) ↔ ∀ y, N • y = 0 → w γ y = y := by
  have : IsAlgClosure ℚ AlgebraicNumbers := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ AlgebraicNumbers := IsAlgClosure.isGalois ℚ AlgebraicNumbers
  obtain ⟨G, -, h2, h3, h4⟩ := yIdentity_45 w hf hc
  have h1 : AlgebraicNumbersCondition_5 G := ho.imp fun S k γ q => (h4 γ).2 (k γ q)
  have h5 : finrank ℚ (fixedField (G.map (ringAutAlgebraicNumbers K))) = G.index * finrank ℚ K := by
    rw [finrank_eq_fixingSubgroup_index, fixedFieldIdentity_2 h1,
      Subgroup.index_map_of_injective _ (injectiveInProof_140 K), rangeEqFixingSubgroup, ← finrank_eq_fixingSubgroup_index]
  refine ⟨fixedField (G.map (ringAutAlgebraicNumbers K)), @NumberField.mk _ _ inferInstance (.of_finrank_pos
    (h5 ▸ Nat.mul_pos h2.bot_lt finrank_pos)), fun z hz => (mem_fixedField_iff _ _).2 ?_,
    h5 ▸ Nat.mul_le_mul_right _ h3, fun γ => Iff.trans ?_ (h4 γ)⟩
  · rintro _ ⟨g, -, rfl⟩
    exact g.2 z hz
  refine (IntermediateField.mem_fixingSubgroup_iff _ (ringAutAlgebraicNumbers K γ)).symm.trans ?_
  rw [fixedFieldIdentity_2 h1, Subgroup.mem_map_iff_mem (injectiveInProof_140 K)]

theorem zIdentity_5 {ζ : AlgebraicNumbers} {N : ℕ} (hN : N ≠ 0) (hζ : ζ ^ N = 1) :
    ∃ (L : snocLast) (_ : NumberField L), K ≤ L ∧ ζ ∈ L ∧ finrank ℚ L ≤ finrank ℚ K * N ∧
      ∀ γ : DualCondition K, γ.1 ζ = ζ → ∀ z ∈ L, γ.1 z = z := by
  have hi : IsIntegral ℚ ζ := .of_pow hN.bot_lt (hζ ▸ isIntegral_one)
  have := adjoin.finiteDimensional hi
  refine ⟨K ⊔ ℚ⟮ζ⟯, {}, le_sup_left, (le_sup_right : ℚ⟮ζ⟯ ≤ _) (mem_adjoin_simple_self ℚ ζ),
    (finrank_sup_le _ _).trans (Nat.mul_le_mul_left _ ?_), fun γ h z hz => ?_⟩
  · rw [adjoin.finrank hi]
    exact (Polynomial.natDegree_le_natDegree (minpoly.min ℚ ζ (Polynomial.monic_X_pow_sub_C 1 hN)
      (by simp [hζ]))).trans Polynomial.natDegree_X_pow_sub_C.le
  have : K ⊔ ℚ⟮ζ⟯ ≤ ((γ.1 : AlgebraicNumbers →+* AlgebraicNumbers).eqLocusField (RingHom.id AlgebraicNumbers)).toIntermediateField
      fun q => SubfieldClass.ratCast_mem _ q := sup_le γ.2 (adjoin_simple_le_iff.2 h)
  exact this hz

variable {A : OverSpecGrpGaloisData K} {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers} {g l : ℕ} {X : Ab M e ε (Fin g)}
  {π : ZmultiplesCarrier (Fin g) →+ AllData.MatrixMvPolynomialMatrixZeroLocus A} {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ}
  {φ : ι → ZmultiplesCarrier n →ₗ[ℚ] ZmultiplesCarrier (Fin g)}

theorem flatLeCard (z : subfieldInProof_2 X π W φ l) (le : K ≤ L) (f : ∀ γ : DualCondition L, KInProof ε π φ (AlgebraicNumberSetting.finrankBound le γ)) :
    ∃ Y : Ab L e ε n, Y.Ω = W ∧ ∀ (γ : DualCondition L) (p : ℕ), p.Prime →
      (∀ (N : ℕ) (P : AllData.MatrixMvPolynomialMatrixZeroLocus A), ¬ p ∣ N → N • P = 0 → AlgebraicNumberSetting.finrankBound le γ • P = P) → ∀ N, ¬ p ∣ N → quotientAddGroupMkSurjective Y.Φ γ N := by
  classical
  obtain ⟨c, θ, minpolyIdentity, law⟩ := z.castGtNeSec
  let w : DualCondition L →* AddMonoid.End (AllData.MatrixMvPolynomialMatrixZeroLocus A) :=
    (DistribMulAction.toAddMonoidEnd (DualCondition K) (AllData.MatrixMvPolynomialMatrixZeroLocus A)).comp (AlgebraicNumberSetting.finrankBound le)
  let ρ : ι → ZmultiplesCarrier n →+ AllData.MatrixMvPolynomialMatrixZeroLocus A := fun i => π.comp (φ i).toAddMonoidHom
  have t : ∀ γ a, ∃ a', ∀ i, w γ (ρ i a) = ρ i a' := fun γ a => by
    obtain ⟨N, inlInr_2, hN⟩ := PadicAlgClRingAutTheory.finitePlaceEqAlgebraMap a
    obtain ⟨U, -, u⟩ := law _ (f γ) N inlInr_2
    exact ⟨U a, u a hN⟩
  have low : ∀ a, (∀ i, ρ i a = 0) → a ∈ ChartsAndUniformization.submoduleInProof_19 n := z.low
  have up : ∀ a ∈ ChartsAndUniformization.submoduleInProof_19 n, ∀ i, l • ρ i a = 0 := fun a ha i => (map_nsmul π _ _).symm.trans (z.up a ha i)
  obtain ⟨Φ, hΦ⟩ := existsAddMonoidEnd w ρ (ChartsAndUniformization.submoduleInProof_19 n) low t fun γ a ha => by
    obtain ⟨U, v, u⟩ := law _ (f γ) 1 one_ne_zero
    exact ⟨U a, v.1 a ha, u a (by rwa [one_smul])⟩
  obtain ⟨k, d, hd, natDegreeBound⟩ := ComplexTori.T.GcdPosOfPosLeftGcdDvdLeftTheory.zMemRange (r := 2) l z.iso.ne
  have fx : ∀ γ : DualCondition L, (∀ (j : ℕ) (P : AllData.MatrixMvPolynomialMatrixZeroLocus A), 2 ^ j • P = 0 → AlgebraicNumberSetting.finrankBound le γ • P = P) →
      ∀ j, quotientAddGroupMkSurjective Φ γ (2 ^ j) := fun γ q j y hy => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (xEqZero_14 (j := j) hd ?_ (by rw [smul_sub, ← map_nsmul, hy]; simp))
    rw [smul_sub, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, sub_eq_zero]
    refine hΦ γ _ _ fun i => q (k + j) _ ?_
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
    obtain ⟨s, hs⟩ := natDegreeBound
    have := up _ hy i
    rw [map_nsmul] at this
    rw [map_nsmul, smul_smul, pow_add, mul_right_comm, mul_comm _ d, hs, mul_comm l, mul_smul,
      mul_smul, this, smul_zero]
  have avImpl : AlgebraicNumbersAddMonoidEndData ε θ Φ := by
    refine leftNeZeroOfMulInjective minpolyIdentity ⟨fun γ N inlInr_2 => ?_, fun N inlInr_2 => ?_⟩ ?_
    · obtain ⟨U, v, u⟩ := law _ (f γ) N inlInr_2
      exact ⟨U, v, fun a ha => hΦ γ _ _ (u a ha)⟩
    · choose S hS using fun x : toLexInProof n N × ι => ThetaConstants.subgroupRingAut.pIdentity_18 (ρ x.2 (natDegreeEqEval x.1))
      refine ⟨Finset.univ.biUnion S, fun γ q y hy => ?_⟩
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
      obtain ⟨b, hb⟩ := ChartsAndUniformization.NatCastPosMemZmultiplesIffTheory.subMembership_4 inlInr_2 hy
      rw [QuotientAddGroup.eq_iff_sub_mem.2 hb]
      exact hΦ γ _ _ fun i => hS (b, i) (AlgebraicNumberSetting.finrankBound le γ) fun x hx =>
        q x (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hx⟩)
    · exact z.factorialBoundIdentity.existsMvPolynomialTotalDegree.imp fun m hm γ i => fx γ (hm _ i)
  refine ⟨⟨θ, Φ, W, c, avImpl, minpolyIdentity⟩, rfl, fun γ p pp u N nd y hy => ?_⟩
  obtain ⟨s, l', q, e₁⟩ := Nat.exists_eq_pow_mul_and_not_dvd z.iso.ne p pp.ne_one
  obtain ⟨x, v, e₂⟩ := Nat.isCoprime_iff_coprime.2 ((pp.coprime_iff_not_dvd.2 nd).pow_left s)
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  have e₃ : (a : ZmultiplesCarrier n ⧸ ChartsAndUniformization.submoduleInProof_19 n) = x • (p ^ s • a : ZmultiplesCarrier n) := by
    rw [QuotientAddGroup.mk_nsmul, ← add_zero (x • _), ← smul_zero v, ← hy, ← natCast_zsmul,
      ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, e₂, one_smul]
  change Φ γ _ = _
  rw [e₃, map_zsmul]
  refine congrArg _ (hΦ γ _ _ fun j => u (l' * N) _
    (fun r => (pp.dvd_mul.1 r).elim q nd) ?_)
  have := up _ ((QuotientAddGroup.eq_zero_iff (N • a)).1 hy) j
  rw [map_nsmul, smul_smul] at this
  rw [map_nsmul, smul_smul, mul_comm, ← mul_assoc, ← e₁, this]

end BotLtDvdMulTheory
