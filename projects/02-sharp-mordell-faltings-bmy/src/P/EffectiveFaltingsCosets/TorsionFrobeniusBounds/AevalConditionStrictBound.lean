module
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.ExistsMvPolynomialBoundedDegree
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.XMemGen
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.Derivation

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Module MvPolynomial Arithmetic.V.EffectiveForm

namespace GCondition

theorem bBound_2 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (n := b + 2) (by omega) (b + 2)).trans (hG.2 b))

theorem powBoundInProof_38 {G G' : ℕ → ℕ} (hJImpl : ClosedConditionDimCondition 1 G G') {i b : ℕ} (hi : i ≤ G^[99] b) : G^[i] b ≤ G' b :=
  (Function.monotone_iterate_of_id_le (fun x => bBound_2 hJImpl.1 x) hi b).trans (hJImpl.2 b)

theorem powBoundInProof_507 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : 3 * G^[20] b + 20 ≤ G^[99] b := by
  have hidImpl : id ≤ G := fun x => bBound_2 hG x
  have h4 : 4 ≤ G^[20] b := by
    have h1 : G^[1] b ≤ G^[20] b := Function.monotone_iterate_of_id_le hidImpl (by norm_num) b
    have h2 : 4 ≤ G b := by
      refine le_trans ?_ (hG.2 b)
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    exact h2.trans h1
  have h21 : G (G^[20] b) ≤ G^[99] b := by
    rw [← Function.iterate_succ_apply' G 20 b]
    exact Function.monotone_iterate_of_id_le hidImpl (by norm_num) b
  have hp : 3 * G^[20] b + 20 ≤ (G^[20] b + 2) ^ (G^[20] b + 2) := by
    calc 3 * G^[20] b + 20 ≤ (G^[20] b + 2) ^ 2 := by nlinarith
      _ ≤ (G^[20] b + 2) ^ (G^[20] b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  exact hp.trans ((hG.2 _).trans h21)

theorem monoHp {S : UltrafilterTendstoTendstoCharZero} {g g' : ℕ} {θ : S.k} (h : g ≤ g') (hS : S.GenCardCondition g θ) :
    S.GenCardCondition g' θ := by
  obtain ⟨inst, ⟨h1, ⟨μ, hμ, arithmeticEffectiveForm_60, hHbasis_15⟩, hι, hr, hM, hg, hρ, hc⟩, hL⟩ := hS
  refine ⟨inst, ⟨h1, ⟨μ, hμ, arithmeticEffectiveForm_60.mono h, hHbasis_15⟩, hι.trans h, hr.trans h, hM.trans h, hg.trans h,
    fun i => ?_, fun a b l => ?_⟩, fun j l => ?_⟩
  · obtain ⟨p, hp, hp'⟩ := hρ i
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hc a b l
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hL j l
    exact ⟨p, hp.mono h, hp'⟩

theorem monoInProof_20 {S : UltrafilterTendstoTendstoCharZero} {g g' : ℕ} (h : g ≤ g') {L : Type} [Field L] [Algebra S.k L]
    [Algebra S.E L] {δ : S.G.Point L} {o : Fin (S.r + 1)} {b : Fin (S.r + 1) → L} {T : Finset (Fin (S.r + 1))}
    (hδ : S.AlgebraicIndependentAlgOfSize_2 g δ o b T) : S.AlgebraicIndependentAlgOfSize_2 g' δ o b T :=
  ⟨hδ.1, hδ.2.1, hδ.2.2.1, fun l => (hδ.2.2.2 l).mono h⟩


theorem aevalConditionStrictBound {G G' : ℕ → ℕ} (hAC : PointGeneratesCondition) (hIS : MvPolynomialHomogeneousCondition) (hJImpl : ClosedConditionDimCondition 1 G G')
    (hT : BallEtaleSizedIteratesData G) (hRS : PolynomialCardCondition G) (hFPImpl : CharZeroIsAlgClosedCondition_30 G) (hSW : PointSupportMatrixCondition_3 G)
    (S : UltrafilterTendstoTendstoCharZero) (g : ℕ) (θ : S.k) (hS : S.GenCardCondition g θ) (K₀ : Type) [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    [IsScalarTower S.k S.E K₀] (Z : S.G.Point K₀) (finiteIndexInProof_14 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀)
    (T₀ : Finset (Fin (S.r + 1))) (hZImpl : S.AlgebraicIndependentAlgOfSize_2 g Z finiteIndexInProof_14 ζ T₀) (hZu : S.supportMatrix Z = Set.univ)
    (Ω C : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] [Algebra C Ω]
    [IsScalarTower S.E C Ω] [IsScalarTower S.k C Ω] (P : S.G.Point Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω)
    (Γ : S.CharZeroPointLamGData g θ P o ξ C) :
    ∃ q : MvPolynomial (Fin (S.r + 1)) ℤ, Bounded (G^[3] g) q ∧ aeval ζ q ≠ 0 ∧
      ∀ (s : S.G.Point S.E) (spanUniv_3 : Fin (S.r + 1) → S.E), s.SrcCompatAevalIffTgtData spanUniv_3 →
        (∀ l, Exceptional (G^[4] g) fun _ : Unit => spanUniv_3 l) →
        (∀ τ, ∃ x, (P - S.const Ω (S.arithmeticActionImpl τ s)).SrcCompatAevalIffTgtData x ∧ x finiteIndexInProof_14 = 1 ∧ aeval x q ≠ 0) →
        ∃ (n : ℕ) (o' : Fin (S.r + 1)) (y : Fin (S.r + 1) → C), 0 < n ∧ n ≤ G' g ∧ S.ω.AevalCondition o' y ∧
          (∀ l, AlgOfSize (G' g) Γ.u (y l) ∧
            algebraMap C Ω (y l) ∈ gen fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k Ω θ) ξ) ∧
          (∀ (D : Derivation S.E Ω Ω) (D' : Derivation S.E C C),
            (∀ f, D (algebraMap C Ω f) = algebraMap C Ω (D' f)) →
            ∀ i, algebraMap C Ω (∑ b, Γ.lam i b • S.ω.value b o' y D') =
              n • ∑ b, Γ.lam i b • S.homogeneousRestrictScalars D P b) ∧
          ∀ O : ValuationSubring Ω, (∀ c, algebraMap S.E Ω c ∈ O) →
            (∀ τ, ∃ x, (P - S.const Ω (S.arithmeticActionImpl τ s)).SrcCompatAevalIffTgtData x ∧ x finiteIndexInProof_14 = 1 ∧ aeval x q ≠ 0 ∧ (∀ l, x l ∈ O) ∧
              (aeval x q)⁻¹ ∈ O) →
            IntegralAtImpl S.ω.Λ O fun l => algebraMap C Ω (y l) := by
  classical
  have hG := hJImpl.1
  have toSInProof : SizeCalculus.AlgOfSizeQuotOfSizeCondition G := hT.1.2.1
  haveI : CharZero C := charZero_of_injective_algebraMap (algebraMap S.k C).injective
  obtain ⟨q, hqb, hAevalNeZero_7, hA⟩ :=
    existsMvPolynomialBoundedDegree hAC hG hT hRS hFPImpl hSW S g θ hS K₀ Z finiteIndexInProof_14 ζ T₀ hZImpl hZu Ω C P o ξ Γ
  refine ⟨q, hqb, hAevalNeZero_7, fun s spanUniv_3 hs hysImpl hgood => ?_⟩
  obtain ⟨A, hADistinct_2, hCardIdentity_31, hArithmeticActionMemA_2, hAC', hHACSpanUniv, hAO⟩ := hA s spanUniv_3 hs hysImpl hgood
  choose! a' elimSubmodule maxMatrix hmapImpl hya hAnalyticOnNhdEqIsOpenBall hsa using hAC'
  have hu : AlgebraicIndependent ℚ Γ.u := by
    have h1 : AlgebraicIndependent ℚ (fun i => algebraMap C Ω (Γ.u i)) := by
      simpa using Γ.basis.1.comp Sum.inl Sum.inl_injective
    exact AlgebraicIndependent.of_comp (algebraMap C Ω).toRatAlgHom h1
  have hn : 0 < A.card := Finset.card_pos.2 hADistinct_2
  let e := A.equivFin
  have hPowIdentity_37 : g ≤ G^[20] g :=
    Function.monotone_iterate_of_id_le (fun x => bBound_2 hG x) (Nat.zero_le 20) g
  obtain ⟨o', z, hz, hDivNeZeroDistinct_2, hzs⟩ := UltrafilterTendstoTendstoCharZero.existsAevalConditionAlgOfSize S toSInProof hG (monoHp hPowIdentity_37 hS) hu hn
    (fun i => a' (e.symm i).1) (fun i => maxMatrix (e.symm i).1) (fun i => hAnalyticOnNhdEqIsOpenBall _ (e.symm i).2)
    (fun i l => hsa _ (e.symm i).2 l)
  have hHomogeneousEqSum : S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) (∑ i, a' (e.symm i).1) = ∑ a ∈ A, a := by
    rw [map_sum, ← Finset.sum_coe_sort A (fun a => a), ← e.symm.sum_comp]
    exact Finset.sum_congr rfl fun i _ => (hmapImpl _ (e.symm i).2).symm
  have hTsupportInclusion : (∑ a ∈ A, a).SrcCompatAevalIffTgtData fun l => algebraMap C Ω (z l) := by
    rw [← hHomogeneousEqSum]
    exact S.G.pointGtHIdentityGt S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) hDivNeZeroDistinct_2
  have hPullEqBy : S.ω.AevalCondition o' fun l => algebraMap C Ω (z l) :=
    CharZeroMvPolynomialCondition_6.mapOneMapZeroGt (IsScalarTower.toAlgHom S.k C Ω) hz
  have hPowEqLeTrans_5 := powBoundInProof_507 hG g
  refine ⟨A.card, o', z, hn, hCardIdentity_31.trans (powBoundInProof_38 hJImpl (by omega)), hz, fun l => ⟨?_, ?_⟩, ?_, ?_⟩
  · refine (hzs l).mono ?_
    rw [← Function.iterate_add_apply]
    exact powBoundInProof_38 hJImpl (by omega)
  · set w : Option (Fin (S.r + 1)) → Ω := fun i => i.elim (algebraMap S.k Ω θ) ξ
    have hgen : gen w = IntermediateField.adjoin ℚ (Set.range w) := rfl
    have hw : ∀ i, w i ∈ gen w := fun i => by rw [hgen]; exact IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩
    have aevalEqEvalEval : ∀ p : MvPolynomial (Option (Fin (S.r + 1))) ℤ, aeval w p ∈ gen w := fun p => by
      induction p using MvPolynomial.induction_on with
      | C c => simpa using intCast_mem (gen w) c
      | add p p' hp hp' => simpa using add_mem hp hp'
      | mul_X p i hp => simpa using mul_mem hp (hw i)
    have hk : ∀ c : S.k, algebraMap S.k Ω c ∈ gen w := fun c => by
      obtain ⟨_, hD, -⟩ := hS
      let φ : S.k →ₐ[ℚ] Ω := (algebraMap S.k Ω).toRatAlgHom
      have hc : φ c ∈ (IntermediateField.adjoin ℚ {θ}).map φ :=
        (IntermediateField.mem_map _).2 ⟨c, by rw [hD.1]; trivial, rfl⟩
      rw [IntermediateField.adjoin_map, Set.image_singleton] at hc
      exact (IntermediateField.adjoin_simple_le_iff.2 (hw none)) hc
    have hle : gen (fun i => algebraMap C Ω (Γ.u i)) ≤ gen w := by
      show IntermediateField.adjoin ℚ _ ≤ _
      refine IntermediateField.adjoin_le_iff.2 ?_
      rintro _ ⟨i, rfl⟩
      obtain ⟨p, p', -, -, hp', hpp⟩ := Γ.quot i
      have hx : algebraMap C Ω (Γ.u i) = aeval w p / aeval w p' := by
        rw [eq_div_iff hp', mul_comm]; exact hpp
      show algebraMap C Ω (Γ.u i) ∈ (gen w : Set Ω)
      rw [SetLike.mem_coe, hx]; exact div_mem (aevalEqEvalEval p) (aevalEqEvalEval p')
    apply xMemGen (k := S.k) w hk
    · obtain ⟨pp, hp0, hpx⟩ := (Γ.closure (algebraMap C Ω (z l))).1 ⟨z l, rfl⟩
      refine ⟨pp.map (IntermediateField.inclusion hle).toRingHom,
        (Polynomial.map_ne_zero_iff (IntermediateField.inclusion hle).injective).2 hp0, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      exact hpx
    · intro σ hσ
      have hHomogeneous : ∀ l, σ (ξ l) = ξ l := fun l => hσ (some l)
      have permInProof_11 : A.image (S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω)) = A :=
        Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun a ha => hArithmeticActionMemA_2 σ hHomogeneous a ha)
          (by rw [Finset.card_image_of_injective _ (S.G.injectiveRingHom S.homogeneous _)])
      have hs := Finset.sum_image (f := fun x : S.G.Point Ω => x) (s := A)
        (g := S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω)) fun x _ y _ h => S.G.injectiveRingHom S.homogeneous _ h
      rw [permInProof_11] at hs
      have hHomogeneousEqSum_2 : S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) (∑ a ∈ A, a) = ∑ a ∈ A, a := by
        rw [map_sum]; exact hs.symm
      have hAlgebraMapIdentity_55 : (∑ a ∈ A, a).SrcCompatAevalIffTgtData fun l => σ (algebraMap C Ω (z l)) := by
        rw [← hHomogeneousEqSum_2]; exact S.G.pointGtHIdentityGt S.homogeneous (σ : Ω →ₐ[S.k] Ω) hTsupportInclusion
      obtain ⟨c, -, hc⟩ := hTsupportInclusion.existsAlgebraMapRange hAlgebraMapIdentity_55
      have hc1 : c = 1 := by
        have := congrFun hc o'
        simp only [hz.2.1, map_one, Pi.smul_apply, smul_eq_mul, mul_one] at this
        exact this.symm
      have := congrFun hc l
      rw [hc1, one_smul] at this
      exact this
  · intro D D' hDD' i
    rw [CorollariesLogCotangentCondition_6.algebraMapEqLam_2 S.ω Γ.lam o' z D' D hDD' i]
    have hvImpl : ∀ b, S.ω.value b o' (fun l => algebraMap C Ω (z l)) D = S.homogeneousRestrictScalars D (∑ a ∈ A, a) b := fun b => by
      rw [UltrafilterTendstoTendstoCharZero.homogeneousRestrictScalars, S.G.evalIdentity_11 S.homogeneous b (D.restrictScalars S.k) hTsupportInclusion hPullEqBy]
      rfl
    have hsum : ∀ b, S.homogeneousRestrictScalars D (∑ a ∈ A, a) b = ∑ a ∈ A, S.homogeneousRestrictScalars D a b := fun b => map_sum _ _ _
    simp only [hvImpl, hsum, Finset.smul_sum]
    rw [Finset.sum_comm, ← Finset.smul_sum, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun a ha => hHACSpanUniv a ha D i
  · intro O hE htrImpl
    obtain ⟨T, hT'⟩ := hIS S.k S.r S.ι S.ρ S.homogeneous S.ω S.G
    obtain ⟨H, hH⟩ := hT' Ω O fun t _ => by rw [IsScalarTower.algebraMap_apply S.k S.E Ω]; exact hE _
    refine (hH _ _ hTsupportInclusion).1 (H.sum_mem fun a ha => ?_)
    obtain ⟨x, hx, hxI⟩ := hAO O hE htrImpl a ha
    exact (hH a x hx).2 hxI

end GCondition

end Corollaries.LogCotangent
