module
public import P.EffectiveFaltingsCosets.GaloisActionOnPoints.AevalConditionGt
public import P.EffectiveFaltingsCosets.GaloisActionOnPoints.LogBound
public import P.EffectiveFaltingsCosets.GaloisActionOnPoints.LamEqZero
public import P.EffectiveFaltingsCosets.GaloisActionOnPoints.LamEqAlgebraMap
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.LamIffDerivation
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.SubmoduleNeAeva
public import P.EffectiveFaltingsCosets.GaloisActionOnPoints.CardIdentity
public import P.EffectiveFaltingsCosets.GaloisActionOnPoints.IsAlgebraicGt
public import P.EffectiveFaltingsCosets.GaloisActionOnPoints.NatDegreeEqAeval
public import P.EffectiveFaltingsCosets.GaloisActionOnPoints.AlgOfSize
public import P.EffectiveFaltingsCosets.GaloisActionOnPoints.NatDegreeEqZ
public import P.EffectiveFaltingsCosets.GaloisActionOnPoints.AevalNeZero
public import P.EffectiveFaltingsCosets.GaloisActionOnPoints.SubNeCard

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GPointConditionCondition_3
open MvPolynomial Arithmetic.V.EffectiveForm

theorem subNeG (tInProof_3 : PointGeneratesCondition) (dualNumber_36 : PointLamCondition) {G G' G'' : ℕ → ℕ} (hJImpl : ClosedConditionDimCondition 1 G G')
    (hJ' : ClosedConditionDimCondition 1 G' G'') (hT : BallEtaleSizedIteratesData G) (logMax_19 : CharZeroCardCondition_2 G G') (argumentInProof_3 : MvPolynomialCardCondition_14 G) (hLogBound_47 : PointCondition_3 G)
    (submoduleFrame_2 : PointCardCondition G) (hdescInProof_3 : CharZeroIsAlgClosedCondition_51 G) (S : UltrafilterTendstoTendstoCharZero) (g : ℕ) (θ : S.k) (hS : S.GenCardCondition g θ)
    (Ω : Type) [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    (P : S.G.Point Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω) (T : Finset (Fin (S.r + 1)))
    (Ψ : S.MvPolynomialIsHomogeneousCondition_6 g P o ξ T) (σ : S.E ≃ₐ[S.k] S.E) (hTIdentity : ∀ t ∈ Ψ.V, σ t = t)
    (Φ : Polynomial ℤ) (hn : 1 ≤ Φ.natDegree) (h0 : Φ.coeff 0 ≠ 0)
    (hΦs : ValuationCoeffTaylorData g Φ) (x : S.G.Point S.E) (w : Fin (S.r + 1) → S.E) (hxw : x.SrcCompatAevalIffTgtData w)
    (hgen : CharZeroIntermediateFieldCondition (G'' g) ξ T w) (polynomialAeval_27 : Polynomial.aeval (S.arithmeticActionImpl σ) Φ x ∈ Ψ.H) :
    ∃ (q : S.G.Point S.E) (N : ℕ), x - q ∈ Ψ.H ∧ N ≠ 0 ∧ N ∣ (G'' g).factorial ∧ (S.arithmeticActionImpl σ ^ N) q = q := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have hG : ValuationCondition G := hJImpl.1
  have hG' : ValuationCondition G' := hJ'.1
  have hGG' : ∀ b, G b ≤ G' b := fun b => (hG.xLeJump b).trans (by simpa using hJImpl.2 b)
  obtain ⟨_, ⟨hIntermediateFieldEqTop_11, hμ, -, hrgImpl, -, hLe_66, -, -⟩, -⟩ := id hS
  set n := Φ.natDegree with denInProof_13
  have hng : n ≤ g := hΦs.1
  have hpg : Ψ.p ≤ g := Ψ.constants.2.1
  let Xb : Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1)) → S.E := fun j =>
    j.elim (algebraMap S.k S.E θ) (Sum.elim (fun boundedDegreePolynomial => Ψ.lam boundedDegreePolynomial.1 boundedDegreePolynomial.2) fun ilImpl => (σ ^ (ilImpl.1 : ℕ)) (w ilImpl.2))
  have hCardEqHbound : Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1))) =
      Ψ.p * S.ω.g + (n + 1) * (S.r + 1) + 1 := by simp
  obtain ⟨m, Ω₁, _, _, _, W, T', hgm, monicInProof_33, hspec, hbasis, hsize, hAevalNeZero_3⟩ :=
    logMax_19 (2 * Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1))) + g) _ S.E Xb (by omega)
  let _ : Algebra S.k Ω₁ := ((algebraMap S.E Ω₁).comp (algebraMap S.k S.E)).toAlgebra
  have : IsScalarTower S.k S.E Ω₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : CharZero Ω₁ := charZero_of_injective_algebraMap (algebraMap S.E Ω₁).injective
  have hcmImpl : Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1))) ≤ m := by omega
  have hAddEqLeTrans_2 : g ≤ m := by omega
  have hrm : S.r + 1 ≤ m := by omega
  have hMaxContactReductionIdentity : Fintype.card T' ≤ m := by
    rw [Fintype.card_coe]; exact (Finset.card_le_univ T').trans hcmImpl
  have hCardEqBy_92 : 2 * Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1))) + g ≤ G'^[6] g := by
    rw [hCardEqHbound]
    have h1 : Ψ.p * S.ω.g ≤ G'^[1] g := hG'.mulLeMax (i := 0) hpg hLe_66
    have h2 : (n + 1) * (S.r + 1) ≤ G'^[2] g :=
      hG'.mulLeMax (i := 1) (by have := hG'.addLeMax 1 g; omega) (by have := hG'.addLeMax 1 g; omega)
    have h3 : Ψ.p * S.ω.g + (n + 1) * (S.r + 1) ≤ G'^[3] g := hG'.add_memInProof (hG'.up h1 (by norm_num)) h2
    have h4 : Ψ.p * S.ω.g + (n + 1) * (S.r + 1) + 1 ≤ G'^[4] g :=
      hG'.add_memInProof h3 (by have := hG'.addLeMax 3 g; omega)
    have h5 : 2 * (Ψ.p * S.ω.g + (n + 1) * (S.r + 1) + 1) ≤ G'^[5] g :=
      hG'.mulLeMax (by have := hG'.addLeMax 4 g; omega) h4
    exact hG'.add_memInProof h5 (hG'.bLePow 5 g)
  have hmBImpl : m ≤ G'^[7] g := by
    have h1 := hG.bLePow 50 m
    have h2 : G' (2 * Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1))) + g) ≤
        G'^[7] g := by
      have := hG'.1 hCardEqBy_92
      rwa [← Function.iterate_succ_apply' G' 6 g] at this
    omega
  have hiterImpl : ∀ k b, G^[k] b ≤ G'^[k] b := by
    intro k
    induction k with
    | zero => intro b; exact le_rfl
    | succ k ih =>
      intro b
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (hGG' _).trans (hG'.1 (ih b))
  have hbound : ∀ k, k ≤ 80 → G^[k] m ≤ G'' g := by
    intro k hk
    have h1 : G^[k] m ≤ G'^[k + 7] g := by
      rw [Function.iterate_add_apply]; exact (hiterImpl k m).trans (hG'.powLeSize le_rfl hmBImpl)
    have h2 : G'^[k + 7] g ≤ Arithmetic.V.EffectiveForm.jump G' g :=
      hG'.powLeJump_2 (by have := hG'.addLeMax 99 g; have := hG'.bLePow 99 g; omega)
    exact h1.trans (h2.trans (by simpa using hJ'.2 g))
  have hrel : ∀ h : MvPolynomial _ ℤ, Bounded (G^[50] m) h → aeval Xb h = 0 → aeval W h = 0 :=
    fun h hb h0 => by_contra fun hNeInProof => hAevalNeZero_3 h hb hNeInProof h0
  have hAlgebraicIndependentEqHbasis : AlgebraicIndependent S.E fun t : T' => W t := hbasis.1
  have hAlgebraicIndependentEqRestrict : AlgebraicIndependent ℚ fun t : T' => W t := (S.algebraicIndependentIff _).1 hAlgebraicIndependentEqHbasis
  have hPowIdentity_841 : g ≤ G^[50] m := hAddEqLeTrans_2.trans (hG.bLePow 50 m)
  have hAlgebraMapIdentity_22 : W none = algebraMap S.k Ω₁ θ := by
    rw [algebraMapIdentity_221 W Xb hspec hrel none (by
      obtain ⟨μ, hμ0, arithmeticEffectiveForm_60, hAevalGt_4⟩ := hμ
      refine ⟨μ, hμ0, arithmeticEffectiveForm_60.mono hPowIdentity_841, ?_⟩
      change aeval (algebraMap S.k S.E ∘ fun _ : Unit => θ) μ = 0
      rw [aeval_algebraMap_apply, hAevalGt_4, map_zero])]
    exact (IsScalarTower.algebraMap_apply S.k S.E Ω₁ θ).symm
  have hInlEqAlgebraMap_2 : ∀ b a, W (some (Sum.inl (b, a))) = algebraMap S.E Ω₁ (Ψ.lam b a) := fun b a =>
    algebraMapIdentity_221 W Xb hspec hrel _
      ((Ψ.constants.1.2 _ (Ψ.constants.2.2 b a)).mono hPowIdentity_841)
  let evalEqUniv : Fin (n + 1) → Fin (S.r + 1) → Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1)) :=
    fun i l => some (Sum.inr (i, l))
  have hwo : S.ω.AevalCondition o w := aevalCondition_2 S Ψ.sized.1 hgen.1
  have hPrimrecSuccEqZero_3 : ∀ i, S.ω.AevalCondition o fun l => Xb (evalEqUniv i l) := fun i => mapOneMapZeroGt S (σ ^ (i : ℕ)) hwo
  have isOpenInProof_31 : ∀ i, S.ω.AevalCondition o fun l => W (evalEqUniv i l) := fun i =>
    aevalConditionGt S hS W Xb (by have := hG.addLeMax 50 m; omega) hrel none hAlgebraMapIdentity_22 rfl (evalEqUniv i) (hPrimrecSuccEqZero_3 i)
  have hPointIdentity_4 : ∀ i, ∃ Z : S.G.Point Ω₁, Z.SrcCompatAevalIffTgtData fun l => W (evalEqUniv i l) := fun i =>
    LogForms.Point.existsPoint S.homogeneous (isOpenInProof_31 i).2.2 ⟨o, (isOpenInProof_31 i).1, by rw [(isOpenInProof_31 i).2.1]; exact one_ne_zero⟩
  choose Pt hEvalGtElim using hPointIdentity_4
  have hptImpl : ∀ i : Fin (n + 1), ((S.arithmeticActionImpl σ ^ (i : ℕ)) x).SrcCompatAevalIffTgtData fun l => Xb (evalEqUniv i l) := fun i => by
    rw [arithmeticActionIdentity_30]; exact arithmeticActionGtRep S _ hxw
  have hLogIdentity_54 : ∑ i : Fin (n + 1), Φ.coeff i • (S.arithmeticActionImpl σ ^ (i : ℕ)) x ∈ Ψ.H := by
    have e : Polynomial.aeval (S.arithmeticActionImpl σ) Φ x = ∑ i : Fin (n + 1), Φ.coeff i • (S.arithmeticActionImpl σ ^ (i : ℕ)) x := by
      rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply, Fin.sum_univ_eq_sum_range
        (fun i => Φ.coeff i • (S.arithmeticActionImpl σ ^ i) x)]
      simp only [LinearMap.smul_apply]
      rfl
    exact e ▸ polynomialAeval_27
  have hDerivation_5 : ∀ (D : Derivation S.E Ω₁ Ω₁) (b : Fin Ψ.p),
      ∑ i : Fin (n + 1), (Φ.coeff i : Ω₁) * ∑ a, Ψ.lam b a • S.homogeneousRestrictScalars D (Pt i) a = 0 :=
    fun D b => lamEqZero_4 tInProof_3 hG hLogBound_47 submoduleFrame_2 S g θ hS Ψ W T' Xb m hAlgebraicIndependentEqHbasis hsize hspec hAevalNeZero_3 hcmImpl hAddEqLeTrans_2
      (by omega) Pt (fun i => (S.arithmeticActionImpl σ ^ (i : ℕ)) x) evalEqUniv hEvalGtElim hptImpl (fun i => Φ.coeff i)
      (fun i => (hΦs.2 i).trans hAddEqLeTrans_2) hLogIdentity_54 D b
  let a : Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin n × Fin (S.r + 1)) →
      Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1)) :=
    Option.map (Sum.map id fun ilImpl => (ilImpl.1.castSucc, ilImpl.2))
  let b : Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin n × Fin (S.r + 1)) →
      Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1)) :=
    Option.map (Sum.map id fun ilImpl => (ilImpl.1.succ, ilImpl.2))
  have hab : ∀ j, Xb (b j) = σ.toRingEquiv (Xb (a j)) := by
    rintro (_ | (boundedDegreePolynomial | ilImpl))
    · exact (σ.commutes θ).symm
    · exact (hTIdentity _ (Ψ.constants.2.2 _ _)).symm
    · change (σ ^ ((ilImpl.1.succ : Fin (n + 1)) : ℕ)) (w ilImpl.2) = σ ((σ ^ ((ilImpl.1.castSucc : Fin (n + 1)) : ℕ)) (w ilImpl.2))
      rw [Fin.val_succ, Fin.val_castSucc, pow_succ', AlgEquiv.mul_apply]
  have realInProof_62 : Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin n × Fin (S.r + 1))) ≤ m := by
    have : Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin n × Fin (S.r + 1))) =
        Ψ.p * S.ω.g + n * (S.r + 1) + 1 := by simp
    rw [this]; rw [hCardEqHbound] at hcmImpl; nlinarith
  obtain ⟨s₀, hs₀⟩ := logBound_8 hG argumentInProof_3 W T' hAlgebraicIndependentEqRestrict m hsize hMaxContactReductionIdentity realInProof_62 Xb hspec hrel σ.toRingEquiv a b hab
  have hAlgebraMapIdentity_186 : s₀ (algebraMap S.k Ω₁ θ) = algebraMap S.k Ω₁ θ := by rw [← hAlgebraMapIdentity_22]; exact hs₀ none
  have hAlgebraMapIdentity_284 : ∀ c : S.k, s₀ (algebraMap S.k Ω₁ c) = algebraMap S.k Ω₁ c := by
    intro c
    have hc : c ∈ IntermediateField.adjoin ℚ {θ} := hIntermediateFieldEqTop_11 ▸ IntermediateField.mem_top
    induction hc using IntermediateField.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact hAlgebraMapIdentity_186
    | algebraMap x => simp
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
  let s : Ω₁ ≃ₐ[S.k] Ω₁ := AlgEquiv.ofRingEquiv (f := s₀) hAlgebraMapIdentity_284
  obtain ⟨τ, hτ⟩ := powerSeriesIdentity_2 (E := S.E) s₀
  have hLamIdentity_60 : ∀ b a, τ (Ψ.lam b a) = Ψ.lam b a := fun b' a' => (algebraMap S.E Ω₁).injective (by
    rw [← hτ, ← hInlEqAlgebraMap_2]; exact hs₀ (some (Sum.inl (b', a'))))
  have hshift : ∀ i : Fin n, S.G.map S.homogeneous (s : Ω₁ →ₐ[S.k] Ω₁) (Pt i.castSucc) = Pt i.succ := fun i =>
    LogForms.Point.SrcCompatAevalIffTgtData.ext (S.G.pointGtHIdentityGt S.homogeneous _ (hEvalGtElim i.castSucc)) (by
      convert hEvalGtElim i.succ using 1
      funext l
      exact hs₀ (some (Sum.inr (i, l))))
  have hV := lamEqAlgebraMap_2 S Ψ.lam Φ hn Pt s τ hτ hLamIdentity_60 hshift hDerivation_5
  obtain ⟨specCommRingCat_9, Q₀, inrInProof_38, aevalCondition_11, supportMatrix_5, hkill, hframe, hAlgebraicIndependentGt_2, hAlgOfSizeGt_2⟩ := lamIffDerivation hG hT hLogBound_47 S g Ψ W T' Xb m
    hAlgebraicIndependentEqHbasis hsize hspec hAevalNeZero_3 hcmImpl hAddEqLeTrans_2 hrm (evalEqUniv 0) (Pt 0) (hEvalGtElim 0) (isOpenInProof_31 0) x w hxw (fun l => by simp [Xb, evalEqUniv])
    (hbound 1 (by norm_num)) hgen
  obtain ⟨q, e, finiteIndexInProof_25, heVImpl, sumApply, hspanImpl, hquot⟩ := submoduleNeAeva hG hT S hS (W ∘ a) (fun t : T' => W t) hAlgebraicIndependentEqRestrict m
    hAddEqLeTrans_2 (by
      have h1 : Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin n × Fin (S.r + 1))) ≤
          Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1))) := by
        rw [hCardEqHbound]; simp
      have h2 : Fintype.card T' ≤ Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1))) := by
        rw [Fintype.card_coe]; exact Finset.card_le_univ T'
      omega) (fun j => hsize (a j)) none hAlgebraMapIdentity_22 Ψ.lam (fun b' a' => some (Sum.inl (b', a'))) (fun b' a' => hInlEqAlgebraMap_2 b' a')
    o (fun i : Fin n => Pt i.castSucc) (fun i l => some (Sum.inr (i, l))) (fun i => hEvalGtElim i.castSucc)
    (fun i => isOpenInProof_31 i.castSucc)
  have swapApplyDef : (⟨0, hn⟩ : Fin n).castSucc = 0 := Fin.ext rfl
  have hIsAlgebraicGt : ∀ l, IsAlgebraic (gen fun tiImpl : Fin q × (Fin n × Fin Ψ.p) => e tiImpl.1 tiImpl.2) (specCommRingCat_9 l) := fun l =>
    isAlgebraicGt_3 dualNumber_36 S hn Ψ.lam (fun i : Fin n => Pt i.castSucc) (by simpa [swapApplyDef] using hframe) e finiteIndexInProof_25 heVImpl
      hspanImpl (specCommRingCat_9 l) fun D hD => hkill D (by simpa [swapApplyDef] using hD) l
  obtain ⟨mvPolynomialGtEval, M, hxq, hM0Impl, hMdImpl, hMq⟩ := subNeCard hG hT hdescInProof_3 S W T' Xb m hAlgebraicIndependentEqRestrict hsize hspec hAevalNeZero_3 hcmImpl
    hrm σ s₀ a b hab hs₀ (CorollariesLogCotangentCondition_2.matrixNatDegree Φ Ψ.p) (CorollariesLogCotangentCondition_2.isUnitInProof_38 Ψ.p h0) _ hV e
    finiteIndexInProof_25 heVImpl sumApply hspanImpl hquot (evalEqUniv 0) (Pt 0) (hEvalGtElim 0) specCommRingCat_9 Q₀ inrInProof_38 aevalCondition_11 Ψ.H supportMatrix_5 T hAlgebraicIndependentGt_2 hAddEqLeTrans_2 hAlgOfSizeGt_2 hIsAlgebraicGt x
    (by simpa [Xb, evalEqUniv] using hxw)
  refine ⟨mvPolynomialGtEval, M, hxq, hM0Impl, hMdImpl.trans ?_, hMq⟩
  have hMatrixBound_9 : Fintype.card (Fin n × Fin Ψ.p) ≤ G^[1] m := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact hG.mulLeMax (i := 0) (hng.trans hAddEqLeTrans_2) (hpg.trans hAddEqLeTrans_2)
  have h1 : G (Fintype.card (Fin n × Fin Ψ.p)) ≤ G^[30] m := hG.up (hG.powBoundInProof_4 hMatrixBound_9) (by norm_num)
  have h2 : G (Fintype.card (Fin n × Fin Ψ.p)) + G^[30] m ≤ G'' g :=
    (hG.add_memInProof h1 le_rfl).trans (hbound 31 (by norm_num))
  exact (Nat.factorial_mul_factorial_dvd_factorial_add _ _).trans (Nat.factorial_dvd_factorial h2)

end Corollaries.LogCotangent.GPointConditionCondition_3
