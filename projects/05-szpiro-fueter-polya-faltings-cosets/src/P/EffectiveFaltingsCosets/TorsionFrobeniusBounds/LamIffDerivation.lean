module
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.MvPolynomialIsHomogeneousCondition6Mono
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.InjectiveEqTrace
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.UnfoldIdeal
import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.AlgebraicIndependentIff
import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.PIdentity

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GPointConditionCondition_3
open MvPolynomial Arithmetic.V.EffectiveForm

private theorem aevalIdentity_892 {τ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (a : A) (b : τ → A)
    (H : MvPolynomial (Option τ) ℤ) :
    φ (aeval (fun o : Option τ => o.elim a b) H) = aeval (fun o : Option τ => o.elim (φ a) fun t => φ (b t)) H := by
  refine (MvPolynomial.comp_aeval_apply (f := fun o : Option τ => o.elim a b) φ.toIntAlgHom H).trans
    (congrArg (fun z => aeval z H) (funext fun o => ?_))
  cases o <;> rfl

open scoped IntermediateField.algebraAdjoinAdjoin in
private theorem isAlgebraicIntermediateField_7 {E Ω n : Type} [Field E] [CharZero E] [Field Ω] [Algebra E Ω] {ξ η : n → Ω}
    {T : Finset n} (hT : AlgebraicIndependent E fun t : T => ξ t) {g : ℕ}
    (hη : ∀ l, AlgOfSize g (fun t : T => ξ t) (η l)) (y : IntermediateField.adjoin E (Set.range ξ ∪ Set.range η)) :
    IsAlgebraic (IntermediateField.adjoin E (Set.range ξ)) (y : Ω) := by
  set F := IntermediateField.adjoin E (Set.range ξ)
  have hle : (IntermediateField.adjoin E (Set.range fun t : T => ξ t)).toSubalgebra ≤ F.toSubalgebra :=
    IntermediateField.toSubalgebra_le_toSubalgebra.mpr
      (IntermediateField.adjoin.mono E _ _ (Set.range_subset_iff.mpr fun t => Set.mem_range_self _))
  have hgen : ∀ z ∈ Set.range ξ ∪ Set.range η, IsAlgebraic F z := by
    rintro _ (⟨l, rfl⟩ | ⟨l, rfl⟩)
    · exact isAlgebraic_algebraMap (⟨ξ l, IntermediateField.subset_adjoin E _ ⟨l, rfl⟩⟩ : F)
    · exact IsAlgebraic.tower_top_of_subalgebra_le hle (GConditionCondition.isAlgebraicIntermediateField hT (hη l))
  have hadj := (IntermediateField.isAlgebraic_adjoin_iff_isAlgebraic (F := F)
    (S := Set.range ξ ∪ Set.range η)).mpr hgen
  have hmem : (y : Ω) ∈ IntermediateField.adjoin F (Set.range ξ ∪ Set.range η) :=
    (IntermediateField.adjoin_le_iff (T := (IntermediateField.adjoin F (Set.range ξ ∪ Set.range η)).restrictScalars E)).mpr
      (fun z hz => by
        rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars]
        exact IntermediateField.subset_adjoin F _ hz) y.2
  exact IntermediateField.isAlgebraic_iff.mp (hadj.isAlgebraic ⟨y, hmem⟩)

private theorem existsPoint_3 (S : UltrafilterTendstoTendstoCharZero) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] (K : IntermediateField S.E Ω) {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    (ho : S.ω.AevalCondition o ξ) (hKMembership_5 : ∀ l, ξ l ∈ K) : ∃ P : S.G.Point K, P.SrcCompatAevalIffTgtData fun l => ⟨ξ l, hKMembership_5 l⟩ := by
  refine LogForms.Point.existsPoint S.homogeneous (fun i => ?_) ⟨o, ho.1, fun h => ?_⟩
  · apply Subtype.val_injective
    have h := MvPolynomial.comp_aeval_apply (f := fun l => (⟨ξ l, hKMembership_5 l⟩ : K)) (K.val.restrictScalars S.k) (S.ρ i)
    exact h.trans ((ho.2.2 i).trans rfl)
  · have h' := congrArg Subtype.val h
    exact one_ne_zero ((ho.2.1.symm.trans h').trans rfl)

theorem lamIffDerivation {G : ℕ → ℕ} (hG : ValuationCondition G) (hT : BallEtaleSizedIteratesData G) (hLogBound_47 : PointCondition_3 G) (S : UltrafilterTendstoTendstoCharZero) (g : ℕ)
    {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.Point Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} {T : Finset (Fin (S.r + 1))}
    (Ψ : S.MvPolynomialIsHomogeneousCondition_6 g P o ξ T) {Ω₁ : Type} [Field Ω₁] [CharZero Ω₁] [IsAlgClosed Ω₁] [Algebra S.k Ω₁]
    [Algebra S.E Ω₁] [IsScalarTower S.k S.E Ω₁] {ι : Type} [Fintype ι] (W : ι → Ω₁) (T' : Finset ι)
    (Xb : ι → S.E) (m : ℕ) (hind : AlgebraicIndependent S.E fun t : T' => W t)
    (hsize : ∀ i, AlgOfSize m (fun t : T' => W t) (W i)) (hspec : MvPolynomialAevalCondition_3 S.E W Xb)
    (hAevalNeZero_3 : ∀ h : MvPolynomial ι ℤ, Bounded (G^[50] m) h → aeval W h ≠ 0 → aeval Xb h ≠ 0)
    (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m) (hr : S.r + 1 ≤ m) (finiteIndexInProof_49 : Fin (S.r + 1) → ι) (pointInProof_18 : S.G.Point Ω₁)
    (hGt_29 : pointInProof_18.SrcCompatAevalIffTgtData fun l => W (finiteIndexInProof_49 l)) (hAevalConditionGt : S.ω.AevalCondition o fun l => W (finiteIndexInProof_49 l)) (x : S.G.Point S.E)
    (w : Fin (S.r + 1) → S.E) (hxw : x.SrcCompatAevalIffTgtData w) (eqnsInProof_3 : ∀ l, Xb (finiteIndexInProof_49 l) = w l) {e : ℕ} (he : G m ≤ e)
    (hgen : CharZeroIntermediateFieldCondition e ξ T w) :
    ∃ (specCommRingCat_9 : Fin (S.r + 1) → Ω₁) (Q₀ : S.G.Point Ω₁), Q₀.SrcCompatAevalIffTgtData specCommRingCat_9 ∧ S.ω.AevalCondition o specCommRingCat_9 ∧ S.supportMatrix (pointInProof_18 - Q₀) = Ψ.H ∧
      (∀ D : Derivation S.E Ω₁ Ω₁, (∀ b, ∑ a, Ψ.lam b a • S.homogeneousRestrictScalars D pointInProof_18 a = 0) → ∀ l, D (specCommRingCat_9 l) = 0) ∧
      (∀ v : Fin S.ω.g → S.E, (∀ b, ∑ a, Ψ.lam b a * v a = 0) ↔
        ∃ D : Derivation S.E Ω₁ Ω₁, S.homogeneousRestrictScalars D pointInProof_18 = fun a => algebraMap S.E Ω₁ (v a)) ∧
      AlgebraicIndependent ℚ (fun t : T => W (finiteIndexInProof_49 t)) ∧ ∀ l, AlgOfSize g (fun t : T => W (finiteIndexInProof_49 t)) (specCommRingCat_9 l) := by
  classical
  obtain ⟨hXDistinct, homogeneousInProof_2, hHDHchain, hAlgOfSizeEqBy⟩ := Ψ.sized
  have monicInProof_33 : G m ≤ G^[50] m := by
    have h := hG.powLeSize (i := 1) (j := 50) (b := m) (b' := m) (by norm_num) le_rfl
    rwa [Function.iterate_one] at h
  have hRenameSubtypeIdentity : CharZeroIntermediateFieldCondition (G m) W T' Xb := renameSubtype hspec hind fun h hb => hAevalNeZero_3 h (hb.mono monicInProof_33)
  have isOpenInProof_31 : W (finiteIndexInProof_49 o) = 1 := hAevalConditionGt.2.1
  have hwo : w o = 1 := by
    have h1 := hspec (X (finiteIndexInProof_49 o) - 1) (by simp [isOpenInProof_31])
    rw [← eqnsInProof_3 o]
    simpa [sub_eq_zero] using h1
  have hx : x ∈ S.supportMatrix P := (LogForms.Point.aevalEqZero_5 homogeneousInProof_2 hxw hXDistinct.2.1 hwo).2 hgen.1
  have hPs : P.Specialises S.E pointInProof_18 :=
    hLogBound_47 S m Ω Ω₁ P o ξ T hr (Ψ.sized.mono hgm) ι W T' Xb hcard hind hRenameSubtypeIdentity pointInProof_18 x (fun l => X (finiteIndexInProof_49 l))
      (fun l => W (finiteIndexInProof_49 l)) (by simpa using hGt_29) (by simpa [eqnsInProof_3] using hxw) hGt_29 (fun l => hsize (finiteIndexInProof_49 l)) hx
  have hAevalEqBy_8 : MvPolynomialAevalCondition_3 S.E ξ fun l => W (finiteIndexInProof_49 l) :=
    (LogForms.Point.aevalEqZero_5 homogeneousInProof_2 hGt_29 hXDistinct.2.1 isOpenInProof_31).1 hPs
  have hAlgebraicIndependentEqRestrict : AlgebraicIndependent ℚ fun t : T => W (finiteIndexInProof_49 t) := by
    by_contra hDepPos_3
    have hAlgebraicIndependentEqHne : AlgebraicIndependent ℚ fun t : T' => W t := (S.algebraicIndependentIff _).1 hind
    have hfam : FieldCharZeroCharZeroQuotData.FamImpl { K := Ω₁, τ := T', y := fun t : T' => W t, indep := hAlgebraicIndependentEqHne } m
        (fun t : T => W (finiteIndexInProof_49 t)) := by
      refine ⟨?_, ?_, fun t => hsize _⟩
      · exact (Fintype.card_subtype_le _).trans hcard
      · exact (Fintype.card_subtype_le _).trans ((Fintype.card_fin _).le.trans hr)
    obtain ⟨H, hH0, boundedDegree_138, cardFinset⟩ := (hT.1.2.2.1 : SizeCalculus.InrInlCarrier G) _ m T _ hfam hDepPos_3
    refine hgen.2 ⟨H, hH0, boundedDegree_138.mono he, ?_⟩
    have h1 := hspec (MvPolynomial.map (algebraMap ℤ S.E) (rename (fun t : T => finiteIndexInProof_49 t) H))
      (by rw [aeval_map_algebraMap, aeval_rename]; exact cardFinset)
    rw [aeval_map_algebraMap, aeval_rename] at h1
    simpa [Function.comp_def, eqnsInProof_3] using h1
  have hAlgebraicIndependentEqHbasis : AlgebraicIndependent S.E fun t : T => W (finiteIndexInProof_49 t) := (S.algebraicIndependentIff _).2 hAlgebraicIndependentEqRestrict
  set K := IntermediateField.adjoin S.E (Set.range ξ ∪ Set.range Ψ.η)
  have hKMembership_5 : ∀ l, ξ l ∈ K := fun l => IntermediateField.subset_adjoin _ _ (Or.inl ⟨l, rfl⟩)
  have hKBound_6 : ∀ l, Ψ.η l ∈ K := fun l => IntermediateField.subset_adjoin _ _ (Or.inr ⟨l, rfl⟩)
  have hK : ∀ y : K, IsAlgebraic (IntermediateField.adjoin S.E (Set.range ξ)) (y : Ω) :=
    isAlgebraicIntermediateField_7 hHDHchain Ψ.hasImpl.2.2
  obtain ⟨f, hf⟩ := injectiveEqTrace ξ (fun l => W (finiteIndexInProof_49 l)) T
    (fun l => GConditionCondition.isAlgebraicIntermediateField hHDHchain (hAlgOfSizeEqBy l)) hAevalEqBy_8 hAlgebraicIndependentEqHbasis K hKMembership_5 hK
  obtain ⟨ConeCondition, hPK⟩ := existsPoint_3 S K hXDistinct hKMembership_5
  obtain ⟨ContinuousFderivCondition, hCoeffMembership⟩ := existsPoint_3 S K Ψ.hasImpl.1 hKBound_6
  have hPeq : S.G.map S.homogeneous (K.val.restrictScalars S.k) ConeCondition = P :=
    (S.G.pointGtHIdentityGt S.homogeneous _ hPK).ext homogeneousInProof_2
  have hQeq : S.G.map S.homogeneous (K.val.restrictScalars S.k) ContinuousFderivCondition = Ψ.Q :=
    (S.G.pointGtHIdentityGt S.homogeneous _ hCoeffMembership).ext Ψ.hasImpl.2.1
  have hHomogeneous_11 : pointInProof_18.SrcCompatAevalIffTgtData fun l => f ⟨ξ l, hKMembership_5 l⟩ := by simpa only [hf] using hGt_29
  have hHomogeneousIdentity_9 : S.G.map S.homogeneous (f.restrictScalars S.k) ConeCondition = pointInProof_18 :=
    (S.G.pointGtHIdentityGt S.homogeneous _ hPK).ext hHomogeneous_11
  obtain ⟨Q₀, inrInProof_38⟩ : ∃ Q₀, S.G.map S.homogeneous (f.restrictScalars S.k) ContinuousFderivCondition = Q₀ := ⟨_, rfl⟩
  have hHomogeneousIdentity_4 : Q₀.SrcCompatAevalIffTgtData fun l => f ⟨Ψ.η l, hKBound_6 l⟩ := inrInProof_38 ▸ S.G.pointGtHIdentityGt S.homogeneous _ hCoeffMembership
  refine ⟨fun l => f ⟨Ψ.η l, hKBound_6 l⟩, Q₀, hHomogeneousIdentity_4, ⟨Ψ.hasImpl.1.1, ?_, LogForms.Point.SrcCompatAevalIffTgtData.aevalIffEval S.homogeneous hHomogeneousIdentity_4⟩,
    ?_, fun D hD l => ?_, fun v => ?_, hAlgebraicIndependentEqRestrict, fun l => ?_⟩
  · change f ⟨Ψ.η o, hKBound_6 o⟩ = 1
    rw [show (⟨Ψ.η o, hKBound_6 o⟩ : K) = 1 from Subtype.ext Ψ.hasImpl.1.2.1, map_one]
  · have h1 : P - Ψ.Q = S.G.map S.homogeneous (K.val.restrictScalars S.k) (ConeCondition - ContinuousFderivCondition) := by
      rw [map_sub, hPeq, hQeq]
    have h2 : pointInProof_18 - Q₀ = S.G.map S.homogeneous (f.restrictScalars S.k) (ConeCondition - ContinuousFderivCondition) := by
      rw [map_sub, hHomogeneousIdentity_9, inrInProof_38]
    rw [h2, S.supportMatrixIdentity, ← Ψ.hSupportMatrixEqH, h1, S.supportMatrixIdentity]
  · exact unfoldIdeal S K f homogeneousInProof_2 hXDistinct hKMembership_5 Ψ.lam ⟨Ψ.η l, hKBound_6 l⟩ (fun D' hD' => Ψ.hValueEqZero_4 D' hD' l) hHomogeneous_11 D hD
  · have e1 := S.derivationIff K.val ConeCondition v
    rw [hPeq] at e1
    have e2 := S.derivationIff f ConeCondition v
    rw [hHomogeneousIdentity_9] at e2
    exact (Ψ.frame v).trans (e1.trans e2.symm)
  · obtain ⟨H, hH0, boundedDegree_138, cardFinset⟩ := Ψ.hasImpl.2.2 l
    refine ⟨H, hH0, boundedDegree_138, ?_⟩
    have hK0 : aeval (fun o : Option T => o.elim (⟨Ψ.η l, hKBound_6 l⟩ : K) fun t => ⟨ξ t, hKMembership_5 t⟩) H = 0 :=
      Subtype.val_injective ((aevalIdentity_892 K.val.toRingHom _ _ H).trans cardFinset)
    have h := aevalIdentity_892 f.toRingHom (⟨Ψ.η l, hKBound_6 l⟩ : K) (fun t : T => ⟨ξ t, hKMembership_5 t⟩) H
    rw [hK0, map_zero] at h
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hf] at h
    exact h.symm

end Corollaries.LogCotangent.GPointConditionCondition_3
