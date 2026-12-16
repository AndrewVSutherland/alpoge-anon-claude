import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.AbelianVariety
import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.AbelianVariety2
import P.EffectiveAbelianVarieties.CoordinateChartHeights.IntermediateFieldDiagonal
import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.ComputableGt
import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.TableInt2
import P.EffectiveAbelianVarieties.AbelianVarietyEnumeration.TotalDegreeEqZero
import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.RangeSum
import P.EffectiveAbelianVarieties.ThetaValueIntegrality.IntegralAt
import P.EffectiveAbelianVarieties.RationalPeriodLattices.ComputableTorsionBound
import P.EffectiveAbelianVarieties.RationalPeriodLattices.AddLeAddPairingConjugate
import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.RingHomLeT

namespace AbelianVarietyEncoding

open CategoryTheory AlgebraicGeometry MonObj NumberField IntermediateField Height Module Matrix GaloisIsCommMonObjOfIsProperOfTheory ExplicitAbelianVarieties
  AckCondition ExplicitAbelianVarieties.AbelianVarietyEnumeration

def factorialRange_3 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (b n : ℕ) : ℕ :=
  (b + 1) * AckCondition.rangeFactorialFactorial b n (towerConstFactorial b n (factorialRange e C b))

def CMFieldPropertiesRangeSumCondition : Prop := AbelianVarietyFactsAndExamples ∧ ∀ e C, (IsWeightedHomogeneousLogHeightTheory.MvPolynomialCardCondition_3 e C → CharZeroIntermediateFieldCondition_2 (rangeSum e C) ∧
  TorsionImpl (torsionBoundImpl e C) ∧ CountImpl (factorialRange_3 e C) ∧ GroundBasisCondition fun T => partExplicitConstantsForm T e C) ∧
    (Computable e → Computable₂ C →
      Computable (rangeSum e C) ∧ Computable₂ (torsionBoundImpl e C) ∧ Computable₂ (factorialRange_3 e C))

variable {K : Ground} {A B : AbelianVariety K} {b n m g : ℕ}

abbrev AbelianVariety.grpProper_3 {F : Type} [Field F] (A : AbelianVariety F) : OverSpecGrpGaloisData F :=
  ⟨A.X, A.grp, A.proper, A.integral⟩

abbrev abelianVariety (A : OverSpecGrpGaloisData K) : AbelianVariety K := ⟨.mk A.X, A.proper, A.integral⟩

theorem abelianVarietyIff_2 {w} : A.MvPolynomialSubtypeCondition w ↔ GaloisIsCommMonObjOfIsProperOfTheory.MvPolynomialSubtypeCondition A.grpProper_3 w :=
  ComputableAbelianBounds.abelianVarietyIff_2 (A := ComputableAbelianBounds.abelianVariety A.grpProper_3)

theorem abelianVarietyIff [NumberField K] {δ : 𝓞 K} : A.AlgebraicNumbersFixedClassesPadic b δ ↔ ExplicitAbelianVarieties.AlgebraicNumbersFixedClassesPadic b (δ : K) A.grpProper_3 :=
  ComputableAbelianBounds.abelianVarietyIff (A := ComputableAbelianBounds.abelianVariety A.grpProper_3)

theorem abelianVarietyIff_3 {o Z} : A.SmulBoxSpanDisjointUnionRightData o Z ↔ ∃ c : ExplicitAbelianVarieties.MatrixLinearIndependentCondition A.X (Fin m),
    c.AevalIdentityCondition (0 : MatrixMvPolynomialMatrixZeroLocus A.grpProper_3).xIdentity_2 o ∧
      ∀ y, (∃ P : MatrixMvPolynomialMatrixZeroLocus A.grpProper_3, c.AevalIdentityCondition P.xIdentity_2 y) ↔ y ≠ 0 ∧ y ∈ Z :=
  ⟨fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩,
    fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩⟩

theorem toGrpInProof (h : IsomorphicImpl A.grpProper_3 B.grpProper_3) : Nonempty (A.toGrp ≅ B.toGrp) :=
  ComputableAbelianBounds.toGrpInProof (A := ComputableAbelianBounds.abelianVariety A.grpProper_3) (B := ComputableAbelianBounds.abelianVariety B.grpProper_3) h

theorem isomorphicGrpProper {o} {Z : Set (Fin m → _)} (h : A.SmulBoxSpanDisjointUnionRightData o Z) (h' : B.SmulBoxSpanDisjointUnionRightData o Z) :
    IsomorphicImpl A.grpProper_3 B.grpProper_3 :=
  have ⟨c, o₁, h⟩ := abelianVarietyIff_3.1 h
  have ⟨c', o₂, h'⟩ := abelianVarietyIff_3.1 h'
  isomorphicInProof c c' (fun y => (h y).trans (h' y).symm) o₁ o₂

theorem overForgetEq (f : A.toGrp ≅ B.toGrp) : A.dimension = B.dimension := by
  have e : A.X.left ≅ B.X.left := (Over.forget _).mapIso ((Grp.forget _).mapIso f)
  unfold AbelianVariety.dimension
  rw [IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph]

theorem monObjPowComp (f : A.toGrp ≅ B.toGrp) {w} (h : A.MvPolynomialSubtypeCondition w) : B.MvPolynomialSubtypeCondition w := by
  intro p _ e s n P h₁ h₂ h₃ h₄
  have k := h p e s n (P ≫ f.inv.hom.hom) h₁ h₂ h₃ (by rw [← MonObj.pow_comp, h₄, MonObj.one_comp])
  have i : f.inv.hom.hom ≫ f.hom.hom.hom = 𝟙 _ := ((Grp.forget _).mapIso f).inv_hom_id
  have j : (P ≫ f.inv.hom.hom).left ≫ f.hom.hom.hom.left = P.left := by
    rw [← Over.comp_left, Category.assoc, i, Category.comp_id]
  rw [← j, ← Category.assoc, k]

theorem XIdentityGetCondition.impImpRight {X : Type} {v : X → Algebraic} {x : SearchProcedureImpl X}
    (h : ExplicitAbelianVarieties.XIdentityGetCondition (x.1.map v, x.2.map (·.map (Prod.map v id))) A.grpProper_3) : XIdentityGetCondition v x A :=
  abelianVarietyIff_3.2 (h.2.2.imp fun _ => And.imp_right fun k y => (k y).trans (by simp [Function.comp_def]))

theorem abelianVarietyIff_4 [NumberField K] {X : Type} {v : X → Algebraic} {l : SearchProcedureImpl X → Prop} {δ : 𝓞 K}
    (sound : ∀ x, l x → ∃ A : OverSpecGrpGaloisData K, ExplicitAbelianVarieties.AlgebraicNumbersFixedClassesPadic b (δ : K) A ∧ XIdentityGetCondition v x (abelianVariety A))
    (complete : ∀ A : OverSpecGrpGaloisData K, ExplicitAbelianVarieties.AlgebraicNumbersFixedClassesPadic b (δ : K) A → ∃ x, l x ∧ XIdentityGetCondition v x (abelianVariety A)) :
    (∀ x, l x → ∃ A : AbelianVariety K, XIdentityGetCondition v x A) ∧
      ∀ A : AbelianVariety K, A.AlgebraicNumbersFixedClassesPadic b δ ↔ ∃ x, l x ∧ XIdentityGetCondition v x A := by
  refine ⟨fun x hx => (sound x hx).elim fun A k => ⟨_, k.2⟩, fun A => ⟨fun k => complete _ (abelianVarietyIff.1 k), ?_⟩⟩
  rintro ⟨x, hx, p⟩
  obtain ⟨B, k, q⟩ := sound x hx
  obtain ⟨f⟩ := toGrpInProof (isomorphicGrpProper q p)
  replace k := (abelianVarietyIff (A := abelianVariety B)).2 k
  exact ⟨overForgetEq f ▸ k.1, fun w hw => monObjPowComp f (k.2 w hw)⟩

theorem abelianVarietyFactsAndExamples : AbelianVarietyFactsAndExamples := by
  obtain ⟨h₁, -, h₂⟩ := ComputableAbelianBounds.abelianVarietyFactsAndExamples
  refine ⟨fun K _ => ⟨⟨⟨_, (integralBasis K).reindex (Fintype.equivFin _), fun i k j =>
    ((RingOfIntegers.basis K).reindex (Fintype.equivFin _)).repr ((RingOfIntegers.basis K).reindex (Fintype.equivFin _) i *
      (RingOfIntegers.basis K).reindex (Fintype.equivFin _) j) k, fun i j => ?_⟩, (h₁ K).1.2⟩, fun A => ?_⟩,
    fun g => ⟨(h₂ g).1, ?_, ?_, fun n n₀ => ?_⟩⟩
  · have := congrArg (algebraMap _ K) (((RingOfIntegers.basis K).reindex (Fintype.equivFin _)).sum_repr
      ((RingOfIntegers.basis K).reindex (Fintype.equivFin _) i * (RingOfIntegers.basis K).reindex (Fintype.equivFin _) j))
    simpa only [map_sum, map_zsmul, map_mul, Basis.reindex_apply, integralBasis_apply] using this.symm
  · obtain ⟨a, b, c, -⟩ := (h₁ K).2 (ComputableAbelianBounds.abelianVariety A.grpProper_3)
    exact ⟨a, b, c, fun B => ⟨fun m o Z h h' => toGrpInProof (isomorphicGrpProper h h'),
      fun b δ f k => ⟨overForgetEq f ▸ k.1, fun w hw => monObjPowComp f (k.2 w hw)⟩⟩⟩
  · obtain ⟨K, _, A, h⟩ := (h₂ g).2.1
    exact ⟨K, ‹_›, abelianVariety A.grpProper_3, h⟩
  · obtain ⟨K, _, A, w, d, h⟩ := ringEquivToRingHom _ g.succ_ne_zero
    exact ⟨K, ‹_›, abelianVariety A, d, w, mt abelianVarietyIff_2.1 h⟩
  · obtain ⟨K, _, A, h⟩ := (h₂ g).2.2 n n₀
    exact ⟨K, ‹_›, abelianVariety A.grpProper_3, h⟩

theorem tableOfBasis {Φ : ∀ {n}, _ → _ → ℕ → Part (Finset (ExplicitConstantsFormImpl n))} (h : ∀ (K : snocLast) [NumberField K] n
    (β : Basis (Fin n) ℚ K) T, AbelianVarietyCondition β T → ∀ δ b, δ ≠ 0 → IsIntegral ℤ (encodableEncode β δ) → ∃ out ∈ Φ T δ b,
      (∀ x ∈ out, ∃ A : OverSpecGrpGaloisData K, ExplicitAbelianVarieties.AlgebraicNumbersFixedClassesPadic b (encodableEncode β δ) A ∧ ExplicitAbelianVarieties.XIdentityGetCondition (x.subInProof_8 β) A) ∧
        ∀ A : OverSpecGrpGaloisData K, ExplicitAbelianVarieties.AlgebraicNumbersFixedClassesPadic b (encodableEncode β δ) A → ∃ x ∈ out, ExplicitAbelianVarieties.XIdentityGetCondition (x.subInProof_8 β) A) :
    GroundBasisCondition Φ := fun K n β T δ b table δ₀ => by
  have := Module.Finite.of_basis β
  have : NumberField K := {}
  have e₁ : (fun v => (β.equivFun.symm v : Algebraic)) = encodableEncode β := funext fun v => by
    rw [encodableEncode, Basis.equivFun_symm_apply]
  have e₂ : encodableEncode β (β.equivFun δ) = (δ : K) := by rw [← e₁]; simp only [LinearEquiv.symm_apply_apply]
  obtain ⟨out, mem, sound, complete⟩ := h K n β T table _ b
    (β.equivFun.map_ne_zero_iff.2 (RingOfIntegers.coe_ne_zero_iff.2 δ₀))
    (e₂ ▸ δ.isIntegral_coe.map K.val.toRingHom.toIntAlgHom)
  rw [e₂] at sound complete
  rw [e₁]
  exact ⟨out, mem, abelianVarietyIff_4 (fun x hx => (sound x hx).imp fun _ => And.imp_right .impImpRight)
    fun A k => (complete A k).imp fun _ => And.imp_right .impImpRight⟩

attribute [local irreducible] Computable AckCondition.rangeFactorialFactorial towerConstFactorial in
theorem soundGood : CMFieldPropertiesRangeSumCondition := by
  refine ⟨abelianVarietyFactsAndExamples, fun e C => ⟨fun h => ⟨fun K _ A => rangeSum_4 h K (AbelianVarietyEnumeration.abelianVariety A.grpProper_3),
    fun g d F _ _ A hg hd => (addLeAddPairingConjugate e C h g d).ringHomLeT F A.grpProper_3 hd hg, fun b n K _ d D => ?_,
    tableOfBasis (tableInt_4 e C h)⟩,
    fun he hC => ⟨computableRangeSum he hC, computableTorsionBound he hC, ?_⟩⟩⟩
  · have h := (addSubgroupInProof_18 e C h b n _ le_rfl).classes
    unfold factorialRange_3
    generalize AckCondition.rangeFactorialFactorial _ _ _ = H at h ⊢
    choose l hl hl' using fun g : Fin (b + 1) => ComputableAbelianBounds.existsCardCode
      (r := fun A B : AbelianVariety K => Nonempty (A.toGrp ≅ B.toGrp)) (fun _ _ ⟨f⟩ => ⟨f.symm⟩)
      H (p := fun A => A.dimension = g ∧ A.AlgebraicNumbersFixedClassesPadic b n.factorial) fun f hf =>
        (h g g.is_le K (fun i => (f i).grpProper_3) d D (fun i => (hf i).1) fun i => ((ComputableAbelianBounds.factorialIffDimCondition
          (A := ComputableAbelianBounds.abelianVariety (f i).grpProper_3)).1 (hf i).2).2).imp fun _ => Exists.imp fun _ k =>
            ⟨k.1, toGrpInProof k.2⟩
    refine ⟨(List.ofFn l).flatten, ?_, fun A good => (hl' ⟨_, Nat.lt_succ_of_le good.1⟩ A ⟨rfl, good⟩).imp fun B k =>
      ⟨List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨_, rfl⟩, k.1⟩, k.2⟩⟩
    rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
    exact (Finset.sum_le_card_nsmul _ _ _ fun g _ => hl g).trans_eq (by simp)
  · have E := (computableFactorialRange (computableInProof_8 he)
      (computableGt_27 he hC (computableInProof_8 he))).comp (.fst (α := ℕ) (β := ℕ))
    exact ComputableAlgebraicNumbers.affineHeightIdeal.mul (ComputableAlgebraicNumbers.affineHeightIdeal.add .fst (.const 1)) (computableGt_24 .fst (computableGt_21 .fst E .snd) .snd)

theorem goodElim {r : ℕ} (h : NumberFieldCondition_26 (¬ · ∣ r)) : GroundNumberFieldCondition_31 r := fun K _ A w hw good =>
  (AllData.isMaximalIdeal w).elim fun E => (h K A.grpProper_3 w ⟨E.p, E.e, E.above⟩
    (fun d => hw (by simpa [Dv] using (valuationIff_4 ⟨E.p, E.e, E.above⟩ r).2 d)) (abelianVarietyIff_2.1 good)).imp fun _ => and_assoc.2

theorem abelianVarietyAndCongrRight {L b} (h : AlgebraicNumbersNumberFieldCondition L b) : NumberFieldFinrankCondition_98 L b := fun α δ d o => by
  have : NumberField ℚ⟮α⟯ :=
    have := adjoin.finiteDimensional ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic α).isIntegral
    {}
  have i := δ.isIntegral_coe.map ℚ⟮α⟯.val.toRingHom.toIntAlgHom
  obtain ⟨sound, complete⟩ := h.1 α (δ : ℚ⟮α⟯) d (δ : ℚ⟮α⟯).2 (by simpa using o) i
  have code {x} {A : OverSpecGrpGaloisData ℚ⟮α⟯} (k : ExplicitAbelianVarieties.XIdentityGetCondition x A) : XIdentityGetCondition id x (abelianVariety A) := .impImpRight (by simpa using k)
  refine and_assoc.1 ⟨abelianVarietyIff_4 (fun x hx => (sound x hx).imp fun _ => And.imp_right code)
    fun A k => (complete A k).imp fun _ => And.imp_right code,
    (h.2 α (δ : ℚ⟮α⟯) d (δ : ℚ⟮α⟯).2 (by simpa using o) i).imp_of_mem fun hx hy k A p q => ?_⟩
  obtain ⟨B, -, p'⟩ := sound _ hx
  obtain ⟨B', -, q'⟩ := sound _ hy
  exact k A.grpProper_3 B' (p'.originPoints (isomorphicGrpProper p (code p'))) q' (isomorphicGrpProper q (code q'))

end AbelianVarietyEncoding
