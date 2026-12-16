import P.MixedShimuraVarieties.CutOutByForms.DimSubfield

set_option autoImplicit false
noncomputable section
namespace MixedShimura
open PureShimura SubmoduleFinAttributeCandData SiegelModularVarieties.F FinModelModelPData
open OptimalSubvarieties (PrimesPminLogPminData.mono PrimesPminLogPminData.depGt)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

instance {G : ℕ} : Countable (SiegelModularVarieties.submoduleAddSubmonoid G) := have : Countable (SiegelModularVarieties.matrixSymplecticGroup G ℤ) := inferInstanceAs (Countable (_ → _ → ℤ)); Subtype.countable
instance {n : ℕ} : Countable (memPts n) := have : Countable (FlipCondition n ℤ) := inferInstanceAs (Countable (_ → _ → ℤ)); Units.val_injective.countable
theorem matrixEqCard (a₀ : SubmoduleFrameSubalgebraEmbGraphData) (lv : F.CanonicalHeightsImpl) (traceMemSpan : BaseVarSubMembershipCondition) (l1 : LieMinpolyIdentityCondition) {g r M : ℕ} {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r} (subIsSymm : OptimalSubvarieties.ThetaGaloisOrbits.IsSymmSubCondition 𝔲) (h3 : 3 ∣ M)
    {𝓕 : Set (B.P r → ℂ)} (al : ∀ l x, SubSubmoduleCondition l x → OptimalSubvarieties.detNeAlgebraMap g 𝔲 ≤ l.1 → ClosedImpl (B.X r) 𝓕 (fixedFieldMemIcc M (submoduleSubmodule l x))) (em : ClosedImpl (B.X r) 𝓕 ∅)
    (evalEqFderiv : ∀ W (𝒞 : Set (Set (B.P r))), Subvariety (B.X r) 𝓕 W → 𝒞.Countable → (∀ Z ∈ 𝒞, ClosedImpl (B.X r) 𝓕 Z) → W ⊆ ⋃₀ 𝒞 → ∃ Z ∈ 𝒞, W ⊆ Z)
    {l : B.L r} {x p : B.P r} {W : Set (B.P r)} (n1 : SubSubmoduleCondition l x) (n2Impl : OptimalSubvarieties.detNeAlgebraMap g 𝔲 ≤ l.1) (hp : p ∈ B.X r) (s0 : Subvariety (B.X r) 𝓕 W)
    (pW : p ∈ W) (w1Impl : W ⊆ fixedFieldMemIcc M (submoduleSubmodule l x)) (w2Impl : W ⊆ aevalIdentity_2 M 𝔲 p) : ∃ b ∈ submoduleSubmodule l x, b ∈ fixedFieldMemIcc M {p} ∧ minpolyIdentity (lieInProof_2 𝔲 b) b = minpolyIdentity (lieInProof_2 𝔲 p) p ∧
      SubSubmoduleCondition (l ⊓ lieInProof_2 𝔲 b) b ∧ W ⊆ fixedFieldMemIcc M (submoduleSubmodule (l ⊓ lieInProof_2 𝔲 b) b) := by
  have L := (l1 g r B).2
  have ad := fun x hx => ((l1 g r B).1 𝔲 subIsSymm x hx).1
  have lx := (L l x).2 n1
  have nm := fun b hb => ((L _ b).1 (ad b hb)).1
  have mm := fun γ u δ v => submoduleSubmoduleIdentity_2 (γ := γ) (δ := δ) traceMemSpan l1 subIsSymm (OptimalSubvarieties.baseVarInProof_2 (M := M) a₀.l u) (subMembershipLePow lv _ h3 v) hp
  have iteratedPreimage : ∀ γ ∈ OptimalSubvarieties.subgroupInProof_5 g r M, ∀ δ ∈ B.D.subMembership M, ∀ b ∈ submoduleSubmodule l x ∩ valuationStrictBound γ δ '' submoduleSubmodule (lieInProof_2 𝔲 p) p,
      SubSubmoduleCondition l b ∧ IntegralIdentityLogCondition (lieInProof_2 𝔲 (valuationStrictBound γ δ p)) b ∧ submoduleSubmodule l x ∩ valuationStrictBound γ δ '' submoduleSubmodule (lieInProof_2 𝔲 p) p = submoduleSubmodule l b ∩ submoduleSubmodule (lieInProof_2 𝔲 (valuationStrictBound γ δ p)) b ∧
        minpolyIdentity (lieInProof_2 𝔲 (valuationStrictBound γ δ p)) b = minpolyIdentity (lieInProof_2 𝔲 p) p := by
    intro γ u δ v b hb
    obtain ⟨t1, t2, t3Impl⟩ := mm γ u δ v
    rw [t2] at hb ⊢
    obtain ⟨k1Impl, k2Impl⟩ := (L _ _).1 (ad _ t1)
    obtain ⟨b1Impl, b2Impl, -⟩ := lx.2.2.1 b hb.1
    obtain ⟨-, c2, c3Impl, -⟩ := ((L _ _).2 k1Impl).2.2.1 b hb.2
    exact ⟨b1Impl, (k2Impl b).1 hb.2, by rw [b2Impl, c2], c3Impl.trans t3Impl⟩
  obtain ⟨_, ⟨⟨γ, δ⟩, ⟨u, v⟩, rfl⟩, hZImpl⟩ := evalEqFderiv _
    ((fun q : SiegelModularVarieties.submoduleAddSubmonoid (g + r) × memPts B.D.n => fixedFieldMemIcc M (submoduleSubmodule l x ∩ valuationStrictBound q.1 q.2 '' submoduleSubmodule (lieInProof_2 𝔲 p) p)) ''
      {q | q.1 ∈ OptimalSubvarieties.subgroupInProof_5 g r M ∧ q.2 ∈ B.D.subMembership M}) s0 ((Set.to_countable _).image _) (by
      rintro _ ⟨⟨γ, δ⟩, ⟨u, v⟩, rfl⟩
      rcases (submoduleSubmodule l x ∩ valuationStrictBound γ δ '' submoduleSubmodule (lieInProof_2 𝔲 p) p).eq_empty_or_nonempty with e0 | ⟨b, hb⟩
      · have : fixedFieldMemIcc M (submoduleSubmodule l x ∩ valuationStrictBound γ δ '' submoduleSubmodule (lieInProof_2 𝔲 p) p) = ∅ := by
          rw [e0]; exact Set.eq_empty_of_forall_notMem fun _ ⟨_, _, _, _, _, z, _⟩ => z
        show ClosedImpl _ _ (fixedFieldMemIcc M (submoduleSubmodule l x ∩ valuationStrictBound γ δ '' submoduleSubmodule (lieInProof_2 𝔲 p) p))
        rw [this]; exact em
      · obtain ⟨b1Impl, b2Impl, b3Impl, -⟩ := iteratedPreimage γ u δ v b hb
        obtain ⟨b4Impl, pointSubmoduleLePow, -⟩ := ((L l b).2 b1Impl).2.2.2 _ ((L _ b).1 b2Impl).1
        have := al _ b b4Impl (le_inf n2Impl le_sup_right)
        rwa [pointSubmoduleLePow, ← b3Impl] at this) (by
      intro w hw
      obtain ⟨γ₁, a1, δ₁, a2, b₁, a3, e1⟩ := w1Impl hw
      obtain ⟨γ₂, a4Impl, δ₂, ackBound_2, b₂, ackBound_3, e2⟩ := w2Impl hw
      refine ⟨_, ⟨(γ₁⁻¹ * γ₂, δ₁⁻¹ * δ₂), ⟨mul_mem (inv_mem a1) a4Impl, mul_mem (inv_mem a2) ackBound_2⟩, rfl⟩, γ₁, a1, δ₁, a2, b₁, ⟨a3, b₂, ackBound_3, ?_⟩, e1⟩
      have i1Impl := OptimalSubvarieties.baseVarInProof_2 a₀.l a1
      rw [mulIdentity_18 a₀ (OptimalSubvarieties.baseVarInProof_2 a₀.l a4Impl) (OptimalSubvarieties.baseVarInProof_3 a₀.l i1Impl) _ _ (((L _ p).2 (nm p hp)).2.1 ackBound_3),
        show valuationStrictBound γ₂ δ₂ b₂ = valuationStrictBound γ₁ δ₁ b₁ from e2.symm.trans e1, subringEqNorm a₀ i1Impl _ (lx.2.1 a3)])
  obtain ⟨b, hb, rangeLeStar, -⟩ := xMembership_5 a₀ (fun _ z => lx.2.1 z.1) (hZImpl pW)
  obtain ⟨γ', u', δ', v', p₀, epImpl, evalIdentity⟩ := id rangeLeStar
  rw [show p₀ = p from epImpl] at evalIdentity
  obtain ⟨b1Impl, b2Impl, b3Impl, b4Impl⟩ := iteratedPreimage γ u δ v b hb
  have mvPolynomialBound_3 := lx.2.1 hb.1
  have pointSubmoduleLePow : minpolyIdentity (lieInProof_2 𝔲 b) b = minpolyIdentity (lieInProof_2 𝔲 p) p := by rw [evalIdentity]; exact (mm γ' u' δ' v').2.2
  have phiInProof := (((L _ b).2 ((L _ b).1 b2Impl).1).2.2.2 _ (nm b mvPolynomialBound_3)).2.2.2.2 (by rw [inf_eq_right.2 (lieLeL a₀ b2Impl le_sup_right)]; omega)
  obtain ⟨phiInProof_2, aclInProof, -⟩ := ((L l b).2 b1Impl).2.2.2 _ (nm b mvPolynomialBound_3)
  exact ⟨b, hb.1, rangeLeStar, pointSubmoduleLePow, phiInProof_2, hZImpl.trans (lieSubset (by rw [aclInProof]; exact b3Impl.le.trans (Set.inter_subset_inter_right _ phiInProof)))⟩

theorem monoDepGt_6 (a₀ : SubmoduleFrameSubalgebraEmbGraphData) (lv : F.CanonicalHeightsImpl) : ClsConditionCondition := by
  intro traceMemSpan l1 aevalEqZero al finsuppStrictBound ge sl S g
  refine PrimesPminLogPminData.mono (PrimesPminLogPminData.depGt (PrimesPminLogPminData.depGt (al g) (finsuppStrictBound g)) (PrimesPminLogPminData.depGt (ge g) (sl S g))) ?_
  rintro M M0 ⟨⟨al, finsuppStrictBound⟩, ge, sl⟩ h3 f a V cVImpl sV
  have bs := fun D => ((S.C D).base M M0 h3).1
  replace al := fun b : toLexInProof g M => al b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _)
  have L := (l1 g a.r a.B).2
  have ad := fun (b : toLexInProof g M) x hx => ((l1 g b.r b.B).1 b.𝔲 b.𝒟.symm x hx).1
  have hAevalIdentityEqMinpolyIdentity : ∀ (b : toLexInProof g M), ∀ x ∈ b.B.X b.r, (f b).aevalIdentity_2.sd x + Module.finrank ℚ b.𝔲 = minpolyIdentity (lieInProof_2 b.𝔲 x) x := fun b x hx =>
    (al b _ x (((l1 g b.r b.B).2 _ x).1 (ad b x hx)).1 le_sup_right).2
  obtain ⟨𝒰, u1, primrecGtUnpair⟩ := ge a.r a.𝔲 a.𝒟 h3 a.B _ _ _ (bs _) V sV
  have := (u1.inter_of_left {l | ∃ x, SubSubmoduleCondition l x ∧ OptimalSubvarieties.detNeAlgebraMap g a.𝔲 ≤ l.1}).to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ↥(𝒰 ∩ {l | ∃ x, SubSubmoduleCondition l x ∧ OptimalSubvarieties.detNeAlgebraMap g a.𝔲 ≤ l.1})
  choose x₀ n₀ u₀ using fun i => (e.symm i).2.2
  choose 𝔮 lieInProof_139 subInProof_23 ptrInProof t E' e' h s1 s2 R s3Impl s4Impl using fun i => sl h3 f a _ _ (n₀ i) (u₀ i)
  refine ⟨_, _, R, fun p pV z0 => ?_⟩
  have no := noeth a₀.G (f a).aevalIdentity_2
  have VX : V ⊆ a.B.X a.r := by obtain ⟨T, -, rfl⟩ := cVImpl; exact fun _ h => h.1
  have hp := VX pV
  have s0 := closedConditionProdIdentity (S := (f a).aevalIdentity_2) (K := AlgebraicNumbersImpl) a₀.G hp
  obtain ⟨W, w1Impl, w2Impl, submoduleExpSym⟩ := existsSSupMemDim a₀.G.f.submoduleMatrix_13 no (submoduleInProof_61 M a.𝔲) s0 (OptimalSubvarieties.detLogIdentity cVImpl pV)
  obtain ⟨l, m1, x, n1, n2Impl, toNNRealSubmodule⟩ := primrecGtUnpair W w2Impl
  obtain ⟨i, hi⟩ := e.symm.surjective ⟨l, m1, x, n1, n2Impl⟩
  have hl : (e.symm i).1 = l := by rw [hi]
  have s1 := s1 i; have s2 := s2 i; have s3Impl := s3Impl i; have s4Impl := s4Impl i
  rw [hl] at s1 s2 s3Impl s4Impl
  have lx := (L l x).2 n1
  obtain ⟨b, hb, -, pointSubmoduleLePow, phiInProof_2, aclInProof⟩ := matrixEqCard a₀ lv traceMemSpan l1 a.𝒟.symm h3 (fun l x u v => (al a l x u v).1.1) no.empty
    (finsuppStrictBound a.r a.𝔲 a.𝒟 h3 a.B _ _ _ (bs _)).2 n1 n2Impl hp s0 (OptimalSubvarieties.aMemDetLog _ _ hp) (w1Impl.trans toNNRealSubmodule.1.2)
    (OptimalSubvarieties.detLogIdentity (closedAlgebraicNumbers_2 (S := (f a).aevalIdentity_2) a₀.G hp) ((f a).spec.least p hp).1.2)
  have b1Impl := (lx.2.2.1 b hb).1
  have ul : OptimalSubvarieties.detNeAlgebraMap g a.𝔲 ≤ (l ⊓ lieInProof_2 a.𝔲 b).1 := le_inf n2Impl le_sup_right
  have d1 := dimBound_11 (X := a.B.X a.r) (𝓕 := isHomogeneousIdentity (a.θ S)) (subMembershipSubalgebra := submoduleInProof_61 M a.𝔲) ⟨_, b, phiInProof_2, ul, rfl⟩ aclInProof
  have d2 := dimIdentity_4 a₀.G.f.submoduleMatrix_13 no toNNRealSubmodule
  obtain ⟨q1Impl, q2Impl, p', q3Impl⟩ := s2 b b1Impl
  have pXImpl : p' ∈ (a.B.up (h i)).X a.r := ⟨q3Impl.2.1.1, q3Impl.2.2.2.1.1⟩
  have rel : ∀ w ∈ W, (R i).R w p' := fun w hw => by
    obtain ⟨z, z1Impl, z2Impl, -⟩ := xMembership_5 a₀ lx.2.1 (toNNRealSubmodule.1.2 hw)
    exact (s4Impl w (VX (w2Impl.2.1 hw)) p' pXImpl).2 ⟨z, z2Impl, p', xMembership rfl, q3Impl.move l1 ((lx.2.2.1 b hb).2.1.ge z1Impl)⟩
  obtain ⟨w, y1Impl, y2⟩ := valueEqZero_559 a₀.G a₀.k (f a).aevalIdentity_2 hp
  have hRLeY := OptimalSubvarieties.unfoldAlgebraicIndependentLe a₀.k.hRK ((f a).model.ne _ y1Impl.1) ((f ⟨_, _, ptrInProof i, a.B.up (h i)⟩).model.ne _ pXImpl) ((R i).mem _ _ (rel w (w1Impl y1Impl))).2.2.1
  have maxInProof : (f a).aevalIdentity_2.zilberPinkConjectureEqToL ((f a).aevalIdentity_2.prodIdentity_3 AlgebraicNumbersImpl p) = (f a).aevalIdentity_2.aevalLeMul p := prodIdentityIdentity a₀.G a₀.k hp
  have ofRealInv : (f a).aevalIdentity_2.zilberPinkConjectureEqToL ((f a).aevalIdentity_2.prodIdentity_3 AlgebraicNumbersImpl p) ≤ (f a).aevalIdentity_2.zilberPinkConjectureEqToL W := mono a₀.G w1Impl
  refine ⟨i, p', W, w2Impl.1, w1Impl (OptimalSubvarieties.aMemDetLog _ _ hp), w2Impl.2.1, rel, Nat.le_zero.1 (hRLeY.trans y2.le), lt_of_lt_of_le z0 (maxInProof.ge.trans ofRealInv), ?_⟩
  have hAddEqCastAdd := (aevalEqZero g a.r a.B _ _ (h i) l _ _ a.𝔲 _ _ b p' s1 n2Impl q1Impl q3Impl).1
  have hMulEqCastMul := hAevalIdentityEqMinpolyIdentity ⟨_, _, ptrInProof i, a.B.up (h i)⟩ p' pXImpl
  have hPowEqPowMul_4 := hAevalIdentityEqMinpolyIdentity a p hp
  have hAevalIdentityEqMinpolyIdentity_2 : (f a).aevalIdentity_2.zilberPinkConjectureEqToL (fixedFieldMemIcc M (submoduleSubmodule l x)) + Module.finrank ℚ a.𝔲 = minpolyIdentity l x := (al a l x n1 n2Impl).2
  have hAevalIdentityEqMinpolyIdentity_3 : (f a).aevalIdentity_2.zilberPinkConjectureEqToL (fixedFieldMemIcc M (submoduleSubmodule (l ⊓ lieInProof_2 a.𝔲 b) b)) + Module.finrank ℚ a.𝔲 = minpolyIdentity (l ⊓ lieInProof_2 a.𝔲 b) b := (al a _ b phiInProof_2 ul).2
  have hCountable := (s2 x n1).2.1
  have hPowEqLeSelfPow_38 : ((f a).aevalIdentity_2.zilberPinkConjectureEqToL (fixedFieldMemIcc M (submoduleSubmodule l x)) : ℤ) - (f a).aevalIdentity_2.zilberPinkConjectureEqToL W ≤
      (f a).aevalIdentity_2.zilberPinkConjectureEqToL (fixedFieldMemIcc M (submoduleSubmodule (l ⊓ lieInProof_2 a.𝔲 b) b)) - (f a).aevalIdentity_2.zilberPinkConjectureEqToL ((f a).aevalIdentity_2.prodIdentity_3 AlgebraicNumbersImpl p) := (d2.ge.trans submoduleExpSym).trans d1
  exact (by omega : ∀ s' la t s w z z' o u u₁ m m' m₀ m₁ k k' : ℕ, o = t → m₁ + k = k' + u₁ → s' + u₁ = m₁ → s + u = m' → z + u = m →
    z' + u = k → m = m₀ → (z : ℤ) - w ≤ z' - o → la + u = m₀ → k' = m' → s' + la + t ≤ s + w) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ maxInProof hAddEqCastAdd hMulEqCastMul hPowEqPowMul_4 hAevalIdentityEqMinpolyIdentity_2 hAevalIdentityEqMinpolyIdentity_3 hCountable hPowEqLeSelfPow_38 s3Impl pointSubmoduleLePow
end MixedShimura
