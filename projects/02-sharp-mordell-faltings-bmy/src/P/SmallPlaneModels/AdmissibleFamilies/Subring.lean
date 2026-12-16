module
public import P.SmallPlaneModels.AdmissibleFamilies.AdmissibleSizeLe
public import P.SmallPlaneModels.AdmissibleFamilies.FieldIdentity
public import P.SmallPlaneModels.AdmissibleFamilies.ValueIdentity

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

namespace SizeLeSizeAdmissibleAdmissibleData

variable {s : BasisBranchData} {d : ℕ} {Ω : Type} (V : SizeLeSizeAdmissibleAdmissibleData s d Ω)

abbrev subringInProof_187 (c : s.σ.Γ) : Subring (∀ o, (V.X o).K) :=
  subringInProof_64 (fun o => (V.X o).F) V.J (fun o => (V.C o).toAffinePoint_4 c) fun o => (V.C o).toAffinePoint_5 c

theorem mapRingHomIdentity_12 (c : s.σ.Γ) (o : Ω) : ∃ G, (V.X o).AlgebraMapMapRingHomCondition (V.e o) (V.normLePow c) G :=
  ⟨_, (V.C o).rangeInProof c⟩

theorem admissibleInProof (o : Ω) : (V.X o).SpanEqSubmoduleSpanReductionData (V.J o) (V.e o) :=
  (V.admissible o).toSpanEqSubmoduleSpanReductionData

theorem evalIdentity_32 (c : s.σ.Γ) : ∃ G : V.SubringCarrier[X][Y], G.Monic ∧
    ∀ o, (V.C o).G c = G.map (mapRingHom (subringInProof_31.valueImpl o)) := by
  obtain ⟨G, hm, -, hG⟩ := existsSubringMonic s.σ.two_le V.admissibleInProof (V.mapRingHomIdentity_12 c)
  exact ⟨G, hm, fun o => ((V.C o).rangeInProof c).fieldIdentity_2.isomorphicImpl (hG o).fieldIdentity_2⟩

theorem subringBound_23 (c c' : s.σ.Γ) : V.subringInProof_187 c ≤ V.subringInProof_187 c' := by
  obtain ⟨hx, hy⟩ := laGt s.σ.two_le V.admissibleInProof (V.mapRingHomIdentity_12 c') (V.normLePow c)
  exact subringInProof_64.subringBound_4 hx hy

theorem aevalMemAdjoin {x y w : ∀ o, (V.X o).K} (hw : w ∈ subringInProof_64 (fun o => (V.X o).F) V.J x y)
    (Q : V.SubringCarrier[X]) :
    (fun o => aeval (w o) (Q.map (subringInProof_31.valueImpl o))) ∈ subringInProof_64 (fun o => (V.X o).F) V.J x y := by
  convert subringInProof_64.subringMembership_22 hw hw (Polynomial.C Q) using 1
  funext o
  rw [subringEqAevalAeval, Polynomial.map_C, aevalAeval_C]
  rfl

theorem toRingHomIdentity : ∃ Q : V.SubringCarrier[X], Q.natDegree ≤ s.β.d ∧ ∀ o, Q.map (subringInProof_31.valueImpl o) = (V.C o).π :=
  subringInProof_31.aevalEqPolynomial_3 _ _ (fun o => (V.C o).monic.2) V.aevalMemValuationSubring

theorem subringMembership_36 (c : s.σ.Γ) : (fun o => (V.C o).existsIsRelPrimePderiv c) ∈ V.subringInProof_187 c := by
  obtain ⟨G, -, hG⟩ := V.evalIdentity_32 c
  convert subringInProof_64.evalBoundInProof_2 (F := fun o => (V.X o).F) (H := V.J) (x := fun o => (V.C o).toAffinePoint_4 c)
    (y := fun o => (V.C o).toAffinePoint_5 c) (derivative G) using 1
  funext o
  rw [subringEqAevalAeval, PairHeightOneSpectrumRangeLaData.existsIsRelPrimePderiv, hG o, derivative_map]

theorem subringMembership_78 (η : s.ArithmeticCarrierCarrier) : (fun o => (V.C o).functionFieldInProof_4 η) ∈ V.subringInProof_187 s.σ.chartSize := by
  rcases η with c | v
  · exact (laGt s.σ.two_le V.admissibleInProof (V.mapRingHomIdentity_12 s.σ.chartSize) (V.normLePow c)).1
  · obtain ⟨Q, -, hQ⟩ := V.toRingHomIdentity
    have hπ := V.aevalMemAdjoin (subringInProof_64.xMemSubring (F := fun o => (V.X o).F) (H := V.J)
      (x := fun o => (V.C o).toAffinePoint_4 s.σ.chartSize) (y := fun o => (V.C o).toAffinePoint_5 s.σ.chartSize)) Q
    have ha : ∀ i, (fun o => algebraMap (V.X o).F (V.X o).K ((V.C o).a i)) ∈ V.subringInProof_187 s.σ.chartSize :=
      fun i => subringInProof_64.algebraMapMembership (⟨_, V.isRightMembership i⟩ : V.SubringCarrier)
    convert subringInProof_64.presheafMemLocalRing (sub_mem hπ (ha v.1.2.1)) (sub_mem (ha v.1.2.2) (ha v.1.2.1)) using 1
    funext o
    simp [PairHeightOneSpectrumRangeLaData.functionFieldInProof_4, hQ]

theorem subringMembership_86 (η : s.ArithmeticCarrierCarrier) : (fun o => (V.C o).inlInr_31 η) ∈ V.subringInProof_187 s.σ.chartSize := by
  rcases η with c | v
  · exact pow_mem (V.subringBound_23 c _ (V.subringMembership_36 c)) _
  · let r : arithmeticAbelianHeights_3 (Fin s.β.r) → V.SubringCarrier := fun q => ⟨fun o => RootParFinrankBoundJacData.arithmeticInProof_24 (V.C o).a q, by
      have ha := V.isRightMembership
      convert mul_mem (sub_mem (ha q.1) (ha q.2.1)) (subringInProof_31.detDistinct (sub_mem (ha q.2.2.1) (ha q.2.2.2)))
        using 1
      funext o
      simp [RootParFinrankBoundJacData.arithmeticInProof_24, div_eq_mul_inv]⟩
    convert V.aevalMemAdjoin (V.subringMembership_78 (.inr v)) (arithmeticInProof_43 r v) using 1
    funext o
    rw [← polynomialMapProdGt]
    rfl

theorem fieldIdentityMemSubring (η : s.ArithmeticCarrierCarrier) {k : ℕ} {f : ∀ o, (V.X o).K}
    (hf : MemBijectiveKerBoundedLaData V.X V.J V.e (V.normLePow s.σ.chartSize) k f) :
    (fun o => ((V.C o).fieldIdentity η).triv k (f o)) ∈ V.subringInProof_187 s.σ.chartSize := by
  obtain ⟨G, -, hG⟩ := V.evalIdentity_32 s.σ.chartSize
  have hr := subringInProof_64.oneMemZeroMemMem (G := G) (fun o => by
    rw [← hG o]; exact ((V.C o).rangeInProof _).fieldIdentity_2) (fun o => derivationRatFunc (V.X o).F (V.X o).x) (V.subringMembership_78 η)
  have := mul_mem (mul_mem hf.bounded (pow_mem (V.subringMembership_86 η) k)) (pow_mem (subringInProof_64.detDistinct hr) k)
  convert this using 1
  funext o
  obtain ⟨h1, h2⟩ := (V.C o).functionFieldDistinct η
  have h0 := ((V.C o).rangeInProof s.σ.chartSize).lamNeZero.2.2
  have hq := right_ne_zero_of_mul_eq_one h2
  have ht := eq_inv_of_mul_eq_one_left h2
  simp only [Frame.trivEqPow, PairHeightOneSpectrumRangeLaData.fieldIdentity, Pi.mul_apply, Pi.pow_apply]
  rw [ht]
  field_simp
  ring

theorem matrixCardMemSubring (hT : LogConditionLeafData) (η : s.ArithmeticCarrierCarrier) {k m : ℕ} {b : Fin m → ∀ o, (V.X o).K}
    (hb : ∀ a, MemBijectiveKerBoundedLaData V.X V.J V.e (V.normLePow s.σ.chartSize) k (b a)) (γ : Fin m → ℕ) (i : ℕ) :
    (fun o => ((((V.C o).matrixCard hT).frame η).aevalIdentityTrace
      (∏ a, (((V.C o).matrixCard hT).frame η).triv k (b a o) ^ γ a)).coeff i) ∈
        subringInProof_31 (fun o => (V.X o).F) V.J := by
  rcases isEmpty_or_nonempty Ω with mvPowerSeriesPderiv | ⟨⟨finiteIndexInProof_14⟩⟩
  · convert zero_mem (subringInProof_31 (fun o => (V.X o).F) V.J)
  have hu : (fun o => ∏ a, ((V.C o).fieldIdentity η).triv k (b a o) ^ γ a) ∈ V.subringInProof_187 (s.opensInProof_2 η) := by
    refine V.subringBound_23 s.σ.chartSize _ ?_
    convert prod_mem fun a (_ : a ∈ Finset.univ) => pow_mem (V.fieldIdentityMemSubring η (hb a)) (γ a) using 1
    funext o
    simp [Finset.prod_apply]
  have hreg : ∀ o, ((V.C o).fieldIdentity η).RelIndexCondition (∏ a, ((V.C o).fieldIdentity η).triv k (b a o) ^ γ a) := fun o =>
    IsIntegral.prod _ fun a _ => (((V.C o).matrixCardBijectiveKer hT k).isBounded η (b a o) ((hb a).mem o)).1.pow _
  obtain ⟨G, monicInProof_33, hG⟩ := V.evalIdentity_32 (s.opensInProof_2 η)
  have hdegImpl : G.natDegree = s.σ.irredInProof := by
    rw [← monicInProof_33.natDegree_map (mapRingHom (subringInProof_31.valueImpl finiteIndexInProof_14)), ← hG finiteIndexInProof_14,
      ((V.C finiteIndexInProof_14).rangeInProof _).natDegreeEqDegree s.σ.two_le]
    rfl
  have logMax_19 : CoeffNatDegreeCondition s.σ.irredInProof G := ⟨by rw [← hdegImpl]; exact monicInProof_33.coeff_natDegree, hdegImpl.le⟩
  have hn : 0 < s.σ.irredInProof := by
    have := s.σ.two_le
    unfold DepTauCardDepData.irredInProof
    omega
  have hxy : ∀ o, TranscendentalTranscendentalMonic ((V.C o).toAffinePoint_4 (s.opensInProof_2 η)) ((V.C o).toAffinePoint_5 (s.opensInProof_2 η))
      (G.map (mapRingHom (subringInProof_31.valueImpl o))) := fun o => by
    rw [← hG o]
    exact ((V.C o).rangeInProof _).fieldIdentity_2
  rcases η with c | v
  · let L : SubgroupZModOnePointZModPairAddData Empty V.SubringCarrier := ⟨G, Polynomial.X, 0, 1, 1, 1, Empty.elim, Empty.elim⟩
    exact coeffMemSubring (L := L) hn one_pos ⟨logMax_19, ⟨coeff_X_one, natDegree_X_le⟩, mul_one 1⟩
      hxy (fun o => by simp [L, SubgroupZModOnePointZModPairAddData.toFunAdditive, SubgroupZModOnePointZModPairAddData.coordImpl, SubgroupZModOnePointZModPairAddData.toAffinePoint_8, PairHeightOneSpectrumRangeLaData.fieldIdentity,
        PairHeightOneSpectrumRangeLaData.functionFieldInProof_4, BasisBranchData.opensInProof_2]) hu hreg i
  · obtain ⟨Q, hNatDegreeLeN_2, hQ⟩ := V.toRingHomIdentity
    have ha := V.isRightMembership
    have hNeInProof : ∀ o, (V.C o).a v.1.2.2 - (V.C o).a v.1.2.1 ≠ 0 := fun o =>
      sub_ne_zero.2 ((V.C o).injective.ne (Ne.symm v.2.1))
    let L : SubgroupZModOnePointZModPairAddData Empty V.SubringCarrier := ⟨G, Q, ⟨_, ha v.1.2.1⟩, ⟨_, sub_mem (ha v.1.2.2) (ha v.1.2.1)⟩,
      ⟨_, subringInProof_31.detDistinct (sub_mem (ha v.1.2.2) (ha v.1.2.1))⟩, 1, Empty.elim, Empty.elim⟩
    have hLogLeJ : CoeffNatDegreeCondition s.β.d Q := ⟨Subtype.ext <| funext fun o => by
      simpa [coeff_map, (V.C o).monic.1] using congrArg (fun P => P.coeff s.β.d) (hQ o), hNatDegreeLeN_2⟩
    have hunit : L.ρ * L.numInProof = 1 := Subtype.ext <| funext fun o => by
      simp [L, hNeInProof o]
    exact coeffMemSubring (L := L) hn s.β.d_pos ⟨logMax_19, hLogLeJ, hunit⟩
      hxy (fun o => by simp [L, SubgroupZModOnePointZModPairAddData.toFunAdditive, SubgroupZModOnePointZModPairAddData.coordImpl, SubgroupZModOnePointZModPairAddData.toAffinePoint_8, PairHeightOneSpectrumRangeLaData.fieldIdentity,
        PairHeightOneSpectrumRangeLaData.functionFieldInProof_4, BasisBranchData.opensInProof_2, hQ, div_eq_inv_mul]) hu hreg i

end SizeLeSizeAdmissibleAdmissibleData

end Arithmetic.CurveReduction
