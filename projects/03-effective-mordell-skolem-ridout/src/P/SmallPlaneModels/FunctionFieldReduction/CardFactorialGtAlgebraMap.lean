module
public import P.SmallPlaneModels.FunctionFieldReduction.GenusIdentity
public import P.SmallPlaneModels.FunctionFieldReduction.SubmoduleIdentity
public import P.SmallPlaneModels.FunctionFieldReduction.ExistsSubringMapRingHom
public import P.SmallPlaneModels.FunctionFieldReduction.Irreducible2
public import P.SmallPlaneModels.FunctionFieldReduction.Irreducible
public import P.SmallPlaneModels.ChartEquations.ExistsAlgebraMap
public import P.SmallPlaneModels.FunctionFieldReduction.IsAlgClosedIsLocalRing
public import P.SmallPlaneModels.FunctionFieldReduction.ExistsAlgebraMap

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction

open AlgebraicFunctionFields.V FunctionFieldDifferentials IntermediateField Module Polynomial
open scoped Polynomial.Bivariate
open NumberField IsDedekindDomain

section
variable {k L : Type} [Field k] [Field L] [Algebra k L] [IsAlgClosed k] [submoduleInProof_4 k L] [CharZero k]

omit [IsAlgClosed k] [submoduleInProof_4 k L] [CharZero k] in
private theorem TranscendentalTranscendentalMonic.submoduleEqTop_9 {x y : L} {G : k[X][Y]} (h : TranscendentalTranscendentalMonic x y G) :
    Submodule.span k⟮x⟯ (Set.range fun j : Fin (finrank k⟮x⟯ L) => y ^ (j : ℕ)) = ⊤ := by
  obtain ⟨pb, hgen, hdim⟩ := h.genEqDim
  have e : pb.dim = finrank k⟮x⟯ L := hdim.trans h.natDegree_eq
  have hs := pb.basis.span_eq
  rw [PowerBasis.coe_basis, hgen] at hs
  rw [← hs]
  congr 1
  ext f
  simp only [Set.mem_range]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨Fin.cast e.symm j, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨Fin.cast e j, rfl⟩

theorem TranscendentalTranscendentalMonic.valuationSubringEqFinrank {x y : L} {G : k[X][Y]} (h : TranscendentalTranscendentalMonic x y G) :
    ∃ T : Finset k, ∀ V : ValuationSubring k, (∀ a ∈ T, a ∈ V) →
      ∃ (cardFactorial FrameCondition : Type) (_ : Field cardFactorial) (_ : Field FrameCondition) (_ : Algebra cardFactorial FrameCondition) (_ : IsAlgClosed cardFactorial) (_ : submoduleInProof_4 cardFactorial FrameCondition)
        (R : NumberFieldFinrankCondition k L cardFactorial FrameCondition), R.valuationSubringInProof_11 = V ∧
        (R.OrthonormalCondition x fun j : Fin (finrank k⟮x⟯ L) => y ^ (j : ℕ)) ∧ R.DependentCondition x ∧
        adjoin cardFactorial {R.existsPresheafStalk x, R.existsPresheafStalk y} = ⊤ ∧ genusImpl k L = genusImpl cardFactorial FrameCondition := by
  classical
  have hn0Impl : 0 < G.natDegree := h.natDegreePos
  have hnk : (G.natDegree : k) ≠ 0 := Nat.cast_ne_zero.2 hn0Impl.ne'
  have hxs : CoeffSubfieldCondition k x :=
    finrankPosOfNeZero h.transcendental h.intermediateFieldEqTop (by rw [← h.natDegree_eq]; exact hnk)
  have hspanImpl := h.submoduleEqTop_9
  obtain ⟨T₁, hT₁⟩ := existsSubringMapRingHom h.monic h.irreducible
  obtain ⟨T₂, hT₂⟩ := NumberFieldFinrankCondition.genusIdentity_3 hxs hspanImpl
  let T₀ : Finset k := G.support.biUnion fun j => (G.coeff j).support.image (G.coeff j).coeff
  refine ⟨T₀ ∪ T₁ ∪ T₂ ∪ {(G.natDegree : k)⁻¹}, fun V hV => ?_⟩
  have hc : ∀ j i, (G.coeff j).coeff i ∈ V := by
    intro j i
    by_cases hj : j ∈ G.support
    · by_cases hi : i ∈ (G.coeff j).support
      · exact hV _ (by simp only [Finset.mem_union]; exact Or.inl (Or.inl (Or.inl
          (Finset.mem_biUnion.2 ⟨j, hj, Finset.mem_image_of_mem _ hi⟩))))
      · rw [Polynomial.notMem_support_iff.1 hi]
        exact V.zero_mem
    · rw [Polynomial.notMem_support_iff.1 hj, Polynomial.coeff_zero]
      exact V.zero_mem
  have hinv : (G.natDegree : k)⁻¹ ∈ V := hV _ (by simp)
  let cardFactorial := IsLocalRing.ResidueField V
  have hkbImpl : IsAlgClosed cardFactorial := isAlgClosedIsLocalRing_2 V
  let r : V →+* cardFactorial := IsLocalRing.residue V
  have hr₀ : ∀ a : V, r a = 0 ↔ V.valuation (a : k) < 1 := fun a => by
    rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  have hl : G ∈ lifts (mapRingHom (algebraMap V k)) := (lifts_iff_coeff_lifts G).2 fun j => by
    obtain ⟨q, hq⟩ := (mem_lifts (G.coeff j)).1 ((lifts_iff_coeff_lifts (f := algebraMap V k) _).2 fun i => ⟨⟨_, hc j i⟩, rfl⟩)
    exact ⟨q, by rw [coe_mapRingHom, hq]⟩
  obtain ⟨G', hG', hMulEqLeMulOfPosLeft_2, hMonicEqBy⟩ := lifts_and_natDegree_eq_and_monic hl h.monic
  have hirr : Irreducible (G'.map (mapRingHom r)) :=
    hT₁ V.toSubring (fun a ha => hV a (by simp [ha])) G' hG' cardFactorial r
  obtain ⟨FrameCondition, _, _, _, ξ, υ, hb⟩ := existsSubmodule_12 (hMonicEqBy.map (mapRingHom r)) hirr
  have h' : TranscendentalTranscendentalMonic x y (G'.map (mapRingHom (algebraMap V k))) := by rw [hG']; exact h
  obtain ⟨R, hVarsSubsetV, -, hyWImpl, hxr, hyr, factorialInProof_2⟩ :=
    submoduleIdentity_115 V r IsLocalRing.residue_surjective hr₀ h' hb
  have hgen : adjoin cardFactorial {R.existsPresheafStalk x, R.existsPresheafStalk y} = ⊤ := by
    rw [hxr, hyr]
    exact hb.intermediateFieldEqTop
  have hfr := factorialInProof_2.finrankGtPow hyWImpl hgen
  have hnb : (G.natDegree : cardFactorial) ≠ 0 := by
    intro h0
    have hu : (G.natDegree : V) * ⟨_, hinv⟩ = 1 :=
      Subtype.ext (by push_cast; exact mul_inv_cancel₀ hnk)
    have := congrArg r hu
    rw [map_mul, map_natCast, map_one] at this
    change (G.natDegree : cardFactorial) * _ = 1 at this
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  have hsbImpl : CoeffSubfieldCondition cardFactorial (R.existsPresheafStalk x) := by
    rw [hxr]
    refine finrankPosOfNeZero hb.transcendental hb.intermediateFieldEqTop ?_
    rw [← hb.natDegree_eq, hMonicEqBy.natDegree_map, hMulEqLeMulOfPosLeft_2]
    exact hnb
  have hprim := factorialInProof_2.hsOneMem hxs hsbImpl
  have hsmoothInProof : genusImpl k L = genusImpl cardFactorial FrameCondition :=
    hT₂ cardFactorial FrameCondition R hfr (fun a ha => by rw [hVarsSubsetV]; exact hV a (by simp [ha])) hprim
  exact ⟨cardFactorial, FrameCondition, inferInstance, inferInstance, inferInstance, hkbImpl, inferInstance, R, hVarsSubsetV, hfr, hprim, hgen,
    hsmoothInProof⟩

end

variable {F K k L : Type} [Field F] [NumberField F] [Field K] [Field k] [Field L] [Algebra F K] [Algebra F k]
  [Algebra K L] [Algebra k L] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L]
  [Algebra.IsPushout F K k L] [IsAlgClosed k] [submoduleInProof_4 k L] [IsGalois F k]

variable (k L) in
theorem cardFactorialGtAlgebraMap {x : K} (hx : Transcendental F x) {I : Type} [Finite I] {κ : I → Type}
    [∀ i, Finite (κ i)] {u : ∀ i, κ i → K} (hu : ∀ i, LinearIndependent F (u i)) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 F)), ∀ l ∉ S,
      ∃ (cardFactorial FrameCondition : Type) (_ : Field cardFactorial) (_ : Field FrameCondition) (_ : Algebra cardFactorial FrameCondition) (_ : IsAlgClosed cardFactorial) (_ : submoduleInProof_4 cardFactorial FrameCondition)
        (R : NumberFieldFinrankCondition k L cardFactorial FrameCondition), R.AlgebraMapDefsCondition l ∧ R.AlgebraMapGenusIdentityGenusSpanEq K ∧ R.DependentCondition (algebraMap K L x) ∧
        ∀ i, R.UnivSupCondition_3 fun a => algebraMap K L (u i a) := by
  classical
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap F k).injective
  have : Fintype I := Fintype.ofFinite I
  obtain ⟨y, G, hG⟩ := existsAlgebraMap_3 k L hx
  obtain ⟨T, hT⟩ := hG.valuationSubringEqFinrank
  have hspanImpl := hG.submoduleEqTop_9
  choose ComapIdentitySubmoduleCondition_2 hTuImpl using fun i =>
    NumberFieldFinrankCondition.existsCardFactorial hspanImpl (linearIndependentGtAlgebraMap k L (hu i))
  obtain ⟨S, hS⟩ := aMemV F (T ∪ Finset.univ.biUnion ComapIdentitySubmoduleCondition_2)
  refine ⟨S, fun l hl => ?_⟩
  obtain ⟨V, hV⟩ := algebraMapIffValuation_2 k l
  have hmem := hS l hl V hV
  obtain ⟨cardFactorial, FrameCondition, _, _, _, hkbImpl, _, R, hVarsSubsetV, hfr, hprim, hgen, hsmoothInProof⟩ :=
    hT V fun a ha => hmem a (Finset.mem_union_left _ ha)
  refine ⟨cardFactorial, FrameCondition, inferInstance, inferInstance, inferInstance, hkbImpl, inferInstance, R, fun a => ?_,
    ⟨⟨x, hfr.spanEqTop_2⟩, hsmoothInProof, ?_⟩, hprim, fun i => ?_⟩
  · rw [IsScalarTower.algebraMap_apply F k L, ← hV, ← hVarsSubsetV]
    rfl
  · rw [eq_top_iff, ← hgen]
    refine adjoin.mono _ _ _ ?_
    rintro _ (rfl | rfl)
    · exact ⟨x, rfl⟩
    · exact ⟨y, rfl⟩
  · refine hTuImpl i cardFactorial FrameCondition R hfr fun a ha => ?_
    rw [hVarsSubsetV]
    exact hmem a (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ha⟩))

end Arithmetic.CurveReduction
