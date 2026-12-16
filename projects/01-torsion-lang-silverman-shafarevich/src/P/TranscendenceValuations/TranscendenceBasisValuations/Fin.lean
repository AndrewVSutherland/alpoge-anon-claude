import P.TranscendenceValuations.TranscendenceBasisValuations.IsLocalHomAdjoin
import P.TranscendenceValuations.TranscendenceBasisExistence.IsDiscreteValuationRingTrdeg
import P.TranscendenceValuations.TranscendenceBasisValuations.IsTranscendenceBasisValuation
import P.TranscendenceValuations.TranscendenceBasisValuations.FgTopIffTrdeg

set_option autoImplicit false
noncomputable section
namespace UniformBounds.ToRatAlgebraDivisionRingTheory
open IntermediateField Set Filter GT
open UniformBounds.ValuationSurjectivePosIffTheory (linearIndependentMemSubmodule trdegEqCardinal)
variable {k F L K : Type} [Field k] [CharZero k] [Field F] [Field L] [Field K] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] [Algebra k K]

theorem fin (vEqZero : MatrixIsHomogeneousCondition) (factorialBound : NumberFieldFinrankCondition_2) (valuationBound_5 : IntermediateFieldIsAlgClosed) [FiniteDimensional k F] [Algebra K L] [IsScalarTower k K L] (f : IntermediateFieldCharZeroCondition k K) (h : adjoin F (range (algebraMap K L)) = ⊤)
    (e : Algebra.trdeg F L = Algebra.trdeg k K) (g : GeneralType F L) : GeneralType k K := by
  classical
  have := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨t, b⟩ := linearIndependentMemSubmodule f
  obtain ⟨D, hD, -⟩ := (vEqZero F L g.1 t _ (trdegEqCardinal (j := IsScalarTower.toAlgHom k K L) h e b)).1
  obtain ⟨m, m0, a, a0, G⟩ := (factorialBound F L g.1 t _ D hD t (algebraMap K L ∘ Subtype.val)).1 g
  obtain ⟨al, θ, χ, p, q⟩ := monicEqAlgebraMap k h
  refine valuationBound_5 k K L t Empty t (algebraMap K L ∘ Subtype.val) (fun i => (D i).restrictScalars k) Subtype.val m (fun _ => Empty.elim) a ⟨intermediateFieldInProof_27 g.1, b.algebraMap_comp, hD.dual⟩
    b.isAlgebraic_field al m0 a0 (fun _ => ⟨θ, χ, p, fun O o _ => q O o⟩) fun O o => ?_
  have u : ht (algebraMap K L ∘ Empty.elim) O = 1 := max_eq_left (Finset.sup_le fun i _ => i.elim)
  simp only [u, Finset.prod_const_one, mul_one]
  exact G O ⟨o.1, elimBound_3 o.2⟩

theorem generalType_4 (vEqZero : MatrixIsHomogeneousCondition) (factorialBound : NumberFieldFinrankCondition_2) (valuationBound_5 : IntermediateFieldIsAlgClosed) (uniformBounds_46 : AlgebraicIndependentAdjoinCondition_3) (j : K →ₐ[k] L) (submoduleZMod_2 : IntermediateFieldCharZeroCondition k F) (f : IntermediateFieldCharZeroCondition k K) (fr : LeadInlCarrier F j) (g : GeneralType F L) : GeneralType k K := by
  obtain ⟨t, b⟩ := linearIndependentMemSubmodule submoduleZMod_2
  obtain ⟨F₁, n, s, s1, s2, _⟩ := totalDegreeEqAeval submoduleZMod_2 b
  obtain ⟨u, c⟩ := linearIndependentMemSubmodule f
  obtain ⟨W, j₀, -, a1, a2, a3⟩ := intermediateFieldGt j c (trdegEqCardinal fr.1 fr.2 c).1 F₁
  have := charZero_of_injective_algebraMap (algebraMap k F₁).injective
  have h : adjoin F (range (algebraMap W L)) = ⊤ := top_le_iff.1 (fr.1.ge.trans (adjoin.mono _ _ _ (range_subset_iff.2 fun a => ⟨j₀ a, a1 a⟩)))
  exact uniformBounds_46 k F₁ W K j₀ n s s1 s2 f ⟨a2, a3⟩ (fin (k := F₁) (F := F) (L := L) (K := W) vEqZero factorialBound valuationBound_5 (intermediateFieldInProof_49 a2 f) h (fr.2.trans a3.symm) g)

theorem uniformBounds_101 : UniformBounds.SubalgebraSubringCondition_3 := by
  intro model cert vEqZero factorialBound valuationBound_5 uniformBounds_46 k F L _ _ _ _ _ _ _ _ K _ _ j f fr g
  classical
  have := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨u, c⟩ := linearIndependentMemSubmodule f
  have y := trdegEqCardinal fr.1 fr.2 c
  obtain ⟨D, hD, -⟩ := (vEqZero F L g.1 u _ y).1
  obtain ⟨M, x, θ, e, N, minpolyIdentity⟩ := model F L g.1 u _ D hD g
  obtain ⟨T, hT⟩ := id f
  obtain ⟨S, s1, s2, s3Impl, s4Impl⟩ := ((eventually_all.2 fun i => evalIdentity_24 k (a := x i) (fr.1.ge trivial)).and ((evalIdentity_24 k (a := θ) (fr.1.ge trivial)).and
    (((eventually_all_finset T).2 fun t _ => evalIdentity_24 k (a := j t) (minpolyIdentity.top.ge trivial)).and (spanBound_5 k minpolyIdentity.cert)))).exists
  have dualInProof_2 := intermediateFieldAdjoin_10 (F := k) S
  generalize adjoin k (S : Set F) = F₀ at s1 s2 s3Impl s4Impl dualInProof_2
  obtain ⟨W, j₀, a0, a1, a2, a3⟩ := intermediateFieldGt j c y.1 F₀
  obtain ⟨x, rfl⟩ : ∃ x₀ : Fin M → W, W.val ∘ x₀ = x := ⟨fun i => ⟨x i, a0.le (s1 i)⟩, rfl⟩
  obtain ⟨θ, rfl⟩ : ∃ realInProof_3 : W, realInProof_3.1 = θ := ⟨⟨θ, a0.le s2⟩, rfl⟩
  have := charZero_of_injective_algebraMap (algebraMap k F₀).injective
  have y₀ := trdegEqCardinal a2 a3 c
  have f₀ := intermediateFieldInProof_49 a2 f
  obtain ⟨D₀, h₀, -⟩ := (vEqZero F₀ W f₀ u _ y₀).1
  have r := IsEquivIffValLeOneFgAdjoinOfFiniteTheory.finrankBound y₀ h₀.dual (D' := fun a => (D a).restrictScalars F₀) fun a b => (congrArg (D a) (a1 b)).trans (hD.dual a b)
  refine generalType_4 (F := F₀) vEqZero factorialBound valuationBound_5 uniformBounds_46 j₀ dualInProof_2 f ⟨a2, a3⟩ (cert F₀ W f₀ u _ D₀ h₀ M x θ e N ⟨fun a h => ?_,
    adjoinEqTop_21 W x (a0.ge.trans (adjoin_le_iff.2 (range_subset_iff.2 (gen j hT _ s3Impl)))), fun z => minpolyIdentity.ne (congrArg Subtype.val z), minpolyIdentity.pos, pull W s4Impl fun J => ?_⟩).1
  · obtain ⟨i, hi⟩ := minpolyIdentity.mem (a := a.1) (h.imp (congrArg Subtype.val) fun ⟨i, hi⟩ => ⟨i, (a1 _).symm.trans (congrArg Subtype.val hi)⟩)
    exact ⟨i, Subtype.ext hi⟩
  · unfold pderivDivisibility
    rw [AlgHom.map_det]
    refine congrArg Matrix.det (Matrix.ext fun a b => ?_)
    cases a with
    | none => rfl
    | some a => exact (r a (x (J b))).symm
end UniformBounds.ToRatAlgebraDivisionRingTheory
