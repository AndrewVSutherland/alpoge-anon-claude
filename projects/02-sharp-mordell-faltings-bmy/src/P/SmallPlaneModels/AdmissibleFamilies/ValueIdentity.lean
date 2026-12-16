module
public import P.SmallPlaneModels.ChartEquations.CoordIff
public import P.SmallPlaneModels.BranchClasses.PolynomialMapRingHom
public import P.SmallPlaneModels.AdmissibleFamilies.ValueNeZero
public import P.SmallPlaneModels.SectionLatticeNorms.RangeMonomialMemSubring
public import P.SmallPlaneModels.ChartEquations.Subring

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {Ω : Type} {F K : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] [∀ o, Field (K o)]
  [∀ o, Algebra (F o) (K o)] {J : Ω → ℝ} {x y : ∀ o, K o} {κ : Type} {n m : ℕ} {L : SubgroupZModOnePointZModPairAddData κ (subringInProof_31 F J)}
  {η : ∀ o, Frame (F o) (K o)}

open subringInProof_31


private theorem algebraMapIdentity_233 {k K : Type} [Field k] [Field K] [Algebra k K]
    {M M' : IntermediateField k K} (e : M = M') (v : K) :
    algebraMap M K (Algebra.trace M K v) = algebraMap M' K (Algebra.trace M' K v) := by
  subst e
  rfl

private theorem aevalIdentity_801 {k K : Type} [Field k] [Field K] [Algebra k K] {L' : SubgroupZModOnePointZModPairAddData κ k}
    (hL : L'.UnitNumData n m) (x₀ : K) : aeval x₀ L'.π = aeval (L'.coordImpl x₀) (C L'.ρ * X + C L'.b) := by
  have h : L'.coordImpl x₀ = algebraMap k K L'.numInProof * (aeval x₀ L'.π - algebraMap k K L'.b) := by
    rw [SubgroupZModOnePointZModPairAddData.coordImpl, SubgroupZModOnePointZModPairAddData.toAffinePoint_8, map_mul, map_sub, aeval_C, aeval_C]
  rw [map_add, map_mul, aeval_C, aeval_C, aeval_X, h, ← mul_assoc, ← map_mul, hL.unit, map_one, one_mul,
    sub_add_cancel]

private theorem traceEqAeval_15 {k K : Type} [Field k] [Field K] [Algebra k K] {L' : SubgroupZModOnePointZModPairAddData κ k}
    {x₀ y₀ : K} (hL : L'.UnitNumData n m) (hn : 0 < n) (hm : 0 < m) (h : TranscendentalTranscendentalMonic x₀ y₀ L'.G) (P : k[X][Y])
    {T : K} (hT : T = L'.coordImpl x₀) :
    Algebra.trace k⟮T⟯ K (aevalAeval x₀ y₀ P) =
      aeval (AdjoinSimple.gen k T) ((rangeCoeff_5 n m L'.G L'.π P).comp (C L'.ρ * X + C L'.b)) := by
  apply (algebraMap k⟮T⟯ K).injective
  rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen, aeval_comp]
  subst hT
  rw [← aevalIdentity_801 hL x₀, ← h.algebraMapEqAeval_7 hL.numInProof_2 hn hm hL.numInProof_3]
  exact algebraMapIdentity_233 (hL.intermediateFieldEqFunctionField x₀) _

private theorem aevalAevalEqAdd {k K : Type} [Field k] [Field K] [Algebra k K] {L' : SubgroupZModOnePointZModPairAddData κ k}
    {x₀ y₀ : K} (hL : L'.UnitNumData n m) (hn : 0 < n) (hm : 0 < m) (h : TranscendentalTranscendentalMonic x₀ y₀ L'.G) (P : k[X][Y])
    {ζ : Frame k K} (hζ : ζ.T = L'.coordImpl x₀) :
    ζ.aevalIdentityTrace (aevalAeval x₀ y₀ P) = (rangeCoeff_5 n m L'.G L'.π P).comp (C L'.ρ * X + C L'.b) :=
  Frame.qIdentity_21 (traceEqAeval_15 hL hn hm h P hζ)

private theorem traceEqAeval_19 {k K : Type} [Field k] [Field K] [Algebra k K] {ζ : Frame k K} {T : K}
    (hζ : ζ.T = T) {w : K} (hw : ζ.RelIndexCondition w) :
    Algebra.trace k⟮T⟯ K w = aeval (AdjoinSimple.gen k T) (ζ.aevalIdentityTrace w) := by
  subst hζ
  exact hw.algebraMapEqAeval_2

private theorem aevalAevalEqAeval_8 (o : Ω) (p : (subringInProof_31 F J)[X]) :
    aevalAeval (x o) (y o) ((C (p.comp L.toAffinePoint_8)).map (mapRingHom (valueImpl o))) =
      aeval ((L.toFunAdditive (valueImpl o)).coordImpl (x o)) (p.map (valueImpl o)) := by
  rw [map_C, coe_mapRingHom, aevalAeval_C, Polynomial.map_comp, aeval_comp, ← SubgroupZModOnePointZModPairAddData.polynomialMapMulEq_2]
  rfl

private theorem valueIdentity_57 (hn : 0 < n) (hm : 0 < m) (hL : L.UnitNumData n m)
    (hxy : ∀ o, TranscendentalTranscendentalMonic (x o) (y o) (L.toFunAdditive (valueImpl o)).G)
    (hη : ∀ o, (η o).T = (L.toFunAdditive (valueImpl o)).coordImpl (x o)) {u : ∀ o, K o} (hu : u ∈ subringInProof_64 F J x y)
    (hreg : ∀ o, (η o).RelIndexCondition (u o)) :
    ∃ q : (subringInProof_31 F J)[X], ∀ o, q.map (valueImpl o) = (η o).aevalIdentityTrace (u o) := by
  obtain ⟨P, Q, hPQ⟩ := hu
  obtain ⟨U, D, hD, W, hW⟩ := valueNeZero_78 hn hm (G := L.G) hL.numInProof_2 hxy hL.numInProof_3 (b := L.b) hL.unit Q
    fun o => (hPQ o).1
  refine evalDistinct_4 D ((rangeCoeff_5 n m L.G L.π (P * U)).comp (C L.ρ * X + C L.b)) hD _ fun o => ?_
  have hG : aevalAeval (x o) (y o) (L.G.map (mapRingHom (valueImpl o))) = 0 := (hxy o).aeval_eq_zero
  have hAevalAevalIdentity := congrArg (fun p => aevalAeval (x o) (y o) (p.map (mapRingHom (valueImpl o)))) hW
  simp only [Polynomial.map_sub, Polynomial.map_mul, map_sub, map_mul, hG, zero_mul] at hAevalAevalIdentity
  rw [show C L.numInProof * (L.π - C L.b) = L.toAffinePoint_8 from rfl, aevalAevalEqAeval_8, sub_eq_zero] at hAevalAevalIdentity
  have hmul : aeval ((η o).T) (D.map (valueImpl o)) * u o =
      aevalAeval (x o) (y o) ((P * U).map (mapRingHom (valueImpl o))) := by
    have h2 := (hPQ o).2
    rw [subringEqAevalAeval, subringEqAevalAeval] at h2
    rw [hη o, ← hAevalAevalIdentity, Polynomial.map_mul, map_mul, ← h2]
    ring
  have htrImpl := Frame.aevalEqMul_2 (hreg o) (D.map (valueImpl o))
  rw [hmul, aevalAevalEqAdd (hL.map (valueImpl o)) hn hm (hxy o) _ (hη o)] at htrImpl
  rw [mul_comm, ← htrImpl, Polynomial.map_comp, ← rangeCoeffIdentity_3 (valueImpl o) hm hL.numInProof_2.orderEqLeadingCoeff hL.numInProof_3]
  simp [SubgroupZModOnePointZModPairAddData.toFunAdditive]

theorem coeffMemSubring (hn : 0 < n) (hm : 0 < m) (hL : L.UnitNumData n m)
    (hxy : ∀ o, TranscendentalTranscendentalMonic (x o) (y o) (L.toFunAdditive (valueImpl o)).G)
    (hη : ∀ o, (η o).T = (L.toFunAdditive (valueImpl o)).coordImpl (x o)) {u : ∀ o, K o} (hu : u ∈ subringInProof_64 F J x y)
    (hreg : ∀ o, (η o).RelIndexCondition (u o)) (i : ℕ) :
    (fun o => ((η o).aevalIdentityTrace (u o)).coeff i) ∈ subringInProof_31 F J := by
  obtain ⟨q, hq⟩ := valueIdentity_57 hn hm hL hxy hη hu hreg
  simp_rw [← hq, coeff_map, valueEqAlgebraMap_2]
  exact (q.coeff i).2

private theorem finrankEqMul (hn : 0 < n) (hm : 0 < m) (hL : L.UnitNumData n m)
    (hxy : ∀ o, TranscendentalTranscendentalMonic (x o) (y o) (L.toFunAdditive (valueImpl o)).G)
    (hη : ∀ o, (η o).T = (L.toFunAdditive (valueImpl o)).coordImpl (x o)) (o : Ω) : (η o).transcendentalEqFinrank = n * m := by
  rw [Frame.transcendentalEqFinrank, hη o]
  exact (hL.map (valueImpl o)).finrankEqMul_4 hn hm (hxy o)

theorem mapRingHomIdentity_20 (hn : 0 < n) (hm : 0 < m) (hL : L.UnitNumData n m)
    (hxy : ∀ o, TranscendentalTranscendentalMonic (x o) (y o) (L.toFunAdditive (valueImpl o)).G)
    (hη : ∀ o, (η o).T = (L.toFunAdditive (valueImpl o)).coordImpl (x o)) {u : ∀ o, K o} (hu : u ∈ subringInProof_64 F J x y)
    {D : ℕ} (hreg : ∀ o, (η o).AddSubmonoidTotalDegreeCondition D (u o)) :
    ∃ χ : (subringInProof_31 F J)[X][Y], ∀ o, χ.map (mapRingHom (valueImpl o)) = (η o).rangeMonomial (u o) := by
  have hdegImpl := finrankEqMul hn hm hL hxy hη
  have hc := Frame.rangeMonomialMemSubring η hdegImpl (fun o => (hreg o).1) fun j _ i =>
    coeffMemSubring hn hm hL hxy hη (pow_mem hu (j + 1)) (fun o => (hreg o).1.pow _) i
  obtain ⟨χ, -, -, hχ⟩ := natDegreeIdentity_11 (fun o => (η o).rangeMonomial (u o)) (n * m * (D + 1))
    (fun o => by
      rw [Frame.rangeMonomialIdentity, hdegImpl o]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos D))
    (fun o j => ((hreg o).rangeMonomialLeMul j).trans (by
      rw [hdegImpl o]
      exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.le_succ D)))
    fun i j => hc i j
  exact ⟨χ, hχ⟩

private theorem isRightMembership (c : κ) :
    (fun o => (L.toFunAdditive (valueImpl o)).valueImpl (x o) (y o) c) ∈ subringInProof_64 F J x y := by
  have h : (fun o => (L.toFunAdditive (valueImpl o)).valueImpl (x o) (y o) c) = fun o =>
      subringInProof_132 x y o (L.num c) / subringInProof_132 x y o (C (L.D.comp L.toAffinePoint_8)) ^ L.wt c := by
    funext o
    rw [subringEqAevalAeval, subringEqAevalAeval, aevalAevalEqAeval_8]
    rfl
  rw [h]
  exact subringInProof_64.presheafMemLocalRing (subringInProof_64.evalBoundInProof_2 _) (pow_mem (subringInProof_64.evalBoundInProof_2 _) _)

theorem valueIdentity_27 [Fintype κ] (N : ℕ) (hn : 0 < n) (hm : 0 < m) (hL : L.UnitNumData n m)
    (hxy : ∀ o, TranscendentalTranscendentalMonic (x o) (y o) (L.toFunAdditive (valueImpl o)).G) (hD : ∀ o, (L.toFunAdditive (valueImpl o)).D ≠ 0)
    (hη : ∀ o, (η o).T = (L.toFunAdditive (valueImpl o)).coordImpl (x o)) {D : ℕ}
    (hreg : ∀ o c, (η o).AddSubmonoidTotalDegreeCondition D ((L.toFunAdditive (valueImpl o)).valueImpl (x o) (y o) c)) :
    ∃ t : NumData κ N (subringInProof_31 F J), ∀ o, (t.toFunAdditive (valueImpl o)).MonicEqnRangeNumData (L.toFunAdditive (valueImpl o)) n m ∧
      (∀ c, (t.toFunAdditive (valueImpl o)).χ c = (η o).rangeMonomial ((L.toFunAdditive (valueImpl o)).valueImpl (x o) (y o) c)) ∧
      ∀ γ, (t.toFunAdditive (valueImpl o)).τ γ =
        (η o).aevalIdentityTrace (∏ c, (L.toFunAdditive (valueImpl o)).valueImpl (x o) (y o) c ^ (γ c : ℕ)) := by
  choose χ hχ using fun c => mapRingHomIdentity_20 hn hm hL hxy hη (isRightMembership c) fun o => hreg o c
  have hmem : ∀ γ : κ → Fin N, (fun o => ∏ c, (L.toFunAdditive (valueImpl o)).valueImpl (x o) (y o) c ^ (γ c : ℕ)) ∈
      subringInProof_64 F J x y := fun γ => by
    have h : (∏ c, (fun o => (L.toFunAdditive (valueImpl o)).valueImpl (x o) (y o) c) ^ (γ c : ℕ)) ∈
        subringInProof_64 F J x y := prod_mem fun c _ => pow_mem (isRightMembership c) _
    convert h using 1
    funext o
    simp [Finset.prod_apply]
  have hprodImpl : ∀ (γ : κ → Fin N) o,
      (η o).RelIndexCondition (∏ c, (L.toFunAdditive (valueImpl o)).valueImpl (x o) (y o) c ^ (γ c : ℕ)) := fun γ o =>
    IsIntegral.prod _ fun c _ => ((hreg o c).1).pow _
  choose τ hτ using fun γ : κ → Fin N => valueIdentity_57 hn hm hL hxy hη (hmem γ) (hprodImpl γ)
  have hdegImpl := finrankEqMul hn hm hL hxy hη
  refine ⟨⟨χ, τ⟩, fun o => ⟨?_, fun c => hχ c o, fun γ => hτ γ o⟩⟩
  have hmonImpl : ∀ c, CoeffNatDegreeCondition (n * m) ((η o).rangeMonomial ((L.toFunAdditive (valueImpl o)).valueImpl (x o) (y o) c)) := fun c =>
    coeffNatDegreeLeRfl (Frame.rangeMonomialMonic _) (by rw [Frame.rangeMonomialIdentity, hdegImpl o])
  refine (NumData.coordIff_3 (hL.map (valueImpl o)) hn hm (hxy o) (hD o)).2
    ⟨fun c => ?_, fun c => ?_, fun γ => ?_⟩
  · show CoeffNatDegreeCondition _ ((χ c).map (mapRingHom (valueImpl o)))
    rw [hχ c o]
    exact hmonImpl c
  · show aevalAeval _ _ ((χ c).map (mapRingHom (valueImpl o))) = 0
    rw [hχ c o, ← hη o]
    exact (hreg o c).1.aevalAevalEqZero_2
  · show _ = aeval _ ((τ γ).map (valueImpl o))
    rw [hτ γ o]
    exact traceEqAeval_19 (hη o) (hprodImpl γ o)

end Arithmetic.CurveReduction
