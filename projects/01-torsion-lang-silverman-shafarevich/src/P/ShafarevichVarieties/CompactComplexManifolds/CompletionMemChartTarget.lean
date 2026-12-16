import P.ShafarevichVarieties.HolomorphicMaps.ValuationSubringMatrixConditionData
import P.ShafarevichVarieties.CompactComplexManifolds.NormIdentity
import P.ShafarevichVarieties.CompactComplexManifolds.CompletionIsOpen
import P.ShafarevichVarieties.CompactComplexManifolds.NatDegreeNeEval
set_option autoImplicit false

noncomputable section
open Filter Topology MeasureTheory UniformSpace
open Matrix hiding vec
open scoped InnerProductSpace ComplexOrder
open SmoothHypersurfaces SmoothHypersurfaces.Hodge
namespace ProjectiveVarieties.Hodge
namespace hMap_9
variable {n r r' : ℕ}

theorem starIdentity_62 (x y : Fin r → ℂ) : ⟪ev x, ev y⟫_ℂ = star x ⬝ᵥ y := by simp [PiLp.inner_apply, dotProduct, mul_comm]
theorem detIdentityEqNorm_2 (x : Fin r → ℂ) : detIdentity x = ‖ev x‖ ^ 2 := by simp [detIdentity, EuclideanSpace.norm_sq_eq]

theorem fin {S : Matrix (Fin r) (Fin r) ℂ} {S' : Matrix (Fin r') (Fin r') ℂ} {U : Matrix (Fin r') (Fin r) ℂ} {x : Fin r → ℂ}
    {ε : ℂ} (hε : ‖ε‖ = 1) (h1 : Uᴴ * S' * U = S) (h2 : S'ᴴ * S' = 1) (h3 : S *ᵥ x = ε • x) : detIdentity x ≤ detIdentity (U *ᵥ x) := by
  have a : star x ⬝ᵥ S *ᵥ x = star (U *ᵥ x) ⬝ᵥ S' *ᵥ (U *ᵥ x) := by
    rw [← h1, star_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
  generalize U *ᵥ x = x' at a
  have b : ‖ev (S' *ᵥ x')‖ = ‖ev x'‖ :=
    OfFunCondition_2.normIdentity_28 (by rw [starIdentity_62, starIdentity_62, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h2, one_mulVec])
  have c := norm_inner_le_norm (𝕜 := ℂ) (ev x') (ev (S' *ᵥ x'))
  rw [starIdentity_62, ← a, h3, dotProduct_smul, ← starIdentity_62, b, norm_smul, hε, one_mul, inner_self_eq_norm_sq_to_K, norm_pow,
    RCLike.norm_ofReal, abs_norm, ← sq] at c
  rw [detIdentityEqNorm_2, detIdentityEqNorm_2]
  exact c

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : NormedAddCommGroupNormedSpaceCond n V} {Z : submonoidInProof_2 n}

theorem aevalEqZero_2 (K : ModelInProof G Z) (b : Fin r → Completion K.S) (Ω : Z.M → ℂ) : K.idealInclusion b [] Ω = co b (K.top Ω) := one_mulVec _
theorem logGtRec (K : ModelInProof G Z) (b : Fin r → Completion K.S) (μ : Z.M → E n →L[ℝ] E n) (l : List (Z.M → E n →L[ℝ] E n))
    (Ω : Z.M → ℂ) : K.idealInclusion b (μ :: l) Ω = matrixInProof_100 b (K.flipCondition μ) *ᵥ K.idealInclusion b l Ω := by
  rw [ModelInProof.idealInclusion, ModelInProof.idealInclusion, List.map_cons, List.prod_cons, mulVec_mulVec]

theorem mulEqSubmonoid [FiniteDimensional ℂ V] (H : BinaryPolynomialSourceConditionSub) (K : ModelInProof G Z) {b : Fin r → Completion K.S} (f : K.P.OrthonormalCondition b) {Ω : Z.M → ℂ}
    (t : PosTopCardEventuallyCurryIffData (n := n) Ω) (l : List (Z.M → E n →L[ℝ] E n)) (w : ∀ μ ∈ l, submoduleInProof_3 (matrixInProof_100 b K.P.T) (matrixInProof_100 b (K.flipCondition μ)) (-2)) :
    matrixInProof_100 b K.P.σ *ᵥ K.idealInclusion b l Ω = (-1 : ℂ) ^ l.length • K.idealInclusion b l Ω := by
  obtain ⟨-, -, maxLeMaxRightMap, -, sizeInProof, modelInProof_3, -⟩ := H.SubmoduleSpanCondition_5 K.S K.P ((H.IdealMvPolynomialCondition_5 n V G Z).2 K).1 r b f
  rw [modelInProof_3]
  induction l with
  | nil =>
    have h1 := (maxLeMaxRightMap _ (depCondition.subsetAdjoinAddMemMem K.P)).2 ((K.top Ω : K.S) : Completion K.S)
    have h2 : K.P.T.completion ((K.top Ω : K.S) : Completion K.S) = (((n : ℂ) • K.top Ω : K.S) : Completion K.S) := by
      rw [← (H.hMap_34 n V G Z K Ω t).2.2.2.1]
      simp
    rw [h2, depCondition.completionIdentity_4] at h1
    rw [aevalEqZero_2]
    exact ((H.A1 _ n (matrixInProof_100 b K.P.T)).2.2.2 (Fin r → ℂ) (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin r)).toAlgHom 0 _ n.zero_le
      (h1.symm.trans (by simp [existsIdealMvPolynomial]))).2
  | cons μ l ih =>
    have a := (((H.A1 _ K.P.n (matrixInProof_100 b K.P.T)).2.2.1 sizeInProof).2.2.2.2.2.2.1 _ (w μ (List.mem_cons_self ..))).2.2
    rw [logGtRec, mulVec_mulVec, a, neg_mulVec, ← mulVec_mulVec, ih fun ν h => w ν (List.mem_cons_of_mem _ h), mulVec_smul,
      List.length_cons, pow_succ, mul_neg_one, neg_smul]

end hMap_9

open hMap_9 in
theorem smoothHypersurfacesEffectiveFormMap_3 : BinaryPolynomialSourceConditionSub → SubmonoidEtaleCoordinatesCondition_2 → ModelContinuousCondition := by
  intro H supportEqUpdate n V _ _ _ G Z K g h K'
  refine ⟨fun F hF => ?_, fun r r' b b' l Ω f f' t w => ?_⟩
  · have c1 := (supportEqUpdate n Z g fun x => ⟨_, Z.differentiableAtGtTop x, mem_chart_source _ x, continuousAt_pi.2 fun j => continuousAt_pi.2 fun k =>
      (((H.MatrixIntermediateFieldCondition_2 n V G (Z.existsEncArr g h)).2.2.1 _ (Z.differentiableAtGtTop x) _ (mem_chart_target _ x)).2.1 j k).continuousAt⟩).comp
      (Continuous.prodMk_right (0 : ℝ))
    have c2 : Continuous fun x => (g x).det.re / (Z.g x).det.re := c1.congr fun x => by simp
    have c3Impl : Continuous fun x => ((F x : ℝ) : ℂ) := Complex.continuous_ofReal.comp hF
    have ofNatCond : Continuous fun x => ((F x * ((g x).det.re / (Z.g x).det.re) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (hF.mul c2)
    obtain ⟨m, c, A, hA, evalEqFderiv⟩ := BinaryPolynomialImpl.valuationIdentity_6 H.toMvPolynomialEvalCondition_2 Z
    have v₀ := K'.integralIdentity.1
    have v₁ := K.integralIdentity.1
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal, ← integral_complex_ofReal]
    refine BinaryPolynomialImpl.measurableSetLeVolume (X := (Z.existsEncArr g h).M) (Y := Z.M) K'.μ K.μ id continuous_id (fun l => (c l).source)
      (fun l => (c l).open_source) (fun z => (evalEqFderiv z).imp fun l h => h.1) c3Impl ofNatCond fun l B hB mBImpl => ?_
    refine (K'.integralIdentity.2.2 (c l) (hA l).1 _ c3Impl B hB mBImpl).trans (Eq.trans ?_ (K.integralIdentity.2.2 (c l) (hA l).1 _ ofNatCond B hB mBImpl).symm)
    refine congrArg _ (funext fun y => ?_)
    obtain ⟨p1, p2, -⟩ := (H.EvalEvalCondition n).2.1 _ (Z.pos ((c l).symm y))
    obtain ⟨-, q2Impl, -⟩ := (H.EvalEvalCondition n).2.1 _ (h.1 ((c l).symm y))
    have p3Impl : (((Z.g ((c l).symm y)).det.re : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 p1.ne'
    change _ * (g ((c l).symm y)).det * _ = _
    rw [Complex.ofReal_mul, Complex.ofReal_div, ← q2Impl, ← p2]
    rw [← p2] at p3Impl
    field_simp
  · let Φ : Z.M ≃ₜ (Z.existsEncArr g h).M := Homeomorph.refl Z.M
    have bkImpl : ∀ c, pNeNatDegree_2 Φ c = c := fun c => OpenPartialHomeomorph.refl_trans c
    have differentiableOnGtEval : ChartAtSubmonoidCondition Φ := fun z => by
      rw [bkImpl]
      exact ((H.D1 n Z).1 _ (Z.differentiableAtGtTop z)).1
    obtain ⟨e, he, -⟩ := H.BinaryPolynomialImpl n V G _ K' Z K Φ differentiableOnGtEval
    obtain ⟨e', heImpl, -⟩ := H.BinaryPolynomialImpl n V G Z K _ K' Φ.symm ((H.colIdentityMemValuationSubring n Z _ Φ).1 differentiableOnGtEval).1
    have iso := (H.subIff n V G _ K' Z K Φ differentiableOnGtEval e e' he heImpl).1
    have p := ((H.IdealMvPolynomialCondition_5 n V G Z).2 K).1
    have p' := ((H.IdealMvPolynomialCondition_5 n V G _).2 K').1
    have subIdentity_4 : ∀ s x, K.ι (e s) x = K'.ι s x := fun s x => by
      have := he _ ((H.D1 n Z).1 _ (Z.differentiableAtGtTop x)).1 s _ (mem_chart_target _ x)
      rw [bkImpl] at this
      exact ((H.D2 n V G Z).1 _ x).1.symm.trans (this.trans ((H.D2 n V G Z).1 _ x).1)
    have caImpl : ∀ X' X a, K'.SubmoduleCondition_5 X' a → K.SubmoduleCondition_5 X a → depInProof_6 e e' X' = X := fun X' X a a' a₀ =>
      ContinuousLinearMap.ext fun u => K.inj (funext fun x => (subIdentity_4 (X' (e' u)) x).trans ((a' _ x).trans
        ((congrArg (a x) ((subIdentity_4 _ x).symm.trans (congrArg (K.ι · x) (iso.right u)))).trans (a₀ u x).symm)))
    have matrixInProof_63 : ∀ (Z : submonoidInProof_2 n) (K : ModelInProof G Z), K.SubmoduleCondition_5 K.P.N fun _ => G.N := fun Z K =>
      (H.repCondition n V G Z K).1 (fun _ => G.N) ((H.MatrixIntermediateFieldCondition_2 n V G Z).2.2.2.1 (fun _ => G.N) (List.Mem.head _))
    obtain ⟨-, -, t3Impl, univPiFinset, -⟩ := H.MvPowerSeriesSliceCondition K'.S K'.P K.S K.P e e' r' r b' b p' p iso f' f
    obtain ⟨-, c2, c3Impl, -⟩ := H.IsStrictTotalOrderCondition K'.S K'.P K.S K.P e e' r' r b' b p' p iso f' f (caImpl _ _ _ (matrixInProof_63 _ K') (matrixInProof_63 Z K))
    have key : ∀ l : List (Z.M → E n →L[ℝ] E n), (∀ μ ∈ l, ModelCondition_2 μ) → matrixInProof_315 b' b e' *ᵥ K.idealInclusion b l Ω = K'.idealInclusion b' l Ω := by
      intro l w
      induction l with
      | nil =>
        have o := H.hMap_34 n V G Z K Ω t
        have o' := H.hMap_34 n V G _ K' Ω t
        have q : e (K'.top Ω) = K.top Ω := K.inj (funext fun x => (subIdentity_4 _ x).trans ((congrFun o'.1 x).trans (congrFun o.1 x).symm))
        rw [aevalEqZero_2, aevalEqZero_2 K', ← q, c3Impl _ o'.2.2.1, mulVec_mulVec, t3Impl, one_mulVec]
      | cons μ l ih =>
        have k := w μ (List.mem_cons_self ..)
        obtain ⟨a1, -, a3, -⟩ := H.K1 n V G _ K' μ k
        have q := c2 _ a3
        rw [caImpl _ _ _ a1 (H.K1 n V G Z K μ k).1] at q
        rw [logGtRec, logGtRec K', ← ih fun ν h => w ν (List.mem_cons_of_mem _ h), ← q, mulVec_mulVec, mulVec_mulVec,
          ← Matrix.mul_assoc, ← Matrix.mul_assoc, t3Impl, Matrix.one_mul]
    obtain ⟨-, -, -, modelInProof, sizeInProof, modelInProof_3, -⟩ := H.SubmoduleSpanCondition_5 K'.S K'.P p' r' b' f'
    rw [← key l fun μ m => (w μ m).1]
    refine fin (by simp) univPiFinset ?_ (mulEqSubmonoid H K f t l fun μ m => (w μ m).2)
    rw [← modelInProof _ _ (H.B1Impl _ _ p'.1).2.2.2.1, modelInProof_3]
    exact ((H.A1 _ _ _).2.2.1 sizeInProof).2.2.2.2.1

end ProjectiveVarieties.Hodge
