import P.ShafarevichVarieties.CompactComplexManifolds.Regular
import P.ShafarevichVarieties.CompactComplexManifolds.ScalarColumnImage

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.Hodge

namespace ProjectiveVarieties.Hodge

theorem OfFunCondition.addIdentity_274 {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : NormedAddCommGroupNormedSpaceCond n V) (L : DetPullCondition) (a : ℂ)
    (X Y : E n →L[ℝ] E n) : G.flipCondition (a • X + Y) = a • G.flipCondition X + G.flipCondition Y := by
  unfold NormedAddCommGroupNormedSpaceCond.flipCondition
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : totalDegreeEqElim j ∘L normLeSingle (a • X + Y) = a • (totalDegreeEqElim j ∘L normLeSingle X) + totalDegreeEqElim j ∘L normLeSingle Y := by
    rw [((L n).2.2 a X Y).1]
    exact OfFunCondition.continuousLinearMapProj j a _ _
  rw [this, map_add, map_smul, add_mul, smul_mul_assoc]

theorem OfFunCondition.hWFilterUpwards (h : MvPolynomialEvalCondition_2) {n : ℕ} (Z : submonoidInProof_2 n) {μ μ' : Z.M → E n →L[ℝ] E n} (h1 : ModelCondition_2 μ) (h2 : ModelCondition_2 μ') (a : ℂ) :
    ModelCondition_2 (a • μ + μ') := fun x => by
  obtain ⟨c, W, hW⟩ := h1 x
  obtain ⟨c', W', hW'⟩ := h2 x
  obtain ⟨U, l⟩ : ∃ U, AbsoluteValueCastCondition μ' c U x := ⟨_, (h.hMap_46 n Z c' c x hW'.1 hW.1 hW'.2.1 hW.2.1).1 μ' W' hW'⟩
  refine ⟨c, a • W + U, hW.1, hW.2.1, ?_⟩
  filter_upwards [hW.2.2, l.2.2, c.open_target.mem_nhds (c.map_source hW.2.1)] with y p q t
  have e1 : chartAtToP (a • μ + μ') c y = a • chartAtToP μ c y + chartAtToP μ' c y :=
    OfFunCondition.addIdentity_66 ((h.EvalEvalCondition n).1 _ (((h.D1 n Z).1 c hW.1).2 y t).2).2.1 a (μ (c.symm y)) (μ' (c.symm y)) (toP c y)
  refine ⟨(OfFunCondition.gramEqDet p.1 q.1 a).1, ?_⟩
  rw [e1, (OfFunCondition.gramEqDet p.1 q.1 a).2, ((h.EvalEvalCondition n).2.2 a (chartAtToP μ c y) _).1, ((h.EvalEvalCondition n).2.2 a (fderiv ℝ W y) _).1, p.2, q.2]

theorem actLinMap : BinaryPolynomialSourceConditionSub → CompletionMatrixCondition := fun h n V _ _ _ G Z K r b hb μ μ' h1 h2 => by
  have act : ∀ ν : Z.M → E n →L[ℝ] E n, ModelCondition_2 ν → ∀ s x, K.ι (K.flipCondition ν s) x = G.flipCondition (ν x) (K.ι s x) :=
    fun ν k => (h.K1 n V G Z K ν k).1
  have lin : ∀ ν ν' : Z.M → E n →L[ℝ] E n, ModelCondition_2 ν → ModelCondition_2 ν' → ∀ a : ℂ, K.flipCondition (a • ν + ν') = a • K.flipCondition ν + K.flipCondition ν' :=
    fun ν ν' k1Impl k2Impl a => (h.repCondition n V G Z K).2.1 _ _ fun s x => by
      have e : G.flipCondition (a • ν x + ν' x) (K.ι s x) = a • G.flipCondition (ν x) (K.ι s x) + G.flipCondition (ν' x) (K.ι s x) :=
        congrArg (fun T : V →L[ℂ] V => T (K.ι s x)) (OfFunCondition.addIdentity_274 G h.EvalEvalCondition a (ν x) (ν' x))
      show K.ι (a • K.flipCondition ν s + K.flipCondition ν' s) x = G.flipCondition (a • ν x + ν' x) (K.ι s x)
      rw [e, map_add, map_smul, Pi.add_apply, Pi.smul_apply, act ν k1Impl, act ν' k2Impl]
  obtain ⟨-, -, -, -, -, -, -, -, reindexFromBlocks, hMulEqMulLeMul_2, -⟩ := h.SubmoduleSpanCondition_5 K.S K.P ((h.IdealMvPolynomialCondition_5 n V G Z).2 K).1 r b hb
  refine ⟨fun a => ⟨OfFunCondition.hWFilterUpwards h.toMvPolynomialEvalCondition_2 Z h1 h2 a, lin μ μ' h1 h2 a⟩, fun cbImpl => ?_, fun c c0 hc => ?_⟩
  · rw [OfFunCondition.aevalDistinct] at cbImpl
    have := (hMulEqMulLeMul_2 K.P.grpOver (by simp)).2.1 _ ((h.K1 n V G Z K _ (OfFunCondition.hWFilterUpwards h.toMvPolynomialEvalCondition_2 Z h2 h1 (-1))).2.2.2.2.2 cbImpl)
    rw [lin μ' μ h2 h1, map_add, map_smul, neg_one_smul, neg_add_eq_zero] at this
    exact this.symm
  · have n0 : (0 : ℝ) ≤ n * c := mul_nonneg (Nat.cast_nonneg n) c0
    have mulIdentity_16 : ‖K.flipCondition μ‖ ≤ n * c := ContinuousLinearMap.opNorm_le_bound _ n0 fun s =>
      (h.hMap_22 n V G Z K).2.1 s _ _ n0 fun x => by
        obtain ⟨d0, de, -⟩ := (h.EvalEvalCondition n).2.1 _ (Z.pos x)
        unfold idealEqLog
        rw [act μ h1]
        exact OfFunCondition.pNeNatDegree d0 de n0 (h.MvPolynomialTotalDegreeCondition_6 n V G (Z.g x) (μ x) c (Z.pos x) (hc x) (K.ι s x))
    have e := ((h.M0 r).2 (matrixInProof_100 b (K.flipCondition μ)) 1).2.2.2.1
    rw [Matrix.mul_one] at e
    rw [e]
    refine (Finset.sum_le_sum (g := fun _ => ((n : ℝ) * c) ^ 2) fun j _ => (reindexFromBlocks _ _).trans ?_).trans (by simp)
    have e1 : detIdentity (fun i => (1 : Matrix (Fin r) (Fin r) ℂ) i j) = 1 := OfFunCondition.scalarColumnImage j
    rw [e1, mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) mulIdentity_16 2

end ProjectiveVarieties.Hodge
