import P.ShafarevichVarieties.CompactComplexManifolds.Regular
import P.ShafarevichVarieties.CompactComplexManifolds.ContDiffAtGtSub

namespace ProjectiveVarieties.Hodge
open Filter Topology Complex MeasureTheory
open scoped ContDiff

theorem etaleCoordinatesTargetMap_2 : MvPolynomialEvalCondition_2 → TopGrpOverCondition := by
  intro C n V _ _ _ G Z K Ω mvPowerSeriesPderiv
  have ev : ∀ c : EtaleCoordinates n Z.M, SourceChartAtCondition c → ∀ y ∈ c.target, G.rep (fun x => Ω x • G.top) c =ᶠ[𝓝 y] fun z => toPDet_2 Ω c z • G.top :=
    fun c h y m => (c.open_target.eventually_mem m).mono fun z q => ((C.MatrixIntermediateFieldCondition_2 n V G Z).2.2.1 c h z q).2.2.2.2.2.2.2.2 Ω
  have smImpl : SourceContDiffAtCondition_2 (G.rep fun x => Ω x • G.top) := (C.D2 n V G Z).2.1 _ fun x => by
    obtain ⟨c, h, m, a⟩ := mvPowerSeriesPderiv x
    obtain ⟨O, hO, isOpenInProof_34, spanInProof_21⟩ := eventually_nhds_iff.1 a
    exact ⟨c, ((C.D1 n Z).1 c h).1, m, hMap_34.contDiffAtEqFderiv ((C.A0Impl _ _ _ O isOpenInProof_34 fun z q => (hO z q).differentiableWithinAt).contDiffAt (isOpenInProof_34.mem_nhds spanInProof_21))
      (ev c h _ (c.map_source m))⟩
  have op := C.repCondition n V G Z K
  have e1 : K.ι (K.top Ω) = fun x => Ω x • G.top := op.2.2.1 _ smImpl
  have loc : ∀ x : Z.M, G.contDiffAtInProof_3 (G.rep (fun x => Ω x • G.top) (chartAt (E n) x)) (chartAt (E n) x x) = 0 ∧
      G.linearEquivOfLinearMap (G.rep (fun x => Ω x • G.top) (chartAt (E n) x)) (chartAt (E n) x x) = 0 := fun x => by
    have h := ((C.hMap_46 n Z _ _ x (Z.differentiableAtGtTop x) (Z.differentiableAtGtTop x) (mem_chart_source _ x) (mem_chart_source _ x)).2.2.1 Ω mvPowerSeriesPderiv).self_of_nhds
    have e := ev _ (Z.differentiableAtGtTop x) _ (mem_chart_target _ x)
    refine ⟨Finset.sum_eq_zero fun j _ => ?_, Finset.sum_eq_zero fun j _ => ?_⟩
    · rw [primrecGtEncode, hMap_34.fderivIdentity_3 h e, hMap_34.fderivIdentity_3 h e, smul_smul, ← sub_smul, smul_smul, map_smul, ((C.MvPolynomialIdealCondition n V G).2.2.2.2.2.2.2.2.2.2.1 j).1, smul_zero]
    · rw [isPullbackSpec, hMap_34.fderivEqZero h e, smul_zero, map_zero]
  have aevalIff_5 := fun x => (C.subgroupInProof_6 n V G _ (Z.pos x)).2.2.2.2.2.2.1
  refine ⟨e1, K.inj ?_, K.inj ?_, K.inj (funext fun x => ?_), hMap_34.idealEqLog ((K.inner _ _).trans (integral_congr_ae (.of_forall fun x => ?_)))⟩
  · rw [K.d_eq, e1, map_zero]
    exact funext fun x => (congrArg₂ (· + ·) (loc x).1 (loc x).2).trans (add_zero _)
  · rw [map_zero]
    refine funext fun x => ((C.D2 n V G Z).1 _ x).1.symm.trans ((op.2.2.2.2.2.2.2.2 _ _ (Z.differentiableAtGtTop x) _ (mem_chart_target _ x)).1.trans ?_)
    rw [e1]
    exact (loc x).2
  · refine (op.2.2.2.2.2.1 _ x).trans ?_
    rw [map_smul K.ι, e1]
    exact (map_smul _ _ _).trans ((congrArg (Ω x • ·) (aevalIff_5 x)).trans (smul_comm _ _ _))
  · obtain ⟨ρ, hρ⟩ := hMap_34.matrixZMod V
    have s := ((C.A1 _ n (G.T (Z.g x))).2.2.2 V ρ 0 G.top (Nat.zero_le _) (by rw [hρ, aevalIff_5 x]; simp [existsIdealMvPolynomial])).2
    rw [hρ, pow_zero, one_smul] at s
    have s' : G.σ (Z.g x) (Ω x • G.top) = Ω x • G.top := (map_smul _ _ _).trans (congrArg (Ω x • ·) s)
    rw [e1]
    exact (congrArg₂ (fun a b => G.q (Ω x • G.top) a / b) s' ((C.EvalEvalCondition n).2.1 _ (Z.pos x)).2.1).trans (hMap_34.sNeMass G.q G.topEqOne_2 _ _)

end ProjectiveVarieties.Hodge
