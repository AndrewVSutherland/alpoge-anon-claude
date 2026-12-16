import P.ShafarevichVarieties.CompactComplexManifolds.Regular
import P.ShafarevichVarieties.CompactComplexManifolds.RepInner

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.Hodge

namespace ProjectiveVarieties.Hodge

theorem addBoundMap : MvPolynomialEvalCondition_2 → ProjectiveVarietiesCondition_44 → ProjectiveVarietiesCondition_54 := by
  intro C St n V _ _ _ G Z K
  obtain ⟨oneMemPow, -, -, -, -, hIsOfFinOrderEqBy, hSubGt_3, -⟩ := C.repCondition n V G Z K
  obtain ⟨-, t2, t3Impl, univPiFinset, -⟩ := C.MatrixIntermediateFieldCondition_2 n V G Z
  obtain ⟨r1, -, addBound, -⟩ := C.D2 n V G Z
  have hN : K.SubmoduleCondition_5 K.P.N fun _ => G.N := oneMemPow _ (univPiFinset _ (by simp))
  have hh : K.SubmoduleCondition_5 K.P.h fun _ => G.h := oneMemPow _ (univPiFinset _ (by simp))
  have hL : K.SubmoduleCondition_5 K.P.L fun x => G.L (Z.g x) := oneMemPow _ (univPiFinset _ (by simp))
  have hΛ : K.SubmoduleCondition_5 K.P.Λ fun x => G.Λ (Z.g x) := oneMemPow _ (univPiFinset _ (by simp))
  refine hMap_83.sMemEval C.MvPolynomialIdealCondition C.subgroupInProof_6 C.AddValuationCondition C.E1Impl hN hh hL hΛ
    (hMap_83.toPIdentity (hSubGt_3 _ _ _ hIsOfFinOrderEqBy) hMap_83.aevalIff fun x => (C.AddValuationCondition n V G _ (Z.pos x)).1) (St n V G Z K) fun x => ?_
  obtain ⟨c, θ, hc, hx, hp⟩ := Z.contDiffAtIdentity x
  have hs := ((C.D1 n Z).1 c hc).1
  refine ⟨c, fun s s' e => ?_, ?_, fun f hf => ((((C.E8 n V G).1 _ θ _ hp).self_of_nhds).2 f hf).2⟩
  · exact ((r1 (K.ι s) x).2 c hs hx).1.trans ((congrArg _ e).trans ((r1 (K.ι s') x).2 c hs hx).1.symm)
  · filter_upwards [c.open_target.mem_nhds (c.map_source hx)] with y hy s
    have a1 := (addBound _ ((K.range _).1 ⟨s, rfl⟩)).2 c hs y hy
    have a2 : ∀ X a, K.SubmoduleCondition_5 X a → G.rep (K.ι (X s)) c y = G.toPChartAt a c y (G.rep (K.ι s) c y) := fun X a h => by
      rw [show K.ι (X s) = fun x => a x (K.ι s x) from funext (h s)]
      exact ((t2 c hs y hy).1 a).2.1 _
    refine ⟨a1.1, by rw [K.d_eq]; exact a1.2, ?_, ?_, ?_⟩
    · rw [a2 _ _ hN, (t3Impl c hc y hy).2.2.1]
    · rw [a2 _ _ hh, (t2 c hs y hy).2.2.1]
    · rw [a2 _ _ hL, (t3Impl c hc y hy).2.2.2.1]

end ProjectiveVarieties.Hodge
