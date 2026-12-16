import P.ShafarevichVarieties.PeriodMaps.AnalyticAtEuclideanSpace
import P.ShafarevichVarieties.ProjectiveImmersions.AnalyticAtGt

set_option autoImplicit false

noncomputable section

open Filter Topology MvPolynomial SmoothHypersurfaces
open scoped ContDiff

namespace ProjectiveVarieties.Hodge

theorem analyticAtConeMap : DepConditionSourceData → ProjectiveVarietiesAnalyticAt → DataConditionProjectiveVarieties_2 := by
  intro o pa σ J J' _ _ D hD p U G G' P hc s O Φ A c₀ c φ Q hO hm q hq
  have evalAtomInProof : ∀ q ∈ A, q.2 ∈ O := fun q hq => (hm.sub hq).2
  have aQ : ∀ q ∈ A, AnalyticAt ℂ Q (φ q, q.2) := fun q hq => (hm.eq ⟨q.2, evalAtomInProof q hq⟩ q.1 hq).2.2.2.1
  have countableAlgebraicNumbers : Q (φ q, q.2) ∈ coneImpl (G' q.2) := (hm.eq ⟨q.2, evalAtomInProof q hq⟩ q.1 hq).2.2.2.2.1.self_of_nhds
  obtain ⟨β, hβ⟩ := ((hc.patch q.2 (hO (evalAtomInProof q hq))).pts ℂ (RingHom.id ℂ) _ ((o.sourceInProof_3 _ _ (G' q.2) _).1.2 countableAlgebraicNumbers)).1
  have subalgebraInProof_272 : ∀ q ∈ A, ContDiffAt ℝ ∞ (fun q : E (σ.r * σ.n) × E p => (φ q, q.2)) q := fun q hq =>
    (hm.smooth.contDiffAt (hm.isOpen.mem_nhds hq)).prodMk contDiffAt_snd
  have depInProof_5 : ∀ q ∈ A, AnalyticAt ℂ (fun z : E (σ.r * σ.n) × E p => (Q z, z.2)) (φ q, q.2) := fun q hq =>
    (aQ q hq).prod analyticAt_snd
  have decreasingByInProof : ∀ q ∈ A, AnalyticAt ℂ (fun z : E (σ.r * σ.n) × E p => eval (Q z) ((P z.2).h β)) (φ q, q.2) := fun q hq =>
    AnalyticAt.comp (f := fun z : E (σ.r * σ.n) × E p => (Q z, z.2)) (x := (φ q, q.2))
      (pa σ J J' p U G G' P hc q.2 (hO (evalAtomInProof q hq)) (Q (φ q, q.2)) β).1 (depInProof_5 q hq)
  have ch : ContinuousOn (fun q : E (σ.r * σ.n) × E p => eval (Q (φ q, q.2)) ((P q.2).h β)) A := fun q hq =>
    (ContinuousAt.comp (f := fun q : E (σ.r * σ.n) × E p => (φ q, q.2)) (x := q) (decreasingByInProof q hq).continuousAt
      (subalgebraInProof_272 q hq).continuousAt).continuousWithinAt
  let W : E (σ.r * σ.n) × E p → Fin σ.r × Fin σ.n → E σ.N' := fun z a => fderiv ℂ Q z (Pi.single (finProdFinEquiv a) 1, 0)
  let H : E (σ.r * σ.n) × E p → ℂ := fun z => (P z.2).natDegreeIdentity (RingHom.id ℂ) β (Q z) (W z)
  have artinLSeriesCutOutInWeight_3 : ∀ q ∈ A, AnalyticAt ℂ W (φ q, q.2) := fun q hq => AnalyticAt.pi fun a =>
    ((ContinuousLinearMap.apply ℂ (E σ.N') ((Pi.single (finProdFinEquiv a) 1, 0) : E (σ.r * σ.n) × E p)).analyticAt _).comp
      (aQ q hq).fderiv
  have aH : ∀ q ∈ A, eval (Q (φ q, q.2)) ((P q.2).h β) ≠ 0 → AnalyticAt ℂ H (φ q, q.2) := fun q hq h0 =>
    AnalyticAt.comp (f := fun z : E (σ.r * σ.n) × E p => ((Q z, z.2), W z)) (x := (φ q, q.2))
      (((pa σ J J' p U G G' P hc q.2 (hO (evalAtomInProof q hq)) (Q (φ q, q.2)) β).2.2 h0).2 (W (φ q, q.2))) ((depInProof_5 q hq).prod (artinLSeriesCutOutInWeight_3 q hq))
  refine ⟨A ∩ (fun q : E (σ.r * σ.n) × E p => eval (Q (φ q, q.2)) ((P q.2).h β)) ⁻¹' {0}ᶜ,
    ch.isOpen_inter_preimage hm.isOpen isOpen_compl_singleton, ⟨hq, hβ⟩, Set.inter_subset_left,
    fun q => H (φ q, q.2), fun q hq => ?_, fun q hq => ?_, fun t y hy => ?_⟩
  · have h1 : ContDiffAt ℝ ∞ H (φ q, q.2) := ((aH q hq.1 hq.2).contDiffAt (n := ∞)).restrict_scalars ℝ
    exact (ContDiffAt.comp (f := fun q : E (σ.r * σ.n) × E p => (φ q, q.2)) q h1 (subalgebraInProof_272 q hq.1)).contDiffWithinAt
  · exact DifferentiableAt.comp (f := fun t : E p => (φ (q.1, t), t)) q.2 (aH q hq.1 hq.2).differentiableAt
      ((hm.holo q hq.1).prodMk differentiableAt_id)
  · obtain ⟨e1, e2, -, e3Impl, -⟩ := hm.eq t y hy.1
    have top := ((hD (G' t) (o.aLeCard _ _ _ _ _ _ J' U G' hc.top t (hO t.2))).2.2 (G t) (P t) (hc.patch t (hO t.2))).1.2
    have k : ∀ z, c t (Φ t (c₀.symm y)) = z → eval (Q (z, t)) ((P t).h β) ≠ 0 → toPDet_2 (D.Ω (G' t) (P t)) (c t) z =
        (P t).natDegreeIdentity (RingHom.id ℂ) β (Q (z, t)) (vEqZero (fun y' => Q (y', t)) z) := by
      rintro _ rfl h0
      exact top (c t) (fun y' => Q (y', t)) _ β (hm.differentiableAtGtTop t) e2 h0
    refine (k _ e1 hy.2).trans ?_
    have e4 : vEqZero (fun y' => Q (y', t)) (φ (y, t)) = W (φ (y, t), t) := funext fun a => hMap_20.evalIffAeval e3Impl _
    rw [e4]

end ProjectiveVarieties.Hodge
