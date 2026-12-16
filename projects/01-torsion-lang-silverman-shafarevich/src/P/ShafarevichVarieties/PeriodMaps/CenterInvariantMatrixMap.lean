import P.ShafarevichVarieties.PeriodMaps.AnalyticAtEuclideanSpace
import P.ShafarevichVarieties.PeriodMaps.CenterInvariant2
set_option autoImplicit false

noncomputable section
open MvPolynomial Filter Topology SmoothHypersurfaces
open Matrix hiding vec
namespace ProjectiveVarieties.Hodge

theorem centerInvariantMatrixMap : DepConditionSourceData → ProjectiveVarietiesAnalyticAt → DataConditionProjectiveVarieties_3 := by
  intro o pa σ J J' _ _ D ok p U G G' P comapIffValuation s O hs Φ sub hΦ mv
  refine hMap_72.centerInvariant (Z := fun t => D.Z (G' t)) hs hΦ mv (fun t => D.e (G' t) (P t)) (fun a b h => ?_) fun x hx => ?_
  · have a0 : a ≠ 0 := by
      rintro rfl
      simp [matrixInProof] at h
    have b0Impl : b ≠ 0 := by
      rintro rfl
      simp [matrixInProof] at h
    exact (((o.sourceInProof_3 σ.N J (G s) a).2.2.2.1 a0).2.2 b b0Impl).2.2 h
  · obtain ⟨⟨β, hβ⟩, on⟩ := (comapIffValuation.patch s (sub hs)).pts ℂ (RingHom.id ℂ) x ((o.sourceInProof_3 _ _ (G' s) x).1.2 hx)
    have hβ' : eval x ((P s).h β) ≠ 0 := hβ
    obtain ⟨a1, -, a2⟩ := pa σ J J' p U G G' P comapIffValuation s (sub hs) x β
    refine ⟨fun i q => (P q.2).mvPolynomialEqAeval (RingHom.id ℂ) β q.1 i, fun i => ⟨((a2 hβ').1 i).continuousAt, ?_⟩, ?_⟩
    · exact ((o.sourceInProof_3 σ.N J (G s) _).2.2.2.1 ((o.sourceInProof_3 _ _ (G s) _).1.1 ((on β hβ).1 i)).1).2.1
    · filter_upwards [a1.continuousAt.eventually_ne hβ'] with q hq m c z i e
      have h := ((ok (G' q.2) (o.aLeCard _ _ _ _ _ _ _ U G' comapIffValuation.top q.2 (sub m))).2.2 (G q.2) (P q.2)
        (comapIffValuation.patch q.2 (sub m))).2.1 q.1 c β z i hq e
      rwa [one_mulVec] at h

end ProjectiveVarieties.Hodge
