import P.ShafarevichVarieties.CompactComplexManifolds.Regular
import P.ShafarevichVarieties.CompactComplexManifolds.SourceContDiffAt
set_option autoImplicit false

namespace ProjectiveVarieties.Hodge
open ContDiffAtSymmCoeToContinuousTheory

theorem memChartSourceEvalIffMap : MatrixConditionSubmonoidSingleData → SubmonoidIsLocalizationCondition := by
  intro L n Z
  have m := fun x : Z.M => mem_chart_source (E n) x
  have evalIff_6 : ∀ (c : EtaleCoordinates n Z.M) x, x ∈ c.source → toP c (c x) = fderiv ℝ (chartAt (E n) x ∘ c.symm) (c x) := fun c x h => by
    rw [toP, c.left_inv h]; rfl
  have hSubGt_3 : ∀ (c : EtaleCoordinates n Z.M) x, x ∈ c.source → chartAtInProof c (c x) = fderiv ℝ (c ∘ (chartAt (E n) x).symm) (chartAt (E n) x x) := fun c x h => by
    rw [chartAtInProof, c.left_inv h]; rfl
  have tg : ∀ (c : EtaleCoordinates n Z.M) y, y ∈ c.target → ∃ x, x ∈ c.source ∧ c x = y := fun c y h => ⟨c.symm y, c.map_target h, c.right_inv h⟩
  have smImpl : ∀ c : EtaleCoordinates n Z.M, SourceChartAtCondition_2 c → ∀ x₀ x, x ∈ c.source → x ∈ (chartAt (E n) x₀).source → R c (chartAt (E n) x₀) x := fun c h x₀ x p q => h x₀ x ⟨p, q⟩
  have nn : ∀ A : E n →L[ℝ] E n, MatrixSingleCondition A → 0 ≤ A.det := fun A h => by
    obtain ⟨k, ⟨G⟩⟩ := L.submonoidInProof n
    exact (sq_nonneg _).trans ((L.G2 n _ G).2.2.2.2.2 A h).2.1.ge
  refine ⟨fun c h => ⟨fun x₀ x p => ?_, fun y q => ?_⟩, fun x => ⟨(evalIff_6 _ x (m x)).trans (fderivIdentity_5 (m x)), (hSubGt_3 _ x (m x)).trans (fderivIdentity_5 (m x))⟩, fun c h y q => ?_,
    fun c c' h h' x p => ?_, fun c h x₀ x p => ?_, fun c h x₀ x p => ?_⟩
  · have h1 := differentiableAtGtFderiv (a := c) (b := chartAt (E n) x₀) (L.A0Impl (E n) (E n)) (fun x p q => (h x₀ x ⟨p, q⟩).1) p.1 p.2
    have h2 := differentiableAtGtFderiv (a := chartAt (E n) x₀) (b := c) (L.A0Impl (E n) (E n)) (fun x p q => (h x₀ x ⟨q, p⟩).2) p.2 p.1
    exact ⟨h1, h2, lt_of_le_of_ne (nn _ (natDegreeNeEval (h x₀ x p).1)) (right_ne_zero_of_mul_eq_one (ackMembership (fderivIdentity p.1 p.2 h1 h2))).symm⟩
  · obtain ⟨x, p, rfl⟩ := tg c y q
    rw [evalIff_6 c x p, hSubGt_3 c x p]
    exact ⟨natDegreeNeEval (h x x ⟨p, m x⟩).1, natDegreeNeEval (h x x ⟨p, m x⟩).2⟩
  · obtain ⟨x, p, rfl⟩ := tg c y q
    have r := smImpl c h x x p (m x)
    rw [evalIff_6 c x p, hSubGt_3 c x p]
    exact ⟨fderivIdentity (m x) p r.2.1 r.1, fderivIdentity p (m x) r.1 r.2.1, r.2.2⟩
  · have r := smImpl c h x x p.1 (m x)
    have r' := smImpl c' h' x x p.2 (m x)
    have s := r.trans (r'.symm p.2 (m x)) p.1 (m x) p.2
    rw [evalIff_6 c x p.1, evalIff_6 c' x p.2, hSubGt_3 c x p.1, hSubGt_3 c' x p.2]
    refine ⟨s.1, s.2.2, (contDiffAtEqFderiv _ p.1 p.2 s.1 r'.1).2, (contDiffAtEqFderiv c' (m x) p.1 r.2.1 s.1).2, fderivIdentity p.1 p.2 s.1 s.2.1, fun k k' => ?_⟩
    have d := (aevalDistinct c' p.1 (m x) (k x x ⟨p.1, m x⟩).1 (k' x x ⟨p.2, m x⟩).2).1
    exact ⟨d, natDegreeNeEval d⟩
  · obtain ⟨c', h', q, r1, r2⟩ := h x p.1
    have r : R c' c x := ⟨r1, sym q p.1 r1 r2.ne', r2⟩
    exact (r.symm q p.1).trans (smImpl c' h' x₀ x q p.2) p.1 q p.2
  · obtain ⟨c', h', q, r1, r2⟩ := h x p.1
    exact ⟨(aevalDistinct _ p.1 q r2 (h' x₀ x ⟨q, p.2⟩).1).1, (aevalDistinct c p.2 q (h' x₀ x ⟨q, p.2⟩).2 r1).1⟩

end ProjectiveVarieties.Hodge
