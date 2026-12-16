import P.ShafarevichVarieties.AlternantForms.DeriveConstantRatioFlowData
import P.ShafarevichVarieties.AlternantForms.DistBound
set_option autoImplicit false

theorem ProjectiveVarieties.projectiveVarieties_11 : ProjectiveVarieties.InrGtFlowData → ProjectiveVarieties.FiniteTypeDerivationCondition_3 → ProjectiveVarieties.IsOpenAnalyticOnNhdCondition_2 → ProjectiveVarieties.FiniteTypeDerivationCondition_2 := by
  intro evalEqPow fl arrGt s N n d a b p c θ k A _ _ _ _ _ δ F g m mu f f'
  funext φ
  refine congrArg (fun M : Matrix (Fin p) (Fin p) ℂ => M.det.re) (ProjectiveVarieties.LieSubmoduleCondition.mNePolynomial fun v => ?_)
  obtain ⟨r, Φ, tendstoGtAtTop, rfl, h⟩ := fl p k A δ φ v
  obtain ⟨u, w⟩ := arrGt s N n d a b 1 k A F _ Φ f Metric.isOpen_ball fun x => (h x).1
  obtain ⟨u', w'⟩ := arrGt s N n d a b 1 k A _ _ Φ f' Metric.isOpen_ball fun x => (h x).1
  have q := m.invariant 1 _ _ _ (fun y => g.val.map (Φ y : A →+* ℂ)) u u' (fun i j => (h (g.val i j)).1)
    (fun y _ => ⟨ProjectiveVarieties.LieSubmoduleCondition.vandermondeGtDet _ g, ProjectiveVarieties.LieSubmoduleCondition.distBound_5 (Φ y : A →+* ℂ) g (((evalEqPow.valueEqZero_11 s N d).2 A F mu).2.1 g)⟩) 0 (Metric.mem_ball_self tendstoGtAtTop) fun _ => 1
  rw [ProjectiveVarieties.polynomialMvPolynomial, ProjectiveVarieties.polynomialMvPolynomial, w p δ v 0 _ fun x => (h x).2, w' p δ v 0 _ fun x => (h x).2, map_sum, map_sum] at q
  simp only [map_smul] at q
  exact q
