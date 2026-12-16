import P.EffectiveAbelianVarieties.ProjectiveThetaEmbeddings.ToOverIsMonHom
import P.EffectiveAbelianVarieties.AbelianVarietyFoundations.CardEqAlgebraMap
import P.EffectiveAbelianVarieties.AbelianVarietyFoundations.AbelianVariety
set_option autoImplicit false

open CategoryTheory NumberField Module Additive in
theorem CanonicalHeights.P.canonicalHeights_9 (wd : AbelianSetting.AbelianVarietyFactsAndExamples) (addBound_2 : ∃ B, AbelianSetting.CountImpl B) : CanonicalHeights.GroundNumberFieldCondition_14 := by
  intro K _ g H
  obtain ⟨B, c⟩ := addBound_2
  obtain ⟨l, -, hl⟩ := c (g + _) (_ + _ + ⌈Real.exp H⌉₊) K (le_min (Nat.le_add_left _ g) ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
    ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  refine ⟨l.map fun A : AbelianSetting.AbelianVariety K => Arithmetic.AbelianHeights.AbelianVariety.mk A.toGrp.X A.toGrp.grp A.proper A.integral, fun A d ⟨_, ⟨S, s1, s2⟩, _⟩ => ?_⟩
  obtain ⟨A', m, ⟨e⟩⟩ := hl ⟨@Grp.mk _ _ _ A.toOver A.grp, A.proper, A.integral⟩ ⟨d.le.trans (Nat.le_add_right _ _), fun w u => (((wd.1 K).2 _).2.1 w).2 (by
    intro p _ e s n P h1 h2 h3 h4
    exact congrArg (fun Q : A.PointsAlgebraMapCarrier => (toMul Q).left) (s1 w (fun a => u (IsMonHomForgetTheory.cardEqAlgebraMap s2 (Nat.le_add_left _ _) a)) 
      (AlgEquiv.ofRingEquiv (f := s.toRingEquiv) fun q => by rw [eq_ratCast (algebraMap ℚ _) q, map_ratCast]) (fun x => s.commutes x)
      ⟨p, inferInstance, e, h1, h2⟩ n (ofMul P) h3 h4))⟩
  exact ⟨_, List.mem_map_of_mem m, IsMonHomForgetTheory.topEqAlg e⟩
