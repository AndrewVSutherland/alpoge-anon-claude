import P.CurvesOverFunctionFields.NodalModelStabilization.PlaceInlInr
import P.CurvesOverFunctionFields.PluriformReduction.OneSigmaMkInjective

noncomputable section

namespace Arithmetic.FunctionFieldCurves.SkelParTheory

open scoped Classical

theorem topRangeBound : GroundCondition_5 := by
  intro G K L Ω F _ _ _ _ _ _ t hB X b S M hM E c C I sp p hE argumentInProof_3 enumInProof
  have extInProof_5 := G.aevalEqAlgebraMap
  have hMul := extInProof_5.unfoldVAdd
  have hK := extInProof_5.ratFunc
  have ihInProof_2 : ∀ e : E, S.topInProof e.1 ∉ E := fun e => (hE e.1 e.2).2
  have hRangeBoundIdentity_2 : ∀ β : S.endInProof, S.topInProof β ∈ S.rangeBound → β ∈ S.rangeBound := fun β hb =>
    (rangeBoundIffTop_2 S β).2 (fun h3 => ((rangeBoundIffTop_2 S _).1 hb) (by rw [S.hTopIdentity, h3]))
  have hParDistinct : ∀ β ∈ S.rangeBound, M.par β ≠ 0 := by
    intro β hn h0
    obtain ⟨c0, hc0, -, h1⟩ := (hM.par β).2.2 hn
    rw [h0, zero_mul] at h1
    exact hc0 ((map_eq_zero_iff _ (algebraMap Ω F).injective).mp h1.symm)
  have v1 : ∀ β : S.endInProof, M.v β.1 (M.par β) = 1 := by
    intro β
    refine (hM.toValuationAlgebraMapInjRedData.redIff (hM.par β).1.2.1).2 fun h0 => ?_
    have := (hM.par β).2.1
    rw [h0, PlaceImpl.valuationEqWithZero] at this
    exact zero_ne_one this
  have hc : ∀ e : E, c e.1 ≠ 0 := by
    intro e h0
    have := (argumentInProof_3 e).idealMembership.2 (hE _ e.2).1
    rw [h0, map_zero] at this
    simp at this
  have hCNotMemAdjoin : ∀ e : E, algebraMap Ω F (c e.1) ≠ 0 := fun e =>
    (map_ne_zero_iff _ (algebraMap Ω F).injective).mpr (hc e)
  have mulRightInProof : ∀ e : E, (C e).m (C e).z = 1 := fun e => by
    rw [(argumentInProof_3 e).coord]
    exact (argumentInProof_3 e).mid.1.oneIdentity_21
  have hRedEqVerts : ∀ e : E, (C e).red (C e).z = (C e).X.x := fun e => ((argumentInProof_3 e).verts.frame ()).2
  have pointSubmoduleDistinct : ∀ e : E, (C e).X.x ≠ 0 := by
    intro e h0
    have := (C e).line.inf 0
    rw [map_zero, sub_zero, h0, PlaceImpl.valuationEqWithZero] at this
    simp at this
  have logHeightBound : ∀ (e : E) (c0 : Ω), M.par e.1 * M.par (S.topInProof e.1) = algebraMap Ω F c0 → b.1 (c0 / c e.1) < 1 := by
    intro e c0 h0
    have hb0Impl : b.1 (c e.1) ≠ 0 := (map_ne_zero _).mpr (hc e)
    have h1 : b.1 c0 = M.v (S.topInProof e.1).1 (M.par e.1) * M.v (S.topInProof e.1).1 (M.par (S.topInProof e.1)) := by
      rw [← hM.ext (S.topInProof e.1).1 c0, ← h0, map_mul]
    have h2 : M.v (S.topInProof e.1).1 (M.par (S.topInProof e.1)) ≤ 1 := (hM.par (S.topInProof e.1)).1.2.1
    have h3 := (argumentInProof_3 e).idealMembership.2 (hE _ e.2).1
    have h4 : b.1 c0 < b.1 (c e.1) := by
      rw [h1]
      calc _ ≤ M.v (S.topInProof e.1).1 (M.par e.1) * 1 := by gcongr
        _ = _ := mul_one _
        _ < _ := h3
    rw [map_div₀]
    exact (div_lt_one (pos_iff_ne_zero.mpr hb0Impl)).mpr h4
  intro β'
  rcases enumInProof.cases β' with ⟨β, rfl⟩ | ⟨e, l, rfl⟩
  · have hpo : p (S.toLexIdentity C β) = M.par β := enumInProof.toLexIdentity β
    by_cases h : β ∈ E
    · let e : E := ⟨β, h⟩
      have key : I.topPos.topInProof (S.toLexIdentity C β) = S.placeInlInr C e none := I.head e
      have hs : ∀ x, (M.isIntegralAdjoin I sp p).Over x (S.toLexIdentity C β) → M.Over x β := by
        intro x hx
        have h2 : (M.isIntegralAdjoin I sp p).Over x (S.placeInlInr C e none) := by
          rw [← key]
          rcases hx with h3 | h3
          · exact Or.inr (h3.trans (I.topPos.hTopIdentity _).symm)
          · exact Or.inl h3
        exact ((enumInProof.cut e none x).1 h2).1
      refine ⟨⟨fun x hx => ?_, ?_, ?_⟩, ?_, fun _ => ?_⟩
      · show x.oneLeFinrank 0 (p (S.toLexIdentity C β))
        rw [hpo]
        exact (hM.par β).1.1 x (hs x hx)
      · show M.v β.1 (p (S.toLexIdentity C β)) ≤ 1
        rw [hpo]
        exact (hM.par β).1.2.1
      · rw [key]
        show (C e).m (p (S.toLexIdentity C β)) ≤ 1
        rw [hpo]
        exact (argumentInProof_3 e).mid.2 _ (hM.par β).1
      · show β.2.valuationIdentity (M.red β.1 (p (S.toLexIdentity C β))) = 1
        rw [hpo]
        exact (hM.par β).2.1
      · refine ⟨c β, hc e, (argumentInProof_3 e).idealMembership.1, ?_⟩
        rw [key]
        show p (S.toLexIdentity C β) * p (S.placeInlInr C e none) = _
        rw [hpo, enumInProof.inf e, (argumentInProof_3 e).coord]
        show M.par β * (M.par β / algebraMap Ω F (c β))⁻¹ = algebraMap Ω F (c β)
        have := hParDistinct β (hE β h).1
        have : algebraMap Ω F (c β) ≠ 0 := hCNotMemAdjoin e
        field_simp
    · by_cases h' : S.topInProof β ∈ E
      · let e : E := ⟨S.topInProof β, h'⟩
        have key : I.topPos.topInProof (S.toLexIdentity C β) = S.placeInlInr C e (some 0) := by
          have t := I.tail e
          simp only [e, S.hTopIdentity] at t
          exact t
        have hs : ∀ x, (M.isIntegralAdjoin I sp p).Over x (S.toLexIdentity C β) → M.Over x β := by
          intro x hx
          have h2 : (M.isIntegralAdjoin I sp p).Over x (S.placeInlInr C e (some 0)) := by
            rw [← key]
            rcases hx with h3 | h3
            · exact Or.inr (h3.trans (I.topPos.hTopIdentity _).symm)
            · exact Or.inl h3
          exact M.overIff.mp ((enumInProof.cut e (some 0) x).1 h2).1
        have hn : β ∈ S.rangeBound := hRangeBoundIdentity_2 β (hE _ h').1
        refine ⟨⟨fun x hx => ?_, ?_, ?_⟩, ?_, fun _ => ?_⟩
        · show x.oneLeFinrank 0 (p (S.toLexIdentity C β))
          rw [hpo]
          exact (hM.par β).1.1 x (hs x hx)
        · show M.v β.1 (p (S.toLexIdentity C β)) ≤ 1
          rw [hpo]
          exact (hM.par β).1.2.1
        · rw [key]
          show (C e).m (p (S.toLexIdentity C β)) ≤ 1
          rw [hpo]
          exact (argumentInProof_3 e).mid.2 _ (by rw [M.topIdentity_4]; exact (hM.par β).1)
        · show β.2.valuationIdentity (M.red β.1 (p (S.toLexIdentity C β))) = 1
          rw [hpo]
          exact (hM.par β).2.1
        · obtain ⟨c0, hc0, -, h0⟩ := (hM.par β).2.2 hn
          have h0Impl : M.par e.1 * M.par (S.topInProof e.1) = algebraMap Ω F c0 := by
            show M.par (S.topInProof β) * M.par (S.topInProof (S.topInProof β)) = _
            rw [S.hTopIdentity, mul_comm]
            exact h0
          refine ⟨c0 / c e.1, div_ne_zero hc0 (hc e), logHeightBound e c0 h0Impl, ?_⟩
          rw [key]
          show p (S.toLexIdentity C β) * p (S.placeInlInr C e (some 0)) = _
          rw [hpo, enumInProof.fin e 0, map_zero, map_zero, sub_zero, (argumentInProof_3 e).coord, map_div₀, ← mul_div_assoc]
          show M.par β * M.par (S.topInProof β) / _ = _
          rw [h0]
      · have key : I.topPos.topInProof (S.toLexIdentity C β) = S.toLexIdentity C (S.topInProof β) := I.keep β h h'
        refine ⟨⟨fun x hx => ?_, ?_, ?_⟩, ?_, fun hn => ?_⟩
        · show x.oneLeFinrank 0 (p (S.toLexIdentity C β))
          rw [hpo]
          exact (hM.par β).1.1 x ((enumInProof.keep β h h' x).1 hx)
        · show M.v β.1 (p (S.toLexIdentity C β)) ≤ 1
          rw [hpo]
          exact (hM.par β).1.2.1
        · rw [key]
          show M.v (S.topInProof β).1 (p (S.toLexIdentity C β)) ≤ 1
          rw [hpo]
          exact (hM.par β).1.2.2
        · show β.2.valuationIdentity (M.red β.1 (p (S.toLexIdentity C β))) = 1
          rw [hpo]
          exact (hM.par β).2.1
        · obtain ⟨c0, hc0, hb0Impl, h0⟩ := (hM.par β).2.2 ((enumInProof.nodes.1 β).1 hn)
          refine ⟨c0, hc0, hb0Impl, ?_⟩
          rw [key]
          show p (S.toLexIdentity C β) * p (S.toLexIdentity C (S.topInProof β)) = _
          rw [hpo, enumInProof.toLexIdentity]
          exact h0
  ·
    have hn := (hE _ e.2).1
    have mvPolynomialEval_42 : ∀ l' : L, (C e).m ((C e).z - algebraMap Ω F (algebraMap L Ω l')) ≤ 1 := by
      intro l'
      rw [(argumentInProof_3 e).coord, ((argumentInProof_3 e).mid.1 _).2]
      exact max_le le_rfl (b.algebraMapLeOne_2 l')
    have hByIdentity_675 : ∀ x, M.Over x e.1 → x.oneLeFinrank 0 (C e).z := by
      intro x hx
      have h1 : (C e).z = algebraMap Ω F (c e.1)⁻¹ * M.par e.1 := by
        rw [(argumentInProof_3 e).coord, div_eq_mul_inv, ← map_inv₀, mul_comm]
      rw [h1]
      have := x.algebraMapInProof_3 hMul (x.algebraMapInProof_4 hK (c e.1)⁻¹) ((hM.par e.1).1.1 x hx)
      rwa [zero_add] at this
    rcases l with _ | l'
    ·
      have key : I.topPos.topInProof (S.placeInlInr C e none) = S.toLexIdentity C e.1 := by
        show I.topInProof (S.placeInlInr C e none) = S.toLexIdentity C e.1
        rw [← I.head e, I.hTopIdentity]
      have hpn : p (S.placeInlInr C e none) = (C e).z⁻¹ := enumInProof.inf e
      have sumEqOne_4 : (C e).z⁻¹ = algebraMap Ω F (c e.1) * (M.par e.1)⁻¹ := by
        rw [(argumentInProof_3 e).coord, inv_div, div_eq_mul_inv]
      refine ⟨⟨fun x hx => ?_, ?_, ?_⟩, ?_, fun _ => ?_⟩
      · show x.oneLeFinrank 0 (p (S.placeInlInr C e none))
        obtain ⟨hx1, hx2⟩ := (enumInProof.cut e none x).1 hx
        have hout := ((argumentInProof_3 e).out x hx1).1 hx2
        have hgeImpl := (hM.par e.1).1.1 x hx1
        have hv0Impl : x.val (M.par e.1) ≠ 0 := by
          intro h0
          rw [h0, map_zero] at hout
          simp at hout
        have ho := (x.valuationIdentityIff_2 extInProof_5 (hParDistinct _ hn) hgeImpl).1 hv0Impl
        rw [hpn, sumEqOne_4]
        have := x.algebraMapInProof_3 hMul (x.algebraMapInProof_4 hK (c e.1)) (x.inrOrderIdentity extInProof_5 (hParDistinct _ hn) ho)
        rwa [zero_add] at this
      · show (C e).m (p (S.placeInlInr C e none)) ≤ 1
        rw [hpn, map_inv₀, mulRightInProof, inv_one]
      · rw [key]
        show M.v e.1.1 (p (S.placeInlInr C e none)) ≤ 1
        rw [hpn, sumEqOne_4, map_mul, map_inv₀, v1, inv_one, mul_one, hM.ext]
        exact (argumentInProof_3 e).idealMembership.1.le
      · show ((C e).pt none).valuationIdentity ((C e).red (p (S.placeInlInr C e none))) = 1
        rw [hpn]
        have := (argumentInProof_3 e).verts.redIdentity_2 (i := ()) (mulRightInProof e)
        change (C e).red (C e).z⁻¹ = ((C e).red (C e).z)⁻¹ at this
        rw [this, hRedEqVerts, PlaceImpl.orderIdentity _ hMul (pointSubmoduleDistinct e)]
        have h1 := (C e).line.inf 0
        rw [map_zero, sub_zero] at h1
        rw [h1]
        rfl
      · refine ⟨c e.1, hc e, (argumentInProof_3 e).idealMembership.1, ?_⟩
        rw [key]
        show p (S.placeInlInr C e none) * p (S.toLexIdentity C e.1) = _
        rw [hpn, enumInProof.toLexIdentity, (argumentInProof_3 e).coord]
        have := hParDistinct _ hn
        have := hCNotMemAdjoin e
        field_simp
    · by_cases hl : l' = 0
      · subst hl
        have key : I.topPos.topInProof (S.placeInlInr C e (some 0)) = S.toLexIdentity C (S.topInProof e.1) := by
          show I.topInProof (S.placeInlInr C e (some 0)) = S.toLexIdentity C (S.topInProof e.1)
          rw [← I.tail e, I.hTopIdentity]
        have hpn : p (S.placeInlInr C e (some 0)) = (C e).z := by
          rw [enumInProof.fin e 0, map_zero, map_zero, sub_zero]
        refine ⟨⟨fun x hx => ?_, ?_, ?_⟩, ?_, fun _ => ?_⟩
        · show x.oneLeFinrank 0 (p (S.placeInlInr C e (some 0)))
          rw [hpn]
          exact hByIdentity_675 x ((enumInProof.cut e (some 0) x).1 hx).1
        · show (C e).m (p (S.placeInlInr C e (some 0))) ≤ 1
          rw [hpn, mulRightInProof]
        · rw [key]
          show M.v (S.topInProof e.1).1 (p (S.placeInlInr C e (some 0))) ≤ 1
          rw [hpn, (argumentInProof_3 e).coord, map_div₀, hM.ext]
          have hb0Impl : b.1 (c e.1) ≠ 0 := (map_ne_zero _).mpr (hc e)
          exact ((div_lt_one (pos_iff_ne_zero.mpr hb0Impl)).mpr ((argumentInProof_3 e).idealMembership.2 hn)).le
        · show ((C e).pt (some 0)).valuationIdentity ((C e).red (p (S.placeInlInr C e (some 0)))) = 1
          rw [hpn, hRedEqVerts]
          have h1 := (C e).line.fin 0 0
          rw [map_zero, sub_zero, if_pos rfl] at h1
          exact h1
        · obtain ⟨c0, hc0, -, h0⟩ := (hM.par e.1).2.2 hn
          refine ⟨c0 / c e.1, div_ne_zero hc0 (hc e), logHeightBound e c0 h0, ?_⟩
          rw [key]
          show p (S.placeInlInr C e (some 0)) * p (S.toLexIdentity C (S.topInProof e.1)) = _
          rw [hpn, enumInProof.toLexIdentity, (argumentInProof_3 e).coord, map_div₀, div_mul_eq_mul_div, h0]
      · have hnn : S.placeInlInr C e (some l') ∉ I.topPos.rangeBound := fun hn' => by
          rcases (enumInProof.nodes.2 e (some l')).1 hn' with h3 | h3 <;> simp_all
        have hpn : p (S.placeInlInr C e (some l')) = (C e).z - algebraMap Ω F (algebraMap L Ω l') := enumInProof.fin e l'
        have key : I.topPos.topInProof (S.placeInlInr C e (some l')) = S.placeInlInr C e (some l') := I.free e l' hl
        refine ⟨⟨fun x hx => ?_, ?_, ?_⟩, ?_, fun hn' => absurd hn' hnn⟩
        · show x.oneLeFinrank 0 (p (S.placeInlInr C e (some l')))
          rw [hpn]
          exact x.subEqAddNeg hMul extInProof_5.addValuationWithTop (hByIdentity_675 x ((enumInProof.cut e (some l') x).1 hx).1)
            (x.algebraMapInProof_4 hK (algebraMap L Ω l'))
        · show (C e).m (p (S.placeInlInr C e (some l'))) ≤ 1
          rw [hpn]
          exact mvPolynomialEval_42 l'
        · rw [key]
          show (C e).m (p (S.placeInlInr C e (some l'))) ≤ 1
          rw [hpn]
          exact mvPolynomialEval_42 l'
        · show ((C e).pt (some l')).valuationIdentity ((C e).red (p (S.placeInlInr C e (some l')))) = 1
          have hc1 : (C e).m (algebraMap Ω F (algebraMap L Ω l')) ≤ 1 := by
            rw [(argumentInProof_3 e).verts.ext () _]
            exact b.algebraMapLeOne_2 l'
          have := (argumentInProof_3 e).verts.redIdentity (i := ()) (mulRightInProof e).le hc1
          change (C e).red ((C e).z - _) = (C e).red (C e).z - (C e).red _ at this
          rw [hpn, this, hRedEqVerts]
          have h2 := (argumentInProof_3 e).verts.polynomialIdentityEqAlgebraMap () l'
          change (C e).red _ = _ at h2
          rw [h2]
          have h1 := (C e).line.fin l' l'
          rw [if_pos rfl] at h1
          exact h1

end Arithmetic.FunctionFieldCurves.SkelParTheory
