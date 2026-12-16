import P.FunctionFieldValuations.ProperModelCharts.ExistsLift3

noncomputable section
namespace Arithmetic.FunctionFieldValuations
open AlgebraicFunctionFields.V Polynomial SmoothCurve CategoryTheory AlgebraicGeometry KaehlerDifferential QuotientMapSurjectiveStalkFunctionTheory

theorem posEtaleCoordinates (h : ProjectiveDataProjectiveData) : FunctionFieldBaseCondition := by
  intro K L _ _ _ _ _ _ m Q d k A S _ pos
  let w : EtaleCoordinates K L m → L := fun c => d c.φ / c.val (derivative c.G)
  have good : ∀ j ∈ A.J, ∀ b, ∀ c ∈ (A.Δ j).valuationConditionIff b, c.ValuationCondition (natDegreeLtDerivative A.ρ j) Q ∧ d c.φ ≠ 0 ∧ w c ≠ 0 ∧
      ∀ y, c.ring (natDegreeLtDerivative A.ρ j) ≤ S.X.idealMvPowerSeries y → ArithmeticCondition_273 (c.ring (natDegreeLtDerivative A.ρ j)) (S.X.idealMvPowerSeries y) := fun j hj b c hc => by
    obtain ⟨e, g, -, i, u⟩ := (A.good j hj).chartImpl b c hc
    have n : d c.φ ≠ 0 := fun z => u.1 (by simp [EtaleCoordinates.valuationBound_8, z, pos.ne'])
    refine ⟨g, n, div_ne_zero n (h.univErase_3 K L m Q _ c g).2.1, fun y le => ?_⟩
    have le' : (A.Δ j).ring (natDegreeLtDerivative A.ρ j) b ≤ c.ring (natDegreeLtDerivative A.ρ j) :=
      genBound.2 ⟨fun _ => algebraMapMemGen, Set.range_subset_iff.2 i⟩
    have hU := (S.chartImpl j hj).2.1 b
    exact (presheafAlgebraSectionStalk hU ((hU.2.2.2 y).2 (le'.trans le))).mono le' le
  have cmp : ∀ j ∈ A.J, ∀ b, ∀ c ∈ (A.Δ j).valuationConditionIff b, ∀ j' ∈ A.J, ∀ b', ∀ c' ∈ (A.Δ j').valuationConditionIff b', ∀ y,
      c.ring (natDegreeLtDerivative A.ρ j) ≤ S.X.idealMvPowerSeries y → c'.ring (natDegreeLtDerivative A.ρ j') ≤ S.X.idealMvPowerSeries y → SubringCondition_4 (S.X.idealMvPowerSeries y) (w c / w c') :=
    fun j hj b c hc j' hj' b' c' hc' y le le' => by
      obtain ⟨g, n, z, l⟩ := good j hj b c hc
      obtain ⟨g', n', z', l'⟩ := good j' hj' b' c' hc'
      exact ⟨div_ne_zero z z', existsFieldFunctionField h.univErase_3 h.coordBlowupChartRing g g' (l y le) (l' y le') d n',
        inv_div (w c) (w c') ▸ existsFieldFunctionField h.univErase_3 h.coordBlowupChartRing g' g (l' y le') (l y le) d n⟩
  choose j hj b c hc O mem le chartImpl using S.iteratedPreimage
  have on : ∀ y, ∀ z ∈ O y, (c y).ring (natDegreeLtDerivative A.ρ (j y)) ≤ S.X.idealMvPowerSeries z := fun y z => ((chartImpl y).2.2.2 z).1
  obtain ⟨f, -, efImpl⟩ := on (genericPoint _) _ (mem _) (genMembership (.inl rfl))
  have ne : d (S.X.ι f) ≠ 0 := efImpl ▸ (good _ (hj _) _ _ (hc _)).2.1
  have ex : ∀ y, ∃ e, IsNodalChart S.π (O y) (e • D _ _ f) ∧
      SubringCondition_4 ((c y).ring (natDegreeLtDerivative A.ρ (j y))) (d (S.X.ι f) * S.X.ι e / w (c y)) := fun y => by
    obtain ⟨g, n, -⟩ := good _ (hj y) _ _ (hc y)
    obtain ⟨⟨δ, h₁, h₂, u⟩, -⟩ := h.coordBlowupChartRing K L m Q _ _ g
    have u' := u ⟨_, genMembership (.inl rfl)⟩ rfl
    obtain ⟨hV, -, sup⟩ := S.chartImpl _ (hj y)
    obtain ⟨e, e₁, e₂⟩ := mulIdentity_629 S hV (chartImpl y) ((le y).trans (by rw [sup]; cases b y <;> simp)) h₁ h₂ _
      (div_ne_zero_iff.1 u'.1).1 f ne
    refine ⟨e, e₁, ?_⟩
    convert xDistinct u' using 1
    rw [e₂]
    simp only [w]
    field_simp
  choose e nodal unit using ex
  have mat : S.OriginValueCondition (d (S.X.ι f)) e w := fun j' hj' b' c' hc' y le' => by
    convert mulNeZeroMulMem (divMulDivCancel (unit y) (on y y (mem y)))
      (cmp _ (hj y) _ _ (hc y) j' hj' b' c' hc' y (on y y (mem y)) le') using 1
    rw [div_mul_div_cancel₀ (good _ (hj y) _ _ (hc y)).2.2.1]
  refine ⟨D _ _ f, e, d (S.X.ι f), fun z => ne ?_, fun y => ⟨O y, e y, mem y, nodal y, fun z hz => ?_⟩, mat⟩
  · obtain ⟨l, l₁, l₂⟩ := exists_liftImpl S
    rw [← l₂, z, ← zero_smul S.X.X.functionField (0 : Ω[S.X.X.functionField⁄Base S.π]), l₁, map_zero, zero_mul]
  · rw [← valuationIffCoeff, map_div₀]
    convert mulNeZeroMulMem (divMulDivCancel (unit y) (on y z hz)) (xDistinct (mat _ (hj y) _ _ (hc y) z (on y z hz))) using 1
    have := (good _ (hj y) _ _ (hc y)).2.2.1
    field_simp

end Arithmetic.FunctionFieldValuations
