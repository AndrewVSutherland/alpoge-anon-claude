import P.ArithmeticMiyaokaYau.BranchFrames.Tangent2
import P.ArithmeticMiyaokaYau.BranchFrames.AuxNatCast

noncomputable section

namespace Arithmetic.Parshin.DataImpl

open Module FunctionFieldCurves IntermediateField SpecialisationHeights UnivFilterCondition Filter DynamicalSetting Val
open scoped Classical NNReal

theorem matrixNeZero_41 {k : Type} [Field k] {r : ℕ} {M : Fin r → Fin r → k} (h : ∀ i j, M i j = if i = j then 1 else 0) :
    (Matrix.of M).det ≠ 0 := by
  have : Matrix.of M = 1 := by
    ext i j
    rw [Matrix.of_apply, h, Matrix.one_apply]
  rw [this, Matrix.det_one]
  exact one_ne_zero

theorem ultrafilterEventuallyExistsIff : MvPolynomialCardCarrierCondition := by
  intro cl sp finsuppAntidiagIffDegree I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hl g n₀ n₁ N L z s b X e hf
  obtain ⟨j, hj⟩ := Ultrafilter.eventually_exists_iff.mp (hf.mono fun _ h => h.x)
  obtain ⟨⟨l, l'⟩, hle, hx⟩ := (Ultrafilter.eventually_exists_mem_iff (Set.finite_Iic (N, N))).mp
    (hj.mono fun i h => by
      obtain ⟨l, l', h1, h2, h3⟩ := h
      exact (⟨(l, l'), ⟨h1, h2⟩, h3⟩ : ∃ x ∈ Set.Iic (N, N), (X i).x = x.2 + (Φ i (z j) - x.1)⁻¹))
  have hX' : ∀ᶠ i in U, (X i).x = Φ i (l' + (z j - l)⁻¹) := by
    filter_upwards [hx, castInProof_7 hl (z j) l l'] with i h1 h2
    rw [h1, h2]
  obtain ⟨D, hD⟩ := cl.frameCondition k₀ F₀ (l' + (z j - l)⁻¹) fun c hc => by
    obtain ⟨i, h1, h2⟩ := (hX'.and (hl.comm c)).exists
    exact algebraMapDistinct_3 (X i) _ (by rw [h1, hc, h2])
  let X₀ : Frame k₀ F₀ := ⟨_, D, hD⟩
  have hX : ∀ᶠ i in U, (X i).x = Φ i X₀.x := hX'
  obtain ⟨σ, hσ⟩ := sp.maximalIdealEqLog I U k₀ F₀ k F φ Φ hl
  obtain ⟨i₀, a1, a2, a3, a4Impl, ackBound_2⟩ := (hf.and <| (sp.canon I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ).2.2.and <|
    (sp.leadingInProof_3 I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ s b).1.and <| (totalDegreeBound_4 sp hl hX).and hl.const.aevalIff).exists
  have hg : genusImpl k₀ F₀ = g := a2.symm.trans a1.genusImpl
  have hb : AnalyticOnNhdSubfieldCondition X₀ b := a3.mp a1.branch
  have mm := (sp.prodEqCard I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ).2.1 z
  have key (w : ℕ) : ∃ e₀ : Fin (dim g w) → F₀, w ∈ toNNRealIdentity n₀ n₁ → (BijectiveOfRealCondition X₀ w e₀ ∧
      ∃ J : Fin (dim g w) → ℕ × ℕ × ℕ, (∀ j, J j ≤ (N, N, N) ∧ ((J j).1 : k₀) ∉ Set.range b) ∧
        ∀ i j, schemeSetting X₀ z (J j) (e₀ i) = if i = j then 1 else 0) ∧ ∀ᶠ i in U, ∀ j, e i w j = Φ i (e₀ j) := by
    by_cases hw : w ∈ toNNRealIdentity n₀ n₁
    swap
    · exact ⟨0, fun h => absurd h hw⟩
    have h2 := (addBound_45 a1.low.2.1 a1.low.2.2 hw).1
    have arrGt := sp.formsImpl I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ w
    obtain ⟨J, hJImpl, hJ'⟩ := (Ultrafilter.eventually_exists_mem_iff
      (Set.finite_Iic fun _ : Fin (dim g w) => (N, N, N))).mp (hf.mono fun i h => by
        obtain ⟨J, h1, h2⟩ := (h.basis w hw).2
        exact (⟨J, fun j => (h1 j).1, fun j => (h1 j).2, h2⟩ : ∃ J ∈ Set.Iic fun _ : Fin (dim g w) => (N, N, N),
          (∀ j, ((J j).1 : k) ∉ Set.range fun j => φ i (b j)) ∧
            ∀ a j, schemeSetting (X i) (fun j => Φ i (z j)) (J j) (e i w a) = if a = j then 1 else 0))
    have hm := (hf.and hJ').mono fun i h => (finsuppAntidiagIffDegree k (F i) (X i) s _ h.1.branch (fun j => Φ i (z j)) w _ (e i w)
      (h.1.basis w hw).1).2 J h.2.1 (matrixNeZero_41 h.2.2)
    obtain ⟨f, hf₀⟩ := (submoduleEqLinearMap sp X₀ hg a1.low.1).2 w h2
    obtain ⟨i₁, b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow, phiInProof, phiInProof_2⟩ := (hJ'.and <| hm.and <|
      (eventually_all.mpr fun j => rangeFilterUpwards hl.const b (J j).1).and <|
      (arrGt.2 (hg ▸ a1.low.1) (by omega) _ _ hf₀).and <| hl.const.aevalIff.and <|
      (hl.const.det (Matrix.of fun i j => schemeSetting X₀ z (J j) (f i))).and
      (eventually_all.mpr fun a => eventually_all.mpr fun j => mm (J j) (f a))).exists
    have hoff (j) := (b3Impl j).mp (b1Impl.1 j)
    obtain ⟨⟨e₀, c1, c2⟩, -⟩ := (finsuppAntidiagIffDegree k₀ F₀ X₀ s b hb z w _ f hf₀).2 J hoff fun h0 => b2Impl.2.1 _ b4Impl (by
      rw [h0, pointSubmoduleLePow] at phiInProof
      simp only [phiInProof_2]
      exact phiInProof.symm)
    refine ⟨e₀, fun _ => ⟨⟨c1, J, fun j => ⟨hJImpl j, hoff j⟩, c2⟩, ?_⟩⟩
    filter_upwards [hf, hJ', hm, filterUpwardsAevalIff hl.const, eventually_all.mpr fun a => arrGt.1 _ (BijectiveOfRealCondition.zModIff c1 a),
      eventually_all.mpr fun a => eventually_all.mpr fun j => mm (J j) (e₀ a)] with i d1 d2 d3 mulLePow valuationIdentity_8 valueEqZero_18 a
    exact d3.2.2 _ (BijectiveOfRealCondition.zModIff (d1.basis w hw).1 a) _ (valuationIdentity_8 a) fun j => by rw [d2.2, valueEqZero_18, c2, mulLePow]
  choose e₀ he using key
  refine ⟨X₀, e₀, ⟨a1.low, hg, ⟨j, l, l', hle.1, hle.2, rfl⟩, hb, fun i h => a1.ne i (by rw [h, ackBound_2]), ⟨?_, a1.valuationBound_2.2⟩,
    fun w hw => (he w hw).1⟩, hX.and ((eventually_all_finset _).mpr fun w hw => (he w hw).2)⟩
  have := a1.valuationBound_2.1
  rwa [AtTopMeasureCondition, a4Impl] at this

end Arithmetic.Parshin.DataImpl
