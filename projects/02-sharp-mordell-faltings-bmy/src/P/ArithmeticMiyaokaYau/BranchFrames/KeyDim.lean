import P.ArithmeticMiyaokaYau.BranchFrames.Tangent2
import P.ArithmeticMiyaokaYau.BranchFrames.AuxNatCast

noncomputable section

namespace Arithmetic.Parshin.DataImpl

open Module FunctionFieldCurves IntermediateField SpecialisationHeights UnivFilterCondition Filter DynamicalSetting Val
open scoped Classical NNReal

theorem keyDim : AppendCondition := by
  intro sp ch finsuppAntidiagIffDegree k K _ _ _ _ z g n₀ n₁ hz hg h2 h₀ h₁
  obtain ⟨j, l, l', X, s, b, hx, hb, hex, hNeInProof⟩ := ch k K z hz
  have key (w : ℕ) : ∃ (e : Fin (dim g w) → K) (J : Fin (dim g w) → ℕ × ℕ × ℕ) (N : ℕ), 2 ≤ w → BijectiveOfRealCondition X w e ∧
      (∀ j, J j ≤ (N, N, N) ∧ ((J j).1 : k) ∉ Set.range b) ∧ ∀ i j, schemeSetting X z (J j) (e i) = if i = j then 1 else 0 := by
    by_cases hw : 2 ≤ w
    swap
    · exact ⟨0, 0, 0, fun h => absurd h hw⟩
    obtain ⟨f, hf⟩ := (submoduleEqLinearMap sp X (hg X) h2).2 w hw
    obtain ⟨m1, prodEqMul⟩ := finsuppAntidiagIffDegree k K X s b hb z w _ f hf
    obtain ⟨J, h3, h4⟩ := m1 hz
    obtain ⟨⟨e, h5, h6Impl⟩, -⟩ := prodEqMul J h3 h4
    refine ⟨e, J, Finset.univ.sup fun j => (J j).1 + (J j).2.1 + (J j).2.2, fun _ => ⟨h5, fun j => ⟨?_, h3 j⟩, h6Impl⟩⟩
    have := Finset.le_sup (f := fun j => (J j).1 + (J j).2.1 + (J j).2.2) (Finset.mem_univ j)
    exact ⟨le_trans (by omega) this, le_trans (by omega) this, le_trans (by omega) this⟩
  choose e J N he using key
  refine ⟨l + l' + (s * (2 * n₀ + n₁ + 1) * asIdealEqP X + s + asIdealEqP X) + (toNNRealIdentity n₀ n₁).sup N, _, X, s, b, e, hex,
    ⟨h2, h₀, h₁⟩, hg X, ⟨j, l, l', by omega, by omega, hx⟩, hb, hNeInProof, ⟨le_rfl, by omega⟩, fun w hw => ?_⟩
  obtain ⟨a1, a2, a3⟩ := he w (addBound_45 h₀ h₁ hw).1
  have := (Finset.le_sup (f := N) hw).trans (Nat.le_add_left _ (l + l' + (s * (2 * n₀ + n₁ + 1) * asIdealEqP X + s + asIdealEqP X)))
  exact ⟨a1, J w, fun j => ⟨(a2 j).1.trans ⟨this, this, this⟩, (a2 j).2⟩, a3⟩

end Arithmetic.Parshin.DataImpl
