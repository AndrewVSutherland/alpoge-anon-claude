module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.RegAt

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open MvPolynomial

variable {ι T F : Type} [Field F] {x : ι → F} {w : ι → MvPowerSeries T F}

theorem regAtAlgebraMap (c : F) :
    RegAt x w (algebraMap F (MvPowerSeries T F) c) :=
  ⟨C c, 1, by simp, by simp⟩

theorem regAt (i : ι) : RegAt x w (w i) :=
  ⟨X i, 1, by simp, by simp⟩

theorem RegAt.add {f f' : MvPowerSeries T F} (hf : RegAt x w f)
    (hf' : RegAt x w f') : RegAt x w (f + f') := by
  obtain ⟨G, H, hH, h⟩ := hf
  obtain ⟨G', H', hHImpl, h'⟩ := hf'
  refine ⟨G * H' + G' * H, H * H', by simp [hH, hHImpl], ?_⟩
  simp only [map_add, map_mul, ← h, ← h']
  ring

theorem RegAt.mul {f f' : MvPowerSeries T F} (hf : RegAt x w f)
    (hf' : RegAt x w f') : RegAt x w (f * f') := by
  obtain ⟨G, H, hH, h⟩ := hf
  obtain ⟨G', H', hHImpl, h'⟩ := hf'
  refine ⟨G * G', H * H', by simp [hH, hHImpl], ?_⟩
  simp only [map_mul, ← h, ← h']
  ring

theorem RegAt.existsCharZeroIsAlgClosed {f : MvPowerSeries T F} (hf : RegAt x w f) :
    RegAt x w (-f) := by
  obtain ⟨G, H, hH, h⟩ := hf
  exact ⟨-G, H, hH, by rw [map_neg, ← h, neg_mul]⟩

private theorem powerSeriesEqMvPolynomial_2 (hw : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (P : MvPolynomial ι F) : MvPowerSeries.constantCoeff (aeval w P) = eval x P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [MvPowerSeries.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, hw]

theorem mvPowerSeriesEqEval (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    {f : MvPowerSeries T F} {G H : MvPolynomial ι F} (h : f * aeval w H = aeval w G) :
    MvPowerSeries.constantCoeff f * eval x H = eval x G := by
  have := congrArg MvPowerSeries.constantCoeff h
  rwa [map_mul, powerSeriesEqMvPolynomial_2 hw0, powerSeriesEqMvPolynomial_2 hw0] at this

theorem RegAt.fderivIdentity (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    {f : MvPowerSeries T F} (hf : RegAt x w f) (h : MvPowerSeries.constantCoeff f ≠ 0) :
    RegAt x w f⁻¹ := by
  obtain ⟨G, H, hH, hGH⟩ := hf
  refine ⟨H, G, ?_, ?_⟩
  · rw [← mvPowerSeriesEqEval hw0 hGH]
    exact mul_ne_zero h hH
  · rw [← hGH, ← mul_assoc, MvPowerSeries.inv_mul_cancel f h, one_mul]

variable (x w) in
def subalgebraMvPowerSeries : Subalgebra F (MvPowerSeries T F) where
  carrier := {f | RegAt x w f}
  mul_mem' := fun hf hf' => RegAt.mul hf hf'
  add_mem' := fun hf hf' => RegAt.add hf hf'
  algebraMap_mem' := regAtAlgebraMap

theorem regAtIff {f : MvPowerSeries T F} :
    f ∈ subalgebraMvPowerSeries x w ↔ RegAt x w f :=
  Iff.rfl

end Corollaries.GeneratedCotangent
