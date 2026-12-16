module
public import P.EllipticGaloisImages.LargeImageFrames.JInvDistinct
public import P.EllipticGaloisImages.FrameGaloisAction.EquivFieldRangeDetConj
public import P.EllipticGaloisImages.FrameGaloisAction.ExistsZModConditionZMod
public import P.EllipticGaloisImages.FrameGaloisAction.ExistsHeightOneSpectrumVAdd
public import P.EllipticGaloisImages.WeierstrassPFunction.VAddEqZero

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

theorem hjXIdentity : NumberFieldWeierstrassCurveCondition_39 := by
  intro B hB F _ _ W p d _ L _ _ f a b hred hd hp hpB hab hcar
  obtain ⟨hΔ, hcmImpl, intermediateFieldAdjoin_55, -⟩ := hred
  have hj := jInvNeZero hΔ hcmImpl
  have hj' := jInvDistinct hΔ hcmImpl
  obtain ⟨X₀, hValuationIdentity_3, hgen⟩ :=
    xIdentity_86 (fun _ hα => nIdentity_17 f hΔ hcmImpl a hα) hcar
  have hdetImpl := detLePow hB f hΔ hcmImpl hd a b hValuationIdentity_3 hgen
  have hpos : 0 < X₀.det := hValuationIdentity_3.1
  have hn : 1000 * X₀.det < p := by
    have : ((1000 * B (60 * d ^ 2) : ℕ) : ℤ) < p := by exact_mod_cast hpB
    push_cast at this
    linarith
  have hmapImpl : (X₀.map ((↑) : ℤ → ZMod p)).det = ((X₀.det : ℤ) : ZMod p) := by
    rw [show X₀.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix X₀ from rfl,
      ← RingHom.map_det]
    rfl
  have hY : (X₀.map ((↑) : ℤ → ZMod p)).det ≠ 0 := by
    rw [hmapImpl]
    intro h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    have := Int.le_of_dvd hpos h
    linarith
  obtain ⟨M, hM0Impl, hMp, hM⟩ :=
    existsHeightOneSpectrumVAdd f intermediateFieldAdjoin_55 hp a b hab hValuationIdentity_3 hn
  refine ⟨X₀, X₀.map ((↑) : ℤ → ZMod p), M, rfl, hgen, hY,
    zMod_186 hB f hΔ hj hj' hcmImpl hd hp hpB a b hValuationIdentity_3 hgen hY, hM0Impl, hMp, ?_⟩
  intro w s hw hValuationLeOne_2 hs hsab
  refine ⟨hM w s hw hValuationLeOne_2 hs hsab, ?_⟩
  have vAdd_7 : vAdd w (6 * p : L) = 0 := by
    have h := vAddEqZero_8 (w := w) (x := 6 * p) (y := M) hM0Impl.ne'
      (by push_cast; exact hw)
    push_cast at h
    exact h
  exact existsZModConditionZMod hB f hΔ hj hj' hcmImpl hd hp hpB a b hValuationIdentity_3 hgen w s vAdd_7 hValuationLeOne_2 hs hsab

end Corollaries.LargeModPImage
