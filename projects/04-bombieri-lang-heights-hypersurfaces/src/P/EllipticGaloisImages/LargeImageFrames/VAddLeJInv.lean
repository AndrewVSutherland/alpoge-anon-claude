module
public import P.EllipticGaloisImages.LargeImageFrames.Frame
import P.EllipticGaloisImages.LargeImageFrames.TEqOne
import P.EllipticGaloisImages.LargeImageFrames.ValuationLeOne
import P.EllipticGaloisImages.LargeImageFrames.JInvDistinct
import P.EllipticGaloisImages.LargeImageFrames.FinrankBound
import P.EllipticGaloisImages.LargeImageFrames.CardLeFinrank
import P.DiophantineApplications.SuperellipticHeights.LogBound

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical
private lemma valuationLeOne_95 {L : Type} [Field L] [NumberField L]
    {w : HeightOneSpectrum (𝓞 L)} {x : L} (h : 0 ≤ vAdd w x) : w.valuation L x ≤ 1 := by
  have h' : WithZero.log (w.valuation L x) ≤ 0 := by
    unfold vAdd at h
    linarith
  simpa using WithZero.le_exp_of_log_le h'

private lemma vAddPos {L : Type} [Field L] [NumberField L]
    {w : HeightOneSpectrum (𝓞 L)} {x : L} (hx : x ≠ 0) (h : w.valuation L x < 1) :
    0 < vAdd w x := by
  have hvImpl : w.valuation L x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hl : WithZero.log (w.valuation L x) < 0 :=
    (WithZero.log_lt_iff_lt_exp hvImpl).2 (by simpa using h)
  unfold vAdd
  omega

private lemma aEqB_53 {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    {x : F} (hx : IntermediateField.adjoin ℚ {x} = ⊤) {a b : F →+* L} (h : a x = b x) : a = b := by
  let e := (IntermediateField.topEquiv (F := ℚ) (E := F)).toAlgHom
  have key : a.toRatAlgHom.comp e = b.toRatAlgHom.comp e := by
    refine IntermediateField.algHom_ext_of_eq_adjoin ℚ hx.symm ?_
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact h
  ext y
  exact congrArg (fun φ => φ ⟨y, IntermediateField.mem_top⟩) key

private lemma vAddBound_10 {L : Type} [Field L] [NumberField L] (E : IntermediateField ℚ L)
    {w : HeightOneSpectrum (𝓞 L)} {l d : ℕ} (hl : l.Prime) (hE : finrank ℚ E ≤ d ^ 2) (hd : 0 < d)
    {y : L} (hy : y ∈ E) (hpos : 0 < vAdd w y) :
    (vAdd w (l : L) : ℝ) / d ^ 2 ≤ vAdd w y := by
  have h1 : (vAdd w (l : L) : ℝ) ≤ (finrank ℚ E : ℝ) * vAdd w y := by
    exact_mod_cast vAddLeFinrank_3 E hl hy hpos
  have h2 : (finrank ℚ E : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast hE
  have h3 : (0 : ℝ) < vAdd w y := by exact_mod_cast hpos
  have hd2Impl : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
  rw [div_le_iff₀ hd2Impl]
  nlinarith
theorem vAddLeJInv (hcompG : NumberFieldPrimeCondition_20) {F : Type} [Field F] [NumberField F]
    {W : WeierstrassCurve F} {p d : ℕ} [Fact p.Prime] {L : Type} [Field L] [NumberField L]
    (f : Frame W p L) (hW : IntermediateFieldAdjoinCondition_12 W p) (hd : finrank ℚ F ≤ d) (hp : 10 ^ 40 ≤ p)
    {a b : F →+* L} (hab : a ≠ b) {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (hψ : ψ.det ≠ 0)
    (measurableInProof_45 : NullConditionSupportedCondition ψ (f.τ a) (f.τ b)) (Z : Finset (HeightOneSpectrum (𝓞 L)))
    (r : HeightOneSpectrum (𝓞 L) → ℕ)
    (hZImpl : ∀ w ∈ Z, (r w).Prime ∧ w.valuation L (r w : L) < 1 ∧ vAdd w (6 * p : L) = 0 ∧
      0 ≤ vAdd w (a (jInv W)) ∧ ∃ s : L ≃ₐ[ℚ] L,
        (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) ∧ (s : L →+* L).comp a = b ∧
          ((f.S s a).adjugate * ψ).trace = 0) :
    (∑ w ∈ Z, (vAdd w (r w : L) : ℝ) * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤
      16 * 10 ^ 30 * d ^ 2 * (2 * ht (jInv W) + log p ^ 3) / (p : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨hΔ, hcmImpl, hadj, -⟩ := hW
  have hF : 0 < finrank ℚ F := Module.finrank_pos
  have hd0Impl : 0 < d := hF.trans_le hd
  have finiteDimensionalInProof_43 : finrank ℚ F ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left hd 2
  have hj0 := jInvNeZero hΔ hcmImpl
  have hInvariant := jInvDistinct hΔ hcmImpl
  have hJInvNeMapNeZero : a (jInv W) ≠ 0 := (map_ne_zero a).2 hj0
  have hJInvDistinct_2 : a (jInv W) ≠ 1728 := by
    intro h
    apply hInvariant
    apply a.injective
    rw [h, map_ofNat]
  have hbj0 : b (jInv W) ≠ 0 := (map_ne_zero b).2 hj0
  have hJInvDistinct_3 : b (jInv W) ≠ 1728 := by
    intro h
    apply hInvariant
    apply b.injective
    rw [h, map_ofNat]
  have hab' : a (jInv W) ≠ b (jInv W) := fun h => hab (aEqB_53 hadj h)
  have hG := hcompG L f.ι p ![f.τ a, f.τ b] ![a (jInv W), b (jInv W)] ![f.ξ a, f.ξ b] ψ Z
    (fun w => (vAdd w (r w : L) : ℝ) / d ^ 2) hp ?_ hab' hψ measurableInProof_45 ?_
  rotate_left
  · intro i
    fin_cases i
    · exact ⟨f.invariant a, hJInvNeMapNeZero, hJInvDistinct_2, f.hPeriodPairIdentity a⟩
    · exact ⟨f.invariant b, hbj0, hJInvDistinct_3, f.hPeriodPairIdentity b⟩
  · intro w hw
    obtain ⟨hr, hrv, h6Impl, hValuationLeOne_2, s, hs, hcomp, htrImpl⟩ := hZImpl w hw
    obtain ⟨E, haE, hEMembership, hE⟩ := finrankBound_61 a b (jInv W)
    have detFinThree_13 : finrank ℚ E ≤ d ^ 2 := hE.trans finiteDimensionalInProof_43
    have hbs : b (jInv W) = s (a (jInv W)) := by rw [← hcomp]; rfl
    have hint : w.valuation L (a (jInv W)) ≤ 1 := valuationLeOne_95 hValuationLeOne_2
    have hpos : 0 < vAdd w (a (jInv W) - b (jInv W)) := by
      refine vAddPos (sub_ne_zero.2 hab') ?_
      rw [← Valuation.map_neg, neg_sub, hbs]
      exact hs _ hint
    refine ⟨h6Impl, hValuationLeOne_2, ?_, ?_, ?_, ⟨f.S s a, ?_, htrImpl, ?_⟩⟩
    · have := vAddPos_3 (L := L) hr.ne_zero hrv
      have : (0 : ℝ) < vAdd w (r w : L) := by exact_mod_cast this
      positivity
    · exact vAddBound_10 E hr detFinThree_13 hd0Impl (sub_mem haE hEMembership) hpos
    · intro c hc hcpos
      have hMulLeJ : c ∈ E := by
        rcases hc with rfl | rfl
        · exact zero_mem E
        · simp
      exact vAddBound_10 E hr detFinThree_13 hd0Impl (sub_mem haE hMulLeJ) hcpos
    · exact tEqOne_3 f.root h6Impl hs (f.det s a)
    · intro k v hvImpl
      have hact := f.repIdentity_3 s a k v
      rw [hcomp] at hact
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← hact]
      exact hs _ (valuationLeOne_45 f.ι f.root h6Impl (f.invariant a) hValuationLeOne_2 hvImpl
        (f.hPeriodPairIdentity a k v))
  have addBoundCls : ht (a (jInv W)) = ht (jInv W) := by
    let := a.toAlgebra
    exact algebraMapIdentity_10 (jInv W)
  have htbImpl : ht (b (jInv W)) = ht (jInv W) := by
    let := b.toAlgebra
    exact algebraMapIdentity_10 (jInv W)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, addBoundCls, htbImpl] at hG
  set vAddLog_2 := ∑ w ∈ Z, (vAdd w (r w : L) : ℝ) * log (Ideal.absNorm w.asIdeal) with vAddLog
  have hsum : ∑ w ∈ Z, (vAdd w (r w : L) : ℝ) / d ^ 2 * log (Ideal.absNorm w.asIdeal) =
      vAddLog_2 / d ^ 2 := by
    rw [vAddLog, Finset.sum_div]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [hsum] at hG
  have hP : (0 : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ) := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  have hn : (0 : ℝ) < finrank ℚ L := by exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ L)
  have hD : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
  have key : vAddLog_2 / finrank ℚ L = (p : ℝ) ^ (1 / 4 : ℝ) / 4 * (vAddLog_2 / d ^ 2) / finrank ℚ L *
      (4 * d ^ 2 / (p : ℝ) ^ (1 / 4 : ℝ)) := by
    field_simp
  rw [key]
  calc _ ≤ 4 * 10 ^ 30 * (ht (jInv W) + ht (jInv W) + log p ^ 3) *
        (4 * d ^ 2 / (p : ℝ) ^ (1 / 4 : ℝ)) := by gcongr
    _ = _ := by ring

end Corollaries.LargeModPImage
