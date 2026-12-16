module
public import P.EllipticGaloisImages.LargeImageFrames.Frame
public import P.EllipticGaloisImages.QExpansionPrinciple.AlgebraMapJInv
public import P.EllipticGaloisImages.LargeImageFrames.RangeNatDegree
public import P.EllipticGaloisImages.LargeImageFrames.ZModEqMatrix
public import P.EllipticGaloisImages.LargeImageFrames.DistLeMvPolynomial
public import P.EllipticGaloisImages.LargeImageFrames.ContinuousAtMemRingHom
public import P.EllipticGaloisImages.LargeImageFrames.PowBound3
import P.EllipticGaloisImages.LargeImageFrames.PosHACardCondition

@[expose] public section

namespace Corollaries.LargeModPImage


open AbcStatement IsDedekindDomain NumberField Polynomial UpperHalfPlane Filter
open scoped MatrixGroups NNReal

section Helpers

variable {p : ℕ} [Fact p.Prime]

private lemma zModEqOne_32 (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := (Int.castRingHom (ZMod p)).map_det g.1
  rw [Matrix.SpecialLinearGroup.det_coe, map_one] at h
  exact h.symm

private lemma zMod_136 (g h : SL(2, ℤ)) :
    (g * h).1.map ((↑) : ℤ → ZMod p) = g.1.map ((↑) : ℤ → ZMod p) * h.1.map ((↑) : ℤ → ZMod p) := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  exact Matrix.map_mul (f := Int.castRingHom (ZMod p))

private lemma zModEqOne_30 (g : SL(2, ℤ)) :
    g.1.map ((↑) : ℤ → ZMod p) * g⁻¹.1.map ((↑) : ℤ → ZMod p) = 1 := by
  rw [← zMod_136, mul_inv_cancel]
  simp

private lemma zModEqA_9 (g : SL(2, ℤ)) (a : Fin 2 → ZMod p) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec a) = a := by
  rw [Matrix.mulVec_mulVec, zModEqOne_30, Matrix.one_mulVec]

private lemma zModNeZero_35 (g : SL(2, ℤ)) {a : Fin 2 → ZMod p} (ha : a ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec a ≠ 0 := fun h => ha (by
  have e := zModEqA_9 g⁻¹ a
  rw [inv_inv, h, Matrix.mulVec_zero] at e
  exact e.symm)

private lemma isPrimitiveRootZMod_3 :
    IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p) : ℂ) p := by
  have hpowImpl : ∀ l : ℕ, (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  refine IsPrimitiveRoot.iff_def _ _ |>.2 ⟨?_, fun l hl => ?_⟩
  · rw [hpowImpl, ZMod.natCast_self, AddChar.map_zero_eq_one]
  · rw [hpowImpl, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at hl
    exact (ZMod.natCast_eq_zero_iff l p).1 (ZMod.injective_stdAddChar hl)

private lemma xMemK_3 {M : Type} [Field M] {κ : M →+* ℂ} {ζ : M}
    (hζ : IsPrimitiveRoot ζ p) (K : Subfield ℂ) (hK : ∀ x : M, κ x ∈ K) :
    ∀ x ∈ subringInProof_6 p, x ∈ K := by
  have hκ : IsPrimitiveRoot (κ ζ) p := hζ.map_of_injective κ.injective
  obtain ⟨i, -, hi⟩ := hκ.eq_pow_of_pow_eq_one isPrimitiveRootZMod_3.pow_eq_one
  have hle : subringInProof_6 p ≤ K.toSubring := by
    refine Subring.closure_le.2 ?_
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    rw [hz, ← hi, ← map_pow]
    exact hK _
  exact fun x hx => hle hx

private lemma detIdentity_84 {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → subringInProof_6 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → subringInProof_6 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : RedAlgebraMapMapAlgebraMapOnFunData t N A r b β n m R)
    {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (hψ : ψ.det = t) (g h : SL(2, ℤ)) :
    ∃ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t ∧
      ∀ τ z : ℍ, R ψ (g • τ) (h • z) = R ψ' τ z := by
  have h₁ : (ψ * g.1.map ((↑) : ℤ → ZMod p)).det = t := by
    rw [Matrix.det_mul, zModEqOne_32, mul_one, hψ]
  have hd : (h⁻¹.1.map ((↑) : ℤ → ZMod p) * (ψ * g.1.map ((↑) : ℤ → ZMod p))).det = t := by
    rw [Matrix.det_mul, zModEqOne_32, one_mul, h₁]
  refine ⟨_, hd, fun τ z => ?_⟩
  rw [(hR.continuousPlaceEq ψ g h τ (h • z) hψ).2]
  have e := (hR.continuousPlaceEq _ g h τ z hd).1
  rwa [← Matrix.mul_assoc, zModEqOne_30, Matrix.one_mul] at e

end Helpers

theorem powBoundInProof_847 {L M : Type} [Field L] [NumberField L] [Field M]
    [NumberField M] [Algebra L M] [FiniteDimensional L M] [IsGalois L M] {p : ℕ} [Fact p.Prime]
    (hp : 10 ^ 40 ≤ p) {κ : M →+* ℂ} {ζ : M} (hζ : IsPrimitiveRoot ζ p) {W : WeierstrassCurve L}
    (hΔ : W.Δ ≠ 0) (P : NumberFieldMvPolynomialCondition L M W p κ ζ) {w'' : HeightOneSpectrum (𝓞 M)}
    {w : HeightOneSpectrum (𝓞 L)} (hwv : AsIdealComapCondition w'' w) (vAdd_7 : vAdd w (6 * p : L) = 0)
    {c : ℕ} (hc : c = 0 ∨ c = 1728) (hjc : w.valuation L (jInv W - c) < 1) (K : Subfield ℂ)
    (hK : ∀ x : M, κ x ∈ K) (v' : Valuation K ℝ≥0) (fIdentity : VAddCondition κ w'' K hK v')
    (fieldRangeInProof_5 : ZModPeriodPairCondition K p c) {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → subringInProof_6 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → subringInProof_6 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : RedAlgebraMapMapAlgebraMapOnFunData t N A r b β n m R)
    (ψ S : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (hS : S.det = 1)
    (htrImpl : (S.adjugate * ψ).trace = 0)
    (τ₀ τ₁ : ℍ) (γ₀ : SL(2, ℤ)) (isSymmInProof_32 : P.τ = γ₀ • τ₀) (hMulLeAdd : modularFormDiscriminant τ₀ ∈ K) (hj₁ : modularFormDiscriminant τ₁ ∈ K)
    (h0 : modularFormDiscriminant τ₁ ≠ 0) (h1728 : modularFormDiscriminant τ₁ ≠ 1728)
    (stepCondition_30 : ∀ k a, periodPair_2 k p a τ₀ ∈ K) (latticeInProof_19 : ∀ k a, periodPair_2 k p a τ₁ ∈ K)
    (hmatchImpl : ∀ k a, a ≠ 0 → v' (⟨_, latticeInProof_19 k (S.mulVec a)⟩ - ⟨_, stepCondition_30 k a⟩) < 1)
    (ε : ℝ≥0) (hε : 0 < ε) (hSubMemPow : ε ≤ 1) (ofComplexInProof_8 : v' (⟨_, hMulLeAdd⟩ - (c : K)) ≤ ε)
    (ofComplexInProof_9 : v' (⟨_, hj₁⟩ - (c : K)) ≤ ε)
    (e : ℕ) (hle : ∀ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t →
      AnalyticAt ℂ (fun z => R ψ' τ₀ (ofComplex z)) τ₁ ∧
        (e : ℕ∞) ≤ analyticOrderAt (fun z => R ψ' τ₀ (ofComplex z)) τ₁)
    (H : ℂ → ℂ) (hH : ContinuousAt H τ₁)
    (nhdsInProof : ∀ᶠ z in nhds (τ₁ : ℂ), R ψ τ₀ (ofComplex z) = (modularFormDiscriminant (ofComplex z) - modularFormDiscriminant τ₁) ^ e * H z)
    (hHK : H τ₁ ∈ K) :
    v' ⟨H τ₁, hHK⟩ ≤ ε ^ ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) / 3 - e) := by
  classical
  obtain ⟨-, withTopInProof_6, withTopInProof_5, -, extInProof_6, hBallMembership_2, -⟩ := cardCondition_4
  obtain ⟨withTopInProof_7, hXMemO, -, hJImpl, -, -⟩ := cardCondition_2
  have hp' : 1000 ≤ p := le_trans (by norm_num) hp
  have hcyc := xMemK_3 hζ K hK
  obtain ⟨g, hg⟩ := existsOutPrime withTopInProof_6 withTopInProof_5 extInProof_6 hBallMembership_2 univFilterModularForm withTopInProof_7 hJImpl
    modularFormInProof_3 modularFormInProof_4 hΔ hp' hζ P hwv vAdd_7 hc hjc K hK v' fIdentity fieldRangeInProof_5
  obtain ⟨g₁, hg₁⟩ : ∃ g₁ : SL(2, ℤ), γ₀ * g₁ = g := ⟨γ₀⁻¹ * g, mul_inv_cancel_left _ _⟩
  have hm₀ : ZModPeriodPairCondition_2 κ w'' p (corollariesInProof_7 c) τ₀ (upperHalfPlane c) g₁ K v' := by
    intro a ha
    obtain ⟨h₁, h₂, hle₂, hlt⟩ := hg _ (zModNeZero_35 γ₀ ha)
    have e₁ : periodPair_2 (corollariesInProof_7 c) p a τ₀ =
        periodPair_2 (corollariesInProof_7 c) p ((γ₀.1.map ((↑) : ℤ → ZMod p)).mulVec a) P.τ := by
      rw [isSymmInProof_32, withTopInProof_6]
    have e₂ : periodPair_2 (corollariesInProof_7 c) p a (g₁ • upperHalfPlane c) =
        periodPair_2 (corollariesInProof_7 c) p ((γ₀.1.map ((↑) : ℤ → ZMod p)).mulVec a) (g • upperHalfPlane c) := by
      rw [← withTopInProof_6 (corollariesInProof_7 c) p γ₀ a, smul_smul, hg₁]
    have hk₁ : periodPair_2 (corollariesInProof_7 c) p a τ₀ ∈ K := by rw [e₁]; exact h₁
    have hk₂ : periodPair_2 (corollariesInProof_7 c) p a (g₁ • upperHalfPlane c) ∈ K := by rw [e₂]; exact h₂
    have q₁ : (⟨_, hk₁⟩ : K) = ⟨_, h₁⟩ := Subtype.ext e₁
    have q₂ : (⟨_, hk₂⟩ : K) = ⟨_, h₂⟩ := Subtype.ext e₂
    exact ⟨hk₁, hk₂, by rw [q₂]; exact hle₂, by rw [q₁, q₂]; exact hlt⟩
  obtain ⟨γ, hToSubringHaffine, s, hscard, hs⟩ := zModEqMatrix_2 hp' ψ S hS htrImpl
  have hm₁ : ZModPeriodPairCondition_2 κ w'' p (corollariesInProof_7 c) τ₁ (upperHalfPlane c) (γ * g₁) K v' := by
    intro b' hb'
    obtain ⟨a, rfl⟩ : ∃ a, S.mulVec a = b' :=
      ⟨(γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec b', by rw [← hToSubringHaffine]; exact zModEqA_9 γ b'⟩
    have ha : a ≠ 0 := by
      rintro rfl
      exact hb' (Matrix.mulVec_zero S)
    obtain ⟨h₁, h₂, hle₂, hlt⟩ := hm₀ a ha
    have e₂ : periodPair_2 (corollariesInProof_7 c) p (S.mulVec a) ((γ * g₁) • upperHalfPlane c) =
        periodPair_2 (corollariesInProof_7 c) p a (g₁ • upperHalfPlane c) := by
      rw [← hToSubringHaffine, mul_smul, withTopInProof_6]
    have hk₂ : periodPair_2 (corollariesInProof_7 c) p (S.mulVec a) ((γ * g₁) • upperHalfPlane c) ∈ K := by
      rw [e₂]; exact h₂
    have q₂ : (⟨_, hk₂⟩ : K) = ⟨_, h₂⟩ := Subtype.ext e₂
    refine ⟨latticeInProof_19 _ _, hk₂, by rw [q₂]; exact hle₂, ?_⟩
    rw [q₂, ← sub_add_sub_cancel _ (⟨_, stepCondition_30 (corollariesInProof_7 c) a⟩ : K)]
    exact Valuation.map_add_lt _ (hmatchImpl _ a ha) hlt
  obtain ⟨T₁, hl₁, he₁, hv₁, hCoeRpow_2, hu₁⟩ := distEqOne withTopInProof_6 withTopInProof_5 hBallMembership_2
    zModCard hJImpl modularFormInProof_4 hp' hζ hwv vAdd_7 hc K hK v' fIdentity fieldRangeInProof_5 hm₀
    (N * s.card)
  obtain ⟨T₂, hl₂, he₂, hv₂, hCoeRpow, hu₂⟩ := distEqOne withTopInProof_6 withTopInProof_5 hBallMembership_2
    zModCard hJImpl modularFormInProof_4 hp' hζ hwv vAdd_7 hc K hK v' fIdentity fieldRangeInProof_5 hm₁
    (N * s.card)
  have hs' : ∀ X ∈ s, ZModDetCondition ψ X ∧
      NullCondition X (g₁ • upperHalfPlane c) ((γ * g₁) • upperHalfPlane c) ∧ -X ∉ s := by
    intro X hX
    obtain ⟨hh, hneg, hcar⟩ := hs X hX
    exact ⟨hh, by rw [mul_smul]; exact hcar _, hneg⟩
  obtain ⟨Q, ιF, _, F, isMaximalInProof_12, hQi, hIsOpenEqErase, negYInProof, ⟨k₀, hk₀⟩, iteratedDerivInProof_2⟩ :=
    distLeMvPolynomial hR ψ hψ K hcyc v' s hs' hl₁ hl₂ he₁ he₂ hv₁ hv₂
  have hF : ∀ i, AnalyticAt ℂ (fun z => F i τ₀ (ofComplex z)) τ₁ ∧
      (e : ℕ∞) ≤ analyticOrderAt (fun z => F i τ₀ (ofComplex z)) τ₁ := by
    intro i
    obtain ⟨g', h', hgh⟩ := iteratedDerivInProof_2 i
    obtain ⟨ψ', hψ', hToSubringIffRange⟩ := detIdentity_84 hR hψ g' h'
    obtain ⟨B, φ, hexpImpl, -⟩ := he₂ h'
    have hT : AnalyticAt ℂ (fun z => T₂ (h' • ofComplex z)) τ₁ :=
      (UpperHalfPlane.mdifferentiable_iff.1 hexpImpl.1).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds τ₁.im_pos)
    have hB : AnalyticAt ℂ (fun z => T₁ (g' • τ₀) * T₂ (h' • ofComplex z)) τ₁ :=
      analyticAt_const.mul hT
    have hA := hle ψ' hψ'
    have q : (fun z => F i τ₀ (ofComplex z)) =
        (fun z => R ψ' τ₀ (ofComplex z)) * fun z => T₁ (g' • τ₀) * T₂ (h' • ofComplex z) := by
      funext z
      simp only [Pi.mul_apply, hgh, hToSubringIffRange, mul_assoc]
    rw [q]
    refine ⟨hA.1.mul hB, ?_⟩
    rw [analyticOrderAt_mul hA.1 hB]
    exact le_add_right hA.2
  obtain ⟨hdivImpl, oneLeExpExp⟩ :=
    continuousAtMemRingHom Q isMaximalInProof_12 F negYInProof τ₀ τ₁ ⟨_, hMulLeAdd⟩ ⟨_, hj₁⟩ rfl rfl h0 h1728 e hF
  set H' : ℂ → ℂ := fun z => H z * T₁ τ₀ * T₂ (ofComplex z) with hHImpl
  obtain ⟨B, φ, hexpImpl, -⟩ := he₂ 1
  have hT₂ : ContinuousAt (fun z => T₂ (ofComplex z)) τ₁ := by
    have h := (UpperHalfPlane.mdifferentiable_iff.1 hexpImpl.1).analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds τ₁.im_pos)
    simpa only [Function.comp_def, one_smul] using h.continuousAt
  have hContinuousAtEqContinuousAtConst_2 : ContinuousAt H' τ₁ := (hH.mul continuousAt_const).mul hT₂
  have hNhds : ∀ᶠ z in nhds (τ₁ : ℂ),
      F k₀ τ₀ (ofComplex z) = (modularFormDiscriminant (ofComplex z) - modularFormDiscriminant τ₁) ^ e * H' z := by
    filter_upwards [nhdsInProof] with z hz
    rw [hk₀, hz, hHImpl]
    ring
  have hByIdentity_152 : H' τ₁ ∈ K := by
    simp only [hHImpl, ofComplex_apply]
    exact mul_mem (mul_mem hHK hCoeRpow_2) hCoeRpow
  set w' : ℕ := if c = 0 then 3 else 2 with hw'
  have hHwIdentity_5 : 0 < w' := by rw [hw']; split_ifs <;> norm_num
  have hHwIdentity_4 : (w' : ℝ) ≤ 3 := by rw [hw']; split_ifs <;> norm_num
  have hSphereMembership := powBoundInProof_423 v' Q isMaximalInProof_12 (c : K) ⟨_, hMulLeAdd⟩ ⟨_, hj₁⟩ w' e
    (N * s.card) hHwIdentity_5 ε hε hSubMemPow ofComplexInProof_8 ofComplexInProof_9
    (fun i d => mvPolynomialLeOne_8 v' c (Q.coeff i) (hQi i) d)
    (fun i d hd => mLeAdd_2 hXMemO hJImpl hc (Q.coeff i) g₁ (γ * g₁) _ (hIsOpenEqErase i) d hd)
    hdivImpl _ (oneLeExpExp k₀ H' hContinuousAtEqContinuousAtConst_2 hNhds hByIdentity_152)
  have hvalImpl : v' ⟨H' τ₁, hByIdentity_152⟩ = v' ⟨H τ₁, hHK⟩ := by
    have q : (⟨H' τ₁, hByIdentity_152⟩ : K) = ⟨H τ₁, hHK⟩ * ⟨T₁ τ₀, hCoeRpow_2⟩ * ⟨T₂ τ₁, hCoeRpow⟩ := by
      ext
      simp [hHImpl, ofComplex_apply]
    rw [q, map_mul, map_mul, hu₁, hu₂, mul_one, mul_one]
  rw [← hvalImpl]
  refine hSphereMembership.trans (NNReal.rpow_le_rpow_of_exponent_ge hε hSubMemPow ?_)
  rw [hscard]
  have h3 : ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℕ) : ℝ) / 3 ≤
      ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℕ) : ℝ) / w' :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hHwIdentity_5) hHwIdentity_4
  push_cast at h3 ⊢
  linarith

end Corollaries.LargeModPImage
