module
public import P.EllipticGaloisImages.FrameGaloisAction.XIdentity
public import P.EllipticGaloisImages.FrameGaloisAction.JInvInvariantNe
public import P.EllipticGaloisImages.FrameGaloisAction.DetIdentity
public import P.EllipticGaloisImages.FrameGaloisAction.DetEqOne
public import P.EllipticGaloisImages.FrameGaloisAction.IsAlgebraicNeNorm
public import P.EllipticGaloisImages.FrameGaloisAction.ValuationLtOne
public import P.EllipticGaloisImages.WeierstrassPFunction.LatticeIdentity
public import P.EllipticGaloisImages.FrameGaloisAction.MemLatticeLattice

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

private theorem vAddNonneg_11 (w : HeightOneSpectrum (𝓞 L)) (n : ℕ) : 0 ≤ vAdd w (n : L) := by
  unfold vAdd
  rw [← map_natCast (algebraMap (𝓞 L) L) n, HeightOneSpectrum.valuation_of_algebraMap,
    Left.nonneg_neg_iff]
  obtain h | h := eq_or_ne (w.intValuation (n : 𝓞 L)) 0
  · rw [h, WithZero.log_zero]
  · exact (WithZero.log_le_iff_le_exp h).2 (by simpa using w.intValuation_le_one _)

private theorem vAddIff_2 (w : HeightOneSpectrum (𝓞 L)) {x y : ℕ} (hx : x ≠ 0)
    (hy : y ≠ 0) : vAdd w ((x * y : ℕ) : L) = 0 ↔ vAdd w (x : L) = 0 ∧ vAdd w (y : L) = 0 := by
  have hx' : (x : L) ≠ 0 := Nat.cast_ne_zero.2 hx
  have hy' : (y : L) ≠ 0 := Nat.cast_ne_zero.2 hy
  have hmul : vAdd w ((x * y : ℕ) : L) = vAdd w (x : L) + vAdd w (y : L) := by
    unfold vAdd
    rw [Nat.cast_mul, map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx')
      ((Valuation.ne_zero_iff _).2 hy'), neg_add]
  have := vAddNonneg_11 w x
  have := vAddNonneg_11 w y
  omega

omit [Fact p.Prime] in
private theorem vAddIdentity_41 (w : HeightOneSpectrum (𝓞 L)) {m : ℕ} (hp : p ≠ 0) (hm : m ≠ 0)
    (h : vAdd w ((6 * p * m : ℕ) : L) = 0) :
    vAdd w (6 * p : L) = 0 ∧ vAdd w (p : L) = 0 ∧ vAdd w (m : L) = 0 := by
  obtain ⟨h₁, h₂⟩ := (vAddIff_2 w (by positivity) hm).1 h
  have h₃ := ((vAddIff_2 w (by norm_num) hp).1 h₁).2
  refine ⟨?_, h₃, h₂⟩
  simpa using h₁

private theorem coprimeInProof_15 {x : ℕ} (h₀ : 0 < x) (hx : x < p) : Nat.Coprime p x :=
  (Nat.Prime.coprime_iff_not_dvd Fact.out).2 (Nat.not_dvd_of_pos_of_lt h₀ hx)

private theorem nullCondition_12 (τ : ℍ) : NullCondition 1 τ τ :=
  ⟨by simp, by simp⟩

private theorem aEqB_110 (f : Frame W p L) (intermediateFieldAdjoin_55 : IntermediateField.adjoin ℚ {jInv W} = ⊤)
    (a b : F →+* L) {X₀ : Matrix (Fin 2) (Fin 2) ℤ} (hValuationIdentity_3 : NullCondition X₀ (f.τ a) (f.τ b))
    (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L) (vAdd_8 : vAdd w (6 * p : L) = 0)
    (hValuationLeOne_2 : 0 ≤ vAdd w (a (jInv W))) (hs : ∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1)
    (hsab : (s : L →+* L).comp a = b) {k : ZMod p} (hS : f.S s a = k • X₀.map ((↑) : ℤ → ZMod p))
    {u v : ℤ} (hu : u ≠ 0) (hvImpl : (v : ZMod p) ≠ 0) (zMod_270 : (v : ZMod p) * k = u)
    (hw : vAdd w ((6 * p * (u.natAbs ^ 2 * X₀.det.natAbs) * v.natAbs ^ 2 : ℕ) : L) = 0)
    (hsize : 24 * (u.natAbs ^ 2 * X₀.det.natAbs + v.natAbs ^ 2) < p ^ 2)
    (hcop : Nat.Coprime p (u.natAbs ^ 2 * X₀.det.natAbs * v.natAbs ^ 2)) : a = b := by
  have hv₀ : v ≠ 0 := by
    rintro rfl
    exact hvImpl (by simp)
  obtain ⟨Λ₁, s₁, hs₁, hc₁, hm₁, hW₁⟩ := zModEqWeierstrassP hValuationIdentity_3 hu p
  obtain ⟨Λ₂, s₂, hs₂, hc₂, hm₂, hW₂⟩ := zModEqWeierstrassP (nullCondition_12 (f.τ a)) hv₀ p
  have hμ₁ : detInProof_2 1 (f.τ a) = 1 := by simp [detInProof_2]
  have hmapImpl : (1 : Matrix (Fin 2) (Fin 2) ℤ).map ((↑) : ℤ → ZMod p) = 1 :=
    Matrix.map_one _ Int.cast_zero Int.cast_one
  simp only [det_one, Int.natAbs_one, mul_one] at hc₂
  simp only [hμ₁, mul_one] at hm₂
  simp only [hmapImpl, one_mulVec] at hW₂
  have hCNeAdd : ∀ v' : Fin 2 → ZMod p, f.S s a *ᵥ ((v : ZMod p) • v') =
      (u : ZMod p) • (X₀.map ((↑) : ℤ → ZMod p) *ᵥ v') := by
    intro v'
    rw [hS, Matrix.mulVec_smul, Matrix.smul_mulVec, smul_smul, zMod_270]
  have hΛ : Λ₁.lattice = Λ₂.lattice := by
    refine latticeIdentity_4 f.ι w (f.τ a) (a (jInv W)) (f.invariant a) hValuationLeOne_2 hs₁ hs₂
      (by rw [hc₁, hc₂]; exact hw) (by linarith) (by rw [hc₁, hc₂]; exact hcop)
      ![fun k' v' => f.ξ b k' ((u : ZMod p) • (X₀.map ((↑) : ℤ → ZMod p) *ᵥ v')),
        fun k' v' => f.ξ a k' ((v : ZMod p) • v')] ?_ ?_ ?_
    · intro k' v'
      simp only [Matrix.cons_val_zero]
      rw [f.hPeriodPairIdentity, hW₁]
    · intro k' v'
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [f.hPeriodPairIdentity, hW₂]
    · intro k' v' hv'
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have h := valuationLtOne_73 f w vAdd_8 s a hValuationLeOne_2 hs k' (smul_ne_zero hvImpl hv')
      rwa [hsab, hCNeAdd] at h
  have hμ := valueNeZero_58 hValuationIdentity_3
  have hu' : (u : ℂ) ≠ 0 := Int.cast_ne_zero.2 hu
  have hv' : (v : ℂ) ≠ 0 := Int.cast_ne_zero.2 hv₀
  refine aEqB_59 f intermediateFieldAdjoin_55 a b
    (div_ne_zero (mul_ne_zero hu' hμ) hv' : (u : ℂ) * detInProof_2 X₀ (f.τ a) / v ≠ 0) fun z => ?_
  constructor
  · intro hz
    have h₁ : z / (u * detInProof_2 X₀ (f.τ a)) ∈ Λ₁.lattice := by
      refine (hm₁ _).2 ?_
      convert hz using 1
      field_simp
    rw [hΛ] at h₁
    refine ⟨v * (z / (u * detInProof_2 X₀ (f.τ a))), (hm₂ _).1 h₁, ?_⟩
    field_simp
  · rintro ⟨ω, hω, rfl⟩
    have h₁ : ω / v ∈ Λ₂.lattice := by
      refine (hm₂ _).2 ?_
      convert hω using 1
      field_simp
    rw [← hΛ] at h₁
    convert (hm₁ _).1 h₁ using 1
    field_simp

theorem existsHeightOneSpectrumVAdd (f : Frame W p L) (intermediateFieldAdjoin_55 : IntermediateField.adjoin ℚ {jInv W} = ⊤)
    (hp : 1000 ≤ p)
    (a b : F →+* L) (hab : a ≠ b) {X₀ : Matrix (Fin 2) (Fin 2) ℤ} (hValuationIdentity_3 : NullCondition X₀ (f.τ a) (f.τ b))
    (hn : 1000 * X₀.det < p) :
    ∃ M : ℕ, 0 < M ∧ M ≤ p ^ 2 ∧ ∀ (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L),
      vAdd w (6 * p * M : L) = 0 → 0 ≤ vAdd w (a (jInv W)) →
        (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) → (s : L →+* L).comp a = b →
          ¬ ZModCondition_3 ((X₀.map ((↑) : ℤ → ZMod p)).adjugate * f.S s a) := by
  have hp₀ : p ≠ 0 := by omega
  have hn₀ : 0 < X₀.det := hValuationIdentity_3.1
  set Y := X₀.map ((↑) : ℤ → ZMod p) with hY
  have isUnitDet_26 : Y.det = (X₀.det : ZMod p) := by
    rw [hY, show X₀.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix X₀ from rfl,
      ← RingHom.map_det]
    rfl
  have hnp : (X₀.det : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro h
    have := Int.le_of_dvd hn₀ h
    linarith
  have key : ∀ (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L), vAdd w (p : L) = 0 →
      (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) → ZModCondition_3 (Y.adjugate * f.S s a) →
      ∃ k : ZMod p, f.S s a = k • Y ∧ k ^ 2 * (X₀.det : ZMod p) = 1 := by
    rintro w s hwp hs ⟨c, hc⟩
    have hdetImpl := detEqOne_7 f w hwp s a hs
    have h₁ : (X₀.det : ZMod p) • f.S s a = c • Y := by
      have h := congrArg (Y * ·) hc
      simp only [← Matrix.mul_assoc, Matrix.mul_adjugate, isUnitDet_26, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_smul, Matrix.mul_one] at h
      exact h
    have hCardEqCardLeUniv : f.S s a = (c * (X₀.det : ZMod p)⁻¹) • Y := by
      rw [mul_comm, ← smul_smul, ← h₁, smul_smul, inv_mul_cancel₀ hnp, one_smul]
    refine ⟨_, hCardEqCardLeUniv, ?_⟩
    rw [hCardEqCardLeUniv, Matrix.det_smul, Fintype.card_fin, isUnitDet_26] at hdetImpl
    exact hdetImpl
  set N := X₀.det.natAbs with hN
  have reflInProof_9 : (N : ℤ) = X₀.det := Int.natAbs_of_nonneg hn₀.le
  have hN₀ : 0 < N := Int.natAbs_pos.2 hn₀.ne'
  have hNLeP : 1000 * N < p := by
    have : ((1000 * N : ℕ) : ℤ) < p := by push_cast; rw [reflInProof_9]; exact hn
    exact_mod_cast this
  by_cases hk₀ : ∃ k₀ : ZMod p, k₀ ^ 2 * (X₀.det : ZMod p) = 1
  · obtain ⟨k₀, hk₀⟩ := hk₀
    obtain ⟨u, v, hv0Impl, hu2, hv2Impl, zMod_270⟩ := isAlgebraicNeNorm k₀
    have hvp : (v : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      intro h
      have h₁ := Int.le_of_dvd hv0Impl h
      have hp' : (1000 : ℤ) ≤ p := by exact_mod_cast hp
      nlinarith
    have hNatAbsSq : k₀ ≠ 0 := by
      rintro rfl
      simp at hk₀
    have hu0 : u ≠ 0 := by
      rintro rfl
      rw [Int.cast_zero] at zMod_270
      exact mul_ne_zero hvp hNatAbsSq zMod_270
    set U := u.natAbs with hU
    set V := v.natAbs with hV
    have hU₀ : 0 < U := Int.natAbs_pos.2 hu0
    have locInl : 0 < V := Int.natAbs_pos.2 hv0Impl.ne'
    have hU2Impl : U ^ 2 ≤ p := by
      have : ((U ^ 2 : ℕ) : ℤ) ≤ p := by push_cast; rw [hU, Int.natAbs_sq]; exact hu2
      exact_mod_cast this
    have hV2 : V ^ 2 ≤ p := by
      have : ((V ^ 2 : ℕ) : ℤ) ≤ p := by push_cast; rw [hV, Int.natAbs_sq]; exact hv2Impl
      exact_mod_cast this
    have hUV : U * V ≤ p := by
      by_contra h
      have h' := not_le.1 h
      nlinarith
    refine ⟨N * (U * V), by positivity, by nlinarith, ?_⟩
    intro w s hw hValuationLeOne_2 hs hsab hscImpl
    have hw' : vAdd w ((6 * p * (N * (U * V)) : ℕ) : L) = 0 := by exact_mod_cast hw
    obtain ⟨vAdd_8, hwp, hWMemM⟩ := vAddIdentity_41 w hp₀ (by positivity) hw'
    have hNeIdentity_5 := ((vAddIff_2 w hN₀.ne' (by positivity)).1 hWMemM).2
    obtain ⟨k, hCardEqCardLeUniv, hk2Impl⟩ := key w s hwp hs hscImpl
    have hkkImpl : k ^ 2 = k₀ ^ 2 := mul_right_cancel₀ hnp (hk2Impl.trans hk₀.symm)
    have core : ∀ u' : ℤ, u'.natAbs = U → (v : ZMod p) * k = u' → False := by
      intro u' hu' hPowIdentity_256
      refine hab (aEqB_110 f intermediateFieldAdjoin_55 a b hValuationIdentity_3 w s vAdd_8 hValuationLeOne_2 hs hsab hCardEqCardLeUniv
        (u := u') (Int.natAbs_pos.1 (hu' ▸ hU₀)) hvp hPowIdentity_256 ?_ ?_ ?_)
      · rw [hu', ← hN, ← hV, show 6 * p * (U ^ 2 * N) * V ^ 2 = 6 * p * (N * (U * V)) * (U * V) by ring]
        exact (vAddIff_2 w (by positivity) (by positivity)).2 ⟨hw', hNeIdentity_5⟩
      · rw [hu', ← hN, ← hV]
        have h₁ : U ^ 2 * N ≤ p * N := Nat.mul_le_mul_right _ hU2Impl
        nlinarith
      · rw [hu', ← hN, ← hV]
        have hUp : U < p := by nlinarith
        have hVpImpl : V < p := by nlinarith
        exact ((Nat.Coprime.pow_right 2 (coprimeInProof_15 hU₀ hUp)).mul_right
          (coprimeInProof_15 hN₀ (by omega))).mul_right
          (Nat.Coprime.pow_right 2 (coprimeInProof_15 locInl hVpImpl))
    rcases (Commute.all k k₀).sq_eq_sq_iff_eq_or_eq_neg.1 hkkImpl with rfl | rfl
    · exact core u rfl zMod_270
    · exact core (-u) (Int.natAbs_neg u) (by rw [mul_neg, zMod_270, Int.cast_neg])
  · refine ⟨N, hN₀, by nlinarith, ?_⟩
    intro w s hw hValuationLeOne_2 hs hsab hscImpl
    have hw' : vAdd w ((6 * p * N : ℕ) : L) = 0 := by exact_mod_cast hw
    obtain ⟨-, hwp, -⟩ := vAddIdentity_41 w hp₀ hN₀.ne' hw'
    obtain ⟨k, -, hk2Impl⟩ := key w s hwp hs hscImpl
    exact hk₀ ⟨k, hk2Impl⟩

end Corollaries.LargeModPImage
