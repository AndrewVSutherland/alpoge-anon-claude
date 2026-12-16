module
public import P.EllipticGaloisImages.QExpansionPrinciple.ZModPeriodPairCondition
public import P.EllipticGaloisImages.QExpansionPrinciple.IdealHasSumCondition
public import P.EllipticGaloisImages.TateParameters.AlgebraMapXRep
public import P.EllipticGaloisImages.QExpansionPrinciple.HeightOneSpectrumMembership
public import P.EllipticGaloisImages.QExpansionPrinciple.Corollaries
public import P.EllipticGaloisImages.QExpansionPrinciple.PeriodPairDistinct

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

section Helpers

private lemma castInProof_9 {p : ℕ} (A B : SL(2, ℤ)) :
    (A * B).1.map ((↑) : ℤ → ZMod p) = A.1.map (↑) * B.1.map (↑) :=
  (Int.castRingHom (ZMod p)).mapMatrix.map_mul A.1 B.1

private lemma zModEqOne_10 {p : ℕ} (g : SL(2, ℤ)) :
    g.1.map ((↑) : ℤ → ZMod p) * (g⁻¹).1.map (↑) = 1 := by
  rw [← castInProof_9, mul_inv_cancel]
  simp

private lemma zModEqOne_13 {p : ℕ} (g : SL(2, ℤ)) :
    (g⁻¹).1.map ((↑) : ℤ → ZMod p) * g.1.map (↑) = 1 := by
  rw [← castInProof_9, inv_mul_cancel]
  simp

private lemma valuationLeOne_4 {K : Subfield ℂ} (v' : Valuation K ℝ≥0) {A : Subring ℂ}
    (hA : ∀ z ∈ A, ∃ h : z ∈ K, v' ⟨z, h⟩ ≤ 1) {y : ℂ} (hy : y ∈ K) (hint : IsIntegral A y) :
    v' ⟨y, hy⟩ ≤ 1 := by
  let f : A →+* v'.integer :=
    { toFun := fun z => ⟨⟨z, (hA z z.2).1⟩, (hA z z.2).2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  obtain ⟨Q, isMaximalInProof_12, hQ⟩ := hint
  have hint' : IsIntegral v'.integer (⟨y, hy⟩ : K) := by
    refine ⟨Q.map f, isMaximalInProof_12.map f, Subtype.val_injective ?_⟩
    change K.subtype (Polynomial.eval₂ (algebraMap v'.integer K) ⟨y, hy⟩ (Q.map f)) = K.subtype 0
    rw [Polynomial.hom_eval₂, Polynomial.eval₂_map, map_zero]
    exact hQ
  exact (Valuation.integer.integers v').mem_of_integral hint'

end Helpers

section Torsion

variable {F L : Type} [Field F] [Field L] [Algebra F L]

private lemma weierstrassCurveAffine {W : WeierstrassCurve F} (σ : L ≃ₐ[F] L) (P : (W.baseChange L).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) P).xRep 0 = σ (P.xRep 0) := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [WeierstrassCurve.Affine.Point.map, WeierstrassCurve.Affine.Point.xRep]
  · simp [WeierstrassCurve.Affine.Point.map_some]

private lemma xRepFinCasesEq_2 {W : WeierstrassCurve F} {p : ℕ}
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} {σ : L ≃ₐ[F] L}
    {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (hM : WeierstrassCurveAffineCondition e σ M) (k : Fin 3)
    (a : Fin 2 → ZMod p) : σ (algebraMapXRep e k a) = algebraMapXRep e k (M *ᵥ a) := by
  have hx : σ ((e a).xRep 0) = (e (M *ᵥ a)).xRep 0 := by
    rw [← hM a, weierstrassCurveAffine]
  fin_cases k <;>
    simp [algebraMapXRep, map_div₀, map_mul, map_add, map_pow, AlgEquiv.commutes, hx, map_ofNat]

end Torsion

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem existsZMod
    (withTopInProof_6 : PrimeZModCondition_2) (withTopInProof_5 : PrimeZModCondition) (evalInProof_32 : PrimeZModCondition_5) (extInProof_6 : PrimeZModCondition_4)
    (hBallMembership_2 : PrimeZModCondition_3) (hgateInProof : PrimeMatrixCondition_2) (hJImpl : PeriodPairCondition) (hQ1Impl : IdealHasSumCondition_2)
    (hAddLeS : IdealEquivCondition)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ}
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P : NumberFieldMvPolynomialCondition F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : AsIdealComapCondition w v) (hValuationEqOne_2 : vAdd v (6 * p : F) = 0)
    (hj : v.valuation F (jInv W) ≤ 1) {c : ℕ} (hc : c = 0 ∨ c = 1728) {g : SL(2, ℤ)}
    (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K) (v' : Valuation K ℝ≥0) (fIdentity : VAddCondition ι w K hK v')
    (fieldRangeInProof_5 : ZModPeriodPairCondition K p c)
    (hg : ZModPeriodPairCondition_2 ι w p (corollariesInProof_7 c) P.τ (upperHalfPlane c) g K v') {σ : L ≃ₐ[F] L}
    {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (hσ : IsInertiaAtImpl w σ) (hM : WeierstrassCurveAffineCondition P.e σ M) :
    ∃ U : SL(2, ℤ), U • upperHalfPlane c = upperHalfPlane c ∧
      M = (g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  set k := corollariesInProof_7 c with hk
  set τ₀ := upperHalfPlane c with isSymmInProof_32
  set G : Matrix (Fin 2) (Fin 2) (ZMod p) := g.1.map ((↑) : ℤ → ZMod p) with hG
  set matrixSubmoduleZMod : Matrix (Fin 2) (Fin 2) (ZMod p) := (g⁻¹).1.map ((↑) : ℤ → ZMod p) with hLe_48
  have hZModIdentity_14 : G * matrixSubmoduleZMod = 1 := zModEqOne_10 g
  have hZModIdentity_15 : matrixSubmoduleZMod * G = 1 := zModEqOne_13 g
  have hInvNonnegIdentity_2 : ∀ b, b ≠ 0 → matrixSubmoduleZMod *ᵥ b ≠ 0 := by
    intro b hb h
    apply hb
    have := congrArg (G *ᵥ ·) h
    simp only [mulVec_mulVec, hZModIdentity_14, one_mulVec, mulVec_zero] at this
    exact this
  have hPowEqMatrix : ∀ b, periodPair_2 k p b (g • τ₀) = periodPair_2 k p (matrixSubmoduleZMod *ᵥ b) τ₀ := by
    intro b
    have h := withTopInProof_6 k p g (matrixSubmoduleZMod *ᵥ b) τ₀
    rwa [mulVec_mulVec, hZModIdentity_14, one_mulVec] at h
  have aevalInProof_87 := xRepFinCasesEq_2 hM k
  have hMLtA : ∀ a, a ≠ 0 → M *ᵥ a ≠ 0 := by
    intro a ha h0
    apply ha
    apply P.injectiveInProof_7
    apply WeierstrassCurve.Affine.Point.map_injective (W' := W) (f := (σ : L →ₐ[F] L))
    rw [hM a, h0, map_zero, map_zero]
  have hι : ∀ a, a ≠ 0 → ι (algebraMapXRep P.e k a) = periodPair_2 k p a P.τ :=
    fun a ha => periodPairIdentity hΔ P k ha
  have hint : ∀ b, b ≠ 0 → w.valuation L (algebraMapXRep P.e k b) ≤ 1 := by
    intro b hb
    obtain ⟨h₁, h₂, hle, hlt⟩ := hg b hb
    set x := algebraMapXRep P.e k b with hx
    by_cases hx0 : x = 0
    · simp [hx0]
    have e : (⟨ι x, hK x⟩ : K) = (⟨_, h₁⟩ - ⟨_, h₂⟩) + ⟨_, h₂⟩ := by
      rw [sub_add_cancel]
      exact Subtype.ext (hι b hb)
    have h1 : v' ⟨ι x, hK x⟩ ≤ 1 := by
      rw [e]
      exact (v'.map_add _ _).trans (max_le hlt.le hle)
    rw [fIdentity x hx0, zpow_le_one_iff_right₀ one_lt_two, neg_nonpos] at h1
    unfold vAdd at h1
    rw [neg_nonneg, ← WithZero.exp_le_exp, WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx0),
      WithZero.exp_zero] at h1
    exact h1
  have aevalInProof_80 : ∀ a, a ≠ 0 → ∀ (h₁ : periodPair_2 k p (M *ᵥ a) P.τ ∈ K) (h₂ : periodPair_2 k p a P.τ ∈ K),
      v' (⟨_, h₁⟩ - ⟨_, h₂⟩) < 1 := by
    intro a ha h₁ h₂
    set x := algebraMapXRep P.e k (M *ᵥ a) - algebraMapXRep P.e k a with hx
    have e : (⟨_, h₁⟩ - ⟨_, h₂⟩ : K) = ⟨ι x, hK x⟩ :=
      Subtype.ext (by
        change _ - _ = ι x
        rw [hx, map_sub, hι a ha, hι _ (hMLtA a ha)])
    rw [e]
    by_cases hx0 : x = 0
    · have : (⟨ι x, hK x⟩ : K) = 0 := Subtype.ext (by simp [hx0])
      rw [this, map_zero]
      exact zero_lt_one
    have hlt : w.valuation L x < 1 := by
      have := hσ _ (hint a ha)
      rwa [aevalInProof_87] at this
    rw [fIdentity x hx0, zpow_lt_one_iff_right₀ one_lt_two, neg_neg_iff_pos]
    have hv0Impl : w.valuation L x ≠ 0 := (Valuation.ne_zero_iff _).2 hx0
    have hl : WithZero.log (w.valuation L x) < 0 := by
      rwa [WithZero.log_lt_iff_lt_exp hv0Impl, WithZero.exp_zero]
    unfold vAdd
    omega
  have hcyc : ∀ z ∈ subringInProof_6 p, ∃ h : z ∈ K, v' ⟨z, h⟩ ≤ 1 := by
    have hle : subringInProof_6 p ≤ (v'.integer).map K.subtype := by
      rw [subringInProof_6, Subring.closure_le, Set.singleton_subset_iff]
      have hprim : IsPrimitiveRoot (ι ζ) p := hζ.map_of_injective ι.injective
      have hpowImpl : ((ZMod.stdAddChar (1 : ZMod p) : ℂ)) ^ p = 1 := by
        rw [← AddChar.map_nsmul_eq_pow]
        simp
      obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one hpowImpl
      refine ⟨⟨ι (ζ ^ i), hK _⟩, ?_, by simp [hi]⟩
      have h1 : (⟨ι (ζ ^ i), hK _⟩ : K) ^ p = 1 := by
        apply Subtype.ext
        simp only [SubmonoidClass.coe_pow, OneMemClass.coe_one]
        rw [← map_pow, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, map_one]
      have h2 : v' ⟨ι (ζ ^ i), hK _⟩ ^ p = 1 := by rw [← map_pow, h1, map_one]
      have h3 : v' ⟨ι (ζ ^ i), hK _⟩ ≤ 1 := by
        by_contra h
        push Not at h
        exact (one_lt_pow₀ h hp0).ne' h2
      exact (Valuation.mem_integer_iff _ _).2 h3
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Subring.mem_map.1 (hle hz)
    exact ⟨y.2, hy⟩
  have valuationInProof_87 : v' ((6 * p : ℕ) : K) = 1 := by
    have hx0 : ((6 * p : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have e : ((6 * p : ℕ) : K) = ⟨ι ((6 * p : ℕ) : L), hK _⟩ :=
      Subtype.ext (by
        show _ = ι _
        rw [map_natCast]
        norm_cast)
    have ho : vAdd w ((6 * p : ℕ) : L) = 0 := by
      have : ((6 * p : ℕ) : L) = algebraMap F L (6 * p : F) := by
        rw [map_mul, map_natCast, map_ofNat]
        push_cast
        ring
      rw [this, vAddIdentity hwv, hValuationEqOne_2, mul_zero]
    rw [e, fIdentity _ hx0, ho, neg_zero, zpow_zero]
  have hsep : ∀ a, a ≠ 0 → ∃ U ∈ corollariesInProof_17 c,
      matrixSubmoduleZMod *ᵥ (M *ᵥ a) = (U.1.map ((↑) : ℤ → ZMod p)) *ᵥ (matrixSubmoduleZMod *ᵥ a) := by
    intro a ha
    by_contra hNeInProof
    push Not at hNeInProof
    obtain ⟨hne', m, hy⟩ := periodPairDistinct hQ1Impl (hInvNonnegIdentity_2 a ha)
      (hInvNonnegIdentity_2 _ (hMLtA a ha)) hNeInProof
    obtain ⟨h₁, h₂, -, hInteger_6⟩ := hg a ha
    obtain ⟨h₁', h₂', -, depthInProof_18⟩ := hg (M *ᵥ a) (hMLtA a ha)
    rw [← hPowEqMatrix, ← hPowEqMatrix] at hne' hy
    set D : K := ⟨_, h₂'⟩ - ⟨_, h₂⟩ with hD
    have hD0 : D ≠ 0 := fun h => hne' (by simpa [hD, sub_eq_zero] using congrArg Subtype.val h)
    have hDiscrIdentity_2 : v' D < 1 := by
      have e : D = (⟨_, h₂'⟩ - ⟨_, h₁'⟩) + ((⟨_, h₁'⟩ - ⟨_, h₁⟩) + (⟨_, h₁⟩ - ⟨_, h₂⟩)) := by
        rw [hD]
        ring
      rw [e]
      refine v'.map_add_lt ?_ (v'.map_add_lt (aevalInProof_80 a ha h₁' h₁) hInteger_6)
      rw [Valuation.map_sub_swap]
      exact depthInProof_18
    set Y : K := ((6 * p : ℕ) : K) ^ m / D with hY
    have hLocGt : (Y : ℂ) = (6 * p : ℂ) ^ m /
        (periodPair_2 k p (M *ᵥ a) (g • τ₀) - periodPair_2 k p a (g • τ₀)) := by
      rw [hY, hD]
      push_cast
      rfl
    have hCardEqBy_4 : v' Y ≤ 1 := by
      have := valuationLeOne_4 v' hcyc Y.2 (by rw [hLocGt]; exact hy)
      exact this
    have hYEqMul : Y * D = ((6 * p : ℕ) : K) ^ m := div_mul_cancel₀ _ hD0
    have hvalImpl := congrArg v' hYEqMul
    rw [map_mul, map_pow, valuationInProof_87, one_pow] at hvalImpl
    have hlt : v' Y * v' D < 1 :=
      calc v' Y * v' D ≤ 1 * v' D := mul_le_mul_left hCardEqBy_4 _
        _ < 1 := by rwa [one_mul]
    exact hlt.ne hvalImpl
  have hconj : ∀ U : SL(2, ℤ),
      (g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p) = G * U.1.map (↑) * matrixSubmoduleZMod := by
    intro U
    rw [castInProof_9, castInProof_9]
  set μ := (corollariesInProof_17 c).image
    (fun U : SL(2, ℤ) => (g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p)) with hμ
  have hcard : μ.card ≤ 6 := Finset.card_image_le.trans (cardBound_25 c)
  obtain ⟨U', hHcard_2, hMU⟩ := hgateInProof p μ M 1 (by omega) hcard (fun a => by
    by_cases ha : a = 0
    · exact ⟨_, Finset.mem_image_of_mem _ (oneMembership c), by simp [ha]⟩
    · obtain ⟨U, hU, hPowLeQ_3⟩ := hsep a ha
      refine ⟨_, Finset.mem_image_of_mem _ hU, ?_⟩
      rw [one_mulVec, hconj, ← mulVec_mulVec, ← mulVec_mulVec, ← hPowLeQ_3, mulVec_mulVec, hZModIdentity_14,
        one_mulVec])
  obtain ⟨U, hU, rfl⟩ := Finset.mem_image.1 hHcard_2
  exact ⟨U, (iffReduceIteModularGroup c U).2 hU, by rw [hMU, Matrix.mul_one]⟩

end Corollaries
