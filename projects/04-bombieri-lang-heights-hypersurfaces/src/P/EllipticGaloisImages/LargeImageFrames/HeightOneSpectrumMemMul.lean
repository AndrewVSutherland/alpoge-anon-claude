module
public import P.EllipticGaloisImages.LargeImageFrames.Frame
public import P.EllipticGaloisImages.QExpansionPrinciple.AlgebraMapJInv
public import P.EllipticGaloisImages.LargeImageFrames.NatDegreeDvdCoeff
public import P.EllipticGaloisImages.LargeImageFrames.Subring
public import P.EllipticGaloisImages.LargeImageFrames.VAddBound
public import P.EllipticGaloisImages.LargeImageFrames.LogBound
public import P.EllipticGaloisImages.LargeImageFrames.WVAdd
public import P.EllipticGaloisImages.LargeImageFrames.WAsIdeal
public import P.EllipticGaloisImages.LargeImageFrames.PowBound4

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField Real Module Polynomial UpperHalfPlane Filter
open scoped MatrixGroups NNReal Classical

private lemma isIntegralInProof_132 {p : ℕ} [Fact p.Prime] {z : ℂ}
    (hz : z ∈ subringInProof_6 p) : IsIntegral ℤ z := by
  have hζ : IsIntegral ℤ (ZMod.stdAddChar (1 : ZMod p) : ℂ) := by
    refine IsIntegral.of_pow (Fact.out : p.Prime).pos ?_
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
    exact isIntegral_one
  have hle : subringInProof_6 p ≤ (integralClosure ℤ ℂ).toSubring :=
    Subring.closure_le.2 (Set.singleton_subset_iff.2 hζ)
  exact hle hz

private lemma xMemFieldRange_3 {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
    (κ' : K →+* ℂ) {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    ∀ x ∈ subringInProof_6 p, x ∈ κ'.fieldRange := by
  have h1 : IsPrimitiveRoot (κ' ζ) p := hζ.map_of_injective κ'.injective
  have hpowImpl : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  obtain ⟨i, -, hi⟩ := h1.eq_pow_of_pow_eq_one hpowImpl
  have hle : subringInProof_6 p ≤ κ'.fieldRange.toSubring := by
    refine Subring.closure_le.2 ?_
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    show z ∈ κ'.fieldRange
    exact RingHom.mem_fieldRange.2 ⟨ζ ^ i, by rw [map_pow, hi, hz]⟩
  exact fun x hx => hle hx

private lemma natDegreeDvdCoeff_2 {R' K E : Type*} [CommRing R'] [Field K] [Field E] (σ : K →+* E)
    (f : R' →+* K) (Q : Polynomial (MvPolynomial (Fin 2) R')) (x₀ x₁ y : K) (e : ℕ)
    (hdivImpl : ∀ i, (X - C x₁) ^ ((Q.natDegree - i) * e) ∣ (mvPolynomialEval_9 f Q x₀).coeff i)
    (hy : (rangeNatDegree_5 (mvPolynomialEval_9 f Q x₀) x₁ e).IsRoot y) :
    (∀ i, (X - C (σ x₁)) ^ ((Q.natDegree - i) * e) ∣ (mvPolynomialEval_9 (σ.comp f) Q (σ x₀)).coeff i) ∧
      (rangeNatDegree_5 (mvPolynomialEval_9 (σ.comp f) Q (σ x₀)) (σ x₁) e).IsRoot (σ y) := by
  have hmapImpl : (mvPolynomialEval_9 f Q x₀).map (mapRingHom σ) = mvPolynomialEval_9 (σ.comp f) Q (σ x₀) := by
    unfold mvPolynomialEval_9
    rw [Polynomial.map_map]
    congr 1
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp
    · fin_cases i <;> simp
  refine ⟨fun i => ?_, ?_⟩
  · rw [← hmapImpl, Polynomial.coeff_map]
    simpa using map_dvd (mapRingHom σ) (hdivImpl i)
  · rw [← hmapImpl, ← mapRingHomIdentity_7]
    exact hy.map

private lemma subBound_2 {p N e E : ℕ} (hp : 10 ^ 40 ≤ p) (he : e ≤ 10 ^ 8 * N) {g : ℝ} (hg : 0 < g) :
    ((2 * N : ℕ) : ℝ) * ((p : ℝ) ^ (1 / 4 : ℝ) / 8 * (g * E)) ≤
      (E : ℝ) * ⌈g⌉₊ * ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) / 3 - e) := by
  have h4 := powBoundInProof_937 hp
  have hN : (0 : ℝ) ≤ N := by positivity
  have heImpl : (e : ℝ) ≤ 10 ^ 8 * N := by exact_mod_cast he
  have hX : (N : ℝ) * ((p : ℝ) ^ (1 / 4 : ℝ) / 4) ≤
      (N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) / 3 - e := by
    nlinarith [mul_le_mul_of_nonneg_left h4 hN]
  have hg' : g ≤ ⌈g⌉₊ := Nat.le_ceil g
  calc ((2 * N : ℕ) : ℝ) * ((p : ℝ) ^ (1 / 4 : ℝ) / 8 * (g * E))
        = E * g * (N * ((p : ℝ) ^ (1 / 4 : ℝ) / 4)) := by push_cast; ring
    _ ≤ E * ⌈g⌉₊ * (N * ((p : ℝ) ^ (1 / 4 : ℝ) / 4)) := by gcongr
    _ ≤ _ := by gcongr

theorem heightOneSpectrumMemMul {L M M' : Type} [Field L] [NumberField L] [Field M] [NumberField M]
    [Algebra L M] [FiniteDimensional L M] [IsGalois L M] [Field M'] [NumberField M']
    [Algebra M M'] [Algebra L M'] [IsScalarTower L M M'] (ι : L →+* ℂ) {p : ℕ} [Fact p.Prime]
    (hp : 10 ^ 40 ≤ p) (τ : Fin 2 → ℍ) (j : Fin 2 → L) (ξ : Fin 2 → Fin 3 → (Fin 2 → ZMod p) → L)
    (hτ : ∀ i, ι (j i) = modularFormDiscriminant (τ i) ∧ j i ≠ 0 ∧ j i ≠ 1728 ∧ ∀ k v, ι (ξ i k v) = periodPair_2 k p v (τ i))
    {κ : M →+* ℂ} {ζ : M} (hζ : IsPrimitiveRoot ζ p)
    (algebraMapInProof_174 : κ.comp (algebraMap L M) = ι) {W : WeierstrassCurve L} (hΔ : W.Δ ≠ 0)
    (P : NumberFieldMvPolynomialCondition L M W p κ ζ) (hjW : jInv W = j 0) (γ₀ : SL(2, ℤ)) (isSymmInProof_32 : P.τ = γ₀ • τ 0)
    (κ' : M' →+* ℂ) (hκ' : κ'.comp (algebraMap M M') = κ)
    (fieldRangeInProof_5 : ∀ c : ℕ, c = 0 ∨ c = 1728 → ZModPeriodPairCondition κ'.fieldRange p c)
    {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → subringInProof_6 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → subringInProof_6 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : RedAlgebraMapMapAlgebraMapOnFunData t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (e : ℕ) (hle : ∀ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t →
      AnalyticAt ℂ (fun z => R ψ' (τ 0) (ofComplex z)) (τ 1) ∧
        (e : ℕ∞) ≤ analyticOrderAt (fun z => R ψ' (τ 0) (ofComplex z)) (τ 1))
    (H : ℂ → ℂ) (hH : AnalyticAt ℂ H (τ 1))
    (nhdsInProof : ∀ᶠ z in nhds ((τ 1 : ℍ) : ℂ),
      R ψ (τ 0) (ofComplex z) = (modularFormDiscriminant (ofComplex z) - modularFormDiscriminant (τ 1)) ^ e * H z)
    (germInProof_15 : e ≤ A / p) (ρ : M') (hρ : κ' ρ = H (τ 1)) (kInProof : ρ ≠ 0)
    (Z : Finset (HeightOneSpectrum (𝓞 L))) (g : HeightOneSpectrum (𝓞 L) → ℝ)
    (hZImpl : ∀ w ∈ Z, vAdd w (6 * p : L) = 0 ∧ 0 ≤ vAdd w (j 0) ∧ 0 < g w ∧ g w ≤ vAdd w (j 0 - j 1) ∧
             (∀ c : L, c = 0 ∨ c = 1728 → 0 < vAdd w (j 0 - c) → g w ≤ vAdd w (j 0 - c)) ∧
             ∃ S : Matrix (Fin 2) (Fin 2) (ZMod p), S.det = 1 ∧ (S.adjugate * ψ).trace = 0 ∧
               ∀ k v, v ≠ 0 → w.valuation L (ξ 1 k (S.mulVec v) - ξ 0 k v) < 1) :
    (∀ w' : HeightOneSpectrum (𝓞 M'), MinVAddVAddCondition p A (2 * N) ρ
      (algebraMap L M' (j 0)) (algebraMap L M' (j 1)) w'
      ((p : ℝ) ^ (1 / 4 : ℝ) / 8 * ∑ w ∈ Z,
        if AsIdealComapCondition w' w then g w * asIdealRamificationIdx (F := L) w' else 0)) ∧
    ∀ σ : M' →+* ℂ, log ‖σ ρ‖ ≤ 10 ^ 30 * ((2 * N : ℕ) : ℝ) *
      (log⁺ ‖σ (algebraMap L M' (j 0))‖ + log⁺ ‖σ (algebraMap L M' (j 1))‖ + log p ^ 3) := by
  have hι : ∀ x : L, κ' (algebraMap L M' x) = ι x := fun x => by
    rw [IsScalarTower.algebraMap_apply L M M']
    exact (RingHom.congr_fun hκ' _).trans (RingHom.congr_fun algebraMapInProof_174 x)
  have hE : ∀ x ∈ subringInProof_6 p, x ∈ κ'.fieldRange :=
    xMemFieldRange_3 κ' (hζ.map_of_injective (algebraMap M M').injective)
  have hcoe : ∀ y : M', ((κ'.rangeRestrictFieldEquiv y : κ'.fieldRange) : ℂ) = κ' y := fun y =>
    RingHom.rangeRestrictFieldEquiv_apply_coe κ' y
  obtain ⟨Q, hQ, hdegImpl, hφ⟩ := RedAlgebraMapMapAlgebraMapOnFunData.mvPolynomialIdentity_99 hR
  obtain ⟨φ₀, -, hφ₀, hRingEquivRefl⟩ := hφ (RingEquiv.refl _)
  have hfac : ∀ z₁ z₂ : ℍ, Q.map (MvPolynomial.eval₂Hom (subringInProof_6 p).subtype
      ![modularFormDiscriminant z₁, modularFormDiscriminant z₂]) = ∏ ψ ∈ Finset.univ.filter
        (fun ψ : Matrix (Fin 2) (Fin 2) (ZMod p) => ψ.det = t), (X - C (R ψ z₁ z₂)) := by
    intro z₁ z₂
    have h := hRingEquivRefl z₁ z₂
    rw [RingEquiv.toRingHom_refl, RingHom.comp_id] at h
    simpa only [hφ₀ rfl] using h
  have hj0 : modularFormDiscriminant (τ 1) ≠ 0 := by
    rw [← (hτ 1).1]
    exact (map_ne_zero ι).2 (hτ 1).2.1
  have hInvariant : modularFormDiscriminant (τ 1) ≠ 1728 := by
    rw [← (hτ 1).1]
    intro h
    apply (hτ 1).2.2.1
    apply ι.injective
    rw [h, map_ofNat]
  have hx : ∀ i, ((κ'.rangeRestrictFieldEquiv (algebraMap L M' (j i)) : κ'.fieldRange) : ℂ) =
      modularFormDiscriminant (τ i) := fun i => by rw [hcoe, hι, (hτ i).1]
  have familyInProof_3 : H (τ 1) ∈ κ'.fieldRange := by
    rw [← hρ]
    exact RingHom.mem_fieldRange.2 ⟨ρ, rfl⟩
  have hSubmoduleEqBy : (⟨H (τ 1), familyInProof_3⟩ : κ'.fieldRange) = κ'.rangeRestrictFieldEquiv ρ :=
    Subtype.ext ((hcoe ρ).trans hρ).symm
  obtain ⟨hdivImpl, oneLeExpExp⟩ := natDegreeDvdCoeff hR Q hQ hfac ψ hψ (τ 0) (τ 1) hj0 hInvariant e hle
    H hH.continuousAt nhdsInProof κ'.fieldRange hE _ _ (hx 0) (hx 1) familyInProof_3
  rw [hSubmoduleEqBy] at oneLeExpExp
  have hsymm : ∀ y : M', κ'.rangeRestrictFieldEquiv.symm.toRingHom
      (κ'.rangeRestrictFieldEquiv y) = y := fun y => κ'.rangeRestrictFieldEquiv.symm_apply_apply y
  refine ⟨fun w' => ?_, fun σ => ?_⟩
  · obtain ⟨blowupInProof, hPolynomialIdentity_9⟩ := natDegreeDvdCoeff_2 κ'.rangeRestrictFieldEquiv.symm.toRingHom
      (subringInProof_121 p κ'.fieldRange hE) Q _ _ _ e hdivImpl oneLeExpExp
    rw [hsymm, hsymm] at blowupInProof
    rw [hsymm, hsymm, hsymm] at hPolynomialIdentity_9
    have hθ : ∀ x, IsIntegral ℤ ((κ'.rangeRestrictFieldEquiv.symm.toRingHom.comp
        (subringInProof_121 p κ'.fieldRange hE)) x) := fun x => by
      rw [← isIntegral_algHom_iff κ'.toIntAlgHom κ'.injective]
      have h : κ'.toIntAlgHom ((κ'.rangeRestrictFieldEquiv.symm.toRingHom.comp
          (subringInProof_121 p κ'.fieldRange hE)) x) = (x : ℂ) := by
        show κ' (κ'.rangeRestrictFieldEquiv.symm (subringInProof_121 p κ'.fieldRange hE x)) = (x : ℂ)
        rw [RingHom.rangeRestrictFieldEquiv_apply_symm_apply]
        rfl
      rw [h]
      exact isIntegralInProof_132 x.2
    have hbase := vAddBound_5 w' _ hθ Q hQ A p hdegImpl _ _ e blowupInProof ρ
      hPolynomialIdentity_9
    unfold MinVAddVAddCondition
    by_cases hex : ∃ w ∈ Z, AsIdealComapCondition w' w
    · obtain ⟨w, complexInProof_13, hw'⟩ := hex
      have hsum : (∑ v ∈ Z, if AsIdealComapCondition w' v then g v * (asIdealRamificationIdx (F := L) w' : ℝ)
          else 0) = g w * asIdealRamificationIdx (F := L) w' := by
        rw [Finset.sum_eq_single w]
        · simp [hw']
        · intro v _ hvw
          have hvImpl : ¬ AsIdealComapCondition w' v := fun hvImpl => hvw (HeightOneSpectrum.ext (hvImpl.symm.trans hw'))
          simp [hvImpl]
        · intro h
          exact absurd complexInProof_13 h
      let w'' : HeightOneSpectrum (𝓞 M) := HeightOneSpectrum.under (𝓞 M) w'
      have h₁ : AsIdealComapCondition w' w'' := rfl
      have h₂ : AsIdealComapCondition w'' w := by
        show Ideal.comap _ (Ideal.comap _ _) = w.asIdeal
        rw [← hw', Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
      have hloc := wVAdd ι hp τ j ξ hτ hζ algebraMapInProof_174 hΔ P hjW γ₀ isSymmInProof_32 κ' hκ' fieldRangeInProof_5 hR ψ hψ e
        hle H hH nhdsInProof ρ hρ kInProof w w'' w' h₁ h₂ (g w) (hZImpl w complexInProof_13)
      have he : e ≤ 10 ^ 8 * N := germInProof_15.trans (Nat.div_le_of_le_mul (by
        calc A ≤ 10 ^ 8 * p * N := hR.pole
          _ = p * (10 ^ 8 * N) := by ring))
      have hSphereMembership := subBound_2 (E := asIdealRamificationIdx (F := M) w' * asIdealRamificationIdx (F := L) w'')
        hp he (hZImpl w complexInProof_13).2.2.1
      have hpb : minVAdd p A w' (algebraMap L M' (j 0)) (algebraMap L M' (j 1)) ≤ 0 := by
        unfold minVAdd
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (add_nonpos (min_le_left _ _) (min_le_left _ _))
      rw [hsum, wAsIdeal w w'' w' h₁ h₂]
      linarith
    · have hsum : (∑ v ∈ Z, if AsIdealComapCondition w' v then g v * (asIdealRamificationIdx (F := L) w' : ℝ)
          else 0) = 0 :=
        Finset.sum_eq_zero fun v hvImpl => by
          simp [show ¬ AsIdealComapCondition w' v from fun h => hex ⟨v, hvImpl, h⟩]
      rw [hsum, mul_zero, mul_zero, add_zero]
      exact hbase
  · have h := logBound_312 hp hR Q hQ
      (fun σ' => by
        obtain ⟨φ', h1, -, h3⟩ := hφ σ'
        exact ⟨φ', h1, h3⟩) κ'.fieldRange hE _ _ _ e hdivImpl oneLeExpExp
      (σ.comp κ'.rangeRestrictFieldEquiv.symm.toRingHom)
    simpa only [RingHom.comp_apply, hsymm] using h

end Corollaries.LargeModPImage
