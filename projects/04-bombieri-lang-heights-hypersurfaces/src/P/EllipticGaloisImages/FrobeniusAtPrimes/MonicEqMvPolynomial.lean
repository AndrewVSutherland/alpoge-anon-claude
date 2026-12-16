module
public import P.EllipticGaloisImages.FrobeniusAtPrimes.XRepAlgebraMap
public import P.EllipticGaloisImages.FrobeniusAtPrimes.ValuationEqOne
public import P.EllipticGaloisImages.FrobeniusAtPrimes.ValuationLeOne
public import P.EllipticGaloisImages.TateParameters.JInvIdentity
public import P.EllipticGaloisImages.FrobeniusAtPrimes.ZModNeMulVec
public import P.EllipticGaloisImages.FrobeniusAtPrimes.NormLeDist
public import P.EllipticGaloisImages.FrobeniusAtPrimes.SummableExpConditionMul
public import P.EllipticGaloisImages.InertiaSubgroupsOfGL2.WithZeroMulIntToNNReal
public import P.EllipticGaloisImages.QExpansionPrinciple.EvalEqZero

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups NNReal Manifold

private lemma mulNotMemAsIdeal {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field M] [NumberField M] [Algebra L M] {p l : ℕ} (hp : p.Prime) (hl : l.Prime)
    (hLBound : 5 ≤ l) (hlpImpl : l ≠ p) (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal) :
    ((6 * p : ℕ) : 𝓞 M) ∉ w'.asIdeal := by
  intro h
  have hL : ((6 * p : ℕ) : 𝓞 L) ∈ w.asIdeal := by
    rw [← hw', Ideal.mem_comap, map_natCast]
    exact h
  have hK : ((6 * p : ℕ) : 𝓞 K) ∈ q.asIdeal := by
    rw [← hw, Ideal.mem_comap, map_natCast]
    exact hL
  have hlq : ((l : ℕ) : 𝓞 K) ∈ q.asIdeal := by
    rw [← hq]
    exact Ideal.absNorm_mem q.asIdeal
  have hcop : Nat.Coprime l (6 * p) := by
    rw [Nat.Prime.coprime_iff_not_dvd hl]
    intro hd
    rcases (Nat.Prime.dvd_mul hl).1 hd with h6Impl | hpd
    · have := Nat.le_of_dvd (by norm_num) h6Impl
      interval_cases l
      · norm_num at h6Impl
      · norm_num at hl
    · exact hlpImpl ((Nat.prime_dvd_prime_iff_eq hl hp).1 hpd)
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 hcop
  have h1 : (1 : 𝓞 K) = (a : 𝓞 K) * ((l : ℕ) : 𝓞 K) + (b : 𝓞 K) * ((6 * p : ℕ) : 𝓞 K) := by
    have := congrArg (Int.cast : ℤ → 𝓞 K) hab
    push_cast at this ⊢
    exact this.symm
  exact q.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (h1 ▸ q.asIdeal.add_mem
    (q.asIdeal.mul_mem_left _ hlq) (q.asIdeal.mul_mem_left _ hK)))

private noncomputable def valuationFieldRange {M : Type} [Field M] [NumberField M] (ιM : M →+* ℂ)
    (w' : HeightOneSpectrum (𝓞 M)) : Valuation ιM.fieldRange ℝ≥0 :=
  ((w'.valuation M).map (WithZeroMulInt.toNNReal (e := 2) two_ne_zero)
    (WithZeroMulInt.toNNReal_strictMono one_lt_two).monotone).comap
    (ιM.rangeRestrictFieldEquiv.symm : ιM.fieldRange →+* M)

private lemma withZeroMulIntIdentity_4 {M : Type} [Field M] [NumberField M] (ιM : M →+* ℂ)
    (w' : HeightOneSpectrum (𝓞 M)) (k : ιM.fieldRange) :
    valuationFieldRange ιM w' k = WithZeroMulInt.toNNReal (e := 2) two_ne_zero
      (w'.valuation M (ιM.rangeRestrictFieldEquiv.symm k)) := rfl

private lemma rangeRestrictFieldEquivEqX {M : Type} [Field M] (ιM : M →+* ℂ) (x : M) :
    ιM.rangeRestrictFieldEquiv.symm ⟨ιM x, ιM.mem_fieldRange_self x⟩ = x :=
  (RingEquiv.symm_apply_eq _).2 rfl

private lemma isPrimitiveRoot_3 (p : ℕ) [Fact p.Prime] : IsPrimitiveRoot (zModStdAddChar p) p := by
  have hpowImpl : ∀ l : ℕ, zModStdAddChar p ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [zModStdAddChar, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  refine IsPrimitiveRoot.iff_def _ _ |>.2 ⟨?_, fun l hl => ?_⟩
  · rw [hpowImpl, ZMod.natCast_self, AddChar.map_zero_eq_one]
  · rw [hpowImpl, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at hl
    exact (ZMod.natCast_eq_zero_iff l p).1 (ZMod.injective_stdAddChar hl)

private lemma mvPolynomialIdentity_175 {R S : Type} [CommRing R] [CommRing S] (f : R ≃+* S)
    (Q : Polynomial (MvPolynomial (Fin 2) R)) (x : Fin 2 → R) (y : R) :
    f ((Q.map (MvPolynomial.eval x)).eval y) =
      ((Q.map (MvPolynomial.map (f : R →+* S))).map (MvPolynomial.eval (f ∘ x))).eval (f y) := by
  have h : (MvPolynomial.eval (f ∘ x)).comp (MvPolynomial.map (f : R →+* S)) =
      (f : R →+* S).comp (MvPolynomial.eval x) := by
    ext <;> simp
  rw [Polynomial.map_map, h, ← Polynomial.map_map]
  exact (Polynomial.eval₂_at_apply (f : R →+* S) y).symm.trans (Polynomial.eval_map _ _).symm

open Classical in
theorem monicEqMvPolynomial_2 (hT : KroneckerSymmetricSeparationData) {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime]
    (hp : 1000 ≤ p) (W : Fin 2 → WeierstrassCurve K) (hΔ : ∀ i, (W i).Δ ≠ 0)
    (e : ∀ i, (Fin 2 → ZMod p) →+ ((W i).baseChange L).toAffine.Point)
    (he : ∀ i, Function.Injective (e i) ∧ ∀ T, p • T = 0 → T ∈ (e i).range) (τ : Fin 2 → ℍ)
    (hτ : ∀ i, ∃ Λ : PeriodPair, CorollariesCondition_2 ((W i).map (ι.comp (algebraMap K L))) Λ ∧
      (τ i : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e i v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L (W i).b₂) / 12)
    {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → subringInProof_6 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → subringInProof_6 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : RedAlgebraMapMapAlgebraMapOnFunData t N A r b β n m R) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ρ : L)
    (hρ : ι ρ = R ψ (τ 0) (τ 1)) (l : ℕ) (hl : l.Prime) (hLBound : 5 ≤ l) (hlpImpl : l ≠ p) {M : Type} [Field M] [NumberField M] [Algebra L M] (ιM : M →+* ℂ)
    (algebraMapInProof_164 : ιM.comp (algebraMap L M) = ι) (hζ : ∃ z : M, ιM z = zModStdAddChar p)
    (hcmImpl : ∀ (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = l → NullCondition A τ₀ τ₀ →
      (∃ x : M, ιM x = modularFormDiscriminant τ₀) ∧ ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 →
        ∃ x : M, ιM x = corollariesInProof_2 k p * periodPair_2 k p v τ₀)
    (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal)
    (τ₀ : Fin 2 → ℍ) (A₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ) (hA₀ : ∀ i, (A₀ i).det = l)
    (nullCondition_18 : ∀ i, NullCondition (A₀ i) (τ₀ i) (τ₀ i)) (j₀ : Fin 2 → M) (hMulLeAdd : ∀ i, ιM (j₀ i) = modularFormDiscriminant (τ₀ i))
    (hValuationIdentity_14 : ∀ i, w'.valuation M (j₀ i) = 1 ∧ w'.valuation M (j₀ i - 1728) = 1)
    (hmatchImpl : ∀ i (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 → ∃ x : M,
      ιM x = corollariesInProof_2 k p * periodPair_2 k p v (τ₀ i) ∧
      w'.valuation M (algebraMap L M (xRepAlgebraMap k p (W i) (e i v)) - x) < 1)
    (X₀ : Matrix (Fin 2) (Fin 2) ℤ) (hValuationIdentity_3 : NullCondition X₀ (τ₀ 0) (τ₀ 1)) (K₀ : ℕ)
    (naturalInProof_53 : ∀ k : ℕ, 1 ≤ k → k ≤ K₀ → ZModDetCondition ψ ((k : ℤ) • X₀)) :
    ∃ (Q : Polynomial (MvPolynomial (Fin 2) M)) (evalIff_6 : M), Q.Monic ∧
      (∀ i (s : Fin 2 →₀ ℕ), w'.valuation M ((Q.coeff i).coeff s) ≤ 1) ∧ w'.valuation M evalIff_6 = 1 ∧
      (Q.map (MvPolynomial.eval (fun i => algebraMap L M (algebraMap K L (jInv (W i)))))).eval
        (algebraMap L M ρ * evalIff_6) = 0 ∧
      ∀ i, ∃ C δ : ℝ, 0 < δ ∧ ∀ (z₁ z₂ : ℍ) (ε : ℝ), ε < δ → dist z₁ (τ₀ 0) ≤ ε →
        dist z₂ (τ₀ 1) ≤ ε → ‖MvPolynomial.eval ![modularFormDiscriminant z₁, modularFormDiscriminant z₂] ((Q.coeff i).map ιM)‖ ≤
          C * ε ^ ((Q.natDegree - i) * (N * K₀)) := by
  classical
  obtain ⟨hMulBoundIdentity_2, hPowIdentity_17⟩ := hζ
  have hValueNonneg_41 : 7 ≤ p := by omega
  have valuationInProof_87 := mulNotMemAsIdeal (Fact.out : p.Prime) hl hLBound hlpImpl q hq w hw w' hw'
  set Ξ : (Fin 2 → ZMod p) → ℍ → ℂ := fun v z => (corollariesInProof_2 0 p : ℂ) * periodPair_2 0 p v z with powerSeriesCoeff_13
  let red : SL(2, ℤ) → SL(2, ZMod p) := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p))
  have hred : ∀ γ : SL(2, ℤ), (red γ : Matrix (Fin 2) (Fin 2) (ZMod p)) = γ.1.map ((↑) : ℤ → ZMod p) :=
    fun γ => rfl
  have hPowEqMatrix : ∀ (γ : SL(2, ℤ)) (v : Fin 2 → ZMod p) (z : ℍ),
      Ξ v (γ • z) = Ξ ((red γ)⁻¹.1.mulVec v) z := by
    intro γ v z
    have h := hT.symmetricInProof 0 p γ ((red γ)⁻¹.1.mulVec v) z
    rw [← hred, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec] at h
    simp only [powerSeriesCoeff_13, h]
  have algebraMapInProof_147 : ∀ (g : SL(2, ZMod p)) (v : Fin 2 → ZMod p), v ≠ 0 → g.1.mulVec v ≠ 0 := by
    intro g v hvImpl h
    apply hvImpl
    rw [← Matrix.one_mulVec v, ← Matrix.SpecialLinearGroup.coe_one, ← inv_mul_cancel g,
      Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
  have algebraMapInProof_159 : ∀ v : Fin 2 → ZMod p, v ≠ 0 → MDiff (Ξ v) := fun v hvImpl =>
    (hT.symmetricInProof_2 0 p v hvImpl).choose_spec.2.1
  set S : Finset SL(2, ZMod p) := Finset.univ.filter fun g => g ≠ 1 ∧ g ≠ -1 with hS
  have hgood : ∀ g ∈ S, ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧ (g⁻¹).1.mulVec a ≠ a ∧ (g⁻¹).1.mulVec a ≠ -a := by
    intro g hg
    rw [hS, Finset.mem_filter] at hg
    refine zModNeMulVec g⁻¹ (inv_ne_one.2 hg.2.1) fun h => hg.2.2 ?_
    rw [← inv_inv g, h]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  choose! a ha using hgood
  set b : SL(2, ZMod p) → Fin 2 → ZMod p := fun g => (g⁻¹).1.mulVec (a g) with hb
  have hb0Impl : ∀ g ∈ S, b g ≠ 0 := fun g hg => algebraMapInProof_147 _ _ (ha g hg).1
  have hZMod_8 : ∀ i, ∃ hyInProof_2 : (Fin 2 → ZMod p) → M, ∀ v, v ≠ 0 →
      ιM (hyInProof_2 v) = corollariesInProof_2 0 p * periodPair_2 0 p v (τ₀ i) := by
    intro i
    choose! f hf using (hcmImpl (τ₀ i) (A₀ i) (hA₀ i) (nullCondition_18 i)).2 0
    exact ⟨f, hf⟩
  choose hyInProof_2 submoduleMatrix_218 using hZMod_8
  set μ₀ := N * K₀ with hμ₀
  set T : Fin 2 → ℍ → ℂ := fun i z => ∏ g ∈ S, (Ξ (a g) z - ιM (hyInProof_2 i (b g))) ^ μ₀ with hT'
  have hMemFieldRangeSelf : X₀ ≠ 0 := by
    rintro rfl
    simp [NullCondition] at hValuationIdentity_3
  have hInjectiveEqBy_11 : Function.Injective fun k : ℕ => (k : ℤ) • X₀ := by
    intro k k' h
    have h' : ((k : ℤ) - k') • X₀ = 0 := by
      simp only at h
      rw [sub_smul, h, sub_self]
    rcases smul_eq_zero.1 h' with h'' | h''
    · exact_mod_cast sub_eq_zero.1 h''
    · exact absurd h'' hMemFieldRangeSelf
  set s : Finset (Matrix (Fin 2) (Fin 2) ℤ) := (Finset.Icc 1 K₀).image fun k : ℕ => (k : ℤ) • X₀ with hs_defImpl
  have hscard : s.card = K₀ := by
    rw [hs_defImpl, Finset.card_image_of_injective _ hInjectiveEqBy_11, Nat.card_Icc]
    omega
  have hs : ∀ X ∈ s, ZModDetCondition ψ X ∧ NullCondition X (τ₀ 0) (τ₀ 1) ∧ -X ∉ s := by
    intro X hX
    rw [hs_defImpl, Finset.mem_image] at hX
    obtain ⟨k, hk, rfl⟩ := hX
    rw [Finset.mem_Icc] at hk
    refine ⟨naturalInProof_53 k hk.1 hk.2, ⟨?_, ?_⟩, ?_⟩
    · rw [Matrix.det_smul, Fintype.card_fin]
      have : (0 : ℤ) < k := by exact_mod_cast hk.1
      exact mul_pos (pow_pos this 2) hValuationIdentity_3.1
    · simp only [Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
      linear_combination (k : ℂ) * hValuationIdentity_3.2
    · rw [hs_defImpl, Finset.mem_image]
      rintro ⟨k', hk', h⟩
      rw [Finset.mem_Icc] at hk'
      have h' : ((k' : ℤ) + k) • X₀ = 0 := by rw [add_smul, h, neg_add_cancel]
      rcases smul_eq_zero.1 h' with h'' | h''
      · omega
      · exact hMemFieldRangeSelf h''
  set submonoidInProof_2 := ιM.fieldRange
  set v' := valuationFieldRange ιM w' with hv'
  have hKx : ∀ x : M, ιM x ∈ submonoidInProof_2 := fun x => ιM.mem_fieldRange_self x
  have hHscard : ∀ x : M, v' ⟨ιM x, hKx x⟩ =
      WithZeroMulInt.toNNReal (e := 2) two_ne_zero (w'.valuation M x) := by
    intro x
    rw [hv', withZeroMulIntIdentity_4, rangeRestrictFieldEquivEqX]
  have hValuationIff_5 : ∀ x : M, v' ⟨ιM x, hKx x⟩ ≤ 1 ↔ w'.valuation M x ≤ 1 := fun x => by
    rw [hHscard]
    exact WithZeroMulInt.toNNReal_le_one_iff one_lt_two
  have fIdentity : VAddCondition ιM w' submonoidInProof_2 hKx v' := by
    intro x hx
    rw [hHscard]
    apply NNReal.coe_injective
    rw [withZeroMulIntToNNReal w' x hx, NNReal.coe_zpow, NNReal.coe_ofNat]
  set A : Subring ℂ := v'.integer.map submonoidInProof_2.subtype
  have hAlgebraMapEqBy_11 : ∀ z ∈ A, ∃ h : z ∈ submonoidInProof_2, v' ⟨z, h⟩ ≤ 1 := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := Subring.mem_map.1 hz
    exact ⟨k.2, hk⟩
  have hValuation_3 : ∀ x : M, w'.valuation M x ≤ 1 → ιM x ∈ A := fun x hx =>
    Subring.mem_map.2 ⟨⟨ιM x, hKx x⟩, (hValuationIff_5 x).2 hx, rfl⟩
  have hpowImpl : hMulBoundIdentity_2 ^ p = 1 :=
    ιM.injective (by rw [map_pow, hPowIdentity_17, (isPrimitiveRoot_3 p).pow_eq_one, map_one])
  have hAlgebraMapEqBy_6 : (subringInProof_6 p : Set ℂ) ⊆ A := by
    have hZModEqBy : w'.valuation M hMulBoundIdentity_2 ≤ 1 :=
      (pow_le_one_iff (Fact.out : p.Prime).ne_zero).1 (by rw [← map_pow, hpowImpl, map_one])
    have hmem : zModStdAddChar p ∈ A := hPowIdentity_17 ▸ hValuation_3 hMulBoundIdentity_2 hZModEqBy
    exact Subring.closure_le.2 (Set.singleton_subset_iff.2 hmem)
  have hprim : IsPrimitiveRoot hMulBoundIdentity_2 p :=
    IsPrimitiveRoot.of_map_of_injective (f := ιM) (by rw [hPowIdentity_17]; exact isPrimitiveRoot_3 p)
      ιM.injective
  have hlev : ∀ i (γ : SL(2, ℤ)), γ.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ z, T i (γ • z) = T i z := by
    intro i γ hγ z
    have h1 : red γ = 1 := Subtype.ext (by rw [hred, hγ]; rfl)
    simp only [hT', hPowEqMatrix, h1, inv_one, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
  have hexpImpl : ∀ i (γ : SL(2, ℤ)), ∃ (B : ℕ) (φ : ℕ → ℂ), MDiffHasSumCondition p B (fun z => T i (γ • z)) φ ∧
      ∀ k, ∃ h : φ k ∈ submonoidInProof_2, v' ⟨φ k, h⟩ ≤ 1 := by
    intro i γ
    obtain ⟨B, φ, hφ, hE⟩ := periodPairGt_3 hT.symmetricInProof_2 A hAlgebraMapEqBy_6 S
      (fun g => (red γ)⁻¹.1.mulVec (a g)) (fun g hg => algebraMapInProof_147 _ _ (ha g hg).1)
      (fun g => ιM (hyInProof_2 i (b g))) (fun g hg => hValuation_3 _ (valuationLeOne_13 hT ιM p w' hl
        (τ₀ i) (A₀ i) (hA₀ i) (nullCondition_18 i) 0 (b g) (hb0Impl g hg) _ (submoduleMatrix_218 i _ (hb0Impl g hg)))) μ₀
    refine ⟨B, φ, ?_, fun k => hAlgebraMapEqBy_11 _ (hφ k)⟩
    convert hE using 2 with z
    simp only [hT']
    simp only [hPowEqMatrix]
    rfl
  have finsuppSingle_53 : ∀ i (γ : SL(2, ℤ)),
      (∀ δ : SL(2, ℤ), δ.1.map ((↑) : ℤ → ZMod p) = 1 → δ • τ₀ i ≠ γ • τ₀ i) →
      ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ (z : ℍ) (ε : ℝ), ε < r₀ → dist z (γ • τ₀ i) ≤ ε →
        ‖T i z‖ ≤ C * ε ^ (N * s.card) := by
    intro i γ hγ
    have hgSImpl : red γ ∈ S := by
      rw [hS, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun h => hγ γ ?_ rfl, fun h => hγ (-γ) ?_ (ModularGroup.SL_neg_smul _ _)⟩
      · rw [← hred, h]
        rfl
      · have hneg : red (-γ) = -red γ := by
          ext i j
          simp [red]
        rw [← hred, hneg, h, neg_neg]
        rfl
    obtain ⟨ha0, -, -⟩ := ha _ hgSImpl
    set g := red γ
    set f : ℍ → ℂ := fun z => Ξ (a g) z - ιM (hyInProof_2 i (b g))
    have rEqZero : f (γ • τ₀ i) = 0 := by
      show Ξ (a g) (γ • τ₀ i) - ιM (hyInProof_2 i (b g)) = 0
      rw [hPowEqMatrix, sub_eq_zero, submoduleMatrix_218 i _ (hb0Impl g hgSImpl)]
    obtain ⟨C₁, δ₁, hδ₁, hC₁⟩ :=
      normLeDist ((algebraMapInProof_159 _ ha0).sub mdifferentiable_const) (γ • τ₀ i)
    set submoduleZMod_128 : ℍ → ℂ := fun z => ∏ g' ∈ S.erase g, (Ξ (a g') z - ιM (hyInProof_2 i (b g'))) ^ μ₀
    have houseCoeff : Continuous submoduleZMod_128 := continuous_finsetProd _ fun g' hg' =>
      ((algebraMapInProof_159 _ (ha g' (Finset.mem_of_mem_erase hg')).1).continuous.sub continuous_const).pow _
    obtain ⟨δ₂, hδ₂, hR₂⟩ := Metric.continuous_iff.1 houseCoeff (γ • τ₀ i) 1 one_pos
    refine ⟨(max C₁ 0) ^ μ₀ * (‖submoduleZMod_128 (γ • τ₀ i)‖ + 1), min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z ε hε hz => ?_⟩
    have hd0Impl : 0 ≤ dist z (γ • τ₀ i) := dist_nonneg
    have hz₁ : dist z (γ • τ₀ i) < δ₁ := lt_of_le_of_lt hz (hε.trans_le (min_le_left _ _))
    have hz₂ : dist z (γ • τ₀ i) < δ₂ := lt_of_le_of_lt hz (hε.trans_le (min_le_right _ _))
    have hfz : ‖f z‖ ≤ max C₁ 0 * ε :=
      calc ‖f z‖ = ‖f z - f (γ • τ₀ i)‖ := by rw [rEqZero, sub_zero]
        _ ≤ C₁ * dist z (γ • τ₀ i) := hC₁ z hz₁
        _ ≤ max C₁ 0 * dist z (γ • τ₀ i) := mul_le_mul_of_nonneg_right (le_max_left _ _) hd0Impl
        _ ≤ max C₁ 0 * ε := mul_le_mul_of_nonneg_left hz (le_max_right _ _)
    have toExtInProof_20 : ‖submoduleZMod_128 z‖ ≤ ‖submoduleZMod_128 (γ • τ₀ i)‖ + 1 := by
      have h := hR₂ z hz₂
      rw [dist_eq_norm] at h
      linarith [norm_sub_norm_le (submoduleZMod_128 z) (submoduleZMod_128 (γ • τ₀ i))]
    have hsplit : T i z = f z ^ μ₀ * submoduleZMod_128 z :=
      (Finset.mul_prod_erase S (fun g' => (Ξ (a g') z - ιM (hyInProof_2 i (b g'))) ^ μ₀) hgSImpl).symm
    rw [hscard, ← hμ₀, hsplit, norm_mul, norm_pow]
    calc ‖f z‖ ^ μ₀ * ‖submoduleZMod_128 z‖ ≤ (max C₁ 0 * ε) ^ μ₀ * (‖submoduleZMod_128 (γ • τ₀ i)‖ + 1) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hfz _) toExtInProof_20 (norm_nonneg _)
            (pow_nonneg (mul_nonneg (le_max_right _ _) (hd0Impl.trans hz)) _)
      _ = (max C₁ 0) ^ μ₀ * (‖submoduleZMod_128 (γ • τ₀ i)‖ + 1) * ε ^ μ₀ := by rw [mul_pow]; ring
  obtain ⟨Q, isMaximalInProof_12, hAevalEqHmono, hSymmetricHprim, hIsRootEqBy⟩ := evalEqZero_23 hT.symmetricInProof_3 hprim hR ψ hψ submonoidInProof_2 hKx v'
    fIdentity s hs (hlev 0) (hlev 1) (hexpImpl 0) (hexpImpl 1) (finsuppSingle_53 0) (finsuppSingle_53 1)
  have hJLeK : ∀ i, modularFormDiscriminant (τ i) = ιM (algebraMap L M (algebraMap K L (jInv (W i)))) := by
    intro i
    obtain ⟨Λ, hΛ, complexInProof_17, -⟩ := hτ i
    rw [jInvIdentity hT.periodPair_7 _
      (by rw [WeierstrassCurve.map_Δ]; exact (map_ne_zero _).2 (hΔ i)) Λ hΛ (τ i) complexInProof_17,
      ← RingHom.comp_apply ιM, algebraMapInProof_164, jInv, jInv, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ,
      map_div₀, map_pow]
    simp [map_div₀, map_pow]
  set t : Fin 2 → M := fun i =>
    ∏ g ∈ S, (algebraMap L M (xRepAlgebraMap 0 p (W i) (e i (a g))) - hyInProof_2 i (b g)) ^ μ₀ with ht
  have hAlgebraMapNeMapNeZero_3 : ∀ i, ιM (t i) = T i (τ i) := by
    intro i
    simp only [ht, hT', map_prod, map_pow, map_sub]
    refine Finset.prod_congr rfl fun g hg => ?_
    rw [← RingHom.comp_apply ιM, algebraMapInProof_164,
      periodPairIdentity_3 ι p (W i) (e i) (he i) (τ i) (hτ i) (hΔ i) 0 (a g) (ha g hg).1]
  have htu : ∀ i, w'.valuation M (t i) = 1 := by
    intro i
    simp only [ht, map_prod, map_pow]
    refine Finset.prod_eq_one fun g hg => ?_
    obtain ⟨ha0, hNeInProof, hne'⟩ := ha g hg
    obtain ⟨x, hx, hxv⟩ := hmatchImpl i 0 (a g) ha0
    have hxe : x = hyInProof_2 i (a g) := ιM.injective (by rw [hx, submoduleMatrix_218 i _ ha0])
    have hsep := valuationEqOne_30 hT ιM p hValueNonneg_41 w' valuationInProof_87 (τ₀ i) (j₀ i) (hMulLeAdd i) (hValuationIdentity_14 i).1
      (hValuationIdentity_14 i).2 (hyInProof_2 i) (submoduleMatrix_218 i) (a g) (b g) ha0 (hb0Impl g hg) (Ne.symm hNeInProof)
      (fun h => hne' (neg_eq_iff_eq_neg.2 h).symm)
    rw [hxe] at hxv
    have hd : algebraMap L M (xRepAlgebraMap 0 p (W i) (e i (a g))) - hyInProof_2 i (b g) =
        (hyInProof_2 i (a g) - hyInProof_2 i (b g)) - (hyInProof_2 i (a g) - algebraMap L M (xRepAlgebraMap 0 p (W i) (e i (a g)))) := by
      ring
    rw [hd, Valuation.map_sub_eq_of_lt_left _ (by rw [hsep, Valuation.map_sub_swap]; exact hxv), hsep,
      one_pow]
  set eRImpl := ιM.rangeRestrictFieldEquiv
  have hRangeRestrictFieldEquivApplySymm : ∀ k : submonoidInProof_2, ιM (eRImpl.symm k) = k := fun k => ιM.rangeRestrictFieldEquiv_apply_symm_apply k
  have hdegImpl : (Q.map (MvPolynomial.map (eRImpl.symm : submonoidInProof_2 →+* M))).natDegree = Q.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (MvPolynomial.map_injective _ eRImpl.symm.injective) Q
  refine ⟨Q.map (MvPolynomial.map (eRImpl.symm : submonoidInProof_2 →+* M)), t 0 * t 1, isMaximalInProof_12.map _, fun i s' => ?_,
    by rw [map_mul, htu 0, htu 1, one_mul], ?_, fun i => ?_⟩
  · rw [Polynomial.coeff_map, MvPolynomial.coeff_map]
    have h := hAevalEqHmono i s'
    rwa [hv', withZeroMulIntIdentity_4, WithZeroMulInt.toNNReal_le_one_iff one_lt_two] at h
  · have h₁ : ∀ i, modularFormDiscriminant (τ i) ∈ submonoidInProof_2 := fun i => by
      rw [hJLeK i]
      exact hKx _
    have hy : R ψ (τ 0) (τ 1) * T 0 (τ 0) * T 1 (τ 1) ∈ submonoidInProof_2 := by
      rw [← hAlgebraMapNeMapNeZero_3 0, ← hAlgebraMapNeMapNeZero_3 1, ← hρ, ← algebraMapInProof_164, RingHom.comp_apply, ← map_mul, ← map_mul]
      exact hKx _
    have hx : (fun i => algebraMap L M (algebraMap K L (jInv (W i)))) =
        eRImpl.symm ∘ ![⟨_, h₁ 0⟩, ⟨_, h₁ 1⟩] := by
      funext i
      apply ιM.injective
      fin_cases i <;> simp [hRangeRestrictFieldEquivApplySymm, hJLeK]
    have hyv : algebraMap L M ρ * (t 0 * t 1) = eRImpl.symm ⟨_, hy⟩ := by
      apply ιM.injective
      rw [hRangeRestrictFieldEquivApplySymm]
      change _ = R ψ (τ 0) (τ 1) * T 0 (τ 0) * T 1 (τ 1)
      rw [map_mul, map_mul, hAlgebraMapNeMapNeZero_3 0, hAlgebraMapNeMapNeZero_3 1, ← RingHom.comp_apply ιM, algebraMapInProof_164, hρ, mul_assoc]
    rw [hx, hyv, ← mvPolynomialIdentity_175, hIsRootEqBy (τ 0) (τ 1) (h₁ 0) (h₁ 1) hy, map_zero]
  · obtain ⟨C, r₀, hr₀, hbdImpl⟩ := hSymmetricHprim i
    refine ⟨C, r₀, hr₀, fun z₁ z₂ ε hε h₁ h₂ => ?_⟩
    have hmapImpl : ((Q.map (MvPolynomial.map (eRImpl.symm : submonoidInProof_2 →+* M))).coeff i).map ιM =
        MvPolynomial.map submonoidInProof_2.subtype (Q.coeff i) := by
      rw [Polynomial.coeff_map, MvPolynomial.map_map]
      rw [show ιM.comp (eRImpl.symm : submonoidInProof_2 →+* M) = submonoidInProof_2.subtype from RingHom.ext fun k => hRangeRestrictFieldEquivApplySymm k]
    rw [hmapImpl, hdegImpl, hμ₀, ← hscard]
    exact hbdImpl z₁ z₂ ε hε h₁ h₂

end Corollaries
