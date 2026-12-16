module
public import P.EllipticGaloisImages.FrobeniusAtPrimes.IsFrobeniusAt
public import P.EllipticGaloisImages.InertiaSubgroupsOfGL2.WithZeroMulIntToNNReal
public import P.EllipticGaloisImages.QExpansionPrinciple.ZModPeriodPairCondition

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups NNReal

noncomputable def valuationFieldRange {M : Type} [Field M] [NumberField M] (ιM : M →+* ℂ)
    (w' : HeightOneSpectrum (𝓞 M)) : Valuation ιM.fieldRange ℝ≥0 :=
  ((w'.valuation M).map (WithZeroMulInt.toNNReal (e := 2) two_ne_zero)
    (WithZeroMulInt.toNNReal_strictMono one_lt_two).monotone).comap
    (ιM.rangeRestrictFieldEquiv.symm : ιM.fieldRange →+* M)

private lemma rangeRestrictFieldEquivEqX {M : Type} [Field M] (ιM : M →+* ℂ) (x : M) :
    ιM.rangeRestrictFieldEquiv.symm ⟨ιM x, ιM.mem_fieldRange_self x⟩ = x :=
  (RingEquiv.symm_apply_eq _).2 rfl

private lemma memFieldRangeSelfEqWithZeroMulInt {M : Type} [Field M] [NumberField M] (ιM : M →+* ℂ)
    (w' : HeightOneSpectrum (𝓞 M)) (x : M) :
    valuationFieldRange ιM w' ⟨ιM x, ιM.mem_fieldRange_self x⟩ =
      WithZeroMulInt.toNNReal (e := 2) two_ne_zero (w'.valuation M x) := by
  change WithZeroMulInt.toNNReal (e := 2) two_ne_zero
    (w'.valuation M (ιM.rangeRestrictFieldEquiv.symm ⟨ιM x, ιM.mem_fieldRange_self x⟩)) = _
  rw [rangeRestrictFieldEquivEqX]

private lemma isPrimitiveRoot_3 (p : ℕ) [Fact p.Prime] : IsPrimitiveRoot (zModStdAddChar p) p := by
  have hpowImpl : ∀ l : ℕ, zModStdAddChar p ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [zModStdAddChar, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  refine IsPrimitiveRoot.iff_def _ _ |>.2 ⟨?_, fun l hl => ?_⟩
  · rw [hpowImpl, ZMod.natCast_self, AddChar.map_zero_eq_one]
  · rw [hpowImpl, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at hl
    exact (ZMod.natCast_eq_zero_iff l p).1 (ZMod.injective_stdAddChar hl)

theorem memFieldRangeSelfIffValuation {M : Type} [Field M] [NumberField M] (ιM : M →+* ℂ)
    (w' : HeightOneSpectrum (𝓞 M)) (x : M) :
    valuationFieldRange ιM w' ⟨ιM x, ιM.mem_fieldRange_self x⟩ ≤ 1 ↔ w'.valuation M x ≤ 1 := by
  rw [memFieldRangeSelfEqWithZeroMulInt]
  exact WithZeroMulInt.toNNReal_le_one_iff one_lt_two

theorem fieldRangeMemFieldRangeSelf {M : Type} [Field M] [NumberField M] (ιM : M →+* ℂ)
    (w' : HeightOneSpectrum (𝓞 M)) :
    VAddCondition ιM w' ιM.fieldRange ιM.mem_fieldRange_self (valuationFieldRange ιM w') := by
  intro x hx
  rw [memFieldRangeSelfEqWithZeroMulInt]
  apply NNReal.coe_injective
  rw [withZeroMulIntToNNReal w' x hx, NNReal.coe_zpow, NNReal.coe_ofNat]

theorem fieldRangeLeOne {M : Type} [Field M] [NumberField M] (ιM : M →+* ℂ)
    (w' : HeightOneSpectrum (𝓞 M)) (p : ℕ) [Fact p.Prime] (hζ : ∃ z : M, ιM z = zModStdAddChar p) :
    (∃ ζ : M, IsPrimitiveRoot ζ p) ∧ ∃ A : Subring ℂ, (subringInProof_6 p : Set ℂ) ⊆ A ∧
      (∀ x : M, w'.valuation M x ≤ 1 → ιM x ∈ A) ∧
      ∀ z ∈ A, ∃ h : z ∈ ιM.fieldRange, valuationFieldRange ιM w' ⟨z, h⟩ ≤ 1 := by
  obtain ⟨hMulBoundIdentity_2, hPowIdentity_17⟩ := hζ
  have hpowImpl : hMulBoundIdentity_2 ^ p = 1 :=
    ιM.injective (by rw [map_pow, hPowIdentity_17, (isPrimitiveRoot_3 p).pow_eq_one, map_one])
  refine ⟨⟨hMulBoundIdentity_2, IsPrimitiveRoot.of_map_of_injective (f := ιM)
    (by rw [hPowIdentity_17]; exact isPrimitiveRoot_3 p) ιM.injective⟩,
    (valuationFieldRange ιM w').integer.map ιM.fieldRange.subtype, ?_, ?_, ?_⟩
  · have hZModEqBy : w'.valuation M hMulBoundIdentity_2 ≤ 1 :=
      (pow_le_one_iff (Fact.out : p.Prime).ne_zero).1 (by rw [← map_pow, hpowImpl, map_one])
    have hmem : zModStdAddChar p ∈ (valuationFieldRange ιM w').integer.map ιM.fieldRange.subtype :=
      Subring.mem_map.2 ⟨⟨ιM hMulBoundIdentity_2, ιM.mem_fieldRange_self hMulBoundIdentity_2⟩,
        (memFieldRangeSelfIffValuation ιM w' hMulBoundIdentity_2).2 hZModEqBy, hPowIdentity_17⟩
    exact Subring.closure_le.2 (Set.singleton_subset_iff.2 hmem)
  · intro x hx
    exact Subring.mem_map.2 ⟨⟨ιM x, ιM.mem_fieldRange_self x⟩, (memFieldRangeSelfIffValuation ιM w' x).2 hx, rfl⟩
  · intro z hz
    obtain ⟨k, hk, rfl⟩ := Subring.mem_map.1 hz
    exact ⟨k.2, hk⟩

theorem mulNotMemAsIdeal {K L M : Type} [Field K] [NumberField K] [Field L]
    [Algebra K L] [Field M] [Algebra L M] {p l : ℕ} (hp : p.Prime) (hl : l.Prime)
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

theorem cardEqNullCondition_2 {p : ℕ} [Fact p.Prime] (ψ : Matrix (Fin 2) (Fin 2) (ZMod p))
    {X₀ : Matrix (Fin 2) (Fin 2) ℤ} {τ₁ τ₂ : ℍ} (hValuationIdentity_3 : NullCondition X₀ τ₁ τ₂) (K₀ : ℕ)
    (naturalInProof_53 : ∀ k : ℕ, 1 ≤ k → k ≤ K₀ → ZModDetCondition ψ ((k : ℤ) • X₀)) :
    ∃ s : Finset (Matrix (Fin 2) (Fin 2) ℤ), s.card = K₀ ∧
      ∀ X ∈ s, ZModDetCondition ψ X ∧ NullCondition X τ₁ τ₂ ∧ -X ∉ s := by
  have hMemFieldRangeSelf : X₀ ≠ 0 := by
    rintro rfl
    simp [NullCondition] at hValuationIdentity_3
  have hinj : Function.Injective fun k : ℕ => (k : ℤ) • X₀ := by
    intro k k' h
    have h' : ((k : ℤ) - k') • X₀ = 0 := by
      simp only at h
      rw [sub_smul, h, sub_self]
    rcases smul_eq_zero.1 h' with h'' | h''
    · exact_mod_cast sub_eq_zero.1 h''
    · exact absurd h'' hMemFieldRangeSelf
  refine ⟨(Finset.Icc 1 K₀).image fun k : ℕ => (k : ℤ) • X₀, ?_, fun X hX => ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Nat.card_Icc]
    omega
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hX
  rw [Finset.mem_Icc] at hk
  refine ⟨naturalInProof_53 k hk.1 hk.2, ⟨?_, ?_⟩, ?_⟩
  · rw [Matrix.det_smul, Fintype.card_fin]
    have : (0 : ℤ) < k := by exact_mod_cast hk.1
    exact mul_pos (pow_pos this 2) hValuationIdentity_3.1
  · simp only [Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
    linear_combination (k : ℂ) * hValuationIdentity_3.2
  · rw [Finset.mem_image]
    rintro ⟨k', hk', h⟩
    rw [Finset.mem_Icc] at hk'
    have h' : ((k' : ℤ) + k) • X₀ = 0 := by rw [add_smul, h, neg_add_cancel]
    rcases smul_eq_zero.1 h' with h'' | h''
    · omega
    · exact hMemFieldRangeSelf h''

end Corollaries
