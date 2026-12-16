module
public import P.EllipticGaloisImages.QExpansionPrinciple.ZModNeSub
public import P.EllipticGaloisImages.QExpansionPrinciple.ValuationMembership
public import P.EllipticGaloisImages.QExpansionPrinciple.PeriodPairDistinct
public import P.EllipticGaloisImages.QExpansionPrinciple.Corollaries
import P.EllipticGaloisImages.TorsionQExpansions.Corollaries
import P.EllipticGaloisImages.TorsionQExpansions.OutPrime2
import P.EllipticGaloisImages.TorsionQExpansions.HabHprod
import P.EllipticGaloisImages.TorsionQExpansions.UnivFilter
import P.EllipticGaloisImages.TorsionQExpansions.ZModCard
import P.EllipticGaloisImages.QExpansionPrinciple.ModularForm
import P.EllipticGaloisImages.TorsionQExpansions.CardCondition
import P.EllipticGaloisImages.TorsionQExpansions.Surjective
import P.EllipticGaloisImages.QExpansionPrinciple.UpperHalfPlaneIdentity
import Mathlib.RingTheory.Valuation.Integral

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

section DualDualConeConditionFreeRingData

private theorem univFilter_61 : SubringMulActionCondition :=
  univFilter_11 modularFormInProof_3

private theorem corollariesInProof_418 : PeriodPairCondition := surjectiveInProof_17.2.2.2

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

private lemma zModNeZero_9 {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    g.1.map ((↑) : ℤ → ZMod p) *ᵥ b ≠ 0 := by
  intro h
  apply hb
  have := congrArg ((g⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ ·) h
  simpa only [mulVec_mulVec, zModEqOne_13, one_mulVec, mulVec_zero] using this

private lemma zModMulVec (k : Fin 3) {p : ℕ} [Fact p.Prime] (g : SL(2, ℤ))
    (b : Fin 2 → ZMod p) (τ : ℍ) :
    periodPair_2 k p b (g • τ) = periodPair_2 k p ((g⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ b) τ := by
  have h := powNeZeroFinCases k p g ((g⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ b) τ
  rwa [mulVec_mulVec, zModEqOne_10, one_mulVec] at h

end DualDualConeConditionFreeRingData

section hbcInProof_2

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private lemma vAddIffValuation_3 (x : L) : 0 ≤ vAdd w x ↔ w.valuation L x ≤ 1 := by
  unfold vAdd
  by_cases hx : w.valuation L x = 0
  · simp [hx]
  · rw [neg_nonneg, WithZero.log_le_iff_le_exp hx, WithZero.exp_zero]

private lemma vAddIffValuation_5 {x : L} (hx : x ≠ 0) : 0 < vAdd w x ↔ w.valuation L x < 1 := by
  have hNeInProof : w.valuation L x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  unfold vAdd
  rw [neg_pos, WithZero.log_lt_iff_lt_exp hNeInProof, WithZero.exp_zero]

private lemma bEqOne {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1) (hb : b ≤ 1)
    (h : a * b = 1) : a = 1 :=
  le_antisymm ha (h ▸ mul_le_of_le_one_right' hb)

private lemma valuationLeOne_3 (n : ℕ) : w.valuation L (n : L) ≤ 1 := by
  simpa using w.valuation_le_one (n : 𝓞 L)

theorem valuationIdentity_56 {p : ℕ} (hp : p ≠ 0) (vAdd_7 : vAdd w (6 * p : L) = 0) :
    w.valuation L (2 : L) = 1 ∧ w.valuation L (3 : L) = 1 ∧ w.valuation L (p : L) = 1 := by
  have hNeInProof : w.valuation L (6 * p : L) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.2 hp))
  have h6Impl : w.valuation L (6 * p : L) = 1 := by
    unfold vAdd at vAdd_7
    rw [← WithZero.exp_log hNeInProof, neg_eq_zero.1 vAdd_7, WithZero.exp_zero]
  have h2 : w.valuation L (2 : L) ≤ 1 := by exact_mod_cast valuationLeOne_3 w 2
  have h3 : w.valuation L (3 : L) ≤ 1 := by exact_mod_cast valuationLeOne_3 w 3
  have hValuationEqMulLeOne : w.valuation L (3 * p : L) ≤ 1 := by exact_mod_cast valuationLeOne_3 w (3 * p)
  have h2' : w.valuation L (2 : L) = 1 :=
    bEqOne h2 hValuationEqMulLeOne (by rw [← map_mul, show (2 : L) * (3 * p) = 6 * p by ring, h6Impl])
  have hValuationIdentity_118 : w.valuation L (3 * p : L) = 1 :=
    bEqOne hValuationEqMulLeOne h2 (by rw [← map_mul, show (3 * p : L) * 2 = 6 * p by ring, h6Impl])
  rw [map_mul] at hValuationIdentity_118
  exact ⟨h2', bEqOne h3 (valuationLeOne_3 w p) hValuationIdentity_118,
    bEqOne (valuationLeOne_3 w p) h3 (by rw [mul_comm]; exact hValuationIdentity_118)⟩

end hbcInProof_2

theorem subringLeValuation {L : Type} [Field L] [NumberField L] {ι : L →+* ℂ}
    {w : HeightOneSpectrum (𝓞 L)} {p : ℕ} [Fact p.Prime] {ζ : L} (hζ : IsPrimitiveRoot ζ p) :
    subringInProof_6 p ≤ (w.valuation L).integer.map ι := by
  unfold subringInProof_6
  refine Subring.closure_le.2 (Set.singleton_subset_iff.2 ?_)
  have hι := hζ.map_of_injective ι.injective
  have hpowImpl : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  obtain ⟨i, -, hi⟩ := hι.eq_pow_of_pow_eq_one hpowImpl
  refine ⟨ζ ^ i, ?_, by rw [map_pow, hi]⟩
  change w.valuation L (ζ ^ i) ≤ 1
  rw [map_pow]
  refine pow_le_one' (not_lt.1 fun h => ?_) _
  have h1 := one_lt_pow' h (Fact.out : p.Prime).ne_zero
  rw [← map_pow, hζ.pow_eq_one, map_one] at h1
  exact lt_irrefl _ h1

section StrictDerivationCondition

variable {L : Type} [Field L] [NumberField L] {ι : L →+* ℂ} {w : HeightOneSpectrum (𝓞 L)}
  {K : Subfield ℂ} {hK : ∀ x : L, ι x ∈ K} {v' : Valuation K ℝ≥0}

private lemma valuationIff_77 (fIdentity : VAddCondition ι w K hK v') (x : L) :
    v' ⟨ι x, hK x⟩ ≤ 1 ↔ w.valuation L x ≤ 1 := by
  by_cases hx : x = 0
  · have e : (⟨ι x, hK x⟩ : K) = 0 := Subtype.ext (by simp [hx])
    rw [e]
    simp [hx]
  · rw [fIdentity x hx, zpow_le_one_iff_right₀ one_lt_two, neg_nonpos, vAddIffValuation_3]

private lemma valuationIff_80 (fIdentity : VAddCondition ι w K hK v') (x : L) :
    v' ⟨ι x, hK x⟩ < 1 ↔ w.valuation L x < 1 := by
  by_cases hx : x = 0
  · have e : (⟨ι x, hK x⟩ : K) = 0 := Subtype.ext (by simp [hx])
    rw [e]
    simp [hx]
  · rw [fIdentity x hx, zpow_lt_one_iff_right₀ one_lt_two, neg_neg_iff_pos, vAddIffValuation_5 w hx]

private lemma oneIdentity_377 (fIdentity : VAddCondition ι w K hK v') {x : L} (hx : w.valuation L x = 1) :
    v' ⟨ι x, hK x⟩ = 1 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  rw [fIdentity x hx0]
  simp [vAdd, hx]

private lemma xMemAlgebraicClosure_2 (fIdentity : VAddCondition ι w K hK v') {p : ℕ} [Fact p.Prime] {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) : ∀ z ∈ subringInProof_6 p, ∃ h : z ∈ K, v' ⟨z, h⟩ ≤ 1 := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := Subring.mem_map.1 (subringLeValuation (ι := ι) (w := w) hζ hz)
  exact ⟨hK y, (valuationIff_77 fIdentity y).2 hy⟩

private lemma oneIdentity_321 (fIdentity : VAddCondition ι w K hK v') {p : ℕ} [Fact p.Prime]
    (vAdd_7 : vAdd w (6 * p : L) = 0) (k : Fin 3) : v' (corollariesInProof_2 k p : K) = 1 := by
  obtain ⟨h2, h3, hp⟩ := valuationIdentity_56 w (Fact.out : p.Prime).ne_zero vAdd_7
  have h12 : w.valuation L (12 : L) = 1 := by
    rw [show (12 : L) = 2 * 2 * 3 by norm_num, map_mul, map_mul, h2, h3]
    simp
  have hm : w.valuation L (corollariesInProof_2 k p : L) = 1 := by
    simp [corollariesInProof_2, h12, hp]
  have e : (corollariesInProof_2 k p : K) = ⟨ι (corollariesInProof_2 k p : L), hK _⟩ :=
    Subtype.ext (by simp)
  rw [e]
  exact oneIdentity_377 fIdentity hm

end StrictDerivationCondition

variable {L : Type} [Field L] [NumberField L]

theorem existsSubfieldValuation_2 (ι : L →+* ℂ) (w : HeightOneSpectrum (𝓞 L)) (p : ℕ) [Fact p.Prime] :
    ∃ (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K) (v' : Valuation K ℝ≥0), VAddCondition ι w K hK v' ∧
      ∀ c : ℕ, (c = 0 ∨ c = 1728) → ZModPeriodPairCondition K p c := by
  have hBallMembership_2 := habHprod univFilter_61 surjectiveInProof
  obtain ⟨S₀, hCardIdentity_4, hInteger_2, hInteger_4⟩ := zModMembership_2 powNeZeroFinCases
    outPrime_2 hBallMembership_2 univFilter_61 modularFormInProof_4 corollariesInProof_418 p (c := 0) (Or.inl rfl)
  obtain ⟨S₁, hS₁, hInteger_3, hMeasurableSetIdentity_2⟩ := zModMembership_2 powNeZeroFinCases
    outPrime_2 hBallMembership_2 univFilter_61 modularFormInProof_4 corollariesInProof_418 p (c := 1728)
    (Or.inr rfl)
  have hIsRatBound : ∀ s ∈ S₀ ∪ S₁, IsAlgebraic ℚ s := by
    rintro s (hs | hs)
    exacts [hInteger_2 s hs, hInteger_3 s hs]
  obtain ⟨K, hK, v', hSK, fIdentity⟩ := valuationMembership_2 ι w (S₀ ∪ S₁) (hCardIdentity_4.union hS₁) hIsRatBound
  refine ⟨K, hK, v', fIdentity, fun c hc γ k a b => ?_⟩
  rcases hc with rfl | rfl
  · exact ⟨hSK (Set.mem_union_left _ (hInteger_4 γ k a b).1), hSK (Set.mem_union_left _ (hInteger_4 γ k a b).2)⟩
  · exact ⟨hSK (Set.mem_union_right _ (hMeasurableSetIdentity_2 γ k a b).1),
      hSK (Set.mem_union_right _ (hMeasurableSetIdentity_2 γ k a b).2)⟩

variable {p : ℕ} [Fact p.Prime] {ι : L →+* ℂ} {ζ : L} {w : HeightOneSpectrum (𝓞 L)} {τ : ℍ} {germInProof : L}
  {ξ : Fin 3 → (Fin 2 → ZMod p) → L}

theorem valuationLeOne_30 (hζ : IsPrimitiveRoot ζ p) (vAdd_7 : vAdd w (6 * p : L) = 0)
    (hGermIdentity : ι germInProof = modularFormDiscriminant τ) (hValuationLeOne_2 : w.valuation L germInProof ≤ 1) (hξ : ∀ k b, ι (ξ k b) = periodPair_2 k p b τ)
    (k : Fin 3) {b : Fin 2 → ZMod p} (hb : b ≠ 0) : w.valuation L (ξ k b) ≤ 1 := by
  obtain ⟨K, hK, v', fIdentity, -⟩ := existsSubfieldValuation_2 ι w p
  have h₁ : ∀ b, periodPair_2 k p b τ ∈ K := fun b => by
    rw [← hξ]
    exact hK _
  have h₀ : ∀ (g : SL(2, ℤ)) b, periodPair_2 k p b (g • τ) ∈ K := fun g b => by
    rw [zModMulVec]
    exact h₁ _
  have hj : modularFormDiscriminant τ ∈ K := by
    rw [← hGermIdentity]
    exact hK _
  have hvImpl : v' ⟨_, hj⟩ ≤ 1 := by
    have e : (⟨_, hj⟩ : K) = ⟨ι germInProof, hK germInProof⟩ := Subtype.ext hGermIdentity.symm
    rw [e]
    exact (valuationIff_77 fIdentity germInProof).2 hValuationLeOne_2
  obtain ⟨g, hg⟩ := zModNeSub powNeZeroFinCases outPrime_2 univFilter_61 k K v'
    (xMemAlgebraicClosure_2 fIdentity hζ) (oneIdentity_321 fIdentity vAdd_7 k) h₁ h₀ hj hj hvImpl hvImpl (by simp)
  have h := (hg _ (zModNeZero_9 g hb)).1
  have e : (⟨_, h₀ g _⟩ : K) = ⟨ι (ξ k b), hK _⟩ :=
    Subtype.ext (by
      change periodPair_2 k p _ (g • τ) = ι (ξ k b)
      rw [hξ]
      exact powNeZeroFinCases k p g b τ)
  rw [e] at h
  exact (valuationIff_77 fIdentity _).1 h

private lemma cIdentity_4 {c : ℕ} (hc : c = 0 ∨ c = 1728) : modularFormDiscriminant (upperHalfPlane c) = c := by
  rcases hc with rfl | rfl
  · rw [upperHalfPlaneIdentity_2, upperHalfPlaneEqZero, Nat.cast_zero]
  · have e : upperHalfPlane 1728 = UpperHalfPlane.I := by simp [upperHalfPlane]
    rw [e, upperHalfPlaneIdentity, Nat.cast_ofNat]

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

theorem existsZMod_7 (hp : 7 ≤ p) (hζ : IsPrimitiveRoot ζ p)
    (vAdd_7 : vAdd w (6 * p : L) = 0) (hGermIdentity : ι germInProof = modularFormDiscriminant τ) (hξ : ∀ k b, ι (ξ k b) = periodPair_2 k p b τ)
    {c : ℕ} (hc : c = 0 ∨ c = 1728) (hjc : w.valuation L (germInProof - c) < 1) {σ : L →+* L}
    (hσ : ∀ x, w.valuation L x ≤ 1 → w.valuation L (σ x - x) < 1)
    {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (aevalInProof_87 : ∀ k b, σ (ξ k b) = ξ k (M *ᵥ b))
    (hM : ∀ b, b ≠ 0 → M *ᵥ b ≠ 0) :
    ∃ g U : SL(2, ℤ), U ∈ corollariesInProof_17 c ∧ M = (g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨K, hK, v', fIdentity, hFIdentity_4⟩ := existsSubfieldValuation_2 ι w p
  have fieldRangeInProof_5 := hFIdentity_4 c hc
  set k := corollariesInProof_7 c with hk
  set τ₀ := upperHalfPlane c with isSymmInProof_32
  have hCIdentityIdentity : modularFormDiscriminant τ₀ = c := cIdentity_4 hc
  have h₁ : ∀ b, periodPair_2 k p b τ ∈ K := fun b => by
    rw [← hξ]
    exact hK _
  have h₀ : ∀ (g : SL(2, ℤ)) b, periodPair_2 k p b (g • τ₀) ∈ K := fun g b => (fieldRangeInProof_5 g k b b).1
  have hj₁ : modularFormDiscriminant τ ∈ K := by
    rw [← hGermIdentity]
    exact hK _
  have hMulLeAdd : modularFormDiscriminant τ₀ ∈ K := by
    rw [hCIdentityIdentity, ← map_natCast ι c]
    exact hK _
  have algebraMapInProof_149 : w.valuation L (c : L) ≤ 1 := valuationLeOne_3 w c
  have hValuationLeOne_2 : w.valuation L germInProof ≤ 1 := by
    have e : germInProof = (germInProof - c) + c := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le hjc.le algebraMapInProof_149)
  have hv₁ : v' ⟨_, hj₁⟩ ≤ 1 := by
    have e : (⟨_, hj₁⟩ : K) = ⟨ι germInProof, hK germInProof⟩ := Subtype.ext hGermIdentity.symm
    rw [e]
    exact (valuationIff_77 fIdentity _).2 hValuationLeOne_2
  have hv₀ : v' ⟨_, hMulLeAdd⟩ ≤ 1 := by
    have e : (⟨_, hMulLeAdd⟩ : K) = ⟨ι (c : L), hK _⟩ := Subtype.ext (by simp [hCIdentityIdentity])
    rw [e]
    exact (valuationIff_77 fIdentity _).2 algebraMapInProof_149
  have hd : v' (⟨_, hj₁⟩ - ⟨_, hMulLeAdd⟩) < 1 := by
    have e : (⟨_, hj₁⟩ - ⟨_, hMulLeAdd⟩ : K) = ⟨ι (germInProof - c), hK _⟩ :=
      Subtype.ext (by simp [hGermIdentity, hCIdentityIdentity])
    rw [e]
    exact (valuationIff_80 fIdentity _).2 hjc
  obtain ⟨g, hg⟩ := zModNeSub powNeZeroFinCases outPrime_2 univFilter_61 k K v'
    (xMemAlgebraicClosure_2 fIdentity hζ) (oneIdentity_321 fIdentity vAdd_7 k) h₁ h₀ hj₁ hMulLeAdd hv₁ hv₀ hd
  set G : Matrix (Fin 2) (Fin 2) (ZMod p) := g.1.map ((↑) : ℤ → ZMod p) with hG
  set matrixSubmoduleZMod : Matrix (Fin 2) (Fin 2) (ZMod p) := (g⁻¹).1.map ((↑) : ℤ → ZMod p) with hLe_48
  have hZModIdentity_14 : G * matrixSubmoduleZMod = 1 := zModEqOne_10 g
  have hInvNonnegIdentity_2 : ∀ b, b ≠ 0 → matrixSubmoduleZMod *ᵥ b ≠ 0 := fun b hb => zModNeZero_9 g⁻¹ hb
  have hPowEqMatrix : ∀ b, periodPair_2 k p b (g • τ₀) = periodPair_2 k p (matrixSubmoduleZMod *ᵥ b) τ₀ :=
    fun b => zModMulVec k g b τ₀
  have hint : ∀ b, b ≠ 0 → w.valuation L (ξ k b) ≤ 1 := by
    intro b hb
    obtain ⟨hle, hlt⟩ := hg b hb
    have e : (⟨ι (ξ k b), hK _⟩ : K) = (⟨_, h₁ b⟩ - ⟨_, h₀ g b⟩) + ⟨_, h₀ g b⟩ := by
      rw [sub_add_cancel]
      exact Subtype.ext (hξ k b)
    have h1 : v' ⟨ι (ξ k b), hK _⟩ ≤ 1 := by
      rw [e]
      exact (v'.map_add _ _).trans (max_le hlt.le hle)
    exact (valuationIff_77 fIdentity _).1 h1
  have aevalInProof_80 : ∀ a, a ≠ 0 → v' (⟨_, h₁ (M *ᵥ a)⟩ - ⟨_, h₁ a⟩) < 1 := by
    intro a ha
    have e : (⟨_, h₁ (M *ᵥ a)⟩ - ⟨_, h₁ a⟩ : K) = ⟨ι (ξ k (M *ᵥ a) - ξ k a), hK _⟩ :=
      Subtype.ext (by simp [hξ])
    rw [e, valuationIff_80 fIdentity]
    have := hσ _ (hint a ha)
    rwa [aevalInProof_87] at this
  have valuationInProof_87 : v' ((6 * p : ℕ) : K) = 1 := by
    obtain ⟨h2, h3, hAevalEqPow⟩ := valuationIdentity_56 w hp0 vAdd_7
    have hw : w.valuation L ((6 * p : ℕ) : L) = 1 := by
      push_cast
      rw [show (6 : L) = 2 * 3 by norm_num, map_mul, map_mul, h2, h3, hAevalEqPow]
      simp
    have e : ((6 * p : ℕ) : K) = ⟨ι ((6 * p : ℕ) : L), hK _⟩ :=
      Subtype.ext (by
        show _ = ι _
        rw [map_natCast]
        norm_cast)
    rw [e]
    exact oneIdentity_377 fIdentity hw
  have hsep : ∀ a, a ≠ 0 → ∃ U ∈ corollariesInProof_17 c,
      matrixSubmoduleZMod *ᵥ (M *ᵥ a) = (U.1.map ((↑) : ℤ → ZMod p)) *ᵥ (matrixSubmoduleZMod *ᵥ a) := by
    intro a ha
    by_contra hNeInProof
    push Not at hNeInProof
    obtain ⟨hne', m, hy⟩ := periodPairDistinct modularFormInProof_3
      (hInvNonnegIdentity_2 a ha) (hInvNonnegIdentity_2 _ (hM a ha)) hNeInProof
    obtain ⟨-, hInteger_6⟩ := hg a ha
    obtain ⟨-, depthInProof_18⟩ := hg (M *ᵥ a) (hM a ha)
    rw [← hPowEqMatrix, ← hPowEqMatrix] at hne' hy
    set D : K := ⟨_, h₀ g (M *ᵥ a)⟩ - ⟨_, h₀ g a⟩ with hD
    have hD0 : D ≠ 0 := fun h => hne' (by simpa [hD, sub_eq_zero] using congrArg Subtype.val h)
    have hDiscrIdentity_2 : v' D < 1 := by
      have e : D = (⟨_, h₀ g (M *ᵥ a)⟩ - ⟨_, h₁ (M *ᵥ a)⟩) +
          ((⟨_, h₁ (M *ᵥ a)⟩ - ⟨_, h₁ a⟩) + (⟨_, h₁ a⟩ - ⟨_, h₀ g a⟩)) := by
        rw [hD]
        ring
      rw [e]
      refine v'.map_add_lt ?_ (v'.map_add_lt (aevalInProof_80 a ha) hInteger_6)
      rw [Valuation.map_sub_swap]
      exact depthInProof_18
    set Y : K := ((6 * p : ℕ) : K) ^ m / D with hY
    have hLocGt : (Y : ℂ) = (6 * p : ℂ) ^ m /
        (periodPair_2 k p (M *ᵥ a) (g • τ₀) - periodPair_2 k p a (g • τ₀)) := by
      rw [hY, hD]
      push_cast
      rfl
    have hCardEqBy_4 : v' Y ≤ 1 :=
      valuationLeOne_4 v' (xMemAlgebraicClosure_2 fIdentity hζ) Y.2 (by rw [hLocGt]; exact hy)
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
  obtain ⟨U', hHcard_2, hMU⟩ := zModCard p μ M 1 hp hcard (fun a => by
    by_cases ha : a = 0
    · exact ⟨_, Finset.mem_image_of_mem _ (oneMembership c), by simp [ha]⟩
    · obtain ⟨U, hU, hPowLeQ_3⟩ := hsep a ha
      refine ⟨_, Finset.mem_image_of_mem _ hU, ?_⟩
      rw [one_mulVec, hconj, ← mulVec_mulVec, ← mulVec_mulVec, ← hPowLeQ_3, mulVec_mulVec, hZModIdentity_14,
        one_mulVec])
  obtain ⟨U, hU, rfl⟩ := Finset.mem_image.1 hHcard_2
  exact ⟨g, U, hU, by rw [hMU, Matrix.mul_one]⟩

end Corollaries.LargeModPImage
