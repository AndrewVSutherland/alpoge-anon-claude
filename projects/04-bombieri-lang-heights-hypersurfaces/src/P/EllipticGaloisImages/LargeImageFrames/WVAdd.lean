module
public import P.EllipticGaloisImages.LargeImageFrames.Frame
public import P.EllipticGaloisImages.QExpansionPrinciple.AlgebraMapJInv
public import P.EllipticGaloisImages.LargeImageFrames.PowBound
public import P.EllipticGaloisImages.LargeImageFrames.PowBound2
public import P.EllipticGaloisImages.LargeImageFrames.WAsIdeal

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField Real Module Polynomial UpperHalfPlane Filter
open scoped MatrixGroups NNReal Classical

private lemma valuationLtOne_206 {F : Type} [Field F] [NumberField F]
    {v : HeightOneSpectrum (𝓞 F)} {x : F} (h : 0 < vAdd v x) : v.valuation F x < 1 := by
  have h0 : v.valuation F x ≠ 0 := by
    intro h0
    simp [vAdd, h0] at h
  unfold vAdd at h
  rw [← WithZero.log_lt_log h0 one_ne_zero, WithZero.log_one]
  omega

private lemma vAddPos {F : Type} [Field F] [NumberField F]
    {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0) (h : v.valuation F x < 1) :
    0 < vAdd v x := by
  have h0 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hl := (WithZero.log_lt_log h0 one_ne_zero).2 h
  rw [WithZero.log_one] at hl
  unfold vAdd
  omega

private lemma vAddIdentity_15 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (x : F) : vAdd v (-x) = vAdd v x := by
  simp [vAdd, Valuation.map_neg]

private lemma valuationLeOne_3 {K : Type} [Field K] (v : Valuation K ℝ≥0) (n : ℕ) :
    v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact v.map_add_le ih (by simp)

theorem wVAdd {L M M' : Type} [Field L] [NumberField L] [Field M] [NumberField M]
    [Algebra L M] [FiniteDimensional L M] [IsGalois L M] [Field M'] [NumberField M']
    [Algebra M M'] (ι : L →+* ℂ) {p : ℕ} [Fact p.Prime] (hp : 10 ^ 40 ≤ p) (τ : Fin 2 → ℍ) (j : Fin 2 → L) (ξ : Fin 2 → Fin 3 → (Fin 2 → ZMod p) → L)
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
    (ρ : M') (hρ : κ' ρ = H (τ 1)) (kInProof : ρ ≠ 0) (w : HeightOneSpectrum (𝓞 L)) (w'' : HeightOneSpectrum (𝓞 M))
    (w' : HeightOneSpectrum (𝓞 M')) (h₁ : AsIdealComapCondition w' w'') (h₂ : AsIdealComapCondition w'' w) (g : ℝ)
    (hw : vAdd w (6 * p : L) = 0 ∧ 0 ≤ vAdd w (j 0) ∧ 0 < g ∧ g ≤ vAdd w (j 0 - j 1) ∧
      (∀ c : L, c = 0 ∨ c = 1728 → 0 < vAdd w (j 0 - c) → g ≤ vAdd w (j 0 - c)) ∧
      ∃ S : Matrix (Fin 2) (Fin 2) (ZMod p), S.det = 1 ∧ (S.adjugate * ψ).trace = 0 ∧
        ∀ k v, v ≠ 0 → w.valuation L (ξ 1 k (S.mulVec v) - ξ 0 k v) < 1) :
    ((asIdealRamificationIdx (F := M) w' * asIdealRamificationIdx (F := L) w'' : ℕ) : ℝ) * ⌈g⌉₊ *
      ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) / 3 - e) ≤ vAdd w' ρ := by
  obtain ⟨vAdd_7, hWInProof_12, hg, hgjImpl, hgcImpl, S, hS, htrImpl, hIntermediateFieldIdentity_5⟩ := hw
  subst hκ'
  subst algebraMapInProof_174
  set K := κ'.fieldRange with hLogIdentity_4
  obtain ⟨v', fIdentity, hv'⟩ := vAddIdentity_20 κ' w'' w' h₁
  let f : L →+* K := κ'.rangeRestrictField.comp ((algebraMap M M').comp (algebraMap L M))
  have hfe : ∀ (x : L) (y : ℂ) (hy : y ∈ K), (κ'.comp (algebraMap M M')).comp (algebraMap L M) x = y →
      (⟨y, hy⟩ : K) = f x := fun x y hy h => Subtype.ext h.symm
  have hEvalEvalEqDerivative : ∀ y : ℂ, ∀ x : L, (κ'.comp (algebraMap M M')).comp (algebraMap L M) x = y → y ∈ K :=
    fun y x h => h ▸ ⟨algebraMap M M' (algebraMap L M x), rfl⟩
  set e₂ := asIdealRamificationIdx (F := L) w'' with wInProof_4
  set e₁ := asIdealRamificationIdx (F := M) w' with wInProof_5
  have he₂ : 0 < e₂ := w''.asIdeal.ramificationIdx_pos (𝓞 L)
  have he₁ : 0 < e₁ := w'.asIdeal.ramificationIdx_pos (𝓞 M)
  have hvf : ∀ x : L, x ≠ 0 → v' (f x) = (2 : ℝ≥0) ^ (-((e₂ : ℝ) * vAdd w x)) := by
    intro x hx
    have h := fIdentity (algebraMap L M x) ((_root_.map_ne_zero _).2 hx)
    rw [vAddIdentity h₂] at h
    refine h.trans ?_
    rw [← NNReal.rpow_intCast]
    push_cast
    rfl
  have hVAddBound : ∀ (x : L) (n : ℕ), (n : ℤ) ≤ vAdd w x →
      v' (f x) ≤ (2 : ℝ≥0) ^ (-((e₂ : ℝ) * n)) := by
    intro x n hn
    by_cases hx : x = 0
    · simp [hx]
    rw [hvf x hx]
    apply NNReal.rpow_le_rpow_of_exponent_le one_le_two
    have : (n : ℝ) ≤ vAdd w x := by exact_mod_cast hn
    exact neg_le_neg (mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _))
  have hByIdentity_700 : ∀ x : L, w.valuation L x < 1 → v' (f x) < 1 := by
    intro x hx1
    by_cases hx : x = 0
    · simp [hx]
    rw [hvf x hx]
    apply NNReal.rpow_lt_one_of_one_lt_of_neg one_lt_two
    have h1 : (0 : ℝ) < vAdd w x := by exact_mod_cast vAddPos hx hx1
    have h2 : (0 : ℝ) < e₂ := by exact_mod_cast he₂
    exact neg_neg_of_pos (mul_pos h2 h1)
  have hceil : ∀ o : ℤ, g ≤ o → ((⌈g⌉₊ : ℕ) : ℤ) ≤ o := by
    intro o ho
    have h1 := Nat.ceil_lt_add_one hg.le
    have h2 : (((⌈g⌉₊ : ℕ) : ℤ) : ℝ) < ((o + 1 : ℤ) : ℝ) := by push_cast; linarith
    exact Int.lt_add_one_iff.1 (by exact_mod_cast h2)
  set ε : ℝ≥0 := (2 : ℝ≥0) ^ (-((e₂ : ℝ) * ⌈g⌉₊)) with univErase_21
  have hε : 0 < ε := NNReal.rpow_pos two_pos
  have hSubMemPow : ε ≤ 1 := by
    rw [univErase_21, ← NNReal.rpow_zero 2]
    apply NNReal.rpow_le_rpow_of_exponent_le one_le_two
    have : (0 : ℝ) ≤ (e₂ : ℝ) * ⌈g⌉₊ := by positivity
    linarith
  have hMulLeAdd : modularFormDiscriminant (τ 0) ∈ K := hEvalEvalEqDerivative _ _ (hτ 0).1
  have hj₁ : modularFormDiscriminant (τ 1) ∈ K := hEvalEvalEqDerivative _ _ (hτ 1).1
  have stepCondition_30 : ∀ k a, periodPair_2 k p a (τ 0) ∈ K := fun k a => hEvalEvalEqDerivative _ _ ((hτ 0).2.2.2 k a)
  have latticeInProof_19 : ∀ k a, periodPair_2 k p a (τ 1) ∈ K := fun k a => hEvalEvalEqDerivative _ _ ((hτ 1).2.2.2 k a)
  have hHK : H (τ 1) ∈ K := hρ ▸ ⟨ρ, rfl⟩
  have hinj := ((κ'.comp (algebraMap M M')).comp (algebraMap L M)).injective
  have h0 : modularFormDiscriminant (τ 1) ≠ 0 := by
    rw [← (hτ 1).1]
    exact (_root_.map_ne_zero _).2 (hτ 1).2.1
  have h1728 : modularFormDiscriminant (τ 1) ≠ 1728 := by
    rw [← (hτ 1).1]
    intro h
    apply (hτ 1).2.2.1
    apply hinj
    rw [h, map_ofNat]
  have hmatchImpl : ∀ k a, a ≠ 0 → v' (⟨_, latticeInProof_19 k (S.mulVec a)⟩ - ⟨_, stepCondition_30 k a⟩) < 1 := by
    intro k a ha
    rw [hfe _ _ _ ((hτ 1).2.2.2 k _), hfe _ _ _ ((hτ 0).2.2.2 k a), ← map_sub]
    exact hByIdentity_700 _ (hIntermediateFieldIdentity_5 k a ha)
  have aevalInProof_80 : v' (⟨_, hj₁⟩ - ⟨_, hMulLeAdd⟩) ≤ ε := by
    rw [hfe _ _ _ (hτ 1).1, hfe _ _ _ (hτ 0).1, ← map_sub]
    apply hVAddBound
    rw [← neg_sub, vAddIdentity_15]
    exact hceil _ hgjImpl
  have hbound : v' ⟨H (τ 1), hHK⟩ ≤ ε ^ ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) / 3 - e) := by
    have hell : ∀ c : ℕ, (c = 0 ∨ c = 1728) → 0 < vAdd w (j 0 - c) →
        v' ⟨H (τ 1), hHK⟩ ≤ ε ^ ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) / 3 - e) := by
      intro c hc hpos
      have hAlgebraMapLeT : (c : L) = 0 ∨ (c : L) = 1728 := by
        rcases hc with rfl | rfl
        · simp
        · right; norm_num
      have hjc : w.valuation L (jInv W - c) < 1 := by
        rw [hjW]
        exact valuationLtOne_206 hpos
      have ofComplexInProof_8 : v' (⟨_, hMulLeAdd⟩ - (c : K)) ≤ ε := by
        rw [hfe _ _ _ (hτ 0).1, ← map_natCast f c, ← map_sub]
        exact hVAddBound _ _ (hceil _ (hgcImpl _ hAlgebraMapLeT hpos))
      have ofComplexInProof_9 : v' (⟨_, hj₁⟩ - (c : K)) ≤ ε := by
        have : (⟨_, hj₁⟩ - (c : K) : K) = (⟨_, hj₁⟩ - ⟨_, hMulLeAdd⟩) + (⟨_, hMulLeAdd⟩ - (c : K)) := by ring
        rw [this]
        exact v'.map_add_le aevalInProof_80 ofComplexInProof_8
      exact powBoundInProof_847 hp hζ hΔ P h₂ vAdd_7 hc hjc K
        (fun x => ⟨algebraMap M M' x, rfl⟩) v' fIdentity (fieldRangeInProof_5 c hc) hR ψ S hψ hS htrImpl (τ 0) (τ 1) γ₀
        isSymmInProof_32 hMulLeAdd hj₁ h0 h1728 stepCondition_30 latticeInProof_19 hmatchImpl ε hε hSubMemPow ofComplexInProof_8 ofComplexInProof_9 e hle H hH.continuousAt nhdsInProof hHK
    by_cases hc0 : 0 < vAdd w (j 0 - ((0 : ℕ) : L))
    · exact hell 0 (Or.inl rfl) hc0
    by_cases hc1 : 0 < vAdd w (j 0 - ((1728 : ℕ) : L))
    · exact hell 1728 (Or.inr rfl) hc1
    simp only [Nat.cast_zero, sub_zero, not_lt] at hc0
    have hMeromorphicOrderAtNeTop : vAdd w (j 0) = 0 := le_antisymm hc0 hWInProof_12
    have hu : v' ⟨_, hMulLeAdd⟩ = 1 := by
      rw [hfe _ _ _ (hτ 0).1, hvf _ (hτ 0).2.1, hMeromorphicOrderAtNeTop]
      simp
    have hu' : v' (⟨_, hMulLeAdd⟩ - 1728) = 1 := by
      have hNeInProof : j 0 - 1728 ≠ 0 := sub_ne_zero.2 (hτ 0).2.2.1
      have hf : (⟨_, hMulLeAdd⟩ - 1728 : K) = f (j 0 - 1728) := by
        rw [hfe _ _ _ (hτ 0).1, map_sub, map_ofNat]
      apply le_antisymm
      · rw [sub_eq_add_neg]
        apply v'.map_add_le (le_of_eq hu)
        rw [Valuation.map_neg]
        exact_mod_cast valuationLeOne_3 v' 1728
      · rw [hf, hvf _ hNeInProof, ← NNReal.rpow_zero 2]
        apply NNReal.rpow_le_rpow_of_exponent_le one_le_two
        have : (vAdd w (j 0 - 1728) : ℝ) ≤ 0 := by exact_mod_cast (not_lt.1 (by exact_mod_cast hc1))
        have : (0 : ℝ) ≤ e₂ := Nat.cast_nonneg _
        nlinarith
    have valuationInProof_87 : v' ((6 * p : ℕ) : K) = 1 := by
      have h6Impl : (6 * p : L) ≠ 0 := by
        have : ((6 * p : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.2 (by have := (Fact.out : p.Prime).pos; omega)
        exact_mod_cast this
      have : ((6 * p : ℕ) : K) = f (6 * p : L) := by rw [← map_natCast f]; push_cast; rfl
      rw [this, hvf _ h6Impl, vAdd_7]
      simp
    have hcyc : ∀ x ∈ subringInProof_6 p, x ∈ K := by
      have hle : subringInProof_6 p ≤ K.toSubring := by
        rw [subringInProof_6, Subring.closure_le, Set.singleton_subset_iff]
        have hprim : IsPrimitiveRoot ((κ'.comp (algebraMap M M')) ζ) p :=
          hζ.map_of_injective (κ'.comp (algebraMap M M')).injective
        have hpowImpl : ((ZMod.stdAddChar (1 : ZMod p) : ℂ)) ^ p = 1 := by
          rw [← AddChar.map_nsmul_eq_pow]
          simp
        obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one hpowImpl
        rw [← hi]
        exact pow_mem (⟨algebraMap M M' ζ, rfl⟩ : (κ'.comp (algebraMap M M')) ζ ∈ K) i
      exact fun x hx => hle hx
    have hgen := powBoundInProof_724 hp K v' hcyc valuationInProof_87 hR ψ S hψ hS htrImpl (τ 0) (τ 1)
      hMulLeAdd hj₁ h0 h1728 hu hu' stepCondition_30 latticeInProof_19 (hmatchImpl 0) ε hε hSubMemPow aevalInProof_80 e hle H hH.continuousAt nhdsInProof hHK
    refine hgen.trans (NNReal.rpow_le_rpow_of_exponent_ge hε hSubMemPow ?_)
    have : (0 : ℝ) ≤ (N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) := by positivity
    linarith
  have hasCompactSupportInProof_7 : (⟨H (τ 1), hHK⟩ : K) = ⟨κ' ρ, ρ, rfl⟩ := Subtype.ext hρ.symm
  rw [hasCompactSupportInProof_7, hv' ρ kInProof, univErase_21, ← NNReal.rpow_mul] at hbound
  set x : ℝ := (N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) / 3 - e
  have hWInProof_5 : (0 : ℝ) < e₁ := by exact_mod_cast he₁
  have hexpImpl : -(vAdd w' ρ : ℝ) / e₁ ≤ -((e₂ : ℝ) * ⌈g⌉₊) * x := by
    by_contra hlt
    push Not at hlt
    exact absurd hbound (not_le.2 (NNReal.rpow_lt_rpow_of_exponent_lt one_lt_two hlt))
  rw [div_le_iff₀ hWInProof_5] at hexpImpl
  push_cast
  nlinarith

end Corollaries.LargeModPImage
