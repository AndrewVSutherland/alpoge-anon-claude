module
public import P.EllipticGaloisImages.FrobeniusAtPrimes.ZModNePeriodPair
public import P.EllipticGaloisImages.FrobeniusAtPrimes.DetEqNullCondition
public import P.EllipticGaloisImages.FrobeniusAtPrimes.PeriodPairIdentity
public import P.EllipticGaloisImages.FrobeniusAtPrimes.MulVecMatrix2
public import P.EllipticGaloisImages.FrobeniusAtPrimes.ExistsMatrixNullCondition
public import P.EllipticGaloisImages.FrickeFunctions.ModularFormDenomEq
public import P.EllipticGaloisImages.FrobeniusAtPrimes.MulVecMatrix
public import P.EllipticGaloisImages.FrobeniusAtPrimes.Corollaries2

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

section Helpers

private lemma nullCondition_5 (g : SL(2, ℤ)) {τ σ : ℍ} (h : g • τ = σ) : NullCondition g.1 τ σ := by
  refine ⟨by simp, ?_⟩
  have hD : ((g 1 0 : ℤ) : ℂ) * τ + ((g 1 1 : ℤ) : ℂ) ≠ 0 := by
    intro h0
    have himImpl := congrArg Complex.im h0
    have hreImpl := congrArg Complex.re h0
    simp at himImpl hreImpl
    have hc : g 1 0 = 0 := by
      rcases himImpl with h | h
      · exact_mod_cast h
      · exact absurd h τ.im_pos.ne'
    have hd : g 1 1 = 0 := by simpa [hc] using hreImpl
    have hdetImpl := g.2
    rw [Matrix.det_fin_two] at hdetImpl
    simp [hc, hd] at hdetImpl
  have e := congrArg UpperHalfPlane.coe h
  rw [coe_specialLinearGroup_apply] at e
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast] at e
  rw [div_eq_iff hD] at e
  rw [e]
  ring

private lemma nullCondition_2 {X Y : Matrix (Fin 2) (Fin 2) ℤ} {τ σ ρ : ℍ} (hX : NullCondition X τ σ)
    (hY : NullCondition Y σ ρ) : NullCondition (Y * X) τ ρ := by
  refine ⟨by rw [Matrix.det_mul]; exact mul_pos hY.1 hX.1, ?_⟩
  obtain ⟨-, hX⟩ := hX
  obtain ⟨-, hY⟩ := hY
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul]
  linear_combination ((X 1 0 : ℂ) * τ + X 1 1) * hY + ((Y 0 0 : ℂ) - Y 1 0 * ρ) * hX

private lemma nullConditionMatrix (g : SL(2, ℤ)) {A : Matrix (Fin 2) (Fin 2) ℤ} {τ : ℍ}
    (h : NullCondition A τ τ) : NullCondition (g.1 * (A * (g⁻¹).1)) (g • τ) (g • τ) :=
  nullCondition_2 (nullCondition_2 (nullCondition_5 g⁻¹ (inv_smul_smul g τ)) h) (nullCondition_5 g rfl)

private lemma nullCondition_8 {X : Matrix (Fin 2) (Fin 2) ℤ} {τ σ : ℍ} (h : NullCondition X τ σ) {k : ℤ}
    (hk : 0 < k) : NullCondition (k • X) τ σ := by
  refine ⟨by rw [Matrix.det_smul, Fintype.card_fin]; exact mul_pos (pow_pos hk 2) h.1, ?_⟩
  simp only [Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
  linear_combination (k : ℂ) * h.2

variable {F : Type} [Field F] [NumberField F]

private lemma valuationEqOne_25 {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0)
    (h : vAdd v x = 0) : v.valuation F x = 1 := by
  unfold vAdd at h
  have h0 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  rw [← WithZero.exp_log h0, show WithZero.log (v.valuation F x) = 0 by omega, WithZero.exp_zero]

private lemma vAddNonneg_5 {v : HeightOneSpectrum (𝓞 F)} {x : F}
    (h : v.valuation F x ≤ 1) : 0 ≤ vAdd v x := by
  unfold vAdd
  rcases eq_or_ne (v.valuation F x) 0 with h0 | h0
  · rw [h0, WithZero.log_zero]; simp
  rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_le_exp] at h
  omega

private lemma vAddEqZero_3 {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (q : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal) {x : K} (h : vAdd q x = 0) :
    vAdd w (algebraMap K L x) = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [vAdd]
  have : w.asIdeal.LiesOver q.asIdeal := ⟨hw.symm⟩
  unfold vAdd
  rw [← HeightOneSpectrum.valuation_liesOver L q w x, valuationEqOne_25 hx h, one_pow,
    WithZero.log_one, neg_zero]

private lemma asIdealIdentity_4 {L M : Type} [Field L] [NumberField L] [Field M] [NumberField M]
    [Algebra L M] (w : HeightOneSpectrum (𝓞 L)) :
    ∃ w' : HeightOneSpectrum (𝓞 M), w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal := by
  obtain ⟨⟨Q, hQp, hQl⟩⟩ := (inferInstance : Nonempty (w.asIdeal.primesOver (𝓞 M)))
  exact ⟨⟨Q, hQp, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q⟩, hQl.over.symm⟩

private lemma asIdealEqIdeal {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field M] [NumberField M] [Algebra L M] (q : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal) :
    ∃ ϖ : K, vAdd q ϖ = 1 ∧ w'.valuation M (algebraMap L M (algebraMap K L ϖ)) < 1 := by
  obtain ⟨u, hu⟩ := q.intValuation_exists_uniformizer
  have : w.asIdeal.LiesOver q.asIdeal := ⟨hw.symm⟩
  have : w'.asIdeal.LiesOver w.asIdeal := ⟨hw'.symm⟩
  have hvImpl : q.valuation K (algebraMap (𝓞 K) K u) = WithZero.exp (-1) := by
    rw [HeightOneSpectrum.valuation_of_algebraMap, hu]
  refine ⟨algebraMap (𝓞 K) K u, by simp [vAdd, hvImpl], ?_⟩
  rw [← HeightOneSpectrum.valuation_liesOver M w w', ← HeightOneSpectrum.valuation_liesOver L q w, hvImpl]
  have h1 : (WithZero.exp (-1 : ℤ)) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  exact pow_lt_one₀ zero_le (pow_lt_one₀ zero_le h1
    (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal q.ne_bot))
    (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w'.asIdeal w.ne_bot)

end Helpers

open Classical in
theorem mulVecHshape_2 (hT : KroneckerSymmetricSeparationData) {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 1000 ≤ p) (W : Fin 2 → WeierstrassCurve K) (hΔ : ∀ i, (W i).Δ ≠ 0)
    (e : ∀ i, (Fin 2 → ZMod p) →+ ((W i).baseChange L).toAffine.Point)
    (he : ∀ i, Function.Injective (e i) ∧ ∀ T, p • T = 0 → T ∈ (e i).range) (τ : Fin 2 → ℍ)
    (hτ : ∀ i, ∃ Λ : PeriodPair, CorollariesCondition_2 ((W i).map (ι.comp (algebraMap K L))) Λ ∧
      (τ i : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e i v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L (W i).b₂) / 12)
    {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → subringInProof_6 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → subringInProof_6 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : RedAlgebraMapMapAlgebraMapOnFunData t N A r b β n m R) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ht : t ≠ 0) (ρ : L)
    (hρ : ι ρ = R ψ (τ 0) (τ 1)) (hOneBound_25 : ρ ≠ 0) (l : ℕ) (hl : l.Prime) (hLBound : 5 ≤ l) (hlpImpl : l ≠ p)
    (realInProof_36 : (3 * l : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ)) (q : HeightOneSpectrum (𝓞 K))
    (hq : Ideal.absNorm q.asIdeal = l)
    (hj : ∀ i, (jInv (W i) = 0 ∧ l % 3 = 1) ∨ (jInv (W i) = 1728 ∧ l % 4 = 1) ∨
      (jInv (W i) ≠ 0 ∧ jInv (W i) ≠ 1728 ∧ vAdd q (jInv (W i)) = 0 ∧ vAdd q (jInv (W i) - 1728) = 0))
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (jInvInProof_2 : ∃ i, jInv (W i) = 0 ∨ jInv (W i) = 1728) (σ : L ≃ₐ[K] L) (hσ : IsFrobeniusAtImpl l w σ) (M : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod p))
    (hM : ∀ i (v : Fin 2 → ZMod p), WeierstrassCurve.Affine.Point.map (W' := W i) (σ : L →ₐ[K] L) (e i v) =
      e i ((M i).mulVec v))
    (hshapeImpl : ψ * M 0 = M 1 * ψ ∨ (W 0 = W 1 ∧ τ 0 = τ 1 ∧ (∀ v : Fin 2 → ZMod p, (e 0 v).xRep 0 = (e 1 v).xRep 0) ∧
      ∃ (a c : ZMod p) (J : Matrix (Fin 2) (Fin 2) (ZMod p)), ψ = a • 1 + J ∧ J.trace = 0 ∧ J ≠ 0 ∧
        M 0 * J = c • (J * M 0))) :
    NumberFieldMatrixCondition_2 p A N ρ (algebraMap K L (jInv (W 0))) (algebraMap K L (jInv (W 1))) w
      (⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) / 6) := by
  set K₀ := ⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ with ramificationIdxInProof
  have hAlgebraMapNeZero : (0 : ℝ) < 3 * l := by have := hl.pos; positivity
  have hK₀ : 1 ≤ K₀ := Nat.le_floor (by rw [Nat.cast_one, one_le_div hAlgebraMapNeZero]; exact realInProof_36.le)
  have finsuppSingle_54 : ψ.det ≠ 0 := hψ ▸ ht
  have hjSImpl : ∀ i, (jInv (W i) = 0 ∨ jInv (W i) = 1728) →
      (jInv (W i) = 0 ∧ l % 3 = 1) ∨ (jInv (W i) = 1728 ∧ l % 4 = 1) := fun i hi => by
    rcases hj i with h | h | h
    exacts [Or.inl h, Or.inr h, (hi.elim h.1 h.2.1).elim]
  have hMemFilterIdentity_4 : ∀ i, ¬ (jInv (W i) = 0 ∨ jInv (W i) = 1728) →
      jInv (W i) ≠ 0 ∧ jInv (W i) ≠ 1728 ∧ vAdd q (jInv (W i)) = 0 ∧
        vAdd q (jInv (W i) - 1728) = 0 := fun i hi => by
    rcases hj i with h | h | h
    exacts [(hi (Or.inl h.1)).elim, (hi (Or.inr h.1)).elim, h]
  have hint : ∀ i, 0 ≤ vAdd w (algebraMap K L (jInv (W i))) := fun i => by
    by_cases hi : jInv (W i) = 0 ∨ jInv (W i) = 1728
    · refine vAddNonneg_5 ?_
      rcases hi with h | h
      · rw [h, map_zero, map_zero]; exact zero_le_one
      · rw [h, map_ofNat, show (1728 : L) = algebraMap (𝓞 L) L 1728 from (map_ofNat _ 1728).symm]
        exact w.valuation_le_one _
    · exact (vAddEqZero_3 q w hw (hMemFilterIdentity_4 i hi).2.2.1).ge
  have hFs : ∀ i, (jInv (W i) = 0 ∨ jInv (W i) = 1728) → ∃ A' : Matrix (Fin 2) (Fin 2) ℤ,
      A'.det = l ∧ NullCondition A' (τ i) (τ i) ∧ A'.map ((↑) : ℤ → ZMod p) = M i := fun i hi =>
    mulVecMatrix_2 hT ι p hp (W i) (e i) (he i) (τ i) (hτ i) (hΔ i) l hl
      hLBound hlpImpl q hq w hw (hjSImpl i hi) σ hσ (M i) (hM i)
  have key : (N * K₀ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) / 6) ≤ vAdd w ρ := by
    have hRangeFilterMembership : ∀ k : ℕ, k ≤ K₀ → (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) := fun k hk =>
      (Nat.cast_le.2 hk).trans (Nat.floor_le (by positivity))
    have hAevalIdentity_16 : ∀ X₀ : Matrix (Fin 2) (Fin 2) ℤ, NullCondition X₀ (τ 0) (τ 1) →
        (∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) → ZModDetCondition ψ ((k : ℤ) • X₀)) →
          False := by
      intro X₀ hValuationIdentity_3 naturalInProof_53
      set S := (Finset.Icc 1 K₀).image (fun k : ℕ => (k : ℤ) • X₀) with hS
      have hClosedBallMembership : X₀ ≠ 0 := by
        rintro rfl
        have := hValuationIdentity_3.1
        simp at this
      have hmem : ∀ X ∈ S, ZModDetCondition ψ X ∧ NullCondition X (τ 0) (τ 1) ∧ -X ∉ S := by
        intro X hX
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hX
        obtain ⟨hk1Impl, hKBound⟩ := Finset.mem_Icc.1 hk
        refine ⟨naturalInProof_53 k hk1Impl (hRangeFilterMembership k hKBound), nullCondition_8 hValuationIdentity_3 (by omega), fun hneg => ?_⟩
        obtain ⟨k', hk', hPowIdentity_89⟩ := Finset.mem_image.1 hneg
        have h1 := (Finset.mem_Icc.1 hk').1
        have h2 : ((k' : ℤ) + k) • X₀ = 0 := by rw [add_smul, hPowIdentity_89, neg_add_cancel]
        rcases smul_eq_zero.1 h2 with h | h
        · omega
        · exact hClosedBallMembership h
      obtain ⟨C, δ, hδ, hbound⟩ := hR.order ψ (τ 0) (τ 1) S hψ hmem
      have hcard : 0 < S.card :=
        Finset.card_pos.2 ⟨X₀, Finset.mem_image.2 ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hK₀⟩, by simp⟩⟩
      have h0 := hbound (τ 0) (τ 1) 0 hδ (by simp) (by simp)
      rw [zero_pow (Nat.mul_pos hR.pos.1 hcard).ne', mul_zero, norm_le_zero_iff, ← hρ] at h0
      exact hOneBound_25 (ι.injective (by rw [h0, map_zero]))
    have hfin : ∀ i s g : Fin 2, i ≠ s → s ≠ g → i = g := by decide
    have hJInvIdentity_2 : ∀ s g : Fin 2, s ≠ g → (jInv (W s) = 0 ∨ jInv (W s) = 1728) →
        ¬ (jInv (W g) = 0 ∨ jInv (W g) = 1728) →
          (N * K₀ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) / 6) ≤ vAdd w ρ := by
      intro s g hsg hs hg
      have hgen := hMemFilterIdentity_4 g hg
      obtain ⟨As, hAs, hRamificationIdx_5, hRamificationIdx_11⟩ := hFs s hs
      obtain ⟨Mf, _, _, _, ιM, algebraMapInProof_164, hζ, hcmImpl⟩ := zModNePeriodPair hT ι p l hl
      obtain ⟨w', hw'⟩ := asIdealIdentity_4 (M := Mf) w
      obtain ⟨ϖ, hϖ, hValuationEqBy_11⟩ := asIdealEqIdeal q w hw w' hw'
      obtain ⟨τ₁, A₁, j₀, hA₁, hRamificationIdx_8, hMulLeAdd, aevalInProof_80⟩ := detEqNullCondition hT ι l hl hLBound ιM algebraMapInProof_164
        (fun τ₀ A hA h => (hcmImpl τ₀ A hA h).1) q hq w hw w' hw' ϖ hϖ (jInv (W g))
        (Or.inr (Or.inr ⟨hgen.2.2.1, hgen.2.2.2⟩))
      have hValuationEqBy_28 : w'.valuation Mf (algebraMap L Mf (algebraMap K L (jInv (W g))) - j₀) < 1 := by
        have h2 := aevalInProof_80.trans_lt hValuationEqBy_11
        rwa [map_pow, pow_lt_one_iff two_ne_zero] at h2
      have hjqImpl : q.valuation K (jInv (W g)) ≤ 1 :=
        (valuationEqOne_25 hgen.1 hgen.2.2.1).le
      obtain ⟨g', hmatchImpl⟩ := periodPairIdentity_4 hT ι p (W g) (e g) (he g) (τ g) (hτ g) (hΔ g) l hl hLBound hlpImpl
        ιM algebraMapInProof_164 hζ (fun τ₀ A hA h => (hcmImpl τ₀ A hA h).2) q hq w hw w' hw' hjqImpl τ₁ A₁ hA₁ hRamificationIdx_8 j₀ hMulLeAdd
        hValuationEqBy_28
      have hA₂ : (g'.1 * (A₁ * (g'⁻¹).1)).det = l := by
        rw [Matrix.det_mul, Matrix.det_mul, hA₁, Matrix.SpecialLinearGroup.det_coe,
          Matrix.SpecialLinearGroup.det_coe, one_mul, mul_one]
      have hRamificationIdx_2 := nullConditionMatrix g' hRamificationIdx_8
      have hMulStrictBound : ιM j₀ = modularFormDiscriminant (g' • τ₁) := by rw [modularFormDenomEq, hMulLeAdd]
      obtain ⟨ValuationAlgebraMapCondition, hFactorialBound, hRamificationIdx_9, hCand⟩ := mulVecMatrix hT ι p hp (W g) (e g) (he g)
        (τ g) (hτ g) (hΔ g) l hl hLBound hlpImpl ιM algebraMapInProof_164 q hq w hw w' hw' hgen σ hσ (M g) (hM g) (g' • τ₁) _
        hA₂ hRamificationIdx_2 j₀ hMulStrictBound hValuationEqBy_28 hmatchImpl
      obtain ⟨τ₀, hSiegelIdentity_10, hRamificationIdx_10⟩ : ∃ τ₀ : Fin 2 → ℍ, τ₀ s = τ s ∧ τ₀ g = g' • τ₁ :=
        ⟨fun i => if i = s then τ s else g' • τ₁, by simp, by simp [Ne.symm hsg]⟩
      obtain ⟨B, hB⟩ : ∃ B : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ, ∀ i, (B i).det = l ∧
          NullCondition (B i) (τ₀ i) (τ₀ i) ∧ (B i).map ((↑) : ℤ → ZMod p) = M i := by
        refine ⟨fun i => if i = s then As else ValuationAlgebraMapCondition, fun i => ?_⟩
        by_cases hi : i = s
        · subst hi
          simp only [↓reduceIte, hSiegelIdentity_10]
          exact ⟨hAs, hRamificationIdx_5, hRamificationIdx_11⟩
        · have hig := hfin i s g hi hsg
          simp only [hi, ↓reduceIte]
          rw [hig, hRamificationIdx_10]
          exact ⟨hFactorialBound, hRamificationIdx_9, hCand⟩
      have hint' : ψ * (B 0).map ((↑) : ℤ → ZMod p) = (B 1).map ((↑) : ℤ → ZMod p) * ψ := by
        rw [(hB 0).2.2, (hB 1).2.2]
        rcases hshapeImpl with h | ⟨hW, -⟩
        · exact h
        · exfalso
          have hProdEqPow : ∀ i, W i = W 0 := by
            intro i
            fin_cases i
            exacts [rfl, hW.symm]
          have hRamificationIdx_3 : W s = W g := (hProdEqPow s).trans (hProdEqPow g).symm
          exact hg (hRamificationIdx_3 ▸ hs)
      obtain ⟨X₀, hValuationIdentity_3, naturalInProof_53⟩ := existsMatrixNullCondition hT p l hl realInProof_36 (τ₀ 0) (τ₀ 1) (B 0) (B 1)
        (hB 0).1 (hB 1).1 (hB 0).2.1 (hB 1).2.1 ψ finsuppSingle_54 (Or.inl hint')
      have nullCondition_18 : NullCondition (g'.1 * (A₁ * (g'⁻¹).1)) (τ₀ g) (τ₀ g) := by rw [hRamificationIdx_10]; exact hRamificationIdx_2
      have hRamificationIdx : ιM j₀ = modularFormDiscriminant (τ₀ g) := by rw [hRamificationIdx_10]; exact hMulStrictBound
      have hZMod_9 : ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 → ∃ x : Mf,
          ιM x = corollariesInProof_2 k p * periodPair_2 k p v (τ₀ g) ∧
          w'.valuation Mf (algebraMap L Mf (xRepAlgebraMap k p (W g) (e g v)) - x) < 1 := by
        rw [hRamificationIdx_10]; exact hmatchImpl
      exact corollariesInProof_139 hT ι p hp W hΔ e he τ hτ hR ψ hψ ht ρ hρ hOneBound_25 l hl hLBound hlpImpl ιM
        algebraMapInProof_164 hζ hcmImpl q hq w hw w' hw' ϖ hϖ s g hsg hs τ₀ hSiegelIdentity_10 _ hA₂ nullCondition_18 j₀ hRamificationIdx hZMod_9 X₀ hValuationIdentity_3 K₀
        (fun k hk1Impl hKBound => naturalInProof_53 k hk1Impl (hRangeFilterMembership k hKBound)) hgen aevalInProof_80
    by_cases h0 : jInv (W 0) = 0 ∨ jInv (W 0) = 1728 <;>
      by_cases h1 : jInv (W 1) = 0 ∨ jInv (W 1) = 1728
    ·
      exfalso
      obtain ⟨A0Impl, hA0Impl, hRamificationIdx_12, hRamificationIdx_7⟩ := hFs 0 h0
      obtain ⟨A1, hA1, hRamificationIdx_4, hRamificationIdx_6⟩ := hFs 1 h1
      obtain ⟨X₀, hValuationIdentity_3, naturalInProof_53⟩ : ∃ X₀ : Matrix (Fin 2) (Fin 2) ℤ, NullCondition X₀ (τ 0) (τ 1) ∧
          ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) → ZModDetCondition ψ ((k : ℤ) • X₀) := by
        rcases hshapeImpl with h | ⟨-, hHW_4, -, a, c, J, hAlgebraMapEqBy_7, hJt, hJ0Impl, argumentInProof_8⟩
        · exact existsMatrixNullCondition hT p l hl realInProof_36 (τ 0) (τ 1) A0Impl A1 hA0Impl hA1 hRamificationIdx_12 hRamificationIdx_4 ψ finsuppSingle_54
            (Or.inl (by rw [hRamificationIdx_7, hRamificationIdx_6]; exact h))
        · exact existsMatrixNullCondition hT p l hl realInProof_36 (τ 0) (τ 1) A0Impl A0Impl hA0Impl hA0Impl hRamificationIdx_12 (hHW_4 ▸ hRamificationIdx_12) ψ finsuppSingle_54
            (Or.inr ⟨hHW_4, rfl, a, c, J, hAlgebraMapEqBy_7, hJt, hJ0Impl, by rw [hRamificationIdx_7]; exact argumentInProof_8⟩)
      exact hAevalIdentity_16 X₀ hValuationIdentity_3 naturalInProof_53
    · exact hJInvIdentity_2 0 1 (by decide) h0 h1
    · exact hJInvIdentity_2 1 0 (by decide) h1 h0
    · exfalso
      obtain ⟨i, hi⟩ := jInvInProof_2
      fin_cases i
      exacts [h0 hi, h1 hi]
  unfold NumberFieldMatrixCondition_2 minVAdd
  rw [min_eq_left (by exact_mod_cast hint 0), min_eq_left (by exact_mod_cast hint 1)]
  calc (A / p : ℝ) * (0 + 0) + N * (K₀ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) / 6)
      = N * K₀ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) / 6 := by ring
    _ ≤ vAdd w ρ := key

end Corollaries
