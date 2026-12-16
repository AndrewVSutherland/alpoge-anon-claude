module
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.LamMatrixDetCondition2
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.ToAffinePoint
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.MultBound
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.Frames2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial IsDedekindDomain Arithmetic.V UnivConditionCondition CorollariesLogCotangentCondition_19

private theorem oneBound_410 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : LogForms ρ) (R : ℕ) : 1 ≤ supportCard ω R := by
  unfold supportCard
  have : (0 : ℝ) ≤ 2 * ω.g * (∑ p : Fin ω.g × Fin (r + 1) × Fin (r + 1),
      (ω.c p.1 p.2.1 p.2.2).support.card) * (R : ℝ) ^ 2 := by positivity
  linarith

private theorem expBound_8 {expBound_253 expBound_252 X Y Z toAffinePoint hP hξ C₁ C₀ ε L : ℝ} (hcmp : expBound_253 ≤ expBound_252 + X + Y + Z)
    (hFV : expBound_252 ≤ ε * hP + C₁ * (1 + L)) (hbdImpl : Z ≤ toAffinePoint) (hH : hP ≤ hξ + C₀) (hε : 0 < ε) (hL : 1 ≤ 1 + L) :
    expBound_253 ≤ ε * hξ + 1 * toAffinePoint + (|C₁| + ε * |C₀| + |X| + |Y|) * (1 + L) := by
  have gen : ∀ x : ℝ, x ≤ |x| * (1 + L) := fun x =>
    (le_abs_self x).trans (le_mul_of_one_le_right (abs_nonneg x) hL)
  have e1 : C₁ * (1 + L) ≤ |C₁| * (1 + L) := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have e2 : ε * C₀ ≤ ε * |C₀| * (1 + L) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (gen _) hε.le
  have e3Impl := gen X
  have e4 := gen Y
  have hLogHeightEqMulNonneg := mul_le_mul_of_nonneg_left hH hε.le
  rw [mul_add] at hLogHeightEqMulNonneg
  rw [add_mul, add_mul, add_mul]
  linarith

set_option maxHeartbeats 1000000 in
theorem haveICharZero_5 : UnivConditionCondition := by
  intro logHeightInProof_9 k _ _ r ι ρ hρ ω K _ _ o ξ Φ B _ u i hu
  classical
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have := Fintype.ofFinite B
  obtain ⟨lam, hlam⟩ := isIntegralDistinct_2 Φ.e Φ.independent
  have applyNonneg_2 : ξ o = 1 := Φ.mvPolynomialInProof_35.2.1
  have hEmptyIdentity : ω.Λ o = ∅ := Φ.mvPolynomialInProof_35.1
  set P := abcStatementPair_2 ξ o applyNonneg_2 Φ.adjoin Φ.D with hP
  have hPJ : ∀ y : Fin Φ.n → K, P.matrixDet y = matrixDet_9 Φ y := fun y =>
    matrixDetEqMatrix_4 ξ o applyNonneg_2 Φ.adjoin Φ.D y
  have hu0 : ∀ β, u β ≠ 0 := fun β h => hu β (by rw [h, map_zero])
  set U : Finset K := Finset.univ.image (fun p : Fin (r + 1) × (Fin (r + 1) → Bool) × Fin (r + 1) =>
    sizeZMod ξ p.1 p.2.1 p.2.2) ∪ Finset.univ.image u with hU
  have hAlgebraMapBound_8 : ∀ b β l, sizeZMod ξ b β l ∈ U := fun b β l => by
    rw [hU]; exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨(b, β, l), Finset.mem_univ _, rfl⟩)
  have hUuImpl : ∀ β, u β ∈ U := fun β => by
    rw [hU]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem u (Finset.mem_univ β))
  have hEncodeBoundEqBy_4 : ∀ b β (x : K), x ∈ U → ∀ t : Fin (r + 2), encodeBound ξ b β x t ∈ U := by
    intro b β x hx t
    refine Fin.cases ?_ (fun l => ?_) t
    · simpa [encodeBound] using hx
    · simpa [encodeBound] using hAlgebraMapBound_8 b β l
  haveI : Fintype (FramesImpl P U) := CorollariesLogCotangentCondition_19.instFintypeFramesImpl P U
  set inlInr_6 : FramesImpl P U → Fin P.n → P.K := fun f m => ((f.1 m).1 : K) with huF
  have hMatrixDetDistinct_4 : ∀ y : Fin Φ.n → K, (∀ m, y m ∈ U) → matrixDet_9 Φ y ≠ 0 →
      ∃ f : FramesImpl P U, ∀ m, ((f.1 m).1 : K) = y m := fun y hy hJImpl => by
    have hJ' : P.matrixDet y ≠ 0 := by rw [hPJ]; exact hJImpl
    exact ⟨⟨fun m => ⟨y m, hy m⟩, valueNeZero_190 P hJ', hJ'⟩, fun _ => rfl⟩
  set iccSelf : Fin (r + 1) → (Fin (r + 1) → Bool) → K := fun b β => sizeZMod ξ b β o with isUnitSubmoduleSubfield
  set IsSymmMatrixCondition_2 : B → Fin Φ.n → Fin (Φ.n + 1) := fun β m => if m = i β then 0 else m.succ with hJSubsetIci
  have hLamIdentity_72 : LamMatrixDetCondition Φ lam 1 iccSelf Fin.succ := fun b β hb hβ =>
    lamGtEncodeBound_2 hρ Φ lam hlam hb β hβ (sizeZMod ξ b β o)
  have hLamIdentity_41 : ∀ β, LamMatrixDetCondition Φ lam (Φ.D (i β) (u β) / u β) (fun _ _ => u β) (IsSymmMatrixCondition_2 β) :=
    fun β b β' hb hβ' => lamGtEncodeBound hρ Φ lam hlam hb β' hβ' (u β) (i β)
  set quantitativeCarrier : Finset K := Finset.univ.image (fun p : Fin (r + 1) × (Fin (r + 1) → Bool) × (Fin Φ.n → Fin (r + 2)) =>
      matrixDet_9 Φ fun m => encodeBound ξ p.1 p.2.1 (iccSelf p.1 p.2.1) (p.2.2 m)) ∪
    Finset.univ.image (fun p : B × Fin (r + 1) × (Fin (r + 1) → Bool) × (Fin Φ.n → Fin (r + 2)) =>
      matrixDet_9 Φ fun m => encodeBound ξ p.2.1 p.2.2.1 (u p.1) (p.2.2.2 m)) with matrixDetEncodeBound
  set G₂ : Finset K := subringInProof_187 ω lam ξ ∪ U ∪ U.image (·⁻¹) ∪ quantitativeCarrier ∪
    Finset.univ.image (fun β => Φ.D (i β) (u β) / u β) with hG₂
  obtain ⟨R, hR, houseCoeff⟩ := numberFieldPos (univImage_22 ω lam)
  obtain ⟨G₀, C₀, hC₀⟩ := algebraMapLeLogHeight ξ o applyNonneg_2 Φ.adjoin Φ.D
  set intermediateFieldInProof_32 : ℝ := (((r : ℝ) + 2) * supportCard ω R) ^ Φ.n with intermediateFieldSupportCard
  have hIntermediateFieldEqBy_8 : 1 ≤ intermediateFieldInProof_32 := by
    have h1 : 1 ≤ supportCard ω R := oneBound_410 ω R
    exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by have := (r.cast_nonneg : (0 : ℝ) ≤ r); linarith) h1)
  refine ⟨1, fun ε hε => ?_⟩
  obtain ⟨G₁, hG₁⟩ := logHeightInProof_9 P (FramesImpl P U) inlInr_6 (fun f m => f.2.1 m) (fun f => f.2.2) ε hε
  refine ⟨G₁ ∪ G₀ ∪ G₂, fun d => ?_⟩
  obtain ⟨C₁, hC₁⟩ := hG₁ d trivial
  refine ⟨|C₁| + ε * |C₀ d| + |d * Real.log intermediateFieldInProof_32| + |2 * Φ.n * (d * Real.log R)|, ?_⟩
  intro F _ _ hd z hzG hzkImpl t ⟨a, b, ht⟩
  subst ht hd
  have hA₁ : ∀ g ∈ G₁, g ∈ z.A := fun g hg => hzG g (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl hg))))
  have hA₀ : ∀ g ∈ G₀, g ∈ z.A := fun g hg => hzG g (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr hg))))
  have hA₂ : ∀ g ∈ G₂, g ∈ z.A := fun g hg => hzG g (Finset.mem_union.2 (Or.inr hg))
  have hCoeffMemSubring : ∀ g ∈ subringInProof_187 ω lam ξ, g ∈ z.A := fun g hg => hA₂ g (by
    rw [hG₂]; exact Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl
      (Finset.mem_union.2 (Or.inl hg))))))))
  have hSuppLogBound : ∀ x ∈ U, x ∈ z.A := fun x hx => hA₂ x (by
    rw [hG₂]; exact Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl
      (Finset.mem_union.2 (Or.inr hx))))))))
  have hMemUnion : ∀ x ∈ U, x⁻¹ ∈ z.A := fun x hx => hA₂ _ (by
    rw [hG₂]; exact Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr
      (Finset.mem_image_of_mem _ hx)))))))
  have hMemUnion_3 : ∀ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)),
      matrixDet_9 Φ (fun m => encodeBound ξ b β (iccSelf b β) (τ m)) ∈ z.A := fun b β τ => hA₂ _ (by
    rw [hG₂]; refine Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr ?_)))
    rw [matrixDetEncodeBound]; exact Finset.mem_union.2 (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ (b, β, τ)))))
  have hMemUnion_2 : ∀ β (b : Fin (r + 1)) (β' : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)),
      matrixDet_9 Φ (fun m => encodeBound ξ b β' ((fun _ _ => u β) b β') (τ m)) ∈ z.A := fun β b β' τ => hA₂ _ (by
    rw [hG₂]; refine Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr ?_)))
    rw [matrixDetEncodeBound]; exact Finset.mem_union.2 (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ (β, b, β', τ)))))
  have hqA : ∀ β, Φ.D (i β) (u β) / u β ∈ z.A := fun β => hA₂ _ (by
    rw [hG₂]; exact Finset.mem_union.2 (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ β))))
  have hUne : ∀ x ∈ U, x ≠ 0 → z.val x ≠ 0 := fun x hx h0 => valuationNeZero z (hSuppLogBound x hx) (hMemUnion x hx) h0
  have hQ : ∀ q : ℚ, ((q : ℚ) : K) ∈ z.A := fun q => by simpa using hzkImpl (q : k)
  have hFinitePlaceIdentity_4 : ∀ c ∈ univImage_22 ω lam, ∀ w : FinitePlace F, w ((R : F) * integerInProof_4 z hzkImpl c) ≤ 1 :=
    fun c hc => (houseCoeff F (integerInProof_4 z hzkImpl) c hc).1
  have lastInProof_8 : ∀ c ∈ univImage_22 ω lam, ∀ v : InfinitePlace F, v (integerInProof_4 z hzkImpl c) ≤ R :=
    fun c hc => (houseCoeff F (integerInProof_4 z hzkImpl) c hc).2
  have hzo : z.val (ξ o) = 1 := by rw [applyNonneg_2, valuationEqOne]
  set jjImpl : Option B → F := fun β => β.elim 1 fun β => z.val (Φ.D (i β) (u β) / u β) with hjj
  set mvPolynomialEqDet : Option B → Unit → F := fun β _ => β.elim 1 fun β => z.val (u β) with hIdealGtElim
  have hInfinitePlace_20 : ∀ v : InfinitePlace F, ∃ f : FramesImpl P U,
      Real.log (v (jjImpl (a v))) ≤ Real.log intermediateFieldInProof_32 + Real.log (v (z.val (P.matrixDet (inlInr_6 f)))) := by
    intro v
    have key : ∀ (q : K) (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) (J : Fin Φ.n → Fin (Φ.n + 1)),
        LamMatrixDetCondition Φ lam q u₀ J → q ∈ z.A → (∀ b β, u₀ b β ∈ U) →
        (∀ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)),
          matrixDet_9 Φ (fun m => encodeBound ξ b β (u₀ b β) (τ m)) ∈ z.A) →
        z.val q ≠ 0 → ∃ f : FramesImpl P U, v (z.val q) ≤ intermediateFieldInProof_32 * v (z.val (P.matrixDet (inlInr_6 f))) := by
      intro q u₀ J hq hValuationEqLtOfNotGe minimalPeriodInProof hJA hq0Impl
      obtain ⟨b', β', τ, hle⟩ := matrixLeadLeCard hρ Φ lam z hzkImpl hCoeffMemSubring R lastInProof_8 q u₀ J hq hValuationEqLtOfNotGe hJA v
      have hJImpl : matrixDet_9 Φ (fun m => encodeBound ξ b' β' (u₀ b' β') (τ m)) ≠ 0 := by
        intro h
        rw [h, valueEqZero_2, map_zero, mul_zero] at hle
        exact (not_le.2 (InfinitePlace.pos_iff.2 hq0Impl)) hle
      obtain ⟨f, hf⟩ := hMatrixDetDistinct_4 _ (fun m => hEncodeBoundEqBy_4 b' β' _ (minimalPeriodInProof b' β') (τ m)) hJImpl
      refine ⟨f, ?_⟩
      have hfe : inlInr_6 f = fun m => encodeBound ξ b' β' (u₀ b' β') (τ m) := funext hf
      rw [hfe, hPJ]
      exact hle
    have realInProof_80 : ∀ x y : ℝ, 0 < x → 0 ≤ y → x ≤ intermediateFieldInProof_32 * y → Real.log x ≤ Real.log intermediateFieldInProof_32 + Real.log y := by
      intro x y hx hy h
      have hy' : 0 < y := by
        rcases hy.lt_or_eq with hy' | hy'
        · exact hy'
        · rw [← hy', mul_zero] at h; linarith
      rw [← Real.log_mul (by linarith) hy'.ne']
      exact Real.log_le_log hx h
    by_cases hc : ∃ β, a v = some β ∧ z.val (Φ.D (i β) (u β) / u β) ≠ 0
    · obtain ⟨β, hβ, hNeInProof⟩ := hc
      obtain ⟨f, hf⟩ := key _ _ _ (hLamIdentity_41 β) (hqA β) (fun _ _ => hUuImpl β) (hMemUnion_2 β) hNeInProof
      refine ⟨f, ?_⟩
      rw [hjj, hβ]
      exact realInProof_80 _ _ (InfinitePlace.pos_iff.2 hNeInProof) (apply_nonneg v _) hf
    · have hLogNonneg : Real.log (v (jjImpl (a v))) = 0 := by
        rcases hav : a v with _ | β
        · simp [hjj]
        · have h0 : z.val (Φ.D (i β) (u β) / u β) = 0 := by
            by_contra h
            exact hc ⟨β, hav, h⟩
          simp [hjj, h0]
      obtain ⟨f, hf⟩ := key 1 iccSelf Fin.succ hLamIdentity_72 (one_mem _) (fun b β => hAlgebraMapBound_8 b β o) hMemUnion_3
        (by rw [valuationEqOne]; exact one_ne_zero)
      refine ⟨f, ?_⟩
      rw [hLogNonneg]
      rw [valuationEqOne, map_one] at hf
      have := realInProof_80 1 _ one_pos (apply_nonneg v _) hf
      rwa [Real.log_one] at this
  have inlInr : ∀ w : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := fun w =>
    Real.log_nonneg (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le)
  have hFinitePlace_15 : ∀ (w : FinitePlace F) (p p' q' : Prop) [Decidable p] [Decidable p'] [Decidable q'],
      (p → p' ∨ q') → (if p then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
        (if p' then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
          (if q' then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro w p p' q' _ _ _ h
    have := inlInr w
    by_cases hp : p
    · rw [if_pos hp]
      rcases h hp with h' | h'
      · rw [if_pos h']; split_ifs <;> linarith
      · rw [if_pos h' (c := q')]; split_ifs <;> linarith
    · rw [if_neg hp]; split_ifs <;> linarith
  have hLogLeR : ∀ w : FinitePlace F, 0 < w (R : F) := fun w => FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 hR.ne')
  have logInProof_150 : ∀ (w : FinitePlace F) (x y : F), x ≠ 0 → w ((R : F) ^ (2 * Φ.n) * x) ≤ w y →
      Real.log (w x) ≤ 2 * Φ.n * Real.log (w (R : F))⁻¹ + Real.log (w y) := by
    intro w x y hx h
    have hx' : 0 < w x := FinitePlace.pos_iff.2 hx
    have hpos : 0 < w ((R : F) ^ (2 * Φ.n) * x) := by
      rw [map_mul, map_pow]; exact mul_pos (pow_pos (hLogLeR w) _) hx'
    have h2 := Real.log_le_log hpos h
    rw [map_mul, map_pow, Real.log_mul (pow_ne_zero _ (hLogLeR w).ne') hx'.ne', Real.log_pow] at h2
    rw [Real.log_inv]
    push_cast at h2 ⊢
    linarith
  set PbImpl : FinitePlace F → Prop := fun w => ∀ o', ω.Λ o' = ∅ → ∃ j, w (z.val (ξ o')) < w (z.val (ξ j)) with hPb
  have hdmemInProof_2 : ∀ w : FinitePlace F, ∃ f : FramesImpl P U,
      Real.log (w (jjImpl (b w))) -
          (if ∃ t, w (mvPolynomialEqDet (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
        2 * Φ.n * Real.log (w (R : F))⁻¹ + (Real.log (w (z.val (P.matrixDet (inlInr_6 f)))) -
          (if ∃ t, w (z.val (inlInr_6 f t)) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)) +
          (if PbImpl w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro w
    have key : ∀ (q : K) (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) (J : Fin Φ.n → Fin (Φ.n + 1)),
        LamMatrixDetCondition Φ lam q u₀ J → q ∈ z.A → (∀ b β, u₀ b β ∈ U) →
        (∀ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)),
          matrixDet_9 Φ (fun m => encodeBound ξ b β (u₀ b β) (τ m)) ∈ z.A) →
        z.val q ≠ 0 → ∃ (f : FramesImpl P U) (b' : Fin (r + 1)) (β' : Fin (r + 1) → Bool),
          (∀ m, w (z.val (inlInr_6 f m)) ≠ 1 → w (z.val (u₀ b' β')) ≠ 1 ∨ PbImpl w) ∧
          (∀ l, w (z.val (sizeZMod ξ b' β' l)) ≠ 1 → PbImpl w) ∧
          Real.log (w (z.val q)) ≤ 2 * Φ.n * Real.log (w (R : F))⁻¹ +
            Real.log (w (z.val (P.matrixDet (inlInr_6 f)))) := by
      intro q u₀ J hq hValuationEqLtOfNotGe minimalPeriodInProof hJA hq0Impl
      obtain ⟨b', β', τ, hle, hunit⟩ := matrixLeadLeInl hρ Φ lam z hzkImpl hCoeffMemSubring R hFinitePlaceIdentity_4 q u₀ J hq hValuationEqLtOfNotGe hJA w
      have hJImpl : matrixDet_9 Φ (fun m => encodeBound ξ b' β' (u₀ b' β') (τ m)) ≠ 0 := by
        intro h
        rw [h, valueEqZero_2, map_zero] at hle
        have hpos : 0 < w ((R : F) ^ (2 * Φ.n) * z.val q) :=
          FinitePlace.pos_iff.2 (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hR.ne')) hq0Impl)
        linarith
      obtain ⟨f, hf⟩ := hMatrixDetDistinct_4 _ (fun m => hEncodeBoundEqBy_4 b' β' _ (minimalPeriodInProof b' β') (τ m)) hJImpl
      have hfe : inlInr_6 f = fun m => encodeBound ξ b' β' (u₀ b' β') (τ m) := funext hf
      refine ⟨f, b', β', fun m hm => ?_, hunit, ?_⟩
      · rw [hfe] at hm
        beta_reduce at hm
        rcases Fin.eq_zero_or_eq_succ (τ m) with h | ⟨l, h⟩
        · rw [h] at hm
          exact Or.inl (by simpa [encodeBound] using hm)
        · rw [h] at hm
          exact Or.inr (hunit l (by simpa [encodeBound] using hm))
      · rw [hfe, hPJ]
        exact logInProof_150 w _ _ hq0Impl hle
    by_cases hc : ∃ β, b w = some β ∧ z.val (Φ.D (i β) (u β) / u β) ≠ 0
    · obtain ⟨β, hβ, hNeInProof⟩ := hc
      obtain ⟨f, b', β', rankOneInProof, -, differentiableOnEqExp⟩ := key _ _ _ (hLamIdentity_41 β) (hqA β) (fun _ _ => hUuImpl β) (hMemUnion_2 β) hNeInProof
      refine ⟨f, ?_⟩
      have hp := hFinitePlace_15 w (∃ t, w (z.val (inlInr_6 f t)) ≠ 1) (∃ t : Unit, w (z.val (u β)) ≠ 1) (PbImpl w)
        (fun ⟨m, hm⟩ => (rankOneInProof m hm).imp (fun h => ⟨(), h⟩) id)
      have hj : jjImpl (b w) = z.val (Φ.D (i β) (u β) / u β) := by simp only [hjj, hβ, Option.elim]
      have hpo : (if ∃ t, w (mvPolynomialEqDet (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) =
          (if ∃ t : Unit, w (z.val (u β)) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
        simp only [hIdealGtElim, hβ, Option.elim]
      rw [hj, hpo]
      linarith
    · have hLogNonneg : Real.log (w (jjImpl (b w))) = 0 := by
        rcases hbw : b w with _ | β
        · simp [hjj]
        · have h0 : z.val (Φ.D (i β) (u β) / u β) = 0 := by
            by_contra h
            exact hc ⟨β, hbw, h⟩
          simp [hjj, h0]
      obtain ⟨f, b', β', rankOneInProof, hKeySucc, differentiableOnEqExp⟩ := key 1 iccSelf Fin.succ hLamIdentity_72 (one_mem _) (fun b β => hAlgebraMapBound_8 b β o) hMemUnion_3
        (by rw [valuationEqOne]; exact one_ne_zero)
      refine ⟨f, ?_⟩
      rw [valuationEqOne, map_one, Real.log_one] at differentiableOnEqExp
      have hp := hFinitePlace_15 w (∃ t, w (z.val (inlInr_6 f t)) ≠ 1) False (PbImpl w) (fun ⟨m, hm⟩ => by
        rcases rankOneInProof m hm with h | h
        · exact Or.inr (hKeySucc o h)
        · exact Or.inr h)
      have hours : 0 ≤ (if ∃ t, w (mvPolynomialEqDet (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
        split_ifs
        · exact inlInr w
        · exact le_rfl
      rw [if_neg not_false] at hp
      rw [hLogNonneg]
      linarith
  choose a' ha' using hInfinitePlace_20
  choose b' hb' using hdmemInProof_2
  have hIsCMCondition : ∀ (β : Option B) (t : Unit), mvPolynomialEqDet β t ≠ 0 := by
    rintro (_ | β) t
    · simp [hIdealGtElim]
    · simpa [hIdealGtElim] using hUne (u β) (hUuImpl β) (hu0 β)
  have hInlInrDistinct_3 : ∀ (f : FramesImpl P U) m, z.val (inlInr_6 f m) ≠ 0 := fun f m =>
    hUne _ (f.1 m).2 (f.2.1 m)
  have hsupp : (Function.support fun w : FinitePlace F => Real.log (w (R : F))⁻¹).Finite :=
    (FinitePlace.hasFiniteMulSupport (Nat.cast_ne_zero.2 hR.ne')).subset fun w hw h1 => hw (by
      simp only [Function.mem_mulSupport, not_not] at h1
      simp [h1])
  have mulSupportSubfield : (Function.support fun w : FinitePlace F => 2 * (Φ.n : ℝ) * Real.log (w (R : F))⁻¹).Finite :=
    hsupp.subset fun w hw h1 => hw (by simp [h1])
  have hByIdentity_299 : {w | PbImpl w}.Finite := by
    have hfin : (⋃ l, {w : FinitePlace F | 1 < w (z.val (ξ l))}).Finite := by
      refine Set.finite_iUnion fun l => ?_
      by_cases hl : z.val (ξ l) = 0
      · refine Set.finite_empty.subset fun w hw => ?_
        have hlt : (1 : ℝ) < w (z.val (ξ l)) := hw
        rw [hl, map_zero] at hlt
        exact absurd hlt (by norm_num)
      · exact (FinitePlace.hasFiniteMulSupport hl).subset fun w hw => ne_of_gt hw
    refine hfin.subset fun w hw => ?_
    obtain ⟨l, hl⟩ := hw o hEmptyIdentity
    rw [hzo, map_one] at hl
    exact Set.mem_iUnion.2 ⟨l, hl⟩
  have hcmp := multBound_2 jjImpl mvPolynomialEqDet a b (fun f => z.val (P.matrixDet (inlInr_6 f)))
    (fun f m => z.val (inlInr_6 f m)) a' b' hIsCMCondition hInlInrDistinct_3 (fun _ => Real.log intermediateFieldInProof_32)
    (fun w => 2 * (Φ.n : ℝ) * Real.log (w (R : F))⁻¹) mulSupportSubfield PbImpl hByIdentity_299 ha' (fun w => by convert hb' w)
  have hFV := hC₁ F rfl z hA₁ hQ a' b'
  have hH := hC₀ F z hA₀ hzkImpl
  try rw [← hP] at hH
  have hbdImpl := AevalMvPowerSeriesTheory.finitePlaceBound ω (fun l => z.val (ξ l)) o hzo hEmptyIdentity PbImpl fun w h => h
  rw [infinitePlaceEqFinrank_2] at hcmp
  rw [← mul_finsum (fun w : FinitePlace F => Real.log (w (R : F))⁻¹) (2 * (Φ.n : ℝ))] at hcmp
  rw [finitePlaceEqFinrank_4 hR] at hcmp
  exact expBound_8 hcmp hFV hbdImpl hH hε (oneLeLog_2 F)

end Corollaries.LogCotangent
