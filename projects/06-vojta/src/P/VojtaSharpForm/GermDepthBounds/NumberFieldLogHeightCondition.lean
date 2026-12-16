import P.VojtaSharpForm.GermDepthBounds.TowerConditionTowerCondition
import P.VojtaSharpForm.GermDepthBounds.GermCoeProp
import P.VojtaSharpForm.GermDepthBounds.ArithmeticCondition2

noncomputable section
namespace Arithmetic.V.SharpForm.ErrCondition_2
open NumberField Module Height MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.CompleteVarieties Variety
open AbcStatement (tower)
open Arithmetic.WittVectorMethod.NumberFieldSide (MatrixDerivationCondition)

private theorem boundedDegree_22 {σ : Type} {b : ℕ} {P : MvPolynomial σ ℤ} (h : MatrixDerivationCondition 2 b P) : Bounded b P :=
  ⟨h.1, h.2⟩

private theorem totalDegreeEqDerivation {σ : Type} {g b : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ b) (h : Bounded g P) :
    MatrixDerivationCondition 2 b P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem exceptionalInProof {e e' : ℕ} (h : e ≤ e') {σ F : Type} [CommRing F] {t : σ → F}
    (ht : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, hH, ⟨hd, hs⟩, hvImpl⟩ := ht
  exact ⟨H, hH, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hvImpl⟩

private theorem isTranscendenceBasisInProof_3 {K : Type} [Field K] [CharZero K] {n : ℕ} {τ : Fin n → K}
    (hτ : AlgebraicIndependent ℚ τ) (h : ∀ f, ∃ g, AlgOfSize g τ f) : IsTranscendenceBasis ℚ τ := by
  rw [hτ.isTranscendenceBasis_iff_isAlgebraic]
  refine ⟨fun f => ?_⟩
  by_contra hf
  obtain ⟨g, H, hH, -, hzeroImpl⟩ := h f
  have hind := (hτ.option_iff_transcendental f).2 hf
  apply hH
  have h1 : aeval (fun o : Option (Fin n) => o.elim f τ) (MvPolynomial.map (algebraMap ℤ ℚ) H) = 0 := by
    rw [MvPolynomial.aeval_map_algebraMap]
    exact hzeroImpl
  have h2 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 := by
    rw [algebraicIndependent_iff_injective_aeval] at hind
    exact hind (h1.trans (map_zero _).symm)
  exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (h2.trans (map_zero _).symm)

private theorem fNeZero {k : Type} [Field k] {V : Variety k} {D : V.Divisor}
    {U : V.X.affineOpens} {f : V.K} (hU : ∃ x, x ∈ U.1) (hf : D.EqnCondition_3 U f) : f ≠ 0 := by
  obtain ⟨x, hx⟩ := hU
  rintro rfl
  exact (hf x hx).1 (zero_div _)

private theorem arithmeticErrCondition {F : Type} [Field F] [NumberField F] {𝒢 : Germ F} {Φ Ψ : Set 𝒢.K} (h : Φ ⊆ Ψ)
    {N : ℕ+} {w : Place F} {ℓ : ℝ} (hΦ : 𝒢.LogNormCondition Φ N w ℓ) : 𝒢.LogNormCondition Ψ N w ℓ := by
  obtain ⟨u, hu, hJImpl, hle⟩ := hΦ
  exact ⟨u, fun i => h (hu i), hJImpl, hle⟩

def germInProof_6 {k : Type} [Field k] [NumberField k] {V : Variety k} {q s : ℕ} (𝒜 : V.Atlas q s)
    (aevalEqPolynomial : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K))
    (hderImpl : ∀ a b, aevalEqPolynomial b (𝒜.τ a) = if a = b then 1 else 0) (hτ : IsTranscendenceBasis ℚ 𝒜.τ)
    {F : Type} [Field F] (z : Arithmetic.V.PointImpl V.K F) (hloc : Arithmetic.V.EffectiveLogDerivatives.SubmonoidEtaleCoordinatesIsOpenData z)
    (hValuationIdentity : Subfield.closure (z.A : Set V.K) = ⊤) (hmem : ∀ i, 𝒜.τ i ∈ z.A) : Germ F where
  K := V.K
  s := V.dim
  T := 𝒜.τ
  basis := hτ
  D := ⇑aevalEqPolynomial
  dual i j := by
    rw [hderImpl j i]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij]
  z := z
  isLocal := hloc
  mvPolynomialEqEval := hValuationIdentity
  mem := hmem

variable {F : Type} [Field F] [NumberField F]

open Classical in
def logElim {ι : Type} (κ : ι → F) (φ : F) (c : Place F → ι) (T : Finset (Place F)) (h : T → F)
    (w : Place F) : ℝ :=
  -Real.log (w.norm (κ (c w) / φ * if hw : w ∈ T then h ⟨w, hw⟩ else 1)) - if w ∈ T then w.logNorm else 0

private theorem logElimEqPlace (hPL : NumberFieldPlaceCondition) {ι : Type} [Finite ι] (κ : ι → F) (hκ : ∀ i, κ i ≠ 0) (φ : F)
    (hφ : φ ≠ 0) (c : Place F → ι) (T : Finset (Place F)) (h : T → F) (hh : ∀ w, h w ≠ 0) :
    (logElim κ φ c T h).support.Finite ∧ ∑ᶠ w, logElim κ φ c T h w =
      (∑ᶠ w : Place F, -Real.log (w.norm (κ (c w)))) + ∑ w : T, (-Real.log (w.1.norm (h w)) - w.1.logNorm) := by
  classical
  obtain ⟨hm, -, hp, -, -⟩ := hPL F
  have hpos : ∀ (w : Place F) (x : F), x ≠ 0 → 0 < w.norm x := fun w x hx =>
    lt_of_le_of_ne (hm w x x).2.2.1 (Ne.symm fun h0 => hx ((hm w x x).2.2.2.1.mp h0))
  set A : Place F → ℝ := fun w => Real.log (w.norm (κ (c w))) with hA
  set B : Place F → ℝ := fun w => Real.log (w.norm φ) with hB
  set C : Place F → ℝ :=
    fun w => if hw : w ∈ T then Real.log (w.norm (h ⟨w, hw⟩)) + w.logNorm else 0 with hC
  have hptImpl : ∀ w, logElim κ φ c T h w = -A w + B w - C w := by
    intro w
    have hk := hpos w _ (hκ (c w))
    have hf := hpos w _ hφ
    have hmul : ∀ x y : F, w.norm (x * y) = w.norm x * w.norm y := fun x y => (hm w x y).1
    have hinv : ∀ x : F, w.norm x⁻¹ = (w.norm x)⁻¹ := fun x => (hm w x x).2.1
    by_cases hw : w ∈ T
    · have hx := hpos w _ (hh ⟨w, hw⟩)
      simp only [logElim, hA, hB, hC, hw, ↓reduceDIte, ↓reduceIte, hmul, div_eq_mul_inv, hinv]
      rw [Real.log_mul (by positivity) hx.ne', Real.log_mul hk.ne' (inv_pos.mpr hf).ne', Real.log_inv]
      ring
    · simp only [logElim, hA, hB, hC, hw, ↓reduceDIte, ↓reduceIte, hmul, div_eq_mul_inv, hinv]
      have h1 : w.norm 1 = 1 := by
        have h0 : w.norm 1 ≠ 0 := fun h0 => one_ne_zero ((hm w 1 1).2.2.2.1.mp h0)
        have h2 := (hm w 1 1).1
        rw [mul_one] at h2
        exact mul_left_cancel₀ h0 (h2.symm.trans (mul_one _).symm)
      rw [h1, mul_one, Real.log_mul hk.ne' (inv_pos.mpr hf).ne', Real.log_inv]
      ring
  have hReduceDIteIdentity : ∀ w, w ∉ T → C w = 0 := fun w hw => by simp only [hC, hw, ↓reduceDIte]
  have argInProof_12 : (Function.support A).Finite := by
    refine (Set.finite_iUnion fun i => (hp (κ i) (hκ i)).1).subset fun w hw => ?_
    refine Set.mem_iUnion.mpr ⟨c w, fun h1 => hw ?_⟩
    simp only [hA, h1, Real.log_one]
  have hBf : (Function.support B).Finite :=
    (hp φ hφ).1.subset fun w hw h1 => hw (by simp only [hB, h1, Real.log_one])
  have hCf : (Function.support C).Finite := T.finite_toSet.subset fun w hw => by
    by_contra hT
    exact hw (hReduceDIteIdentity w (Finset.mem_coe.not.mp hT))
  have hSupportIdentity_8 : (Function.support fun w => -A w).Finite :=
    argInProof_12.subset fun w hw h0 => hw (show -A w = 0 by rw [h0, neg_zero])
  have hAB : (Function.support fun w => -A w + B w).Finite :=
    (hSupportIdentity_8.union hBf).subset (Function.support_add _ _)
  have heq : logElim κ φ c T h = fun w => -A w + B w - C w := funext hptImpl
  refine ⟨heq ▸ (hAB.union hCf).subset (Function.support_sub _ _), ?_⟩
  rw [heq, finsum_sub_distrib hAB hCf, finsum_add_distrib hSupportIdentity_8 hBf]
  have hsB : ∑ᶠ w, B w = 0 := (hp φ hφ).2
  have hsC : ∑ᶠ w, C w = ∑ w : T, (Real.log (w.1.norm (h w)) + w.1.logNorm) := by
    rw [finsum_eq_sum_of_support_subset C (s := T) fun w hw => by
      by_contra hT
      exact hw (hReduceDIteIdentity w (Finset.mem_coe.not.mp hT)), ← Finset.sum_coe_sort T C]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [hC, w.2, ↓reduceDIte]
  have hsTImpl : ∑ w : T, (-Real.log (w.1.norm (h w)) - w.1.logNorm) =
      -∑ w : T, (Real.log (w.1.norm (h w)) + w.1.logNorm) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [hsB, hsC, hsTImpl]
  ring

private theorem sqrtBound_3 {sqrtBoundFrame frameInProof H Y S B E d lamIdentity C1 ArithmeticActionSpanBoundCondition g : ℝ} (hsum : frameInProof = sqrtBoundFrame) (hkeyImpl : frameInProof ≤ 1 / B * H + E + 2 * d * lamIdentity)
    (hH : H ≤ S * (Y + d * C1)) (hH0 : 0 ≤ H) (hS : 0 < S) (hSB : (g + 1) * S ≤ B) (hg : 0 ≤ g) (hd : 0 ≤ d)
    (hC : 2 * lamIdentity + C1 ≤ ArithmeticActionSpanBoundCondition) (hcomapImpl : 0 ≤ C1) : sqrtBoundFrame ≤ 1 / (g + 1) * Y + (E + d * ArithmeticActionSpanBoundCondition) := by
  have hB : 0 < B := lt_of_lt_of_le (by positivity) hSB
  have hClosedBallMembership_2 : 0 ≤ Y + d * C1 := by
    by_contra hneg
    rw [not_le] at hneg
    nlinarith
  have h1 : 1 / B * H ≤ 1 / (g + 1) * (Y + d * C1) := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hB]
    calc H ≤ S * (Y + d * C1) := hH
      _ = 1 / (g + 1) * (Y + d * C1) * ((g + 1) * S) := by field_simp
      _ ≤ 1 / (g + 1) * (Y + d * C1) * B := by
        apply mul_le_mul_of_nonneg_left hSB
        positivity
  have h2 : 1 / (g + 1) * (d * C1) ≤ d * C1 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hd hcomapImpl]
  have h3 : d * (2 * lamIdentity + C1) ≤ d * ArithmeticActionSpanBoundCondition := mul_le_mul_of_nonneg_left hC hd
  rw [← hsum]
  nlinarith

structure NumberFieldLogHeightCondition (g j β Z C a L : ℕ) (N : ℕ+) : Prop where
  chartImpl : logInProof 1 (size (g + 1 + dimInProof (g + 1) 5)) = N
  rank : g + 1 ≤ a
  level : L = a + (g + 1 + dimInProof (g + 1) 4)
  size_le : size (L + dimInProof a 3) ≤ Z
  count : ∀ q s, q + s ≤ g → (q + 1) * (s + s + size (dimInProof g 2) * (g + 2) ^ (2 * g + 3)) ≤ 2 ^ β
  frame : 2 ^ (g + 1 + dimInProof (g + 1) 4 + dimInProof (g + 1) 2) ≤ β
  family : ∀ s n x, s ≤ g → n ≤ g → x ≤ (g + 2) ^ (2 * g + 3) → s + x ^ n ≤ a ∧ s + s ^ n ≤ a
  slope : (j + 1) * size (g + 1 + dimInProof (g + 1) 3) ≤ 2 ^ β
  logBound_7 : ∀ n ≤ g, 2 * Real.log ((N ^ (n + 1) * logInProof N (size (L + dimInProof a 5)) : ℕ+) : ℕ) +
    (1 + 2 * Real.log (logInProof N (size (g + 1 + dimInProof (g + 1) 5)) : ℕ)) ≤ C

theorem addGtErr (hPL : NumberFieldPlaceCondition) (hbal : NumberFieldDimCondition) (injectiveAlgebraMap_25 : CharZeroGermCondition) (hLP : NumberFieldPointCondition_3) (hstrictImpl : NumberFieldBasisCondition_10)
    (hSR : CharZeroGermCondition_5) (hCe : CharZeroAlgebraicIndependent) (independentInProof_5 : CharZeroGermCondition_11) (hBC : NumberFieldGermCondition_7) (independentInProof_4 : NumberFieldGermCondition_4)
    (independentInProof_2 : NumberFieldGermCondition_2) {e : ℕ → ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℕ → ℝ → ℝ} (errInProof_15 : NumberFieldGermCondition_3 e err) (β : ℕ → ℕ → ℕ)
    (Z B : ℕ → ℕ) (hN : ∀ g j, ∃ a L N, NumberFieldLogHeightCondition g j (β g j) (Z g) (B g) a L N) :
    NumberFieldDimCondition_2 (fun g j d => e g (β g j) d + Z g) fun g j d L => err g (β g j) d L + (d * B g : ℕ) := by
  intro g j₀ k _ _ V q s 𝒜 K A φ κ a m σ h𝒜 hK hφ hκ hA hm hσ ha F _ _ _ P hP
  classical
  beta_reduce
  obtain ⟨a₂, L₂, N₁, hn⟩ := hN g j₀
  generalize β g j₀ = β₀ at hn ⊢
  generalize Z g = Z₀ at hn ⊢
  generalize B g = B₀ at hn ⊢
  obtain ⟨L₁, hL1Impl⟩ : ∃ L₁, L₁ = g + 1 + dimInProof (g + 1) 4 := ⟨_, rfl⟩
  by_cases hx : Exceptional (e g β₀ (finrank ℚ F) + Z₀) (P.value ∘ 𝒜.τ)
  · exact Or.inl hx
  right
  intro c T D h hc hD
  have hqs : q + s ≤ g := h𝒜.1
  have hdim : V.dim ≤ s := by
    simpa using Fintype.card_le_of_injective _ 𝒜.independent.injective.of_comp
  have c1 := dimPos (g + 1) 1
  have hAddCommIdentity : 2 * dimInProof (g + 1) 1 ≤ dimInProof (g + 1) 2 := dimBound_6 (g + 1) 1
  have hProdsEqCardImageLe : 2 * dimInProof (g + 1) 2 ≤ dimInProof (g + 1) 3 := dimBound_6 (g + 1) 2
  have hDimEqAdd_2 : 2 * dimInProof (g + 1) 3 ≤ dimInProof (g + 1) 4 := dimBound_6 (g + 1) 3
  have hrank := hn.rank
  have hDimBoundIdentity_2 := dimBound_10 3 hrank
  have hL2 := hn.level
  have hSizeEqLeSucc : g ≤ size (g + 1) := (Nat.le_succ g).trans (sizeBound_3 _)
  obtain ⟨hHsizeIdentity, aevalEqPolynomial, hderImpl⟩ := hbal k V 𝒜.τ 𝒜.independent
  have hτ := isTranscendenceBasisInProof_3 𝒜.independent hHsizeIdentity
  obtain ⟨z, hzvImpl, hzAImpl, hIndependent_3, hIndependent_2⟩ := hLP k V F P
  have hIndependent : ∀ i j, 𝒜.t i j ∈ z.A := fun i j =>
    (hzAImpl _).2 (((𝒜.coordinates i) _).2 (Algebra.subset_adjoin ⟨j, rfl⟩) P.pt (hP i))
  let 𝒢 : Germ F := germInProof_6 𝒜 aevalEqPolynomial hderImpl hτ z hIndependent_3 hIndependent_2 fun i => hIndependent 0 (𝒜.base i)
  have hvalImpl : z.val ∘ 𝒢.T = P.value ∘ 𝒜.τ := by
    rw [hzvImpl]
    rfl
  have hExceptionalIdentity_2 : ¬ Exceptional Z₀ (z.val ∘ 𝒢.T) := fun h' =>
    hx (exceptionalInProof (by omega) (hvalImpl ▸ h'))
  have hExceptionalIdentity_3 : ¬ Exceptional (e g β₀ (finrank ℚ F)) (z.val ∘ 𝒢.T) := fun h' =>
    hx (exceptionalInProof (by omega) (hvalImpl ▸ h'))
  have pNat_3 : ∀ a' L k', V.dim ≤ a' → a' ≤ L → L + dimInProof a' k' ≤ L₂ + dimInProof a₂ 3 → 𝒢.IntermediateFieldValMaskMaskData a' 2 L k' := by
    intro a' L k' h1 h2 h3
    exact ⟨h1, h2, le_rfl, fun H hH hs h0 => hExceptionalIdentity_2 ⟨H, hH,
      ⟨(boundedDegree_22 hs).1.trans ((sizeBound_2 h3).trans hn.size_le), (boundedDegree_22 hs).2.trans
        (Nat.pow_le_pow_right two_pos ((sizeBound_2 h3).trans hn.size_le))⟩, h0⟩⟩
  have hR0Impl : ∀ k', k' ≤ 4 → 𝒢.IntermediateFieldValMaskMaskData (g + 1) 2 (g + 1) k' := fun k' hk' =>
    pNat_3 _ _ _ (by omega) le_rfl (by have := dimBound_2 (g + 1) hk'; omega)
  have hR1 : 𝒢.IntermediateFieldValMaskMaskData (g + 1) 2 L₁ 3 := pNat_3 _ _ _ (by omega) (by omega) (by omega)
  have hR2Impl : 𝒢.IntermediateFieldValMaskMaskData a₂ 2 L₂ 3 :=
    pNat_3 _ _ _ (by omega) (by omega) (by omega)
  have heightLeFinrank : ∀ f, AlgOfSize g 𝒜.τ f → SizedImpl 2 (g + 1) 𝒢.T f := by
    rintro f ⟨H, hH, hb, h0⟩
    exact ⟨H, hH, totalDegreeEqDerivation hSizeEqLeSucc hb, h0⟩
  have hAddIdentity_153 : ∀ i j, 𝒢.CoeffEvalCondition 2 (g + 1) (𝒜.t i j) := fun i j => ⟨hIndependent i j, heightLeFinrank _ (h𝒜.2 i j)⟩
  have hreg : ∀ f, AlgOfSize g 𝒜.τ f → 𝒢.CoeffEvalCondition 2 (g + 1) f := fun f hf =>
    hSR F (Fin s) 𝒢 (g + 1) 2 (g + 1) (𝒜.t 0) (hR0Impl 3 (by norm_num)) (hAddIdentity_153 0) 𝒜.generates f (heightLeFinrank f hf)
  have aevalEqEvalEval := fun L => (injectiveAlgebraMap_25 F 𝒢 (g + 1) 2 L).2.2.2.1
  have hs1 : 𝒢.s ≤ g + 1 := show V.dim ≤ g + 1 by omega
  have hdivImpl : ∀ x y : V.K, 𝒢.CoeffEvalCondition 2 (g + 1) x → 𝒢.CoeffEvalCondition 2 (g + 1) y → y ≠ 0 →
      𝒢.CoeffEvalCondition 2 (g + 2 + dimInProof (g + 1) 1) (x / y) ∧ z.val (x / y) = z.val x / z.val y ∧ z.val y ≠ 0 := by
    intro x y hx' hy hy0
    obtain ⟨hNeInProof, hyi⟩ := (injectiveAlgebraMap_25 F 𝒢 (g + 1) 2 (g + 1)).2.2.2.2.1 y (hR0Impl 0 (by norm_num)) hy
    have hx2 : 𝒢.CoeffEvalCondition 2 (g + 2) x := 𝒢.sizedInProof_2 (by norm_num) le_rfl (by omega) hx'
    have hmul := polynomialIdentity_5 𝒢 (aevalEqEvalEval (g + 2)) (by omega) (by omega) (by omega) le_rfl hx2 hyi
    have e2 : (y * y⁻¹ : V.K) = 1 := mul_inv_cancel₀ hy0
    have hv1 : z.val y * z.val y⁻¹ = 1 :=
      calc z.val y * z.val y⁻¹ = z.val (y * y⁻¹) := (algebraMapInProof_2 z hy.1 hyi.1).symm
        _ = z.val 1 := by rw [e2]
        _ = 1 := valuationEqOne z
    refine ⟨by rw [div_eq_mul_inv]; exact hmul, ?_, hNeInProof hy0⟩
    calc z.val (x / y) = z.val (x * y⁻¹) := by rw [div_eq_mul_inv]
      _ = z.val x * z.val y⁻¹ := algebraMapInProof_2 z hx2.1 hyi.1
      _ = z.val x / z.val y := by rw [div_eq_mul_inv, inv_eq_of_mul_eq_one_right hv1]
  have hWithTopIdentity_3 : ∀ x y : V.K, 𝒢.CoeffEvalCondition 2 (g + 2 + dimInProof (g + 1) 1) x → 𝒢.CoeffEvalCondition 2 (g + 1) y →
      𝒢.CoeffEvalCondition 2 (g + 2 + dimInProof (g + 1) 1 + dimInProof (g + 1) 1) (x * y) ∧ z.val (x * y) = z.val x * z.val y := by
    intro x y hx' hy
    have hy2 : 𝒢.CoeffEvalCondition 2 (g + 2 + dimInProof (g + 1) 1) y := 𝒢.sizedInProof_2 (by norm_num) le_rfl (by omega) hy
    exact ⟨polynomialIdentity_5 𝒢 (aevalEqEvalEval _) (by omega) (by omega) (by omega) le_rfl hx' hy2, algebraMapInProof_2 z hx'.1 hy.1⟩
  have honeImpl : ∀ i j, 𝒢.CoeffEvalCondition 2 L₁ (1 + 𝒜.t i j : V.K) := by
    intro i j
    have hS := Arithmetic.WittVectorMethod.NumberFieldSide.powLePowRightTotalDegreeNeg_2
    have h1 := (aevalEqEvalEval (g + 1)) (Fin 1) ![𝒜.t i j] (C 1 + X 0) hs1 (by omega) le_rfl
      (by rw [Fintype.card_fin]; exact Nat.one_le_two_pow) (fun l => by fin_cases l; exact hAddIdentity_153 i j)
      (sizeInProof_10 (by norm_num) _ ((hS (Fin 1) 2 1 1 _ _ le_rfl).2.2.1
        (mvPolynomialInProof_249 le_rfl 1 (by norm_num)) (mvPolynomialInProof_245 (by norm_num) 0)))
    simp only [map_add, map_one, aeval_X] at h1
    exact 𝒢.sizedInProof_2 (by norm_num) le_rfl (by omega) h1
  have hHstrictIdentity_2 := hstrictImpl k V q s 𝒜 aevalEqPolynomial hderImpl
  have hbc := hBC F 𝒢 (g + 1) (g + 1) (q + 1) s 𝒜.t (hR0Impl 1 (by norm_num)) (by omega)
    (fun i j => ⟨𝒜.ne_zero i j, hAddIdentity_153 i j⟩) hHstrictIdentity_2.1
  rw [hn.chartImpl] at hbc
  have hb1 : ∀ (w : Place F) (N : ℕ+), 1 ≤ w.bound N := fun w N => ((hPL F).2.1 w N 1).1
  have hbest : ∀ (w : Place F) j, w.norm (z.val (𝒜.t (c w) j)) ≤ w.bound N₁ := by
    intro w j
    obtain ⟨i, hi⟩ := hbc w
    have hi' : ∀ j, w.norm (P.value (𝒜.t i j)) ≤ w.bound N₁ := by
      intro j
      rw [← hzvImpl]
      exact hi j
    rw [hzvImpl]
    exact (hc w).2 i (hP i) _ (hb1 w _) hi' j
  have hAlgebraicIndependentIdentity_12 : AlgebraicIndependent ℚ fun l : Fin V.dim => σ l.succ / σ 0 :=
    hA.2.2.2.restrictScalars (algebraMap ℚ k).injective
  have coneInProof_47 := independentInProof_2 F 𝒢 (g + 1) (g + 1) (q + 1) s m 𝒜.t a σ (hR0Impl 3 (by norm_num)) (by omega) hA.1 (by omega)
    (fun i j => hAddIdentity_153 i j) (fun i => ⟨fNeZero ⟨P.pt, hP i⟩ (ha i).1, hreg _ (ha i).2⟩)
    (fun l => hreg _ (hσ l)) hA.2.1 hAlgebraicIndependentIdentity_12
    (fun i O hO l => (hHstrictIdentity_2.2 i ⟨P.pt, hP i⟩).2 A m (a i) (σ l) (ha i).1 (hA.2.2.1 l) O hO) c N₁ hbest
  have hcen := hCe V.K V.dim g 𝒜.τ (by omega) 𝒜.independent
  have hfsImpl : ∀ i f, AlgOfSize g 𝒜.τ f → (rangeDerivation (⇑aevalEqPolynomial) (𝒜.t i) f).Finite ∧
      (rangeDerivation (⇑aevalEqPolynomial) (𝒜.t i) f).ncard ≤ (g + 2) ^ (2 * g + 3) ∧
      ∀ u ∈ rangeDerivation (⇑aevalEqPolynomial) (𝒜.t i) f, 𝒢.CoeffEvalCondition 2 L₁ u := fun i f hf =>
    hL1Impl ▸ independentInProof_5 F 𝒢 (g + 1) 2 (g + 1) s (𝒜.t i) f (hR0Impl 4 le_rfl) (by omega) (hAddIdentity_153 i) (hreg f hf)
  let fs : Fin (q + 1) → V.K → Finset V.K := fun i f =>
    if hf : (rangeDerivation (⇑aevalEqPolynomial) (𝒜.t i) f).Finite then hf.toFinset else ∅
  let Φ : Finset V.K := Finset.univ.biUnion fun i =>
    (Finset.univ.image (𝒜.t i) ∪ Finset.univ.image fun j => 1 + 𝒜.t i j) ∪ hcen.1.toFinset.biUnion (fs i)
  have hByIdentity_538 : ∀ i f, AlgOfSize g 𝒜.τ f → ∀ u ∈ rangeDerivation (⇑aevalEqPolynomial) (𝒜.t i) f, u ∈ Φ := by
    intro i f hf u hu
    refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨f, hcen.1.mem_toFinset.2 hf, ?_⟩)⟩
    simp only [fs, (hfsImpl i f hf).1, ↓reduceDIte, Set.Finite.mem_toFinset]
    exact hu
  have hInrIff_2 : ∀ i j, 𝒜.t i j ∈ Φ := fun i j => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))⟩
  have hmem1Impl : ∀ i j, 1 + 𝒜.t i j ∈ Φ := fun i j => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
    Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun j => 1 + 𝒜.t i j) (Finset.mem_univ j)))⟩
  have hByIdentity_146 : ∀ u ∈ Φ, 𝒢.CoeffEvalCondition 2 L₁ u := by
    intro u hu
    obtain ⟨i, -, hu⟩ := Finset.mem_biUnion.1 hu
    rcases Finset.mem_union.1 hu with hu | hu
    · rcases Finset.mem_union.1 hu with hu | hu
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
        exact 𝒢.sizedInProof_2 (by norm_num) le_rfl (by omega) (hAddIdentity_153 i j)
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
        exact honeImpl i j
    · obtain ⟨f, hf, hu⟩ := Finset.mem_biUnion.1 hu
      have hf' : AlgOfSize g 𝒜.τ f := hcen.1.mem_toFinset.1 hf
      simp only [fs, (hfsImpl i f hf').1, ↓reduceDIte, Set.Finite.mem_toFinset] at hu
      exact (hfsImpl i f hf').2.2 u hu
  have hCardEqBy_67 : Φ.card ≤ 2 ^ β₀ := by
    refine le_trans ?_ (hn.count q s hqs)
    refine Finset.card_biUnion_le.trans ?_
    have nonnegativeLeMax : ∀ i ∈ (Finset.univ : Finset (Fin (q + 1))),
        ((Finset.univ.image (𝒜.t i) ∪ Finset.univ.image fun j => 1 + 𝒜.t i j) ∪
          hcen.1.toFinset.biUnion (fs i)).card ≤ s + s + size (dimInProof g 2) * (g + 2) ^ (2 * g + 3) := by
      intro i _
      refine (Finset.card_union_le _ _).trans
        (add_le_add ((Finset.card_union_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · exact Finset.card_image_le.trans (by simp)
      · exact Finset.card_image_le.trans (by simp)
      · refine Finset.card_biUnion_le.trans ?_
        refine (Finset.sum_le_card_nsmul _ _ ((g + 2) ^ (2 * g + 3)) fun f hf => ?_).trans ?_
        · have hf' : AlgOfSize g 𝒜.τ f := hcen.1.mem_toFinset.1 hf
          simp only [fs, (hfsImpl i f hf').1, ↓reduceDIte]
          rw [← Set.ncard_eq_toFinset_card _ (hfsImpl i f hf').1]
          exact (hfsImpl i f hf').2.1
        · rw [smul_eq_mul, ← Set.ncard_eq_toFinset_card _ hcen.1]
          exact Nat.mul_le_mul_right _ hcen.2
    refine (Finset.sum_le_card_nsmul _ _ _ nonnegativeLeMax).trans ?_
    rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rcases errInProof_15 F 𝒢 g (g + 1) L₁ β₀ Φ (show V.dim ≤ g by omega) hR1
      (by rw [hL1Impl]; exact hn.frame) hCardEqBy_67 hByIdentity_146 with hex | hgf
  · exact absurd hex hExceptionalIdentity_3
  rw [← hzvImpl]
  have hConstantCoeffEqZero : φ ≠ 0 := by
    rintro rfl
    exact hK.1 (zero_smul _ _)
  have hValueNonneg_22 : ∀ i, κ i ≠ 0 := fun i => fNeZero ⟨P.pt, hP i⟩ (hκ i).1
  have listHeightLog : ∀ w : T, h w ≠ 0 := fun w => fNeZero ⟨P.pt, hP _⟩ (hD w).2.1
  have hvne : ∀ f : V.K, AlgOfSize g 𝒜.τ f → f ≠ 0 → z.val f ≠ 0 := fun f hf rEqZero =>
    ((injectiveAlgebraMap_25 F 𝒢 (g + 1) 2 (g + 1)).2.2.2.2.1 f (hR0Impl 0 (by norm_num)) (hreg f hf)).1 rEqZero
  obtain ⟨hfin, hSupportIdentity⟩ := logElimEqPlace hPL (fun i => z.val (κ i)) (fun i => hvne _ (hκ i).2 (hValueNonneg_22 i))
    (z.val φ) (hvne _ hφ hConstantCoeffEqZero) c T (fun w => z.val (h w)) (fun w => hvne _ (hD w).2.2 (listHeightLog w))
  have hfam := fun (n' : ℕ) (hn' : n' ≤ (g + 2) ^ (2 * g + 3)) =>
    hn.family s V.dim n' (show s ≤ g by omega) (show V.dim ≤ g by omega) hn'
  have key := hgf (N₁ ^ (𝒢.s + 1) * logInProof N₁ (size (L₂ + dimInProof a₂ 5)))
    (logElim (fun i => z.val (κ i)) (z.val φ) c T fun w => z.val (h w))
    hfin (fun w => by
      obtain ⟨hq, hqv, -⟩ := hdivImpl (κ (c w)) φ (hreg _ (hκ _).2) (hreg _ hφ) hConstantCoeffEqZero
      by_cases hw : w ∈ T
      · obtain ⟨hb, hbv⟩ := hWithTopIdentity_3 _ (h ⟨w, hw⟩) hq (hreg _ (hD ⟨w, hw⟩).2.2)
        have hfr := ((hHstrictIdentity_2.2 (c w) ⟨P.pt, hP _⟩).1 K φ (κ (c w)) hK (hκ _).1).2 (D ⟨w, hw⟩) (h ⟨w, hw⟩)
          (hD ⟨w, hw⟩).1 (hD ⟨w, hw⟩).2.1
        have hF := hfsImpl (c w) (h ⟨w, hw⟩) (hD ⟨w, hw⟩).2.2
        have hfaImpl := (independentInProof_4 F 𝒢 a₂ L₂ s (𝒜.t (c w)) (κ (c w) / φ * h ⟨w, hw⟩ : V.K) w
          N₁ hR2Impl (fun j => 𝒢.sizedInProof_2 (by norm_num) le_rfl (by omega) (hAddIdentity_153 _ j))
          (𝒢.sizedInProof_2 (by norm_num) le_rfl (by omega) hb) (hbest w)).1 _ hF.1 (hfam _ hF.2.1).1
          (fun u hu => 𝒢.sizedInProof_2 (by norm_num) le_rfl (by omega) (hF.2.2 u hu)) hfr
        have htermImpl : logElim (fun i => z.val (κ i)) (z.val φ) c T (fun w => z.val (h w)) w =
            -Real.log (w.norm (z.val (κ (c w) / φ * h ⟨w, hw⟩))) - w.logNorm := by
          simp only [logElim, hw, ↓reduceDIte, ↓reduceIte, hbv, hqv]
        rw [htermImpl]
        exact arithmeticErrCondition (fun u hu => hByIdentity_538 _ _ (hD ⟨w, hw⟩).2.2 u hu) hfaImpl
      · have hfaImpl := (independentInProof_4 F 𝒢 a₂ L₂ s (𝒜.t (c w)) (κ (c w) / φ : V.K) w
          N₁ hR2Impl (fun j => 𝒢.sizedInProof_2 (by norm_num) le_rfl (by omega) (hAddIdentity_153 _ j))
          (𝒢.sizedInProof_2 (by norm_num) le_rfl (by omega) hq) (hbest w)).2 (hfam 0 (Nat.zero_le _)).2
          ((hHstrictIdentity_2.2 (c w) ⟨P.pt, hP _⟩).1 K φ (κ (c w)) hK (hκ _).1).1
        have htermImpl : logElim (fun i => z.val (κ i)) (z.val φ) c T (fun w => z.val (h w)) w =
            -Real.log (w.norm (z.val (κ (c w) / φ))) := by
          simp only [logElim, hw, ↓reduceDIte, ↓reduceIte, hqv, mul_one, sub_zero]
        rw [htermImpl]
        refine arithmeticErrCondition (fun u hu => ?_) hfaImpl
        rcases hu with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · exact hInrIff_2 _ j
        · exact hmem1Impl _ j)
  have hH0 : 0 ≤ ∑ i, logHeight₁ (z.val (𝒢.T i)) := Finset.sum_nonneg fun i _ => zero_le_logHeight₁ _
  have hC := hn.logBound_7 𝒢.s (show V.dim ≤ g by omega)
  have hS := sizePos (g + 1 + dimInProof (g + 1) 3)
  have hSB := hn.slope
  generalize size (g + 1 + dimInProof (g + 1) 3) = S at coneInProof_47 hS hSB
  generalize logInProof N₁ (size (g + 1 + dimInProof (g + 1) 5)) = N₃ at coneInProof_47 hC
  generalize N₁ ^ (𝒢.s + 1) * logInProof N₁ (size (L₂ + dimInProof a₂ 5)) = N₂ at key hC
  have hcomapImpl : 0 ≤ 1 + 2 * Real.log ((N₃ : ℕ) : ℝ) := by positivity
  rw [Nat.cast_mul]
  exact sqrtBound_3 hSupportIdentity key coneInProof_47 hH0 (by exact_mod_cast hS) (by exact_mod_cast hSB) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hC hcomapImpl

end Arithmetic.V.SharpForm.ErrCondition_2
