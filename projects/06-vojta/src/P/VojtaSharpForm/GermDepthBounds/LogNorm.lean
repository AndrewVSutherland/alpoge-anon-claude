import P.VojtaSharpForm.GermDepthBounds.MaxLeAdd
import P.VojtaSharpForm.GermDepthBounds.NumberFieldLogHeightCondition

noncomputable section
namespace Arithmetic.ErrSizeTheory
open NumberField Module Height MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SharpForm Arithmetic.CompleteVarieties Variety
open Arithmetic.WittVectorMethod.NumberFieldSide (MatrixDerivationCondition)
open Arithmetic.V.SharpForm.ErrCondition_2 (germInProof_6)

namespace TowerSizeCondition_2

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


variable {F : Type} [Field F] [NumberField F]

open Classical in
def logNormInProof_3 {ι : Type} (κ : ι → F) (φ : F) (b : Place F → ι) (T : Finset (Place F)) (x : T → ℝ) (w : Place F) : ℝ :=
  -Real.log (w.norm (κ (b w) / φ)) + if hw : w ∈ T then x ⟨w, hw⟩ else 0

private theorem logNormEqPlace (hPL : NumberFieldPlaceCondition) {ι : Type} [Finite ι] (κ : ι → F) (hκ : ∀ i, κ i ≠ 0) (φ : F)
    (hφ : φ ≠ 0) (b : Place F → ι) (T : Finset (Place F)) (x : T → ℝ) :
    (logNormInProof_3 κ φ b T x).support.Finite ∧ ∑ᶠ w, logNormInProof_3 κ φ b T x w =
      (∑ᶠ w : Place F, -Real.log (w.norm (κ (b w)))) + ∑ w : T, x w := by
  classical
  obtain ⟨hm, -, hp, -, -⟩ := hPL F
  have hpos : ∀ (w : Place F) (y : F), y ≠ 0 → 0 < w.norm y := fun w y hy =>
    lt_of_le_of_ne (hm w y y).2.2.1 (Ne.symm fun h0 => hy ((hm w y y).2.2.2.1.mp h0))
  set A : Place F → ℝ := fun w => -Real.log (w.norm (κ (b w))) with hA
  set B : Place F → ℝ := fun w => Real.log (w.norm φ) with hB
  set X : Place F → ℝ := fun w => if hw : w ∈ T then x ⟨w, hw⟩ else 0 with hX
  have hptImpl : ∀ w, logNormInProof_3 κ φ b T x w = A w + B w + X w := by
    intro w
    have hk := hpos w _ (hκ (b w))
    have hf := hpos w _ hφ
    have hdivImpl : w.norm (κ (b w) / φ) = w.norm (κ (b w)) * (w.norm φ)⁻¹ := by
      rw [div_eq_mul_inv, (hm w _ _).1, (hm w φ φ).2.1]
    have hl : -Real.log (w.norm (κ (b w) / φ)) = A w + B w := by
      rw [hdivImpl, Real.log_mul hk.ne' (inv_pos.mpr hf).ne', Real.log_inv]
      simp only [hA, hB]
      ring
    by_cases hw : w ∈ T
    · simp only [logNormInProof_3, hl, hX, hw, ↓reduceDIte]
    · simp only [logNormInProof_3, hl, hX, hw, ↓reduceDIte]
  have hReduceDIteIdentity_2 : ∀ w, w ∉ T → X w = 0 := fun w hw => by simp only [hX, hw, ↓reduceDIte]
  have argInProof_12 : A.support.Finite := by
    refine (Set.finite_iUnion fun i => (hp (κ i) (hκ i)).1).subset fun w hw => ?_
    refine Set.mem_iUnion.mpr ⟨b w, fun h1 => hw ?_⟩
    simp only [hA, h1, Real.log_one, neg_zero]
  have hBf : B.support.Finite :=
    (hp φ hφ).1.subset fun w hw h1 => hw (by simp only [hB, h1, Real.log_one])
  have hFDivisibility : X.support.Finite := T.finite_toSet.subset fun w hw => by
    by_contra hT
    exact hw (hReduceDIteIdentity_2 w (Finset.mem_coe.not.mp hT))
  have hAB : (Function.support fun w => A w + B w).Finite :=
    (argInProof_12.union hBf).subset (Function.support_add _ _)
  have heq : logNormInProof_3 κ φ b T x = fun w => A w + B w + X w := funext hptImpl
  refine ⟨heq ▸ (hAB.union hFDivisibility).subset (Function.support_add _ _), ?_⟩
  have hsB : ∑ᶠ w, B w = 0 := (hp φ hφ).2
  have hXs : ∑ᶠ w, X w = ∑ w : T, x w := by
    rw [finsum_eq_sum_of_support_subset X (s := T) fun w hw => by
      by_contra hT
      exact hw (hReduceDIteIdentity_2 w (Finset.mem_coe.not.mp hT)), ← Finset.sum_coe_sort T X]
    exact Finset.sum_congr rfl fun w _ => by simp only [hX, w.2, ↓reduceDIte]
  rw [heq, finsum_add_distrib hAB hFDivisibility, finsum_add_distrib argInProof_12 hBf, hsB, hXs, add_zero]

private theorem logMulZeroLtOne (hPL : NumberFieldPlaceCondition) {𝒢 : Germ F} {Φ : Set 𝒢.K} {N M : ℕ+} (hNM : N ∣ M)
    {w : Place F} {ℓ : ℝ} (hΦ : 𝒢.LogNormCondition Φ N w ℓ) : 𝒢.LogNormCondition Φ M w ℓ := by
  obtain ⟨k, rfl⟩ := hNM
  obtain ⟨u, hu, hJImpl, hle⟩ := hΦ
  refine ⟨u, hu, hJImpl, hle.trans ?_⟩
  have h := (hPL F).2.1 w N k
  have hk := ((hPL F).2.1 w k 1).1
  rw [h.2.1, Real.log_mul (zero_lt_one.trans_le h.1).ne' (zero_lt_one.trans_le hk).ne']
  have := Real.log_nonneg hk
  linarith

end TowerSizeCondition_2

open TowerSizeCondition_2 in
theorem hstrictErr : TowerSizeCondition_2 := by
  intro hPL hbal injectiveAlgebraMap_25 hLP hstrictImpl hSR hCe hBC independentInProof_4 independentInProof_2 hCF hPG e err errInProof_15
  intro g n k _ _ V q s 𝒜 K A φ κ a m σ h𝒜 hK hφ hκ hA hm hσ ha F _ _ _ P hP
  classical
  beta_reduce
  have hCF := hCF g
  obtain ⟨hDimBound_2, hHdt, hUnivIdentity_22, hlev⟩ := dimBound_14 g
  have hSizeEqHm : ∀ m' ≤ g, (size (existsLogCard g) + 2) ^ (m' + 3) ≤ sizeDim_2 g := fun m' hm' => sizeLeSizeDepth hm'
  have hframe := cardExpBound g n
  have htsInProof_3 := sizeDimBound g n
  have hDotProductIdentity : ∀ s' x, s' ≤ g → x ≤ 2 ^ sizeDim_2 g → s' + x ≤ uNeFinrank g := fun _ _ h1 h2 => addBound_277 h1 h2
  have hPowEqPowBound_55 : ∀ s' m', s' ≤ g → m' ≤ g → s' + s' ^ m' ≤ uNeFinrank g := fun _ _ h1 h2 => powBoundInProof_816 h1 h2
  have equationInProof := maxLeAdd g n
  have hgSImpl := gLeSize g
  have hN : logInProof 1 (size (g + 1 + dimInProof (g + 1) 5)) = logSize_2 g := rfl
  unfold logLogSize
  generalize existsLogCard g = L₁ at hCF hHdt hlev hSizeEqHm hframe hgSImpl
  generalize sizeDim_2 g = β₁ at hSizeEqHm htsInProof_3 hDotProductIdentity
  generalize sizeDimLog g n = β₀ at hframe htsInProof_3 equationInProof ⊢
  generalize uNeFinrank g = a₂ at hDimBound_2 hHdt hUnivIdentity_22 hDotProductIdentity hPowEqPowBound_55 ⊢
  generalize logSize_2 g = N₁ at hN ⊢
  by_cases hx : Exceptional (e g β₀ (finrank ℚ F) + size (a₂ + dimInProof a₂ 3)) (P.value ∘ 𝒜.τ)
  · exact Or.inl hx
  right
  intro b T Y W c h j hb hD
  have hqs : q + s ≤ g := h𝒜.1
  have hdim : V.dim ≤ s := by
    simpa using Fintype.card_le_of_injective _ 𝒜.independent.injective.of_comp
  have hDimEqDimBound_3 : dimInProof a₂ 0 ≤ dimInProof a₂ 3 := dimBound_2 _ (by norm_num)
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
  have hExceptionalIdentity_2 : ¬ Exceptional (size (a₂ + dimInProof a₂ 3)) (z.val ∘ 𝒢.T) := fun h' =>
    hx (exceptionalInProof (by omega) (hvalImpl ▸ h'))
  have hExceptionalIdentity_3 : ¬ Exceptional (e g β₀ (finrank ℚ F)) (z.val ∘ 𝒢.T) := fun h' =>
    hx (exceptionalInProof (by omega) (hvalImpl ▸ h'))
  have pNat_3 : ∀ a' L k', V.dim ≤ a' → a' ≤ L → L + dimInProof a' k' ≤ a₂ + dimInProof a₂ 3 →
      𝒢.IntermediateFieldValMaskMaskData a' 2 L k' := by
    intro a' L k' h1 h2 h3
    exact ⟨h1, h2, le_rfl, fun H hH hs h0 => hExceptionalIdentity_2 ⟨H, hH,
      ⟨(boundedDegree_22 hs).1.trans (sizeBound_2 h3), (boundedDegree_22 hs).2.trans
        (Nat.pow_le_pow_right two_pos (sizeBound_2 h3))⟩, h0⟩⟩
  have hR0Impl : ∀ k', k' ≤ 4 → 𝒢.IntermediateFieldValMaskMaskData (g + 1) 2 (g + 1) k' := fun k' hk' =>
    pNat_3 _ _ _ (by omega) le_rfl (by have := dimBound_2 (g + 1) hk'; omega)
  have lastInProof_6 : 𝒢.IntermediateFieldValMaskMaskData (g + 1) 2 L₁ 3 := pNat_3 _ _ _ (by omega) (by omega) (by omega)
  have hLeRflIdentity_53 : 𝒢.IntermediateFieldValMaskMaskData a₂ 2 a₂ 3 := pNat_3 _ _ _ (by omega) le_rfl le_rfl
  have hSqrtCard_2 : 𝒢.IntermediateFieldValMaskMaskData a₂ 2 a₂ 0 := pNat_3 _ _ _ (by omega) le_rfl (by omega)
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
  have honeImpl : ∀ i j, 𝒢.CoeffEvalCondition 2 (g + 1 + dimInProof (g + 1) 1) (1 + 𝒜.t i j : V.K) := by
    intro i j
    have hS := Arithmetic.WittVectorMethod.NumberFieldSide.powLePowRightTotalDegreeNeg_2
    have h1 := (aevalEqEvalEval (g + 1)) (Fin 1) ![𝒜.t i j] (C 1 + X 0) hs1 (by omega) le_rfl
      (by rw [Fintype.card_fin]; exact Nat.one_le_two_pow) (fun l => by fin_cases l; exact hAddIdentity_153 i j)
      (sizeInProof_10 (by norm_num) _ ((hS (Fin 1) 2 1 1 _ _ le_rfl).2.2.1
        (mvPolynomialInProof_249 le_rfl 1 (by norm_num)) (mvPolynomialInProof_245 (by norm_num) 0)))
    simp only [map_add, map_one, aeval_X] at h1
    exact h1
  set Φ : Set V.K := {f | AlgOfSize (size L₁) 𝒜.τ f} with hΦ
  have hcen := hCe V.K (Fin V.dim) (size L₁) 𝒜.τ 𝒜.independent
  have hcard : Φ.ncard ≤ 2 ^ β₁ := hcen.2.trans (Nat.pow_le_pow_right two_pos
    (by rw [Fintype.card_fin]; exact hSizeEqHm V.dim (by omega)))
  have hAlgOfSizeIff : ∀ f, AlgOfSize g 𝒜.τ f → f ∈ Φ := fun f hf => exceptionalInProof hgSImpl hf
  have hone' : ∀ i j, 1 + 𝒜.t i j ∈ Φ := fun i j => by
    obtain ⟨-, H, hH, hs, h0⟩ := honeImpl i j
    exact exceptionalInProof (sizeBound_2 hlev) ⟨H, hH, boundedDegree_22 hs, h0⟩
  have hByIdentity_146 : ∀ u ∈ Φ, 𝒢.CoeffEvalCondition 2 L₁ u := fun u hu => by
    have hu' : AlgOfSize (size L₁) 𝒜.τ u := hu
    obtain ⟨H, hH, hb, h0⟩ := hu'
    exact hSR F (Fin s) 𝒢 (g + 1) 2 L₁ (𝒜.t 0) lastInProof_6
      (fun l => 𝒢.sizedInProof_2 (by norm_num) le_rfl (by omega) (hAddIdentity_153 0 l)) 𝒜.generates u
      ⟨H, hH, totalDegreeEqDerivation le_rfl hb, h0⟩
  rcases errInProof_15 F 𝒢 g (g + 1) L₁ β₀ hcen.1.toFinset (show V.dim ≤ g by omega) lastInProof_6 hframe
      ((Set.ncard_eq_toFinset_card Φ hcen.1).symm.le.trans
        (hcard.trans (Nat.pow_le_pow_right two_pos htsInProof_3)))
      (fun u hu => hByIdentity_146 u (hcen.1.mem_toFinset.1 hu)) with hex | hgf
  · exact absurd hex hExceptionalIdentity_3
  have hHstrictIdentity_2 := hstrictImpl k V q s 𝒜 aevalEqPolynomial hderImpl
  have hbc := hBC F 𝒢 (g + 1) (g + 1) (q + 1) s 𝒜.t (hR0Impl 1 (by norm_num)) (by omega)
    (fun i j => ⟨𝒜.ne_zero i j, hAddIdentity_153 i j⟩) hHstrictIdentity_2.1
  rw [hN] at hbc
  have hb1 : ∀ (w : Place F) (N : ℕ+), 1 ≤ w.bound N := fun w N => ((hPL F).2.1 w N 1).1
  have hbest : ∀ (w : Place F) j, w.norm (z.val (𝒜.t (b w) j)) ≤ w.bound N₁ := by
    intro w j
    obtain ⟨i, hi⟩ := hbc w
    have hi' : ∀ j, w.norm (P.value (𝒜.t i j)) ≤ w.bound N₁ := by
      intro j
      rw [← hzvImpl]
      exact hi j
    rw [hzvImpl]
    exact (hb w).2 i (hP i) _ (hb1 w _) hi' j
  have hAlgebraicIndependentIdentity_12 : AlgebraicIndependent ℚ fun l : Fin V.dim => σ l.succ / σ 0 :=
    hA.2.2.2.restrictScalars (algebraMap ℚ k).injective
  have coneInProof_47 := independentInProof_2 F 𝒢 (g + 1) (g + 1) (q + 1) s m 𝒜.t a σ (hR0Impl 3 (by norm_num)) (by omega) hA.1 (by omega)
    (fun i j => hAddIdentity_153 i j) (fun i => ⟨fNeZero ⟨P.pt, hP i⟩ (ha i).1, hreg _ (ha i).2⟩)
    (fun l => hreg _ (hσ l)) hA.2.1 hAlgebraicIndependentIdentity_12
    (fun i O hO l => (hHstrictIdentity_2.2 i ⟨P.pt, hP i⟩).2 A m (a i) (σ l) (ha i).1 (hA.2.2.1 l) O hO) b N₁
    hbest
  rw [← hzvImpl]
  have hConstantCoeffEqZero : φ ≠ 0 := by
    rintro rfl
    exact hK.1 (zero_smul _ _)
  have hValueNonneg_22 : ∀ i, κ i ≠ 0 := fun i => fNeZero ⟨P.pt, hP i⟩ (hκ i).1
  have hvne : ∀ f : V.K, AlgOfSize g 𝒜.τ f → f ≠ 0 → z.val f ≠ 0 := fun f hf rEqZero =>
    ((injectiveAlgebraMap_25 F 𝒢 (g + 1) 2 (g + 1)).2.2.2.2.1 f (hR0Impl 0 (by norm_num)) (hreg f hf)).1 rEqZero
  set x : T → ℝ := fun w => -(c w : ℝ) * Real.log (⨆ i, w.1.norm (z.val (h w i))) +
    Real.log (⨆ i, w.1.norm (z.val (j w i))) - w.1.logNorm with hxdef
  obtain ⟨hfin, hSupportIdentity⟩ := logNormEqPlace hPL (fun i => z.val (κ i)) (fun i => hvne _ (hκ i).2 (hValueNonneg_22 i))
    (z.val φ) (hvne _ hφ hConstantCoeffEqZero) b T x
  have key := hgf (logInProof N₁ (size (a₂ + dimInProof a₂ 4)) *
      (N₁ ^ (g + 1) * logInProof N₁ (size (a₂ + dimInProof a₂ 5))))
    (logNormInProof_3 (fun i => z.val (κ i)) (z.val φ) b T x) hfin (fun w => by
      refine arithmeticErrCondition (Φ := Φ) (fun u hu => hcen.1.mem_toFinset.2 hu) ?_
      obtain ⟨hq, hqv, -⟩ := hdivImpl (κ (b w)) φ (hreg _ (hκ _).2) (hreg _ hφ) hConstantCoeffEqZero
      by_cases hw : w ∈ T
      · have hDw := hD ⟨w, hw⟩
        have hpf := hCF k V q s 𝒜 aevalEqPolynomial K φ (κ (b w)) (b w) (Y ⟨w, hw⟩) (W ⟨w, hw⟩) (c ⟨w, hw⟩) (h ⟨w, hw⟩)
          (j ⟨w, hw⟩) h𝒜 ⟨P.pt, hP _⟩ hderImpl hK hφ (hκ _) hDw.1 hDw.2.1 hDw.2.2.1 hDw.2.2.2.1 hDw.2.2.2.2
        have hfaImpl := hPG F 𝒢 a₂ a₂ s g Φ (𝒜.t (b w)) φ (κ (b w)) (c ⟨w, hw⟩) (h ⟨w, hw⟩)
          (j ⟨w, hw⟩) w N₁ hSqrtCard_2 hcen.1 (hDotProductIdentity _ _ (show s ≤ g by omega) hcard)
          (fun u hu => 𝒢.sizedInProof_2 (by norm_num) le_rfl (by omega) (hByIdentity_146 u hu))
          (fun i => hAlgOfSizeIff _ (h𝒜.2 _ i)) (hAlgOfSizeIff _ hφ) (hAlgOfSizeIff _ (hκ _).2)
          (fun i => ⟨hAlgOfSizeIff _ (hDw.2.2.2.2 i).1, hAlgOfSizeIff _ (hDw.2.2.2.2 i).2⟩) hpf (hbest w)
        have htermImpl : logNormInProof_3 (fun i => z.val (κ i)) (z.val φ) b T x w =
            -Real.log (w.norm (z.val (κ (b w)) / z.val φ)) +
              (-(c ⟨w, hw⟩ : ℝ) * Real.log (⨆ i, w.norm (z.val (h ⟨w, hw⟩ i))) +
                Real.log (⨆ i, w.norm (z.val (j ⟨w, hw⟩ i))) - w.logNorm) := by
          simp only [logNormInProof_3, hw, ↓reduceDIte, hxdef]
        rw [htermImpl]
        exact logMulZeroLtOne hPL (dvd_mul_right _ _) hfaImpl
      · have hfaImpl := (independentInProof_4 F 𝒢 a₂ a₂ s (𝒜.t (b w)) (κ (b w) / φ : V.K) w N₁ hLeRflIdentity_53
          (fun j => 𝒢.sizedInProof_2 (by norm_num) le_rfl (by omega) (hAddIdentity_153 _ j))
          (𝒢.sizedInProof_2 (by norm_num) le_rfl (by omega) hq) (hbest w)).2
          (hPowEqPowBound_55 s 𝒢.s (show s ≤ g by omega) (show V.dim ≤ g by omega))
          ((hHstrictIdentity_2.2 (b w) ⟨P.pt, hP _⟩).1 K φ (κ (b w)) hK (hκ _).1).1
        have htermImpl : logNormInProof_3 (fun i => z.val (κ i)) (z.val φ) b T x w =
            -Real.log (w.norm (z.val (κ (b w) / φ))) := by
          simp only [logNormInProof_3, hw, ↓reduceDIte, hqv, add_zero]
        rw [htermImpl]
        refine logMulZeroLtOne hPL ?_ (arithmeticErrCondition (fun u hu => ?_) hfaImpl)
        · exact Dvd.dvd.mul_left (mul_dvd_mul (pow_dvd_pow _ (show V.dim + 1 ≤ g + 1 by omega)) dvd_rfl) _
        · rcases hu with ⟨i, rfl⟩ | ⟨i, rfl⟩
          · exact hAlgOfSizeIff _ (h𝒜.2 _ i)
          · exact hone' _ i)
  have hH0 : 0 ≤ ∑ i, logHeight₁ (z.val (𝒢.T i)) := Finset.sum_nonneg fun i _ => zero_le_logHeight₁ _
  have hS := sizePos (g + 1 + dimInProof (g + 1) 3)
  have hSB := equationInProof
  generalize size (g + 1 + dimInProof (g + 1) 3) = S at coneInProof_47 hS hSB
  generalize logInProof N₁ (size (g + 1 + dimInProof (g + 1) 5)) = N₃ at coneInProof_47 ⊢
  generalize logInProof N₁ (size (a₂ + dimInProof a₂ 4)) *
      (N₁ ^ (g + 1) * logInProof N₁ (size (a₂ + dimInProof a₂ 5))) = N₂ at key ⊢
  have hcomapImpl : 0 ≤ 1 + 2 * Real.log ((N₃ : ℕ) : ℝ) :=
    add_nonneg zero_le_one (mul_nonneg zero_le_two (Real.log_natCast_nonneg _))
  have hC : 2 * Real.log ((N₂ : ℕ) : ℝ) + (1 + 2 * Real.log ((N₃ : ℕ) : ℝ)) ≤
      1 + 2 * Real.log (((N₂ * N₃ : ℕ+) : ℕ) : ℝ) := by
    rw [PNat.mul_coe, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 N₂.ne_zero) (Nat.cast_ne_zero.2 N₃.ne_zero)]
    exact le_of_eq (by ring)
  exact sqrtBound_3 hSupportIdentity key coneInProof_47 hH0 (by exact_mod_cast hS) (by exact_mod_cast hSB) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hC hcomapImpl

end Arithmetic.ErrSizeTheory
