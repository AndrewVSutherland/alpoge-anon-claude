module
public import P.DiophantineApplications.LocalHeightEstimates.ArithmeticFrameCondition
public import P.DiophantineApplications.LocalHeightEstimates.LiftConditionCondition
import P.DiophantineApplications.LocalHeightEstimates.ValuationIdentityEqEqn

@[expose] public section

noncomputable section
namespace Corollaries.Curves.EncardOneLeTwoPowTheory
open NumberField Module Polynomial IntermediateField Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement Corollaries.ModelValuationSubringFieldAdjoinData Corollaries.Curves Finset

def hcoverInProof (I : ℕ) : ℕ := (I + 10) ^ 10

theorem mvPolynomialMemBoundedDegree (hB : MvPolynomialBoundedDegreeCondition) {σ τ : Type} :
    (∀ {g g' : ℕ} {p : MvPolynomial σ ℤ}, g ≤ g' → Bounded g p → Bounded g' p) ∧
    (∀ {g : ℕ}, Bounded g (0 : MvPolynomial σ ℤ)) ∧ (∀ i : σ, Bounded 1 (MvPolynomial.X i : MvPolynomial σ ℤ)) ∧
    (∀ {g : ℕ}, 1 ≤ g → Bounded g (1 : MvPolynomial σ ℤ)) ∧
    (∀ {g : ℕ} {p : MvPolynomial σ ℤ}, Bounded g p → Bounded g (-p)) ∧
    (∀ {g : ℕ} {p q : MvPolynomial σ ℤ}, Bounded g p → Bounded g q → Bounded (g + 1) (p + q)) ∧
    (∀ {g g' : ℕ} {p q : MvPolynomial σ ℤ}, Bounded g p → Bounded g' q → Bounded (g + g') (p * q)) ∧
    (∀ {g : ℕ} {p : MvPolynomial σ ℤ}, Bounded g p → ∀ f : σ → τ, Bounded g (MvPolynomial.rename f p)) := by
  refine ⟨fun hg h => (hB σ τ _ _ _ 0).1 hg h, (hB σ τ _ 0 0 0).2.1, (hB σ τ 0 0 0 0).2.2.1,
    fun hg => ?_, fun h => (hB σ τ _ 0 _ 0).2.2.2.2.1 h, fun hp hq => (hB σ τ _ 0 _ _).2.2.2.2.2.1 hp hq,
    fun hp hq => (hB σ τ _ _ _ _).2.2.2.2.2.2.1 hp hq, fun h f => (hB σ τ _ 0 _ 0).2.2.2.2.2.2.2.2.2.1 h f⟩
  rw [← MvPolynomial.C_1]
  exact (hB σ τ _ 0 0 0).2.2.2.1 1 (Nat.one_le_two_pow.trans (Nat.pow_le_pow_right (by norm_num) (Nat.zero_le _)))

theorem quotOfSize_26 {τ L : Type} [CommRing L] {g : ℕ} (w : τ → L) {u : L}
    (a b : MvPolynomial τ ℤ) (ha : Bounded g a) (hb : Bounded g b) (hb0Impl : MvPolynomial.aeval w b ≠ 0)
    (hab : MvPolynomial.aeval w b * u = MvPolynomial.aeval w a) : QuotOfSize g w u :=
  ⟨a, b, ha, hb, hb0Impl, hab⟩

theorem quotOfSize_11 (hB : MvPolynomialBoundedDegreeCondition) {τ τ' L : Type} [CommRing L] {g : ℕ} (w : τ → L)
    (w' : τ' → L) (f : τ' → τ) (hf : ∀ p, w' p = w (f p)) {u : L} (h : QuotOfSize g w' u) : QuotOfSize g w u := by
  obtain ⟨a, b, ha, hb, hb0Impl, hab⟩ := h
  have hw : w ∘ f = w' := funext fun p => (hf p).symm
  refine ⟨MvPolynomial.rename f a, MvPolynomial.rename f b, (mvPolynomialMemBoundedDegree hB (τ := τ)).2.2.2.2.2.2.2 ha f,
    (mvPolynomialMemBoundedDegree hB (τ := τ)).2.2.2.2.2.2.2 hb f, ?_, ?_⟩
  · rwa [MvPolynomial.aeval_rename, hw]
  · rwa [MvPolynomial.aeval_rename, MvPolynomial.aeval_rename, hw]

theorem quotOfSize (hB : MvPolynomialBoundedDegreeCondition) {τ L : Type} [CommRing L] {g g' : ℕ} (hg : g ≤ g') (w : τ → L)
    {u : L} (h : QuotOfSize g w u) : QuotOfSize g' w u := by
  obtain ⟨a, b, ha, hb, hb0Impl, hab⟩ := h
  exact ⟨a, b, (mvPolynomialMemBoundedDegree hB (τ := τ)).1 hg ha, (mvPolynomialMemBoundedDegree hB (τ := τ)).1 hg hb, hb0Impl, hab⟩

theorem quotOfSize_16 (hB : MvPolynomialBoundedDegreeCondition) {τ L : Type} [CommRing L] [Nontrivial L] (w : τ → L)
    (p p' : τ) : QuotOfSize 2 w (w p) ∧ QuotOfSize 2 w (w p - w p') ∧ QuotOfSize 2 w 1 := by
  obtain ⟨hmono, -, hX, h1, hneg, haddImpl, -, -⟩ := mvPolynomialMemBoundedDegree hB (σ := τ) (τ := τ)
  have h12 : Bounded 2 (1 : MvPolynomial τ ℤ) := h1 (by norm_num)
  have hb0Impl : MvPolynomial.aeval w (1 : MvPolynomial τ ℤ) ≠ 0 := by simp
  refine ⟨⟨MvPolynomial.X p, 1, hmono (by norm_num) (hX p), h12, hb0Impl, by simp⟩,
    ⟨MvPolynomial.X p + -MvPolynomial.X p', 1, haddImpl (hX p) (hneg (hX p')), h12, hb0Impl, ?_⟩,
    ⟨1, 1, h12, h12, hb0Impl, by simp⟩⟩
  simp [sub_eq_add_neg]

theorem quotOfSizeNotMemInsert (hB : MvPolynomialBoundedDegreeCondition) {k K : Type} [Field k] [Field K] [Algebra k K]
    {𝓑 : MatrixIsSymmHermiteHermiteData k K} {M : Type} [DecidableEq M] (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ M)) (j : 𝓑.CardCarrier ↪ M) (o : M)
    (a₀ a₁ : 𝓑.CardCarrier) {n : ℕ} (Φ : Fin n → K) (detIdentity_29 cardCarrierDetIdentity : 𝓑.CardCarrier → Fin n) (hs : ∀ b, Φ (detIdentity_29 b) = 𝓑.s b)
    (hd : ∀ b, Φ (cardCarrierDetIdentity b) = 𝓑.D (𝓑.s b)) (ho : o ∉ Set.range j)
    (hdetImpl : (Matrix.of fun b c => inlIdentity P (.inr (j c)) b).det ≠ 0)
    (hRangeNotMem : ∀ a, ∀ i ∉ Set.range j, subalgebraOpensDualNumber P j a i ≠ 0) :
    QuotOfSize (hcoverInProof (Fintype.card 𝓑.CardCarrier)) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2))
        (Matrix.of fun b c => inlIdentity P (.inr (j c)) b).det ∧
      (∀ a, ∀ i ∉ Set.range j, QuotOfSize (hcoverInProof (Fintype.card 𝓑.CardCarrier))
        (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2)) (subalgebraOpensDualNumber P j a i)) ∧
      ∀ i ∉ insert o (Set.range j),
        QuotOfSize (hcoverInProof (Fintype.card 𝓑.CardCarrier)) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2))
          (matrixIdentity_3 P j o a₀ a₁ i) ∧
        QuotOfSize (hcoverInProof (Fintype.card 𝓑.CardCarrier)) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2))
          (P.pd (.inr i) (matrixIdentity_3 P j o a₀ a₁ i)) ∧
        QuotOfSize (hcoverInProof (Fintype.card 𝓑.CardCarrier)) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2))
          (valuationIdentity_5 P j o a₀ a₁ i) := by
  classical
  set w : M × Fin n → P.L := fun p => P.x (.inr p.1) (Φ p.2) with hw
  obtain ⟨hmono, hzeroImpl, hX, h1, hneg, haddImpl, hmul, -⟩ := mvPolynomialMemBoundedDegree hB (σ := M × Fin n) (τ := M × Fin n)
  set I := Fintype.card 𝓑.CardCarrier with hI
  let MX : Matrix 𝓑.CardCarrier 𝓑.CardCarrier (MvPolynomial (M × Fin n) ℤ) :=
    Matrix.of fun b c => MvPolynomial.X (j c, detIdentity_29 b)
  set SubgroupEquivSubmoduleCondition : Matrix 𝓑.CardCarrier 𝓑.CardCarrier P.L := Matrix.of fun b c => inlIdentity P (.inr (j c)) b with hZInProof
  let f : MvPolynomial (M × Fin n) ℤ →+* P.L := (MvPolynomial.aeval w).toRingHom
  have hfe : ∀ q, MvPolynomial.aeval w q = f q := fun q => rfl
  have hfX : ∀ p, f (MvPolynomial.X p) = w p := fun p => by simp [f]
  have hf : f.mapMatrix MX = SubgroupEquivSubmoduleCondition := by
    ext b c
    simp [MX, SubgroupEquivSubmoduleCondition, hfX, hw, hs, inlIdentity]
  have hDetIdentity_16 : f MX.det = SubgroupEquivSubmoduleCondition.det := by rw [RingHom.map_det, hf]
  have hAdjugateIdentity_2 : ∀ a b, f (MX.adjugate a b) = SubgroupEquivSubmoduleCondition.adjugate a b := fun a b => by
    rw [← hf, ← RingHom.map_adjugate]
    rfl
  set D := SubgroupEquivSubmoduleCondition.det with hD
  have hValuationEqOne : IsUnit D := isUnit_iff_ne_zero.2 hdetImpl
  have hdc : ∀ a b, D * matrixInlIdentity P j a b = SubgroupEquivSubmoduleCondition.adjugate a b := by
    intro a b
    change D * SubgroupEquivSubmoduleCondition⁻¹ a b = _
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, Ring.mul_inverse_cancel _ hValuationEqOne, one_mul]
  let num : 𝓑.CardCarrier → M → MvPolynomial (M × Fin n) ℤ :=
    fun a i => ∑ b, MX.adjugate a b * MvPolynomial.X (i, detIdentity_29 b)
  let cardCarrierMvPolynomial : 𝓑.CardCarrier → M → MvPolynomial (M × Fin n) ℤ :=
    fun a i => ∑ b, MX.adjugate a b * MvPolynomial.X (i, cardCarrierDetIdentity b)
  have hnum : ∀ a i, f (num a i) = D * subalgebraOpensDualNumber P j a i := by
    intro a i
    simp only [num, map_sum, map_mul, hAdjugateIdentity_2, hfX, subalgebraOpensDualNumber, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← mul_assoc, hdc]
    simp [hw, hs, inlIdentity]
  have hRangeEqInr : ∀ a, ∀ i ∉ Set.range j, f (cardCarrierMvPolynomial a i) = D * P.pd (.inr i) (subalgebraOpensDualNumber P j a i) := by
    intro a i hi
    rw [Arithmetic.CurveFunctionFields.CoeffWeightedHomogeneousComponent.NonsingInvApplyNotIsUnitLeibnizDivTheory.inrIdentity_8 P j hi]
    simp only [cardCarrierMvPolynomial, map_sum, map_mul, hAdjugateIdentity_2, hfX, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← mul_assoc, hdc]
    simp [hw, hd]
  set A := I * (1 + I) with hA
  have hentry : ∀ b c, Bounded 1 (MX b c) := fun b c => hX _
  have hGenEqHcard : Bounded A MX.det := by
    have := (hB (M × Fin n) 𝓑.CardCarrier 1 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 MX hentry
    simpa [hA, hI, add_comm] using this
  have hGenEqBy_2 : ∀ a b, Bounded A (MX.adjugate a b) := by
    intro a b
    rw [Matrix.adjugate_apply]
    have hNormLeX : ∀ r c, Bounded 1 ((MX.updateRow b (Pi.single a 1)) r c) := by
      intro r c
      rw [Matrix.updateRow_apply]
      split_ifs
      · rw [Pi.single_apply]
        split_ifs
        · exact h1 le_rfl
        · exact hzeroImpl
      · exact hentry r c
    have := (hB (M × Fin n) 𝓑.CardCarrier 1 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hNormLeX
    simpa [hA, hI, add_comm] using this
  set B := A + 1 + I with hBdefImpl
  have hRangeEqInfinitePlace : ∀ (t : 𝓑.CardCarrier → MvPolynomial (M × Fin n) ℤ), (∀ b, Bounded (A + 1) (t b)) →
      Bounded B (∑ b, t b) := by
    intro t ht
    have := ((hB (M × Fin n) 𝓑.CardCarrier (A + 1) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ t
      fun b _ => ht b).1
    simpa [hBdefImpl, hI] using this
  have hBoundedDegreeIdentity_6 : ∀ a i, Bounded B (num a i) := fun a i => hRangeEqInfinitePlace _ fun b => hmul (hGenEqBy_2 a b) (hX _)
  have hBoundedDegreeIdentity_18 : ∀ a i, Bounded B (cardCarrierMvPolynomial a i) := fun a i => hRangeEqInfinitePlace _ fun b => hmul (hGenEqBy_2 a b) (hX _)
  have hBoundedDegreeEqHmono : Bounded B MX.det := hmono (by omega) hGenEqHcard
  have hQ : 4 * B + 1 ≤ hcoverInProof I := by
    have h3 : 4 * B + 1 ≤ (I + 10) ^ 3 := by
      simp only [hBdefImpl, hA]
      ring_nf
      nlinarith [Nat.zero_le I]
    exact h3.trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  have hupImpl : ∀ {g : ℕ} {q : MvPolynomial (M × Fin n) ℤ}, g ≤ 4 * B + 1 → Bounded g q →
      Bounded (hcoverInProof I) q := fun hg hq => hmono (hg.trans hQ) hq
  have hMapDvdIdentity : ∀ a, ∀ i ∉ Set.range j, f (num a i) ≠ 0 := fun a i hi => by
    rw [hnum]; exact mul_ne_zero hdetImpl (hRangeNotMem a i hi)
  refine ⟨quotOfSize_26 w MX.det 1 (hupImpl (by omega) hBoundedDegreeEqHmono) (hupImpl (g := 1) (by omega) (h1 le_rfl))
      (by simp) (by simp only [hfe]; rw [hDetIdentity_16, map_one, one_mul]), fun a i hi => ?_, fun i hi => ?_⟩
  · exact quotOfSize_26 w (num a i) MX.det (hupImpl (by omega) (hBoundedDegreeIdentity_6 a i)) (hupImpl (by omega) hBoundedDegreeEqHmono)
      (by rw [hfe, hDetIdentity_16]; exact hdetImpl) (by simp only [hfe]; rw [hDetIdentity_16, hnum])
  have hij : i ∉ Set.range j := fun h => hi (Set.mem_insert_of_mem _ h)
  have inlInProof_59 : o ≠ i := fun h => hi (h ▸ Set.mem_insert _ _)
  have hHeightLe_8 := hRangeNotMem a₀ i hij
  have hHeightLe_5 := hRangeNotMem a₁ i hij
  have hHeightLe_7 := hRangeNotMem a₀ o ho
  have hHeightLe_12 := hRangeNotMem a₁ o ho
  have hslImpl := Arithmetic.CurveFunctionFields.CoeffWeightedHomogeneousComponent.NonsingInvApplyNotIsUnitLeibnizDivTheory.valuationIdentityEqEqn P j a₀ a₁ hij inlInProof_59 hHeightLe_8 hHeightLe_7 hHeightLe_12
  have hInrEqValuationIdentity : P.pd (.inr i) (matrixIdentity_3 P j o a₀ a₁ i) = valuationIdentity_5 P j o a₀ a₁ i * subalgebraOpensDualNumber P j a₀ i := by
    unfold Corollaries.Curves.valuationIdentity_5
    rw [div_mul_cancel₀ _ hHeightLe_8]
  set W := num a₀ i * cardCarrierMvPolynomial a₁ i + -(num a₁ i * cardCarrierMvPolynomial a₀ i) with hW
  have supportCoeff_38 : Bounded (B + B + 1) W := haddImpl (hmul (hBoundedDegreeIdentity_6 _ _) (hBoundedDegreeIdentity_18 _ _)) (hneg (hmul (hBoundedDegreeIdentity_6 _ _) (hBoundedDegreeIdentity_18 _ _)))
  have hWfImpl : f W = D ^ 2 * (subalgebraOpensDualNumber P j a₀ i * P.pd (.inr i) (subalgebraOpensDualNumber P j a₁ i) -
      subalgebraOpensDualNumber P j a₁ i * P.pd (.inr i) (subalgebraOpensDualNumber P j a₀ i)) := by
    rw [hW, map_add, map_neg, map_mul, map_mul, hnum, hnum, hRangeEqInr _ _ hij, hRangeEqInr _ _ hij]
    ring
  have hHeightLe_3 := hMapDvdIdentity a₀ i hij
  have hHeightLe_11 := hMapDvdIdentity a₁ o ho
  have hHeightLe_4 := hMapDvdIdentity a₁ i hij
  refine ⟨?_, ?_, ?_⟩
  · refine quotOfSize_26 w (num a₁ i * num a₀ o) (num a₁ o * num a₀ i)
      (hupImpl (by omega) (hmul (hBoundedDegreeIdentity_6 _ _) (hBoundedDegreeIdentity_6 _ _))) (hupImpl (by omega) (hmul (hBoundedDegreeIdentity_6 _ _) (hBoundedDegreeIdentity_6 _ _)))
      (by rw [hfe, map_mul]; exact mul_ne_zero hHeightLe_11 hHeightLe_3) ?_
    simp only [hfe, map_mul, hnum]
    unfold matrixIdentity_3
    field_simp
  · refine quotOfSize_26 w (num a₀ o * W) (num a₁ o * (num a₀ i * num a₀ i))
      (hupImpl (by omega) (hmul (hBoundedDegreeIdentity_6 _ _) supportCoeff_38))
      (hupImpl (by omega) (hmul (hBoundedDegreeIdentity_6 _ _) (hmul (hBoundedDegreeIdentity_6 _ _) (hBoundedDegreeIdentity_6 _ _))))
      (by rw [hfe, map_mul, map_mul]; exact mul_ne_zero hHeightLe_11 (mul_ne_zero hHeightLe_3 hHeightLe_3)) ?_
    simp only [hfe, map_mul, hnum, hWfImpl]
    rw [hInrEqValuationIdentity, hslImpl]
    field_simp
  · refine quotOfSize_26 w (num a₀ o * W * MX.det) (num a₁ o * (num a₀ i * num a₀ i * num a₀ i))
      (hupImpl (by omega) (hmul (hmul (hBoundedDegreeIdentity_6 _ _) supportCoeff_38) hBoundedDegreeEqHmono))
      (hupImpl (by omega) (hmul (hBoundedDegreeIdentity_6 _ _) (hmul (hmul (hBoundedDegreeIdentity_6 _ _) (hBoundedDegreeIdentity_6 _ _)) (hBoundedDegreeIdentity_6 _ _))))
      (by rw [hfe, map_mul, map_mul, map_mul]; exact mul_ne_zero hHeightLe_11 (mul_ne_zero (mul_ne_zero hHeightLe_3 hHeightLe_3) hHeightLe_3)) ?_
    simp only [hfe, map_mul, hnum, hWfImpl, hDetIdentity_16]
    rw [hslImpl]
    field_simp


theorem abcStatementNonneg_2 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem abcStatementEqZero {F : Type} [Field F] [NumberField F] : ht (0 : F) = 0 := by
  change Height.logHeight₁ (0 : F) / _ = 0
  rw [Height.logHeight₁_zero, zero_div]

theorem abcStatementEqZero_2 {F : Type} [Field F] [NumberField F] : ht (1 : F) = 0 := by
  change Height.logHeight₁ (1 : F) / _ = 0
  rw [Height.logHeight₁_one, zero_div]

theorem heightNonneg_7 {F : Type} [Field F] [NumberField F] (P : F[X][X]) :
    0 ≤ height P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abcStatementNonneg_2 _

theorem valueEqZero_1264 {F K : Type} [Field F] [Field K] [Algebra F K]
    (O : pointsImpl F K) : valueImpl O (0 : K) = 0 := by
  have h0 : (0 : K) ∈ O.1 := O.1.zero_mem
  unfold valueImpl
  split_ifs
  have hspec := (O.2.2 0 h0).choose_spec
  set c := (O.2.2 0 h0).choose
  by_contra hNeInProof
  rw [zero_sub, Valuation.map_neg] at hspec
  have h1 : O.1.valuation (algebraMap F K c⁻¹) ≤ 1 := (O.1.valuation_le_one_iff _).2 (O.2.1 c⁻¹)
  have hprodImpl : O.1.valuation (algebraMap F K c) * O.1.valuation (algebraMap F K c⁻¹) = 1 := by
    rw [← Valuation.map_mul, ← map_mul, mul_inv_cancel₀ hNeInProof, map_one, Valuation.map_one]
  have := mul_le_of_le_one_right' (a := O.1.valuation (algebraMap F K c)) h1
  rw [hprodImpl] at this
  exact absurd (lt_of_le_of_lt this hspec) (lt_irrefl _)

theorem powBoundInProof_500 (hbl : ValuationConditionJumpCondition) {G G' : ℕ → ℕ} (hJImpl : ClosedConditionDimCondition 1 G G') (g k : ℕ) :
    (∀ i ≤ 105, ∀ b ≤ g + k, G^[i] b ≤ G^[110] (g + k)) ∧ (∀ i ≤ 105, ∀ b ≤ g, G^[i] b ≤ G^[110] g) ∧
      G^[110] g ≤ G^[110] (g + k) ∧ g + k + 1 ≤ G^[110] g + k ∧ g + k + 1 ≤ G^[110] (g + k) ∧
      10 ^ 6 * 2 ^ g ≤ G^[110] g ∧ 1000 * G^[110] (g + k) ^ 10 ≤ G' (g + k) ∧ 1000 * G^[110] g ^ 10 ≤ G' g := by
  obtain ⟨hgood, hJ'⟩ := hJImpl
  obtain ⟨hlt, -, -, hmono, hHmonoArithmetic, h9Impl, -, -, lamTop, -, -⟩ := hbl G hgood
  have honeImpl : ∀ b, G b ≤ G^[110] b := fun b => by
    simpa using hmono 1 110 b b (by norm_num) le_rfl
  have key : ∀ b, 1000 * G^[110] b ^ 10 ≤ G' b := fun b => by
    set T := G^[110] b with hT
    have h2 : T * T ≤ G^[111] b := (hHmonoArithmetic 110 b _ _ le_rfl le_rfl).2.1
    have h4 : T * T * (T * T) ≤ G^[112] b := (hHmonoArithmetic 111 b _ _ h2 h2).2.1
    have h2' : T * T ≤ G^[112] b := h2.trans (hmono 111 112 b b (by norm_num) le_rfl)
    have h8Impl : T * T * (T * T) * (T * T * (T * T)) ≤ G^[113] b := (hHmonoArithmetic 112 b _ _ h4 h4).2.1
    have hPowEqH2 : T * T ≤ G^[113] b := h2'.trans (hmono 112 113 b b (by norm_num) le_rfl)
    have h10Impl : T * T * (T * T) * (T * T * (T * T)) * (T * T) ≤ G^[114] b :=
      (hHmonoArithmetic 113 b _ _ h8Impl hPowEqH2).2.1
    have hk : 1000 ≤ G^[114] b :=
      le_trans (by norm_num) ((h9Impl b).trans (hmono 3 114 b b (by norm_num) le_rfl))
    have h5 : 1000 * (T * T * (T * T) * (T * T * (T * T)) * (T * T)) ≤ G^[115] b :=
      (hHmonoArithmetic 114 b _ _ hk h10Impl).2.1
    have h6Impl : G^[115] b ≤ G^[99 ^ 2] b := hmono 115 (99 ^ 2) b b (by norm_num) le_rfl
    have h7 : jump G b ≤ G' b := by simpa using hJ' b
    calc 1000 * T ^ 10 = 1000 * (T * T * (T * T) * (T * T * (T * T)) * (T * T)) := by ring
      _ ≤ G' b := h5.trans (h6Impl.trans ((lamTop 2 (by norm_num) b).trans h7))
  refine ⟨fun i hi b hb => hmono i 110 b (g + k) (by omega) hb,
    fun i hi b hb => hmono i 110 b g (by omega) hb,
    hmono 110 110 g (g + k) le_rfl (by omega), ?_, ?_, ?_, key _, key _⟩
  · have := (hlt g).trans_le (honeImpl g)
    omega
  · have := (hlt (g + k)).trans_le (honeImpl (g + k))
    omega
  · have h2g : 2 ^ g ≤ G^[1] g := (hHmonoArithmetic 0 g g g le_rfl le_rfl).2.2.2.1
    have hPowEqHmono_4 : 2 ^ g ≤ G^[3] g := h2g.trans (hmono 1 3 g g (by norm_num) le_rfl)
    have h6Impl : 10 ^ 6 ≤ G^[3] g := le_trans (by norm_num) (h9Impl g)
    exact ((hHmonoArithmetic 3 g _ _ h6Impl hPowEqHmono_4).2.1).trans (hmono 4 110 g g (by norm_num) le_rfl)

theorem inlCondition {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y f : K} {g g' : ℕ}
    {H H' : ℝ} (h : InlCondition F t y g H f) (hg : g ≤ g') (hH : H ≤ H') : InlCondition F t y g' H' f := by
  obtain ⟨A, B, hB, hA, hBd, hasCompactSupportInProof_5, hBc, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, hBd.trans hg,
    fun i j => (hasCompactSupportInProof_5 i j).trans hH,
    fun j => (hBc j).trans hH, he⟩

theorem inlConditionLeValue {G : ℕ → ℕ} (hrep : SubmonoidConditionRepCondition G) {F K : Type} [Field F] [NumberField F] [Field K]
    [Algebra F K] {𝓑 : MatrixIsSymmHermiteHermiteData F K} {P₀ : F[X][X]} {y : K} {g g' : ℕ} {H₀ H' : ℝ} (heightLeFinrank : SizedImpl 𝓑 P₀ y g H₀)
    (hg : g ≤ g') (hH : H₀ ≤ H') {f : K} (hf : InlCondition F 𝓑.t y g' H' f) :
    InlCondition F 𝓑.t y (G g') (G g' * (1 + H')) (𝓑.D f) ∧ ∃ B : Set (pointsImpl F K), B.encard ≤ G g' ∧
      ∀ O ∉ B, ht (valueImpl O f) ≤ G g' * (1 + H' + ht (valueImpl O 𝓑.t) + ht (valueImpl O y)) := by
  obtain ⟨-, hab⟩ := hrep F K P₀ 𝓑.t y 𝓑.D g' H' heightLeFinrank.model 𝓑.hOneIdentity
    ⟨heightLeFinrank.degree.1.trans hg, fun i => (heightLeFinrank.degree.2 i).trans hg⟩ (heightLeFinrank.height_le.trans hH)
  obtain ⟨hHmonoArithmetic, hzeroImpl, -⟩ := hab f f hf hf
  refine ⟨hHmonoArithmetic _ (Or.inr (Or.inr (Or.inr rfl))), ?_⟩
  by_cases rEqZero : f = 0
  · refine ⟨∅, by simp, fun O _ => ?_⟩
    rw [rEqZero, valueEqZero_1264 O, abcStatementEqZero]
    have hHImpl : 0 ≤ H' := (heightNonneg_7 P₀).trans (heightLeFinrank.height_le.trans hH)
    have := abcStatementNonneg_2 (valueImpl O 𝓑.t)
    have := abcStatementNonneg_2 (valueImpl O y)
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  · refine ⟨_, hzeroImpl rEqZero, fun O hO => ?_⟩
    simp only [Set.mem_ofPred_eq, not_or, not_lt] at hO
    exact hO.2

theorem inlCondition_30 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y : K} {g : ℕ}
    {H₀ : ℝ} (memSpanPair : 0 ≤ H₀) {j : ℕ} (hj : j ≤ g) : InlCondition F t y g H₀ (t ^ j) := by
  refine ⟨Polynomial.C (Polynomial.X ^ j), 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp,
    fun i l => ?_,
    fun l => ?_, by rw [Polynomial.eval₂_C]; simp⟩
  · rw [Polynomial.coeff_C]
    split_ifs
    · simpa using hj
    · simp
  · rw [Polynomial.coeff_C]
    split_ifs
    · rw [Polynomial.coeff_X_pow]
      split_ifs
      · rw [abcStatementEqZero_2]; exact memSpanPair
      · rw [abcStatementEqZero]; exact memSpanPair
    · rw [Polynomial.coeff_zero, abcStatementEqZero]; exact memSpanPair
  · rw [Polynomial.coeff_one]
    split_ifs
    · rw [abcStatementEqZero_2]; exact memSpanPair
    · rw [abcStatementEqZero]; exact memSpanPair

theorem inlCondition_6 {G : ℕ → ℕ} (hrep : SubmonoidConditionRepCondition G) (hG : ∀ b, b < G b) {F K : Type} [Field F]
    [NumberField F] [Field K] [Algebra F K] {𝓑 : MatrixIsSymmHermiteHermiteData F K} {P₀ : F[X][X]} {y : K} {g : ℕ} {H₀ : ℝ}
    (heightLeFinrank : SizedImpl 𝓑 P₀ y g H₀) (hg : 2 ≤ g) :
    InlCondition F 𝓑.t y g H₀ 𝓑.t ∧ ∀ a, InlCondition F 𝓑.t y (G g) (G g * (1 + H₀)) (𝓑.s a) ∧
      InlCondition F 𝓑.t y (G (G g)) (G (G g) * (1 + G g * (1 + H₀))) (𝓑.D (𝓑.s a)) := by
  have memSpanPair : 0 ≤ H₀ := (heightNonneg_7 P₀).trans heightLeFinrank.height_le
  have hFInProof : g ≤ G g := (hG g).le
  refine ⟨by simpa using inlCondition_30 (t := 𝓑.t) (y := y) (F := F) memSpanPair (j := 1) (by omega),
    fun a => ?_⟩
  obtain ⟨-, hab⟩ := hrep F K P₀ 𝓑.t y 𝓑.D g H₀ heightLeFinrank.model 𝓑.hOneIdentity heightLeFinrank.degree heightLeFinrank.height_le
  have hj : (a.2 : ℕ) ≤ g := by
    have h1 := a.2.isLt
    have h2 := heightLeFinrank.cardBound_5 a.1
    omega
  have hs : InlCondition F 𝓑.t y (G g) (G g * (1 + H₀)) (𝓑.s a) :=
    (hab _ _ (inlCondition_30 memSpanPair hj) (heightLeFinrank.basis a.1).2).1 _ (Or.inr (Or.inl rfl))
  refine ⟨hs, ?_⟩
  have hG1Impl : (1 : ℝ) ≤ G g := by exact_mod_cast (show 1 ≤ G g by have := hG g; omega)
  have realInProof_55 : H₀ ≤ G g * (1 + H₀) := by nlinarith
  obtain ⟨-, hab'⟩ := hrep F K P₀ 𝓑.t y 𝓑.D (G g) (G g * (1 + H₀)) heightLeFinrank.model 𝓑.hOneIdentity
    ⟨heightLeFinrank.degree.1.trans hFInProof, fun i => (heightLeFinrank.degree.2 i).trans hFInProof⟩ (heightLeFinrank.height_le.trans realInProof_55)
  exact (hab' _ _ hs hs).1 _ (Or.inr (Or.inr (Or.inr rfl)))

open Height in
theorem abcStatementLeLog_3 {E : Type} [Field E] [NumberField E] (x y : E) :
    ht (x + y) ≤ ht x + ht y + Real.log 2 := by
  have hF : (0 : ℝ) < finrank ℚ E := by exact_mod_cast Module.finrank_pos
  have mapDomainEqDegree : ((totalWeight E : ℕ) : ℝ) = finrank ℚ E := by
    exact_mod_cast totalWeight_eq_finrank E
  have h := logHeight₁_add_le x y
  rw [mapDomainEqDegree] at h
  unfold ht
  rw [div_le_iff₀ hF, add_mul, add_mul, div_mul_cancel₀ _ hF.ne', div_mul_cancel₀ _ hF.ne']
  linarith

theorem abcStatementLeN {E : Type} [Field E] [NumberField E] (c : ℕ) : ht (c : E) ≤ c := by
  induction c with
  | zero => rw [Nat.cast_zero, abcStatementEqZero, Nat.cast_zero]
  | succ c ih =>
    have h := abcStatementLeLog_3 (c : E) 1
    have hl : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      linarith
    rw [abcStatementEqZero_2] at h
    push_cast
    linarith

theorem addBound_379 {X Y T H₀ H : ℝ} (hX : 0 ≤ X) (hNormLeT : X ≤ T) (hY : 0 ≤ Y) (logInProof_158 : Y ≤ T)
    (memSpanPair : 0 ≤ H₀) (hHH : H₀ ≤ H) : X * (1 + Y * (1 + H₀)) ≤ T * (1 + T * (1 + H)) := by
  have h1 : Y * (1 + H₀) ≤ T * (1 + H) := mul_le_mul logInProof_158 (by linarith) (by linarith) (hY.trans logInProof_158)
  have h2 : 0 ≤ Y * (1 + H₀) := mul_nonneg hY (by linarith)
  exact mul_le_mul hNormLeT (by linarith) (by linarith) (hX.trans hNormLeT)

theorem addBound_400 {X T H₀ H : ℝ} (hX : 0 ≤ X) (hNormLeT : X ≤ T) (hT : 1 ≤ T) (memSpanPair : 0 ≤ H₀)
    (hHH : H₀ ≤ H) : X * (1 + H₀) ≤ T * (1 + T * (1 + H)) := by
  refine le_trans ?_ (addBound_379 hX hNormLeT zero_le_one hT memSpanPair hHH)
  nlinarith

theorem inlCondition_8 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y f : K}
    {a T G' : ℕ} {b H : ℝ} (h : InlCondition F t y a b f) (ha : a ≤ T) (hb : b ≤ T * (1 + T * (1 + H)))
    (hT : 2 * T ^ 2 ≤ G') (hH : 0 ≤ H) : InlCondition F t y G' (G' * (1 + H)) f := by
  have hTT : T ≤ T ^ 2 := by
    rcases Nat.eq_zero_or_pos T with h0 | h0
    · simp [h0]
    · exact Nat.le_self_pow (by norm_num) T
  refine inlCondition h (by omega) (hb.trans ?_)
  have h1 : (T : ℝ) ≤ (T : ℝ) ^ 2 := by exact_mod_cast hTT
  have h2 : 2 * (T : ℝ) ^ 2 ≤ G' := by exact_mod_cast hT
  have h3 : 0 ≤ (T : ℝ) ^ 2 * H := by positivity
  have h4 : 2 * (T : ℝ) ^ 2 * (1 + H) ≤ G' * (1 + H) := mul_le_mul_of_nonneg_right h2 (by linarith)
  nlinarith

end Corollaries.Curves.EncardOneLeTwoPowTheory
