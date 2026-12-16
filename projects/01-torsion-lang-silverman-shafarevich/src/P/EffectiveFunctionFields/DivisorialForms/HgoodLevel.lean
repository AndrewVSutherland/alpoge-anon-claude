module
public import P.EffectiveFunctionFields.DivisorialForms.MvPolynomialEqAlgebraMap
public import P.EffectiveFunctionFields.DivisorialForms.AevalEqAlgebraMap
public import P.EffectiveFunctionFields.DivisorialForms.IdealIdentityPos
public import P.EffectiveFunctionFields.DivisorialForms.MvPolynomialNotMemRingThe
public import P.EffectiveFunctionFields.DivisorialForms.MvPolynomialMemIdeal
public import P.EffectiveFunctionFields.DivisorialForms.AevalGtAlgebraMap
public import P.EffectiveFunctionFields.DivisorialForms.MvPolynomialLeEqn
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SizedThetaPresentations
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.EffectiveAlgebra Fintype
open scoped Nat

variable {g M : ℕ}

private theorem boundedDegree {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded a P) (hab : a ≤ b) :
    Bounded b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩

private theorem boundedDegree_7 {σ : Type} {a b : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : NatDegreeBoundedDegreeCondition a q)
    (hab : a ≤ b) : NatDegreeBoundedDegreeCondition b q :=
  ⟨h.1.trans hab, fun k => boundedDegree (h.2 k) hab⟩

private theorem boundedDegreeMvPolynomial_3 {σ : Type} (b : ℕ) : Bounded b (0 : MvPolynomial σ ℤ) := by
  simp [Bounded]

private theorem boundedDegreeMvPolynomial {σ : Type} {b : ℕ} (hb : 1 ≤ b) (i : σ) : Bounded b (X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by rw [totalDegree_X]; exact hb, ?_⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using Nat.one_le_two_pow

private theorem cardLeOfInjectiveBoundedDegree {K ι κ : Type} [Field K] [CharZero K] [Fintype ι] [Fintype κ] {s S : ℕ}
    {w : ι → K} (h : AlgebraicIndependentFamCondition s w) (e : κ → ι) (he : Function.Injective e) (hsS : s ≤ S) : AlgebraicIndependentFamCondition S (w ∘ e) := by
  obtain ⟨τ, hτ, y, hy, h₁, h₂, h₃⟩ := h
  refine ⟨τ, hτ, y, hy, h₁.trans hsS, (Fintype.card_le_of_injective e he).trans (h₂.trans hsS), fun l => ?_⟩
  obtain ⟨H, hH, hb, hz⟩ := h₃ (e l)
  exact ⟨H, hH, boundedDegree hb hsS, hz⟩

private def mvPolynomialIdentity_6 {R : Type} [Zero R] {n : ℕ} (f : Fin n → R) (m : ℕ) : Fin m → R :=
  fun j => if h : (j : ℕ) < n then f ⟨j, h⟩ else 0

private theorem valueMembership {R : Type} [Zero R] {n m : ℕ} {f : Fin n → R} {p : R → Prop} (h0 : p 0)
    (hf : ∀ i, p (f i)) (j : Fin m) : p (mvPolynomialIdentity_6 f m j) := by
  unfold mvPolynomialIdentity_6
  split_ifs
  exacts [hf _, h0]

private theorem rangeInclusion_11 {R : Type} [Zero R] {n m : ℕ} (f : Fin n → R) (hnm : n ≤ m) :
    Set.range f ⊆ Set.range (mvPolynomialIdentity_6 f m) := by
  rintro _ ⟨i, rfl⟩
  exact ⟨⟨i, i.2.trans_le hnm⟩, by simp [mvPolynomialIdentity_6]⟩

private theorem idealIdentity_125 {R : Type} [CommSemiring R] {n m : ℕ} (f : Fin n → R) (hnm : n ≤ m) :
    Ideal.span (Set.range (mvPolynomialIdentity_6 f m)) = Ideal.span (Set.range f) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact valueMembership (p := (· ∈ (Ideal.span (Set.range f) : Set R))) (Ideal.zero_mem _)
      (fun i => Ideal.subset_span ⟨i, rfl⟩) j
  · exact Ideal.span_mono (rangeInclusion_11 f hnm)

private theorem powMemI_2 {R : Type} [CommRing R] {I : Ideal R} {a b : ℕ} (hab : a ≤ b) {F : R}
    (h : ∃ k : ℕ, a ! ^ k • F ∈ I) : ∃ k : ℕ, b ! ^ k • F ∈ I := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial hab
  refine ⟨k, ?_⟩
  rw [hq, mul_pow, mul_comm, mul_smul]
  exact Submodule.smul_of_tower_mem _ _ hk

private theorem mulDivisibility_8 {A S x y z : ℕ} (hx : x ∣ A !) (hy : y ∣ A !) (hz : z ∣ A !)
    (hS : A + A + A ≤ S) : x * y * z ∣ S ! :=
  (mul_dvd_mul (mul_dvd_mul hx hy) hz).trans <|
    ((Nat.mul_dvd_mul (Nat.factorial_mul_factorial_dvd_factorial_add A A) dvd_rfl).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add (A + A) A)).trans (Nat.factorial_dvd_factorial hS)

theorem hgoodLevel : LiftPairCondition_5 := by
  intro G G' hL hT sigmaInProof_5 g M s P hgood hP
  have hG : ValuationCondition G := hL.1
  have hs : g + M ≤ s := hP.level
  have hg2 : 2 ≤ g := hgood.1
  obtain ⟨-, -, -, -, -, hcard, -⟩ := hP.sized
  have hLinearIndependentGt : card (Frame g M) ≤ s := by
    refine le_trans ?_ hcard
    exact Fintype.card_le_of_injective (fun f => Sum.inr (Sum.inl (some (Sum.inr (Sum.inl f)))))
      (by intro a b h; simpa using h)
  have htargetInProof_3 : card (CharZeroDerivationRankGermData g M) ≤ s := by
    refine le_trans ?_ hcard
    exact Fintype.card_le_of_injective (fun c => Sum.inr (Sum.inr c)) (by intro a b h; simpa using h)
  obtain ⟨σ₀, n₂, pairInProof_27, hn₂⟩ := sigmaInProof_5 g M s P hgood hP
  obtain ⟨c, hc, hcs, W, etaleInProof_14, hW, D, isHomogeneousTotalDegree_4, hD⟩ := mvPolynomialEqAlgebraMap_17 hG hT hP hgood
  obtain ⟨r, ch, hr, boundedDegree_144, etaleInProof_15, hch, hChNonneg, hFactorialMulFactorialDvdFactorialAdd, k₁, k₂, hk₁, hk₂⟩ :=
    aevalEqAlgebraMap_29 P n₂ pairInProof_27.2.1 pairInProof_27.2.2.2.1 hn₂ σ₀ pairInProof_27.1 pairInProof_27.2.2.1
  obtain ⟨f₀, hf₀, hFactorialMulFactorialDvdFactorialAdd_4, hFactorialMulFactorialDvdFactorialAdd_2⟩ := mvPolynomialMemIdeal_2 hG hT hP
  have h2g : 2 ^ g ≤ G^[1] s := hG.powLeExp (i := 0) (by show g ≤ s; omega)
  have h4 : 4 ^ g ≤ G^[2] s := by
    rw [show 4 ^ g = 2 ^ g * 2 ^ g by rw [← mul_pow]; norm_num]
    exact hG.mulLeMax h2g h2g
  have submoduleMatrix_8 : card (CharZeroDerivationRankGermData g 2) ≤ G^[2] s := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    exact hG.mulLeMax h2g h2g
  have ht : card (CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) ≤ G^[3] s := by
    rw [Fintype.card_fun]
    exact hG.derivIdealSheafIterate_pow_le (hG.up (i := 0) htargetInProof_3 (by norm_num)) submoduleMatrix_8
  have h1 : 1 ≤ G^[1] s := le_trans (by omega) (hG.bLePow 1 s)
  have hMvPolynomialEqZero : G s + 1 ≤ G^[3] s := hG.up (hG.add_memInProof (i := 1) le_rfl h1) (by norm_num)
  have hPowIdentity_911 : 4 ^ g + card (CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) * (G s + 1) ≤ G^[5] s :=
    hG.add_memInProof (hG.up h4 (by norm_num)) (hG.mulLeMax ht hMvPolynomialEqZero)
  set B := G^[5] s with hBdefImpl
  have hsB : s ≤ B := hG.bLePow 5 s
  have h2B : G^[2] s ≤ B := hG.powLeSize (by norm_num) le_rfl
  have supportCoeff_38 : ∀ f, Bounded B (W f) := fun f => boundedDegree (etaleInProof_14 f).2 h2B
  have hbal : ∀ E, Bounded B (D E) := fun E => boundedDegree (isHomogeneousTotalDegree_4 E).2 h2B
  have hBoundedDegreeIdentity_30 : ∀ k, Bounded B (ch k) := fun k => boundedDegree (boundedDegree_144 k) hPowIdentity_911
  set f := mvPolynomialIdentity_6 f₀ B with hfdefImpl
  have hf : ∀ j, f j ∈ P.idealIdentity_3 ∧ Bounded B (f j) ∧ ∃ e, (f j).IsWeightedHomogeneous P.expBound e :=
    valueMembership (p := fun F => F ∈ P.idealIdentity_3 ∧ Bounded B F ∧ ∃ e, F.IsWeightedHomogeneous P.expBound e)
      ⟨Ideal.zero_mem _, boundedDegreeMvPolynomial_3 B, 0, isWeightedHomogeneous_zero _ _ _⟩
      (fun i => ⟨(hf₀ i).1, boundedDegree (hf₀ i).2.1 h2B, (hf₀ i).2.2⟩)
  have hsatImpl : ∀ F ∈ P.idealIdentity_3, ∃ a : ℕ, B ! ^ a • F ∈ Ideal.span (Set.range f) := by
    intro F hF
    rw [hfdefImpl, idealIdentity_125 f₀ h2B]
    exact powMemI_2 h2B (hFactorialMulFactorialDvdFactorialAdd_4 F hF)
  obtain ⟨N₁, hN₁, hFactorialMulFactorialDvdFactorialAdd_3, hradImpl⟩ :=
    idealIdentityPos_2 hG hT hP hsB hgood hc W hW supportCoeff_38 D hD hbal ch hch hBoundedDegreeIdentity_30
  obtain ⟨Nf, hEvalEqNorm, hHgood_10, hSLeUniv⟩ := mvPolynomialNotMemRingThe hG hT hP hsB hgood pairInProof_27 hc W hW supportCoeff_38 D hD hbal ch hch
    hBoundedDegreeIdentity_30 k₁ k₂ hk₁ hk₂ (etaleInProof_15 k₁) (etaleInProof_15 k₂)
  have hPowEqHBdef : G^[7] B = G^[12] s := by rw [hBdefImpl, ← Function.iterate_add_apply]
  have pointsInProof_16 : (G^[3] B)! ∣ (G^[7] B)! := Nat.factorial_dvd_factorial (hG.powLeSize (by norm_num) le_rfl)
  have hASImpl : G^[3] (G^[7] B) ≤ G' s := by
    rw [hPowEqHBdef, ← Function.iterate_add_apply]
    exact hL.le le_rfl (by norm_num)
  obtain ⟨m, chartImpl, eqn, Δ, hm, hConeMemRange, hMvPolynomialAlgebraMap, hMatrixGt, hspanImpl, hcd, hChartEqn, hcharts⟩ :=
    mvPolynomialLeEqn hG hT hP hsB le_rfl hASImpl hgood f hf hsatImpl hc W hW supportCoeff_38 D hD hbal ch hch hBoundedDegreeIdentity_30
      (fun f => (etaleInProof_14 f).1) (fun E => (isHomogeneousTotalDegree_4 E).1) etaleInProof_15
  have het := aevalGtAlgebraMap hG hT hP hsB hgood hc W hW supportCoeff_38 D hD hbal ch hch hBoundedDegreeIdentity_30
    (fun f => (etaleInProof_14 f).1) (fun E => (isHomogeneousTotalDegree_4 E).1) etaleInProof_15 (G^[7] B)! pointsInProof_16
  have hsS : s ≤ G' s := hL.le (i := 0) le_rfl (by norm_num)
  have hBS : B ≤ G' s := hL.le (i := 5) le_rfl (by norm_num)
  have hPowEqLeRfl : G^[2] s ≤ G' s := hL.le (i := 2) le_rfl (by norm_num)
  have hA3 : G^[7] B + G^[7] B + G^[7] B ≤ G' s := by
    rw [hPowEqHBdef]
    have h13 : G^[12] s + G^[12] s ≤ G^[13] s := hG.add_memInProof le_rfl le_rfl
    have depCondition_6 : G^[12] s + G^[12] s + G^[12] s ≤ G^[14] s := hG.add_memInProof h13 (hG.up (i := 12) le_rfl (by norm_num))
    exact hL.le depCondition_6 (by norm_num)
  have hcyc : (Polynomial.cyclotomic (8 * M ^ 2) ℤ).natDegree ≤ G' s := by
    rw [Polynomial.natDegree_cyclotomic]
    refine (Nat.totient_le _).trans (hL.le (i := 3) (hG.mulLeMax (hG.powBoundInProof_7 s |>.trans' (by norm_num))
      (hG.up (hG.derivIdealSheafIterate_pow_le (i := 0) (by show M ≤ s; omega) (by show 2 ≤ s; omega)) (by norm_num))) (by norm_num))
  have hrS : r ≤ G' s :=
    hL.le (i := 4) (hr.trans (hG.add_memInProof ht (hG.up h1 (by norm_num)))) (by norm_num)
  let d : FrameMvPolynomialCardCarrierAwayData P :=
    { c := c, ofRealPosDef := hc, W := W, hIsWeightedHomogeneousGt := fun f => (etaleInProof_14 f).1, hAevalEqAlgebraMap := hW,
      D := D, isWeightedHomogeneousCone_2 := fun E => (isHomogeneousTotalDegree_4 E).1, hAevalEqAlgebraMap_2 := hD,
      r := r, ch := ch, isWeightedHomogeneousCone := etaleInProof_15, integerInProof_7 := hch, hAevalNeZero_2 := hChNonneg, sMembership_2 := hFactorialMulFactorialDvdFactorialAdd,
      k₁ := k₁, k₂ := k₂, a := ((G^[7] B)! : ℤ), a_ne_zero := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _),
      m := m, chartImpl := chartImpl, eqn := eqn, Δ := Δ, etaleCoordinatesElimMem := hConeMemRange, hIsWeightedHomogeneousGt_2 := hMvPolynomialAlgebraMap, hMatrixDivisibility := hMatrixGt,
      span := hspanImpl, hChartNotMemIdealIdentity := hcd, hMulMemIdealIdentity := hChartEqn, etale := het,
      N₁ := N₁, hValuePos_24 := hN₁, xMemIdeal := hradImpl, Nf := Nf, hNfPos := hEvalEqNorm, fibre := hSLeUniv }
  have hd : d.SizedImpl (G' s) := by
    refine ⟨?_, ?_, fun y => (hP.weight y).trans hsS, ?_, ?_, ?_⟩
    · exact hL.le (i := 1) (hG.add_memInProof (i := 0) hs hLinearIndependentGt) (by norm_num)
    · have heq : (Sum.elim (fun l => fractionRingSubalgebraOpens g (P.cardCarrier l)) (submoduleField_2 g M) ∘ Sum.map id Sum.inr) =
          Sum.elim (fun l => fractionRingSubalgebraOpens g (P.cardCarrier l)) (algebraMapSubalgebraOpens M) := by
        funext x
        cases x <;> rfl
      rw [← heq]
      exact cardLeOfInjectiveBoundedDegree hP.sized _ (Sum.map_injective.2 ⟨Function.injective_id, Sum.inr_injective⟩) hsS
    · refine ⟨hL.le hcs (by norm_num), hrS, hcyc, hm, ?_⟩
      show ((G^[7] B)! : ℤ).natAbs * N₁ * Nf ∣ (G' s)!
      rw [Int.natAbs_natCast]
      exact mulDivisibility_8 dvd_rfl (hFactorialMulFactorialDvdFactorialAdd_3.trans pointsInProof_16) (hHgood_10.trans pointsInProof_16) hA3
    · exact ⟨fun f => boundedDegree (etaleInProof_14 f).2 hPowEqLeRfl, fun E => boundedDegree (isHomogeneousTotalDegree_4 E).2 hPowEqLeRfl,
        fun k => boundedDegree (boundedDegree_144 k) (hPowIdentity_911.trans (hL.le (i := 5) le_rfl (by norm_num))),
        boundedDegreeMvPolynomial (le_trans (by omega) hsS) _⟩
    · refine ⟨mvPolynomialIdentity_6 f (G' s), valueMembership (p := fun F => F ∈ P.idealIdentity_3 ∧ Bounded (G' s) F ∧
          ∃ e, F.IsWeightedHomogeneous P.expBound e)
          ⟨Ideal.zero_mem _, boundedDegreeMvPolynomial_3 _, 0, isWeightedHomogeneous_zero _ _ _⟩
          (fun i => ⟨(hf i).1, boundedDegree (hf i).2.1 hBS, (hf i).2.2⟩), ?_, ?_, ?_⟩
      · intro F hF
        rw [idealIdentity_125 f hBS]
        exact powMemI_2 hBS (hsatImpl F hF)
      · intro y
        obtain ⟨q, hq, hqb, hqm⟩ := hFactorialMulFactorialDvdFactorialAdd_2 y
        refine ⟨q, hq, boundedDegree_7 hqb hPowEqLeRfl, ?_⟩
        rw [idealIdentity_125 f hBS, hfdefImpl, idealIdentity_125 f₀ h2B]
        exact hqm
      · intro α
        obtain ⟨hinImpl, n, Δ', hn, hΔ, hb, hdetImpl, hspImpl⟩ := hcharts α
        exact ⟨fun i => rangeInclusion_11 f hBS (hinImpl i), n, Δ', hn, hΔ, hb, hdetImpl,
          valueMembership (p := fun F => Δ' * F ∈ Ideal.span (Set.range (eqn α))) (by simp) hspImpl⟩
  exact FrameMvPolynomialCardCarrierAwayData.existsHgoodIdealIdentity d hd hgood

end Arithmetic.AbelianHeights.SizedThetaPresentations
