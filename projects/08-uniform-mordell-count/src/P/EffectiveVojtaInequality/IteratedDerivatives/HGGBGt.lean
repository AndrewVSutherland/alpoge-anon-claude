module
public import P.EffectiveVojtaInequality.IteratedDerivatives.LiftCondition2
public import P.EffectiveVojtaInequality.IteratedDerivatives.AbsoluteValue
public import P.EffectiveVojtaInequality.IteratedDerivatives.MvPolynomialIdentity
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.IteratedDerivatives
open AbcStatement Module Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field Arithmetic.V.UltrafilterLogDerivatives Arithmetic.V.EffectiveLogDerivatives.PlaceDeterminants Arithmetic.V.SpaceAnalyticAtCondition
open Arithmetic.V.UltrafilterLogDerivatives.DerivationCondition_2.LocalImpl (valueNonneg_92 padicNormOneLtLe absoluteValueInProof absoluteValueIdentity)
open Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory (algebraMapInProof_2 valuationEqUnder)

private theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded g P) :
    Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, boundedDegree h hb, hz⟩

private theorem sizeBound_2 {X : EtaleCoordinates} {g g' : ℕ} (h : g ≤ g') (hX : X.CardNatAbsCondition g) : X.CardNatAbsCondition g' where
  indep := hX.indep
  base := hX.base
  top := hX.top
  card_le := hX.card_le.trans h
  size := ⟨fun j => algOfSize h (hX.size.1 j), fun l => algOfSize h (hX.size.2.1 l),
    fun i => algOfSize h (hX.size.2.2 i)⟩

private theorem arithmeticInProof_55 {X : EtaleCoordinates} {g g' : ℕ} {κ : Type} {u : κ → Derivation ℚ X.K X.K}
    (h : g ≤ g') (hu : X.LinearIndependentCondition g u) : X.LinearIndependentCondition g' u :=
  ⟨hu.1, hu.2.1, fun a i => algOfSize h (hu.2.2 a i)⟩

private theorem valueNonneg_166 (x : ℚ) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem sizeDim {X : EtaleCoordinates} {g g' e e' : ℕ} {J : ℝ} (hg : g ≤ g') (he : e' ≤ e)
    (hX : X.IntermediateFieldValMaskMaskData g e J) : X.IntermediateFieldValMaskMaskData g' e' J := by
  obtain ⟨hS, hT, toBlocksInProof_2, leMaxRight⟩ := hX
  have hJImpl : 0 ≤ J := le_trans (Nat.cast_nonneg _) toBlocksInProof_2.1
  have hg' : (g : ℝ) ≤ g' := by exact_mod_cast hg
  have heImpl : (e' : ℝ) ≤ e := by exact_mod_cast he
  refine ⟨sizeBound_2 hg hS, ⟨fun l => ?_, fun i => ?_⟩, ⟨?_, fun k => ?_⟩,
    fun f hf => leMaxRight f (algOfSize he hf)⟩
  · exact (hT.1 l).trans (mul_le_mul_of_nonneg_right hg' hJImpl)
  · exact (hT.2 i).trans (mul_le_mul_of_nonneg_right hg' hJImpl)
  · exact le_trans heImpl toBlocksInProof_2.1
  · exact le_trans (mul_le_mul_of_nonneg_right heImpl (valueNonneg_166 _)) (toBlocksInProof_2.2 k)

private def indepInProof_4 (X : EtaleCoordinates) {g : ℕ} (hX : X.CardNatAbsCondition g) : FieldCharZeroCharZeroQuotData where
  K := X.K
  τ := Fin X.m ⊕ Fin X.s
  y := X.y
  indep := hX.indep

private theorem algOfSizeMatrixDet_2 {G : ℕ → ℕ} (hG : ValuationCondition G) (bGt : SizeCalculus.ModelCondition G) (aevalEqPolynomial : EtaleCoordinatesDerivationCondition G)
    {X : EtaleCoordinates} {g n : ℕ} (hX : X.CardNatAbsCondition g) (u : Fin n → Derivation ℚ X.K X.K) (hu : X.LinearIndependentCondition g u)
    (f : Fin n → X.K) (hn : n ≤ g) (hf : ∀ i, AlgOfSize g X.y (f i)) :
    AlgOfSize (G (G (G g))) X.y (matrixDet_2 u f) := by
  obtain ⟨-, hderImpl, -⟩ := aevalEqPolynomial X g (Fin n) u hX hu
  have hmul := bGt.1 (indepInProof_4 X hX)
  have hentry : ∀ a i, AlgOfSize (G (G g)) X.y (u a (f i) / f i) := by
    intro a i
    have h1 : AlgOfSize (G g) X.y (u a (f i)) := hderImpl a (f i) (hf i)
    have h2 : AlgOfSize (G g) X.y (f i)⁻¹ := (hmul g (f i) (f i) (hf i) (hf i)).2.2.2.1
    rw [div_eq_mul_inv]
    exact (hmul (G g) (u a (f i)) (f i)⁻¹ h1 h2).2.1
  have hcard : Fintype.card (Fin n) ≤ G (G g) := by
    rw [Fintype.card_fin]
    exact hn.trans (hG.bLePow 2 g)
  exact (bGt.2.1 (indepInProof_4 X hX) (G (G g)) (Fin n)).2 (Matrix.of fun a i => u a (f i) / f i) hcard
    fun a i => hentry a i

private theorem unfoldInProof_2 {X : EtaleCoordinates} {g g' : ℕ} {Φ : Finset X.K} (h : g ≤ g')
    (hΦ : X.CharZeroCondition_2 g Φ) :
    X.CharZeroCondition_2 g' Φ :=
  ⟨⟨hΦ.1.1.trans h, fun x hx => algOfSize h (hΦ.1.2 x hx)⟩, hΦ.2.1, hΦ.2.2⟩

private theorem verticalLinearIndependentIff {G : ℕ → ℕ} (bGt : SizeCalculus.ModelCondition G) (X : EtaleCoordinates) {g : ℕ} (hX : X.CardNatAbsCondition g) :
    X.LinearIndependentCondition (G g) X.D := by
  refine ⟨X.vertical, ?_, fun a i => ?_⟩
  · rw [linearIndependent_iff']
    intro s c hc j hj
    have key : ∀ u : Finset (Fin X.s),
        (∑ i ∈ u, c i • X.D i) (X.T j) = ∑ i ∈ u, c i * X.D i (X.T j) := by
      intro u
      refine Finset.induction_on u (by simp) ?_
      intro a u ha ih
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih,
        Derivation.smul_apply, smul_eq_mul]
    have h := key s
    rw [hc, Finset.sum_eq_single j] at h
    · simpa [X.dual] using h.symm
    · intro i _ hij
      simp [X.dual, hij]
    · intro hjs
      exact absurd hj hjs
  · have hT := hX.size.2.2 i
    have hc := (bGt.1 (indepInProof_4 X hX) g (X.T i) (X.T i) hT hT).2.2.2.2.2
    rw [X.dual]
    split_ifs
    · have h1 := hc 1 (by simpa using Nat.one_le_two_pow)
      simp only [Int.cast_one] at h1
      exact h1
    · have h0 := hc 0 (by simp)
      simp only [Int.cast_zero] at h0
      exact h0

private theorem valueNeZero_528 {K : Type} [Field K] {z : PointImpl K ℚ} {w : Option Nat.Primes}
    {x : K} (hx : 0 < elimPadicNorm w (z.val x)) : x ∈ z.A ∧ x ≠ 0 := by
  have h0 : elimPadicNorm w (0 : ℚ) = 0 := by
    rw [← absoluteValueIdentity]
    exact map_zero _
  refine ⟨?_, ?_⟩
  · by_contra h
    rw [Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory.valueEqZero_148 z h, h0] at hx
    exact lt_irrefl 0 hx
  · rintro rfl
    rw [Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory.valueEqZero_2 z, h0] at hx
    exact lt_irrefl 0 hx

private theorem logBound_666 {logBoundSubmonoid logBoundSubmonoid_2 logBoundHcpos a bbImpl c ddImpl : ℝ} (hc : logBoundSubmonoid = c) (hcpos : 0 < c) (hΔ : 0 < logBoundHcpos)
    (hd : 0 < ddImpl) (ha : 0 ≤ a) (hb : 0 ≤ bbImpl) (hR : a * bbImpl = logBoundHcpos * c * ddImpl) (hle : bbImpl ≤ logBoundSubmonoid_2) :
    Real.log logBoundSubmonoid + Real.log logBoundHcpos ≤ Real.log logBoundSubmonoid_2 + Real.log a - Real.log ddImpl := by
  subst hc
  have hpos : 0 < a * bbImpl := by rw [hR]; positivity
  have ha' : 0 < a := lt_of_le_of_ne ha fun h => by
    rw [← h, zero_mul] at hpos; exact lt_irrefl 0 hpos
  have hb' : 0 < bbImpl := lt_of_le_of_ne hb fun h => by
    rw [← h, mul_zero] at hpos; exact lt_irrefl 0 hpos
  have h1 := congrArg Real.log hR
  rw [Real.log_mul ha'.ne' hb'.ne', Real.log_mul (by positivity) hd.ne',
    Real.log_mul hΔ.ne' hcpos.ne'] at h1
  have h2 := Real.log_le_log hb' hle
  linarith

theorem hGGBGt_2 : LiftHeightTransferCondition_5 := by
  classical
  intro G G' hGG' bGt values aevalEqPolynomial volume mulIdentity_31 split residueNeEval X E Φ b r g t D v J pNat_3 hΦ hbrImpl ht
    cidxInProof_2 hD hLawsIdentity hdmemInProof_3 hvt
  have hG : ValuationCondition G := hGG'.1
  have hle : ∀ k ≤ 99, G^[k] g ≤ G' g := fun k hk => (hG.powLeSize hk le_rfl).trans (hGG'.2 g)
  have hX : X.CardNatAbsCondition g := pNat_3.1
  have hDerivativeIdentity_2 : g ≤ G g := hG.bLePow 1 g
  have hg2 : g ≤ G (G g) := hG.bLePow 2 g
  have hLeRflIdentity_16 : X.IntermediateFieldValMaskMaskData (G g) (G (G g)) J := sizeDim hDerivativeIdentity_2 (hle 2 (by norm_num)) pNat_3
  have hs : X.s ≤ g := (Nat.le_add_left _ _).trans hX.card_le
  have hb : b ≤ g := by omega
  have hr : r ≤ g := by omega
  obtain ⟨Δ, hΔ, hOrder_18, hsplit⟩ := split X b r g t D v hX hbrImpl hD hLawsIdentity hdmemInProof_3 hvt
  have hValueNonneg_26 : X.z.val Δ ≠ 0 := ((values X (G g) J).2 hLeRflIdentity_16 Δ hOrder_18).1 hΔ
  refine ⟨X.z.val Δ, hValueNonneg_26, fun w => ?_⟩
  have castAddCard_2 : X.CharZeroCondition_2 (G g) Φ := unfoldInProof_2 hDerivativeIdentity_2 hΦ
  obtain ⟨hVolumeBGt, -⟩ := volume X E Φ (G g) (Fin X.s) X.D J hLeRflIdentity_16 castAddCard_2 (verticalLinearIndependentIff bGt X hX)
  obtain ⟨hPadicNorm_6, ⟨f, hf, hfne, hfDImpl⟩, -⟩ := hVolumeBGt w
  obtain ⟨hVolumeArithmetic, -⟩ := volume X E Φ (G g) (Fin r) v J hLeRflIdentity_16 castAddCard_2 (arithmeticInProof_55 hDerivativeIdentity_2 hdmemInProof_3)
  obtain ⟨-, -, hlev⟩ := hVolumeArithmetic w
  have hAlgOfSizeIdentity_11 : ∀ k, AlgOfSize g X.y (f k) := fun k => hΦ.1.2 _ (hf k).1
  obtain ⟨D', hHDInProof_2, hFderivIdentityIdentity_2⟩ := (mulIdentity_31 X g hX).1 f hAlgOfSizeIdentity_11 hfne
  obtain ⟨τ, B, hτ, hd1Impl, hDLtQ⟩ := residueNeEval X (G g) b J f D' t hLeRflIdentity_16 hHDInProof_2 hFderivIdentityIdentity_2
    (fun i => algOfSize hDerivativeIdentity_2 (hAlgOfSizeIdentity_11 i)) ht (fun k => algOfSize hDerivativeIdentity_2 (cidxInProof_2 k)) w
  have hAddBoundIdentity_14 : 2 ≤ G (G g) := by have := hG.addBound_4 (G g); omega
  have hHdmem : (0 : ℝ) < G (G g) := by exact_mod_cast (show 0 < G (G g) by omega)
  have hDPos : 0 < elimPadicNorm w (X.z.val (matrixDet_2 (D' ∘ B) τ)) := by
    rcases (valueNonneg_92 w (X.z.val (matrixDet_2 (D' ∘ B) τ))).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hd1Impl
      norm_num at hd1Impl
  have hdmem := valueNeZero_528 hDPos
  have hcpos : 0 < elimPadicNorm w (X.z.val (matrixDet_2 X.D f)) := hfDImpl ▸ hPadicNorm_6
  have hcmem := valueNeZero_528 hcpos
  have hInjectiveIdentity_10 : Function.Injective B := by
    intro a a' haaImpl
    by_contra hNeInProof
    apply hdmem.2
    unfold matrixDet_2
    exact Matrix.det_zero_of_row_eq hNeInProof
      (funext fun k => by simp only [Matrix.of_apply, Function.comp_apply, haaImpl])
  obtain ⟨B', hB'⟩ := hsplit f D' hHDInProof_2 B hInjectiveIdentity_10
  have hidImpl := hB' τ (fun a => (hτ a).1)
  have hKaehlerDifferentialIdentity : matrixDet_2 D τ ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_pow two_ne_zero] at hidImpl
    exact pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hΔ hfne) hdmem.2) hidImpl.symm
  have hAlgOfSizeIdentity_64 : AlgOfSize (G (G (G (G (G g))))) X.y (matrixDet_2 D τ) :=
    algOfSizeMatrixDet_2 hG bGt aevalEqPolynomial (sizeBound_2 hg2 hX) D (arithmeticInProof_55 hg2 hLawsIdentity) τ (hb.trans hg2)
      fun k => (hτ k).2
  have hAlgOfSizeIdentity_57 : AlgOfSize (G (G (G g))) X.y (matrixDet_2 v (f ∘ B')) :=
    algOfSizeMatrixDet_2 hG bGt aevalEqPolynomial hX v hdmemInProof_3 (f ∘ B') hr fun k => hAlgOfSizeIdentity_11 (B' k)
  have hamem : matrixDet_2 D τ ∈ X.z.A := pNat_3.2.2.2 _ (algOfSize (hle 5 (by norm_num)) hAlgOfSizeIdentity_64)
  have hElimMembership : matrixDet_2 v (f ∘ B') ∈ X.z.A :=
    pNat_3.2.2.2 _ (algOfSize (hle 3 (by norm_num)) hAlgOfSizeIdentity_57)
  have hAevalEqBy_11 : Δ ∈ X.z.A := pNat_3.2.2.2 _ (algOfSize (hle 1 (by norm_num)) hOrder_18)
  have hvalImpl := congrArg X.z.val hidImpl
  have coeffInProof_63 := X.z.A.mul_mem hAevalEqBy_11 hcmem.1
  rw [valuationEqUnder X.z (X.z.A.mul_mem hamem hElimMembership), valuationEqUnder X.z (X.z.A.mul_mem coeffInProof_63 hdmem.1),
    algebraMapInProof_2 X.z hamem hElimMembership, algebraMapInProof_2 X.z coeffInProof_63 hdmem.1, algebraMapInProof_2 X.z hAevalEqBy_11 hcmem.1] at hvalImpl
  have hR := congrArg (absoluteValueInProof w) hvalImpl
  simp only [map_pow, map_mul, absoluteValueIdentity] at hR
  have hR' := (sq_eq_sq₀ (mul_nonneg (valueNonneg_92 _ _) (valueNonneg_92 _ _))
    (mul_nonneg (mul_nonneg (valueNonneg_92 _ _) (valueNonneg_92 _ _)) (valueNonneg_92 _ _))).1 hR
  have hValuePos_39 : 0 < elimPadicNorm w (X.z.val Δ) := by simpa using (absoluteValueInProof w).pos hValueNonneg_26
  have hmainImpl := logBound_666 hfDImpl hcpos hValuePos_39 hDPos (valueNonneg_92 _ _) (valueNonneg_92 _ _) hR'
    (hlev (f ∘ B') fun k => hf (B' k))
  refine ⟨τ, hKaehlerDifferentialIdentity, fun k => ⟨(hτ k).1, algOfSize (hle 2 (by norm_num)) (hτ k).2⟩, ?_⟩
  have hLogEqBy : -Real.log (elimPadicNorm w (X.z.val (matrixDet_2 (D' ∘ B) τ))) ≤ Real.log (G (G g) : ℝ) := by
    have h := Real.log_nonneg hd1Impl
    rw [Real.log_mul hHdmem.ne' hDPos.ne'] at h
    linarith
  have hLogIdentity_410 : Real.log (G (G g) : ℝ) ≤ G (G g) :=
    (Real.log_le_sub_one_of_pos hHdmem).trans (by linarith)
  have hAddEqBy_188 : (G (G g) : ℝ) + G (G g) ≤ G' g := by
    exact_mod_cast (hG.add_memInProof (i := 2) (b := g) le_rfl le_rfl).trans (hle 3 (by norm_num))
  unfold logElim
  rcases w with _ | q
  · simp only [Option.elim]
    linarith
  · simp only [Option.elim]
    have hq1Impl : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have hI : (if ∃ k, elimPadicNorm (some q) (X.z.val (τ k)) ≠ 1 then Real.log (q : ℕ) else 0) ≤
        Real.log (q : ℕ) := by
      split_ifs <;> linarith
    have hE0 : 0 ≤ (if q ∈ E then Real.log (q : ℕ) else 0) := by split_ifs <;> linarith
    have hG0Impl : 0 ≤ (if (q : ℕ) ≤ G' g then (G' g : ℝ) else 0) := by split_ifs <;> positivity
    by_cases hqs : (q : ℕ) ≤ G (G g)
    · simp only [hqs.trans (hle 2 (by norm_num)), ↓reduceIte]
      have : Real.log (q : ℕ) ≤ Real.log (G (G g) : ℝ) :=
        Real.log_le_log (by exact_mod_cast q.2.pos) (by exact_mod_cast hqs)
      linarith
    · obtain ⟨hHunit_4, hunit⟩ := hDLtQ q rfl (by omega)
      have hLdNonneg : 0 ≤ Real.log (elimPadicNorm (some q) (X.z.val (matrixDet_2 (D' ∘ B) τ))) := Real.log_nonneg hHunit_4
      by_cases hCoeffEqPolynomial : q ∈ E
      · have : (if q ∈ E then Real.log (q : ℕ) else 0) = Real.log (q : ℕ) := by simp [hCoeffEqPolynomial]
        linarith
      · have hfu : ∀ i, elimPadicNorm (some q) (X.z.val (f i)) = 1 := fun i => (hf i).2 q rfl hCoeffEqPolynomial
        rcases hunit hfu with h | h
        · have h' := Real.log_le_log (by exact_mod_cast q.2.pos) (padicNormOneLtLe h)
          linarith
        · have : (if ∃ k, elimPadicNorm (some q) (X.z.val (τ k)) ≠ 1 then Real.log (q : ℕ) else 0) = 0 :=
            by simp [h]
          linarith

end Arithmetic.V.EffectiveLogDerivatives.IteratedDerivatives
