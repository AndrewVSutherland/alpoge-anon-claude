module
public import P.EffectiveVojtaInequality.IteratedDerivatives.LiftCondition2
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.EffectiveVojtaInequality.IteratedDerivatives.MvPolynomialIdentity

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.IteratedDerivatives
open AbcStatement Module Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field Arithmetic.V.UltrafilterLogDerivatives Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.EffectiveLogDerivatives.PlaceDeterminants
open Arithmetic.V.UltrafilterLogDerivatives.SubmoduleMatrixFrameData (matrixNeNatAbs existsSubalgebraAlgebraicIndependent ArithmeticCondition_75)
open Fintype (card)

private theorem boundedDegree {g g' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : Bounded g P) (hg : g ≤ g') :
    Bounded g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem algOfSize {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (h : AlgOfSize g y x) (hg : g ≤ g') : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, boundedDegree hb hg, he⟩

private theorem sizeBound_2 {X : EtaleCoordinates} {g g' : ℕ} (h : X.CardNatAbsCondition g) (hg : g ≤ g') : X.CardNatAbsCondition g' :=
  ⟨h.indep, h.base, h.top, h.card_le.trans hg, fun j => algOfSize (h.size.1 j) hg,
    fun l => algOfSize (h.size.2.1 l) hg, fun i => algOfSize (h.size.2.2 i) hg⟩

private theorem valueNonneg_2 (x : ℚ) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem sizeDim {X : EtaleCoordinates} {g g' e e' : ℕ} {J : ℝ} (h : X.IntermediateFieldValMaskMaskData g e J) (hg : g ≤ g') (he : e' ≤ e) :
    X.IntermediateFieldValMaskMaskData g' e' J := by
  obtain ⟨hs, ht, hslImpl, hgen⟩ := h
  have hJImpl : 0 ≤ J := (Nat.cast_nonneg e).trans hslImpl.1
  have hg' : (g : ℝ) ≤ g' := by exact_mod_cast hg
  have heImpl : (e' : ℝ) ≤ e := by exact_mod_cast he
  refine ⟨sizeBound_2 hs hg, ⟨fun l => (ht.1 l).trans (mul_le_mul_of_nonneg_right hg' hJImpl),
    fun i => (ht.2 i).trans (mul_le_mul_of_nonneg_right hg' hJImpl)⟩,
    ⟨heImpl.trans hslImpl.1, fun k => (mul_le_mul_of_nonneg_right heImpl (valueNonneg_2 _)).trans (hslImpl.2 k)⟩,
    fun f hf => hgen f (algOfSize hf he)⟩

private theorem unfoldInProof_2 {X : EtaleCoordinates} {g g' : ℕ} {Φ : Finset X.K} (h : X.CharZeroCondition_2 g Φ) (hg : g ≤ g') :
    X.CharZeroCondition_2 g' Φ :=
  ⟨⟨h.1.1.trans hg, fun x hx => algOfSize (h.1.2 x hx) hg⟩, h.2.1, h.2.2⟩

private theorem arithmeticInProof_55 {X : EtaleCoordinates} {g g' : ℕ} {κ : Type} {v : κ → Derivation ℚ X.K X.K}
    (h : X.LinearIndependentCondition g v) (hg : g ≤ g') : X.LinearIndependentCondition g' v :=
  ⟨h.1, h.2.1, fun a i => algOfSize (h.2.2 a i) hg⟩

private theorem valueEqZero_314 {K : Type} [Field K] [CharZero K] {s : Set (Derivation ℚ K K)} {x : K}
    (hs : ∀ d ∈ s, d x = 0) {d : Derivation ℚ K K} (hd : d ∈ Submodule.span K s) : d x = 0 := by
  induction hd using Submodule.span_induction with
  | mem d h => exact hs d h
  | zero => simp
  | add d e _ _ hd he => simp [hd, he]
  | smul c d _ hd => simp [hd]

private theorem hkillRange {X : EtaleCoordinates} {r g g' : ℕ} {v v' : Fin r → Derivation ℚ X.K X.K}
    (hspanImpl : Submodule.span X.K (Set.range v') = Submodule.span X.K (Set.range v)) (h : X.AlgebraicIndependentCondition g v')
    (hg : g ≤ g') : X.AlgebraicIndependentCondition g' v := by
  obtain ⟨b, t, hb, ht, heightLeFinrank, hkill⟩ := h
  refine ⟨b, t, hb, ht, fun k => algOfSize (heightLeFinrank k) hg, fun a k => ?_⟩
  refine valueEqZero_314 (s := Set.range v') ?_ ?_
  · rintro d ⟨c, rfl⟩
    exact hkill c k
  · rw [hspanImpl]
    exact Submodule.subset_span ⟨a, rfl⟩

private theorem rLeG {G : ℕ → ℕ} (hvol : EtaleCoordinatesPrimesCondition_4 G) {X : EtaleCoordinates} {E : Finset Nat.Primes}
    {Φ : Finset X.K} {g r : ℕ} {v : Fin r → Derivation ℚ X.K X.K} {J : ℝ} (hr : X.IntermediateFieldValMaskMaskData g (G g) J)
    (hΦ : X.CharZeroCondition_2 g Φ) (hvImpl : X.LinearIndependentCondition g v) : r ≤ g := by
  classical
  obtain ⟨f, hf, hdetImpl, -⟩ := ((hvol X E Φ g (Fin r) v J hr hΦ hvImpl).1 none).2.1
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hNeInProof
    apply hdetImpl
    unfold matrixDet_2
    exact Matrix.det_zero_of_column_eq hNeInProof (fun i => by simp [hab])
  calc r = (Finset.univ : Finset (Fin r)).card := by simp
    _ ≤ Φ.card := Finset.card_le_card_of_injOn f (fun a _ => (hf a).1) hinj.injOn
    _ ≤ g := hΦ.1.1

private theorem algOfSize_106 {G : ℕ → ℕ} (bGt : SizeCalculus.ModelCondition G) {X : EtaleCoordinates} {r k p : ℕ} (hX : X.CardNatAbsCondition p)
    (i : Fin (r + 1) → Fin X.s) (hdegImpl : (r + 1) * k ≤ p) (b : Fin (r + 1) → Fin k) :
    AlgOfSize (G p) X.y (existsSubalgebraAlgebraicIndependent (X.T ∘ i) b) := by
  classical
  let E : FieldCharZeroCharZeroQuotData := ⟨X.K, Fin X.m ⊕ Fin X.s, X.y, hX.indep⟩
  let f : Fin (r + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => (b j : ℕ)
  have hT : ∀ l, AlgOfSize p E.y ((X.T ∘ i) l) := fun l => hX.size.2.2 (i l)
  refine (bGt.2.1 E p (Fin (r + 1))).1 (X.T ∘ i) _ hT ⟨MvPolynomial.monomial f 1, 1, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [MvPolynomial.totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ (fun _ => rfl)]
    calc ∑ j, f j ≤ ∑ _j : Fin (r + 1), k := Finset.sum_le_sum fun j _ => by simp [f, (b j).isLt.le]
      _ = (r + 1) * k := by simp
      _ ≤ p := hdegImpl
  · rw [MvPolynomial.support_monomial]
    simp [Nat.one_le_two_pow]
  · simp
  · simp [Nat.one_le_two_pow]
  · simp
  · simp only [map_one, one_mul, MvPolynomial.aeval_monomial, map_one]
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [f, existsSubalgebraAlgebraicIndependent]

private theorem powNeZero_6 {G : ℕ → ℕ} (findInProof_6 : CharZeroDerivationCondition_24) (bGt : SizeCalculus.ModelCondition G) (hvalImpl : DerivationValuationCondition G)
    (findInProof_7 : EtaleCoordinatesDerivationCondition_5 G) {X : EtaleCoordinates} {r k p q : ℕ} {v : Fin r → Derivation ℚ X.K X.K} {i : Fin (r + 1) → Fin X.s}
    {J : ℝ} (inlInProof_58 : p ≤ G p) (hLe_147 : G p ≤ G (G p)) (hX : X.CardNatAbsCondition p) (hvImpl : X.LinearIndependentCondition p v) (hdegImpl : (r + 1) * k ≤ p)
    (hcard : k ^ (r + 1) ≤ G p) (hq : G (G (G p)) ≤ q) (findInProof_8 : G (G p) ≤ q) (hQBound_3 : q ≤ G q) (pNat_3 : X.IntermediateFieldValMaskMaskData q (G q) J)
    (hind : ArithmeticCondition_75 v (existsSubalgebraAlgebraicIndependent (k := k) (X.T ∘ i))) (y : (Fin (r + 1) → Fin k) → ℚ) (hy : y ≠ 0) :
    ∃ (m : ℕ) (a : Fin m → Fin r), m < k ^ (r + 1) ∧
      ∑ b, y b * X.z.val (matrixNeNatAbs (v ∘ a) (existsSubalgebraAlgebraicIndependent (X.T ∘ i) b)) ≠ 0 := by
  classical
  obtain ⟨mm, a, hmm, hdetImpl⟩ := findInProof_6 X.K r (Fin (r + 1) → Fin k) v (existsSubalgebraAlgebraicIndependent (X.T ∘ i)) hind
  have hCardinalEqCard : card (Fin (r + 1) → Fin k) = k ^ (r + 1) := by simp
  set M : Matrix (Fin (r + 1) → Fin k) (Fin (r + 1) → Fin k) X.K :=
    Matrix.of fun b l => matrixNeNatAbs (v ∘ a b) (existsSubalgebraAlgebraicIndependent (X.T ∘ i) l) with hMdefImpl
  let E : FieldCharZeroCharZeroQuotData := ⟨X.K, Fin X.m ⊕ Fin X.s, X.y, hX.indep⟩
  have hentry : ∀ b l, AlgOfSize (G (G p)) X.y (M b l) := by
    intro b l
    refine findInProof_7 X (G p) (mm b) (v ∘ a b) _ (sizeBound_2 hX inlInProof_58) ((hmm b).le.trans (hCardinalEqCard ▸ hcard)) ?_
      (algOfSize_106 bGt hX i hdegImpl l)
    intro c
    exact ⟨hvImpl.1 (a b c), fun j => algOfSize (hvImpl.2.2 _ _) inlInProof_58⟩
  have hAlgOfSizeIdentity_16 : AlgOfSize (G (G (G p))) X.y M.det :=
    (bGt.2.1 E (G (G p)) (Fin (r + 1) → Fin k)).2 M (by rw [hCardinalEqCard]; exact hcard.trans hLe_147) hentry
  have hDetDistinct : X.z.val M.det ≠ 0 :=
    (((hvalImpl X q J).2 pNat_3 M.det (algOfSize hAlgOfSizeIdentity_16 hq)).1) hdetImpl
  have hmem : ∀ b l, M b l ∈ X.z.A := fun b l =>
    pNat_3.2.2.2 _ (algOfSize (hentry b l) (findInProof_8.trans hQBound_3))
  rw [Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory.detEqMatrix X.z M hmem] at hDetDistinct
  have hNeInProof : (M.map X.z.val).mulVec y ≠ 0 := by
    intro h
    apply hy
    apply Matrix.mulVec_injective_of_det_ne_zero hDetDistinct
    rw [h, Matrix.mulVec_zero]
  obtain ⟨b, hb⟩ := Function.ne_iff.mp hNeInProof
  refine ⟨mm b, a b, by rw [← hCardinalEqCard]; exact hmm b, fun h => hb ?_⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hMdefImpl, Matrix.of_apply, Pi.zero_apply]
  rw [← h]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

private theorem addLePow_235 {G : ℕ → ℕ} (hG : ValuationCondition G) (g : ℕ) :
    G g + (g + 1) * (3 + (g + 1) * g) ≤ G^[7] g := by
  have hc : ∀ c ≤ 1000, ∀ i, 2 ≤ i → c ≤ G^[i] g := fun c hc i hi => hG.up (hc.trans (hG.powBoundInProof_7 g)) hi
  have h0 : g ≤ G^[2] g := hG.bLePow 2 g
  have h1 : g + 1 ≤ G^[3] g := hG.add_memInProof h0 (hc 1 (by norm_num) 2 le_rfl)
  have h2 : (g + 1) * g ≤ G^[4] g := hG.mulLeMax h1 (hG.up h0 (by norm_num))
  have h3 : 3 + (g + 1) * g ≤ G^[5] g := hG.add_memInProof (hc 3 (by norm_num) 4 (by norm_num)) h2
  have h4 : (g + 1) * (3 + (g + 1) * g) ≤ G^[6] g := hG.mulLeMax (hG.up h1 (by norm_num)) h3
  have h5 : G g ≤ G^[6] g := hG.up (i := 1) le_rfl (by norm_num)
  exact hG.add_memInProof h5 h4

private theorem factorialBoundPolynomialIdentityLe {G : ℕ → ℕ} (hG : ValuationCondition G) {g g₂ primesInProof_25 N : ℕ} (hg₂ : g₂ ≤ G^[7] g) (hPowIdentity_40 : primesInProof_25 = G^[6] g₂)
    (hN : N = 2 ^ G^[2] g₂ * (G primesInProof_25 + 1) + 1) : G^[N + 1] primesInProof_25 ≤ jump G g := by
  have hc : ∀ c ≤ 1000, ∀ i, 2 ≤ i → c ≤ G^[i] g := fun c hc i hi => hG.up (hc.trans (hG.powBoundInProof_7 g)) hi
  have a1 : G^[2] g₂ ≤ G^[9] g := hG.up (hG.powBoundInProof_32 2 hg₂) (by norm_num)
  have a2 : 2 ^ G^[2] g₂ ≤ G^[10] g := hG.powLeExp a1
  have a3 : primesInProof_25 ≤ G^[13] g := hPowIdentity_40 ▸ hG.up (hG.powBoundInProof_32 6 hg₂) (by norm_num)
  have a4Impl : G primesInProof_25 ≤ G^[14] g := hG.powBoundInProof_4 a3
  have ackBound_2 : G primesInProof_25 + 1 ≤ G^[15] g := hG.add_memInProof a4Impl (hc 1 (by norm_num) 14 (by norm_num))
  have ackBound_3 : 2 ^ G^[2] g₂ * (G primesInProof_25 + 1) ≤ G^[16] g := hG.mulLeMax (hG.up a2 (by norm_num)) ackBound_2
  have a7 : 2 ^ G^[2] g₂ * (G primesInProof_25 + 1) + 15 ≤ G^[17] g := hG.add_memInProof ackBound_3 (hc 15 (by norm_num) 16 (by norm_num))
  have hAddEqPow_7 : N + 1 + 13 = 2 ^ G^[2] g₂ * (G primesInProof_25 + 1) + 15 := by rw [hN]
  have ackBound_5 : N + 1 + 13 ≤ G^[99] g := hG.up (i := 17) (hAddEqPow_7.le.trans a7) (by norm_num)
  exact (hG.powBoundInProof_32 (N + 1) a3).trans (hG.powLeJump_2 ackBound_5)

theorem liftCondition_119 : LiftCondition_45 := by
  intro findInProof_6 G G' hGG' bGt hvalImpl hGGBGt_4 findInProof_7 comm indep small hGGBGt_3 order X E Φ r g v J pNat_3 hΦ hvImpl hEqInProof_42
  classical
  have hG : ValuationCondition G := hGG'.1
  have lamTop : ∀ b, jump G b ≤ G' b := fun b => by simpa using hGG'.2 b
  have hlift : Lift G G' := ClosedConditionDimCondition.lift (i := 0) hGG'
  have hJ' : (G' g : ℝ) ≤ J := pNat_3.2.2.1.1
  have hHliftIdentity : G g ≤ G' g := hlift.le (x := G g) (i := 1) le_rfl (by norm_num)
  have hDerivativeIdentity_2 : g + 2 ≤ G g := hG.addBound_4 g
  have hIdealEqBy : 0 < J := lt_of_lt_of_le (by exact_mod_cast (show 0 < G' g by omega)) hJ'
  obtain ⟨g₂, hg₂⟩ : ∃ g₂, g₂ = G g + (g + 1) * (3 + (g + 1) * g) := ⟨_, rfl⟩
  have hPowIdentity_628 : g₂ ≤ G^[7] g := hg₂ ▸ addLePow_235 hG g
  have hHmonoIdentity_4 : G g ≤ g₂ := by rw [hg₂]; omega
  have hlev : ∀ i ≤ 92, G^[i] g₂ ≤ G' g := fun i hi =>
    hlift.le (hG.powBoundInProof_32 i hPowIdentity_628) (by omega)
  obtain ⟨k, hkle, hk0Impl, finsuppSingle_53⟩ := small g₂
  obtain ⟨primesInProof_25, hPowIdentity_40⟩ : ∃ primesInProof_25, primesInProof_25 = G^[6] g₂ := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = 2 ^ G^[2] g₂ * (G primesInProof_25 + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = G^[N] primesInProof_25 := ⟨_, rfl⟩
  have logSc : G e ≤ G' g := by
    rw [he, ← Function.iterate_succ_apply' G N primesInProof_25]
    exact (factorialBoundPolynomialIdentityLe hG hPowIdentity_628 hPowIdentity_40 hN).trans (lamTop g)
  have hPowEqLeRfl_20 : ∀ j ≤ N, G^[j] primesInProof_25 ≤ e := fun j hj => he ▸ hG.powLeSize hj le_rfl
  have heG : e ≤ G e := (hG.valuationStrictBound_2 e).le
  have hPowIdentity_716 : ∀ j, g₂ ≤ G^[j] primesInProof_25 := fun j =>
    (hPowIdentity_40 ▸ hG.bLePow 6 g₂ : g₂ ≤ primesInProof_25).trans (hG.bLePow j primesInProof_25)
  have hPowIdentity_733 : ∀ j, G g ≤ G^[j] primesInProof_25 := fun j => hHmonoIdentity_4.trans (hPowIdentity_716 j)
  have hSubmoduleEqBy_6 : ∀ j, g ≤ G^[j] primesInProof_25 := fun j => (by omega : g ≤ G g).trans (hPowIdentity_733 j)
  have hgeImpl : g ≤ e := he ▸ hSubmoduleEqBy_6 N
  have hAppendEqBy : G g ≤ e := he ▸ hPowIdentity_733 N
  have hrgImpl : r ≤ g := rLeG hGGBGt_4 (E := E) (sizeDim pNat_3 le_rfl hHliftIdentity) hΦ hvImpl.1
  obtain ⟨v', hHkillIdentity, hspanImpl, hcomm, htrans⟩ := comm X r g e v J hgeImpl (sizeDim pNat_3 le_rfl logSc) hvImpl
  have hLamIdentity_30 : ∀ Φ', X.CharZeroCondition_2 e Φ' → Φ ⊆ Φ' → X.MatrixDetCondition_6 E Φ' v' (-(J / (g + 1))) :=
    fun Φ' h₁ h₂ => htrans E Φ' _ h₁ (hEqInProof_42 Φ' (unfoldInProof_2 h₁ (heG.trans logSc)) h₂)
  have hHzint : g₂ ≤ G g₂ := (hG.valuationStrictBound_2 g₂).le
  rcases indep X r (G g₂) k v' (sizeBound_2 pNat_3.1 ((by omega : g ≤ g₂).trans hHzint))
      (arithmeticInProof_55 hHkillIdentity (hHmonoIdentity_4.trans hHzint)) hkle with hint | ⟨i, hind⟩
  · exact hkillRange hspanImpl hint (hlev 2 (by norm_num))
  exfalso
  obtain ⟨y, hy0, hFind_11, hvan⟩ := finsuppSingle_53 X r v' i J
    (sizeDim pNat_3 (by omega) (hlev 1 (by norm_num))) (arithmeticInProof_55 hHkillIdentity hHmonoIdentity_4) hcomm
  have hk1Impl : k ≤ G^[1] g₂ := hkle
  have hr1 : r + 1 ≤ G^[1] g₂ := (by omega : r + 1 ≤ g₂).trans hHzint
  have hdegImpl : (r + 1) * k ≤ G^[2] g₂ := hG.mulLeMax hr1 hk1Impl
  have hpowImpl : k ^ (r + 1) ≤ G^[2] g₂ := hG.derivIdealSheafIterate_pow_le hk1Impl hr1
  have h2g : g ≤ G^[2] g₂ := (by omega : g ≤ g₂).trans (hG.bLePow 2 g₂)
  have hPowEqLeRfl_6 : g ≤ G^[5] g₂ := (by omega : g ≤ g₂).trans (hG.bLePow 5 g₂)
  obtain ⟨m₀, a₀, hm₀, hNeInProof⟩ := powNeZero_6 findInProof_6 bGt hvalImpl findInProof_7 (p := G^[2] g₂) (q := G^[5] g₂)
    (hG.valuationStrictBound_2 _).le (hG.1 (hG.valuationStrictBound_2 _).le) (sizeBound_2 pNat_3.1 h2g)
    (arithmeticInProof_55 hHkillIdentity (hHmonoIdentity_4.trans (hG.bLePow 2 g₂))) hdegImpl (hpowImpl.trans (hG.valuationStrictBound_2 _).le) le_rfl
    (hG.powLeSize (i := 4) (j := 5) (by norm_num) le_rfl) (hG.valuationStrictBound_2 _).le
    (sizeDim pNat_3 hPowEqLeRfl_6 (hlev 6 (by norm_num))) hind y hy0
  have hex : ∃ m, ∃ a : Fin m → Fin r, ∑ b, y b * X.z.val (matrixNeNatAbs (v' ∘ a) (existsSubalgebraAlgebraicIndependent (X.T ∘ i) b)) ≠ 0 :=
    ⟨m₀, a₀, hNeInProof⟩
  have hFindEqFindMin : Nat.find hex ≤ m₀ := Nat.find_min' hex ⟨a₀, hNeInProof⟩
  have hFindEqBy_3 : g₂ * k ≤ Nat.find hex := by
    by_contra h
    obtain ⟨a, ha⟩ := Nat.find_spec hex
    exact ha (hvan _ (not_le.mp h) a)
  have hFindIdentity_2 : Nat.find hex ≤ G^[2] g₂ := by omega
  have hFindEqBy : r + 1 + k + Nat.find hex ≤ primesInProof_25 := by
    have h₁ : r + 1 + k ≤ G^[2] g₂ := hG.add_memInProof hr1 hk1Impl
    have h₂ : r + 1 + k + Nat.find hex ≤ G^[3] g₂ := hG.add_memInProof h₁ hFindIdentity_2
    exact h₂.trans (hPowIdentity_40 ▸ hG.powLeSize (by norm_num) le_rfl)
  have hstepImpl : ∀ j ≤ N, ∃ Ψ : Finset X.K, X.CharZeroCondition_2 (G^[j] primesInProof_25) Ψ ∧ Φ ⊆ Ψ ∧
      X.integralIdentity E Φ v' + j * (J / 2 ^ Nat.find hex) ≤ X.integralIdentity E Ψ v' := by
    intro j
    induction j with
    | zero => intro _; exact ⟨Φ, unfoldInProof_2 hΦ (hSubmoduleEqBy_6 0), subset_rfl, by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨Ψ, hΨ, hsub, hFind_12⟩ := ih (by omega)
      have hPowEqBy_700 : G (G^[j] primesInProof_25) ≤ G' g := by
        rw [← Function.iterate_succ_apply' G j primesInProof_25]
        exact (hPowEqLeRfl_20 (j + 1) hj).trans (heG.trans logSc)
      obtain ⟨toAffinePoint_50, hMulLeLam, hsubImpl, hSphereMembership⟩ := order X E Ψ r (r + 1) k (Nat.find hex) (G^[j] primesInProof_25) v' i y
        (J / (g + 1)) g J (sizeDim pNat_3 (hSubmoduleEqBy_6 j) hPowEqBy_700) hΨ (arithmeticInProof_55 hHkillIdentity (hPowIdentity_733 j))
        (hFindEqBy.trans (hG.bLePow j primesInProof_25)) (fun l => pNat_3.2.1.2 l)
        (hLamIdentity_30 Ψ (unfoldInProof_2 hΨ (hPowEqLeRfl_20 j (by omega))) hsub) hFind_11
        (fun l hl a => by
          by_contra h
          exact Nat.find_min hex hl ⟨a, h⟩) (Nat.find_spec hex)
      refine ⟨toAffinePoint_50, by rw [Function.iterate_succ_apply']; exact hMulLeLam, hsub.trans hsubImpl, ?_⟩
      set m := Nat.find hex
      have hcoordEach : (g₂ : ℝ) * k ≤ m := by exact_mod_cast hFindEqBy_3
      have NumberFieldLamCondition : ((g : ℝ) + 1) * (3 + (g + 1) * g) ≤ g₂ := by rw [hg₂]; push_cast; linarith
      have hscalarImpl : (r : ℝ) ≤ g := by exact_mod_cast hrgImpl
      have FrameCondition_2 : (1 : ℝ) ≤ k := by exact_mod_cast hk0Impl
      have CardMvPolynomialCondition_2 : (G (G^[j] primesInProof_25) : ℝ) ≤ J := (by exact_mod_cast hPowEqBy_700 : (G (G^[j] primesInProof_25) : ℝ) ≤ G' g).trans hJ'
      have hg1 : (0 : ℝ) < g + 1 := by positivity
      have hA : (3 + (g + 1) * g) * k * J ≤ m * (J / (g + 1)) := by
        rw [← mul_div_assoc, le_div_iff₀ hg1]
        have h₁ := mul_le_mul_of_nonneg_right NumberFieldLamCondition (by positivity : (0 : ℝ) ≤ k * J)
        have h₂ := mul_le_mul_of_nonneg_right hcoordEach hIdealEqBy.le
        linarith
      have hB : (k : ℝ) * (1 + ((r + 1 : ℕ) : ℝ) * g) * J ≤ k * (1 + (g + 1) * g) * J := by
        push_cast
        have : ((r : ℝ) + 1) * g ≤ (g + 1) * g := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have hKLeJ : (0 : ℝ) ≤ k * J := by positivity
        have h₃ := mul_le_mul_of_nonneg_left this hKLeJ
        linarith
      have hKLeJ : J ≤ (k : ℝ) * J := le_mul_of_one_le_left hIdealEqBy.le FrameCondition_2
      have hΔ : J ≤ 2 ^ m * (X.integralIdentity E toAffinePoint_50 v' - X.integralIdentity E Ψ v') := by linarith
      have hValueNeZero_15 : J / 2 ^ m ≤ X.integralIdentity E toAffinePoint_50 v' - X.integralIdentity E Ψ v' := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      push_cast
      linarith
  obtain ⟨Ψ, hΨ, hsub, hFind_12⟩ := hstepImpl N le_rfl
  have hSubmoduleMatrixIdentity_7 : X.CharZeroCondition_2 e Ψ := he ▸ hΨ
  have hupImpl := hGGBGt_3 X E Ψ r e v' (-(J / (g + 1))) J (sizeDim pNat_3 hgeImpl logSc) hSubmoduleMatrixIdentity_7
    (arithmeticInProof_55 hHkillIdentity hAppendEqBy) (hLamIdentity_30 Ψ hSubmoduleMatrixIdentity_7 hsub)
  have hFind_10 : G primesInProof_25 ≤ G' g := hPowIdentity_40 ▸ hlev 7 (by norm_num)
  have hlowImpl := (hGGBGt_4 X E Φ primesInProof_25 (Fin r) v' J (sizeDim pNat_3 (hSubmoduleEqBy_6 0) hFind_10) (unfoldInProof_2 hΦ (hSubmoduleEqBy_6 0))
    (arithmeticInProof_55 hHkillIdentity (hPowIdentity_733 0))).2.2.1
  set m := Nat.find hex
  have hOneLeMul_4 : (G r : ℝ) ≤ J := (by exact_mod_cast (hG.1 hrgImpl).trans hHliftIdentity : (G r : ℝ) ≤ G' g).trans hJ'
  have hAddEqBy_89 : (r : ℝ) * -(J / (g + 1)) ≤ 0 := by
    have : 0 ≤ J / (g + 1) := by positivity
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg r) (neg_nonpos.mpr this)
  have hLowIdentity_3 := (abs_le.mp hlowImpl).1
  have ht : 0 < J / 2 ^ m := by positivity
  have hMulLtN : (2 : ℝ) ^ m * (J / 2 ^ m) = J := by field_simp
  have hpmImpl : (2 : ℝ) ^ m ≤ 2 ^ G^[2] g₂ := pow_le_pow_right₀ (by norm_num) hFindIdentity_2
  have hN' : (2 : ℝ) ^ m * (G primesInProof_25 + 1) + 1 ≤ N := by
    rw [hN]
    push_cast
    have : (0 : ℝ) ≤ G primesInProof_25 + 1 := by positivity
    gcongr
  have h₁ := mul_le_mul_of_nonneg_right hN' ht.le
  have h₂ : (2 : ℝ) ^ m * (G primesInProof_25 + 1) * (J / 2 ^ m) = (G primesInProof_25 + 1) * J := by
    calc (2 : ℝ) ^ m * (G primesInProof_25 + 1) * (J / 2 ^ m) = (G primesInProof_25 + 1) * ((2 : ℝ) ^ m * (J / 2 ^ m)) := by ring
      _ = (G primesInProof_25 + 1) * J := by rw [hMulLtN]
  linarith

end Arithmetic.V.EffectiveLogDerivatives.IteratedDerivatives
