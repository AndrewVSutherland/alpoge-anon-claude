module
public import P.EffectiveVojtaInequality.IteratedDerivatives.LiftCondition2
public import P.EffectiveVojtaInequality.IteratedDerivatives.Arithmetic2
public import P.EffectiveVojtaInequality.IteratedDerivatives.SupportPrimes
public import P.EffectiveVojtaInequality.IteratedDerivatives.FinrankFinrankPos
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.EffectiveVojtaInequality.IteratedDerivatives.MvPolynomialIdentity

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.IteratedDerivatives
open AbcStatement Module MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field Arithmetic.V.UltrafilterLogDerivatives Arithmetic.V.UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition Arithmetic.V.SpaceAnalyticAtCondition
open Arithmetic.V.UltrafilterLogDerivatives.DerivationCondition_2.MatrixDetNumberFieldCondition
open Fintype (card)

private theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded g P) (hg : g ≤ g') :
    Bounded g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : AlgOfSize g y x)
    (hg : g ≤ g') : AlgOfSize g' y x := by
  obtain ⟨H, h0, hb, he⟩ := h
  exact ⟨H, h0, boundedDegree hb hg, he⟩

private theorem quotOfSize {τ K : Type} [CommRing K] {w : τ → K} {x : K} {g g' : ℕ} (h : QuotOfSize g w x)
    (hg : g ≤ g') : QuotOfSize g' w x := by
  obtain ⟨a, b, ha, hb, h0, he⟩ := h
  exact ⟨a, b, boundedDegree ha hg, boundedDegree hb hg, h0, he⟩

private theorem exceptionalIff {σ A K : Type} [CommRing A] [CommRing K] (f : A →+* K)
    (hf : Function.Injective f) (e : ℕ) (t : σ → A) : Exceptional e (fun i => f (t i)) ↔ Exceptional e t := by
  have key : ∀ H : MvPolynomial σ ℤ, aeval (fun i => f (t i)) H = f (aeval t H) := fun H => by
    induction H using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p n hp => simp [hp]
  constructor
  · rintro ⟨H, h0, hb, he⟩
    exact ⟨H, h0, hb, hf (by rw [← key, he, map_zero])⟩
  · rintro ⟨H, h0, hb, he⟩
    exact ⟨H, h0, hb, by rw [key, he, map_zero]⟩

private theorem algOfSizeIff_2 {τ A K : Type} [CommRing A] [CommRing K] (f : A →+* K)
    (hf : Function.Injective f) (g : ℕ) (y : τ → A) (x : A) :
    AlgOfSize g (fun i => f (y i)) (f x) ↔ AlgOfSize g y x := by
  unfold AlgOfSize
  rw [← exceptionalIff f hf]
  have : (fun o : Option τ => o.elim (f x) fun i => f (y i)) = fun o => f (o.elim x y) := by
    funext o; cases o <;> rfl
  rw [this]

private theorem algebraicIndependentElim_6 {K : Type} [Field K] [CharZero K] (κ : IntermediateField ℚ K) {ι ι' : Type} {u : ι → K}
    {v : ι' → K} (hu : AlgebraicIndependent ℚ u) (hULeLam : ∀ i, u i ∈ κ) (hvImpl : AlgebraicIndependent κ v) :
    AlgebraicIndependent ℚ (Sum.elim u v) := by
  have h := hu.sumElim_of_tower (S := κ) (y := v) (by rintro _ ⟨i, rfl⟩; exact ⟨⟨u i, hULeLam i⟩, rfl⟩) hvImpl
  have h' := h.comp (Equiv.sumComm ι ι') (Equiv.injective _)
  convert h' using 1
  funext i
  cases i <;> rfl

private def pointInProof_10 {K : Type} [Field K] [CharZero K] (A : IntermediateField ℚ K) (z : PointImpl K ℚ) : PointImpl A ℚ where
  A := z.A.comap (A.val : A →+* K)
  φ := z.φ.comp (((A.val : A →+* K).comp (z.A.comap (A.val : A →+* K)).subtype).codRestrict z.A fun x => x.2)

private theorem pointIdentity_11 {K : Type} [Field K] [CharZero K] (A : IntermediateField ℚ K) (z : PointImpl K ℚ) (x : A) :
    (pointInProof_10 A z).val x = z.val x := by
  classical
  unfold PointImpl.val
  by_cases h : (x : K) ∈ z.A
  · have h' : x ∈ (pointInProof_10 A z).A := h
    simp only [h, h', ↓reduceDIte]
    rfl
  · have h' : x ∉ (pointInProof_10 A z).A := h
    simp only [h, h', ↓reduceDIte]

private theorem primesDistinct_2 (idealNeZero : FinitePlacePrimesCondition) {x : ℚ} (hx : x ≠ 0) :
    {q : Nat.Primes | elimPadicNorm (some q) x ≠ 1}.Finite := by
  obtain ⟨e, he⟩ := idealNeZero
  have h : (Function.mulSupport fun w : NumberField.FinitePlace ℚ => w x).Finite :=
    NumberField.FinitePlace.hasFiniteMulSupport hx
  have hsetImpl : {q : Nat.Primes | elimPadicNorm (some q) x ≠ 1} =
      e.symm ⁻¹' Function.mulSupport fun w : NumberField.FinitePlace ℚ => w x := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.mem_mulSupport, (he (e.symm q)).2 x,
      Equiv.apply_symm_apply]
  rw [hsetImpl]
  exact h.preimage e.symm.injective.injOn

private theorem sizeBound_2 {X : EtaleCoordinates} {g g' : ℕ} (h : X.CardNatAbsCondition g) (hg : g ≤ g') : X.CardNatAbsCondition g' :=
  ⟨h.indep, h.base, h.top, h.card_le.trans hg, fun j => algOfSize (h.size.1 j) hg,
    fun l => algOfSize (h.size.2.1 l) hg, fun i => algOfSize (h.size.2.2 i) hg⟩

private theorem arithmeticOne {σ : Type} {e e' : ℕ} {r r' : ℝ} {t : σ → ℚ} (h : MvPolynomialAevalCondition_2 e r t) (he : e ≤ e')
    (hr : r ≤ r') : MvPolynomialAevalCondition_2 e' r' t := by
  obtain ⟨H, h0, hd, hc, hz⟩ := h
  exact ⟨H, h0, hd.trans he, fun α => (hc α).trans hr, hz⟩

private theorem prodIdentityEqIsHomogeneous {G : ℕ → ℕ} (hG : ValuationCondition G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans ((iterateSuccPos G hG).2.2.2.1 i j b b hij le_rfl)

private theorem addLeMax_8 {G : ℕ → ℕ} (hG : ValuationCondition G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b :=
  ((iterateSuccPos G hG).2.2.2.2.1 i b x y hx hy).1

private theorem mulLeMax_6 {G : ℕ → ℕ} (hG : ValuationCondition G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x * y ≤ G^[i + 1] b :=
  ((iterateSuccPos G hG).2.2.2.2.1 i b x y hx hy).2.1

private theorem powLeMax_14 {G : ℕ → ℕ} (hG : ValuationCondition G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x ^ y ≤ G^[i + 1] b :=
  ((iterateSuccPos G hG).2.2.2.2.1 i b x y hx hy).2.2.1

private theorem valuationConditionHk {G G' : ℕ → ℕ} (hclosedInProof_2 : EtaleCoordinatesValuationCondition) (hV : Arithmetic.V.EffectiveLogDerivatives.DerivationValuationCondition G) (hL : Lift G G')
    {X : EtaleCoordinates} {g : ℕ} {J : ℝ} (hd : X.DisjointSubgroupEquivCondition G' g J) {k matrixGeneralLinearGroup_2 : ℕ} (hk : k ≤ 95) (hg : g ≤ matrixGeneralLinearGroup_2)
    (hMulBound_24 : matrixGeneralLinearGroup_2 ≤ G^[k] g) : X.IntermediateFieldValMaskMaskData matrixGeneralLinearGroup_2 (G matrixGeneralLinearGroup_2) J := by
  have hG := hL.1
  have hAlgebraMapIdentity_8 := iterateSuccPos G hG
  have hd' : X.DisjointSubgroupEquivCondition G (G matrixGeneralLinearGroup_2) J := by
    refine hclosedInProof_2 G G' X g (G matrixGeneralLinearGroup_2) (k + 1) J hG ?_ ?_ ?_ hd
    · exact hg.trans (hAlgebraMapIdentity_8.1 matrixGeneralLinearGroup_2).le
    · rw [Function.iterate_succ_apply']
      exact hG.1 hMulBound_24
    · intro b _
      exact (hAlgebraMapIdentity_8.2.2.2.1 (k + 1 + 3) 99 b b (by omega) le_rfl).trans (hL.2 b)
  obtain ⟨-, -, toNatInProof_17, hgen⟩ := (hV X (G matrixGeneralLinearGroup_2) J).1 hd'
  obtain ⟨hsize, hLogIdentity_43, -⟩ := hd
  have hJImpl : 0 ≤ J := le_trans (Nat.cast_nonneg _) toNatInProof_17.1
  refine ⟨sizeBound_2 hsize hg, ⟨fun l => ?_, fun i => ?_⟩, toNatInProof_17, hgen⟩
  · exact (hLogIdentity_43.1 l).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hg) hJImpl)
  · exact (hLogIdentity_43.2 i).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hg) hJImpl)

private theorem injectiveElim_4 (m s : ℕ) : Function.Injective
    (fun o : Option (Fin m ⊕ Fin s) => o.elim (Sum.inl none) (Sum.elim (fun i => Sum.inl (some i)) Sum.inr) :
      Option (Fin m ⊕ Fin s) → Option (Fin m) ⊕ Fin s) := by
  rintro (_ | (i | i)) (_ | (i' | i')) h <;> simp_all

private theorem addBound_705 {a S M J p g₂ γ : ℝ} (ha : 0 ≤ a) (hp1 : 1 ≤ p) (hJ0Impl : 0 ≤ J)
    (hLogBound : 3 * p * p * a ≤ M) (hMulBound_63 : 3 * p * a ≤ g₂) (hValuePos_55 : 0 < g₂) (hSM : S * M ≤ γ * J) (hγ : γ ≤ p)
    (hMPos : 0 < M) (hMJ : M ≤ J) : a * (1 + 1 / g₂ * J + S) ≤ J / p := by
  have hp : 0 < p := by linarith
  have t1 : a * p * 3 ≤ J := by nlinarith [mul_nonneg ha hp.le]
  have t2 : a * (1 / g₂ * J) * p * 3 ≤ J := by
    have e : a * (1 / g₂ * J) * p * 3 = (3 * p * a) / g₂ * J := by field_simp
    rw [e]
    exact mul_le_of_le_one_left hJ0Impl ((div_le_one hValuePos_55).2 hMulBound_63)
  have t3Impl : a * S * p * 3 ≤ J := by
    have k1Impl : 3 * a * p * (S * M) ≤ 3 * a * p * (γ * J) :=
      mul_le_mul_of_nonneg_left hSM (by positivity)
    have k2Impl : 3 * a * p * (γ * J) ≤ 3 * a * p * (p * J) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hγ hJ0Impl) (by positivity)
    have k3 : 3 * a * p * (p * J) ≤ M * J := by nlinarith
    have : a * S * p * 3 * M ≤ J * M := by nlinarith
    exact le_of_mul_le_mul_right this hMPos
  rw [le_div_iff₀ hp]
  nlinarith

theorem valuationConditionHsize : LiftHeightTransferCondition_4 := by
  intro hclosedInProof_2 hDE hRMembership logHeightInProof_11 G G' hL hS hV hC hRP hAevalNeZero_5 X b g t D J τ algebraMapInProof_156 hind cidxInProof_2 hD hτ
  classical
  have hG : ValuationCondition G := hL.1
  have hAlgebraMapIdentity_8 := iterateSuccPos G hG
  obtain ⟨hsize, hLogIdentity_43, g', hg', toNatInProof_17, hswapInProof⟩ := id algebraMapInProof_156
  have hJ0Impl : (0 : ℝ) ≤ J := le_trans (Nat.cast_nonneg _) toNatInProof_17.1
  have hAlgebraMapDistinct_5 : ∀ w k, τ w k ≠ 0 := by
    intro w k h
    apply (hτ w).1
    unfold matrixDet_2
    exact Matrix.det_eq_zero_of_column_eq_zero k fun a => by simp [h]
  rcases Nat.eq_zero_or_pos b with rfl | hb0Impl
  · have h0 : ∀ w, logElim X D (τ w) w = 0 := by
      intro w
      have h1 : matrixDet_2 D (τ w) = 1 := by
        unfold matrixDet_2
        exact Matrix.det_isEmpty
      cases w <;> simp [logElim, h1, Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory.valuationEqOne, elimPadicNorm]
    simp only [h0]
    refine ⟨by simp, ?_⟩
    rw [finsum_zero]
    positivity
  have hc2Impl : X.m + X.s + card X.γ + card X.ι + X.s ≤ g := by simpa [Fintype.card_sum] using hsize.card_le
  have hbs : b ≤ X.s := by
    have h1 := hind.cardinalMk_le_trdeg
    rw [← X.basis.cardinalMk_eq_trdeg] at h1
    simpa using h1
  have hgg' : g ≤ g' := hg'
  let subalgebraInProof_4 : FieldCharZeroCharZeroQuotData := { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := hsize.indep }
  have hPowBound_83 : ∀ k, X.c k ∈ X.κ := fun k => by
    rw [hsize.base]
    exact IntermediateField.subset_adjoin ℚ _ ⟨k, rfl⟩
  let adjoinRootRoot : Fin X.m ⊕ Fin b → X.K := Sum.elim (X.c ∘ X.j) t
  have hIsIntegralIdentity : AlgebraicIndependent ℚ adjoinRootRoot :=
    algebraicIndependentElim_6 X.κ (by exact hsize.indep.comp Sum.inl Sum.inl_injective) (fun i => hPowBound_83 _) hind
  let E1Impl : FieldCharZeroCharZeroQuotData := { K := X.K, τ := Fin X.m ⊕ Fin b, y := adjoinRootRoot, indep := hIsIntegralIdentity }
  have hFamEqBy_9 : ∀ x : X.K, AlgOfSize g X.y x → subalgebraInProof_4.FamImpl g (fun o : Option (Fin X.m ⊕ Fin b) => o.elim x adjoinRootRoot) := by
    intro x hx
    refine ⟨?_, ?_, ?_⟩
    · show card (Fin X.m ⊕ Fin X.s) ≤ g
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega
    · simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
      omega
    · rintro (_ | (i | i))
      · exact hx
      · exact hsize.size.1 _
      · exact cidxInProof_2 i
  have hcKImpl : ∀ k, AlgOfSize (G g) adjoinRootRoot (X.c k) := by
    intro k
    apply hS.2.2.1 subalgebraInProof_4 g (Option (Fin X.m ⊕ Fin b)) _ (hFamEqBy_9 _ (hsize.size.1 k))
    intro hz
    have hu : AlgebraicIndependent ℚ (fun o : Option (Fin X.m) => o.elim (X.c k) (X.c ∘ X.j)) := by
      have := hz.comp (fun o : Option (Fin X.m) => o.map Sum.inl) (Option.map_injective Sum.inl_injective)
      convert this using 1
      funext o
      cases o <;> rfl
    have hallImpl := algebraicIndependentElim_6 X.κ hu (by rintro (_ | i) <;> exact hPowBound_83 _) X.basis.1
    obtain ⟨H, h0, -, he⟩ := hsize.size.1 k
    have hAlgebraMapEqBy_5 := hallImpl.comp _ (injectiveElim_4 X.m X.s)
    have hcomp : (Sum.elim (fun o : Option (Fin X.m) => o.elim (X.c k) (X.c ∘ X.j)) X.T) ∘
        (fun o : Option (Fin X.m ⊕ Fin X.s) => o.elim (Sum.inl none) (Sum.elim (fun i => Sum.inl (some i)) Sum.inr)) =
        fun o : Option (Fin X.m ⊕ Fin X.s) => o.elim (X.c k) X.y := by
      funext o
      rcases o with _ | (i | i) <;> rfl
    rw [hcomp] at hAlgebraMapEqBy_5
    have hZImpl : AlgebraicIndependent ℤ (fun o : Option (Fin X.m ⊕ Fin X.s) => o.elim (X.c k) X.y) :=
      hAlgebraMapEqBy_5.restrictScalars (R := ℤ) (by exact Int.cast_injective)
    exact h0 ((algebraicIndependent_iff.1 hZImpl) H he)
  have htKImpl : ∀ k, AlgOfSize (G g) adjoinRootRoot (t k) := by
    intro k
    apply hS.2.2.1 subalgebraInProof_4 g (Option (Fin X.m ⊕ Fin b)) _ (hFamEqBy_9 _ (cidxInProof_2 k))
    intro hz
    exact absurd (hz.injective (a₁ := none) (a₂ := some (Sum.inr k)) rfl) (by simp)

  have hgenericImage : gen (Sum.elim X.c t) = intermediateFieldInProof_19 X.κ t := by
    unfold gen intermediateFieldInProof_19
    rw [Set.Sum.elim_range, IntermediateField.adjoin_union, hsize.base]
  have hNormLeX : ∀ x : X.K, x ∈ intermediateFieldInProof_19 X.κ t → AlgOfSize g X.y x → AlgOfSize (G (G g)) adjoinRootRoot x := by
    intro x hxA hx
    have hq := hS.2.2.2.2.1 subalgebraInProof_4 g (X.γ ⊕ Fin b) (Sum.elim X.c t) x
      ⟨by show card (Fin X.m ⊕ Fin X.s) ≤ g; simp only [Fintype.card_sum, Fintype.card_fin]; omega,
        by simp only [Fintype.card_sum, Fintype.card_fin]; omega,
        by rintro (k | k); exacts [hsize.size.1 k, cidxInProof_2 k]⟩ hx (hgenericImage ▸ hxA)
    exact (hS.2.1 E1Impl (G g) (X.γ ⊕ Fin b)).1 (Sum.elim X.c t) x
      (by rintro (k | k); exacts [hcKImpl k, htKImpl k]) hq
  let A := intermediateFieldInProof_19 X.κ t
  have : CharZero A := (A.val : A →+* X.K).charZero
  let κ' := X.κ.comap A.val
  let t' : Fin b → A := fun k => ⟨t k, intermediateFieldMembership_6 X.κ t k⟩
  have htop : IntermediateField.adjoin κ' (Set.range t') = ⊤ := intermediateFieldEqTop_25 X.κ t
  have linearIndependentInProof_55 : AlgebraicIndependent κ' t' := algebraicIndependentGtIntermediate X.κ t hind
  have halg : Algebra.IsAlgebraic (Algebra.adjoin κ' (Set.range t')) A := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, htop, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  have hbasis : IsTranscendenceBasis κ' t' := (linearIndependentInProof_55.isTranscendenceBasis_iff_isAlgebraic).2 halg
  obtain ⟨D', isLeftInProof_7, hSpanGtWithLp⟩ := hDE A κ' b t' hbasis
  have hres : ∀ a (x : A), ((D' a x : A) : X.K) = D a (x : X.K) :=
    hRMembership A X.K (A.val : A →+* X.K) κ' X.κ b t' D' D hbasis (fun _ hx => hx) ⟨isLeftInProof_7, hSpanGtWithLp⟩ hD
  have differentiableOnEqExp : ∀ u : Fin b → A, ((matrixDet_2 D' u : A) : X.K) = matrixDet_2 D fun k => (u k : X.K) := by
    intro u
    unfold matrixDet_2
    rw [show ((Matrix.det (Matrix.of fun a i => D' a (u i) / u i) : A) : X.K) =
      (A.val : A →+* X.K) (Matrix.det (Matrix.of fun a i => D' a (u i) / u i)) from rfl, RingHom.map_det]
    congr 1
    ext a i
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_div₀]
    exact congrArg₂ (· / ·) (hres a (u i)) rfl
  have hAlgebraMapIdentity_145 : ∀ {ι : Type} (u : ι → A) (x : A), x ∈ gen u ↔ (x : X.K) ∈ gen (fun i => (u i : X.K)) := by
    intro ι u x
    have hmapImpl : (gen u).map A.val = gen (fun i => (u i : X.K)) := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      rfl
    rw [← hmapImpl, IntermediateField.mem_map]
    constructor
    · intro hx
      exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      rwa [← Subtype.ext hyx]
  let c' : X.γ → A := fun k => ⟨X.c k, (le_sup_left : X.κ ≤ A) (hPowBound_83 k)⟩
  have hbase : κ' = gen c' := by
    ext x
    rw [hAlgebraMapIdentity_145]
    change (x : X.K) ∈ X.κ ↔ _
    rw [hsize.base]
  let Y : FieldCharZeroCharZeroContractionData :=
    { K := A, κ := κ'
      contractionInProof := ⟨Finset.univ.image c', by rw [hbase, Finset.coe_image, Finset.coe_univ, Set.image_univ]⟩
      fg := ⟨Finset.univ.image t', by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, htop]⟩
      s := b, T := t', basis := hbasis, D := D', vertical := isLeftInProof_7, dual := hSpanGtWithLp }
  let y' : Fin X.m ⊕ Fin b → A := Sum.elim (c' ∘ X.j) t'
  have heightLeFinrank : ∀ n (x : A), AlgOfSize n y' x ↔ AlgOfSize n adjoinRootRoot (x : X.K) := by
    intro n x
    rw [← algOfSizeIff_2 (A.val : A →+* X.K) (A.val : A →+* X.K).injective n y' x]
    have hy : (fun i => (A.val : A →+* X.K) (y' i)) = adjoinRootRoot := by
      funext i
      rcases i with i | i <;> rfl
    rw [hy]
    rfl
  have hL1Impl : g ≤ G g := (hAlgebraMapIdentity_8.1 g).le
  have h2g : g + g ≤ G^[2] g := prodIdentityEqIsHomogeneous hG (addLeMax_8 hG (i := 0) le_rfl le_rfl) (by norm_num)
  have hPowEqLeRfl_3 : G g ≤ G^[2] g := prodIdentityEqIsHomogeneous hG (i := 1) le_rfl (by norm_num)
  have hSizedIdentity_2 : SizedImpl (G^[2] g) Y y' c' t' :=
    { indep := by
        apply AlgebraicIndependent.of_comp A.val
        convert hIsIntegralIdentity using 1
        funext i
        rcases i with i | i <;> rfl
      base := hbase
      top := by
        refine eq_top_iff.2 fun x _ => (hAlgebraMapIdentity_145 _ x).2 ?_
        have h1 : (fun i => ((Sum.elim c' t' i : A) : X.K)) = Sum.elim X.c t := by
          funext i
          rcases i with i | i <;> rfl
        rw [h1, hgenericImage]
        exact x.2
      card_le := by
        show card (Fin X.m ⊕ Fin b) + card X.γ + card (Fin b) + b ≤ G^[2] g
        simp only [Fintype.card_sum, Fintype.card_fin]
        omega
      size := ⟨fun k => (heightLeFinrank _ _).2 (algOfSize (hcKImpl k) hPowEqLeRfl_3),
        fun l => (heightLeFinrank _ _).2 (algOfSize (htKImpl l) hPowEqLeRfl_3), fun i => (heightLeFinrank _ _).2 (algOfSize (htKImpl i) hPowEqLeRfl_3)⟩ }

  have hg3 : g ≤ G^[3] g := prodIdentityEqIsHomogeneous hG (i := 0) le_rfl (by norm_num)
  have hPowBound_78 : g ≤ G^[4] g := prodIdentityEqIsHomogeneous hG (i := 0) le_rfl (by norm_num)
  have hPowEqLeRfl_2 : G g ≤ G^[3] g := prodIdentityEqIsHomogeneous hG (i := 1) le_rfl (by norm_num)
  have hback : ∀ x : A, AlgOfSize (G^[3] g) adjoinRootRoot (x : X.K) → AlgOfSize (G^[5] g) X.y (x : X.K) := by
    intro x hx
    have hq := hS.2.2.2.2.1 E1Impl (G^[3] g) (X.γ ⊕ Fin b) (Sum.elim X.c t) (x : X.K)
      ⟨by show card (Fin X.m ⊕ Fin b) ≤ G^[3] g; simp only [Fintype.card_sum, Fintype.card_fin]; omega,
        by simp only [Fintype.card_sum, Fintype.card_fin]; omega,
        by rintro (k | k); exacts [algOfSize (hcKImpl k) hPowEqLeRfl_2, algOfSize (htKImpl k) hPowEqLeRfl_2]⟩ hx
        (by rw [hgenericImage]; exact x.2)
    exact (hS.2.1 subalgebraInProof_4 (G^[4] g) (X.γ ⊕ Fin b)).1 (Sum.elim X.c t) (x : X.K)
      (by rintro (k | k); exacts [algOfSize (hsize.size.1 k) hPowBound_78, algOfSize (cidxInProof_2 k) hPowBound_78]) hq
  let BtImpl := Set.range τ
  have hSfinImpl := hC subalgebraInProof_4 g (by show card (Fin X.m ⊕ Fin X.s) ≤ g; simp only [Fintype.card_sum, Fintype.card_fin]; omega)
  have hCardinalIdentity : BtImpl.Finite := by
    refine (Set.Finite.pi (t := fun _ : Fin b => {f | AlgOfSize g subalgebraInProof_4.y f}) fun _ => hSfinImpl.1).subset ?_
    rintro _ ⟨w, rfl⟩ k -
    exact ((hτ w).2 k).2
  have : Fintype BtImpl := hCardinalIdentity.fintype
  have hcardB : card BtImpl ≤ G^[2] g := by
    have : Finite {f | AlgOfSize g subalgebraInProof_4.y f} := hSfinImpl.1.to_subtype
    have h1 : Nat.card BtImpl ≤ Nat.card (Fin b → {f | AlgOfSize g subalgebraInProof_4.y f}) := by
      refine Nat.card_le_card_of_injective (fun β k => ⟨β.1 k, ?_⟩) ?_
      · obtain ⟨w, hw⟩ := β.2
        rw [← hw]
        exact ((hτ w).2 k).2
      · intro β β' h
        apply Subtype.ext
        funext k
        exact congrArg Subtype.val (congrFun h k)
    have e1 : Nat.card (Fin b → {f | AlgOfSize g subalgebraInProof_4.y f}) = {f | AlgOfSize g subalgebraInProof_4.y f}.ncard ^ b := by
      rw [Nat.card_fun, Nat.card_coe_set_eq]
      simp
    have e2 : Nat.card BtImpl = card BtImpl := Nat.card_eq_fintype_card
    rw [e1, e2] at h1
    calc card BtImpl ≤ {f | AlgOfSize g subalgebraInProof_4.y f}.ncard ^ b := h1
      _ ≤ G g ^ b := Nat.pow_le_pow_left hSfinImpl.2 b
      _ ≤ G^[2] g := powLeMax_14 hG (i := 1) le_rfl (by show b ≤ G g; omega)
  let ξ : BtImpl → Fin b → A := fun β k => ⟨β.1 k, by obtain ⟨w, hw⟩ := β.2; rw [← hw]; exact ((hτ w).2 k).1⟩
  have hAlgOfSizeEqBy : ∀ β i, AlgOfSize (G^[2] g) y' (ξ β i) := by
    intro β i
    obtain ⟨w, hw⟩ := β.2
    rw [heightLeFinrank]
    show AlgOfSize (G^[2] g) adjoinRootRoot (β.1 i)
    rw [← hw]
    exact hNormLeX _ ((hτ w).2 i).1 ((hτ w).2 i).2
  have hMatrixDetIdentity_12 : ∀ β, ((matrixDet_2 Y.D (ξ β) : A) : X.K) = matrixDet_2 D β.1 := fun β => differentiableOnEqExp (ξ β)
  have hMatrixDetDistinct_2 : ∀ β, matrixDet_2 Y.D (ξ β) ≠ 0 := by
    intro β h
    obtain ⟨w, hw⟩ := β.2
    apply (hτ w).1
    have := hMatrixDetIdentity_12 β
    rw [h] at this
    simpa [hw] using this.symm
  obtain ⟨𝒢, h𝒢, hgate⟩ := hAevalNeZero_5 (G^[2] g) Y (Fin X.m ⊕ Fin b) X.γ (Fin b) y' c' t' hSizedIdentity_2 hb0Impl BtImpl ξ hcardB
    hAlgOfSizeEqBy hMatrixDetDistinct_2
  let z' := pointInProof_10 A X.z
  have hHSR : ∀ x : A, z'.val x = X.z.val x := pointIdentity_11 A X.z
  have hR1 : X.IntermediateFieldValMaskMaskData (G^[5] g) (G (G^[5] g)) J :=
    valuationConditionHk hclosedInProof_2 hV hL algebraMapInProof_156 (k := 5) (by norm_num) (prodIdentityEqIsHomogeneous hG (i := 0) le_rfl (by norm_num)) le_rfl
  have hR3 : X.IntermediateFieldValMaskMaskData (G^[7] g) (G (G^[7] g)) J :=
    valuationConditionHk hclosedInProof_2 hV hL algebraMapInProof_156 (k := 7) (by norm_num) (prodIdentityEqIsHomogeneous hG (i := 0) le_rfl (by norm_num)) le_rfl
  have hAlgOfSizeEqHback : ∀ f ∈ 𝒢, AlgOfSize (G^[5] g) X.y (f : X.K) := fun f hf => hback f ((heightLeFinrank _ _).1 (h𝒢.2 f hf))
  have hDivNonnegIdentity : ∀ x : ℚ, 0 ≤ ht x := fun x => ((finrankFinrankPos_2.1 ℚ).2.2 x x).1
  set g2 : ℕ := 3 * (g' + 1) * (g' + 1) * G (G^[7] g) + G (G^[5] g) + 1 with cidxInProof
  have hPowEqPowSucc_4 : G (G^[7] g) ≤ G^[8] g' := hAlgebraMapIdentity_8.2.2.2.1 8 8 g g' le_rfl hgg'
  have h1 : g' + 1 ≤ G^[8] g' := prodIdentityEqIsHomogeneous hG (i := 1) (hAlgebraMapIdentity_8.1 g') (by norm_num)
  have h3 : 3 ≤ G^[8] g' := prodIdentityEqIsHomogeneous hG (i := 3) (le_trans (by norm_num) (hAlgebraMapIdentity_8.2.2.2.2.2.1 g')) (by norm_num)
  have hA3 : 3 * (g' + 1) ≤ G^[9] g' := mulLeMax_6 hG h3 h1
  have frameInProof_3 : 3 * (g' + 1) * (g' + 1) ≤ G^[10] g' := mulLeMax_6 hG hA3 (prodIdentityEqIsHomogeneous hG h1 (by norm_num))
  have hC3 : 3 * (g' + 1) * (g' + 1) * G (G^[7] g) ≤ G^[11] g' :=
    mulLeMax_6 hG frameInProof_3 (prodIdentityEqIsHomogeneous hG hPowEqPowSucc_4 (by norm_num))
  have frameInProof_9 : 3 * (g' + 1) * (g' + 1) * G (G^[7] g) + G (G^[5] g) ≤ G^[12] g' :=
    addLeMax_8 hG hC3 (show G^[6] g ≤ G^[11] g' from hAlgebraMapIdentity_8.2.2.2.1 6 11 g g' (by norm_num) hgg')
  have hMap_3 : g2 ≤ G^[13] g' := addLeMax_8 hG frameInProof_9 (prodIdentityEqIsHomogeneous hG (le_trans (by omega) h1) (by norm_num))
  have hPowEqLeTrans_52 : G g2 ≤ G' g' :=
    (show G g2 ≤ G^[14] g' from (hG.1 hMap_3).trans_eq (Function.iterate_succ_apply' G 13 g').symm).trans
      ((hAlgebraMapIdentity_8.2.2.2.1 14 99 g' g' (by norm_num) le_rfl).trans (hL.2 g'))
  have hN : 3 * (g' + 1) * (g' + 1) * G (G^[7] g) ≤ G' g' :=
    (prodIdentityEqIsHomogeneous hG hC3 (by norm_num : 11 ≤ 99)).trans (hL.2 g')
  have hMap_15 : G (G^[7] g) ≤ G' g := (show G^[8] g ≤ G^[99] g from hAlgebraMapIdentity_8.2.2.2.1 8 99 g g (by norm_num) le_rfl).trans (hL.2 g)
  have hPowEqLeRfl_26 : G^[2] g ≤ G (G^[5] g) := show G^[2] g ≤ G^[6] g from prodIdentityEqIsHomogeneous hG le_rfl (by norm_num)
  have hδ : (1 : ℝ) ≤ (G (G^[5] g) : ℝ) * (1 / ((g : ℝ) + 1)) := by
    have : g + 1 ≤ G (G^[5] g) :=
      show g + 1 ≤ G^[6] g from prodIdentityEqIsHomogeneous hG (i := 1) (hAlgebraMapIdentity_8.1 g) (by norm_num)
    rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast this
  have hValuePos_55 : (0 : ℝ) < g2 := by positivity
  have hr : (1 : ℝ) ≤ g2 * (1 / (g2 : ℝ)) := by rw [mul_one_div_cancel hValuePos_55.ne']
  have hFinrankEqFinrankSelf : G (G^[5] g) + finrank ℚ ℚ ≤ g2 := by rw [Module.finrank_self]; omega
  have hMemUnionLeftIdentity : ∀ f ∈ 𝒢, f ∈ z'.A := fun f hf =>
    show (f : X.K) ∈ X.z.A from hR1.2.2.2 (f : X.K) (algOfSize (hAlgOfSizeEqHback f hf) (hAlgebraMapIdentity_8.1 _).le)
  have hdisc : (G g2 : ℝ) * (1 + Real.log |((NumberField.discr ℚ : ℤ) : ℝ)|) ≤ J := by
    rw [NumberField.discr_rat]
    simp only [Int.cast_one, abs_one, Real.log_one, add_zero, mul_one]
    exact (Nat.cast_le.2 hPowEqLeTrans_52).trans toNatInProof_17.1
  have hconst : ∀ j, (G g2 : ℝ) * ht (z'.val (c' j)) ≤ J := fun j => by
    rw [hHSR]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hPowEqLeTrans_52) (hDivNonnegIdentity _)).trans (toNatInProof_17.2 j)
  have hPowIdentity_832 : ∀ f ∈ 𝒢, ht (z'.val f) ≤ (G (G^[5] g) : ℝ) * J := fun f hf => by
    rw [hHSR]
    exact ((hV X _ J).2 hR1 _ (hAlgOfSizeEqHback f hf)).2.1
  have hgate' := hgate (G (G^[5] g)) (1 / ((g : ℝ) + 1)) (G (G^[5] g)) hPowEqLeRfl_26 hδ le_rfl ℚ g2 (1 / (g2 : ℝ)) hFinrankEqFinrankSelf
    hr z' J hMemUnionLeftIdentity hdisc hconst hPowIdentity_832

  have hMulBound_53 : ¬ MvPolynomialAevalCondition_2 (G (G (G^[5] g))) (1 / (g2 : ℝ) * J) fun i => z'.val (Y.T i) := by
    intro hrel
    have hEvalIdentity_2 : MvPolynomialAevalCondition_2 (G^[7] g) (1 / (g2 : ℝ) * J) (X.z.val ∘ t) := by
      have : (fun i => z'.val (Y.T i)) = X.z.val ∘ t := funext fun i => hHSR (t' i)
      rw [this] at hrel
      exact hrel
    have hpushImpl := hRP X (G^[7] g) b t (1 / (g2 : ℝ) * J) J hR3 hind
      (fun k => algOfSize (cidxInProof_2 k) (prodIdentityEqIsHomogeneous hG (i := 0) le_rfl (by norm_num))) hEvalIdentity_2
    apply hswapInProof
    right
    refine arithmeticOne hpushImpl hMap_15 ?_
    have ha : (0 : ℝ) ≤ (G (G^[7] g) : ℝ) := Nat.cast_nonneg _
    have hS0 : (0 : ℝ) ≤ ∑ k, ht (X.z.val (X.c k)) := Finset.sum_nonneg fun k _ => hDivNonnegIdentity _
    have hp : (0 : ℝ) < (g' : ℝ) + 1 := by positivity
    have hp1 : (1 : ℝ) ≤ (g' : ℝ) + 1 := by simp
    have hLogBound : 3 * ((g' : ℝ) + 1) * ((g' : ℝ) + 1) * (G (G^[7] g) : ℝ) ≤ (G' g' : ℝ) := by exact_mod_cast hN
    have hMulBound_63 : 3 * ((g' : ℝ) + 1) * (G (G^[7] g) : ℝ) ≤ g2 := by
      have : 3 * (g' + 1) * G (G^[7] g) ≤ g2 := by
        rw [cidxInProof]
        nlinarith [Nat.zero_le (G (G^[7] g)), Nat.zero_le g']
      exact_mod_cast this
    have hSM : (∑ k, ht (X.z.val (X.c k))) * (G' g' : ℝ) ≤ card X.γ * J := by
      rw [Finset.sum_mul]
      calc ∑ k, ht (X.z.val (X.c k)) * (G' g' : ℝ) ≤ ∑ _k : X.γ, J :=
            Finset.sum_le_sum fun k _ => by rw [mul_comm]; exact toNatInProof_17.2 k
        _ = card X.γ * J := by simp
    have hγ : (card X.γ : ℝ) ≤ (g' : ℝ) + 1 := by exact_mod_cast (by omega : card X.γ ≤ g' + 1)
    have hMPos : (0 : ℝ) < (G' g' : ℝ) := by
      have : 0 < G' g' := lt_of_le_of_lt (Nat.zero_le g') ((hAlgebraMapIdentity_8.1 g').trans_le
        (((hAlgebraMapIdentity_8.2.2.2.1 1 99 g' g' (by norm_num) le_rfl)).trans (hL.2 g')))
      exact_mod_cast this
    have hMJ : (G' g' : ℝ) ≤ J := toNatInProof_17.1
    exact addBound_705 ha hp1 hJ0Impl hLogBound hMulBound_63 hValuePos_55 hSM hγ hMPos hMJ
  let fIff : BtImpl → ℚ := fun β => z'.val (matrixDet_2 Y.D (ξ β))
  let u : BtImpl → Fin b → ℚ := fun β i => z'.val (ξ β i)
  let cidx : Option Nat.Primes → BtImpl := fun w => ⟨τ w, w, rfl⟩
  have hu0 : ∀ β k, u β k ≠ 0 := by
    intro β k
    obtain ⟨w, hw⟩ := β.2
    show z'.val (ξ β k) ≠ 0
    rw [hHSR]
    show X.z.val (β.1 k) ≠ 0
    rw [← hw]
    exact ((hV X _ J).2 hR1 _ (algOfSize ((hτ w).2 k).2
      (prodIdentityEqIsHomogeneous hG (i := 0) le_rfl (by norm_num)))).1 (hAlgebraMapDistinct_5 w k)
  have hOneBound_32 : ∀ w, fIff (cidx w) = X.z.val (matrixDet_2 D (τ w)) := fun w => by
    show z'.val _ = _
    rw [hHSR, hMatrixDetIdentity_12]
  have hu : ∀ w k, u (cidx w) k = X.z.val (τ w k) := fun w k => hHSR _
  have htermImpl : ∀ w, logElim X D (τ w) w = Real.log (elimPadicNorm w (fIff (cidx w))) -
      w.elim 0 fun q => if ∃ k, elimPadicNorm w (u (cidx w) k) ≠ 1 then Real.log (q : ℕ) else 0 := by
    intro w
    simp only [logElim, hOneBound_32, hu]
  obtain ⟨a, b', hsum⟩ := supportPrimes logHeightInProof_11 BtImpl (Fin b) fIff u hu0 cidx
  refine ⟨?_, ?_⟩
  · let hcoordEach : BtImpl → Set Nat.Primes := fun β => {q | fIff β ≠ 0 ∧ elimPadicNorm (some q) (fIff β) ≠ 1}
    have hF1Impl : ∀ β, (hcoordEach β).Finite := by
      intro β
      by_cases h : fIff β = 0
      · exact Set.finite_empty.subset fun q hq => hq.1 h
      · exact (primesDistinct_2 logHeightInProof_11 h).subset fun q hq => hq.2
    have hF : (⋃ β, (hcoordEach β ∪ ⋃ k, {q : Nat.Primes | elimPadicNorm (some q) (u β k) ≠ 1})).Finite :=
      Set.finite_iUnion fun β => (hF1Impl β).union (Set.finite_iUnion fun k => primesDistinct_2 logHeightInProof_11 (hu0 β k))
    refine ((hF.image some).insert none).subset ?_
    intro w hw
    rw [Function.mem_support] at hw
    rcases w with _ | q
    · exact Set.mem_insert _ _
    · refine Set.mem_insert_of_mem _ ⟨q, ?_, rfl⟩
      by_contra hq
      apply hw
      simp only [Set.mem_iUnion, Set.mem_union, not_exists, not_or, Set.mem_ofPred_eq] at hq
      obtain ⟨h1, h2⟩ := hq (cidx (some q))
      have hk : ¬ ∃ k, elimPadicNorm (some q) (u (cidx (some q)) k) ≠ 1 := fun ⟨k, hk⟩ => h2 k hk
      rw [htermImpl]
      simp only [Option.elim, hk, ite_false, sub_zero]
      by_cases h0 : fIff (cidx (some q)) = 0
      · rw [h0]
        simp [elimPadicNorm]
      · have h3 : elimPadicNorm (some q) (fIff (cidx (some q))) = 1 := by
          by_contra h3
          exact h1 ⟨h0, h3⟩
        rw [h3, Real.log_one]
  · rw [finsum_congr htermImpl]
    by_contra hlt
    have hlt' := lt_of_not_ge hlt
    apply hMulBound_53
    apply hgate' a b'
    rw [Module.finrank_self, Nat.cast_one, mul_one]
    have : 1 / ((g : ℝ) + 1) * J = J / (g + 1) := by ring
    rw [this]
    refine le_trans hlt'.le (le_of_eq (Eq.trans ?_ hsum.symm))
    congr 1
    funext w
    congr
    funext q
    by_cases h : ∃ k, elimPadicNorm w (u (cidx w) k) ≠ 1 <;> simp only [h, ↓reduceIte]

end Arithmetic.V.EffectiveLogDerivatives.IteratedDerivatives
