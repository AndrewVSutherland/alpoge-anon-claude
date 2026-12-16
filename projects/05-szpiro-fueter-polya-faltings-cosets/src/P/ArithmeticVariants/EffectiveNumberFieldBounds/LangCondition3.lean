module
public import P.ArithmeticVariants.EffectiveNumberFieldBounds.LangCondition
public import P.ArithmeticVariants.EffectiveNumberFieldBounds.DerivationAdjoin
public import P.ArithmeticVariants.EffectiveNumberFieldBounds.HeightBound
public import P.ArithmeticVariants.EtaleCoordinateSystems.SupportCoeff
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Arithmetic.V.BoundedDegreeImpl.ExplicitInequalitiesImpl

open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V.EffectiveForm
open scoped IntermediateField.algebraAdjoinAdjoin

namespace LangCondition_6

theorem exceptionalInProof {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e') (he : Exceptional e t) :
    Exceptional e' t :=
  let ⟨H, hH, hb, hz⟩ := he
  ⟨H, hH, MvPolynomialBoundedDegreeCondition.boundedDegree h hb, hz⟩

theorem pointEq {K F : Type} [Field K] [Field F] (z : Arithmetic.V.PointImpl K F) {u : K} (hu : u ∈ z.A) :
    z.val u = z.φ ⟨u, hu⟩ := by
  simp [Arithmetic.V.PointImpl.val, hu]

theorem mvPolynomialIdentity_3 {K F ι : Type} [Field K] [Field F] (z : Arithmetic.V.PointImpl K F) {u : ι → K} (hu : ∀ i, u i ∈ z.A)
    (c : MvPolynomial ι ℤ) : aeval u c ∈ z.A ∧ z.val (aeval u c) = aeval (fun i => z.val (u i)) c := by
  let u' : ι → z.A := fun i => ⟨u i, hu i⟩
  have h1 : aeval u c = ((aeval u' c : z.A) : K) := (comp_aeval_apply (f := u') z.A.subtype.toIntAlgHom c).symm
  have hm : aeval u c ∈ z.A := h1 ▸ (aeval u' c).2
  refine ⟨hm, ?_⟩
  rw [pointEq z hm]
  have h2 : (⟨aeval u c, hm⟩ : z.A) = aeval u' c := Subtype.ext h1
  have h3 : z.φ (aeval u' c) = aeval (fun i => z.φ.toIntAlgHom (u' i)) c := comp_aeval_apply (f := u') z.φ.toIntAlgHom c
  rw [h2, h3]
  exact congrArg (fun v => aeval v c) (funext fun i => (pointEq z (hu i)).symm)

theorem algebraMapInProof_2 {K F : Type} [Field K] [Field F] (z : Arithmetic.V.PointImpl K F) {u v : K} (hu : u ∈ z.A) (hvImpl : v ∈ z.A) :
    z.val (u * v) = z.val u * z.val v := by
  rw [pointEq z (z.A.mul_mem hu hvImpl), pointEq z hu, pointEq z hvImpl, ← map_mul]
  rfl

theorem valuationNeZero {K F : Type} [Field K] [Field F] (z : Arithmetic.V.PointImpl K F) {u : K} (hu : u ∈ z.A)
    (hi : u⁻¹ ∈ z.A) (h0 : u ≠ 0) : z.val u ≠ 0 := by
  intro h
  have h1 := algebraMapInProof_2 z hu hi
  rw [mul_inv_cancel₀ h0, pointEq z z.A.one_mem, h, zero_mul] at h1
  exact one_ne_zero ((map_one z.φ).symm.trans h1)

theorem valueEqZero_2 {K F : Type} [Field K] [Field F] (z : Arithmetic.V.PointImpl K F) : z.val 0 = 0 := by
  rw [pointEq z z.A.zero_mem]
  exact map_zero z.φ

theorem optionEquivLeftEqAeval_4 {σ K : Type} [CommRing K] (y : σ → K) (x : K) (H : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ H).eval₂ (aeval y).toRingHom x = aeval (fun o : Option σ => o.elim x y) H := by
  have h : (Polynomial.eval₂RingHom (aeval y).toRingHom x).comp (optionEquivLeft ℤ σ).toRingEquiv.toRingHom =
      (aeval (fun o : Option σ => o.elim x y)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro o
      cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact DFunLike.congr_fun h H

theorem aevalNeZero_4 {σ K : Type} [Field K] [CharZero K] {y : σ → K} (hy : AlgebraicIndependent ℚ y)
    {p : MvPolynomial σ ℤ} (hp : p ≠ 0) : aeval y p ≠ 0 := by
  intro h
  apply hp
  have h' : aeval y (map (algebraMap ℤ ℚ) p) = aeval y (0 : MvPolynomial σ ℚ) := by
    rw [aeval_map_algebraMap, h, map_zero]
  have h'' : map (algebraMap ℤ ℚ) p = map (algebraMap ℤ ℚ) (0 : MvPolynomial σ ℤ) := by
    rw [hy h', map_zero]
  exact map_injective _ (RingHom.injective_int (algebraMap ℤ ℚ)) h''

theorem hNeBoundedDegree {G : ℕ → ℕ} (bGt : SizeCalculus.ModelCondition G) {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hP : AlgebraicIndependentAlgOfSize g P T) (hn : P.n + 1 ≤ G g) (hg : g ≤ G g) {r : Fin P.n → P.K}
    (hr : AlgebraicIndependent ℚ r) (hrs : ∀ i, AlgOfSize (G g) (P.x ∘ T) (r i)) (b : Fin (P.M + 1)) :
    ∃ H : MvPolynomial (Option (Fin P.n)) ℤ, H ≠ 0 ∧ Bounded (G (G g)) H ∧
      aeval (fun o : Option (Fin P.n) => o.elim (P.x b) r) H = 0 := by
  let E : FieldCharZeroCharZeroQuotData := ⟨P.K, Fin P.n, P.x ∘ T, hP.2.1⟩
  have hfam : E.FamImpl (G g) (fun o : Option (Fin P.n) => o.elim (P.x b) r) := by
    refine ⟨?_, ?_, ?_⟩
    · change Fintype.card (Fin P.n) ≤ G g
      simp only [Fintype.card_fin]
      omega
    · simp only [Fintype.card_option, Fintype.card_fin]
      exact hn
    · rintro (_ | i)
      · exact exceptionalInProof hg (hP.2.2.1 b)
      · exact hrs i
  have hDepPos_3 : ¬ AlgebraicIndependent ℚ (fun o : Option (Fin P.n) => o.elim (P.x b) r) := by
    intro h
    have ht := (hr.option_iff_transcendental (P.x b)).1 h
    rw [← IntermediateField.transcendental_adjoin_iff] at ht
    exact ht ((essFiniteTypeIntermediateField P r hr).isAlgebraic (P.x b))
  exact bGt.2.2.1 E (G g) _ _ hfam hDepPos_3

end LangCondition_6

open LangCondition_6 in
theorem langCondition : LangCondition_6 := by
  classical
  intro G G' hL bGt point root g P T f hP hind hq
  have hG : ValuationCondition G := hL.1
  have hupImpl : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => hG.powLeSize h le_rfl
  have hr1 : 0 < P.r := by
    obtain ⟨j, _⟩ := P.proper
    exact j.pos
  have hNLeAdd : P.n ≤ P.M + 1 := by
    simpa using Fintype.card_le_of_injective T hP.2.1.injective.of_comp
  have hDerivativeIdentity_2 : g < G^[1] g := hG.valuationStrictBound_2 g
  have hn1 : P.n + 1 ≤ G^[1] g := by have := hP.1; omega
  have hM1 : P.M + 1 ≤ G^[1] g := by have := hP.1; omega
  have hg2 : g + P.n * g ≤ G^[2] g := by
    have := hG.mulLeMax (i := 1) hn1 hDerivativeIdentity_2.le
    calc g + P.n * g = (P.n + 1) * g := by ring
      _ ≤ _ := this
  choose a b ha hb hb0Impl hab using hq
  obtain ⟨p, hp⟩ : ∃ p : Fin (P.n + 1) → MvPolynomial (Fin (P.M + 1)) ℤ,
      ∀ i, p i = a i * ∏ j ∈ Finset.univ.erase i, b j := ⟨_, fun _ => rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : P.K, q = (∏ j, aeval P.x (b j)) / f 0 := ⟨_, rfl⟩
  have hsecImpl : ∀ i, q * f i = aeval P.x (p i) := by
    intro i
    rw [hp, hq, map_mul, map_prod, ← hab i,
      ← Finset.mul_prod_erase Finset.univ (fun j => aeval P.x (b j)) (Finset.mem_univ i)]
    ring
  have hpb : ∀ i, Bounded (G^[2] g) (p i) := by
    intro i
    rw [hp]
    have h1 := MvPolynomialBoundedDegreeCondition.boundedDegree_3 (ha i) (MvPolynomialBoundedDegreeCondition.boundedDegreeMembership_3 (Finset.univ.erase i) b fun j _ => hb j)
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at h1
    exact MvPolynomialBoundedDegreeCondition.boundedDegree hg2 h1
  refine ⟨p, q, fun i => ⟨MvPolynomialBoundedDegreeCondition.boundedDegree (hL.le (i := 2) le_rfl (by norm_num)) (hpb i), hsecImpl i⟩, ?_⟩
  set r : Fin P.n → P.K := fun i => f i.succ / f 0 with hr
  let E : FieldCharZeroCharZeroQuotData := ⟨P.K, Fin P.n, P.x ∘ T, hP.2.1⟩
  have hx : ∀ l, AlgOfSize g (P.x ∘ T) (P.x l) := hP.2.2.1
  have hxm : ∀ {e}, g ≤ e → ∀ l, AlgOfSize e (P.x ∘ T) (P.x l) := fun he l => exceptionalInProof he (hx l)
  have hrs : ∀ i, AlgOfSize (G g) (P.x ∘ T) (r i) := fun i =>
    (bGt.2.1 E g (Fin (P.M + 1))).1 P.x (r i) hx ⟨a i.succ, b i.succ, ha _, hb _, hb0Impl _, hab _⟩
  choose H hH0 boundedDegree_138 cardFinset using fun l => hNeBoundedDegree bGt hP hn1 hDerivativeIdentity_2.le hind hrs l
  obtain ⟨R, hR⟩ : ∃ R : Fin (P.M + 1) → Polynomial (MvPolynomial (Fin P.n) ℤ),
      ∀ l, R l = optionEquivLeft ℤ (Fin P.n) (H l) := ⟨_, fun _ => rfl⟩
  have hR0Impl : ∀ l, R l ≠ 0 := fun l => by
    rw [hR]
    exact (map_ne_zero_iff _ (optionEquivLeft ℤ (Fin P.n)).injective).2 (hH0 l)
  have hRb : ∀ l, NatDegreeBoundedDegreeCondition (G^[2] g) (R l) := fun l => by
    rw [hR]
    exact MvPolynomialBoundedDegreeCondition.optionEquivLeftInProof (boundedDegree_138 l)
  have hcrImpl : ∀ l, aeval r (R l).leadingCoeff ≠ 0 := fun l =>
    aevalNeZero_4 hind (Polynomial.leadingCoeff_ne_zero.2 (hR0Impl l))
  have logHeightLeNum : ∀ {ι : Type} (w : ι → P.K) (v : P.K), (∀ l, AlgOfSize (G^[2] g) (P.x ∘ T) (w l)) →
      QuotOfSize (G^[2] g) w v → AlgOfSize (G^[3] g) (P.x ∘ T) v := fun w v hw hvImpl =>
    (bGt.2.1 E (G^[2] g) _).1 w v hw hvImpl
  have hinv : ∀ {ι : Type} (w : ι → P.K) (c : MvPolynomial ι ℤ), Bounded (G^[2] g) c →
      (∀ l, AlgOfSize (G^[2] g) (P.x ∘ T) (w l)) → AlgOfSize (G^[3] g) (P.x ∘ T) (aeval w c)⁻¹ := by
    intro ι w c hc hw
    have h1 : Bounded (G^[2] g) (C 1 : MvPolynomial ι ℤ) := MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_4 (by simpa using Nat.one_le_two_pow)
    by_cases h0 : aeval w c = 0
    · rw [h0, inv_zero]
      exact logHeightLeNum w 0 hw ⟨0, C 1, MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_3 _, h1, by simp, by simp⟩
    · exact logHeightLeNum w _ hw ⟨C 1, c, h1, hc, h0, by simp [h0]⟩
  let 𝒢 : Finset P.K := Finset.univ.image r ∪
    insert (aeval P.x (p 0))⁻¹ (Finset.univ.image fun l => (aeval r (R l).leadingCoeff)⁻¹)
  have valuationCondition_94 : Field.FormsNcardCondition (G^[3] g) E.y 𝒢 := by
    refine ⟨?_, ?_⟩
    · have c1 : (Finset.univ.image r).card ≤ P.n := Finset.card_image_le.trans (by simp)
      have c2 : (Finset.univ.image fun l => (aeval r (R l).leadingCoeff)⁻¹).card ≤ P.M + 1 :=
        Finset.card_image_le.trans (by simp)
      have c3Impl := Finset.card_union_le (Finset.univ.image r)
        (insert (aeval P.x (p 0))⁻¹ (Finset.univ.image fun l => (aeval r (R l).leadingCoeff)⁻¹))
      have ofNatCond := Finset.card_insert_le (aeval P.x (p 0))⁻¹
        (Finset.univ.image fun l => (aeval r (R l).leadingCoeff)⁻¹)
      have h1 : P.n + 1 + (P.M + 1) ≤ G^[2] g := hG.add_memInProof (i := 1) hn1 hM1
      have h2 := hupImpl (show 2 ≤ 3 by norm_num)
      change (Finset.univ.image r ∪ insert (aeval P.x (p 0))⁻¹
        (Finset.univ.image fun l => (aeval r (R l).leadingCoeff)⁻¹)).card ≤ G^[3] g
      omega
    · intro v hvImpl
      simp only [𝒢, Finset.mem_union, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hvImpl
      rcases hvImpl with ⟨i, rfl⟩ | rfl | ⟨l, rfl⟩
      · exact exceptionalInProof (hupImpl (by norm_num : 1 ≤ 3)) (hrs i)
      · exact hinv P.x (p 0) (hpb 0) (hxm (hupImpl (by norm_num : 0 ≤ 2)))
      · exact hinv r _ ((hRb l).2 _) fun i => exceptionalInProof (hupImpl (by norm_num : 1 ≤ 2)) (hrs i)
  have hfam : E.FamImpl (G^[3] g) P.x := by
    refine ⟨?_, ?_, hxm (hupImpl (by norm_num : 0 ≤ 3))⟩
    · change Fintype.card (Fin P.n) ≤ _
      have := hupImpl (show 1 ≤ 3 by norm_num)
      rw [Fintype.card_fin]
      omega
    · have := hupImpl (show 1 ≤ 3 by norm_num)
      rw [Fintype.card_fin]
      omega
  obtain ⟨h, coneInProof_47, listHeightLog, hptImpl⟩ := point E (G^[3] g) (Fin (P.M + 1)) P.x 𝒢 hfam P.hIntermediateFieldEqTop valuationCondition_94
  obtain ⟨N, inlInr, hMulIdentityEqSqrt, reflInProof_9⟩ := bGt.2.2.2.2.2.2.2.2.1 E (G (G^[3] g)) (Fin (P.M + 1)) P.x T h rfl
    (hxm (hupImpl (by norm_num : 0 ≤ 4))) coneInProof_47 listHeightLog
  intro F _ _ y hy
  by_cases hyh : aeval y h = 0
  · left
    exact ⟨N, inlInr, MvPolynomialBoundedDegreeCondition.boundedDegree (hL.le (i := 5) le_rfl (by norm_num)) hMulIdentityEqSqrt, reflInProof_9 F y hy hyh⟩
  right
  obtain ⟨z, hHbmax, hzx⟩ := hptImpl F y hy hyh
  have hxA : ∀ l, P.x l ∈ z.A := fun l => (hzx l).1
  have hABound_2 : ∀ i, r i ∈ z.A := fun i =>
    hHbmax _ (Finset.mem_union_left _ (Finset.mem_image_of_mem r (Finset.mem_univ i)))
  have hCoeffMemComap : ∀ j, aeval P.x (p j) ∈ z.A ∧ z.val (aeval P.x (p j)) = aeval y (p j) := by
    intro j
    obtain ⟨h1, h2⟩ := mvPolynomialIdentity_3 z hxA (p j)
    exact ⟨h1, h2.trans (congrArg (fun v => aeval v (p j)) (funext fun l => (hzx l).2))⟩
  obtain ⟨w, hw⟩ : ∃ w : Fin P.n → F, w = fun i => z.val (r i) := ⟨_, rfl⟩
  have hwq : ∀ i, w i = aeval y (p i.succ) / aeval y (p 0) := by
    intro i
    have rEqZero : f 0 ≠ 0 := fun h0 => hind.ne_zero i (by simp [hr, h0])
    have hp0 : aeval P.x (p 0) ≠ 0 := by
      rw [← hsecImpl, hq, div_mul_cancel₀ _ rEqZero]
      exact Finset.prod_ne_zero_iff.2 fun j _ => hb0Impl j
    have hAevalIdentity_130 : (aeval P.x (p 0))⁻¹ ∈ z.A :=
      hHbmax _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
    have hy0 : aeval y (p 0) ≠ 0 := by
      rw [← (hCoeffMemComap 0).2]
      exact valuationNeZero z (hCoeffMemComap 0).1 hAevalIdentity_130 hp0
    have hrel : r i * aeval P.x (p 0) = aeval P.x (p i.succ) := by
      rw [← hsecImpl, ← hsecImpl, hr]
      field_simp
    have h1 := algebraMapInProof_2 z (hABound_2 i) (hCoeffMemComap 0).1
    rw [hrel, (hCoeffMemComap 0).2, (hCoeffMemComap i.succ).2] at h1
    rw [hw]
    exact eq_div_of_mul_eq hy0 h1.symm
  set L := logHeight fun j => aeval y (p j) with hLdef
  have derivationInProof_133 : ∀ i, ht (w i) ≤ L / finrank ℚ F := by
    intro i
    rw [ht, hwq i, logHeight₁_div_eq_logHeight]
    gcongr
    have h1 : (![aeval y (p i.succ), aeval y (p 0)] : Fin 2 → F) = (fun j => aeval y (p j)) ∘ ![i.succ, 0] := by
      funext k
      fin_cases k <;> rfl
    rw [h1]
    exact logHeight_comp_le _ _
  have oneLeExpExp : ∀ l, ht (y l) ≤ G (G^[2] g) * (1 + ∑ i, ht (w i)) := by
    intro l
    have hCNotMemAdjoin := mvPolynomialIdentity_3 z hABound_2 (R l).leadingCoeff
    have hci : (aeval r (R l).leadingCoeff)⁻¹ ∈ z.A :=
      hHbmax _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ l))))
    have algebraMapInProof_149 : aeval w ((R l).coeff (R l).natDegree) ≠ 0 := by
      rw [hw, ← Polynomial.leadingCoeff, ← hCNotMemAdjoin.2]
      exact valuationNeZero z hCNotMemAdjoin.1 hci (hcrImpl l)
    have hu : ∀ o : Option (Fin P.n), o.elim (P.x l) r ∈ z.A := by
      rintro (_ | i)
      · exact hxA l
      · exact hABound_2 i
    have h0 : z.val (aeval (fun o : Option (Fin P.n) => o.elim (P.x l) r) (H l)) =
        aeval (fun o : Option (Fin P.n) => z.val (o.elim (P.x l) r)) (H l) := (mvPolynomialIdentity_3 z hu (H l)).2
    rw [cardFinset l, valueEqZero_2] at h0
    have hfunImpl : (fun o : Option (Fin P.n) => o.elim (y l) w) = fun o => z.val (o.elim (P.x l) r) := by
      funext o
      cases o <;> simp [(hzx l).2, hw]
    have heval : (R l).eval₂ (aeval w).toRingHom (y l) = 0 := by
      rw [hR, optionEquivLeftEqAeval_4, hfunImpl, ← h0]
    exact root (G^[2] g) F (Fin P.n) w (y l) (R l) (hRb l) ⟨_, algebraMapInProof_149⟩ heval
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have hL0Impl : 0 ≤ L := logHeight_nonneg _
  have hcoord : ∀ l, logHeight₁ (y l) ≤ (((P.n + 1) * G (G^[2] g) : ℕ) : ℝ) * (finrank ℚ F + L) := by
    intro l
    have h1 : ∑ i, ht (w i) ≤ P.n * (L / finrank ℚ F) := by
      calc ∑ i, ht (w i) ≤ ∑ _i : Fin P.n, L / finrank ℚ F := Finset.sum_le_sum fun i _ => derivationInProof_133 i
        _ = P.n * (L / finrank ℚ F) := by simp
    have h2 : ht (y l) ≤ G (G^[2] g) * (1 + P.n * (L / finrank ℚ F)) := (oneLeExpExp l).trans (by gcongr)
    have uniformPoints_2 : logHeight₁ (y l) = finrank ℚ F * ht (y l) := by
      rw [ht]
      field_simp
    have hC0Impl : (0 : ℝ) ≤ G (G^[2] g) := Nat.cast_nonneg _
    have hn0Impl : (0 : ℝ) ≤ P.n := Nat.cast_nonneg _
    rw [uniformPoints_2]
    calc (finrank ℚ F : ℝ) * ht (y l) ≤ finrank ℚ F * (G (G^[2] g) * (1 + P.n * (L / finrank ℚ F))) := by
          gcongr
      _ = G (G^[2] g) * (finrank ℚ F + P.n * L) := by
          field_simp
      _ ≤ _ := by
          push_cast
          nlinarith [mul_nonneg (mul_nonneg hC0Impl hn0Impl) hd.le, mul_nonneg hC0Impl hL0Impl]
  have hbig : (P.M + 1) * ((P.n + 1) * G (G^[2] g)) ≤ G' g := by
    have e1 : (P.n + 1) * G (G^[2] g) ≤ G^[4] g := hG.mulLeMax (i := 3) (hn1.trans (hupImpl (by norm_num))) le_rfl
    exact hL.le (hG.mulLeMax (i := 4) (hM1.trans (hupImpl (by norm_num))) e1) (by norm_num)
  calc logHeight y ≤ ∑ l, logHeight₁ (y l) := heightBound_2 y
    _ ≤ ∑ _l : Fin (P.M + 1), (((P.n + 1) * G (G^[2] g) : ℕ) : ℝ) * (finrank ℚ F + L) :=
        Finset.sum_le_sum fun l _ => hcoord l
    _ = (((P.M + 1) * ((P.n + 1) * G (G^[2] g)) : ℕ) : ℝ) * (finrank ℚ F + L) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ G' g * (finrank ℚ F + L) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hbig) (by positivity)

end Arithmetic.V.BoundedDegreeImpl.ExplicitInequalitiesImpl
