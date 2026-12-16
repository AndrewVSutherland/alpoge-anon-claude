module
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.LamMatrixDetCondition
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.GenGenIdentity
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.CardLead
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.CardIdentity
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.FinitePlaceLeLogHeight
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.LogHeightLeFinrank
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.DepIndep
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.MultBound
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.Integer
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.OneLeLog
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GCondition_4
open NumberField Height Module MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm

private theorem mvPolynomialIdentity_7 {A B σ : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x : σ → A)
    (Q : MvPolynomial σ ℤ) : φ (aeval x Q) = aeval (φ ∘ x) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem algOfSizeGtAlgebraMap {τ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {e : ℕ} {w : τ → A}
    {x : A} (h : AlgOfSize e w x) : AlgOfSize e (φ ∘ w) (φ x) := by
  obtain ⟨H, h0, hb, he⟩ := h
  refine ⟨H, h0, hb, ?_⟩
  have hc : (fun o : Option τ => o.elim (φ x) (φ ∘ w)) = φ ∘ fun o => o.elim x w := by
    funext o
    cases o <;> rfl
  rw [hc, ← mvPolynomialIdentity_7, he, map_zero]

private theorem algOfSize_2 {τ R : Type} [CommRing R] (v : τ → R) : AlgOfSize 1 v 0 :=
  ⟨X none, X_ne_zero _, (boundedDegree_2 (Option τ) τ 1 1 0 0).2.2.1 none, by simp⟩

private theorem algOfSizeAeval {τ R : Type} [CommRing R] (v : τ → R) {e : ℕ} (he : 1 ≤ e)
    {H : MvPolynomial τ ℤ} (hH : Bounded e H) : AlgOfSize (e + 1) v (aeval v H) := by
  have hX : Bounded e (X none : MvPolynomial (Option τ) ℤ) :=
    (boundedDegree_2 (Option τ) τ 1 e (X none) 0).1 he ((boundedDegree_2 (Option τ) τ 1 e 0 0).2.2.1 none)
  have hR : Bounded e (-(rename some H)) :=
    (boundedDegree_2 (Option τ) τ e e (rename some H) 0).2.2.2.2.1
      ((boundedDegree_2 τ (Option τ) e e H 0).2.2.2.2.2.2.2.2.2.1 hH some)
  refine ⟨X none + -(rename some H), ?_, (boundedDegree_2 (Option τ) τ e e _ _).2.2.2.2.2.1 hX hR, ?_⟩
  · intro h0
    have e1 : eval (fun o : Option τ => o.elim (1 : ℤ) fun _ => 0) (rename some H) =
        eval (fun _ => (0 : ℤ)) H := by rw [eval_rename]; rfl
    have e0 : eval (fun o : Option τ => o.elim (0 : ℤ) fun _ => 0) (rename some H) =
        eval (fun _ => (0 : ℤ)) H := by rw [eval_rename]; rfl
    have h1 := congrArg (eval fun o : Option τ => o.elim (1 : ℤ) fun _ => 0) h0
    have h2 := congrArg (eval fun o : Option τ => o.elim (0 : ℤ) fun _ => 0) h0
    rw [map_add, map_neg, eval_X, e1, map_zero] at h1
    rw [map_add, map_neg, eval_X, e0, map_zero] at h2
    simp only [Option.elim] at h1 h2
    omega
  · have hc : (fun o : Option τ => o.elim (aeval v H) v) ∘ some = v := rfl
    rw [map_add, map_neg, aeval_X, aeval_rename, hc]
    simp

private theorem quotOfSize {τ R : Type} [CommRing R] {e e' : ℕ} {w : τ → R} {x : R} (h : e ≤ e')
    (hx : QuotOfSize e w x) : QuotOfSize e' w x := by
  obtain ⟨a, b, ha, hb, hb0Impl, hab⟩ := hx
  exact ⟨a, b, (boundedDegree_2 _ ℤ _ _ a a).1 h ha, (boundedDegree_2 _ ℤ _ _ b b).1 h hb, hb0Impl, hab⟩

private theorem aevalIdentity_136 {K F σ : Type} [Field K] [Field F] (z : PointImpl K F) (x : σ → K)
    (hx : ∀ i, x i ∈ z.A) (Q : MvPolynomial σ ℤ) :
    aeval x Q ∈ z.A ∧ z.val (aeval x Q) = aeval (fun i => z.val (x i)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    have ha : ((a : K) : K) ∈ z.A := intCast_mem z.A a
    refine ⟨by simpa using ha, ?_⟩
    rw [aeval_C, aeval_C, eq_intCast (algebraMap ℤ K) a, eq_intCast (algebraMap ℤ F) a,
      UnivConditionCondition.pointEq z ha]
    have : (⟨(a : K), ha⟩ : z.A) = (a : z.A) := Subtype.ext (by simp)
    rw [this, map_intCast]
  | add p p' hp hp' =>
    rw [map_add, map_add]
    exact ⟨add_mem hp.1 hp'.1, by rw [UnivConditionCondition.addNePadicValRat z hp.1 hp'.1, hp.2, hp'.2]⟩
  | mul_X p i hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X]
    exact ⟨mul_mem hp.1 (hx i), by rw [UnivConditionCondition.algebraMapInProof_2 z hp.1 (hx i), hp.2]⟩

private def pointInProof_3 {L K F : Type} [Field L] [Field K] [Field F] (φ : L →+* K) (z : PointImpl K F) : PointImpl L F where
  A := z.A.comap φ
  φ := z.φ.comp (φ.restrict (z.A.comap φ) z.A fun _ h => h)

private theorem pointIdentity {L K F : Type} [Field L] [Field K] [Field F] (φ : L →+* K) (z : PointImpl K F) (x : L) :
    (pointInProof_3 φ z).val x = z.val (φ x) := by
  unfold PointImpl.val
  by_cases h : φ x ∈ z.A
  · rw [dif_pos (show x ∈ (pointInProof_3 φ z).A from h), dif_pos h]
    rfl
  · rw [dif_neg (show x ∉ (pointInProof_3 φ z).A from h), dif_neg h]

private theorem infinitePlaceEqZero_10 {F : Type} [Field F] [NumberField F] {q : F} (hq : q ≠ 0) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v q) + ∑ᶠ w : FinitePlace F, Real.log (w q) = 0 := by
  classical
  have hvImpl : ∀ v : InfinitePlace F, 0 < v q := fun v => v.1.pos hq
  have hw : ∀ w : FinitePlace F, 0 < w q := fun w => w.1.pos hq
  have hfin : (Function.mulSupport fun w : FinitePlace F => w q).Finite := FinitePlace.hasFiniteMulSupport hq
  set S := hfin.toFinset
  have hS : ∀ w, w ∉ S → w q = 1 := fun w hw => by
    simpa [S, Function.mem_mulSupport] using hw
  have hIdealEqProdPos : ∏ᶠ w : FinitePlace F, w q = ∏ w ∈ S, w q :=
    finprod_eq_prod_of_mulSupport_subset _ fun w hw => by simpa [S] using hw
  have hFinitePlaceEqLog : ∑ᶠ w : FinitePlace F, Real.log (w q) = ∑ w ∈ S, Real.log (w q) :=
    finsum_eq_sum_of_support_subset _ fun w hw => by
      by_contra h
      exact hw (show Real.log (w q) = 0 by rw [hS w h, Real.log_one])
  have hprodImpl := NumberField.prod_abs_eq_one hq
  rw [hIdealEqProdPos] at hprodImpl
  have h := congrArg Real.log hprodImpl
  rw [Real.log_one, Real.log_mul (Finset.prod_pos fun v _ => pow_pos (hvImpl v) _).ne'
    (Finset.prod_pos fun w _ => hw w).ne', Real.log_prod, Real.log_prod] at h
  · rw [hFinitePlaceEqLog]
    simpa only [Real.log_pow] using h
  · intro w _
    exact (hw w).ne'
  · intro v _
    exact (pow_pos (hvImpl v) _).ne'

theorem matrixDetLeLogHeight {G G' : ℕ → ℕ} (hJImpl : ClosedConditionDimCondition 1 G G') (hT : BallEtaleSizedIteratesData G) {g : ℕ} {γ k : Type}
    [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : LogForms ρ} {K : Type} [Field K] [CharZero K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}
    {Φ : ω.DerivDerivationVolumeMinorData o ξ} {U : Finset γ} {T : Finset (Fin (r + 1))} (hΦ : Φ.GenCardCondition g c U T) {Y : Type}
    [Fintype Y] (y : Y → Fin Φ.n → K) (hY : Fintype.card Y ≤ G^[20] g)
    (hy : ∀ f m, AlgOfSize (G^[20] g) (depInProof_14 c U ξ T) (y f m)) (reflInProof_10 : ∀ f, matrixDet_9 Φ (y f) ≠ 0)
    {F : Type} [Field F] [NumberField F] (z : PointImpl K F) (hz : TendstoHeightPushCondition (G' g) (depInProof_14 c U ξ T) z)
    (a : InfinitePlace F → Y) (b : FinitePlace F → Y) :
    infinitePlaceMult (fun f => z.val (matrixDet_9 Φ (y f))) (fun f m => z.val (y f m)) a b ≤
      (1 / (g + 1) : ℝ) * logHeight (fun l => z.val (ξ l)) +
        (G' g / 4 : ℝ) * ∑ j, logHeight₁ (z.val (algebraMap k K (c j))) +
        (G' (g + finrank ℚ F) / 4 : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  haveI := UnivConditionCondition.ofAlgebraMapEq (k := k) (K := K)
  have hG : ValuationCondition G := hJImpl.1
  have CharZeroGeneralTypeCondition := iterateSuccPos G hG
  have liftInProof_39 : ∀ b, G^[99] b ≤ G' b := ((CharZeroGeneralTypeCondition.2.2.2.2.2.2.2.2.2.2 0 G' hJImpl).1).2
  have hmono : ∀ i j b b', i ≤ j → b ≤ b' → G^[i] b ≤ G^[j] b' := CharZeroGeneralTypeCondition.2.2.2.1
  have hstepImpl : ∀ i b x y, x ≤ G^[i] b → y ≤ G^[i] b → x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b :=
    fun i b x y hx hy => ⟨(CharZeroGeneralTypeCondition.2.2.2.2.1 i b x y hx hy).1, (CharZeroGeneralTypeCondition.2.2.2.2.1 i b x y hx hy).2.1⟩
  have hself : ∀ i b, b ≤ G^[i] b := fun i b => hmono 0 i b b (Nat.zero_le _) le_rfl
  have hbig : ∀ i b, 3 ≤ i → 10 ^ 9 ≤ G^[i] b := fun i b hi => (CharZeroGeneralTypeCondition.2.2.2.2.2.1 b).trans (hmono 3 i b b hi le_rfl)
  have hG' : ∀ i ≤ 99, ∀ b, G^[i] b ≤ G' b := fun i hi b => (hmono i 99 b b hi le_rfl).trans (liftInProof_39 b)
  have hsucc : ∀ i b, G (G^[i] b) = G^[i + 1] b := fun i b => (Function.iterate_succ_apply' G i b).symm
  have hL : SizeCalculus.ModelCondition G := hT.1
  have hind : AlgebraicIndependent ℚ (depInProof_14 c U ξ T) := hΦ.2.2.2.2.1
  have hn : Φ.n = T.card := FramesImpl.cardIdentity_103 hΦ
  have hcard : Fintype.card γ + r + 1 ≤ g := by have := hΦ.2.1; omega
  have hTr : T.card ≤ r + 1 := by simpa using T.card_le_univ
  have hng : Φ.n ≤ g := by omega
  have hUg : Fintype.card U ≤ g := by
    rw [Fintype.card_coe]
    exact U.card_le_univ.trans (by omega)
  have hy0 : ∀ f m, y f m ≠ 0 := by
    intro f m h0
    apply reflInProof_10 f
    unfold matrixDet_9
    exact Matrix.det_eq_zero_of_row_eq_zero m fun t => by simp [h0]
  have hAlgOfSizeIdentity_47 : ∀ j, AlgOfSize g (depInProof_14 c U ξ T) (algebraMap k K (c j)) := AlgebraMapCondition_3.algOfSizeDep hΦ
  have hAlgOfSizeIdentity_37 : ∀ i l, AlgOfSize g (depInProof_14 c U ξ T) (Φ.D i (ξ l)) := fun i l => (hΦ.2.2.2.2.2.2 l).2 i
  have heightLeFinrank : ∀ i, AlgOfSize (G^[27] g) (depInProof_14 c U ξ T) (FramesImpl.finrankEqLogHeight c ξ y i) := by
    rintro ((j | l) | ⟨f, m⟩)
    · exact AlgebraMapCondition_3.algOfSize (hself 27 g) (hAlgOfSizeIdentity_47 j)
    · exact AlgebraMapCondition_3.algOfSize (hself 27 g) (hΦ.2.2.2.2.2.2 l).1
    · exact AlgebraMapCondition_3.algOfSize (hmono 20 27 g g (by omega) le_rfl) (hy f m)
  have hm : Fintype.card (FramesImpl.CardCarrier γ r Y Φ.n) + 2 ≤ G^[27] g := by
    have h1 : Fintype.card Y * Φ.n ≤ G^[21] g :=
      (hstepImpl 20 g _ _ hY ((hng.trans (hself 20 g)))).2
    have h2 : Fintype.card γ + (r + 1) + 2 ≤ G^[21] g :=
      (hstepImpl 20 g _ _ ((by omega : Fintype.card γ + (r + 1) ≤ g).trans (hself 20 g))
        ((by norm_num : 2 ≤ 10 ^ 9).trans (hbig 20 g (by omega)))).1
    have h3 : Fintype.card Y * Φ.n + (Fintype.card γ + (r + 1) + 2) ≤ G^[22] g := (hstepImpl 21 g _ _ h1 h2).1
    have h4 := hmono 22 27 g g (by omega) le_rfl
    have hc : Fintype.card (FramesImpl.CardCarrier γ r Y Φ.n) = Fintype.card γ + (r + 1) + Fintype.card Y * Φ.n := by
      simp [FramesImpl.CardCarrier]
    omega
  obtain ⟨P, submoduleSize, emb, e, u, σ, hembImpl, logHeightInProof_8, hSpanGtWithLp, adicAbvInProof, carrierInProof_15, hquot, hframe, hjacImpl⟩ :=
    FramesImpl.algebraMapEqMatrixDependent hL hG hn hind y hy0 hm heightLeFinrank
  set g₀ := G (G^[27] g) with hg₀
  have hHsuccIdentity : g₀ = G^[28] g := hsucc 27 g
  have hLeRflIdentity_5 : G g₀ = G^[29] g := by rw [hHsuccIdentity, hsucc]
  have hPowIdentity_765 : 1 ≤ g₀ := hHsuccIdentity ▸ (by norm_num : 1 ≤ 10 ^ 9).trans (hbig 28 g (by omega))
  have hG1Impl : G g₀ + 1 ≤ G^[30] g := hLeRflIdentity_5 ▸ (hstepImpl 29 g _ _ le_rfl
    ((by norm_num : 1 ≤ 10 ^ 9).trans (hbig 29 g (by omega)))).1
  have hdefImpl : ∀ x, AlgOfSize (G^[30] g) (depInProof_14 c U ξ T) x → x ∈ z.A ∧ (x ≠ 0 → z.val x ≠ 0) :=
    fun x hx => hz x (AlgebraMapCondition_3.algOfSize (hG' 30 (by omega) g) hx)
  have algebraMapInProof_153 : ∀ a, depInProof_14 c U ξ T a ∈ z.A := by
    intro a
    have h := algOfSizeAeval (depInProof_14 c U ξ T) le_rfl ((boundedDegree_2 (U ⊕ T) ℤ 1 1 0 0).2.2.1 a)
    rw [aeval_X] at h
    exact (hdefImpl _ (AlgebraMapCondition_3.algOfSize ((by norm_num : 2 ≤ 10 ^ 9).trans (hbig 30 g (by omega))) h)).1
  have hCardEqHmono : Fintype.card Y ≤ g₀ := hY.trans ((hmono 20 28 g g (by omega) le_rfl).trans hHsuccIdentity.ge)
  have hQuotOfSizeEqHquot : ∀ f s, QuotOfSize g₀ P.x (u f s) := fun f s => quotOfSize hPowIdentity_765 (hquot f s)
  have hLogIdentity_9 : ∀ f, P.matrixDet (u f) ≠ 0 := fun f h0 => reflInProof_10 f (by rw [hjacImpl f, h0, map_zero, mul_zero])
  obtain ⟨𝒢, hSubmoduleSize_3, h𝒢⟩ := hT.2.2.2.2.2.2.2.2 g₀ P submoduleSize Y u logHeightInProof_8 hSpanGtWithLp hCardEqHmono hQuotOfSizeEqHquot hLogIdentity_9
  have hval' : ∀ x, (pointInProof_3 emb z).val x = z.val (emb x) := pointIdentity emb z
  have hMemUnionLeftIdentity : ∀ f ∈ 𝒢, f ∈ (pointInProof_3 emb z).A := by
    intro f hf
    have h1 := algOfSizeGtAlgebraMap emb (hSubmoduleSize_3.2 f hf)
    have h2 : emb ∘ (P.x ∘ submoduleSize) = depInProof_14 c U ξ T ∘ e := funext adicAbvInProof
    rw [h2] at h1
    have h3 := FramesImpl.algOfSizeIff e.symm h1
    have h4 : (depInProof_14 c U ξ T ∘ e) ∘ e.symm = depInProof_14 c U ξ T := by
      funext a
      simp
    rw [h4] at h3
    exact (hdefImpl _ (AlgebraMapCondition_3.algOfSize (hLeRflIdentity_5 ▸ hmono 29 30 g g (by omega) le_rfl) h3)).1
  rcases h𝒢 F (pointInProof_3 emb z) hMemUnionLeftIdentity with hex | hsum
  · exfalso
    obtain ⟨H, hH0, boundedDegree_138, cardFinset⟩ := hex
    have hValuePos_6 : rename e H ≠ 0 := fun h => hH0 (rename_injective e e.injective (by rw [h, map_zero]))
    have hBoundedDegreeIdentity_7 : Bounded (G g₀) (rename e H) := (boundedDegree_2 _ (U ⊕ T) (G g₀) (G g₀) H 0).2.2.2.2.2.2.2.2.2.1 boundedDegree_138 e
    have hfunImpl : (fun a => z.val (depInProof_14 c U ξ T a)) ∘ e = fun i => (pointInProof_3 emb z).val (P.x (submoduleSize i)) := by
      funext i
      simp only [Function.comp_apply, hval', adicAbvInProof]
    have hzeroImpl : aeval (fun a => z.val (depInProof_14 c U ξ T a)) (rename e H) = 0 := by
      rw [aeval_rename, hfunImpl, cardFinset]
    have hNeInProof : aeval (depInProof_14 c U ξ T) (rename e H) ≠ 0 := by
      intro h0
      apply hValuePos_6
      refine MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int ?_
      rw [map_zero]
      refine algebraicIndependent_iff.1 hind _ ?_
      rw [MvPolynomial.aeval_map_algebraMap]
      exact h0
    have hsz' := algOfSizeAeval (depInProof_14 c U ξ T) (hPowIdentity_765.trans (hself 1 g₀)) hBoundedDegreeIdentity_7
    have hd := hdefImpl _ (AlgebraMapCondition_3.algOfSize hG1Impl hsz')
    apply hd.2 hNeInProof
    rw [(aevalIdentity_136 z _ algebraMapInProof_153 _).2]
    exact hzeroImpl
  obtain ⟨v₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have hR : LangImpl.NumberFieldPolynomialCondition G := hT.2.2.2.2.2.2.1
  set δ := (Matrix.of fun i' i => Φ.D i (ξ (σ.symm i'))).det with hδ
  set idealInProof_3 := ∏ j : U, algebraMap k K (c j) with hPc
  have hIdealDistinct_16 : δ * idealInProof_3 ≠ 0 := by
    intro h0
    apply reflInProof_10 (a v₀)
    rw [hjacImpl, h0, zero_mul]
  have hPowEqAddMem : 1 ≤ g := by omega
  have toSInProof := hL.2.1 (AlgebraMapCondition_3.depIndep hΦ)
  have phiInProof_4 := hL.1 (AlgebraMapCondition_3.depIndep hΦ)
  have hAlgOfSizeIdentity_26 : AlgOfSize (G g) (depInProof_14 c U ξ T) δ :=
    (toSInProof g (Fin Φ.n)).2 _ (by simpa using hng) fun i' i => hAlgOfSizeIdentity_37 i _
  have hAlgOfSizeEqBy_22 : AlgOfSize (G g) (depInProof_14 c U ξ T) idealInProof_3 := by
    have h : AlgOfSize (G g) (depInProof_14 c U ξ T) (Matrix.diagonal fun j : U => algebraMap k K (c j)).det :=
      (toSInProof g U).2 (Matrix.diagonal fun j : U => algebraMap k K (c j)) hUg fun i j => by
        show AlgOfSize g (depInProof_14 c U ξ T) (Matrix.diagonal (fun j : U => algebraMap k K (c j)) i j)
        by_cases hij : i = j
        · subst hij
          rw [Matrix.diagonal_apply_eq]
          exact hAlgOfSizeIdentity_47 i
        · rw [Matrix.diagonal_apply_ne _ hij]
          exact AlgebraMapCondition_3.algOfSize hPowEqAddMem (algOfSize_2 (depInProof_14 c U ξ T))
    rwa [Matrix.det_diagonal] at h
  have hτ : Fintype.card (U ⊕ T) ≤ G^[20] g := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    have h1 := U.card_le_univ
    have h2 := hself 20 g
    omega
  have hAlgOfSizeEqBy_4 : ∀ f, AlgOfSize (G^[24] g) (depInProof_14 c U ξ T) (matrixDet_9 Φ (y f)) := by
    intro f
    have hentry : ∀ m t, AlgOfSize (G^[23] g) (depInProof_14 c U ξ T) (Φ.D t (y f m) / y f m) := by
      intro m t
      have hfam : (AlgebraMapCondition_3.depIndep hΦ).FamImpl (G^[20] g)
          fun i => ((Φ.D t).restrictScalars ℚ) ((AlgebraMapCondition_3.depIndep hΦ).y i) := by
        refine ⟨show Fintype.card (U ⊕ T) ≤ _ from hτ, show Fintype.card (U ⊕ T) ≤ _ from hτ, ?_⟩
        rintro (j | t')
        · show AlgOfSize (G^[20] g) (depInProof_14 c U ξ T) (Φ.D t (algebraMap k K (c j)))
          rw [Derivation.map_algebraMap]
          exact AlgebraMapCondition_3.algOfSize (hPowEqAddMem.trans (hself 20 g)) (algOfSize_2 _)
        · exact AlgebraMapCondition_3.algOfSize (hself 20 g) (hAlgOfSizeIdentity_37 t t')
      have hD := hL.2.2.2.2.2.2.2.1 (AlgebraMapCondition_3.depIndep hΦ) (G^[20] g) ((Φ.D t).restrictScalars ℚ) (y f m) hfam
        (hy f m)
      have hinv := (phiInProof_4 (G^[20] g) (y f m) (y f m) (hy f m) (hy f m)).2.2.2.1
      have hq := (phiInProof_4 (G (G^[20] g)) _ _ hD hinv).2.1
      rw [div_eq_mul_inv]
      exact AlgebraMapCondition_3.algOfSize (by rw [hsucc, hsucc]; exact hmono 22 23 g g (by omega) le_rfl) hq
    have hdetImpl := (toSInProof (G^[23] g) (Fin Φ.n)).2 (Matrix.of fun m t => Φ.D t (y f m) / y f m)
      (by simpa using hng.trans (hself 23 g)) fun m t => hentry m t
    rw [hsucc] at hdetImpl
    exact hdetImpl
  have hLeq : ∀ f, emb (P.matrixDet (u f)) = matrixDet_9 Φ (y f) * (δ * idealInProof_3)⁻¹ := fun f => by
    rw [hjacImpl f, mul_comm (δ * idealInProof_3), mul_assoc, mul_inv_cancel₀ hIdealDistinct_16, mul_one]
  have hAlgOfSizeEqBy_8 : ∀ f, AlgOfSize (G^[25] g) (depInProof_14 c U ξ T) (emb (P.matrixDet (u f))) := by
    intro f
    rw [hLeq f]
    have h1 := (phiInProof_4 (G g) δ idealInProof_3 hAlgOfSizeIdentity_26 hAlgOfSizeEqBy_22).2.1
    have h2 := (phiInProof_4 (G (G g)) _ _ h1 h1).2.2.2.1
    have h3 := (phiInProof_4 (G^[24] g) _ _ (hAlgOfSizeEqBy_4 f) (AlgebraMapCondition_3.algOfSize (hmono 3 24 g g (by omega) le_rfl) h2)).2.1
    rw [hsucc] at h3
    exact h3
  have hAlgOfSizeDep : ∀ i ≤ 30, ∀ x, AlgOfSize (G^[i] g) (depInProof_14 c U ξ T) x → x ∈ z.A ∧ (x ≠ 0 → z.val x ≠ 0) :=
    fun i hi x hx => hdefImpl x (AlgebraMapCondition_3.algOfSize (hmono i 30 g g hi le_rfl) hx)
  have hyA : ∀ f m, y f m ∈ z.A ∧ z.val (y f m) ≠ 0 := fun f m =>
    ⟨(hAlgOfSizeDep 20 (by omega) _ (hy f m)).1, (hAlgOfSizeDep 20 (by omega) _ (hy f m)).2 (hy0 f m)⟩
  have hcU : ∀ j : U, z.val (algebraMap k K (c j)) ≠ 0 := fun j =>
    (hAlgOfSizeDep 0 (by omega) _ (hAlgOfSizeIdentity_47 j)).2 (hind.ne_zero (.inl j))
  have hMvPolynomialDistinct := hAlgOfSizeDep 1 (by omega) δ hAlgOfSizeIdentity_26
  have hIdealIdentity_51 := hAlgOfSizeDep 1 (by omega) idealInProof_3 hAlgOfSizeEqBy_22
  have hqA : δ * idealInProof_3 ∈ z.A := mul_mem hMvPolynomialDistinct.1 hIdealIdentity_51.1
  have hq0Impl : z.val (δ * idealInProof_3) ≠ 0 := by
    rw [UnivConditionCondition.algebraMapInProof_2 z hMvPolynomialDistinct.1 hIdealIdentity_51.1]
    exact mul_ne_zero (hMvPolynomialDistinct.2 (left_ne_zero_of_mul hIdealDistinct_16)) (hIdealIdentity_51.2 (right_ne_zero_of_mul hIdealDistinct_16))
  have locInProof_63 : ∀ f, emb (P.matrixDet (u f)) ∈ z.A ∧ z.val (emb (P.matrixDet (u f))) ≠ 0 := fun f =>
    ⟨(hAlgOfSizeDep 25 (by omega) _ (hAlgOfSizeEqBy_8 f)).1, (hAlgOfSizeDep 25 (by omega) _ (hAlgOfSizeEqBy_8 f)).2
      fun h0 => hLogIdentity_9 f (hembImpl (h0.trans (map_zero emb).symm))⟩
  have hjqImpl : ∀ f, z.val (matrixDet_9 Φ (y f)) =
      z.val (δ * idealInProof_3) * (pointInProof_3 emb z).val (P.matrixDet (u f)) := by
    intro f
    rw [hval', hjacImpl f, UnivConditionCondition.algebraMapInProof_2 z hqA (locInProof_63 f).1]
  have hu' : ∀ f s, (pointInProof_3 emb z).val (u f s) ≠ 0 := by
    intro f s
    rw [hval']
    rcases hframe f s with ⟨j, hj⟩ | ⟨m, hm⟩
    · rw [hj]
      exact hcU j
    · rw [hm]
      exact (hyA f m).2
  have wittVector_115 := FramesImpl.finitePlaceLeLogHeight_2 (fun j : U => z.val (algebraMap k K (c j))) hcU
  have hFiniteDimensionalEqEquiv : (Function.support fun w : FinitePlace F => Real.log (w (z.val (δ * idealInProof_3)))).Finite :=
    (FinitePlace.hasFiniteMulSupport hq0Impl).subset fun w hw h1 => hw (by simp [h1])
  have hcomp := UnivConditionCondition.multBound_2
    (fun f => z.val (matrixDet_9 Φ (y f))) (fun f m => z.val (y f m)) a b
    (fun f => (pointInProof_3 emb z).val (P.matrixDet (u f))) (fun f s => (pointInProof_3 emb z).val (u f s)) a b
    (fun f m => (hyA f m).2) hu' (fun v => Real.log (v (z.val (δ * idealInProof_3))))
    (fun w => Real.log (w (z.val (δ * idealInProof_3)))) hFiniteDimensionalEqEquiv
    (fun w => ∃ j : U, w (z.val (algebraMap k K (c j))) ≠ 1) wittVector_115.1
    (fun v => by
      beta_reduce
      rw [hjqImpl, map_mul, Real.log_mul (InfinitePlace.pos_iff.2 hq0Impl).ne'
        (InfinitePlace.pos_iff.2 (by rw [hval']; exact (locInProof_63 _).2)).ne'])
    (fun w => by
      beta_reduce
      have hN : 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := Real.log_natCast_nonneg _
      rw [hjqImpl, map_mul, Real.log_mul (FinitePlace.pos_iff.2 hq0Impl).ne'
        (FinitePlace.pos_iff.2 (by rw [hval']; exact (locInProof_63 _).2)).ne']
      by_cases hA : ∃ t, w (z.val (y (b w) t)) ≠ 1 <;>
      by_cases hB : ∃ s, w ((pointInProof_3 emb z).val (u (b w) s)) ≠ 1 <;>
      by_cases hC : ∃ j : U, w (z.val (algebraMap k K (c j))) ≠ 1 <;>
      simp only [hA, hB, hC, if_true, if_false] <;> first
        | linarith
        | (exfalso
           obtain ⟨s, hs⟩ := hB
           rcases hframe (b w) s with ⟨j, hj⟩ | ⟨m, hm⟩
           · exact hC ⟨j, by rwa [hval', hj] at hs⟩
           · exact hA ⟨m, by rwa [hval', hm] at hs⟩))
  have hprodImpl := infinitePlaceEqZero_10 hq0Impl
  have hNormEqBy_12 : 0 ≤ logHeight (fun l => z.val (ξ l)) := logHeight_nonneg _
  have hHc : 0 ≤ (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  have hLogHeightEqBy_18 : ∑ j : U, logHeight₁ (z.val (algebraMap k K (c j))) ≤ (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) := by
    rw [Finset.sum_coe_sort U (fun j => logHeight₁ (z.val (algebraMap k K (c j))))]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U) fun j _ _ => zero_le_logHeight₁ _
  have hmainImpl : infinitePlaceMult (fun f => z.val (matrixDet_9 Φ (y f))) (fun f m => z.val (y f m)) a b ≤
      infinitePlaceMult (fun f => (pointInProof_3 emb z).val (P.matrixDet (u f))) (fun f s => (pointInProof_3 emb z).val (u f s)) a b
        + 2 * (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) := by
    have h := hcomp
    have h2 := wittVector_115.2
    beta_reduce at h h2
    have e : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (z.val (δ * idealInProof_3))) +
        ∑ᶠ w : FinitePlace F, Real.log (w (z.val (δ * idealInProof_3))) = 0 := hprodImpl
    refine h.trans ?_
    rw [add_assoc (infinitePlaceMult (fun f => (pointInProof_3 emb z).val (P.matrixDet (u f)))
      (fun f s => (pointInProof_3 emb z).val (u f s)) a b), e, add_zero]
    have h4 := h2.trans (by linarith [hLogHeightEqBy_18] : 2 * ∑ j : U, logHeight₁ (z.val (algebraMap k K (c j))) ≤
      2 * (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))))
    convert add_le_add (le_refl (infinitePlaceMult (fun f => (pointInProof_3 emb z).val (P.matrixDet (u f)))
      (fun f s => (pointInProof_3 emb z).val (u f s)) a b)) h4 using 3
    congr 1
    funext w
    by_cases hc : ∃ j : U, w (z.val (algebraMap k K (c j))) ≠ 1
    · rw [if_pos hc, if_pos hc]
    · rw [if_neg hc, if_neg hc]
  have applyNonneg_2 : z.val (ξ o) = 1 := by
    rw [Φ.mvPolynomialInProof_35.2.1]
    exact UnivConditionCondition.valuationEqOne z
  have hLogHeightEqBy_15 : ∀ l, logHeight₁ (z.val (ξ l)) ≤ logHeight (fun l => z.val (ξ l)) := by
    intro l
    rw [logHeight₁_eq_logHeight]
    have h : ![z.val (ξ l), 1] = (fun l => z.val (ξ l)) ∘ ![l, o] := by
      ext i
      fin_cases i
      · rfl
      · exact applyNonneg_2.symm
    rw [h]
    exact logHeight_comp_le _ _
  have hLogHeightEqBy_13 : ∑ a', logHeight₁ (z.val (depInProof_14 c U ξ T a')) ≤ (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l)) := by
    rw [Fintype.sum_sum_type]
    have h2 : ∑ t : T, logHeight₁ (z.val (ξ t)) ≤ (r + 1) * logHeight (fun l => z.val (ξ l)) := by
      calc _ ≤ ∑ _t : T, logHeight (fun l => z.val (ξ l)) := Finset.sum_le_sum fun t _ => hLogHeightEqBy_15 t
        _ = (T.card : ℝ) * logHeight (fun l => z.val (ξ l)) := by simp
        _ ≤ (r + 1) * logHeight (fun l => z.val (ξ l)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hTr) hNormEqBy_12
    exact add_le_add hLogHeightEqBy_18 h2
  have memComplSingletonIff : G^[20] g + 1 ≤ G' g := by
    have h1 : G^[20] g < G^[21] g := by
      have h := CharZeroGeneralTypeCondition.1 (G^[20] g)
      rw [hsucc] at h
      exact h
    have h2 := hG' 21 (by omega) g
    omega
  have hyBImpl : ∀ f m, logHeight₁ (z.val (y f m)) ≤
      (G (G^[20] g) : ℝ) * ((finrank ℚ F : ℝ) + ((∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l)))) := by
    intro f m
    have h := FramesImpl.logHeightLeFinrank_28 hR hind memComplSingletonIff (hy f m) z hz
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    linarith
  have hW : ∑ i, logHeight₁ (z.val (FramesImpl.finrankEqLogHeight c ξ y i)) ≤ (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l)) +
      ((Fintype.card Y : ℝ) * Φ.n) * ((G (G^[20] g) : ℝ) * ((finrank ℚ F : ℝ) + ((∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l))))) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [FramesImpl.finrankEqLogHeight, Sum.elim_inl, Sum.elim_inr]
    have h1 : ∑ l, logHeight₁ (z.val (ξ l)) ≤ (r + 1) * logHeight (fun l => z.val (ξ l)) := by
      calc _ ≤ ∑ _l : Fin (r + 1), logHeight (fun l => z.val (ξ l)) := Finset.sum_le_sum fun l _ => hLogHeightEqBy_15 l
        _ = (r + 1) * logHeight (fun l => z.val (ξ l)) := by simp
    have h2 : ∑ f, ∑ m, logHeight₁ (z.val (y f m)) ≤ ((Fintype.card Y : ℝ) * Φ.n) *
        ((G (G^[20] g) : ℝ) * ((finrank ℚ F : ℝ) + ((∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l))))) := by
      calc _ ≤ ∑ _f : Y, ∑ _m : Fin Φ.n,
            ((G (G^[20] g) : ℝ) * ((finrank ℚ F : ℝ) + ((∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l))))) :=
            Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun m _ => hyBImpl f m
        _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
    linarith
  have logInProof_157 : logHeight (fun i => (pointInProof_3 emb z).val (P.x i)) ≤ (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l)) +
      ((Fintype.card Y : ℝ) * Φ.n) * ((G (G^[20] g) : ℝ) * ((finrank ℚ F : ℝ) + ((∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l))))) := by
    have h : (fun i => (pointInProof_3 emb z).val (P.x i)) = fun i => z.val (emb (P.x i)) := funext fun i => hval' _
    rw [h]
    exact (carrierInProof_15 F z).trans hW
  have hPowIdentity_490 : 1 ≤ G^[22] g := (by norm_num : 1 ≤ 10 ^ 9).trans (hbig 22 g (by omega))
  have n1 : Fintype.card Y * Φ.n ≤ G^[21] g := (hstepImpl 20 g _ _ hY (hng.trans (hself 20 g))).2
  have n2Impl : Fintype.card Y * Φ.n * G (G^[20] g) ≤ G^[22] g := by
    rw [hsucc]
    exact (hstepImpl 21 g _ _ n1 le_rfl).2
  have toNNRealSubmodule : 1 + Fintype.card Y * Φ.n * G (G^[20] g) ≤ G^[23] g := (hstepImpl 22 g _ _ hPowIdentity_490 n2Impl).1
  have powBoundInProof_3 : (r + 1) * (1 + Fintype.card Y * Φ.n * G (G^[20] g)) ≤ G^[24] g :=
    (hstepImpl 23 g _ _ ((by omega : r + 1 ≤ g).trans (hself 23 g)) toNNRealSubmodule).2
  have hg1 : g + 1 ≤ G^[24] g := (CharZeroGeneralTypeCondition.1 g).trans_le (hmono 1 24 g g (by omega) le_rfl)
  have addLePow : (r + 1) * (1 + Fintype.card Y * Φ.n * G (G^[20] g)) * (g + 1) ≤ G^[25] g :=
    (hstepImpl 24 g _ _ powBoundInProof_3 hg1).2
  have mulLePow_4 : G^[25] g ≤ g₀ := (hmono 25 28 g g (by omega) le_rfl).trans hHsuccIdentity.ge
  have coreInProof_4 : G^[23] g ≤ g₀ := (hmono 23 28 g g (by omega) le_rfl).trans hHsuccIdentity.ge
  have hB : 12 ≤ G' g := (by norm_num : 12 ≤ 10 ^ 9).trans ((hbig 3 g le_rfl).trans (hG' 3 (by omega) g))
  have hC : 4 * (finrank ℚ F + G (g₀ + finrank ℚ F)) ≤ G' (g + finrank ℚ F) := by
    have c1 : g₀ ≤ G^[28] (g + finrank ℚ F) := hHsuccIdentity.le.trans (hmono 28 28 _ _ le_rfl (by omega))
    have c2 : finrank ℚ F ≤ G^[28] (g + finrank ℚ F) := (by omega : finrank ℚ F ≤ g + finrank ℚ F).trans (hself 28 _)
    have c3Impl := (hstepImpl 28 _ _ _ c1 c2).1
    have ofNatCond : G (g₀ + finrank ℚ F) ≤ G^[30] (g + finrank ℚ F) := by
      have h : G (g₀ + finrank ℚ F) ≤ G (G^[29] (g + finrank ℚ F)) := hmono 1 1 _ _ le_rfl c3Impl
      rw [hsucc] at h
      exact h
    have ofNatCond_2 : finrank ℚ F ≤ G^[30] (g + finrank ℚ F) := (by omega : finrank ℚ F ≤ g + finrank ℚ F).trans (hself 30 _)
    have dvdRflAlg := (hstepImpl 30 _ _ _ ofNatCond_2 ofNatCond).1
    have dvdRflMk := (hstepImpl 31 _ _ _ ((by norm_num : 4 ≤ 10 ^ 9).trans (hbig 31 _ (by omega))) dvdRflAlg).2
    exact (dvdRflMk : 4 * (finrank ℚ F + G (g₀ + finrank ℚ F)) ≤ G^[32] (g + finrank ℚ F)).trans
      (hG' 32 (by omega) _)
  have hDifferentiableOnStrictBound : 1 ≤ 1 + Real.log |(discr F : ℝ)| := UnivConditionCondition.oneLeLog_2 F
  have hd0Impl : (0 : ℝ) ≤ (finrank ℚ F : ℝ) := Nat.cast_nonneg _
  have inlInr : 0 ≤ ((Fintype.card Y : ℝ) * Φ.n * (G (G^[20] g) : ℝ)) := by positivity
  have hGPos : (0 : ℝ) < (g₀ : ℝ) + 1 := by positivity
  have hα1 : (1 / ((g₀ : ℝ) + 1)) * ((r + 1) * (1 + ((Fintype.card Y : ℝ) * Φ.n * (G (G^[20] g) : ℝ)))) ≤ 1 / ((g : ℝ) + 1) := by
    rw [one_div_mul_eq_div, div_le_div_iff₀ hGPos (by positivity)]
    have hc : ((((r + 1) * (1 + Fintype.card Y * Φ.n * G (G^[20] g)) * (g + 1) : ℕ) : ℝ)) ≤ ((g₀ + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : (r + 1) * (1 + Fintype.card Y * Φ.n * G (G^[20] g)) * (g + 1) ≤ g₀ + 1)
    push_cast at hc
    linarith
  have hα2 : (1 / ((g₀ : ℝ) + 1)) * (1 + ((Fintype.card Y : ℝ) * Φ.n * (G (G^[20] g) : ℝ))) ≤ 1 := by
    rw [one_div_mul_eq_div, div_le_one hGPos]
    have hc : (((1 + Fintype.card Y * Φ.n * G (G^[20] g) : ℕ) : ℝ)) ≤ ((g₀ + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 + Fintype.card Y * Φ.n * G (G^[20] g) ≤ g₀ + 1)
    push_cast at hc
    linarith
  have hα0 : (0 : ℝ) ≤ 1 / ((g₀ : ℝ) + 1) := by positivity
  have hα3 : (1 / ((g₀ : ℝ) + 1)) * ((Fintype.card Y : ℝ) * Φ.n * (G (G^[20] g) : ℝ)) ≤ 1 := by nlinarith
  have hs := hsum a b
  have hMulLeMulOfNonnegLeftIdentity_48 := mul_le_mul_of_nonneg_left logInProof_157 hα0
  have hexpImpl : (1 / ((g₀ : ℝ) + 1)) * ((∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l)) +
      ((Fintype.card Y : ℝ) * Φ.n) * ((G (G^[20] g) : ℝ) * ((finrank ℚ F : ℝ) + ((∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l)))))) =
      ((1 / ((g₀ : ℝ) + 1)) * ((r + 1) * (1 + ((Fintype.card Y : ℝ) * Φ.n * (G (G^[20] g) : ℝ))))) * logHeight (fun l => z.val (ξ l)) +
        ((1 / ((g₀ : ℝ) + 1)) * (1 + ((Fintype.card Y : ℝ) * Φ.n * (G (G^[20] g) : ℝ)))) * (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + ((1 / ((g₀ : ℝ) + 1)) * ((Fintype.card Y : ℝ) * Φ.n * (G (G^[20] g) : ℝ))) * (finrank ℚ F : ℝ) := by
    ring
  have t1 := mul_le_mul_of_nonneg_right hα1 hNormEqBy_12
  have t2 := mul_le_mul_of_nonneg_right hα2 hHc
  have t3Impl := mul_le_mul_of_nonneg_right hα3 hd0Impl
  have hB' : (12 : ℝ) ≤ G' g := by exact_mod_cast hB
  have univPiFinset : 3 * (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) ≤ (G' g / 4 : ℝ) * (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) := mul_le_mul_of_nonneg_right (by linarith) hHc
  have hC' : (4 : ℝ) * ((finrank ℚ F : ℝ) + (G (g₀ + finrank ℚ F) : ℝ)) ≤ (G' (g + finrank ℚ F) : ℝ) := by
    exact_mod_cast hC
  have ltOfLeOfNeSubAddCancel : (finrank ℚ F : ℝ) + (G (g₀ + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤
      (G' (g + finrank ℚ F) / 4 : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
    have hdd : (finrank ℚ F : ℝ) ≤ (finrank ℚ F : ℝ) * (1 + Real.log |(discr F : ℝ)|) := le_mul_of_one_le_right hd0Impl hDifferentiableOnStrictBound
    have hle : (finrank ℚ F : ℝ) + (G (g₀ + finrank ℚ F) : ℝ) ≤ (G' (g + finrank ℚ F) / 4 : ℝ) := by linarith
    have := mul_le_mul_of_nonneg_right hle (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
    rw [add_mul] at this
    linarith
  linarith

end Corollaries.LogCotangent.GCondition_4
