module
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.ExistsLiftAeval2
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.BaseChangeEqAlgebraMap
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.LogHeightLeFinrank2
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.OptionElimBounded

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm

namespace GCondition_13

theorem placeFinrankIdentity {F n ι' : Type} [Field F] [NumberField F] (e : ℕ) (x : n → F) (t : ι' → F) {c : F}
    (hc : c ≠ 0) (V : Finset (FinitePlace F)) :
    placeFinrank e (c • x) (fun i => c ^ e * t i) V = placeFinrank e x t V := by
  have key : ∀ a : AbsoluteValue F ℝ, a c ≠ 0 → Real.log ((⨆ l, a ((c • x) l)) ^ e / ⨆ i, a (c ^ e * t i)) =
      Real.log ((⨆ l, a (x l)) ^ e / ⨆ i, a (t i)) := by
    intro a ha
    have h1 : (⨆ l, a ((c • x) l)) = a c * ⨆ l, a (x l) := by
      rw [Real.mul_iSup_of_nonneg (by positivity)]
      simp [map_mul]
    have h2 : (⨆ i, a (c ^ e * t i)) = a c ^ e * ⨆ i, a (t i) := by
      rw [Real.mul_iSup_of_nonneg (by positivity)]
      simp [map_mul, map_pow]
    rw [h1, h2, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ ha)]
  unfold placeFinrank
  congr 1
  · exact Finset.sum_congr rfl fun v _ => congrArg (fun s => (v.mult : ℝ) * s) (key v.1 (v.1.pos hc).ne')
  · exact Finset.sum_congr rfl fun w _ => key w.1 (w.1.pos hc).ne'

theorem valueEqZero_145 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : LogForms ρ) (hΛ : ∀ b, ω.Λ b = ∅) {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F) :
    ω.heightOneSpectrumValuation_2 z = 0 := by
  unfold LogForms.heightOneSpectrumValuation_2
  refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
  rw [finsum_eq_if, if_neg]
  intro hvImpl
  obtain ⟨o, -, ho⟩ := Finset.exists_max_image Finset.univ (fun l => v.valuation F (z l)) Finset.univ_nonempty
  obtain ⟨j, hj⟩ := hvImpl o (hΛ o)
  exact absurd (ho j (Finset.mem_univ j)) (not_le.2 hj)

theorem mvPolynomialIdentity_7 {τ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (v : τ → A)
    (q : MvPolynomial τ ℤ) : φ (aeval v q) = aeval (fun i => φ (v i)) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem mvPolynomialIdentity_3 {K F τ : Type} [Field K] [Field F] (z : Arithmetic.V.PointImpl K F) (t : τ → K) (ht : ∀ i, t i ∈ z.A)
    (q : MvPolynomial τ ℤ) : z.val (aeval t q) = aeval (fun i => z.val (t i)) q := by
  set t' : τ → z.A := fun i => ⟨t i, ht i⟩
  have e : ((aeval t' q : z.A) : K) = aeval t q := by
    rw [show ((aeval t' q : z.A) : K) = z.A.subtype (aeval t' q) from rfl, mvPolynomialIdentity_7]
    rfl
  have hmem : aeval t q ∈ z.A := e ▸ (aeval t' q).2
  rw [Arithmetic.V.PointImpl.val, dif_pos hmem]
  have h1 : (⟨aeval t q, hmem⟩ : z.A) = aeval t' q := Subtype.ext e.symm
  rw [h1, mvPolynomialIdentity_7]
  exact congrArg (fun v => aeval v q) (funext fun i => by rw [Arithmetic.V.PointImpl.val, dif_pos (ht i)])

theorem gBound_9 {G G' G'' : ℕ → ℕ} (hJImpl : ClosedConditionDimCondition 1 G G') (hJ' : ClosedConditionDimCondition 1 G' G'') {g m d : ℕ} (hgm : g ≤ m)
    (hm : G^[50] m ≤ G' g) : g ≤ G^[4] m ∧ G (G^[4] m) ≤ G'' g ∧
      G (G^[4] m) * G^[4] m * G^[30] (m + d) + G (G^[4] m + d) ≤ G'' (g + d) := by
  have hG := hJImpl.1
  have hG' := hJ'.1
  obtain ⟨hlt, -, -, hiterImpl, hsum, -⟩ := iterateSuccPos G hG
  obtain ⟨hlt', -, -, hHltHJ, hsum', -, -, -, hHltHsum, -⟩ := iterateSuccPos G' hG'
  have hGG' : ∀ x, G x ≤ G' x := fun x => (hG.xLeJump x).trans (hJImpl.2 x)
  have hGEqHG : ∀ x, G' x ≤ G'' x := fun x => (hG'.xLeJump x).trans (hJ'.2 x)
  have hitImpl : ∀ n y, G^[n] y ≤ G'^[n] y := by
    intro n
    induction n with
    | zero => intro y; exact le_rfl
    | succ n ih =>
      intro y
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (hGG' _).trans (hG'.1 (ih y))
  have h5 : G (G^[4] m) = G^[5] m := (Function.iterate_succ_apply' G 4 m).symm
  set M := m + d with hM
  have hmM : m ≤ M := Nat.le_add_right m d
  have hMulBound_28 : d ≤ G^[30] M := (Nat.le_add_left d m).trans (hiterImpl 0 30 M M (by norm_num) le_rfl)
  have u1 : G (G^[4] m) ≤ G^[30] M := h5 ▸ hiterImpl 5 30 m M (by norm_num) hmM
  have primrecGtUnpair : G^[4] m ≤ G^[30] M := hiterImpl 4 30 m M (by norm_num) hmM
  have wittVector : G^[30] M ≤ G^[31] M := hiterImpl 30 31 M M (by norm_num) le_rfl
  have p1 := (hsum 30 M _ _ u1 primrecGtUnpair).2.1
  have p2 := (hsum 31 M _ _ p1 wittVector).2.1
  have s1 := (hsum 30 M _ _ primrecGtUnpair hMulBound_28).1
  have s2 := (hsum 31 M _ _ s1 s1).2.2.2.2.2
  have p2' : G (G^[4] m) * G^[4] m * G^[30] M ≤ G^[32] M := p2
  have tot : G (G^[4] m) * G^[4] m * G^[30] M + G (G^[4] m + d) ≤ G^[33] M := (hsum 32 M _ _ p2' s2).1
  have hHiterIdentity : m ≤ G' g := (hiterImpl 0 50 m m (by norm_num) le_rfl).trans hm
  have hMulVecEqZero : M ≤ G'^[2] (g + d) :=
    (hsum' 1 (g + d) m d (hHiterIdentity.trans (hG'.1 (Nat.le_add_right g d)))
      ((Nat.le_add_left d g).trans (hlt' _).le)).1
  have hy : ∀ y, G'^[35] y ≤ G'' y := fun y =>
    ((hHltHJ 35 99 y y (by norm_num) le_rfl).trans (by simpa using hHltHsum 1 (by norm_num) y)).trans (hJ'.2 y)
  have monicInProof_33 : G^[4] m ≤ G^[50] m := hiterImpl 4 50 m m (by norm_num) le_rfl
  refine ⟨hgm.trans (hiterImpl 0 4 m m (by norm_num) le_rfl), ?_, ?_⟩
  · rw [h5]
    exact ((hiterImpl 5 50 m m (by norm_num) le_rfl).trans hm).trans (hGEqHG g)
  · refine tot.trans ((hitImpl 33 M).trans (((hHltHJ 33 33 M _ le_rfl hMulVecEqZero).trans ?_).trans (hy (g + d))))
    rw [← Function.iterate_add_apply]

theorem monoHp {S : UltrafilterTendstoTendstoCharZero} {g g' : ℕ} {θ : S.k} (h : g ≤ g') (hS : S.GenCardCondition g θ) : S.GenCardCondition g' θ := by
  obtain ⟨inst, ⟨h1, ⟨μ, hμ, arithmeticEffectiveForm_60, hHbasis_15⟩, hι, hr, hM, hg, hρ, hc⟩, hL⟩ := hS
  refine ⟨inst, ⟨h1, ⟨μ, hμ, arithmeticEffectiveForm_60.mono h, hHbasis_15⟩, hι.trans h, hr.trans h, hM.trans h, hg.trans h,
    fun i => ?_, fun a b l => ?_⟩, fun j l => ?_⟩
  · obtain ⟨p, hp, hp'⟩ := hρ i
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hc a b l
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hL j l
    exact ⟨p, hp.mono h, hp'⟩

theorem boundedDegreeMvPolynomial {g : ℕ} {σ : Type} (i : σ) (hg : 1 ≤ g) : Bounded g (X i : MvPolynomial σ ℤ) :=
  ⟨by rw [totalDegree_X]; exact hg, by rw [support_X]; simp [Nat.one_le_two_pow]⟩

theorem boundedDegreeMvPolynomial_2 {g : ℕ} {σ : Type} : Bounded g (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp [Nat.one_le_two_pow]⟩

theorem aevalIdentity_37 {k L : Type} [Field k] [CommRing L] [Algebra k L] {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) (y : Fin (r + 1) → L) :
    aeval y (GeneratedCotangent.specialise θ q) = aeval (fun o => o.elim (algebraMap k L θ) y) q := by
  rw [GeneratedCotangent.specialise]
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

theorem generatedCotangentIdentity {k k' : Type} [Field k] [Field k'] (f : k →+* k') {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    map f (GeneratedCotangent.specialise θ q) = GeneratedCotangent.specialise (f θ) q := by
  rw [GeneratedCotangent.specialise, GeneratedCotangent.specialise]
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

theorem placeFinrankLeLogHeight {G G' G'' : ℕ → ℕ} (hJImpl : ClosedConditionDimCondition 1 G G') (hJ' : ClosedConditionDimCondition 1 G' G'') (hT : BallEtaleSizedIteratesData G)
    (hFPImpl : NumberFieldMvPolynomialCondition_54) (logMax_19 : CharZeroCardCondition_2 G G') (hBallMembership_3 : PointCondition_2 G) (mDifferentiableAt : CharZeroIsAlgClosedCondition_31 G)
    (hTSubsetIcc : PointSupportMatrixCondition G) (hTsubH : CharZeroLamCondition G) (hDE : FamGenCondition_3 G) (hPW : CharZeroMvPolynomialCondition_20 G) (S : UltrafilterTendstoTendstoCharZero)
    (hΛ : ∀ b, S.ω.Λ b = ∅) {g : ℕ} {θ : S.k} (hS : S.GenCardCondition g θ) (K : Type) [Field K] [Algebra S.k K]
    (o₁ : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K) (hgen : S.ω.IntermediateFieldAdjoinCondition_4 o₁ ζ) {ι' : Type} [Fintype ι']
    {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k} {e : ℕ} (hσ : ∀ i, (σ i).IsHomogeneous e)
    (hcard : Fintype.card ι' ≤ g) (sizedInProof_31 : ∀ i, Sized g θ (σ i)) (F : Type) [Field F] [NumberField F]
    [Algebra S.k F] [Algebra F S.E] [IsScalarTower S.k F S.E] {o : Fin (S.r + 1)} (x : Fin (S.r + 1) → F)
    (hx : S.ω.AevalCondition o x) (aevalInProof_84 : ∃ i, aeval x (σ i) ≠ 0) (V : Finset (FinitePlace F)) :
    placeFinrank e x (fun i => aeval x (σ i)) V ≤ (1 / (g + 1) : ℝ) * logHeight x +
      G'' g * ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) +
        atSum G'' g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  have hG : ValuationCondition G := hJImpl.1
  obtain ⟨hlt, -, -, hiterImpl, hsum, -⟩ := iterateSuccPos G hG
  set algebraMapInl_3 : Fin (S.r + 1) → S.E := fun l => algebraMap F S.E (x l) with finitePlace_28
  have hAevalEqAlgebraMap_14 : ∀ p : MvPolynomial (Fin (S.r + 1)) S.k, aeval algebraMapInl_3 p = algebraMap F S.E (aeval x p) := fun p => by
    rw [← MvPolynomial.aeval_algebraMap_apply]
    rfl
  have hAevalConditionEqMapZero : S.ω.AevalCondition o algebraMapInl_3 := ⟨hx.1, by simp [algebraMapInl_3, hx.2.1], fun i => by rw [hAevalEqAlgebraMap_14, hx.2.2 i, map_zero]⟩
  obtain ⟨m, Ω, _, _, _, _, _, ξ, T, hgm, hHiterIdentity, hξ, -, hbasis, hHbasisHspec, hspec, hAevalNeZero_3⟩ :=
    GPointConditionCondition_2.aevalNeZero_6 hG logMax_19 S hS
      (σ := (Empty.elim : Empty → MvPolynomial (Fin (S.r + 1)) S.k)) (fun i => Empty.elim i) hAevalConditionEqMapZero
      (fun i => Empty.elim i) le_rfl
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap S.E Ω).injective
  obtain ⟨submoduleBinaryPolynomial, hPoint_8⟩ : ∃ submoduleBinaryPolynomial : S.G.Point Ω, submoduleBinaryPolynomial.SrcCompatAevalIffTgtData ξ :=
    LogForms.Point.existsPoint (ω := S.ω) S.homogeneous hξ.2.2 ⟨o, hξ.1, by rw [hξ.2.1]; exact one_ne_zero⟩
  have hValuationIdentity_2 : S.GenCardCondition m θ := monoHp hgm hS
  obtain ⟨C, ⟨Γ⟩⟩ := mDifferentiableAt S m θ hValuationIdentity_2 Ω submoduleBinaryPolynomial o ξ T ⟨hξ, hPoint_8, hbasis.1, hHbasisHspec⟩ hbasis
  obtain ⟨γ, _, k', K', _, _, _, _, _, f, c, j₀, finiteIndexInProof, φ, Φ, U, T', expIdentity_35, hMulLeAdd, logInProof_170, hValueNeZero_30, hHsizeIdentity_3, hAevalIdentity_54, hcases⟩ :=
    baseChangeEqAlgebraMap hG hT hFPImpl S hΛ (monoHp (hlt m).le hValuationIdentity_2) K o₁ ζ hgen Γ
  set g₁ := G^[3] (G m) with hg₁
  have hIterateSuccApplyIdentity : g₁ = G^[4] m := (Function.iterate_succ_apply G 3 m).symm
  obtain ⟨hLeTransIdentity_15, hPowEqIterateSuccApply, hchain⟩ := gBound_9 hJImpl hJ' hgm (d := finrank ℚ F) hHiterIdentity
  rw [← hIterateSuccApplyIdentity] at hLeTransIdentity_15 hPowEqIterateSuccApply hchain
  have hm1 : 1 ≤ G m := (Nat.zero_le m).trans_lt (hlt m)
  have hHmonoIdentity_7 : G m ≤ g₁ := by rw [hIterateSuccApplyIdentity]; exact hiterImpl 1 4 m m (by norm_num) le_rfl
  set W : Option (Fin (S.r + 1)) → Ω := fun i => i.elim (algebraMap S.k Ω θ) ξ with hWdef
  set algebraMapIdentity_13 : Option (Fin (S.r + 1)) → F := fun i => i.elim (algebraMap S.k F θ) x with elimInProof_178
  set elimAlgebraMap_10 : Option (Fin (S.r + 1)) → S.E := fun i => i.elim (algebraMap S.k S.E θ) algebraMapInl_3 with elimAlgebraMap_12
  have hAevalEqAlgebraMap_10 : ∀ h : MvPolynomial (Option (Fin (S.r + 1))) ℤ, aeval elimAlgebraMap_10 h = algebraMap F S.E (aeval algebraMapIdentity_13 h) := by
    intro h
    rw [mvPolynomialIdentity_7]
    refine congrArg (fun v => aeval v h) (funext fun i => ?_)
    cases i with
    | none => exact IsScalarTower.algebraMap_apply S.k F S.E θ
    | some l => rfl
  have hWx : MvPolynomialAevalCondition_3 S.E W elimAlgebraMap_10 := by
    have h := GPointConditionCondition_2.elimGt_25 (algebraMap S.k S.E θ) hspec
    have e : W = fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.E Ω (algebraMap S.k S.E θ)) ξ := by
      funext i
      cases i with
      | none => exact IsScalarTower.algebraMap_apply S.k S.E Ω θ
      | some l => rfl
    rw [e]
    exact h
  have hSpecialisesEqBy_5 : Specialises W algebraMapIdentity_13 := by
    intro h h0
    have h1 := hWx (map (algebraMap ℤ S.E) h) (by rw [aeval_map_algebraMap]; exact h0)
    rw [aeval_map_algebraMap, hAevalEqAlgebraMap_10] at h1
    exact (map_eq_zero_iff _ (algebraMap F S.E).injective).1 h1
  have hAevalDistinct_55 : ∀ h : MvPolynomial (Option (Fin (S.r + 1))) ℤ, Bounded (G^[50] m) h → aeval W h ≠ 0 →
      aeval algebraMapIdentity_13 h ≠ 0 := fun h hb hW h0 => hAevalNeZero_3 h hb hW (by rw [hAevalEqAlgebraMap_10, h0, map_zero])
  set w : γ ⊕ Fin (S.r + 1) → K' := Sum.elim (fun j => algebraMap k' K' (c j)) finiteIndexInProof with starInProof_8
  have hquot : ∀ q, ∃ a b : MvPolynomial (Option (Fin (S.r + 1))) ℤ, Bounded (G m) a ∧ Bounded (G m) b ∧
      aeval W b ≠ 0 ∧ aeval W b * φ (w q) = aeval W a := by
    rintro (j | l)
    · rcases hcases j with h | ⟨i, h⟩ | ⟨i, b, h⟩
      · exact ⟨X none, 1, boundedDegreeMvPolynomial _ hm1, boundedDegreeMvPolynomial_2, by simp, by simp [w, h, W]⟩
      · rw [show φ (w (Sum.inl j)) = _ from h]
        exact Γ.quot i
      · rw [show φ (w (Sum.inl j)) = _ from h]
        exact (Γ.hExceptionalGtLam i b).2
    · exact ⟨X (some l), 1, boundedDegreeMvPolynomial _ hm1, boundedDegreeMvPolynomial_2, by simp, by simp [w, logInProof_170, W]⟩
  choose matrixInProof_10 rNeEval hqa hqb hPolynomialDistinct_2 hQEqAeval using hquot
  set arithmeticSearchHeights : γ ⊕ Fin (S.r + 1) → F := fun q => aeval algebraMapIdentity_13 (matrixInProof_10 q) / aeval algebraMapIdentity_13 (rNeEval q) with aevalMatrix
  have hAevalDistinct_53 : ∀ q, aeval algebraMapIdentity_13 (rNeEval q) ≠ 0 := fun q =>
    hAevalDistinct_55 _ ((hqb q).mono (hiterImpl 1 50 m m (by norm_num) le_rfl)) (hPolynomialDistinct_2 q)
  have hcons : ∀ q (t : MvPolynomial (Option (Fin (S.r + 1))) ℤ), φ (w q) = aeval W t → arithmeticSearchHeights q = aeval algebraMapIdentity_13 t := by
    intro q t ht
    have h0 := hSpecialisesEqBy_5 (rNeEval q * t - matrixInProof_10 q) (by rw [map_sub, map_mul, ← ht, hQEqAeval, sub_self])
    rw [map_sub, map_mul, sub_eq_zero] at h0
    show aeval algebraMapIdentity_13 (matrixInProof_10 q) / aeval algebraMapIdentity_13 (rNeEval q) = aeval algebraMapIdentity_13 t
    rw [← h0, mul_div_cancel_left₀ _ (hAevalDistinct_53 q)]
  have hLamBound_4 : Homogeneous fun i => map f (S.ρ i) := fun i => by
    obtain ⟨e', heImpl⟩ := S.homogeneous i
    exact ⟨e', heImpl.map f⟩
  have hValueNonneg_27 : ∀ b, (S.ω.baseChangeImpl f).Λ b = ∅ := hΛ
  have hCardEqBy_29 : Fintype.card γ + S.r + 1 ≤ g₁ := by
    have := expIdentity_35.2.1
    omega
  let E' : FieldCharZeroCharZeroQuotData := { K := K', τ := U ⊕ T', y := depInProof_14 c U finiteIndexInProof T', indep := expIdentity_35.2.2.2.2.1 }
  have finInfLeD : E'.FamImpl (G g₁) w := by
    refine ⟨?_, ?_, ?_⟩
    · show Fintype.card (U ⊕ T') ≤ G g₁
      rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
      have h1 : U.card ≤ Fintype.card γ := Finset.card_le_univ U
      have h2 : T'.card ≤ S.r + 1 := by simpa using Finset.card_le_univ T'
      have := hlt g₁
      omega
    · rw [Fintype.card_sum, Fintype.card_fin]
      have := hlt g₁
      omega
    · rintro (j | l)
      · exact (hHsizeIdentity_3 j).mono (hlt g₁).le
      · exact (expIdentity_35.2.2.2.2.2.2 l).1.mono (hlt g₁).le
  obtain ⟨h, coneInProof_47, hHEqEval, hz⟩ := hDE E' (G g₁) (γ ⊕ Fin (S.r + 1)) w finInfLeD hAevalIdentity_54
  have hφw : aeval (fun q => φ (w q)) h ≠ 0 := by
    rw [← mvPolynomialIdentity_7 φ w h]
    exact (map_ne_zero φ).2 hHEqEval
  have hM : G (G m + G (G g₁) + Fintype.card (γ ⊕ Fin (S.r + 1))) ≤ G^[50] m := by
    have e6 : G (G g₁) = G^[6] m := by rw [hIterateSuccApplyIdentity]; simp only [Function.iterate_succ_apply']
    have a1 : G m ≤ G^[6] m := hiterImpl 1 6 m m (by norm_num) le_rfl
    have a3 : Fintype.card (γ ⊕ Fin (S.r + 1)) ≤ G^[7] m := by
      rw [Fintype.card_sum, Fintype.card_fin]
      exact (show Fintype.card γ + (S.r + 1) ≤ G^[4] m by rw [← hIterateSuccApplyIdentity]; omega).trans
        (hiterImpl 4 7 m m (by norm_num) le_rfl)
    have b1Impl := (hsum 6 m _ _ a1 (e6 ▸ le_rfl : G (G g₁) ≤ G^[6] m)).1
    have b2Impl := (hsum 7 m _ _ b1Impl a3).1
    exact (hsum 8 m _ _ b2Impl b2Impl).2.2.2.2.2.trans (hiterImpl 9 50 m m (by norm_num) le_rfl)
  have hAevalDistinct_48 : aeval arithmeticSearchHeights h ≠ 0 := by
    have h1 := GPointConditionCondition_2.aevalNeZero_14 hG hM W elimAlgebraMap_10 hAevalNeZero_3 matrixInProof_10 rNeEval (fun j => ⟨hqa j, hqb j⟩)
      (fun q => φ (w q)) hPolynomialDistinct_2 hQEqAeval h coneInProof_47 hφw
    have e : (fun j => aeval elimAlgebraMap_10 (matrixInProof_10 j) / aeval elimAlgebraMap_10 (rNeEval j)) = fun j => algebraMap F S.E (arithmeticSearchHeights j) := by
      funext j
      simp only [arithmeticSearchHeights, hAevalEqAlgebraMap_10, map_div₀]
    rw [e, ← mvPolynomialIdentity_7 (algebraMap F S.E) arithmeticSearchHeights h] at h1
    exact fun h0 => h1 (by rw [h0, map_zero])
  obtain ⟨A, ψ, -, hwA, -, -, incInProof_3, -⟩ := GPointConditionCondition_2.hwEqZero W elimAlgebraMap_10 hWx matrixInProof_10 rNeEval
    (fun q => φ (w q)) (fun q => by rw [hAevalEqAlgebraMap_10]; exact (map_ne_zero _).2 (hAevalDistinct_53 q)) hQEqAeval (Empty.elim : Empty → Ω)
    (Empty.elim : Empty → Polynomial (MvPolynomial (γ ⊕ Fin (S.r + 1)) ℤ)) (fun l => l.elim) (fun l => l.elim)
  have hSpecialisesEqBy_4 : Specialises w arithmeticSearchHeights := by
    have h1 := GPointConditionCondition_2.specialisesInProof A ψ (fun q => φ (w q)) hwA arithmeticSearchHeights fun q => by
      rw [incInProof_3 q, hAevalEqAlgebraMap_10, hAevalEqAlgebraMap_10, ← map_div₀]
    intro p hp
    exact h1 p (by rw [← mvPolynomialIdentity_7 φ w p, hp, map_zero])
  obtain ⟨z', hdefImpl, hvalImpl⟩ := hz F arithmeticSearchHeights hSpecialisesEqBy_4 hAevalDistinct_48
  have hValuationIdentity_32 : ∀ l, z'.val (finiteIndexInProof l) = x l := fun l => by
    rw [show finiteIndexInProof l = w (Sum.inr l) from rfl, hvalImpl, hcons (Sum.inr l) (X (some l)) (by simp [w, logInProof_170, W])]
    simp [algebraMapIdentity_13]
  have hAlgebraMapIdentity_60 : z'.val (algebraMap k' K' (f θ)) = algebraMap S.k F θ := by
    rw [← hMulLeAdd, show algebraMap k' K' (c j₀) = w (Sum.inl j₀) from rfl, hvalImpl,
      hcons (Sum.inl j₀) (X none) (by simp [w, hMulLeAdd, hValueNeZero_30, W])]
    simp [algebraMapIdentity_13]
  have hGInProof_9 : ∀ q, w q ∈ z'.A := fun q => (hdefImpl _ (finInfLeD.2.2 q)).1
  have hShapeEqMulPow : ∀ i, z'.val (aeval finiteIndexInProof (map f (σ i))) = aeval x (σ i) := by
    intro i
    obtain ⟨q, -, hq⟩ := sizedInProof_31 i
    rw [← hq, generatedCotangentIdentity, aevalIdentity_37, aevalIdentity_37]
    have e : (fun o : Option (Fin (S.r + 1)) => o.elim (algebraMap k' K' (f θ)) finiteIndexInProof) =
        fun o => o.elim (w (Sum.inl j₀)) fun l => w (Sum.inr l) := by
      funext o
      cases o <;> simp [w, hMulLeAdd]
    rw [e, mvPolynomialIdentity_3 z' _ (fun o => by
      cases o with
      | none => exact hGInProof_9 (Sum.inl j₀)
      | some l => exact hGInProof_9 (Sum.inr l))]
    refine congrArg (fun v => aeval v q) (funext fun o => ?_)
    cases o with
    | none => exact (congrArg z'.val (by simp [w, hMulLeAdd])).trans hAlgebraMapIdentity_60
    | some l => exact hValuationIdentity_32 l
  have hAevalIdentity_39 : ∀ p : MvPolynomial (Fin (S.r + 1)) S.k, φ (aeval finiteIndexInProof (map f p)) = aeval ξ p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp [hValueNeZero_30]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp [hp, logInProof_170]
  have hAevalDistinct_58 : ∃ i, aeval finiteIndexInProof (map f (σ i)) ≠ 0 := by
    obtain ⟨i, hi⟩ := aevalInProof_84
    refine ⟨i, fun h0 => hi ?_⟩
    have h1 : aeval ξ (σ i) = 0 := by rw [← hAevalIdentity_39, h0, map_zero]
    have h2 := hspec (map (algebraMap S.k S.E) (σ i)) (by rw [aeval_map_algebraMap]; exact h1)
    rw [aeval_map_algebraMap, hAevalEqAlgebraMap_14] at h2
    exact (map_eq_zero_iff _ (algebraMap F S.E).injective).1 h2
  have hAevalIdentity_14 : ∀ i, MvPolynomialBoundedDegreeCondition_7 g₁ c (map f (σ i)) := by
    intro i
    obtain ⟨q, hRenameInl_2, hq⟩ := sizedInProof_31 i
    refine ⟨rename (fun o : Option (Fin (S.r + 1)) => o.elim (Sum.inl j₀) Sum.inr) q, (hRenameInl_2.rename _).mono hLeTransIdentity_15, ?_⟩
    rw [← hq, generatedCotangentIdentity, aeval_rename, GeneratedCotangent.specialise]
    exact congrArg (fun v => aeval v q) (funext fun o => by cases o <;> simp [hMulLeAdd])
  have hEqImpl := LogForms.baseChangeInProof_2 hFPImpl S.homogeneous S.ω S.G S.spanning S.closed K o₁ ζ hgen hΛ f o finiteIndexInProof
    Φ.mvPolynomialInProof_35
  have hNo := LogForms.existsLiftAeval_2 hLamBound_4 Φ hValueNonneg_27 (fun i => ⟨e, (hσ i).map f⟩) hAevalDistinct_58
  have key := hPW g₁ γ k' c S.r S.ι (fun i => map f (S.ρ i)) hLamBound_4 (S.ω.baseChangeImpl f) K' o finiteIndexInProof Φ U T' expIdentity_35 hEqImpl ι'
    (fun i => map f (σ i)) e (fun i => (hσ i).map f) (hcard.trans hLeTransIdentity_15) hAevalIdentity_14 hNo F z' hdefImpl V
  have hxv : (fun l => z'.val (finiteIndexInProof l)) = x := funext hValuationIdentity_32
  have supportedInProof : (fun i => z'.val (aeval finiteIndexInProof (map f (σ i)))) = fun i => aeval x (σ i) := funext hShapeEqMulPow
  rw [hxv, supportedInProof] at key
  unfold LogForms.logHeightFinrank_6 at key
  rw [valueEqZero_145 _ hValueNonneg_27, zero_add] at key
  have mvPolynomialInProof_45 : G m ≤ G^[5] m := hiterImpl 1 5 m m (by norm_num) le_rfl
  have hB : ∀ j, logHeight₁ (z'.val (algebraMap k' K' (c j))) ≤
      (G^[30] (m + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
    intro j
    rw [show algebraMap k' K' (c j) = w (Sum.inl j) from rfl, hvalImpl]
    exact logHeightLeFinrank_38 hG hT hBallMembership_3 hTSubsetIcc hTsubH S hΛ hValuationIdentity_2 K o₁ ζ hgen Γ F x hSpecialisesEqBy_5 hAevalDistinct_55 (φ (w (Sum.inl j))) (hcases j)
      (matrixInProof_10 _) (rNeEval _) ((hqa _).mono mvPolynomialInProof_45) ((hqb _).mono mvPolynomialInProof_45) (hPolynomialDistinct_2 _) (hQEqAeval _)
  set d := finrank ℚ F with hd
  set submoduleInProof_23 := 1 + Real.log |(discr F : ℝ)| with hAddLeL
  set B := (G^[30] (m + d) : ℝ) with hBdefImpl
  have hL : 0 ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hL1Impl : 0 ≤ submoduleInProof_23 := by linarith
  have hCsubN : 0 ≤ ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) :=
    Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  have listHeightLog : 0 ≤ logHeight x := logHeight_nonneg x
  have hUnivEqHcard : (Fintype.card γ : ℝ) ≤ g₁ := by exact_mod_cast (by omega : Fintype.card γ ≤ g₁)
  have hAlgebraMapIdentity_8 : 0 ≤ B * submoduleInProof_23 := mul_nonneg (Nat.cast_nonneg _) hL1Impl
  have hRangeEqInfinitePlace : ∑ j, logHeight₁ (z'.val (algebraMap k' K' (c j))) ≤ (g₁ : ℝ) * (B * submoduleInProof_23) := by
    calc _ ≤ ∑ _j : γ, B * submoduleInProof_23 := Finset.sum_le_sum fun j _ => hB j
      _ = (Fintype.card γ : ℝ) * (B * submoduleInProof_23) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hUnivEqHcard hAlgebraMapIdentity_8
  have hMulBound_24 : 1 / ((g₁ : ℝ) + 1) ≤ 1 / ((g : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hLeTransIdentity_15 1)
  have t1 := mul_le_mul_of_nonneg_right hMulBound_24 listHeightLog
  have t2 := mul_le_mul_of_nonneg_right (show (G g₁ : ℝ) ≤ G'' g by exact_mod_cast hPowEqIterateSuccApply) hCsubN
  have t3Impl : (G g₁ : ℝ) * ∑ j, logHeight₁ (z'.val (algebraMap k' K' (c j))) ≤ G g₁ * ((g₁ : ℝ) * (B * submoduleInProof_23)) :=
    mul_le_mul_of_nonneg_left hRangeEqInfinitePlace (Nat.cast_nonneg _)
  have hGEqBy : (G g₁ : ℝ) * g₁ * B + G (g₁ + d) ≤ G'' (g + d) := by
    simp only [hBdefImpl]
    exact_mod_cast hchain
  have univPiFinset := mul_le_mul_of_nonneg_right hGEqBy hL1Impl
  have e4 : ((G g₁ : ℝ) * g₁ * B + G (g₁ + d)) * submoduleInProof_23 = (G g₁ : ℝ) * ((g₁ : ℝ) * (B * submoduleInProof_23)) + G (g₁ + d) * submoduleInProof_23 := by ring
  unfold atSum
  linarith [key, t1, t2, t3Impl, univPiFinset, e4]

end GCondition_13

open GCondition_13 in
theorem gCondition_7 : GCondition_13 := by
  intro hFPImpl G G' G'' hJImpl hJ' hT logMax_19 hBallMembership_3 mDifferentiableAt hTSubsetIcc hTsubH hDE hPW g k _ _ θ r ι _ ρ hρ ω G₀ hspImpl hclImpl hΛ hsize hPowEqMatrix K _ _ o
    ζ hgen ι' _ σ e hσ hcard sizedInProof_31 F _ _ _ z hz0Impl hzρ subringInProof_506 V
  haveI : Module.Finite k F := Module.Finite.of_restrictScalars_finite ℚ k F
  haveI : IsAlgClosure k (AlgebraicClosure F) := IsAlgClosure.ofAlgebraic k F (AlgebraicClosure F)
  obtain ⟨b, hb⟩ : ∃ b, z b ≠ 0 := by
    by_contra h
    push_neg at h
    exact hz0Impl (funext h)
  set x : Fin (r + 1) → F := (z b)⁻¹ • z with hxdef
  have hxs : ∀ {e' : ℕ} {p : MvPolynomial (Fin (r + 1)) k}, p.IsHomogeneous e' → aeval x p = (z b)⁻¹ ^ e' * aeval z p :=
    fun hp => CharZeroMvPolynomialCondition.aevalEqAlgebraMap_2 hp _ _
  have hAddBound_28 : placeFinrank e z (fun i => aeval z (σ i)) V = placeFinrank e x (fun i => aeval x (σ i)) V := by
    have h := placeFinrankIdentity e x (fun i => aeval x (σ i)) hb V
    simp only [hxdef, smul_smul, mul_inv_cancel₀ hb, one_smul] at h
    rw [← h]
    congr 1
    funext i
    rw [hxs (hσ i), ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hb, one_pow, one_mul]
  have hh : logHeight x = logHeight z := logHeight_smul_eq_logHeight z (inv_ne_zero hb)
  rw [hAddBound_28, ← hh]
  have hx : ω.AevalCondition b x := ⟨hΛ b, by simp [x, hb], fun i => by
    obtain ⟨e', heImpl⟩ := hρ i
    rw [hxs heImpl, hzρ i, mul_zero]⟩
  have aevalInProof_84 : ∃ i, aeval x (σ i) ≠ 0 := by
    obtain ⟨i, hi⟩ := subringInProof_506
    exact ⟨i, by rw [hxs (hσ i)]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hb)) hi⟩
  exact placeFinrankLeLogHeight hJImpl hJ' hT hFPImpl logMax_19 hBallMembership_3 mDifferentiableAt hTSubsetIcc hTsubH hDE hPW
    ⟨k, r, ι, ρ, hρ, ω, G₀, hspImpl, hclImpl, AlgebraicClosure F⟩ hΛ ⟨inferInstance, hsize, hPowEqMatrix⟩ K o ζ hgen hσ hcard sizedInProof_31 F
    x hx aevalInProof_84 V

end Corollaries.LogCotangent
