import P.TranscendenceValuations.ValuationLemmas.AdjoinAdjoinLe
import P.TranscendenceValuations.ValuationLemmas.IioIsNoetherianRing

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuationHeightToolkit.DerivationMvPowerSeriesCondition
open MvPolynomial IntermediateField ValuationLemmas
noncomputable section
variable {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] {S : TwoLeIdealMvPolynomialTrdegData k} {O V : ValuationSubring Ω}
  {x x' : S.ι → Ω} {y y' : ℤ → S.ι → Ω} {D D' : Ideal S.R}

theorem detLogEqE (hS : S.lamInProof) (l : ℕ) (h : D.IsPrime) (h' : S.I ≤ D) : S.Loc l D (S.detLog l D) ∧ 0 < S.detLog l D ∧
    S.detLog l D ≤ S.d ^ (l * S.n) ∧ ∀ e, S.Loc l D e → S.detLog l D = e := by
  obtain ⟨e, h1, h2, h3, h4⟩ := S.algebraMapMemPolynomial hS l h h'
  have : S.detLog l D = e := h4 _ (Nat.sInf_mem (s := {e | S.Loc l D e}) ⟨e, h3⟩)
  rw [this]
  exact ⟨h3, h1, h2, fun e' he => (h4 e' he).symm⟩
theorem pushBound (h : D.IsPrime) (h' : S.I ≤ D) (l : ℕ) : (S.push^[l] D).IsPrime ∧ S.I ≤ S.push^[l] D ∧
    (S.IsPrimeTrdegCondition (S.push^[l] D) ↔ S.IsPrimeTrdegCondition D) := by
  induction l with
  | zero => exact ⟨h, h', Iff.rfl⟩
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    have := ih.1
    exact ⟨Ideal.comap_isPrime _ _, fun P hP => ih.2.1 (S.maps P hP), (S.pushIff_2 ih.1 ih.2.1).trans ih.2.2⟩
theorem detLogIdentity_5 (hS : S.lamInProof) (h : D.IsPrime) (h' : S.I ≤ D) (a b : ℕ) :
    S.detLog (a + b) D = S.detLog a D * S.detLog b (S.push^[a] D) ∧ S.detLog 0 D = 1 := by
  have hp := pushBound h h' a
  refine ⟨(detLogEqE hS _ h h').2.2.2 _ (S.locInProof_29 hS (detLogEqE hS a h h').1 (detLogEqE hS b hp.1 hp.2.1).1), ?_⟩
  have := detLogEqE hS 0 h h'
  have h2 := this.2.2.1
  rw [zero_mul, pow_zero] at h2
  exact le_antisymm h2 this.2.1
omit [IsAlgClosed k] in
theorem aevalMemAdjoin {ι : Type} {t : ι → Ω} (hO : Over k O) (ht : ∀ i, t i ∈ O) (P : MvPolynomial ι k) : aeval t P ∈ O :=
  uMemO hO ht (isIntegralAeval t P)
omit [IsAlgClosed k] in
theorem pushInProof_19 (h : OverValuationCondition O x D) (l : ℕ) : OverValuationCondition O (S.eNNRealIdentity^[l] x) (S.push^[l] D) := by
  induction l with
  | zero => exact h
  | succ l ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine ⟨ih.1, fun i => aevalMemAdjoin ih.1 ih.2.1 _, fun P => (ih.2.2 (bind₁ S.F P)).trans ?_⟩
    rw [aeval_bind₁]; rfl
omit [IsAlgClosed k] in
theorem powEqSub_6 (h : S.GeneralPositionIdealCondition y) (b : ℤ) (l : ℕ) : S.eNNRealIdentity^[l] (y b) = y (b - l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply', ih, ← h.2 (b - (l + 1 : ℕ))]
    congr 2; push_cast; ring
omit [IsAlgClosed k] in
theorem cellLeExp (h : S.ValuationSubringMvPolynomial y y') (b : ℤ) : ∃ l₀ : ℕ, ∀ l ≥ l₀, S.eNNRealIdentity^[l] (y' b) = S.eNNRealIdentity^[l] (y b) := by
  obtain ⟨a, ha⟩ := h.meet
  refine ⟨(b - a).toNat, fun l hl => ?_⟩
  rw [powEqSub_6 h.trdegInProof, powEqSub_6 h.trdegInProof_2, show b - l = a - ((a - (b - l)).toNat : ℤ) by omega, ← powEqSub_6 h.trdegInProof,
    ← powEqSub_6 h.trdegInProof_2, ha]
theorem isIntegralIffPolynomial (h : S.subringInProof_3 x) (h' : S.subringInProof_3 x') {l l' : ℕ} (he : S.eNNRealIdentity^[l] x = S.eNNRealIdentity^[l'] x') (a : Ω) :
    IsIntegral (coeffIffRange k x) a ↔ IsIntegral (coeffIffRange k x') a := by
  have : ∀ (x : S.ι → Ω) (l : ℕ), S.subringInProof_3 x → (IsIntegral (coeffIffRange k x) a ↔ IsIntegral (coeffIffRange k (S.eNNRealIdentity^[l] x)) a) := fun x l h =>
    ⟨isIntegralInProof_28 (isIntegralInProof_56 h l),
      isIntegralInProof_28 fun j => isIntegral_algebraMap (x := (⟨_, powMemP x l j⟩ : coeffIffRange k x))⟩
  rw [this x l h, this x' l' h', he]
omit [IsAlgClosed k] in
theorem aevalIdentity_468 (P : MvPolynomial (ℤ × S.ι) k) : ∀ᶠ b in Filter.atTop, ∃ P' : S.R, ∀ w : ℤ → S.ι → Ω, S.GeneralPositionIdealCondition w →
    aeval (fun p : ℤ × S.ι => w p.1 p.2) P = aeval (w b) P' := by
  have hX : ∀ (l : ℕ) (i), ∃ P' : S.R, ∀ x : S.ι → Ω, S.eNNRealIdentity^[l] x i = aeval x P' := fun l => by
    induction l with
    | zero => exact fun i => ⟨X i, fun x => by simp⟩
    | succ l ih =>
      intro i
      obtain ⟨P, hP⟩ := ih i
      exact ⟨bind₁ S.F P, fun x => by rw [Function.iterate_succ_apply, hP, aeval_bind₁]; rfl⟩
  induction P using MvPolynomial.induction_on with
  | C a => exact Filter.Eventually.of_forall fun b => ⟨C a, fun w _ => by simp⟩
  | add p q hp hq =>
    filter_upwards [hp, hq] with b ⟨p', h1⟩ ⟨q', h2⟩
    exact ⟨p' + q', fun w hw => by rw [map_add, map_add, h1 w hw, h2 w hw]⟩
  | mul_X p n hp =>
    filter_upwards [hp, Filter.eventually_ge_atTop n.1] with b ⟨p', h1⟩ hb
    obtain ⟨q', h2⟩ := hX (b - n.1).toNat n.2
    refine ⟨p' * q', fun w hw => ?_⟩
    rw [map_mul, map_mul, h1 w hw, ← h2, powEqSub_6 hw, aeval_X, show b - ((b - n.1).toNat : ℤ) = n.1 by omega]
theorem existsIsAlgebraicFderivIdentity [IsAlgClosed Ω] (mvPowerSeriesPderiv : S.AlgImpl Ω) (h : S.GeneralPositionIdealCondition y) (h' : S.GeneralPositionIdealCondition y') :
    ∃ τ : Ω ≃ₐ[k] Ω, ∀ b, τ ∘ y b = y' b := by
  have ha : ∀ w : ℤ → S.ι → Ω, S.GeneralPositionIdealCondition w → Algebra.IsAlgebraic (fderivIdentity_3 k fun p : ℤ × S.ι => w p.1 p.2) Ω := fun w hw =>
    isAlgebraicAdjoin_3 (adjoin.mono k _ _ (by rintro _ ⟨i, rfl⟩; exact ⟨(0, i), rfl⟩)) (mvPowerSeriesPderiv _ (hw.1 0))
  obtain ⟨τ, hτ⟩ := algebraicNumbersIdentity_3 (k := k) (Ideal.ext fun P => by
    obtain ⟨b, P', hP⟩ := (aevalIdentity_468 (Ω := Ω) P).exists
    have := SetLike.ext_iff.1 ((h.1 b).trans (h'.1 b).symm) P'
    simp only [colLeSpan, RingHom.mem_ker] at this ⊢
    rw [hP y h, hP y' h', this]) (ha y h) (ha y' h')
  exact ⟨τ, fun b => funext fun i => congrFun hτ (b, i)⟩
omit [IsAlgClosed k] in
theorem ringHomMemKerEq_2 {ι L : Type} [Field L] [Algebra k L] (f : L →ₐ[k] Ω) (w : ι → L) : colLeSpan k (f ∘ w) = colLeSpan k w := by
  ext P
  simp only [colLeSpan, RingHom.mem_ker]
  rw [show aeval (f ∘ w) P = f (aeval w P) from (comp_aeval_apply w f P).symm, map_eq_zero]
omit [IsAlgClosed k] in
theorem powIdentityLamEq {ι : Type} (τ : Ω ≃ₐ[k] Ω) (w : ι → Ω) : colLeSpan k (τ ∘ w) = colLeSpan k w := ringHomMemKerEq_2 (τ : Ω →ₐ[k] Ω) w
theorem addGt_195 (h : S.GeneralPositionIdealCondition y) (τ : Ω ≃ₐ[k] Ω) (c : ℤ) : S.GeneralPositionIdealCondition fun b => τ ∘ y (b + c) := by
  refine ⟨fun b => (powIdentityLamEq τ _).trans (h.1 _), fun b => ?_⟩
  show S.eNNRealIdentity^[1] (τ ∘ y (b + 1 + c)) = τ ∘ y (b + c)
  rw [powIdentity_92, powEqSub_6 h]
  congr 2; push_cast; ring
theorem addGt_122 (hS : S.lamInProof) (h : S.ValuationSubringMvPolynomial y y') (τ : Ω ≃ₐ[k] Ω) (c : ℤ) :
    S.ValuationSubringMvPolynomial (fun b => τ ∘ y (b + c)) fun b => τ ∘ y' (b + c) :=
  TwoLeIdealMvPolynomialTrdegData.ValuationSubringMvPolynomial.hzMeet S hS h (addGt_195 h.trdegInProof τ c) (addGt_195 h.trdegInProof_2 τ c) c fun b => by
    rw [← Sum.comp_elim, powIdentityLamEq]
omit [IsAlgClosed k] in
theorem finiteEmptyBelowIdentity (h : S.GeneralPositionIdealCondition y) : S.ValuationSubringMvPolynomial y y :=
  ⟨h, h, ⟨0, rfl⟩, ∅, Set.finite_empty, fun _ _ _ _ _ _ _ _ _ => ⟨fun a ha => ⟨a, ha, rfl⟩, fun a ha => ⟨a, ha, rfl⟩⟩⟩
theorem belowIdentity [IsAlgClosed Ω] (mvPowerSeriesPderiv : S.AlgImpl Ω) (h : S.GeneralPositionImpl x) (h' : S.GeneralPositionImpl x') (hc : OverValuationCondition V x D) (hc' : OverValuationCondition O x' D') (hle : D ≤ D') :
    ∃ τ : Ω ≃ₐ[k] Ω, τ ∘ x = x' ∧ BelowInProof k x V (O.comap (τ : Ω →+* Ω)) := by
  obtain ⟨τ, hτ⟩ := algebraicNumbersIdentity_3 (k := k) (h.trans h'.symm) (mvPowerSeriesPderiv _ h) (mvPowerSeriesPderiv _ h')
  rw [← hτ] at hc'
  have h0 := (comapIff_2 τ _ _).2 hc'
  obtain ⟨ρ, h1, h2⟩ := valuationLtOne (V := V) (O := O.comap (τ : Ω →+* Ω)) (coeffIffRange k x) (isIntegrallyClosedInProof_4 h) (isAlgebraicInProof_29 (mvPowerSeriesPderiv _ h))
    (fun a ha => by obtain ⟨P, rfl⟩ := rangeIffCoeff.1 ha; exact aevalMemAdjoin hc.1 hc.2.1 P)
    (fun a ha => by obtain ⟨P, rfl⟩ := rangeIffCoeff.1 ha; exact aevalMemAdjoin h0.1 h0.2.1 P)
    (fun a ha hvImpl => by obtain ⟨P, rfl⟩ := rangeIffCoeff.1 ha; exact (h0.2.2 P).1 (hle ((hc.2.2 P).2 hvImpl)))
  refine ⟨τ * ρ, ?_, fun a ha hvImpl => (comapIffValuation_13 _ _ _).2 ((comapIffValuation_13 (τ : Ω →+* Ω) O (ρ a)).1 (h2 a ha hvImpl))⟩
  rw [← hτ]; funext i
  show τ (ρ (x i)) = τ (x i)
  rw [h1 _ (Algebra.subset_adjoin ⟨i, rfl⟩)]
theorem existsHeWithZero [IsAlgClosed Ω] (mvPowerSeriesPderiv : S.AlgImpl Ω) (h : S.GeneralPositionImpl x) (hc : OverValuationCondition O x D') (hD : D.IsPrime) (hI : S.I ≤ D)
    (hle : D ≤ D') : ∃ V, OverValuationCondition V x D ∧ BelowInProof k x V O := by
  obtain ⟨V, hV⟩ := existsValuationSubring x hD (h.le.trans hI)
  obtain ⟨τ, h1, h2⟩ := belowIdentity mvPowerSeriesPderiv h h hV hc hle
  have h3 : ∀ i, τ.symm (x i) = x i := fun i => τ.symm_apply_eq.2 (congrFun h1 i).symm
  refine ⟨V.comap (τ.symm : Ω →+* Ω), (comapIff_2 τ.symm _ _).2 (by rwa [show τ.symm ∘ x = x from funext h3]),
    fun a ha hvImpl => ?_⟩
  have := (comapIffValuation_13 _ _ _).1 (h2 _ (isIntegralAdjoin_4 h3 ha) ((comapIffValuation_13 _ _ _).1 hvImpl))
  simpa using this
theorem isAlgebraicAdjoin_2 (h : S.GeneralPositionImpl x) (ha : Algebra.IsAlgebraic (S.detIdentity_2 x) Ω) : S.AlgImpl Ω := fun x' h' => by
  have e1 := trdeg_add_eq k (S.detIdentity_2 x) (A := Ω)
  have e2 := trdeg_add_eq k (S.detIdentity_2 x') (A := Ω)
  have e3Impl : Algebra.trdeg k (S.detIdentity_2 x) = S.n := (S.gEqZero (subringInProof_122 h)).1 h
  have e4 : Algebra.trdeg k (S.detIdentity_2 x') = S.n := (S.gEqZero (subringInProof_122 h')).1 h'
  rw [trdeg_eq_zero (A := Ω), e3Impl] at e1
  rw [e4, ← e1, add_comm, add_comm _ 0, Cardinal.add_nat_inj] at e2
  exact trdeg_eq_zero_iff.1 e2
theorem pushIdentity_7 (S : TwoLeIdealMvPolynomialTrdegData k) (l : ℕ) : S.push^[l] S.I = S.I := by
  obtain ⟨L, _, _, w, hw, -⟩ := S.appIdentity_2
  have := powEqPush w l
  rw [(generalPositionIff_2 (subringInProof_122 hw) l).2 hw, hw] at this
  exact this.symm
theorem hcritAppIdentity (hS : S.lamInProof) : {c | S.IsPrimeTrdegCondition c ∧ S.LocGeneralPositionCondition c}.Finite := by
  obtain ⟨Δ, h1, -, h2, -⟩ := S.existsIsAlgClosedSubring hS
  exact (S.appIdentityIntermediateFieldMem (g := bind₁ S.F Δ) fun h => h1 ((pushIdentity_7 S 1).le h)).subset fun c hc =>
    ⟨hc.1, h2 c hc.1.1 hc.1.2.1 hc.2⟩
omit [IsAlgClosed k] in
theorem existsEqAddOfLeIterateAddApplySubset {l l' : ℕ} (h : l ≤ l') : S.isOpenMemTarget O l x ⊆ S.isOpenMemTarget O l' x := fun w hw => by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' h
  exact ⟨hw.1, by rw [Function.iterate_add_apply, Function.iterate_add_apply, hw.2.1], hw.2.2⟩
theorem valuationLtOne_23 [IsAlgClosed Ω] (hS : S.lamInProof) (h : S.GeneralPositionImpl x) (hc : OverValuationCondition V x D) (hc' : OverValuationCondition O x D') (hb : BelowInProof k x V O) {l : ℕ}
    (h₁ : x' ∈ S.isOpenMemTarget O l x) (h₂ : x' ∉ S.isOpenMemTarget V l x) : S.detLog l D < S.detLog l D' := by
  have hX : ∀ (w : S.ι → Ω) (i), IsIntegral (coeffIffRange k w) (w i) := fun w i => by simpa using isIntegralAeval (k := k) w (X i)
  rw [← (detLogEqE hS l (isPrimeLeD hc).1 ((subringInProof_122 h).trans (isPrimeLeD hc).2)).1 Ω x V h hc,
    ← (detLogEqE hS l (isPrimeLeD hc').1 ((subringInProof_122 h).trans (isPrimeLeD hc').2)).1 Ω x O h hc']
  refine Set.ncard_lt_ncard ⟨fun w hw => ⟨hw.1, hw.2.1, fun i => hb _ ?_ (hw.2.2 i)⟩, fun hs => h₂ (hs h₁)⟩
    ((S.sMembership l _).subset fun w hw => ⟨hw.1, hw.2.1⟩)
  exact ((isIntegralIffPolynomial hw.1 (subringInProof_122 h) hw.2.1 _).1 (hX w i)).sub (hX x i)
omit [IsAlgClosed k] in
theorem detIdentityIdentity_37 (τ : Ω ≃ₐ[k] Ω) (x : S.ι → Ω) : S.detIdentity_2 (τ ∘ x) = (S.detIdentity_2 x).map (τ : Ω →ₐ[k] Ω) := by
  rw [TwoLeIdealMvPolynomialTrdegData.detIdentity_2, TwoLeIdealMvPolynomialTrdegData.detIdentity_2, adjoin_map, Set.range_comp]; rfl
omit [IsAlgClosed k] in
theorem comapIffMapPow (τ : Ω ≃ₐ[k] Ω) (h : S.ValuationSubringIdealCondition x x' D) : S.ValuationSubringIdealCondition (τ ∘ x) (τ ∘ x') D := by
  intro O D' h1 h2 h3 a ha
  rw [detIdentityIdentity_37] at ha ⊢
  obtain ⟨a, ha, rfl⟩ := ha
  obtain ⟨r, b, hb, e⟩ := h _ D' h1 h2 ((comapIff_2 τ _ _).2 h3) a ha
  refine ⟨r, τ b, ⟨b, hb, rfl⟩, ?_⟩
  rw [← map_pow] at e
  have := le_antisymm ((finrankLeDegree _ _ _ _).1 e.le) ((finrankLeDegree _ _ _ _).1 e.ge)
  simpa using this
omit [IsAlgClosed k] in
theorem iterateAddApply {C : Set (Ideal S.R)} {i : ℕ} (h : S.LeadInlCarrier C (S.push^[i] D)) : S.LeadInlCarrier C D := fun j c hc e =>
  h (i + j) c hc (by rw [Function.iterate_add_apply, e])

end
end ValuationHeightToolkit.DerivationMvPowerSeriesCondition
