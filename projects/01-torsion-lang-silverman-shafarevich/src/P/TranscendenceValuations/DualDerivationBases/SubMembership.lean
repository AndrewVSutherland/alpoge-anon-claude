import P.TranscendenceValuations.ValuationLemmas.IterateAddApply

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuationHeightToolkit.DerivationMvPowerSeriesCondition
open MvPolynomial IntermediateField ValuationLemmas
noncomputable section
variable {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] {S : TwoLeIdealMvPolynomialTrdegData k} {O V : ValuationSubring Ω}
  {x x' : S.ι → Ω} {y y' : ℤ → S.ι → Ω} {D D' : Ideal S.R}

omit [IsAlgClosed k] in
theorem trdegBound_7 {A A' : Type} [CommRing A] [CommRing A'] [IsDomain A] [IsDomain A'] [Algebra k A] [Algebra k A']
    (φ : A →ₐ[k] A') (hφ : Function.Surjective φ) {g : A} (hg : g ≠ 0) (h0 : φ g = 0) :
    Algebra.trdeg k A' + 1 ≤ Algebra.trdeg k A := by
  obtain ⟨ι, x', hx'⟩ := exists_isTranscendenceBasis' k A'
  choose x hx using fun i => hφ (x' i)
  have e : φ ∘ x = x' := funext hx
  have hi : AlgebraicIndependent k x := AlgebraicIndependent.of_comp φ (e ▸ hx'.1)
  have ht : Transcendental (Algebra.adjoin k (Set.range x)) g := fun ha => by
    obtain ⟨⟨r, hr⟩, h1, c, h2⟩ := ha.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hg)
    rw [Algebra.adjoin_range_eq_range_aeval] at hr
    obtain ⟨P, rfl⟩ := hr
    have h3 : φ (aeval x P) = φ (g * c) := congrArg φ h2
    rw [map_mul, h0, zero_mul, comp_aeval_apply, show (fun i => φ (x i)) = x' from e] at h3
    have := hx'.1.eq_zero_of_aeval_eq_zero P h3
    subst this
    exact h1 (Subtype.ext (map_zero _))
  have := (AlgebraicIndependent.option_iff.2 ⟨hi, ht⟩).cardinalMk_le_trdeg
  rwa [Cardinal.mk_option, hx'.cardinalMk_eq_trdeg] at this

theorem rangeIdentity_83 (h : S.subringInProof_3 x) : algebraicIndependentEqZero k (Set.range (S.eNNRealIdentity x)) = algebraicIndependentEqZero k (Set.range x) := by
  have hle : S.detIdentity_2 (S.eNNRealIdentity x) ≤ S.detIdentity_2 x := adjoin_le_iff.2 (by
    rintro _ ⟨i, rfl⟩; exact algebra_adjoin_le_adjoin _ _ (powMemP x 1 i))
  have h1 : Algebra.IsAlgebraic (S.detIdentity_2 (S.eNNRealIdentity x)) (extendScalars hle) := by
    rw [show extendScalars hle = adjoin (S.detIdentity_2 (S.eNNRealIdentity x)) (Set.range x) from extendScalars_adjoin hle]
    refine isAlgebraic_adjoin ?_
    rintro _ ⟨i, rfl⟩
    exact (IsAlgebraic.tower_top_of_subalgebra_le (B := (S.detIdentity_2 (S.eNNRealIdentity x)).toSubalgebra)
      (algebra_adjoin_le_adjoin _ _) (S.isIntegralAdjoin_6 h i).isAlgebraic).isIntegral
  exact trdegIdentity_8 k (S.detIdentity_2 (S.eNNRealIdentity x)) (extendScalars hle)

theorem dimStrictBound_3 (S : TwoLeIdealMvPolynomialTrdegData k) : ∃ dim : Ideal S.R → ℕ, ∀ D : Ideal S.R, D.IsPrime → S.I ≤ D →
    dim D ≤ S.n + S.M ∧ dim (S.push D) = dim D ∧ (S.IsPrimeTrdegCondition D ↔ dim D + 1 = S.n) ∧
      ∀ D' : Ideal S.R, D'.IsPrime → D < D' → dim D' < dim D := by
  have hb : ∀ D : Ideal S.R, Algebra.trdeg k (S.R ⧸ D) ≤ (S.n + S.M : ℕ) := fun D => by
    refine (trdeg_le_of_surjective (Ideal.Quotient.mkₐ k D) Ideal.Quotient.mk_surjective).trans ?_
    rw [MvPolynomial.trdeg_of_isDomain]; simp
  choose dim hd using fun D => Cardinal.lt_aleph0.1 ((hb D).trans_lt (Cardinal.natCast_lt_aleph0))
  refine ⟨dim, fun D h1 h2 => ⟨by have := hb D; rw [hd] at this; exact_mod_cast this, ?_, ?_, fun D' h3 h4 => ?_⟩⟩
  · obtain ⟨K, _, _, _, z, rfl⟩ := mvPolynomialIdentity_10 h1
    have := rangeIdentity_83 (S := S) (x := z) h2
    rw [← (trdegIdentity_4 _).2, ← (trdegIdentity_4 _).1, ← (trdegIdentity_4 _).2, ← (trdegIdentity_4 _).1, S.pushIdentity_2, hd, hd] at this
    exact_mod_cast this
  · rw [TwoLeIdealMvPolynomialTrdegData.IsPrimeTrdegCondition, hd]
    exact ⟨fun h => by exact_mod_cast h.2.2, fun h => ⟨h1, h2, by exact_mod_cast h⟩⟩
  · obtain ⟨g, a1, a2⟩ := SetLike.exists_of_lt h4
    have := trdegBound_7 (Ideal.Quotient.factorₐ k h4.le) (Ideal.Quotient.factor_surjective h4.le)
      (g := Ideal.Quotient.mk D g) (fun h => a2 (Ideal.Quotient.eq_zero_iff_mem.1 h))
      (Ideal.Quotient.eq_zero_iff_mem.2 a1)
    rw [hd, hd] at this
    exact_mod_cast this
theorem pushIdentity_29 (hS : S.lamInProof) {π : ℕ} (hπ : 0 < π) : ∃ c : ErgodicMeasurableCondition S.R, c.I = S.I ∧
    (∀ j D, c.Φ^[j] D = S.push^[j * π] D) ∧ ∀ a D, c.ε a D = S.detLog (a * π) D := by
  obtain ⟨G, -, hG⟩ := S.aevalEqPush π hπ
  obtain ⟨dim, hd⟩ := dimStrictBound_3 S
  have e : Ideal.comap (bind₁ G : S.R →ₐ[k] S.R).toRingHom = S.push^[π] := funext fun D => (hG D).symm
  have e' : ∀ j D, (Ideal.comap (bind₁ G : S.R →ₐ[k] S.R).toRingHom)^[j] D = S.push^[j * π] D := fun j D => by
    rw [e, ← Function.iterate_mul, mul_comm]
  have hd' : ∀ (l : ℕ) (D : Ideal S.R), D.IsPrime → S.I ≤ D → dim (S.push^[l] D) = dim D := fun l D h1 h2 => by
    induction l with
    | zero => rfl
    | succ l ih => rw [Function.iterate_succ_apply', (hd _ (pushBound h1 h2 l).1 (pushBound h1 h2 l).2.1).2.1, ih]
  refine ⟨⟨(bind₁ G : S.R →ₐ[k] S.R).toRingHom, S.I, fun a D => S.detLog (a * π) D, dim, S.d ^ (π * S.n), S.n + S.M,
    ?_, fun D h1 h2 => ?_, fun a b D h1 h2 => ?_, fun a D h1 h2 => (detLogEqE hS _ h1 h2).2.1, fun a D h1 h2 => ?_,
    fun a D D' h1 h2 h3 h4 => S.locBound_2 hS h1 h2 h3 h4 (detLogEqE hS _ h1 h3).1 (detLogEqE hS _ h2 (h3.trans h4)).1,
    fun a D h1 h2 => ?_, fun D h1 h2 => (hd D h1 h2).1, fun D h1 h2 => ?_,
    fun D D' h1 h2 h3 h4 => (hd D h1 h3).2.2.2 D' h2 h4⟩, rfl, e', fun _ _ => rfl⟩
  · rw [e, pushIdentity_7]
  · rw [zero_mul]; exact (detLogIdentity_5 hS h1 h2 0 0).2
  · rw [e', add_mul]; exact (detLogIdentity_5 hS h1 h2 _ _).1
  · rw [← pow_mul, mul_comm (π * S.n), ← mul_assoc]; exact (detLogEqE hS _ h1 h2).2.2.1
  · obtain ⟨ρ, a1, a2⟩ := S.existsIdealIsPrime_3 hS h1 h2 (detLogEqE hS (a * π) h1 h2).1
    exact ⟨ρ, a1, fun D' b1Impl b2Impl b3Impl => (detLogEqE hS _ b1Impl (h2.trans b2Impl)).2.2.2 _ (a2 D' b1Impl b2Impl b3Impl)⟩
  · rw [e]; exact hd' π D h1 h2
theorem dIdentity_3 (h : S.IsPrimeTrdegCondition D) (h' : S.IsPrimeTrdegCondition D') (hle : D ≤ D') : D = D' := by
  obtain ⟨dim, hd⟩ := dimStrictBound_3 S
  by_contra hNeInProof
  have a := (hd D h.1 h.2.1).2.2
  have a1 := a.1.1 h
  have a2 := (hd D' h'.1 h'.2.1).2.2.1.1 h'
  have := a.2 D' h'.1 (lt_of_le_of_ne hle hNeInProof)
  omega
theorem valueNeZero_609 (hS : S.lamInProof) {r : ℕ} (h0 : 0 < r) (hr : r ≤ S.d ^ S.n) : (r : k) ≠ 0 := fun h => by
  have hd := (ringChar.spec k r).1 h
  have hp : (ringChar k).Prime := CharP.char_prime_of_ne_zero k (fun e => by rw [e] at hd; omega)
  obtain ⟨L, _, _, w, hw, -⟩ := S.appIdentity_2
  have h1 := hS _ hp ((ringChar.spec k _).2 dvd_rfl) L w hw
  have hle : adjoin k (Set.range fun i => w (.inl i)) ≤ S.detIdentity_2 w :=
    adjoin.mono k _ _ (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩)
  have h2 : FiniteDimensional (adjoin k (Set.range fun i => w (.inl i))) (extendScalars hle) := by
    rw [show extendScalars hle = adjoin _ (Set.range w) from extendScalars_adjoin hle]
    refine finiteDimensional_adjoin ?_
    rintro _ ⟨i, rfl⟩
    exact (IsAlgebraic.tower_top_of_subalgebra_le (B := (adjoin k (Set.range fun i => w (.inl i))).toSubalgebra)
      (algebra_adjoin_le_adjoin _ _) (isIntegralInProof_33 (subringInProof_122 hw) i).isAlgebraic).isIntegral
  rw [relfinrank_eq_finrank_of_le hle] at h1
  have h3 := Nat.le_mul_of_pos_left (S.d ^ S.n) 
    (Module.finrank_pos (R := adjoin k (Set.range fun i => w (.inl i))) (M := extendScalars hle))
  have := Nat.le_of_dvd h0 hd
  omega
theorem xIdentity_126 [IsAlgClosed Ω] (hS : S.lamInProof) (hV : Over k V) (τ : Ω ≃ₐ[k] Ω)
    (hτ : ∀ a, a ≠ 0 → V.valuation (τ a - a) < V.valuation a) (h : S.GeneralPositionImpl x) (l : ℕ)
    (hl : τ ∘ S.eNNRealIdentity^[l] x = S.eNNRealIdentity^[l] x) : τ ∘ x = x := by
  induction l generalizing x with
  | zero => exact hl
  | succ l ih =>
    have hg := (S.generalPositionIff (subringInProof_122 h)).2 h
    have h1 := ih hg hl
    have hf := S.sMembership 1 (S.eNNRealIdentity x)
    have hc := S.subringEqPow_3 hS 1 hg
    rw [one_mul, Set.ncard_eq_toFinset_card _ hf] at hc
    have hp : ∀ n : ℕ, ⇑(τ ^ n) ∘ S.eNNRealIdentity x = S.eNNRealIdentity x := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ]; exact (congrArg (⇑(τ ^ n) ∘ ·) h1).trans ih
    obtain ⟨a, ha, b, hb, hNeInProof, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (S.d ^ S.n + 1))
      (t := hf.toFinset) (by rw [hc, Finset.card_range]; omega) (f := fun n => ⇑(τ ^ n) ∘ x) fun n _ => by
        rw [Set.Finite.coe_toFinset]
        exact ⟨subringIff_5 (subringInProof_122 h) _, (powIdentity_92 _ x 1).trans (hp n)⟩
    wlog hab : a < b generalizing a b
    · exact this b hb a ha hNeInProof.symm e.symm (by omega)
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hab
    rw [Finset.mem_range] at hb
    funext i
    refine xIdentity_100 hV τ hτ (valueNeZero_609 hS (Nat.succ_pos r) (by omega)) ((τ ^ a).injective ?_)
    have := congrFun e i
    rw [add_assoc, pow_add] at this
    exact this.symm
theorem gNotMem (h : S.IsPrimeTrdegCondition D) : ∃ g ∈ D, g ∉ S.I := by
  refine SetLike.exists_of_lt (lt_of_le_of_ne h.2.1 fun e => ?_)
  obtain ⟨L, _, _, w, hw, -⟩ := S.appIdentity_2
  have h1 := h.2.2
  rw [← e, ← hw, (trdegIdentity_4 w).1, (trdegIdentity_4 w).2, (S.gEqZero (subringInProof_122 hw)).1 hw] at h1
  have : S.n + 1 = S.n := by exact_mod_cast h1
  omega
theorem equivLeCard {A : Set (Ideal S.R)} (hA : A.Finite) (h : ∀ D ∈ A, S.IsPrimeTrdegCondition D) : ∃ g ∉ S.I, ∀ D ∈ A, g ∈ D := by
  induction A, hA using Set.Finite.induction_on with
  | empty => exact ⟨1, (Ideal.ne_top_iff_one _).1 S.prime.ne_top, fun _ h => h.elim⟩
  | @insert D A _ _ ih =>
    obtain ⟨g, h1, h2⟩ := ih fun D hD => h D (Or.inr hD)
    obtain ⟨g', h3, h4⟩ := gNotMem (h D (Or.inl rfl))
    refine ⟨g * g', fun h => (S.prime.mem_or_mem h).elim h1 h4, ?_⟩
    rintro D' (rfl | hD')
    · exact D'.mul_mem_left _ h3
    · exact D'.mul_mem_right _ (h2 D' hD')
theorem pushIdentity_25 (h : S.IsPrimeTrdegCondition D) (l : ℕ) :
    {D' | S.IsPrimeTrdegCondition D' ∧ S.push^[l] D' = D}.Finite ∧ {D' | S.IsPrimeTrdegCondition D' ∧ S.push^[l] D' = D}.Nonempty := by
  constructor
  · have hm : ∀ (l : ℕ) (g : S.R) (D : Ideal S.R), g ∈ S.push^[l] D ↔ (bind₁ S.F)^[l] g ∈ D := fun l => by
      induction l with
      | zero => exact fun _ _ => Iff.rfl
      | succ l ih => intro g D; rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply']; rfl
    obtain ⟨g, h1, h2⟩ := gNotMem h
    refine (S.appIdentityIntermediateFieldMem (g := (bind₁ S.F)^[l] g) fun h => h2 ?_).subset fun D' hD' => ⟨hD'.1, (hm _ _ _).1 ?_⟩
    · rw [← pushIdentity_7 S l]; exact (hm _ _ _).2 h
    · rw [hD'.2]; exact h1
  · induction l with
    | zero => exact ⟨D, h, rfl⟩
    | succ l ih =>
      obtain ⟨D', h1, h2⟩ := ih
      obtain ⟨K, _, _, _, z, rfl⟩ := mvPolynomialIdentity_10 h1.1
      obtain ⟨w, h3, rfl⟩ := S.gEqInl (z := z) h1.2.1
      rw [S.pushIdentity_2] at h1 h2
      exact ⟨colLeSpan k w, (S.pushIff_2 (RingHom.ker_isPrime _) h3).1 h1, h2⟩
theorem generalPositionLeRfl [IsAlgClosed Ω] (hS : S.lamInProof) (mvPowerSeriesPderiv : S.AlgImpl Ω) (E : IntermediateField k Ω) [IsAlgClosed E] (hV : Over k V)
    (h : S.GeneralPositionImpl x) (hx : ∀ i, x i ∈ V) {m : ℕ} (hm : algebraicIndependentEqZero E (Set.range x) = m) {u : Fin m → S.ι} (hu : MvPolynomialCoeffCondition_4 V E (x ∘ u)) :
    (S.isPrimeInProof_10 E V x).Finite := by
  have ha := isAlgebraicFderivIdentity_3 hu hm (mvPowerSeriesPderiv x h)
  have hg : ∀ w ∈ S.isPrimeInProof_10 E V x, S.GeneralPositionImpl w := fun w hw => (evalIffIdealEq le_rfl hw.1).2.trans h
  have H : ∀ w ∈ S.isPrimeInProof_10 E V x, ∃ (j : Ω ≃ₐ[k] Ω) (v : S.ι → Ω), (∀ a, a ≠ 0 → V.valuation (j a - a) < V.valuation a) ∧
      w = j ∘ v ∧ ∃ τ : Ω ≃ₐ[k] Ω, (∀ a ∈ (E ⊔ fderivIdentity_3 k (x ∘ u) : IntermediateField k Ω), τ a = a) ∧ v = τ ∘ x := by
    intro w hw
    obtain ⟨ρ, h1, rfl⟩ := existsHyRestrictScalars E hw.1.symm (mvPowerSeriesPderiv x h) (mvPowerSeriesPderiv w (hg w hw))
    obtain ⟨l, hl⟩ := hw.2
    obtain ⟨η, h2, h3⟩ := existsIntegralClosure hV ha ρ (valuationLtOne_93 hu (fun a => hx _) ρ h1 fun a => hl.2.2 (u a))
    refine ⟨ρ * η, η.symm ∘ x, fun a h0 => ?_, by funext i; simp, η.symm, fun a ha => η.symm_apply_eq.2 (h2 a ha).symm, rfl⟩
    obtain ⟨θ, b1Impl, b2Impl⟩ := valuationIdentity_106 hu (fun a => hx _) ha a
    have b3Impl : V.valuation θ ≠ 0 := by rw [← b2Impl]; simpa using h0
    have := h3 (a / θ) ((V.valuation_le_one_iff _).1 (by rw [map_div₀, b2Impl, div_self b3Impl]))
    rw [map_div₀, map_div₀, h2 θ ((le_sup_left : E ≤ _) b1Impl), h1 θ b1Impl, ← sub_div, map_div₀,
      div_lt_one₀ (zero_lt_iff.2 b3Impl), ← b2Impl] at this
    exact this
  choose! j v h1 h2 h3 using H
  refine Set.Finite.of_finite_image (f := v) ((evalIdentity_154 _ x fun i => ha.1 _).subset ?_) fun w hw w' hw' e => ?_
  · rintro _ ⟨w, hw, rfl⟩; exact h3 w hw
  have e1 : ⇑(j w * (j w').symm) ∘ w' = w := by
    funext i
    rw [congrFun (h2 w hw) i, e, Function.comp_apply, congrFun (h2 w' hw') i]; simp
  obtain ⟨l, hl⟩ := hw.2
  obtain ⟨l', hl'⟩ := hw'.2
  rw [← e1]
  refine xIdentity_126 hS hV _ (fun a h0 => ?_) (hg w' hw') (l + l') ?_
  · obtain ⟨b, rfl⟩ := (j w').surjective a
    have b0Impl : b ≠ 0 := fun h => h0 (by rw [h, map_zero])
    have b1Impl := h1 w' hw' b b0Impl
    have := V.valuation.map_sub_lt (h1 w hw b b0Impl) b1Impl
    rw [V.valuation.map_eq_of_sub_lt b1Impl]
    simpa using this
  · rw [← powIdentity_92, e1, (existsEqAddOfLeIterateAddApplySubset (Nat.le_add_right l l') hl).2.1, (existsEqAddOfLeIterateAddApplySubset (Nat.le_add_left l' l) hl').2.1]
theorem hasDerivAtEqEta [IsAlgClosed Ω] (hS : S.lamInProof) (h : S.ValuationSubringMvPolynomial y y') {b : ℤ} (hc : OverValuationCondition O (y b) D) (hc' : OverValuationCondition O (y' b) D')
    (hD : S.IsPrimeTrdegCondition D) (hD' : S.IsPrimeTrdegCondition D') (hf : S.LeadInlCarrier S.idealInProof_3 D') (hu : ∃ u, S.LocGeneralPositionCondition (S.push^[u] D)) :
    ∃ u, S.LocGeneralPositionCondition (S.push^[u] D') := by
  by_contra hn
  obtain ⟨u, hu⟩ := hu
  obtain ⟨l, hl⟩ := cellLeExp h b
  have h1 : ∀ t, S.detLog t D' = 1 := fun t => by
    induction t with
    | zero => exact (detLogIdentity_5 hS hD'.1 hD'.2.1 0 0).2
    | succ t ih =>
      have a := pushBound hD'.1 hD'.2.1 t
      rw [(detLogIdentity_5 hS hD'.1 hD'.2.1 t 1).1, ih, (detLogEqE hS 1 a.1 a.2.1).2.2.2 1 (not_not.1 fun h => hn ⟨t, h⟩)]
  obtain ⟨p, p1, p2, p3Impl, -, primrecGtPair, -⟩ := S.valuationIdentity_109 hS (h.trdegInProof.1 b) hD hc (detLogEqE hS (u + (1 + l)) hD.1 hD.2.1).1
  obtain ⟨q, -, -, q3Impl, q4Impl, -, a, q5, q6⟩ :=
    S.valuationIdentity_109 hS (h.trdegInProof_2.1 b) hD' hc' (detLogEqE hS (u + (1 + l)) hD'.1 hD'.2.1).1
  rw [h1, pow_one] at q6
  rw [hl _ (by omega)] at q5
  obtain ⟨c, c1, c2⟩ := TwoLeIdealMvPolynomialTrdegData.ValuationSubringMvPolynomial.detIdentityIntermediateField S hS (TwoLeIdealMvPolynomialTrdegData.ValuationSubringMvPolynomial.symm S hS h) b O hD' hc' hf p
    ((le_sup_right : _ ≤ S.detIdentity_2 (y' b) ⊔ S.detIdentity_2 (y b)) p1)
  have p0 : O.valuation p ≠ 0 := by simpa using p3Impl
  obtain ⟨n, e1⟩ := q4Impl c c1 fun h => p0 (by rw [c2, h, map_zero])
  obtain ⟨n', e2⟩ := primrecGtPair a q5 fun h => q3Impl (by rw [h, map_zero] at q6; simpa using q6.symm)
  rw [← c2, ← q6, e2, ← zpow_mul, mul_assoc] at e1
  have e3Impl : (1 : ℤ) = _ := zpow_right_injective₀ (zero_lt_iff.2 p0) p2.ne ((zpow_one _).trans e1)
  have e4 := Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg _) e3Impl.symm
  have a := pushBound hD.1 hD.2.1 u
  rw [Nat.cast_eq_one, (detLogIdentity_5 hS hD.1 hD.2.1 _ _).1, (detLogIdentity_5 hS a.1 a.2.1 _ _).1] at e4
  have e5 := (detLogEqE hS 1 a.1 a.2.1).1
  rw [Nat.eq_one_of_mul_eq_one_right (Nat.eq_one_of_mul_eq_one_left e4)] at e5
  exact hu e5

theorem lLeAdd_3 {α : Type} (f : α → α) {c : α} (hw : (Set.range fun j : ℕ => f^[j] c).Infinite) {K : Set α}
    (hK : K.Finite) : ∃ a : ℕ, ∀ κ ∈ K, ∀ l j, f^[l] κ = f^[j] c → l ≤ j + a ∧ j ≤ l + a := by
  have h0 : ∀ i j, i < j → f^[i] c ≠ f^[j] c := fun i j hij e => hw (((Set.finite_Iio j).image fun j => f^[j] c).subset (by
    rintro _ ⟨t, rfl⟩
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      by_cases ht : t < j
      · exact ⟨t, ht, rfl⟩
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 ht)
        have := ih (r + i) (by omega)
        simpa only [Function.iterate_add_apply, e] using this))
  have h1 : ∀ i j, f^[i] c = f^[j] c → i = j := fun i j e => by
    rcases lt_trichotomy i j with h | h | h
    exacts [absurd e (h0 i j h), h, absurd e.symm (h0 j i h)]
  refine ((Filter.eventually_all_finite hK (l := Filter.atTop)).2 fun κ _ => ?_).exists
  by_cases h : ∃ l j, f^[l] κ = f^[j] c
  · obtain ⟨l₀, j₀, e₀⟩ := h
    filter_upwards [Filter.eventually_ge_atTop (l₀ + j₀)] with a ha l j e
    have := h1 (l₀ + j) (l + j₀) (by
      rw [Function.iterate_add_apply, Function.iterate_add_apply, ← e, ← e₀, ← Function.iterate_add_apply,
        ← Function.iterate_add_apply, add_comm])
    omega
  · exact Filter.Eventually.of_forall fun a l j e => absurd ⟨l, j, e⟩ h
theorem subMembership (hS : S.lamInProof) {c : Ideal S.R} (hc : S.IsPrimeTrdegCondition c) (hw : (Set.range fun j : ℕ => S.push^[j] c).Infinite) {g : S.R}
    (hg : g ∉ S.I) : ∃ h ∉ S.I, ∃ (D : Ideal S.R) (i : ℕ), S.IsPrimeTrdegCondition D ∧ S.push^[i] D = c ∧ g ∉ D ∧
      ∀ (D' : Ideal S.R) (l : ℕ), S.IsPrimeTrdegCondition D' → S.push^[l] D' = S.push^[l] D →
        S.LeadInlCarrier S.idealInProof_3 D' ∧ ((∃ u, S.LocGeneralPositionCondition (S.push^[u] D')) → h ∈ D') := by
  obtain ⟨a, ha⟩ := lLeAdd_3 S.push hw ((hcritAppIdentity hS).union (S.appIdentityIntermediateFieldMem hg))
  obtain ⟨D, h1, h2⟩ := (pushIdentity_25 hc (a + 1)).2
  obtain ⟨p, p1, p2⟩ := equivLeCard ((hcritAppIdentity hS).biUnion fun κ hκ => (Set.finite_Iic (a + 1 + a)).biUnion fun u _ =>
    (pushIdentity_25 hκ.1 u).1) fun D hD => by
      simp only [Set.mem_iUnion] at hD
      obtain ⟨_, _, _, _, h⟩ := hD
      exact h.1
  refine ⟨p, p1, D, a + 1, h1, h2, fun h => ?_, fun D' l h3 h4 => ?_⟩
  · have := ha D (Or.inr ⟨h1, h⟩) (a + 1) 0 h2
    omega
  have e : S.push^[a + 1 + l] D' = S.push^[l] c := by
    rw [Function.iterate_add_apply, h4, ← h2, ← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm]
  constructor
  · rintro j _ ⟨κ, hκ, rfl⟩ rfl
    have := ha κ (Or.inl hκ) (a + 1 + l + (j + 1)) l (by rw [Function.iterate_add_apply]; exact e)
    omega
  · rintro ⟨u, hu⟩
    have hκ : S.IsPrimeTrdegCondition (S.push^[u] D') ∧ _ := ⟨(pushBound h3.1 h3.2.1 u).2.2.2 h3, hu⟩
    have := ha _ (Or.inl hκ) (a + 1 + l) (u + l) (by
      rw [Function.iterate_add_apply _ u, ← e, ← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm])
    exact p2 D' (Set.mem_biUnion hκ (Set.mem_biUnion (x := u) (show u ≤ a + 1 + a by omega) ⟨h3, rfl⟩))

end
end ValuationHeightToolkit.DerivationMvPowerSeriesCondition
