module
public import P.FixedDegreeWittMethod.LocalValuationBounds.BoundedDegree
public import P.FixedDegreeWittMethod.LocalValuationBounds.LeMulSelfOne
public import P.FixedDegreeWittMethod.LocalValuationBounds.DualNumber
public import P.FixedDegreeWittMethod.LocalValuationBounds.TotalDegreeCard

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.Loc.SizedImpl
open ArithmeticSubmoduleMatrixCondition_24 ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.Core

theorem infinitePlaceInProof_32 (leMaxRight : IntermediateFieldAdjoinCondition_8) {γ σ ν η ζ φ : Type} [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] [Fintype φ]
    (𝒜 : AlgImpl γ (σ ⊕ ν) η ζ φ) {δ n isAdicCompleteIdeal_2 infinitePlaceInProof k iooCarrier equivRefl k' κ m J₀' Q' J₀ Q : ℕ} (hn : 0 < n) (hk : 0 < k) (hWEqPolynomial : 𝒜.W.natDegree ≤ δ)
    (clsInProof_13 : ∀ f i, (𝒜.idealMvPolynomial f i).natDegree ≤ δ) (hCNotMemAdjoin : AlgInfinitePlaceCondition_2 δ n isAdicCompleteIdeal_2)
    {D' : Option φ → MvPolynomial (γ ⊕ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ)) ℤ} {M N : Option φ → ℕ}
    {b' : ∀ f, Fin (M f) → MvPolynomial (γ ⊕ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ)) ℤ}
    (hcert : ∀ f, IsDomainIsUnitCondition (mvPolynomialInProof_151 𝒜 δ f) (isAdicCompleteIdeal_2 * infinitePlaceInProof) (k2Impl isAdicCompleteIdeal_2 infinitePlaceInProof k) (D' f) (N f) (b' f))
    (hF : ∀ g, NumberFieldIsGaloisCondition_36 𝒜 δ k (isAdicCompleteIdeal_2 * infinitePlaceInProof) (N (some g)) g (D' (some g)) (b' (some g)) iooCarrier)
    (hI : NumberFieldIsGaloisCondition_37 𝒜 δ k (N none) (D' none) (b' none) equivRefl) (hk' : 2 * k + 2 * k2Impl isAdicCompleteIdeal_2 infinitePlaceInProof k + 2 + iooCarrier + equivRefl ≤ k')
    (hS : ∀ (J : ℝ) (c : γ → ℤ), J₀ ≤ J → (∀ g, Q * intLogHeight (c g) ≤ J) → CharZeroCondition k' Q' J (polynomialAlgebraicNumbers c X (valuationEqSubring D' N)) ∧
      (∀ f w, CharZeroCondition k' Q' J (polynomialAlgebraicNumbers c X (polynomialMvPolynomial_4 D' N M b' f w))) ∧ ∀ w, CharZeroCondition k' Q' J (polynomialAlgebraicNumbers c X (dualNumber_2 D' N M w)))
    (isIntegralInProof_181 : MvPolynomialClsCondition σ (ArithmeticSubmoduleMatrixCarrier ν ζ φ δ) (LeadCarrier σ φ M) (Option φ) n k' κ m J₀' Q') (hJ₀ : J₀' + 2 * k + 2 * Q' * equivRefl + 1 ≤ J₀)
    (hQ : 2 * Q' * equivRefl + 1 ≤ Q) : ArithmeticCondition_3.HeightLogHeightCondition_5 𝒜 δ n (δ * (δ + 1) ^ 4 * (isAdicCompleteIdeal_2 + 1)) infinitePlaceInProof k κ m J₀ Q := by
  classical
  let mvPolynomialInProof_1039 : Option (Option φ) → LeadCarrier σ φ M → MvPolynomial (γ ⊕ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ)) ℤ := fun o =>
    o.elim (polynomialMvPolynomial_4 D' N M b' none) fun o' => o'.elim (dualNumber_2 D' N M) fun g => polynomialMvPolynomial_4 D' N M b' (some g)
  let optionInProof_3 : Option (Option φ) → ArithmeticSubmoduleMatrixCarrier ν ζ φ δ := fun o =>
    o.elim (.inr (.inr (none, .inr (.inr 1)))) fun o' => o'.elim (.inr (.inl ())) fun g => .inr (.inr (some g, .inr (.inr 1)))
  intro J c t aInProof_2 hJImpl hc reflInProof_11 intermediateFieldAdjoin_53 hD0 hsep hM hMb L _ _ _ ϑ Ps cls w τ hMem_20 hWs clsInProof_14 hValuePos_4 hbv hPs hAevalIdentity_9 clsInProof_18 hyv hzvImpl
    hSphereMembership hform
  replace hS := hS J c hJImpl hc
  have hJ' := (Nat.cast_le.2 hJ₀).trans hJImpl
  have hQ' := (Nat.cast_le (α := ℝ)).2 hQ
  push_cast at hJ' hQ'
  generalize (Q : ℝ) = SubgroupSubgroupOfCarrier at hc hyv hzvImpl hQ'
  have hsJImpl : (0 : ℝ) ≤ J₀' := Nat.cast_nonneg _
  have hDerivativeDistinct : (0 : ℝ) ≤ Q' * equivRefl := by positivity
  have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hJ1 : 1 ≤ J := by linarith
  have hJ0Impl : 0 ≤ J := by linarith
  have hQ1Impl : 1 ≤ SubgroupSubgroupOfCarrier := by linarith
  have hQPos : 0 < SubgroupSubgroupOfCarrier := by linarith
  have hcJ : ∀ g, intLogHeight (c g) ≤ J := fun g =>
    le_trans (le_mul_of_one_le_left (Real.log_nonneg (le_max_left _ _)) hQ1Impl) (hc g)
  have hEvalGtElim : AlgNumberFieldDegPadicValNatData 𝒜 δ k J c t L ϑ := ⟨⟨hWEqPolynomial, clsInProof_13⟩, ⟨hJ1, hcJ, intermediateFieldAdjoin_53⟩, ⟨reflInProof_11, hD0, hsep⟩, ⟨hMem_20, hWs, clsInProof_14, hValuePos_4⟩, hbv⟩
  have hY := fun g : φ => hF g J c t L ϑ (Ps.filter fun q => cls q = g) w hEvalGtElim
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q _ _ => Real.log_natCast_nonneg _).trans
      hAevalIdentity_9) (fun q hq => by obtain ⟨hq', rfl⟩ := Finset.mem_filter.1 hq; exact clsInProof_18 q hq')
  choose SubmoduleCondition_22 hLogHeightIdentity_2 hYne hValuationIdentityIdentity_7 hAlgebraMapEqBy_12 using hY
  set h := J / SubgroupSubgroupOfCarrier with hh
  have listHeightLog : 0 ≤ h := div_nonneg hJ0Impl hQPos.le
  obtain ⟨DepMatrixCarrier, hCls_8, hCls_7, hCls_5, hCls_6⟩ := hI J c t L ϑ τ h hEvalGtElim listHeightLog (fun i => aLeExp_3 hQPos (hyv i))
    (fun i => aLeExp_3 hQPos (hzvImpl i))
  let t' : σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ → ℚ :=
    Sum.elim (fun l => t (.inl l)) (Sum.elim (fun l => t (.inr l)) (Sum.elim (fun _ => 1) fun s => s.1.elim DepMatrixCarrier SubmoduleCondition_22 s.2))
  have hOrderIdentity : t' ∘ toLexIdentity = t := by funext l; rcases l with l | l <;> rfl
  have hPowEqBy_92 : ∀ f, polynomialAlgebraicNumbers c t' (D' f) ≠ 0 := fun f => by
    cases f with
    | none => exact (hCls_6 t' hOrderIdentity fun _ => rfl).1
    | some g => exact (hAlgebraMapEqBy_12 g t' hOrderIdentity fun _ => rfl).1
  have hu : t' (.inr (.inr (.inl ()))) = 1 := rfl
  have hden : polynomialAlgebraicNumbers c t' (valuationEqSubring D' N) ≠ 0 := by
    rw [inrIdentity_32, hu, one_mul]
    exact Finset.prod_ne_zero_iff.2 fun f _ => pow_ne_zero _ (hPowEqBy_92 f)
  have hWpos : 0 < 𝒜.W.natDegree := by
    rcases Nat.eq_zero_or_pos 𝒜.W.natDegree with h0 | h0
    · exfalso
      rw [Polynomial.eq_one_of_monic_natDegree_zero 𝒜.monic.1 h0] at hValuePos_4
      simp [subInProof_4] at hValuePos_4
    · exact h0
  have hkkImpl : (k : ℝ) ≤ k' := by exact_mod_cast (by omega : k ≤ k')
  refine isIntegralInProof_181 J t' (polynomialAlgebraicNumbers c X (valuationEqSubring D' N)) (fun o w => polynomialAlgebraicNumbers c X (mvPolynomialInProof_1039 o w)) optionInProof_3
    (fun q => if q ∈ Ps then some (cls q) else none) aInProof_2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hM ?_ ?_
  · linarith
  · rintro (l | l | ⟨⟩ | ⟨_ | g, v⟩)
    · exact (intermediateFieldAdjoin_53 (.inl l)).trans (mul_le_mul_of_nonneg_right hkkImpl hJ0Impl)
    · exact (intermediateFieldAdjoin_53 (.inr l)).trans (mul_le_mul_of_nonneg_right hkkImpl hJ0Impl)
    · show Height.logHeight₁ (1 : ℚ) ≤ _
      rw [Height.logHeight₁_one]
      positivity
    · exact (hCls_8 v).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : equivRefl ≤ k')) hJ0Impl)
    · exact (hLogHeightIdentity_2 g v).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : iooCarrier ≤ k')) hJ0Impl)
  · exact hS.1
  · rintro (_ | _ | g) w'
    exacts [hS.2.1 none w', hS.2.2 w', hS.2.1 (some g) w']
  · rw [mvPolynomialEqEvalEval_2]
    exact hden
  · rintro (_ | _ | g)
    · exact hCls_7
    · exact one_ne_zero
    · exact hYne g
  · intro q w'
    rw [mvPolynomialEqEvalEval_2, mvPolynomialEqEvalEval_2]
    by_cases hq : q ∈ Ps
    · simp only [hq, ↓reduceIte]
      rcases w' with s | l
      · show 0 ≤ padicValRat q (polynomialAlgebraicNumbers c t' (polynomialMvPolynomial_4 D' N M b' (some (cls q)) (.inl s)) / polynomialAlgebraicNumbers c t' (valuationEqSubring D' N))
        rw [inlEqPow_3 D' N M b' c t' hu hPowEqBy_92]
        split_ifs with hs
        · obtain ⟨g', a⟩ := s
          simp only at hs
          subst hs
          exact (hAlgebraMapEqBy_12 (cls q) t' hOrderIdentity fun _ => rfl).2 q (Finset.mem_filter.2 ⟨hq, rfl⟩) a
        · simp
      · show 0 ≤ padicValRat q (polynomialAlgebraicNumbers c t' 0 / _)
        simp
    · simp only [hq, ↓reduceIte]
      rcases w' with s | l | u
      · show 0 ≤ padicValRat q (polynomialAlgebraicNumbers c t' 0 / _)
        simp
      · show 0 ≤ padicValRat q (polynomialAlgebraicNumbers c t' (dualNumber_2 D' N M (.inr (.inl l))) / _)
        rw [dualNumberEqInl_2 D' N M c t' hden]
        exact hPs q hq l
      · show 0 ≤ padicValRat q (polynomialAlgebraicNumbers c t' (dualNumber_2 D' N M (.inr (.inr ()))) / _)
        rw [dualNumberEqOne D' N M c t' hu hden]
        simp
  · have hEquivReflIdentity : 2 * ((Q' : ℝ) * equivRefl) ≤ SubgroupSubgroupOfCarrier := by linarith
    have e2 : h * SubgroupSubgroupOfCarrier = J := by rw [hh]; field_simp
    have hQe : (Q' : ℝ) * (equivRefl * (h + 1)) ≤ J :=         by nlinarith [mul_le_mul_of_nonneg_left hEquivReflIdentity listHeightLog]
    intro w'
    rw [mvPolynomialEqEvalEval_2, mvPolynomialEqEvalEval_2]
    have hbound : |((polynomialAlgebraicNumbers c t' (mvPolynomialInProof_1039 none w') / polynomialAlgebraicNumbers c t' (valuationEqSubring D' N) : ℚ) : ℝ)| ≤ Real.exp (equivRefl * (h + 1)) := by
      rcases w' with s | l
      · show |((polynomialAlgebraicNumbers c t' (polynomialMvPolynomial_4 D' N M b' none (.inl   s)) / polynomialAlgebraicNumbers c t' (valuationEqSubring D' N) : ℚ) : ℝ)| ≤ _
        rw [inlEqPow_3 D' N M b' c t' hu hPowEqBy_92]
        split_ifs with hs
        · obtain ⟨g', a⟩ := s
          simp only at hs
          subst hs
          exact (hCls_6 t' hOrderIdentity fun _ => rfl).2          a
        · simp only [Rat.cast_zero, abs_zero]
          positivity
      · show |((polynomialAlgebraicNumbers c t' 0 / _ : ℚ) : ℝ)| ≤ _
        simp only [map_zero, zero_div, Rat.cast_zero,        abs_zero]
        positivity
    have hmax : max 1 |((polynomialAlgebraicNumbers c t' (mvPolynomialInProof_1039 none w')      / polynomialAlgebraicNumbers c t' (valuationEqSubring D' N) : ℚ) : ℝ)| ≤ Real.exp (equivRefl * (h + 1)) :=
      max_le (Real.one_le_exp (by positivity)) hbound
    calc (Q' : ℝ) * Real.log (max 1 |((polynomialAlgebraicNumbers c t'          (mvPolynomialInProof_1039 none w') / polynomialAlgebraicNumbers c t' (valuationEqSubring D' N) : ℚ) : ℝ)|)
        ≤ Q' * (equivRefl * (h + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          calc _ ≤ Real.log (Real.exp (equivRefl * (h +        1))) := Real.log_le_log (by positivity) hmax
            _ = _ := Real.log_exp _
      _ ≤ J := hQe
  · have hfin : ∑ᶠ q : Nat.Primes, (padicValRat q (t' (.inr (optionInProof_3 (some (if q ∈ Ps then some (cls q) else none))))) : ℝ) *
        Real.log (q : ℕ) = ∑ q ∈ Ps, (padicValRat q (SubmoduleCondition_22 (cls q) (.inr (.inr 1))) : ℝ) * Real.log (q : ℕ) := by
      rw [finsum_eq_sum_of_support_subset _ (s := Ps) ?_]
      · refine Finset.sum_congr rfl fun q hq => ?_
        simp only [hq, ↓reduceIte]
        rfl
      · intro q hq
        rw [Function.mem_support] at hq
        by_contra hq'
        apply hq
        simp only [Finset.mem_coe] at hq'
        simp only [hq', ↓reduceIte]
        show (padicValRat q (1 : ℚ) : ℝ) * _ = 0
        simp
    rw [hfin]
    have htermImpl : ∀ q ∈ Ps, (pMemIdeal (w q) q (𝒜.toSubmoduleAlg c t ϑ (cls q)) - 1 -
        if 𝒜.multiplicityLeMul (cls q) then ((δ * (δ + 1) ^ 4 * (isAdicCompleteIdeal_2 + 1) : ℕ) : ℝ) * (infinitePlaceInProof + 1) else 0) * Real.log (q : ℕ) ≤
        (padicValRat q (SubmoduleCondition_22 (cls q) (.inr (.inr 1))) : ℝ) * Real.log (q : ℕ) := by
      intro q hq
      refine mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)
      have h1 := hValuationIdentityIdentity_7 (cls q) q (Finset.mem_filter.2 ⟨hq, rfl⟩)
      refine le_trans ?_ h1
      have : (ofRealIdentity_2 δ (𝒜.multiplicityLeMul (cls q)) : ℝ) * (((isAdicCompleteIdeal_2 * infinitePlaceInProof : ℕ) : ℝ) + 1) ≤
          if 𝒜.multiplicityLeMul (cls q) then ((δ * (δ + 1) ^ 4 * (isAdicCompleteIdeal_2 + 1) : ℕ) : ℝ) * (infinitePlaceInProof + 1) else 0 := by
        unfold ofRealIdentity_2
        split_ifs
        · push_cast
          have hd : (0 : ℝ) ≤ δ * (δ + 1) ^ 4 := by positivity
          have hc0 : (0 : ℝ) ≤ isAdicCompleteIdeal_2 := Nat.cast_nonneg _
          have hValueNonneg_22 : (0 : ℝ) ≤ infinitePlaceInProof := Nat.cast_nonneg _
          nlinarith [mul_nonneg hd hc0, mul_nonneg hd hValueNonneg_22]
        · simp
      push_cast at this ⊢
      linarith
    have hsum := Finset.sum_le_sum htermImpl
    have hInfEqNormPosIff : 0 < ‖τ (𝒜.toSubmoduleAlg c t ϑ 𝒜.inf)‖ := norm_pos_iff.2 ((map_ne_zero τ).2 (hbv _))
    have hLamIdentity : 0 < |(DepMatrixCarrier (.inr (.inr 1)) : ℝ)| := abs_pos.2 (by exact_mod_cast hCls_7)
    have differentiableOnEqExp : Real.log |(DepMatrixCarrier (.inr (.inr 1)) : ℝ)| ≤ Real.log 2 + Real.log ‖τ (𝒜.toSubmoduleAlg c t ϑ 𝒜.inf)‖ := by
      rw [← Real.log_mul two_ne_zero hInfEqNormPosIff.ne']
      exact Real.log_le_log hLamIdentity hCls_5
    have hl2Impl : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have hkInProof : (0 : ℝ) < k := by exact_mod_cast hk
    have hk2Impl : 2 * (k : ℝ) ≤ k' := by exact_mod_cast (by omega : 2 * k ≤ k')
    have hJLeLog : 2 * (k : ℝ) ≤ J := by linarith
    have hdivImpl : J / k' ≤ J / (2 * k) := div_le_div_of_nonneg_left hJ0Impl (by positivity) hk2Impl
    have hExpBound_9 : J / (2 * k) = J / k - J / (2 * k) := by field_simp; ring
    have h1 : 1 ≤ J / (2 * k) := by rw [le_div_iff₀ (by positivity)]; linarith
    show J / k' ≤ _ - Real.log |((DepMatrixCarrier (.inr (.inr 1)) : ℚ) : ℝ)|
    linarith
  · exact hMb.trans (mul_le_mul_of_nonneg_right hkkImpl hJ0Impl)
  · intro p _ hp hPDvdM
    obtain ⟨Q₀, R, hAevalGtElim, realInProof_53, hR⟩ := hform p (by omega) hPDvdM
    have hprime : ∀ f : Option φ, ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) Ω] [CharP Ω p]
        (x : Pt p (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ) Ω) (r : Pt p (Fin (M f)) Ω), (polynomialAlgebraicNumbers c x (D' f)).coeff 0 ≠ 0 →
        (∀ a, polynomialAlgebraicNumbers c x (D' f) ^ N f * r a = polynomialAlgebraicNumbers c x (b' f a)) →
        ∃ R' ∈ submoduleDep p (fun _ : Fin (M f) => n) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) 1 ((2 * k2Impl isAdicCompleteIdeal_2 infinitePlaceInProof k + 2 : ℕ) : ℝ),
          ev _ _ (fun l => x (.inl l)) Q₀ = (x (evalEqUniv f (.inr (.inr 1)))).coeff 0 ^ p ^ (n - 1) * ev _ _ r R' :=
      fun f Ω _ _ _ _ x r hx hr => hCNotMemAdjoin γ σ ν η ζ φ 𝒜 infinitePlaceInProof k (M f) (N f) f (D' f) (b' f) c p Ω x r Q₀
        (R (f.getD 𝒜.inf)) hn hWpos (fun i => clsInProof_13 _ i) (hcert f) reflInProof_11 (hR _).1 (hR _).2.1 (hR _).2.2 hx hr
    have hK1 : ((2 * k2Impl isAdicCompleteIdeal_2 infinitePlaceInProof k + 2 : ℕ) : ℝ) ≤ k' := by exact_mod_cast (by omega : 2 * k2Impl isAdicCompleteIdeal_2 infinitePlaceInProof k + 2 ≤ k')
    have hK2 : (k : ℝ) + 1 ≤ k' := by exact_mod_cast (by omega : k + 1 ≤ k')
    have hAevalIdentity_7 : ∀ o : Option (Option φ), ∃ R' ∈ submoduleDep p (fun _ : LeadCarrier σ φ M => n) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) 1 (k' : ℝ),
        SubfieldIsUnitCondition p n (polynomialAlgebraicNumbers c X (valuationEqSubring D' N)) (fun w => polynomialAlgebraicNumbers c X (mvPolynomialInProof_1039 o w)) (optionInProof_3 o) Q₀ R' := by
      rintro (_ | _ | g)
      · obtain ⟨R', h1, h2⟩ := inrGt_12 D' N M b' c leMaxRight n hn none Q₀ _ (hprime none)
        exact ⟨R', depBound hK1 h1, h2⟩
      · obtain ⟨R', h1, h2⟩ := dualNumberGt D' N M c leMaxRight n hn Q₀ k realInProof_53
        exact ⟨R', depBound hK2 h1, h2⟩
      · obtain ⟨R', h1, h2⟩ := inrGt_12 D' N M b' c leMaxRight n hn (some g) Q₀ _ (hprime (some g))
        exact ⟨R', depBound hK1 h1, h2⟩
    choose clsInProof_19 clsInProof_17 using hAevalIdentity_7
    exact ⟨Q₀, clsInProof_19, hAevalGtElim, depBound hkkImpl realInProof_53, clsInProof_17⟩

theorem analyticAtLogNonneg {γ ι : Type} [Fintype γ] {F : MvPolynomial (γ ⊕ ι) ℤ} {s g Q T : ℕ} {J : ℝ} {c : γ → ℤ}
    (hF : ArithmeticCondition_3.Bounded s F) (hγ : Fintype.card γ ≤ g) (hT : 2 * Q * s * (g + 1) ≤ T) (hJImpl : T ≤ J)
    (hc : ∀ x, T * intLogHeight (c x) ≤ J) : CharZeroCondition s Q J (polynomialAlgebraicNumbers c X F) := by
  refine ⟨(mvPolynomialLeTotalDegree_14 c F).trans hF.1, fun a => ?_⟩
  have analyticAtInProof : ∀ x, 0 ≤ intLogHeight (c x) := fun x => Real.log_nonneg (le_max_left _ _)
  have S0 : 0 ≤ ∑ x, intLogHeight (c x) := Finset.sum_nonneg fun x _ => analyticAtInProof x
  have h₁ : intLogHeight ((polynomialAlgebraicNumbers c (X : ι → MvPolynomial ι ℤ) F).coeff a) ≤ s + s * ∑ x, intLogHeight (c x) := by
    refine (Real.log_le_iff_le_exp (by positivity)).2 (max_le (Real.one_le_exp (by positivity))
      ((mvPolynomialCoeff_8 c F a).trans ?_))
    rw [Real.exp_add, Finset.mul_sum, Real.exp_sum]
    refine mul_le_mul ?_ (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun x _ => ?_) (by positivity) (by positivity)
    · rw [← mul_one (s : ℝ), Real.exp_nat_mul]
      exact le_trans (by exact_mod_cast hF.2) (pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp (1 : ℝ)]) s)
    · rw [Real.exp_nat_mul, intLogHeight, Real.exp_log (by positivity)]
      exact pow_le_pow_right₀ (le_max_left _ _) hF.1
  have hT' : (2 * Q * s * (g + 1) : ℝ) ≤ T := by exact_mod_cast hT
  have J0Impl : 0 ≤ J := (Nat.cast_nonneg T).trans hJImpl
  have h₂ : T * ∑ x, intLogHeight (c x) ≤ (g + 1) * J := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_card_nsmul _ _ J fun x _ => hc x).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hγ.trans g.le_succ) J0Impl
  have h₃ : 2 * Q * s * ∑ x, intLogHeight (c x) ≤ J := le_of_mul_le_mul_left
    (a := (g : ℝ) + 1) (by linarith [mul_le_mul_of_nonneg_right hT' S0]) (by positivity)
  have h₄ : (0 : ℝ) ≤ Q * s * g := by positivity
  linarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) Q)]

theorem boundedDegreeMvPolynomial {ι : Type} (v : ι) : ArithmeticCondition_3.Bounded 1 (X v : MvPolynomial ι ℤ) :=
  ⟨(totalDegree_X v).le, (NumberFieldSide.supportCoeffLeNatAbs _ _).trans_le (by norm_num)⟩

theorem boundedDegreeRename {ι ι' : Type} (f : ι → ι') {g G : ℕ} (hG : g ≤ G) {P : MvPolynomial ι ℤ} (h : ArithmeticCondition_3.Bounded g P) :
    ArithmeticCondition_3.Bounded G (rename f P) := by
  refine (mvPolynomialInProof_307 ι').mono ⟨(totalDegree_rename_le f P).trans h.1, le_trans ?_ h.2⟩ hG
  conv_lhs => rw [P.as_sum, map_sum]
  refine (NumberFieldSide.supportCoeffBound _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [rename_monomial, NumberFieldSide.supportCoeffLeNatAbs]

theorem mvPolynomialBoundedDegree_7 {γ σ ν η ζ φ : Type} {𝒜 : AlgImpl γ (σ ⊕ ν) η ζ φ} {δ g G : ℕ} (h : ArithmeticCondition_3.BoundedDegreeModelCondition g 𝒜) (hδ : δ ≤ g)
    (hG : g + 1 ≤ G) (f : Option φ) : (mvPolynomialInProof_151 𝒜 δ f).BoundedDegreeImpl G := by
  obtain ⟨h1, h2, h3, h4, h5, h6Impl, h7⟩ := h
  have up : ∀ {q}, ArithmeticCondition_3.NatDegreeBoundedDegreeCondition g q → ArithmeticCondition_3.NatDegreeBoundedDegreeCondition G (q.map
      (rename (R := ℤ) (Sum.map (id : γ → γ) (toLexIdentity (σ := σ) (ν := ν) (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom) := fun hq =>
    ⟨Polynomial.natDegree_map_le.trans (hq.1.trans (by omega)), fun k => by
      rw [Polynomial.coeff_map]
      exact boundedDegreeRename _ (by omega) (hq.2 k)⟩
  have var : ∀ v, ArithmeticCondition_3.Bounded G (X v : MvPolynomial (γ ⊕ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ)) ℤ) := fun v =>
    (mvPolynomialInProof_307 _).mono (boundedDegreeMvPolynomial v) (by omega)
  have new : ∀ v : Fin δ → γ ⊕ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ),
      ArithmeticCondition_3.NatDegreeBoundedDegreeCondition G (∑ k : Fin δ, Polynomial.C (X (v k) : MvPolynomial _ ℤ) * Polynomial.X ^ (k : ℕ)) := fun v =>
    ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega), fun k => by
      rw [Polynomial.finset_sum_coeff]
      refine (mvPolynomialInProof_307 _).mono ((mvPolynomialInProof_307 _).infinitePlaceLeLogHeight (a := 1) (c := δ) _ _ (by simp) fun j _ => ?_) (by omega)
      rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs
      exacts [boundedDegreeMvPolynomial _, (mvPolynomialInProof_307 _).aevalIff 1]⟩
  exact ⟨⟨boundedDegreeRename _ (by omega) h1, var _, var _⟩, ⟨up h2, up (h3 _), new _⟩, fun j => up (h4 _ j),
    fun i => ⟨up (h5 _ i), up (h6Impl _ i), up (h7 _ i), new _, new _⟩⟩

variable (isAdicCompleteIdeal_2 : ℕ → ℕ → ℕ) (iooCarrier equivRefl ce : ℕ → ℕ)

def equivReflIooCarrier (δ n : ℕ) : ℕ := δ * (δ + 1) ^ 4 * (isAdicCompleteIdeal_2 δ n + 1)
def equivRefl_7 (g : ℕ) : ℕ := isAdicCompleteIdeal_2 g g * g + k2Impl (isAdicCompleteIdeal_2 g g) g g + g + 1
def equivRefl_8 (g : ℕ) : ℕ :=
  (g + 1) * ((ce (equivRefl_7 isAdicCompleteIdeal_2 g) + 1) * ce (equivRefl_7 isAdicCompleteIdeal_2 g)) + 2 * ce (equivRefl_7 isAdicCompleteIdeal_2 g) + 2
def equivRefl_9 (g : ℕ) : ℕ :=
  2 * equivRefl_7 isAdicCompleteIdeal_2 g + iooCarrier (equivRefl_7 isAdicCompleteIdeal_2 g) + equivRefl (equivRefl_7 isAdicCompleteIdeal_2 g) + equivRefl_8 isAdicCompleteIdeal_2 ce g
def factorialInProof_75 (g : ℕ) : ℕ :=
  2 * equivRefl_9 isAdicCompleteIdeal_2 iooCarrier equivRefl ce g * (g + 1) + (g + 1) * (g * (2 * g) + (g + 2)) + (g + 1) * ce (equivRefl_7 isAdicCompleteIdeal_2 g) + 6 * g + 4

variable {isAdicCompleteIdeal_2 iooCarrier equivRefl ce}

theorem equivRefl_11 (leMaxRight : IntermediateFieldAdjoinCondition_8) (hP : ∀ δ n, AlgInfinitePlaceCondition_2 δ n (isAdicCompleteIdeal_2 δ n)) (hCNotMemAdjoin : ∀ δ n g, δ ≤ g → n ≤ g → isAdicCompleteIdeal_2 δ n ≤ isAdicCompleteIdeal_2 g g)
    (hF : AlgMvPolynomialCondition_2 iooCarrier) (hI : AlgMvPolynomialCondition_4 equivRefl) (hC : MvPolynomialMonicCondition ce) :
    ArithmeticCondition_3.FinrankBoundLogCondition (equivReflIooCarrier isAdicCompleteIdeal_2) (factorialInProof_75 isAdicCompleteIdeal_2 iooCarrier equivRefl ce) := by
  classical
  intro zilberPinkHeightsIdentity finrankBound_3 overInProof_24 δ n γ σ ν η ζ φ _ _ _ _ _ _ 𝒜 infinitePlaceInProof k g m hn hk hWEqPolynomial clsInProof_13 hg hA
  have c1 := hCNotMemAdjoin δ n g (by omega) (by omega)
  have c2 : isAdicCompleteIdeal_2 δ n * infinitePlaceInProof ≤ isAdicCompleteIdeal_2 g g * g := Nat.mul_le_mul c1 (by omega)
  have c3Impl : k2Impl (isAdicCompleteIdeal_2 δ n) infinitePlaceInProof k ≤ k2Impl (isAdicCompleteIdeal_2 g g) g g := by
    unfold k2Impl
    gcongr <;> omega
  simp only [ArithmeticCondition_3.finrankBoundSize, Function.comp]
  obtain ⟨S, hS⟩ : ∃ S, S = factorialInProof_75 isAdicCompleteIdeal_2 iooCarrier equivRefl ce g := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = equivRefl_9 isAdicCompleteIdeal_2 iooCarrier equivRefl ce g := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = equivRefl_8 isAdicCompleteIdeal_2 ce g := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = equivRefl_7 isAdicCompleteIdeal_2 g := ⟨_, rfl⟩
  rw [← hS]
  rw [factorialInProof_75, ← hK, ← hG] at hS
  rw [equivRefl_9, ← hs, ← hG] at hK
  rw [equivRefl_8, ← hG] at hs
  rw [equivRefl_7] at hG
  have poly : ∀ {q : Polynomial (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)}, ArithmeticCondition_3.NatDegreeBoundedDegreeCondition g q → ArithmeticCondition_3.NatDegreeBoundedDegreeCondition G q := fun h =>
    ⟨h.1.trans (by omega), fun i => (mvPolynomialInProof_307 _).mono (h.2 i) (by omega)⟩
  have hA' : ArithmeticCondition_3.BoundedDegreeModelCondition G 𝒜 := ⟨(mvPolynomialInProof_307 _).mono hA.1 (by omega), poly hA.2.1, fun f => poly (hA.2.2.1 f),
    fun f i => poly (hA.2.2.2.1 f i), fun f i => poly (hA.2.2.2.2.1 f i), fun f i => poly (hA.2.2.2.2.2.1 f i),
    fun f i => poly (hA.2.2.2.2.2.2 f i)⟩
  choose D' M N b' hcert hM hN hD hb using fun f : Option φ => hC _ η ζ (mvPolynomialInProof_151 𝒜 δ f) (isAdicCompleteIdeal_2 δ n * infinitePlaceInProof) (k2Impl (isAdicCompleteIdeal_2 δ n) infinitePlaceInProof k) G
    (𝒜.monic.1.map _) (fun i => (𝒜.monic.2 _ i).map _) (by omega) (mvPolynomialBoundedDegree_7 hA (by omega) (by omega) f)
  have twoInProof_2 : Fintype.card (Option φ) ≤ g + 1 := by rw [Fintype.card_option]; omega
  have artinLSeries : 2 * K + 2 * K * g ≤ 2 * K * (g + 1) := le_of_eq (by ring)
  have isIntegralInProof_181 := overInProof_24 σ (ArithmeticSubmoduleMatrixCarrier ν ζ φ δ) (LeadCarrier σ φ M) (Option φ) n K S m hn (by omega) (by
    have h₁ : ∑ f, M f ≤ (g + 1) * ce G :=
      (Finset.sum_le_card_nsmul _ _ _ fun f _ => hM f).trans (Nat.mul_le_mul_right _ twoInProof_2)
    have h₂ : (Fintype.card φ + 1) * (Fintype.card ζ * (2 * δ) + (δ + 2)) ≤ (g + 1) * (g * (2 * g) + (g + 2)) := by
      gcongr <;> omega
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option, Fintype.card_sigma,
      Fintype.card_unit]
    omega)
  generalize finrankBound_3 S m = T at isIntegralInProof_181 ⊢
  have t1 : T * (2 * equivRefl G + 1) ≤ T * S := Nat.mul_le_mul_left T (by omega)
  have t2 : T * (2 * K * (g + 1)) ≤ T * S := Nat.mul_le_mul_left T (by omega)
  have hk₂ : 0 < k2Impl (isAdicCompleteIdeal_2 δ n) infinitePlaceInProof k := Nat.succ_pos _
  refine infinitePlaceInProof_32 leMaxRight 𝒜 hn hk hWEqPolynomial clsInProof_13 (hP δ n) hcert
    (fun f => hF γ σ ν η ζ φ 𝒜 δ k _ _ _ _ G f _ _ hA' (by omega) hk₂ (hcert _))
    (hI γ σ ν η ζ φ 𝒜 δ k _ _ _ _ G _ _ hA' (by omega) hk₂ (hcert _)) (by omega) (fun J c hJImpl hc => ?_) isIntegralInProof_181
    (by linarith [show 2 * k + 1 ≤ S by omega]) (by linarith [show 1 ≤ S by omega, Nat.zero_le T])
  have castNonnegDivNonneg : ∀ {a} {F : MvPolynomial (γ ⊕ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ)) ℤ}, (mvPolynomialInProof_307 _).F a F → a ≤ K → CharZeroCondition K T J (polynomialAlgebraicNumbers c X F) :=
    fun h ha => analyticAtLogNonneg ((mvPolynomialInProof_307 _).mono h ha) (by omega : Fintype.card γ ≤ g) (by linarith [Nat.zero_le S]) hJImpl hc
  have prod : ∀ t : Finset (Option φ), (mvPolynomialInProof_307 _).F ((g + 1) * ((ce G + 1) * ce G)) (∏ f ∈ t, D' f ^ (N f + 1)) :=
    fun t => (mvPolynomialInProof_307 _).inlMemInr _ _ ((Finset.card_le_univ t).trans twoInProof_2) fun f _ =>
      (mvPolynomialInProof_307 _).pow (hD f) (Nat.succ_le_succ (hN f))
  have den := (mvPolynomialInProof_307 _).mul (boundedDegreeMvPolynomial unitsAlgebraMap) (prod Finset.univ)
  refine ⟨castNonnegDivNonneg den (by omega), ?_, ?_⟩
  · rintro f (w | w)
    · rw [polynomialMvPolynomial_4, Sum.elim_inl]
      split_ifs
      · exact castNonnegDivNonneg ((mvPolynomialInProof_307 _).mul ((mvPolynomialInProof_307 _).mul ((mvPolynomialInProof_307 _).mul (boundedDegreeMvPolynomial _) (hb _ _)) (hD _)) (prod _)) (by omega)
      · exact castNonnegDivNonneg ((mvPolynomialInProof_307 _).aevalIff 0) K.zero_le
    · exact castNonnegDivNonneg ((mvPolynomialInProof_307 _).aevalIff 0) K.zero_le
  · rintro (w | w | w)
    exacts [castNonnegDivNonneg ((mvPolynomialInProof_307 _).aevalIff 0) K.zero_le, castNonnegDivNonneg ((mvPolynomialInProof_307 _).mul den (boundedDegreeMvPolynomial _)) (by omega),
      castNonnegDivNonneg (prod _) (by omega)]

end Arithmetic.WittVectorMethod.Loc.SizedImpl
