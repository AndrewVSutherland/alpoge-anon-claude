import Mathlib
import P.TranscendenceValuations.ProjectiveLineMaps.BinaryPolynomial2
import P.TranscendenceValuations.ProjectiveLineMaps.ModelSpecCondition
import P.TranscendenceValuations.ProjectiveLineMaps.LogLeFinrank

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ProjectiveLineDynamics
open NumberField Module

namespace P

theorem mvPolynomialInProof_569 : ProjectiveLineDynamics.mvPolynomialInProof_2.logLeFinrank_2 := fun K _ _ => logLeFinrank_2 K

theorem oneBound_399 {L : Type} [Field L] [NumberField L] (w : FinitePlace L) (n : ℕ) :
    w (n : L) ≤ 1 := by
  simpa using ProjectiveLineDynamics.P.algebraMapLeOne_18 w (n : 𝓞 L)

theorem oneBound_466 {L : Type} [Field L] [NumberField L] (w : FinitePlace L) (n : ℤ) :
    w (n : L) ≤ 1 := by
  simpa using ProjectiveLineDynamics.P.algebraMapLeOne_18 w (n : 𝓞 L)

theorem pEqQ_34 {L : Type} [Field L] [NumberField L] (w : FinitePlace L) (p q : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hwp : w (p : L) < 1) (hwq : w (q : L) < 1) : p = q := by
  by_contra hNeInProof
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hNeInProof
  have h1 : ((Nat.gcd p q : ℕ) : ℤ) = p * Nat.gcdA p q + q * Nat.gcdB p q := Nat.gcd_eq_gcd_ab p q
  rw [Nat.Coprime.gcd_eq_one hcop, Nat.cast_one] at h1
  have h2 : (1 : L) = (p : L) * (Nat.gcdA p q : L) + (q : L) * (Nat.gcdB p q : L) := by
    have h3 := congrArg (fun z : ℤ => (z : L)) h1
    push_cast at h3
    exact h3
  have h4 : w (1 : L) ≤ max (w ((p : L) * (Nat.gcdA p q : L))) (w ((q : L) * (Nat.gcdB p q : L))) := by
    rw [h2]; exact FinitePlace.add_le w _ _
  rw [map_one, map_mul, map_mul] at h4
  have ha := oneBound_466 w (Nat.gcdA p q)
  have hb := oneBound_466 w (Nat.gcdB p q)
  have ha' := mul_le_of_le_one_right (apply_nonneg w (p : L)) ha
  have hb' := mul_le_of_le_one_right (apply_nonneg w (q : L)) hb
  rcases le_max_iff.mp h4 with h | h <;> linarith

theorem existsFinitePlace_2 {L : Type} [Field L] [NumberField L] (p : ℕ) :
    ∃ T : Finset (FinitePlace L), ∀ w, w ∈ T ↔ p ≠ 0 ∧ w (p : L) < 1 := by
  classical
  by_cases hp : p = 0
  · exact ⟨∅, fun w => by simp [hp]⟩
  · have hp' : (p : L) ≠ 0 := by exact_mod_cast hp
    have hfin : (Function.mulSupport fun w : FinitePlace L => w (p : L)).Finite :=
      FinitePlace.hasFiniteMulSupport hp'
    refine ⟨hfin.toFinset, fun w => ?_⟩
    rw [Set.Finite.mem_toFinset, Function.mem_mulSupport]
    exact ⟨fun h => ⟨hp, lt_of_le_of_ne (oneBound_399 w p) h⟩, fun h => h.2.ne⟩

theorem logEqFinrank_8 {L : Type} [Field L] [NumberField L] (p : ℕ) (hp : p.Prime)
    (T : Finset (FinitePlace L)) (hT : ∀ w, w ∈ T ↔ w (p : L) < 1) :
    ∑ w ∈ T, -Real.log (w (p : L)) = (finrank ℚ L : ℝ) * Real.log p := by
  have hp0 : (p : L) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hprodImpl := FinitePlace.prod_eq_inv_abs_norm hp0
  have hsub : Function.mulSupport (fun w : FinitePlace L => w (p : L)) ⊆ (T : Set (FinitePlace L)) := by
    intro w hw
    rw [Function.mem_mulSupport] at hw
    rw [Finset.mem_coe, hT]
    exact lt_of_le_of_ne (oneBound_399 w p) hw
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub] at hprodImpl
  have hnorm : Algebra.norm ℚ (p : L) = (p : ℚ) ^ finrank ℚ L := by
    have h1 : (p : L) = algebraMap ℚ L (p : ℚ) := by simp
    rw [h1, Algebra.norm_algebraMap]
  rw [hnorm] at hprodImpl
  have hpos : ∀ w : FinitePlace L, 0 < w (p : L) := fun w => by
    rcases (apply_nonneg w (p : L)).lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 : ∏ w ∈ T, w (p : L) = 0 := by
        by_cases hw : w ∈ T
        · exact Finset.prod_eq_zero hw h.symm
        · exfalso
          rw [hT] at hw
          rw [← h] at hw
          exact hw (by norm_num)
      rw [h0] at hprodImpl
      have hNeInProof : ((p : ℚ) ^ finrank ℚ L : ℚ) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
      have : (|(((p : ℚ) ^ finrank ℚ L : ℚ) : ℝ)|)⁻¹ ≠ 0 := by
        refine inv_ne_zero ?_
        rw [abs_ne_zero]; exact_mod_cast hNeInProof
      exact this (by exact_mod_cast hprodImpl.symm)
  rw [Finset.sum_neg_distrib, ← Real.log_prod (fun w _ => (hpos w).ne'), hprodImpl]
  push_cast
  rw [Real.log_inv, neg_neg, abs_pow, Real.log_pow, Nat.abs_cast]

theorem logLeMul_26 (p₀ : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ≤ p₀) :
    ∑ p ∈ S, Real.log (p : ℝ) ≤ 2 * p₀ := by
  classical
  have hsub : S ⊆ (Finset.range (p₀ + 1)).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (hS p hp).2, (hS p hp).1⟩
  have h1 : ∑ p ∈ S, Real.log (p : ℝ) ≤ ∑ p ∈ (Finset.range (p₀ + 1)).filter Nat.Prime, Real.log (p : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => Real.log_natCast_nonneg p
  have h2 : ∑ p ∈ (Finset.range (p₀ + 1)).filter Nat.Prime, Real.log (p : ℝ) =
      Real.log ((primorial p₀ : ℕ) : ℝ) := by
    rw [primorial, Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero
  have h3 : Real.log ((primorial p₀ : ℕ) : ℝ) ≤ Real.log ((4 : ℝ) ^ p₀) := by
    apply Real.log_le_log
    · exact_mod_cast primorial_pos p₀
    · exact_mod_cast primorial_le_four_pow p₀
  have h4 : Real.log ((4 : ℝ) ^ p₀) ≤ 2 * p₀ := by
    rw [Real.log_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_two_lt_d9
    have hp0 : (0 : ℝ) ≤ p₀ := Nat.cast_nonneg p₀
    push_cast
    nlinarith
  linarith

theorem mvPolynomialInProof_549 (h5 : ProjectiveLineDynamics.mvPolynomialInProof_2.ModelSpecCondition_2) (h7 : ProjectiveLineDynamics.mvPolynomialInProof_2.logLeFinrank_2) : ProjectiveLineDynamics.mvPolynomialInProof_2.NumberFieldAlgebraicNumbersCondition_3 := by
  intro K _ _ p₀ θ hθ consValFinOne
  classical
  have hY : ∀ q : (K →+* AlgebraicNumbersImpl) × (K →+* AlgebraicNumbersImpl), ∃ Y : Finset AlgebraicNumbersImpl, q.1 ≠ q.2 →
      ¬ (∃ (L : Type) (_ : Field L) (_ : NumberField L) (j : L →+* AlgebraicNumbersImpl) (s s' : K →+* L),
        j.comp s = q.1 ∧ j.comp s' = q.2 ∧ (∀ y ∈ Y, y ∈ j.range) ∧
          ∃ Λ : SrcSubMembershipConstSrcData s s' p₀, θ * finrank ℚ L ≤ Λ.wt) := by
    intro q
    by_cases hq : q.1 ≠ q.2
    · obtain ⟨Y, hY⟩ := not_forall.mp (consValFinOne q.1 q.2 hq)
      exact ⟨Y, fun _ => hY⟩
    · exact ⟨∅, fun h => absurd h hq⟩
  choose submoduleInProof_94 matroidIsBaseIff using hY
  let b := Module.finBasis ℚ K
  let T : Finset AlgebraicNumbersImpl := Finset.univ.biUnion submoduleInProof_94 ∪
    Finset.univ.biUnion (fun σ : K →+* AlgebraicNumbersImpl => Finset.univ.image fun i => σ (b i))
  let F : IntermediateField ℚ AlgebraicNumbersImpl := IntermediateField.adjoin ℚ (T : Set AlgebraicNumbersImpl)
  haveI : Algebra.IsAlgebraic ℚ AlgebraicNumbersImpl := by
    convert (AlgebraicClosure.isAlgebraic ℚ : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ))
    all_goals rfl
  haveI : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).isIntegral)
  haveI : NumberField F := ⟨⟩
  have hmemT : ∀ y ∈ T, y ∈ F := fun y hy => IntermediateField.subset_adjoin ℚ _ (Finset.mem_coe.mpr hy)
  have hIntermediateFieldIdentity_2 : ∀ (σ : K →+* AlgebraicNumbersImpl) (x : K), σ x ∈ F := by
    intro σ x
    rw [← b.sum_repr x, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_rat_smul]
    refine F.smul_mem (hmemT _ ?_)
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨σ, Finset.mem_univ _, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
  let j : F →+* AlgebraicNumbersImpl := algebraMap F AlgebraicNumbersImpl
  let submoduleMatrix_6 : (K →+* AlgebraicNumbersImpl) → (K →+* F) := fun σ => σ.codRestrict F (hIntermediateFieldIdentity_2 σ)
  have hj : ∀ σ, j.comp (submoduleMatrix_6 σ) = σ := fun σ => RingHom.ext fun x => rfl
  have hInjectiveEqToRingHom : ∀ s s' : K →+* F, j.comp s = j.comp s' → s = s' := fun s s' h =>
    RingHom.ext fun x => j.injective (RingHom.congr_fun h x)
  have hsurj : ∀ σ : K →+* AlgebraicNumbersImpl, ∃ s : K →+* F, j.comp s = σ := fun σ => ⟨submoduleMatrix_6 σ, hj σ⟩
  have hwt : ∀ q : (K →+* AlgebraicNumbersImpl) × (K →+* AlgebraicNumbersImpl), q.1 ≠ q.2 → ∀ s s' : K →+* F, j.comp s = q.1 →
      j.comp s' = q.2 → ∀ Λ : SrcSubMembershipConstSrcData s s' p₀, Λ.wt < θ * finrank ℚ F := by
    intro q hq s s' h1 h2 Λ
    by_contra hgeImpl
    push Not at hgeImpl
    exact matroidIsBaseIff q hq ⟨F, inferInstance, inferInstance, j, s, s', h1, h2, fun y hy =>
      RingHom.mem_range.mpr ⟨⟨y, hmemT y (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨q, Finset.mem_univ _, hy⟩))⟩, rfl⟩, Λ, hgeImpl⟩
  set d := finrank ℚ K with hd
  let setInProof_11 : Finset ℕ := (discr K).natAbs.primeFactors.filter (fun p => p₀ < p)
  have hPprime : ∀ p ∈ setInProof_11, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hRamificationIdxEqBy : ∀ p ∈ setInProof_11, (p : ℤ) ∣ discr K := fun p hp =>
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr
      (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1))
  have hMemFilterIdentity_7 : ∀ p ∈ setInProof_11, p₀ < p := fun p hp => (Finset.mem_filter.mp hp).2
  have hWp : ∀ p : ℕ, ∃ T : Finset (FinitePlace F), ∀ w, w ∈ T ↔ p ≠ 0 ∧ w (p : F) < 1 :=
    fun p => existsFinitePlace_2 p
  choose submoduleInProof_105 hWp using hWp
  let W : Finset (FinitePlace F) := setInProof_11.biUnion submoduleInProof_105
  have hWmem : ∀ w ∈ W, ∃ p ∈ setInProof_11, w (p : F) < 1 := by
    intro w hw
    obtain ⟨p, hp, hwp⟩ := Finset.mem_biUnion.mp hw
    exact ⟨p, hp, ((hWp p w).mp hwp).2⟩
  let pf : FinitePlace F → ℕ := fun w =>
    if h : ∃ p ∈ setInProof_11, w (p : F) < 1 then h.choose else 0
  have hpf : ∀ w, ∀ p ∈ setInProof_11, w (p : F) < 1 → pf w = p := by
    intro w p hp hw
    have h : ∃ p ∈ setInProof_11, w (p : F) < 1 := ⟨p, hp, hw⟩
    simp only [pf, dif_pos h]
    obtain ⟨hq, hqw⟩ := h.choose_spec
    exact pEqQ_34 w _ _ (hPprime _ hq) (hPprime p hp) hqw hw
  obtain ⟨σ₀⟩ : Nonempty (K →+* AlgebraicNumbersImpl) := inferInstance
  have pairInProof_27 : ∀ w : FinitePlace F, ∃ q : (K →+* F) × (K →+* F), (∃ p ∈ setInProof_11, w (p : F) < 1) →
      q.1 ≠ q.2 ∧ ∀ a : K, w (q.1 a) ≤ 1 → w (q.2 a - q.1 a) < 1 := by
    intro w
    by_cases h : ∃ p ∈ setInProof_11, w (p : F) < 1
    · obtain ⟨p, hp, hw⟩ := h
      obtain ⟨s, s', hNeInProof, hPowEqMatrix⟩ := h5 K F j hsurj w p (hRamificationIdxEqBy p hp) hw
      exact ⟨(s, s'), fun _ => ⟨hNeInProof, hPowEqMatrix⟩⟩
    · exact ⟨(submoduleMatrix_6 σ₀, submoduleMatrix_6 σ₀), fun h' => absurd h' h⟩
  choose matrixInProof_17 hqf using pairInProof_27
  let natDegreeEqEval : FinitePlace F → (K →+* AlgebraicNumbersImpl) × (K →+* AlgebraicNumbersImpl) := fun w => (j.comp (matrixInProof_17 w).1, j.comp (matrixInProof_17 w).2)
  let mvPolynomialLeCard : Finset ((K →+* AlgebraicNumbersImpl) × (K →+* AlgebraicNumbersImpl)) := Finset.univ.filter (fun q => q.1 ≠ q.2)
  have hmaps : ∀ w ∈ W, natDegreeEqEval w ∈ mvPolynomialLeCard := by
    intro w hw
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun h => (hqf w (hWmem w hw)).1 (hInjectiveEqToRingHom _ _ h)⟩
  let l : FinitePlace F → ℝ := fun w => -Real.log (w ((pf w : ℕ) : F))
  have hA : ∑ w ∈ W, l w ≤ (d : ℝ) ^ 2 * (θ * finrank ℚ F) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps l]
    have zetaInProof_5 : ∀ q ∈ mvPolynomialLeCard, ∑ w ∈ W with natDegreeEqEval w = q, l w ≤ θ * finrank ℚ F := by
      intro q hq
      have hq' : q.1 ≠ q.2 := (Finset.mem_filter.mp hq).2
      have hS : ∀ w ∈ W.filter (fun w => natDegreeEqEval w = q), ∃ p ∈ setInProof_11, w (p : F) < 1 ∧ pf w = p := by
        intro w hw
        obtain ⟨p, hp, hwp⟩ := hWmem w (Finset.mem_filter.mp hw).1
        exact ⟨p, hp, hwp, hpf w p hp hwp⟩
      have hValuationIff : ∀ w ∈ W.filter (fun w => natDegreeEqEval w = q), matrixInProof_17 w = (submoduleMatrix_6 q.1, submoduleMatrix_6 q.2) := by
        intro w hw
        have he := (Finset.mem_filter.mp hw).2
        have h1 : j.comp (matrixInProof_17 w).1 = j.comp (submoduleMatrix_6 q.1) := by rw [hj]; exact congrArg Prod.fst he
        have h2 : j.comp (matrixInProof_17 w).2 = j.comp (submoduleMatrix_6 q.2) := by rw [hj]; exact congrArg Prod.snd he
        exact Prod.ext (hInjectiveEqToRingHom _ _ h1) (hInjectiveEqToRingHom _ _ h2)
      let Λ : SrcSubMembershipConstSrcData (submoduleMatrix_6 q.1) (submoduleMatrix_6 q.2) p₀ :=
        { S := W.filter (fun w => natDegreeEqEval w = q)
          p := pf
          prime := fun w hw => by
            obtain ⟨p, hp, _, he⟩ := hS w hw
            rw [he]; exact hPprime p hp
          factorialBound := fun w hw => by
            obtain ⟨p, hp, _, he⟩ := hS w hw
            rw [he]; exact hMemFilterIdentity_7 p hp
          small := fun w hw => by
            obtain ⟨p, hp, hwp, he⟩ := hS w hw
            rw [he]; exact hwp
          law := fun w hw a ha => by
            have hPowEqMatrix := (hqf w (hWmem w (Finset.mem_filter.mp hw).1)).2
            rw [hValuationIff w hw] at hPowEqMatrix
            exact hPowEqMatrix a ha }
      exact (hwt q hq' _ _ (hj q.1) (hj q.2) Λ).le
    calc ∑ q ∈ mvPolynomialLeCard, ∑ w ∈ W with natDegreeEqEval w = q, l w
        ≤ ∑ q ∈ mvPolynomialLeCard, θ * finrank ℚ F := Finset.sum_le_sum zetaInProof_5
      _ = mvPolynomialLeCard.card * (θ * finrank ℚ F) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (d : ℝ) ^ 2 * (θ * finrank ℚ F) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hθ (Nat.cast_nonneg _))
          have hc : mvPolynomialLeCard.card ≤ d ^ 2 := by
            calc mvPolynomialLeCard.card ≤ (Finset.univ : Finset ((K →+* AlgebraicNumbersImpl) × (K →+* AlgebraicNumbersImpl))).card :=
                  Finset.card_filter_le _ _
              _ = d ^ 2 := by
                  rw [Finset.card_univ, Fintype.card_prod, NumberField.Embeddings.card K AlgebraicNumbersImpl, sq]
          exact_mod_cast hc
  have hB : ∑ w ∈ W, l w = (finrank ℚ F : ℝ) * ∑ p ∈ setInProof_11, Real.log (p : ℝ) := by
    have hdisj : (setInProof_11 : Set ℕ).PairwiseDisjoint submoduleInProof_105 := by
      intro p hp p' hp' hNeInProof
      show Disjoint (submoduleInProof_105 p) (submoduleInProof_105 p')
      refine Finset.disjoint_left.mpr fun w h1 h2 => hNeInProof ?_
      exact pEqQ_34 w p p' (hPprime p hp) (hPprime p' hp')
        ((hWp p w).mp h1).2 ((hWp p' w).mp h2).2
    rw [Finset.sum_biUnion hdisj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hc : ∑ w ∈ submoduleInProof_105 p, l w = ∑ w ∈ submoduleInProof_105 p, -Real.log (w (p : F)) :=
      Finset.sum_congr rfl fun w hw => by
        simp only [l]; rw [hpf w p hp ((hWp p w).mp hw).2]
    rw [hc]
    exact logEqFinrank_8 p (hPprime p hp) (submoduleInProof_105 p) fun w =>
      ⟨fun h => ((hWp p w).mp h).2, fun h => (hWp p w).mpr ⟨(hPprime p hp).ne_zero, h⟩⟩
  have hAddBound_16 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have expInProof_151 : ∑ p ∈ setInProof_11, Real.log (p : ℝ) ≤ (d : ℝ) ^ 2 * θ := by
    have h := hB ▸ hA
    have h' : (finrank ℚ F : ℝ) * ∑ p ∈ setInProof_11, Real.log (p : ℝ) ≤ (finrank ℚ F : ℝ) * ((d : ℝ) ^ 2 * θ) := by
      linarith
    exact le_of_mul_le_mul_left h' hAddBound_16
  have finsuppSingle_53 : ∑ p ∈ (discr K).natAbs.primeFactors.filter (fun p => ¬ p₀ < p), Real.log (p : ℝ) ≤ 2 * p₀ :=
    logLeMul_26 p₀ _ fun p hp => ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1,
      not_lt.mp (Finset.mem_filter.mp hp).2⟩
  have hsplit := Finset.sum_filter_add_sum_filter_not (discr K).natAbs.primeFactors (fun p => p₀ < p)
    (fun p => Real.log (p : ℝ))
  have hAlgebraMapIdentity_154 := h7 K
  have hd2Impl : (0 : ℝ) ≤ (d : ℝ) ^ 2 := sq_nonneg _
  calc Real.log |(discr K : ℝ)|
      ≤ (d : ℝ) ^ 2 * ∑ p ∈ (discr K).natAbs.primeFactors, Real.log (p : ℝ) := hAlgebraMapIdentity_154
    _ ≤ (d : ℝ) ^ 2 * ((d : ℝ) ^ 2 * θ + 2 * p₀) := by
        apply mul_le_mul_of_nonneg_left _ hd2Impl
        rw [← hsplit]
        exact add_le_add expInProof_151 finsuppSingle_53

theorem mvPolynomialInProof_458 : ProjectiveLineDynamics.mvPolynomialInProof_2.ModelSpecCondition_2 := by
  intro K L _ _ _ _ j hj w p hpD hw
  classical
  have hinj : Function.Injective (fun s : K →+* L => j.comp s) := fun s s' h =>
    RingHom.ext fun x => j.injective (RingHom.congr_fun h x)
  have hsurj : Function.Surjective (fun s : K →+* L => j.comp s) := fun σ => hj σ
  have hL : Fintype.card (K →+* L) = Module.finrank ℚ K := by
    rw [Fintype.card_of_bijective ⟨hinj, hsurj⟩, NumberField.Embeddings.card K AlgebraicNumbersImpl]
  exact _root_.ProjectiveLineDynamics.ModelSpecCondition_2 hL p hpD w hw

theorem mvPolynomialInProof_928 : ProjectiveLineDynamics.mvPolynomialInProof_2.NumberFieldAlgebraicNumbersCondition_3 := mvPolynomialInProof_549 mvPolynomialInProof_458 mvPolynomialInProof_569

end P

end ProjectiveLineDynamics
