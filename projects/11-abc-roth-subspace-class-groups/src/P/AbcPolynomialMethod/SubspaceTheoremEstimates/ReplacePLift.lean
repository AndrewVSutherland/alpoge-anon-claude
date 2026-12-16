import P.AbcPolynomialMethod.SubspaceTheoremEstimates.Factorial
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.ExplicitBoundsCondition

noncomputable section
namespace ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
open _root_.NumberField

variable {F : Type} [Field F] [NumberField F]

private theorem relativeLogHeightEqHeight {n : ℕ} (x : Fin n → F) (hx : x ≠ 0) :
    relativeLogHeight x = Height.mulHeight x := by
  rw [NumberField.mulHeight_eq hx]
  rfl

theorem affineHeightLeLog_2 {q N : ℕ} (hN : 2 ≤ N) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (hB : ∀ f, (B f).det ≠ 0) (y : Fin (N - 1) → Fin N → 𝓞 F)
    (hy : LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F))) (f : Fin q) (i : Fin N)
    (hfi : ∀ b, arithmeticRoth_3 B f i (fun j => ((y b j : 𝓞 F) : F)) = 0) (ξ : Fin N → F) (hξ : ξ ≠ 0)
    (hGt_13 : ∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) : affineHeight ξ ≤ Real.log (maxHouse B) := by
  classical
  haveI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have expInProof_149 := oneLeMaxHouse_2 B
  let r : Fin N → F := fun j => ((B f i j : 𝓞 F) : F)
  have hr0 : r ≠ 0 := by
    intro h
    apply hB f
    refine Matrix.det_eq_zero_of_row_eq_zero i fun j => ?_
    have h' := congrFun h j
    simpa [r] using h'
  let Y : Matrix (Fin (N - 1)) (Fin N) F := Matrix.of fun b j => ((y b j : 𝓞 F) : F)
  have hspanImpl : Module.finrank F (Submodule.span F (Set.range fun b i => ((y b i : 𝓞 F) : F))) =
      N - 1 := by
    rw [finrank_span_eq_card hy, Fintype.card_fin]
  have hrank : Module.finrank F (LinearMap.range Y.mulVecLin) = N - 1 := by
    show Y.rank = N - 1
    rw [Matrix.rank_eq_finrank_span_row]
    exact hspanImpl
  have hkerImpl : Module.finrank F (LinearMap.ker Y.mulVecLin) = 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker Y.mulVecLin
    rw [hrank, Module.finrank_fin_fun] at h1
    omega
  have hmem : ∀ z : Fin N → F, (∀ b, z ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) →
      z ∈ LinearMap.ker Y.mulVecLin := by
    intro z hz
    rw [LinearMap.mem_ker]
    funext b
    show (fun j => Y b j) ⬝ᵥ z = 0
    rw [dotProduct_comm]
    exact hz b
  have hrmem : r ∈ LinearMap.ker Y.mulVecLin := hmem r fun b => hfi b
  obtain ⟨s, hs⟩ := (finrank_eq_one_iff_of_nonzero' (⟨r, hrmem⟩ : LinearMap.ker Y.mulVecLin)
    (fun h => hr0 (by simpa using congrArg Subtype.val h))).1 hkerImpl ⟨ξ, hmem ξ hGt_13⟩
  have hNNRealIdentity_5 : ξ = s • r := by simpa using (congrArg Subtype.val hs).symm
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hξ (by simpa using hNNRealIdentity_5)
  have hd0Impl : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hInfiniteNormIdentity : ∀ w : InfinitePlace F, infiniteNorm w r ≤ maxHouse B := fun w =>
    ciSup_le fun j => (houseBound_11 w _).trans (houseLeMaxHouse B f i j)
  have hInfiniteNormIdentity_2 : ∀ w : InfinitePlace F, 0 ≤ infiniteNorm w r := fun w =>
    le_ciSup_of_le (Set.finite_range _).bddAbove ⟨0, by omega⟩ (AbsoluteValue.nonneg w.1 _)
  have hFiniteNormIdentity_2 : ∀ v : FinitePlace F, finiteNorm v r ≤ 1 := fun v =>
    ciSup_le fun j => oneBound_43 v (B f i j)
  have hFiniteNormIdentity_3 : ∀ v : FinitePlace F, 0 ≤ finiteNorm v r := fun v =>
    le_ciSup_of_le (Set.finite_range _).bddAbove ⟨0, by omega⟩ (apply_nonneg _ _)
  have hinf : ∏ w : InfinitePlace F, infiniteNorm w r ^ w.mult ≤ maxHouse B ^ Module.finrank ℚ F := by
    calc ∏ w : InfinitePlace F, infiniteNorm w r ^ w.mult ≤ ∏ w : InfinitePlace F, maxHouse B ^ w.mult :=
          Finset.prod_le_prod₀ (fun w _ => pow_nonneg (hInfiniteNormIdentity_2 w) _)
            (fun w _ => pow_le_pow_left₀ (hInfiniteNormIdentity_2 w) (hInfiniteNormIdentity w) _)
      _ = maxHouse B ^ Module.finrank ℚ F := by
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have hrel : relativeLogHeight r ≤ maxHouse B ^ Module.finrank ℚ F := by
    unfold relativeLogHeight
    calc (∏ w : InfinitePlace F, infiniteNorm w r ^ w.mult) * ∏ᶠ v : FinitePlace F, finiteNorm v r
        ≤ maxHouse B ^ Module.finrank ℚ F * 1 :=
          mul_le_mul hinf (prodLeOne hFiniteNormIdentity_3 hFiniteNormIdentity_2)
            (finprod_nonneg fun v => hFiniteNormIdentity_3 v) (pow_nonneg (by linarith) _)
      _ = maxHouse B ^ Module.finrank ℚ F := mul_one _
  have hpos : 0 < relativeLogHeight r := by
    rw [relativeLogHeightEqHeight r hr0]
    exact Height.mulHeight_pos r
  rw [hNNRealIdentity_5]
  unfold affineHeight
  rw [relativeLogHeightEqHeight _ (smul_ne_zero hs0 hr0),
      Height.mulHeight_smul_eq_mulHeight _ hs0,
    ← relativeLogHeightEqHeight r hr0, div_le_iff₀ hd0Impl]
  calc Real.log (relativeLogHeight r) ≤ Real.log (maxHouse B ^ Module.finrank ℚ F) := Real.log_le_log hpos hrel
    _ = Real.log (maxHouse B) * Module.finrank ℚ F := by rw [Real.log_pow]; ring

theorem updateEqSum_4 {ι κ M : Type*} [DecidableEq ι] [Fintype κ] [AddCommMonoid M]
    (s : Finset ι) (G : ι → ℕ → M) (a : ι → κ → ℕ) {v : ι} (hvImpl : v ∈ s) (r : κ → ℕ) :
    ∑ x ∈ s, G x (∑ j, Function.update a v r x j) + G v (∑ j, a v j) =
      ∑ x ∈ s, G x (∑ j, a x j) + G v (∑ j, r j) := by
  have h1 := Finset.add_sum_erase s (fun x => G x (∑ j, Function.update a v r x j)) hvImpl
  have h2 := Finset.add_sum_erase s (fun x => G x (∑ j, a x j)) hvImpl
  have h3 : ∑ x ∈ s.erase v, G x (∑ j, Function.update a v r x j) =
      ∑ x ∈ s.erase v, G x (∑ j, a x j) :=
    Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  simp only [Function.update_self] at h1
  rw [← h1, h3, ← h2]
  abel

theorem updateEqSum_3 {κ : Type*} [DecidableEq κ] [Fintype κ] (e : κ → ℕ) {i : κ}
    (hi : e i ≠ 0) : ∑ j, Function.update e i (e i - 1) j + 1 = ∑ j, e j := by
  have h1 := Finset.add_sum_erase Finset.univ (Function.update e i (e i - 1)) (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ e (Finset.mem_univ i)
  have h3 : ∑ x ∈ Finset.univ.erase i, Function.update e i (e i - 1) x =
      ∑ x ∈ Finset.univ.erase i, e x :=
    Finset.sum_congr rfl fun x hx => Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
  rw [Function.update_self] at h1
  omega

theorem replacePLift_2 : ExplicitBoundsCondition_17 := by
  classical
  intro IsUnitSubmonoidCondition hR N q d t u hN K _ _ hd B hB T infinitePlaceInProof_42 submoduleZMod_2 y hy c a J hc1 hw hvImpl hvol hJImpl hcTImpl ξ hξ hGt_13
  replace hcTImpl := PLift.up hcTImpl
  have hd1Impl : 1 ≤ d := by rw [← hd]; exact Module.finrank_pos
  have hAInProof_4 : (1 : ℝ) ≤ d := by exact_mod_cast hd1Impl
  have hAInProof_5 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have expInProof_149 := oneLeMaxHouse_2 B
  have hℓ : 0 ≤ Real.log (maxHouse B) := Real.log_nonneg expInProof_149
  have hdisc : 0 ≤ Real.log |(discr K : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))
  have listHeightLog : 1 + Real.log (maxHouse B) ≤ logDiscr_3 B := by unfold logDiscr_3; linarith
  have hFieldTermLeMul : ((IsUnitSubmonoidCondition N q d t u : ℝ) + ((u : ℝ) + 1) + 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2) * logDiscr_3
      B ≤ J := by
    have h := hJImpl
    simp only [kappa30] at h
    push_cast at h
    linarith
  have hCastNonnegIdentity_16 : (0 : ℝ) ≤ IsUnitSubmonoidCondition N q d t u := Nat.cast_nonneg _
  have hLtOfLtOfLeIdentity_3 : 0 ≤ logDiscr_3 B := by linarith
  have formallyUnramifiedInProof_5 : ((u : ℝ) + 1) * logDiscr_3 B ≤ J := by
    nlinarith [mul_nonneg hCastNonnegIdentity_16 hLtOfLtOfLeIdentity_3, mul_nonneg
        (by positivity : (0 : ℝ) ≤ 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2) hLtOfLtOfLeIdentity_3]
  have hAlgOfSizeIdentity_5 : 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2 * logDiscr_3 B ≤ J := by
    nlinarith [mul_nonneg hCastNonnegIdentity_16 hLtOfLtOfLeIdentity_3, mul_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ) + 1) hLtOfLtOfLeIdentity_3]
  have hLogDiscrEqBy_6 : (IsUnitSubmonoidCondition N q d t u : ℝ) * logDiscr_3 B ≤ J := by
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2) hLtOfLtOfLeIdentity_3,
      mul_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ) + 1) hLtOfLtOfLeIdentity_3]
  have hu1 : (1 : ℝ) ≤ (u : ℝ) + 1 := by linarith [(Nat.cast_nonneg u : (0 : ℝ) ≤ u)]
  have hIdealEqBy : 0 < J := by
    nlinarith [mul_le_mul hu1 (by linarith : (1 : ℝ) ≤ logDiscr_3 B) zero_le_one (by linarith)]
  by_cases hdegImpl : ∃ f i, ∀ b, arithmeticRoth_3 B f i (fun j => ((y b j : 𝓞 K) : K)) = 0
  · obtain ⟨f, i, hfi⟩ := hdegImpl
    have key := affineHeightLeLog_2 hN B hB y hy f i hfi ξ hξ hGt_13
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right key (by positivity : (0 : ℝ) ≤ (u : ℝ) + 1),
      mul_le_mul_of_nonneg_right (by linarith : Real.log (maxHouse B) ≤ logDiscr_3 B)
        (by positivity : (0 : ℝ) ≤ (u : ℝ) + 1)]
  push_neg at hdegImpl
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = factorialInProof_88 N d (maxHouse B) := ⟨_, rfl⟩
  have hQ1Impl : 1 ≤ Q := hQ ▸ oneLeFactorial (by omega) d expInProof_149
  have hNatDegreeLeN_2 : Q ^ d ≤ Real.exp J := by
    rw [hQ]
    refine (factorialLeExp_4 hN hd1Impl expInProof_149).trans (Real.exp_le_exp.2 ?_)
    linarith [mul_le_mul_of_nonneg_left listHeightLog (by
        positivity : (0 : ℝ) ≤ 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2)]
  have hconj : ∀ (w : InfinitePlace K) (g : Fin q) (i : Fin N) (b : Fin (N - 1)),
      w (arithmeticRoth_3 B g i (fun j => ((y b j : 𝓞 K) : K))) ≤ Q * Real.exp J := by
    intro w g i b
    rw [hQ]
    exact factorialBound_14 B (infinitePlaceInProof_42 w) (hB (infinitePlaceInProof_42 w)) hd w _ (Real.exp_pos J).le
      (fun i' => (hw w i' b).trans (Real.exp_le_exp.2 (mul_le_of_le_one_left hIdealEqBy.le (hc1 w i'))))
      g i
  have hR1 : 1 ≤ Q * Real.exp J := one_le_mul_of_one_le_of_one_le hQ1Impl (Real.one_le_exp hIdealEqBy.le)
  have hInsertNotMem : (Q * Real.exp J) ^ d ≤ Real.exp (((d : ℝ) + 1) * J) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    calc Q ^ d * Real.exp (d * J) ≤ Real.exp J * Real.exp (d * J) :=
          mul_le_mul_of_nonneg_right hNatDegreeLeN_2 (Real.exp_pos _).le
      _ = Real.exp (((d : ℝ) + 1) * J) := by rw [← Real.exp_add]; congr 1; ring
  have hc2Impl : ∀ w i, -(2 * (d : ℝ) * N) ≤ c w i := by
    intro w i
    by_contra hlt
    push_neg at hlt
    obtain ⟨b, hb⟩ := hdegImpl (infinitePlaceInProof_42 w) i
    obtain ⟨sigInProof, hxo⟩ := existsRingOfIntegersCoeEqAlgebraMap B (infinitePlaceInProof_42 w) i (y b)
    have hHo : sigInProof ≠ 0 := by
      rintro rfl
      exact hb (by rw [← hxo]; simp)
    have hc0 : c w i ≤ 0 := by
      have : (0 : ℝ) ≤ 2 * d * N := by positivity
      linarith
    have hcJ : c w i * J ≤ 0 := by nlinarith
    have hwx : w (sigInProof : K) ≤ Real.exp (c w i * J) := by rw [hxo]; exact hw w i b
    have hSigEqExpLeOneIff : w (sigInProof : K) ≤ 1 := hwx.trans (Real.exp_le_one_iff.2 hcJ)
    have h1 := oneLePow_7 sigInProof hHo hd hR1
        (fun w' => by rw [hxo]; exact hconj w' (infinitePlaceInProof_42 w) i b)
      w hSigEqExpLeOneIff
    have h2 : (1 : ℝ) ≤ Real.exp (c w i * J + ((d : ℝ) + 1) * J) := by
      rw [Real.exp_add]
      exact h1.trans (mul_le_mul hwx hInsertNotMem (pow_nonneg (by linarith) _) (Real.exp_pos _).le)
    have h3 : 0 ≤ c w i * J + ((d : ℝ) + 1) * J := Real.one_le_exp_iff.1 h2
    have hDLeN : (d : ℝ) + 1 ≤ 2 * d * N := by
      nlinarith [mul_le_mul_of_nonneg_left hAInProof_5 (by linarith : (0 : ℝ) ≤ d)]
    nlinarith [mul_pos (by linarith : (0 : ℝ) < -(2 * (d : ℝ) * N) - c w i) hIdealEqBy,
      mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * (d : ℝ) * N - ((d : ℝ) + 1)) hIdealEqBy.le]
  have hex : ∃ n, ∃ a' : FinitePlace K → Fin N → ℕ, (∀ v i, a' v i ≤ a v i) ∧
      (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - logIdeal_3 T a' ≤
        -((d : ℝ) * J / ((t : ℝ) + 1)) ∧ ∑ v ∈ T, ∑ i, a' v i = n :=
    ⟨_, a, fun _ _ => le_rfl, hvol, rfl⟩
  obtain ⟨a', hByIdentity_41, hIntegralIdentityEqVleft, coeffInProof_52⟩ := Nat.find_spec hex
  have hminImpl : ∀ a'' : FinitePlace K → Fin N → ℕ, (∀ v i, a'' v i ≤ a v i) →
      (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - logIdeal_3 T a'' ≤
        -((d : ℝ) * J / ((t : ℝ) + 1)) → ∑ v ∈ T, ∑ i, a' v i ≤ ∑ v ∈ T, ∑ i, a'' v i := by
    intro a'' h1 h2
    rw [coeffInProof_52]
    exact Nat.find_min' hex ⟨a'', h1, h2, rfl⟩
  have hkeyImpl : ∀ v ∈ T, 2 ≤ ∑ i, a' v i → logIdeal_3 T a' <
      (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J + (d : ℝ) * J / ((t : ℝ) + 1) +
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
    intro v hvT h2
    obtain ⟨i, hi⟩ : ∃ i, a' v i ≠ 0 := by
      by_contra h
      push_neg at h
      simp [h] at h2
    obtain ⟨r, hr⟩ : ∃ r : Fin N → ℕ, r = Function.update (a' v) i (a' v i - 1) := ⟨_, rfl⟩
    obtain ⟨a'', ha''⟩ : ∃ a'' : FinitePlace K → Fin N → ℕ, a'' = Function.update a' v r :=
      ⟨_, rfl⟩
    have mulLeAdd : ∑ j, r j + 1 = ∑ j, a' v j := by rw [hr]; exact updateEqSum_3 _ hi
    have hAEqBy : ∀ x j, a'' x j ≤ a x j := by
      intro x j
      rw [ha'']
      by_cases hx : x = v
      · subst hx
        rw [Function.update_self, hr]
        by_cases hj : j = i
        · subst hj
          rw [Function.update_self]
          exact (Nat.sub_le _ _).trans (hByIdentity_41 _ _)
        · rw [Function.update_of_ne hj]
          exact hByIdentity_41 _ _
      · rw [Function.update_of_ne hx]
        exact hByIdentity_41 x j
    have hAEqSum : ∑ x ∈ T, ∑ j, a'' x j + 1 = ∑ x ∈ T, ∑ j, a' x j := by
      have h := updateEqSum_4 T (fun _ n => n) a' hvT r
      rw [← ha''] at h
      omega
    have hexc : logIdeal_3 T a'' + Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) =
        logIdeal_3 T a' := by
      have h := updateEqSum_4 T
        (fun x n => (((n - 1 : ℕ) : ℝ)) * Real.log (Ideal.absNorm x.maximalIdeal.asIdeal)) a' hvT r
      rw [← ha''] at h
      have hc : (∑ j, a' v j) - 1 = ((∑ j, r j) - 1) + 1 := by omega
      rw [hc] at h
      push_cast at h
      unfold logIdeal_3
      linear_combination h
    have hnot : ¬ ((∑ w : InfinitePlace K, ∑ i : Fin N,
        (w.mult : ℝ) * c w i) * J - logIdeal_3 T a'' ≤
        -((d : ℝ) * J / ((t : ℝ) + 1))) := by
      intro hV
      have := hminImpl a'' hAEqBy hV
      omega
    push_neg at hnot
    linarith
  obtain ⟨T', hT'⟩ : ∃ T' : Finset (FinitePlace K), T' = T.filter (fun v => 2 ≤ ∑ i, a' v i) :=
    ⟨_, rfl⟩
  have hHTIff : ∀ v, v ∈ T' ↔ v ∈ T ∧ 2 ≤ ∑ i, a' v i := fun v => by rw [hT', Finset.mem_filter]
  have hLogIdealIdentity : logIdeal_3 T' a' = logIdeal_3 T a' := by
    rw [hT']
    unfold logIdeal_3
    refine Finset.sum_filter_of_ne fun v _ hvImpl => ?_
    by_contra h
    push_neg at h
    apply hvImpl
    have h0 : (∑ i, a' v i) - 1 = 0 := by omega
    simp [h0]
  have aevalInProof_81 : ∀ v : FinitePlace K, (1 : ℝ) ≤ Ideal.absNorm v.maximalIdeal.asIdeal := fun v => by
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
  have hLogBound_38 : ∀ v ∈ T', Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ ((d : ℝ) + 1) * J := by
    intro v hvm
    obtain ⟨hvT, h2⟩ := (hHTIff v).1 hvm
    obtain ⟨i, hi⟩ : ∃ i, a' v i ≠ 0 := by
      by_contra h
      push_neg at h
      simp [h] at h2
    obtain ⟨b, hb⟩ := hdegImpl (submoduleZMod_2 v) i
    obtain ⟨sigInProof, hxo⟩ := existsRingOfIntegersCoeEqAlgebraMap B (submoduleZMod_2 v) i (y b)
    have hHo : sigInProof ≠ 0 := by
      rintro rfl
      exact hb (by rw [← hxo]; simp)
    have hNpos : (0 : ℝ) < Ideal.absNorm v.maximalIdeal.asIdeal := by linarith [aevalInProof_81 v]
    have hai : a v i ≠ 0 := by have := hByIdentity_41 v i; omega
    have hvx : v (sigInProof : K) ≤ (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)⁻¹ := by
      rw [hxo]
      exact (hvImpl v hvT i b).trans (inv_anti₀ hNpos (le_self_pow₀ (aevalInProof_81 v) hai))
    have h1 := oneLePow_8 sigInProof hHo hd (by linarith : (0 : ℝ) ≤ Q * Real.exp J)
      (fun w' => by rw [hxo]; exact hconj w' (submoduleZMod_2 v) i b) v
    have h3 : 1 ≤ Real.exp (((d : ℝ) + 1) * J) * (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)⁻¹ :=
      h1.trans (mul_le_mul hInsertNotMem hvx (apply_nonneg _ _) (Real.exp_pos _).le)
    have h4 : (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤ Real.exp (((d : ℝ) + 1) * J) := by
      have h5 := mul_le_mul_of_nonneg_right h3 hNpos.le
      rwa [one_mul, mul_assoc, inv_mul_cancel₀ hNpos.ne', mul_one] at h5
    exact (Real.log_le_iff_le_exp hNpos).2 h4
  have hIteratedPreimageMembership : (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) ≤ d * N := by
    calc (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i)
        ≤ ∑ w : InfinitePlace K, ∑ _i : Fin N, (w.mult : ℝ) * 1 :=
          Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hc1 w i) (Nat.cast_nonneg _)
      _ = ∑ w : InfinitePlace K, (N : ℝ) * (w.mult : ℝ) := Finset.sum_congr rfl fun w _ => by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      _ = d * N := by
          rw [← Finset.mul_sum, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, hd]
          ring
  have horder : logIdeal_7 T' a' ≤ 6 * (d : ℝ) * N * J := by
    have hLogIdealEqBy : logIdeal_7 T' a' ≤ 2 * logIdeal_3 T' a' := by
      unfold logIdeal_7 logIdeal_3
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v hvImpl => ?_
      have h2 := ((hHTIff v).1 hvImpl).2
      have hL := Real.log_natCast_nonneg (Ideal.absNorm v.maximalIdeal.asIdeal)
      obtain ⟨s, hs⟩ : ∃ s, s = ∑ i, a' v i := ⟨_, rfl⟩
      rw [← hs] at h2 ⊢
      have hs2Impl : (2 : ℝ) ≤ s := by exact_mod_cast h2
      rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
      calc (s : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) =
          2 * (((s : ℝ) - 1) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) -
            ((s : ℝ) - 2) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by ring
        _ ≤ 2 * (((s : ℝ) - 1) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) :=
          sub_le_self _ (mul_nonneg (by linarith) hL)
    by_cases hInrIdentity_11 : T'.Nonempty
    · obtain ⟨v, hvImpl⟩ := hInrIdentity_11
      obtain ⟨hvT, h2⟩ := (hHTIff v).1 hvImpl
      have hk := hkeyImpl v hvT h2
      have basisInProof_18 := hLogBound_38 v hvImpl
      have hdt : (d : ℝ) * J / ((t : ℝ) + 1) ≤ d * J :=
        div_le_self (mul_nonneg (Nat.cast_nonneg _) hIdealEqBy.le)
          (by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])
      have hcJ := mul_le_mul_of_nonneg_right hIteratedPreimageMembership hIdealEqBy.le
      have e1 : 2 * (d : ℝ) * J ≤ d * N * J := by
        calc 2 * (d : ℝ) * J = (d * J) * 2 := by ring
          _ ≤ (d * J) * N := mul_le_mul_of_nonneg_left hAInProof_5
              (mul_nonneg (Nat.cast_nonneg _) hIdealEqBy.le)
          _ = d * N * J := by ring
      have e2 : J ≤ (d : ℝ) * J := by
        calc J = 1 * J := by ring
          _ ≤ d * J := mul_le_mul_of_nonneg_right hAInProof_4 hIdealEqBy.le
      have e3Impl : 0 ≤ (d : ℝ) * N * J := mul_nonneg (by positivity) hIdealEqBy.le
      rw [hLogIdealIdentity] at hLogIdealEqBy
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hInrIdentity_11
      rw [hInrIdentity_11]
      simp only [logIdeal_7, Finset.sum_empty]
      exact mul_nonneg (by positivity) hIdealEqBy.le
  have hv' : ∀ v ∈ T', ∀ i b, v (arithmeticRoth_3 B (submoduleZMod_2 v) i fun j => ((y b j : 𝓞 K) : K)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a' v i)⁻¹ := by
    intro v hvm i b
    have hvT := ((hHTIff v).1 hvm).1
    exact (hvImpl v hvT i b).trans
      (inv_anti₀ (pow_pos (by linarith [aevalInProof_81 v]) _) (pow_le_pow_right₀ (aevalInProof_81 v) (hByIdentity_41 v i)))
  have hInfinitePlaceBound_3 : (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - logIdeal_3 T' a' ≤
      -((d : ℝ) * J / ((t : ℝ) + 1)) := by rw [hLogIdealIdentity]; exact hIntegralIdentityEqVleft
  have hsub : Real.log (idealAbsNorm T') ≤ Real.log (idealAbsNorm T) := by
    have e : ∀ S : Finset (FinitePlace K), Real.log (idealAbsNorm S) = _ := fun S =>
      Real.log_prod fun v _ => (one_pos.trans_le (aevalInProof_81 v)).ne'
    rw [e, e]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun v hvImpl => ((hHTIff v).1 hvImpl).1) fun v _ _ =>
        Real.log_nonneg (aevalInProof_81 v)
  exact hR N q d t u hN K hd B hB T' infinitePlaceInProof_42 submoduleZMod_2 y hy c a' J hc1 hc2Impl hdegImpl
    (fun v hvImpl => ((hHTIff v).1 hvImpl).2) hLogBound_38 horder hw hv' hInfinitePlaceBound_3 hLogDiscrEqBy_6
    (le_trans (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _)) hcTImpl.down) ξ hξ hGt_13

end ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
