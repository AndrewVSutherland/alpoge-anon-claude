import Mathlib
import P.SpecialClosureComplexity.AuxiliaryModularForms.IsIntegralElemCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.AuxiliaryModularForms
open MvPolynomial

theorem linearIndependentGt_30 {G ι : Type} [Fintype ι] (L : IntermediateField ℚ ℂ) (b : ι → G → L)
    (hb : LinearIndependent L b) : LinearIndependent ℂ (fun i g => ((b i g : L) : ℂ)) := by
  rw [Fintype.linearIndependent_iff] at hb ⊢
  intro z hz i
  let B := Module.Basis.ofVectorSpace L ℂ
  have key : ∀ β, ∀ i, B.repr (z i) β = 0 := by
    intro β
    apply hb (fun i => B.repr (z i) β)
    funext g
    have h1 := congrFun hz g
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 ⊢
    have h3 : (∑ i, (b i g) • z i) = ∑ i, z i * ((b i g : L) : ℂ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, IntermediateField.algebraMap_apply, mul_comm]
    have h2 : B.repr (∑ i, (b i g) • z i) β = ∑ i, B.repr (z i) β * b i g := by
      simp only [map_sum, LinearEquiv.map_smul, Finsupp.coe_finset_sum, Finset.sum_apply,
        Finsupp.smul_apply, smul_eq_mul, mul_comm]
    rw [← h2, h3, h1, map_zero, Finsupp.zero_apply]
  have : B.repr (z i) = 0 := Finsupp.ext fun β => key β i
  simpa using this

theorem finrankBound_111 {G : Type} [Fintype G] (L : IntermediateField ℚ ℂ) (X : Set (G → L)) :
    Module.finrank L (Submodule.span L X) ≤
      Module.finrank ℂ (Submodule.span ℂ ((fun v g => ((v g : L) : ℂ)) '' X)) := by
  classical
  obtain ⟨b, hPowEqLtTwoPowSelf, hspImpl, hli⟩ := exists_linearIndependent L X
  have hfin : b.Finite := hli.setFinite
  letI := hfin.fintype
  rw [← hspImpl, finrank_span_set_eq_card hli, Set.toFinset_card]
  have hLinearIndependentIdentity_2 := linearIndependentGt_30 L (fun v : b => (v : G → L)) hli
  rw [← finrank_span_eq_card hLinearIndependentIdentity_2]
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  rintro _ ⟨v, rfl⟩
  exact ⟨v, hPowEqLtTwoPowSelf v.2, rfl⟩

theorem matrixEqZero_176 {G W : Type} [Fintype G] [Finite W] (matrixInProof_20 : W → G → ℂ) (ρ : ℕ)
    (T : (G → ℂ) →ₗ[ℂ] (Fin ρ → ℂ)) (hT : ∀ c, T c = 0 → ∀ w, ∑ g, matrixInProof_20 w g * c g = 0) :
    ∃ (m' : ℕ) (selImpl : Fin m' → W), m' ≤ ρ ∧ ∀ c : G → ℂ, (∀ i, ∑ g, matrixInProof_20 (selImpl i) g * c g = 0) →
      ∀ w, ∑ g, matrixInProof_20 w g * c g = 0 := by
  classical
  obtain ⟨b, hbSImpl, hspImpl, hli⟩ := exists_linearIndependent ℂ (Set.range matrixInProof_20)
  have hfin : b.Finite := (Set.finite_range matrixInProof_20).subset hbSImpl
  letI := hfin.fintype
  let u : Fin (Fintype.card b) → G → ℂ := fun i => ((Fintype.equivFin b).symm i : G → ℂ)
  have hu : ∀ i, ∃ w, matrixInProof_20 w = u i := fun i => hbSImpl ((Fintype.equivFin b).symm i).2
  choose selImpl hInrIdentity using hu
  refine ⟨Fintype.card b, selImpl, ?_, ?_⟩
  · have hLinearIndependentEqEquivFin : LinearIndependent ℂ u := hli.comp _ (Fintype.equivFin b).symm.injective
    let A : Matrix (Fin (Fintype.card b)) G ℂ := Matrix.of u
    have hr : A.rank = Fintype.card b := by
      rw [Matrix.rank_eq_finrank_span_row, show Set.range A.row = Set.range u from rfl,
        finrank_span_eq_card hLinearIndependentEqEquivFin, Fintype.card_fin]
    have hkerImpl : LinearMap.ker T ≤ LinearMap.ker A.mulVecLin := by
      intro c hc
      rw [LinearMap.mem_ker] at hc ⊢
      funext i
      have := hT c hc (selImpl i)
      rw [hInrIdentity i] at this
      simpa [A, Matrix.mulVec, dotProduct] using this
    have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    have h2 := LinearMap.finrank_range_add_finrank_ker T
    have h3 := Submodule.finrank_mono hkerImpl
    have h4 : Module.finrank ℂ (LinearMap.range T) ≤ ρ := by
      have := Submodule.finrank_le (LinearMap.range T); simpa using this
    have h5 : A.rank = Module.finrank ℂ (LinearMap.range A.mulVecLin) := rfl
    omega
  · intro c hc w
    let φ : (G → ℂ) →ₗ[ℂ] ℂ := ∑ g, c g • LinearMap.proj g
    have hφ : ∀ v, φ v = ∑ g, v g * c g := by
      intro v; simp [φ, mul_comm]
    have hb : b ⊆ LinearMap.ker φ := by
      intro v hvImpl
      have := hc ((Fintype.equivFin b) ⟨v, hvImpl⟩)
      rw [hInrIdentity] at this
      simp only [u, Equiv.symm_apply_apply] at this
      rw [SetLike.mem_coe, LinearMap.mem_ker, hφ]; exact this
    have hw : matrixInProof_20 w ∈ LinearMap.ker φ := by
      have h := Submodule.span_le.mpr hb
      rw [hspImpl] at h
      exact h (Submodule.subset_span ⟨w, rfl⟩)
    rw [LinearMap.mem_ker, hφ] at hw; exact hw

theorem comapBound_10 {M G : Type} [AddCommGroup M] [Module ℂ M] [Fintype G]
    (π : (G → ℂ) →ₗ[ℂ] M) (U : Submodule ℂ (G → ℂ)) (E : Submodule ℂ M) (s : ℕ)
    (f : Fin (s + 1) → M) (hf : ∀ i, f i ∈ LinearMap.range π)
    (hfE : ∀ a : Fin (s + 1) → ℂ, ∑ i, a i • f i ∈ E → a = 0)
    (hU : Fintype.card G ≤ s + Module.finrank ℂ U) : ¬ U ≤ E.comap π := by
  intro hle
  choose c hc using hf
  have hπ : ∀ a : Fin (s + 1) → ℂ, π (∑ i, a i • c i) = ∑ i, a i • f i := by
    intro a; simp [map_sum, hc]
  have hli : LinearIndependent ℂ c := by
    rw [Fintype.linearIndependent_iff]; intro a ha
    have : ∑ i, a i • f i ∈ E := by rw [← hπ, ha, map_zero]; exact E.zero_mem
    exact congrFun (hfE a this)
  have hW : Module.finrank ℂ (Submodule.span ℂ (Set.range c)) = s + 1 := by
    rw [finrank_span_eq_card hli]; simp
  have hinf : U ⊓ Submodule.span ℂ (Set.range c) = ⊥ := by
    rw [eq_bot_iff]; intro v hvImpl
    obtain ⟨hvU, hvW⟩ := Submodule.mem_inf.mp hvImpl
    rw [Submodule.mem_span_range_iff_exists_fun] at hvW
    obtain ⟨a, rfl⟩ := hvW
    have hE : ∑ i, a i • f i ∈ E := by
      have := hle hvU; rw [Submodule.mem_comap, hπ] at this; exact this
    have := hfE a hE; subst this; simp
  have := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span ℂ (Set.range c))
  rw [hinf, finrank_bot, add_zero] at this
  have h2 := Submodule.finrank_le (U ⊔ Submodule.span ℂ (Set.range c))
  rw [Module.finrank_fintype_fun_eq_card] at h2
  omega

theorem sumNotMem_2 {M : Type} [AddCommGroup M] [Module ℂ M] (N : ℕ) (E : Fin N → Submodule ℂ M)
    (y : Fin N → M) (hy : ∀ t, y t ∉ E t) :
    ∃ a : Fin N → ℕ, (∀ t, a t ≤ N) ∧ ∀ t, ∑ s, (a s : ℂ) • y s ∉ E t := by
  classical
  have key : ∀ S : Finset (Fin N), ∃ a : Fin N → ℕ, (∀ t, a t ≤ N) ∧
      ∀ t, (∃ s ∈ S, y s ∉ E t) → ∑ s ∈ S, (a s : ℂ) • y s ∉ E t := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨0, fun _ => Nat.zero_le _, fun t ⟨s, hs, _⟩ => absurd hs (Finset.notMem_empty s)⟩
    | insert s₀ S hs₀ ih =>
      obtain ⟨a, ha, hS⟩ := ih
      set z := ∑ s ∈ S, (a s : ℂ) • y s with hz
      let supportLeLog : Fin N → Finset ℕ := fun t =>
        (Finset.range (N + 1)).filter (fun n => z + (n : ℂ) • y s₀ ∈ E t)
      let rel : Finset (Fin N) := Finset.univ.filter (fun t => z ∉ E t ∨ y s₀ ∉ E t)
      have hUnivGtGood : ∀ t ∈ rel, (supportLeLog t).card ≤ 1 := by
        intro t ht
        simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        rw [Finset.card_le_one]
        intro n₁ h₁ n₂ h₂
        simp only [supportLeLog, Finset.mem_filter] at h₁ h₂
        by_contra hNeInProof
        have hsub : ((n₁ : ℂ) - n₂) • y s₀ ∈ E t := by
          have := (E t).sub_mem h₁.2 h₂.2; rw [sub_smul]; convert this using 1; abel
        have hne' : ((n₁ : ℂ) - n₂) ≠ 0 := by rw [sub_ne_zero]; exact_mod_cast hNeInProof
        have hy0 : y s₀ ∈ E t := by
          have := (E t).smul_mem ((n₁ : ℂ) - n₂)⁻¹ hsub
          rwa [smul_smul, inv_mul_cancel₀ hne', one_smul] at this
        have hz0Impl : z ∈ E t := by
          have := (E t).sub_mem h₁.2 ((E t).smul_mem (n₁ : ℂ) hy0); simpa using this
        rcases ht with h | h <;> contradiction
      have hcard : (rel.biUnion supportLeLog).card < (Finset.range (N + 1)).card := by
        calc (rel.biUnion supportLeLog).card ≤ ∑ t ∈ rel, (supportLeLog t).card := Finset.card_biUnion_le
          _ ≤ ∑ t ∈ rel, 1 := Finset.sum_le_sum hUnivGtGood
          _ = rel.card := by simp
          _ ≤ N := by simpa using Finset.card_le_univ rel
          _ < _ := by simp
      obtain ⟨n, hn, hnb⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      refine ⟨Function.update a s₀ n, ?_, ?_⟩
      · intro t
        by_cases h : t = s₀
        · subst h; simp only [Function.update_self]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        · simp only [Function.update_of_ne h]; exact ha t
      · intro t ht
        rw [Finset.sum_insert hs₀]
        have hsum : ∑ s ∈ S, ((Function.update a s₀ n s : ℕ) : ℂ) • y s = z := by
          rw [hz]
          exact Finset.sum_congr rfl fun s hs => by
            rw [Function.update_of_ne (by rintro rfl; exact hs₀ hs)]
        rw [hsum, Function.update_self, add_comm]
        have htrImpl : t ∈ rel := by
          simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and]
          obtain ⟨s, hs, hsy⟩ := ht
          rcases Finset.mem_insert.mp hs with rfl | hs
          · exact Or.inr hsy
          · exact Or.inl (hS t ⟨s, hs, hsy⟩)
        intro hmem
        apply hnb
        rw [Finset.mem_biUnion]
        exact ⟨t, htrImpl, Finset.mem_filter.mpr ⟨hn, hmem⟩⟩
  obtain ⟨a, ha, h⟩ := key Finset.univ
  exact ⟨a, ha, fun t => h t ⟨t, Finset.mem_univ _, hy t⟩⟩

theorem existsToRatAlgHomIntermediateField (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L] (ψ : L →+* ℂ) :
    ∃ τ : ℂ ≃+* ℂ, ∀ a : L, τ a = ψ a := by
  classical
  let ψ' : L →ₐ[ℚ] ℂ := ψ.toRatAlgHom
  let S : IntermediateField ℚ ℂ := ψ'.fieldRange
  let e0 : L ≃ₐ[ℚ] S := AlgEquiv.ofInjectiveField ψ'
  haveI : FiniteDimensional ℚ S := LinearEquiv.finiteDimensional e0.toLinearEquiv
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis L ℂ
  have hSMemQ : IsTranscendenceBasis ℚ ((↑) : s → ℂ) :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ L).mpr hs
  have hsS : IsTranscendenceBasis S ((↑) : s → ℂ) :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ S).mp hSMemQ
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis ((↑) : s → ℂ) hs
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis ((↑) : s → ℂ) hsS
  let e : Algebra.adjoin L (Set.range ((↑) : s → ℂ)) ≃+* Algebra.adjoin S (Set.range ((↑) : s → ℂ)) :=
    hs.1.aevalEquiv.symm.toRingEquiv.trans
      ((MvPolynomial.mapEquiv s e0.toRingEquiv).trans hsS.1.aevalEquiv.toRingEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ e, fun a => ?_⟩
  have h := IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ e (algebraMap L _ a)
  have h2 : e (algebraMap L _ a) = algebraMap S _ (e0 a) := by
    show hsS.1.aevalEquiv (MvPolynomial.mapEquiv s e0.toRingEquiv
      (hs.1.aevalEquiv.symm (algebraMap L _ a))) = _
    rw [AlgEquiv.commutes, MvPolynomial.algebraMap_eq, MvPolynomial.mapEquiv_apply,
      MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    rfl
  rw [h2] at h
  have h3 : (algebraMap (Algebra.adjoin L (Set.range ((↑) : s → ℂ))) ℂ (algebraMap L _ a)) = (a : ℂ) := rfl
  rw [h3] at h
  rw [h]
  show ((e0 a : S) : ℂ) = ψ a
  rfl

theorem heightLeFinrank_12 (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] (y : ι → K) (B : ℝ)
    (hB : 0 ≤ B) (hint : ∀ i, IsIntegral ℤ (y i)) (hle : ∀ (φ : K →+* ℂ) i, ‖φ (y i)‖ ≤ Real.exp B) :
    Height.logHeight y ≤ B * Module.finrank ℚ K := by
  classical
  by_cases hy : y = 0
  · subst hy; simp only [Height.logHeight_zero]; positivity
  obtain ⟨i₀, _⟩ : ∃ i, y i ≠ 0 := by
    by_contra h; push_neg at h; exact hy (funext h)
  haveI : Nonempty ι := ⟨i₀⟩
  have hfin : (∏ᶠ v : NumberField.FinitePlace K, ⨆ i, v (y i)) ≤ 1 := by
    have h1 : ∀ v : NumberField.FinitePlace K, (⨆ i, v (y i)) ≤ 1 := by
      intro v
      refine ciSup_le fun i => ?_
      rw [← NumberField.FinitePlace.norm_embedding_eq]
      exact NumberField.FinitePlace.norm_le_one (K := K) (v := v.maximalIdeal)
        (x := (⟨y i, hint i⟩ : NumberField.RingOfIntegers K))
    have h0 : ∀ v : NumberField.FinitePlace K, 0 ≤ (⨆ i, v (y i)) :=
      fun v => le_ciSup_of_le (Set.finite_range _).bddAbove i₀ (by positivity)
    by_cases H : (fun v : NumberField.FinitePlace K => ⨆ i, v (y i)).HasFiniteMulSupport
    · calc (∏ᶠ v : NumberField.FinitePlace K, ⨆ i, v (y i)) ≤ ∏ᶠ _ : NumberField.FinitePlace K, (1 : ℝ) :=
            finprod_le_finprod₀ H h0 (by fun_prop) h1
        _ = 1 := finprod_one
    · rw [finprod_of_not_hasFiniteMulSupport H]
  have hValueNeZero_38 : ∀ v : NumberField.InfinitePlace K, 0 ≤ (⨆ i, v (y i)) :=
    fun v => le_ciSup_of_le (Set.finite_range _).bddAbove i₀ (by positivity)
  have hinf : (∏ v : NumberField.InfinitePlace K, (⨆ i, v (y i)) ^ v.mult) ≤
      Real.exp B ^ (Module.finrank ℚ K) := by
    rw [← NumberField.totalWeight_eq_finrank, NumberField.totalWeight_eq_sum_mult,
      ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun v _ => pow_nonneg (hValueNeZero_38 v) _) fun v _ => ?_
    refine pow_le_pow_left₀ (hValueNeZero_38 v) (ciSup_le fun i => ?_) _
    rw [← NumberField.InfinitePlace.norm_embedding_eq]
    exact hle _ i
  have hpos := Height.mulHeight_pos y
  rw [Height.logHeight_eq_log_mulHeight]
  have hm : Height.mulHeight y ≤ Real.exp B ^ (Module.finrank ℚ K) := by
    rw [NumberField.mulHeight_eq hy]
    have hA : 0 ≤ ∏ v : NumberField.InfinitePlace K, (⨆ i, v (y i)) ^ v.mult :=
      Finset.prod_nonneg fun v _ => pow_nonneg (hValueNeZero_38 v) _
    calc _ ≤ (∏ v : NumberField.InfinitePlace K, (⨆ i, v (y i)) ^ v.mult) * 1 :=
          mul_le_mul_of_nonneg_left hfin hA
      _ ≤ _ := by rw [mul_one]; exact hinf
  calc Real.log (Height.mulHeight y) ≤ Real.log (Real.exp B ^ (Module.finrank ℚ K)) :=
        Real.log_le_log hpos hm
    _ = B * Module.finrank ℚ K := by rw [Real.log_pow, Real.log_exp, mul_comm]

theorem logBound_600 (A : ℝ) (hA : 0 ≤ A) (k : ℕ) :
    A * Real.log (k + 1) ≤ k + 1 + (A + 1) * Real.log (A + 1) := by
  have hA1 : 0 < A + 1 := by linarith
  have hk : (0 : ℝ) < k + 1 := by positivity
  have h1 := Real.log_le_sub_one_of_pos (div_pos hk hA1)
  rw [Real.log_div hk.ne' hA1.ne'] at h1
  have hl : 0 ≤ Real.log ((k : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  have h2 : (A + 1) * (Real.log (k + 1) - Real.log (A + 1)) ≤ (A + 1) * ((k + 1) / (A + 1) - 1) :=
    mul_le_mul_of_nonneg_left h1 hA1.le
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ hA1.ne', mul_one] at h2
  nlinarith

theorem expBound_211 (c₀ e m D N realInProof_41 k j q d : ℕ) (C P η Δ : ℝ) (hP : 0 ≤ P) (hη : 0 ≤ η) (hq : 0 < q)
    (hn : realInProof_41 ≤ m * (k + 1) ^ (e + 1)) :
    (realInProof_41 : ℝ) * ((N : ℝ) + 1) ^ 2 * (((D : ℝ) + realInProof_41 + 2) ^ c₀ *
      Real.exp (c₀ * Δ / D + (|C| + (k + j) * P + (k + j * d) * η) / q)) * Real.exp (C + k * P) ≤
    Real.exp ((C + |C| + 2 * Real.log (N + 1) + c₀ * Δ / D + (c₀ + 1) * Real.log (D + m + 2) + 1 +
      ((c₀ + 1) * (e + 1) + 1) * Real.log ((c₀ + 1) * (e + 1) + 1)) + k * (P + 1) +
      (k + j) * (P + (d + 1) * η) / q) := by
  set X : ℝ := (D : ℝ) + realInProof_41 + 2 with hX
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hClosedBallMembership : 0 < X := by positivity
  have hNLeX : (realInProof_41 : ℝ) ≤ X := by rw [hX]; linarith
  have h1 : (realInProof_41 : ℝ) * X ^ c₀ ≤ X ^ (c₀ + 1) := by
    rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left hNLeX (by positivity)
  have hXLeMax : X ≤ ((D : ℝ) + m + 2) * ((k : ℝ) + 1) ^ (e + 1) := by
    have hn' : (realInProof_41 : ℝ) ≤ m * ((k : ℝ) + 1) ^ (e + 1) := by exact_mod_cast hn
    have hk1Impl : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ (e + 1) := one_le_pow₀ (by linarith)
    rw [hX]; nlinarith
  have h2 : X ^ (c₀ + 1) ≤ Real.exp ((c₀ + 1) * Real.log (D + m + 2) +
      ((c₀ + 1) * (e + 1)) * Real.log (k + 1)) := by
    rw [← Real.exp_log (pow_pos hClosedBallMembership _)]
    apply Real.exp_le_exp.mpr
    rw [Real.log_pow]
    have := Real.log_le_log hClosedBallMembership hXLeMax
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at this
    push_cast at this ⊢
    have hc : (0 : ℝ) ≤ c₀ + 1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this hc]
  have h3 : ((N : ℝ) + 1) ^ 2 = Real.exp (2 * Real.log (N + 1)) := by
    rw [show (2 : ℝ) * Real.log (N + 1) = Real.log (((N : ℝ) + 1) ^ 2) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by positivity)]
  have h4 := logBound_600 ((c₀ + 1) * (e + 1)) (by positivity) k
  have h5 : (|C| + (k + j) * P + (k + j * d) * η) / q ≤ |C| + (k + j) * (P + (d + 1) * η) / q := by
    have hq1Impl : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hq0Impl : (0 : ℝ) < q := by linarith
    rw [add_assoc, add_div]
    have : |C| / q ≤ |C| := div_le_self (abs_nonneg C) hq1Impl
    have : ((k + j) * P + (k + j * d) * η) / q ≤ (k + j) * (P + (d + 1) * η) / q := by
      apply div_le_div_of_nonneg_right _ hq0Impl.le
      nlinarith [mul_nonneg (mul_nonneg hk0Impl hd0Impl) hη, mul_nonneg hj0 hη]
    linarith
  calc (realInProof_41 : ℝ) * ((N : ℝ) + 1) ^ 2 * (X ^ c₀ *
        Real.exp (c₀ * Δ / D + (|C| + (k + j) * P + (k + j * d) * η) / q)) * Real.exp (C + k * P)
      = ((realInProof_41 : ℝ) * X ^ c₀) * (((N : ℝ) + 1) ^ 2 * (Real.exp (c₀ * Δ / D +
          (|C| + (k + j) * P + (k + j * d) * η) / q) * Real.exp (C + k * P))) := by ring
    _ ≤ X ^ (c₀ + 1) * (((N : ℝ) + 1) ^ 2 * (Real.exp (c₀ * Δ / D +
          (|C| + (k + j) * P + (k + j * d) * η) / q) * Real.exp (C + k * P))) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ Real.exp ((c₀ + 1) * Real.log (D + m + 2) + ((c₀ + 1) * (e + 1)) * Real.log (k + 1)) *
        (((N : ℝ) + 1) ^ 2 * (Real.exp (c₀ * Δ / D +
          (|C| + (k + j) * P + (k + j * d) * η) / q) * Real.exp (C + k * P))) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = Real.exp ((c₀ + 1) * Real.log (D + m + 2) + ((c₀ + 1) * (e + 1)) * Real.log (k + 1) +
        (2 * Real.log (N + 1) + ((c₀ * Δ / D + (|C| + (k + j) * P + (k + j * d) * η) / q) +
          (C + k * P)))) := by
        rw [h3]; simp only [Real.exp_add]
    _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        nlinarith

theorem isIntegralInProof_96 {σ R : Type} [CommRing R] [Algebra ℂ R] (x : σ → R) (χ : R →ₐ[ℂ] ℂ)
    (hx : ∀ i, IsIntegral ℤ (χ (x i))) (r : R) (hr : ValuationSubringValuationCondition x subringInProof_16 r) : IsIntegral ℤ (χ r) := by
  obtain ⟨p, hpmImpl, hp⟩ := hr
  let h : MvPolynomial σ subringInProof_16 →+* ℂ := χ.toRingHom.comp (padicAlgCl_2 x subringInProof_16)
  have hint : ∀ q, h q ∈ integralClosure ℤ ℂ := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a =>
      have : h (MvPolynomial.C a) = (a : ℂ) := by simp [h, padicAlgCl_2]; rfl
      rw [this]; exact a.2
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]; refine mul_mem hp ?_
      have : h (MvPolynomial.X i) = χ (x i) := by simp [h, padicAlgCl_2]
      rw [this]; exact hx i
  let h' : MvPolynomial σ subringInProof_16 →+* integralClosure ℤ ℂ := h.codRestrict (integralClosure ℤ ℂ) hint
  have hI : IsIntegral (integralClosure ℤ ℂ) (χ r) := by
    refine ⟨p.map h', hpmImpl.map h', ?_⟩
    rw [Polynomial.eval₂_map]
    have e1 : (algebraMap (integralClosure ℤ ℂ) ℂ).comp h' = h := by ext q <;> rfl
    rw [e1]
    have := Polynomial.hom_eval₂ p (padicAlgCl_2 x subringInProof_16) χ.toRingHom r
    rw [hp, map_zero] at this
    exact this.symm
  exact isIntegral_trans (χ r) hI

theorem addSubmonoidInProof_9 : CardAevalCondition := by
  intro addSubmonoidInProof_18 toFinsuppInProof e
  obtain ⟨c₀, hS⟩ := addSubmonoidInProof_18
  obtain ⟨_, hK⟩ := toFinsuppInProof e
  refine ⟨0, ?_⟩
  intro R _ _ V x δ 𝔇 d idealAbsNorm_16 m φ κ n P C K A ev O Ξ η N hMonoConditionIdentity hJt hP hη powerSeriesCoeff_13
  classical
  obtain ⟨_, _, hAddSubmonoid_4, matrixInProof_954⟩ := hK R V x δ 𝔇 d idealAbsNorm_16
  have hjtImpl := matrixInProof_954 A ev O hJt
  have hx1 : ∀ i, x i ∈ V 1 := idealAbsNorm_16.grImpl.2.1
  have hsbImpl : ∀ b ∈ Ξ, ∃ s : ℂ, s ≠ 0 ∧ ∀ i, W.PowLePowRightOneLeTwoCondition η (s * ev b 1 (x i)) := by
    intro b hb
    obtain ⟨_, s, hs0, hs⟩ := (powerSeriesCoeff_13 b hb).2
    exact ⟨s, hs0, hs⟩
  choose! constantCoeffEqAdd hResidue_2 addSubmonoidInProof_20 using hsbImpl
  have hptImpl : ∀ b i, ev b (constantCoeffEqAdd b) (x i) = constantCoeffEqAdd b * ev b 1 (x i) := by
    intro b i; rw [hJt.hom b (constantCoeffEqAdd b) 1 (x i) (hx1 i), pow_one]
  have isIntegralInProof_186 : ∀ b ∈ Ξ, ∀ i, IsIntegral ℤ (ev b (constantCoeffEqAdd b) (x i)) := by
    intro b hb i; rw [hptImpl]; exact (addSubmonoidInProof_20 b hb i).1
  have hPullIdentity_2 : ∀ b ∈ Ξ, ∀ a, IsIntegral ℤ (ev b (constantCoeffEqAdd b) (φ a)) :=
    fun b hb a => isIntegralInProof_96 x (ev b (constantCoeffEqAdd b)) (isIntegralInProof_186 b hb) _ (hMonoConditionIdentity.pos.2.2 a)
  let S0 : Finset ℂ := (Ξ ×ˢ (Finset.univ : Finset (Fin (e + 1)))).image
      (fun p => ev p.1 (constantCoeffEqAdd p.1) (x p.2)) ∪
    (Ξ ×ˢ (Finset.univ : Finset (Fin m))).image (fun p => ev p.1 (constantCoeffEqAdd p.1) (φ p.2))
  have hS0 : ∀ z ∈ (S0 : Set ℂ), IsIntegral ℚ z := by
    intro z hz
    simp only [S0, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
      Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true] at hz
    rcases hz with ⟨⟨b, i⟩, hb, rfl⟩ | ⟨⟨b, a⟩, hb, rfl⟩
    · exact (isIntegralInProof_186 b hb i).tower_top
    · exact (hPullIdentity_2 b hb a).tower_top
  let L : IntermediateField ℚ ℂ := K ⊔ IntermediateField.adjoin ℚ (S0 : Set ℂ)
  haveI : FiniteDimensional ℚ K := hMonoConditionIdentity.pos.2.1
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (S0 : Set ℂ)) :=
    IntermediateField.finiteDimensional_adjoin hS0
  haveI : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_sup _ _
  haveI : NumberField L := @NumberField.mk _ _ inferInstance inferInstance
  have hKL : ∀ z ∈ K, z ∈ L := fun z hz => (le_sup_left : K ≤ L) hz
  have hAddSubmonoid_3 : ∀ z ∈ S0, z ∈ L := fun z hz =>
    (le_sup_right : IntermediateField.adjoin ℚ (S0 : Set ℂ) ≤ L)
      (IntermediateField.subset_adjoin ℚ _ (Finset.mem_coe.mpr hz))
  have hxL : ∀ b ∈ Ξ, ∀ i, ev b (constantCoeffEqAdd b) (x i) ∈ L := fun b hb i => hAddSubmonoid_3 _ (by
    simp only [S0, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true]
    exact Or.inl ⟨(b, i), hb, rfl⟩)
  have algebraMapCoordBlowupChartRing : ∀ b ∈ Ξ, ∀ a, ev b (constantCoeffEqAdd b) (φ a) ∈ L := fun b hb a => hAddSubmonoid_3 _ (by
    simp only [S0, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true]
    exact Or.inr ⟨(b, a), hb, rfl⟩)
  have hByIdentity_711 : ∀ b ∈ Ξ, ∀ k' r, subgroupInProof_3 x φ κ K k' r → ev b (constantCoeffEqAdd b) r ∈ L := by
    intro b hb k' r hr
    let M : AddSubmonoid R :=
      { carrier := {r | ev b (constantCoeffEqAdd b) r ∈ L}
        add_mem' := fun {u v} hu hvImpl => by
          simp only [Set.mem_setOf_eq, map_add] at *; exact add_mem hu hvImpl
        zero_mem' := by simp only [Set.mem_setOf_eq, map_zero]; exact zero_mem _ }
    refine (AddSubmonoid.closure_le (S := M)).mpr ?_ hr
    rintro _ ⟨c, hc, g, ⟨a, μ, _, rfl⟩, rfl⟩
    show ev b (constantCoeffEqAdd b) (c • (aeval x (monomial μ (1 : ℂ)) * φ a)) ∈ L
    rw [map_smul, map_mul, smul_eq_mul]
    refine mul_mem (hKL c hc) (mul_mem ?_ (algebraMapCoordBlowupChartRing b hb a))
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, MvPolynomial.aeval_monomial, map_one, one_mul,
      Finsupp.prod]
    exact prod_mem fun i _ => pow_mem (hxL b hb i) _
  set D : ℕ := Module.finrank ℚ L with hD
  set Δ : ℝ := Real.log |(NumberField.discr L : ℝ)| with hΔ
  refine ⟨C + |C| + 2 * Real.log (N + 1) + c₀ * Δ / D + (c₀ + 1) * Real.log (D + m + 2) + 1 +
      ((c₀ + 1) * (e + 1) + 1) * Real.log ((c₀ + 1) * (e + 1) + 1), ?_⟩
  intro k j q ρ Λ E hq hVLeK hΛ hE
  let G := {p : Fin m × (Fin (e + 1) → Fin (k + 1)) // ∑ i, ((p.2 i : ℕ)) + κ p.1 = k}
  let inrLeValuation : G → R := fun p => (∏ i, x i ^ ((p.1.2 i : ℕ))) * φ p.1.1
  have hgvImpl : ∀ p, inrLeValuation p ∈ rangeEqTop x φ κ k := by
    intro p
    refine ⟨p.1.1, Finsupp.equivFunOnFinite.symm (fun i => (p.1.2 i : ℕ)), ?_, ?_⟩
    · rw [Finsupp.degree_eq_sum]; simpa using p.2
    · simp only [inrLeValuation, MvPolynomial.aeval_monomial, map_one, one_mul]
      rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
      simp
  have hPowIdentity_65 : ∀ g ∈ rangeEqTop x φ κ k, ∃ p, inrLeValuation p = g := by
    rintro _ ⟨a, μ, hμ, rfl⟩
    have hle : ∀ i, μ i < k + 1 := fun i =>
      Nat.lt_succ_of_le ((Finsupp.le_degree i μ).trans (by omega))
    refine ⟨⟨(a, fun i => ⟨μ i, hle i⟩), ?_⟩, ?_⟩
    · simp only; rw [← Finsupp.degree_eq_sum]; exact hμ
    · simp only [inrLeValuation, MvPolynomial.aeval_monomial, map_one, one_mul]
      rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  have hAddSubgroupDistinct : Fintype.card G ≤ m * (k + 1) ^ (e + 1) := by
    calc Fintype.card G ≤ Fintype.card (Fin m × (Fin (e + 1) → Fin (k + 1))) :=
          Fintype.card_subtype_le _
      _ = m * (k + 1) ^ (e + 1) := by simp [Fintype.card_prod, Fintype.card_fun]
  set realInProof_41 := Fintype.card G with cardInProof_154
  let hDLeG := Fintype.equivFin G
  let subInProof_6 : Fin realInProof_41 → R := fun jjImpl => inrLeValuation (hDLeG.symm jjImpl)
  let π : (Fin realInProof_41 → ℂ) →ₗ[ℂ] R := Fintype.linearCombination ℂ subInProof_6
  have hπ : ∀ c, π c = ∑ jjImpl, c jjImpl • subInProof_6 jjImpl := fun c => Fintype.linearCombination_apply ℂ subInProof_6 c
  have hgen : ∀ jjImpl, MatrixSymCondition V x δ 𝔇 d n P (C + k * P) k (subInProof_6 jjImpl) := fun jjImpl =>
    ((hMonoConditionIdentity.gen k).2 _ (hgvImpl _)).1
  have hToNatIdentity : ∀ jjImpl (l : List (Fin (e + 1))), subgroupInProof_3 x φ κ K (k + l.length * d) (rangeFilter x δ 𝔇 l (subInProof_6 jjImpl)) :=
    fun jjImpl l => ((hMonoConditionIdentity.gen k).2 _ (hgvImpl _)).2 l
  have hMonoIdentity_18 : ∀ c, π c ∈ V k := fun c => by
    rw [hπ]; exact Submodule.sum_mem _ fun jjImpl _ => Submodule.smul_mem _ _ (hgen jjImpl).1
  have hLinearMapEqBy : ∀ r ∈ V k, r ∈ LinearMap.range π := by
    intro r hr
    refine (Submodule.span_le.mpr ?_) (hVLeK hr)
    rintro r' ⟨addSubmonoidInProof_23, hHsplit_4⟩
    have hG := (hMonoConditionIdentity.gen k).1 r' addSubmonoidInProof_23 hHsplit_4
    refine (AddSubmonoid.closure_le (S := (LinearMap.range π).toAddSubmonoid)).mpr ?_ hG
    rintro _ ⟨c, -, g, hg, rfl⟩
    obtain ⟨p, rfl⟩ := hPowIdentity_65 g hg
    refine ⟨Pi.single (hDLeG p) c, ?_⟩
    rw [hπ]
    simp [subInProof_6, Pi.single_apply, ite_smul]
  have hopImpl : ∀ (l : List (Fin (e + 1))) (c : Fin realInProof_41 → ℂ),
      optionEquivLeftEqAeval_3 x δ 𝔇 n l (π c) = ∑ jjImpl, c jjImpl • optionEquivLeftEqAeval_3 x δ 𝔇 n l (subInProof_6 jjImpl) := by
    intro l c
    simp only [optionEquivLeftEqAeval_3]
    rw [hπ, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun jjImpl _ => ?_
    rw [map_smul, smul_comm]

  let submoduleInProof_3 := Ξ × (Σ i : Fin j, Fin i → Fin (e + 1))
  let lw : submoduleInProof_3 → List (Fin (e + 1)) := fun w => List.ofFn w.2.2
  let matrixInProof_20 : submoduleInProof_3 → Fin realInProof_41 → ℂ := fun w jjImpl => ev w.1.1 (constantCoeffEqAdd w.1.1) (optionEquivLeftEqAeval_3 x δ 𝔇 n (lw w) (subInProof_6 jjImpl))
  have hlinImpl : ∀ w (c : Fin realInProof_41 → ℂ), ∑ jjImpl, matrixInProof_20 w jjImpl * c jjImpl =
      ev w.1.1 (constantCoeffEqAdd w.1.1) (optionEquivLeftEqAeval_3 x δ 𝔇 n (lw w) (π c)) := by
    intro w c; rw [hopImpl, map_sum]
    refine Finset.sum_congr rfl fun jjImpl _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have valuationInProof_86 : ∀ w, (lw w).length < j := fun w => by simp [lw]
  have hvan : ∀ b ∈ Ξ, ∀ r ∈ V k, r ∈ O b j → ∀ l : List (Fin (e + 1)), l.length < j →
      ev b (constantCoeffEqAdd b) (optionEquivLeftEqAeval_3 x δ 𝔇 n l r) = 0 := by
    intro b hb r hr hO l hl
    have h1 := (hjtImpl b k (j - l.length) r hr).1 l (by rwa [Nat.sub_add_cancel hl.le])
    have h2 : ev b 1 (rangeFilter x δ 𝔇 l r) = 0 :=
      ((hJt.ord b).2 (j - l.length - 1) (rangeFilter x δ 𝔇 l r) (by rwa [Nat.sub_add_cancel (by omega)])).2
    simp only [optionEquivLeftEqAeval_3, map_smul, smul_eq_mul]
    rw [hJt.hom b (constantCoeffEqAdd b) _ _ (hAddSubmonoid_4 k l r hr), h2, mul_zero, mul_zero]
  have hT : ∀ c, (Λ ∘ₗ π) c = 0 → ∀ w, ∑ jjImpl, matrixInProof_20 w jjImpl * c jjImpl = 0 := by
    intro c hc w
    rw [hlinImpl]
    exact hvan w.1.1 w.1.2 _ (hMonoIdentity_18 c) (hΛ _ (hMonoIdentity_18 c) hc _ w.1.2) _ (valuationInProof_86 w)
  obtain ⟨m', selImpl, hm', hInrIdentity⟩ := matrixEqZero_176 matrixInProof_20 ρ (Λ ∘ₗ π) hT
  have hAlgebraMapIdentity_8 : ∀ w jjImpl, matrixInProof_20 w jjImpl ∈ L := by
    intro w jjImpl
    simp only [matrixInProof_20, optionEquivLeftEqAeval_3, map_smul, smul_eq_mul]
    refine mul_mem ?_ (hByIdentity_711 w.1.1 w.1.2 _ _ (hToNatIdentity jjImpl _))
    exact div_mem (pow_mem (natCast_mem L n) _) (natCast_mem L (maxFactorial (lw w)))
  have hBi : ∀ w jjImpl, IsIntegral ℤ (matrixInProof_20 w jjImpl) := fun w jjImpl =>
    isIntegralInProof_96 x (ev w.1.1 (constantCoeffEqAdd w.1.1)) (isIntegralInProof_186 w.1.1 w.1.2) _ ((hgen jjImpl).2 (lw w)).1
  set H : ℝ := |C| + (k + j) * P + (k + j * d) * η with hPInProof_3
  have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hH0 : 0 ≤ H := add_nonneg (add_nonneg (abs_nonneg C) (mul_nonneg (by positivity) hP))
    (mul_nonneg (by positivity) hη)
  have hBMemSubmoduleDep : ∀ (τ : ℂ ≃+* ℂ) w jjImpl, ‖τ (matrixInProof_20 w jjImpl)‖ ≤ Real.exp H := by
    intro τ w jjImpl
    have hAr := ((hgen jjImpl).2 (lw w)).2 τ (τ.toRingHom.comp (ev w.1.1 (constantCoeffEqAdd w.1.1)).toRingHom)
      (fun c => by simp)
    have hxb : ‖(τ.toRingHom.comp (ev w.1.1 (constantCoeffEqAdd w.1.1)).toRingHom) ∘ x‖ ≤ Real.exp η := by
      refine (pi_norm_le_iff_of_nonneg (Real.exp_pos η).le).mpr fun i => ?_
      simp only [Function.comp_apply, RingHom.coe_comp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
      rw [hptImpl]; exact (addSubmonoidInProof_20 _ w.1.2 i).2 τ
    have hl : ((lw w).length : ℝ) ≤ j := by exact_mod_cast (valuationInProof_86 w).le
    calc ‖τ (matrixInProof_20 w jjImpl)‖ ≤ Real.exp (C + k * P + (lw w).length * P) *
          ‖(τ.toRingHom.comp (ev w.1.1 (constantCoeffEqAdd w.1.1)).toRingHom) ∘ x‖ ^ (k + (lw w).length * d) := hAr
      _ ≤ Real.exp (C + k * P + (lw w).length * P) * Real.exp η ^ (k + (lw w).length * d) := by
          gcongr
      _ = Real.exp (C + k * P + (lw w).length * P + (k + (lw w).length * d) * η) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
      _ ≤ Real.exp H := Real.exp_le_exp.mpr (by
          have := le_abs_self C
          nlinarith [mul_le_mul_of_nonneg_right hl hP,
            mul_nonneg (mul_nonneg (sub_nonneg.mpr hl) hd0Impl) hη])
  let matrixInProof_19 : Matrix (Fin m') (Fin realInProof_41) L := fun i jjImpl => ⟨matrixInProof_20 (selImpl i) jjImpl, hAlgebraMapIdentity_8 _ _⟩
  have hint' : ∀ w jjImpl, IsIntegral ℤ (⟨matrixInProof_20 w jjImpl, hAlgebraMapIdentity_8 w jjImpl⟩ : L) := fun w jjImpl =>
    (isIntegral_algHom_iff ((L.val : L →+* ℂ).toIntAlgHom) Subtype.val_injective).mp (hBi w jjImpl)
  have hrows : ∀ i, Height.logHeight (matrixInProof_19 i) ≤ H * Module.finrank ℚ L := by
    intro i
    refine heightLeFinrank_12 L (matrixInProof_19 i) H hH0 (fun jjImpl => hint' _ _) fun ψ jjImpl => ?_
    obtain ⟨τ, hτ⟩ := existsToRatAlgHomIntermediateField L ψ
    rw [← hτ]; exact hBMemSubmoduleDep τ _ _
  have hdim := hS L m' realInProof_41 q matrixInProof_19 H hrows hH0 hq
  obtain ⟨elimInProof_4, hXs, hdim'⟩ : ∃ elimInProof_4 : Set (Fin realInProof_41 → L), (∀ y ∈ elimInProof_4, Matrix.mulVec matrixInProof_19 y = 0 ∧ ∀ jjImpl,
      IsIntegral ℤ (y jjImpl) ∧ NumberField.house (y jjImpl) ≤ ((D : ℝ) + realInProof_41 + 2) ^ c₀ * Real.exp (c₀ * Δ / D + H / q)) ∧
      realInProof_41 ≤ (q + 1) * m' + Module.finrank L (Submodule.span L elimInProof_4) := ⟨_, fun y hy => hy, hdim⟩

  have hwit : ∀ t, ∃ y ∈ elimInProof_4, π (fun jjImpl => ((y jjImpl : L) : ℂ)) ∉ E t := by
    intro t
    by_contra hcon
    push_neg at hcon
    obtain ⟨f, hfVImpl, hfE⟩ := hE t
    have hU : Submodule.span ℂ ((fun v g => ((v g : L) : ℂ)) '' elimInProof_4) ≤ (E t).comap π := by
      rw [Submodule.span_le]; rintro _ ⟨y, hy, rfl⟩; exact hcon y hy
    refine comapBound_10 π _ (E t) ((q + 1) * ρ) f (fun i => hLinearMapEqBy _ (hfVImpl i)) hfE ?_ hU
    have h1 := finrankBound_111 L elimInProof_4
    have h2 : (q + 1) * m' ≤ (q + 1) * ρ := Nat.mul_le_mul_left _ hm'
    rw [Fintype.card_fin]
    exact hdim'.trans (add_le_add h2 h1)
  choose isSymmOneUnivIdentity hytImpl addSubmonoidInProof_22 using hwit
  obtain ⟨a, ha, hFE⟩ := sumNotMem_2 N E (fun t => π (fun jjImpl => ((isSymmOneUnivIdentity t jjImpl : L) : ℂ))) addSubmonoidInProof_22
  let cF : Fin realInProof_41 → L := ∑ s, (a s : L) • isSymmOneUnivIdentity s
  have hcF : ∀ jjImpl, ((cF jjImpl : L) : ℂ) = ∑ s, (a s : ℂ) * ((isSymmOneUnivIdentity s jjImpl : L) : ℂ) := by
    intro jjImpl; simp [cF, Finset.sum_apply]
  let F := π (fun jjImpl => ((cF jjImpl : L) : ℂ))
  have hLogBound_57 : F = ∑ s, (a s : ℂ) • π (fun jjImpl => ((isSymmOneUnivIdentity s jjImpl : L) : ℂ)) := by
    simp only [F, ← map_smul, ← map_sum]
    congr 1; funext jjImpl; rw [hcF]; simp [Finset.sum_apply]
  set CoeffWeightedHomogeneousComponent : ℝ := ((D : ℝ) + realInProof_41 + 2) ^ c₀ * Real.exp (c₀ * Δ / D + H / q) with boundedDegree_138
  have hAddSubmonoid : 0 ≤ CoeffWeightedHomogeneousComponent := by positivity
  have hIsIntegralEqBy_26 : ∀ jjImpl, IsIntegral ℤ ((cF jjImpl : L) : ℂ) := by
    intro jjImpl; rw [hcF]
    refine IsIntegral.sum _ fun s _ => IsIntegral.mul ?_ ?_
    · simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := ((a s : ℕ) : ℤ)))
    · exact (isIntegral_algHom_iff ((L.val : L →+* ℂ).toIntAlgHom) Subtype.val_injective).mpr
        ((hXs _ (hytImpl s)).2 jjImpl).1
  have hNormEqBy_49 : ∀ τ : ℂ ≃+* ℂ, ∀ jjImpl, ‖τ ((cF jjImpl : L) : ℂ)‖ ≤ ((N : ℝ) + 1) ^ 2 * CoeffWeightedHomogeneousComponent := by
    intro τ jjImpl
    rw [hcF, map_sum]
    have hs : ∀ s, ‖τ ((a s : ℂ) * ((isSymmOneUnivIdentity s jjImpl : L) : ℂ))‖ ≤ N * CoeffWeightedHomogeneousComponent := by
      intro s
      rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
      have h1 : ‖τ ((isSymmOneUnivIdentity s jjImpl : L) : ℂ)‖ ≤ CoeffWeightedHomogeneousComponent :=
        (NumberField.norm_embedding_le_house (isSymmOneUnivIdentity s jjImpl) (τ.toRingHom.comp (L.val : L →+* ℂ))).trans
          ((hXs _ (hytImpl s)).2 jjImpl).2
      have h2 : (a s : ℝ) ≤ N := by exact_mod_cast ha s
      exact mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
    calc ‖∑ s, τ ((a s : ℂ) * ((isSymmOneUnivIdentity s jjImpl : L) : ℂ))‖ ≤ ∑ s, ‖τ ((a s : ℂ) * ((isSymmOneUnivIdentity s jjImpl : L) : ℂ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _s : Fin N, (N : ℝ) * CoeffWeightedHomogeneousComponent := Finset.sum_le_sum fun s _ => hs s
      _ = (N : ℝ) * (N * CoeffWeightedHomogeneousComponent) := by simp
      _ ≤ ((N : ℝ) + 1) ^ 2 * CoeffWeightedHomogeneousComponent := by
          have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
          nlinarith [mul_nonneg hN hAddSubmonoid, mul_nonneg (mul_nonneg hN hN) hAddSubmonoid]
  have hLogEqMulNonneg_12 : Matrix.mulVec matrixInProof_19 cF = 0 := by
    show matrixInProof_19.mulVecLin cF = 0
    simp only [cF, map_sum, map_smul]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [Matrix.mulVecLin_apply, (hXs _ (hytImpl s)).1, smul_zero]
  have hF' : ∀ l, optionEquivLeftEqAeval_3 x δ 𝔇 n l F = ∑ jjImpl, ((cF jjImpl : L) : ℂ) • optionEquivLeftEqAeval_3 x δ 𝔇 n l (subInProof_6 jjImpl) := fun l => hopImpl l _
  refine ⟨F, ⟨hMonoIdentity_18 _, fun l => ⟨?_, ?_⟩⟩, ?_, ?_⟩
  · rw [hF' l]
    refine Finset.sum_induction _ (fun r => (padicAlgCl_2 x subringInProof_16).IsIntegralElem r)
      (fun _ _ h1 h2 => RingHom.IsIntegralElem.add _ h1 h2)
      (by simpa using (padicAlgCl_2 x subringInProof_16).isIntegralElem_map (x := 0)) fun jjImpl _ => ?_
    have hc : ((cF jjImpl : L) : ℂ) ∈ subringInProof_16 := hIsIntegralEqBy_26 jjImpl
    have : ((cF jjImpl : L) : ℂ) • optionEquivLeftEqAeval_3 x δ 𝔇 n l (subInProof_6 jjImpl) =
        padicAlgCl_2 x subringInProof_16 (MvPolynomial.C ⟨_, hc⟩) * optionEquivLeftEqAeval_3 x δ 𝔇 n l (subInProof_6 jjImpl) := by
      rw [Algebra.smul_def]; simp [padicAlgCl_2]; rfl
    rw [this]
    exact RingHom.IsIntegralElem.mul _ ((padicAlgCl_2 x subringInProof_16).isIntegralElem_map) ((hgen jjImpl).2 l).1
  · intro τ χ hχ
    rw [hF' l, map_sum]
    have htermImpl : ∀ jjImpl, ‖χ (((cF jjImpl : L) : ℂ) • optionEquivLeftEqAeval_3 x δ 𝔇 n l (subInProof_6 jjImpl))‖ ≤
        (((N : ℝ) + 1) ^ 2 * CoeffWeightedHomogeneousComponent) * (Real.exp (C + k * P + l.length * P) * ‖χ ∘ x‖ ^ (k + l.length * d)) := by
      intro jjImpl
      rw [Algebra.smul_def, map_mul, hχ, norm_mul]
      exact mul_le_mul (hNormEqBy_49 τ jjImpl) (((hgen jjImpl).2 l).2 τ χ hχ) (norm_nonneg _) (by positivity)
    have hRealEqTrue := expBound_211 c₀ e m D N realInProof_41 k j q d C P η Δ hP hη hq hAddSubgroupDistinct
    calc ‖∑ jjImpl, χ (((cF jjImpl : L) : ℂ) • optionEquivLeftEqAeval_3 x δ 𝔇 n l (subInProof_6 jjImpl))‖
        ≤ ∑ jjImpl, ‖χ (((cF jjImpl : L) : ℂ) • optionEquivLeftEqAeval_3 x δ 𝔇 n l (subInProof_6 jjImpl))‖ := norm_sum_le _ _
      _ ≤ ∑ addSubmonoidInProof_21 : Fin realInProof_41, (((N : ℝ) + 1) ^ 2 * CoeffWeightedHomogeneousComponent) *
            (Real.exp (C + k * P + l.length * P) * ‖χ ∘ x‖ ^ (k + l.length * d)) :=
          Finset.sum_le_sum fun jjImpl _ => htermImpl jjImpl
      _ = ((realInProof_41 : ℝ) * ((N : ℝ) + 1) ^ 2 * CoeffWeightedHomogeneousComponent * Real.exp (C + k * P)) *
            (Real.exp (l.length * P) * ‖χ ∘ x‖ ^ (k + l.length * d)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.exp_add]; ring
      _ ≤ _ * (Real.exp (l.length * P) * ‖χ ∘ x‖ ^ (k + l.length * d)) :=
          mul_le_mul_of_nonneg_right hRealEqTrue (by positivity)
      _ = _ := by rw [← mul_assoc, ← Real.exp_add]
  · intro b hb
    apply (hjtImpl b k j F (hMonoIdentity_18 _)).2 (powerSeriesCoeff_13 b hb).1
    intro l hl
    let w : submoduleInProof_3 := (⟨b, hb⟩, ⟨⟨l.length, hl⟩, l.get⟩)
    have hw : lw w = l := List.ofFn_get l
    have h0 : ∑ jjImpl, matrixInProof_20 w jjImpl * ((cF jjImpl : L) : ℂ) = 0 := by
      apply hInrIdentity _ _ w
      intro i
      have := congrArg (fun z : L => (z : ℂ)) (congrFun hLogEqMulNonneg_12 i)
      simpa [Matrix.mulVec, dotProduct, matrixInProof_19] using this
    rw [hlinImpl, hw] at h0
    simp only [optionEquivLeftEqAeval_3, map_smul, smul_eq_mul] at h0
    rw [hJt.hom b (constantCoeffEqAdd b) _ _ (hAddSubmonoid_4 k l F (hMonoIdentity_18 _))] at h0
    have hfaImpl : maxFactorial l ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => Nat.factorial_ne_zero _
    have hscImpl : ((n : ℂ) ^ (2 * l.length) / (maxFactorial l : ℂ)) ≠ 0 :=
      div_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hMonoConditionIdentity.pos.1.ne')) (Nat.cast_ne_zero.mpr hfaImpl)
    have hspImpl : constantCoeffEqAdd b ^ (k + l.length * d) ≠ 0 := pow_ne_zero _ (hResidue_2 b hb)
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h hscImpl
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hspImpl
    exact h
  · intro t; rw [hLogBound_57]; exact hFE t

end PureShimura.AuxiliaryModularForms
