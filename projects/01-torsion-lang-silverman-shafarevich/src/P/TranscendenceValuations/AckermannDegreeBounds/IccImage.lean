import P.TranscendenceValuations.AckermannDegreeBounds.UncurryTotalDegree
set_option autoImplicit false

namespace SmallPointsDescent.LogHeightEvalGeTrdegLeOfSurjectiveTheory
open MvPolynomial ValuationHeightToolkit FunctionFieldHeights UniformBoundedness EffectiveElimination Height
noncomputable section
attribute [local irreducible] EffectiveElimination.iteratedTower

theorem algebraMapIdentity_353 (K : IntermediateField ℚ AlgebraicClosureCarrier) (a : ℚ) : ((algebraMap ℚ K a : K) : AlgebraicClosureCarrier) = (a : AlgebraicClosureCarrier) :=
  (IsScalarTower.algebraMap_apply ℚ K AlgebraicClosureCarrier a).symm.trans (eq_ratCast _ a)

theorem affineHeightEqLogHeight_4 {ι : Type} [Fintype ι] (q : ι → ℚ) : affineHeightImpl (fun i => (q i : AlgebraicClosureCarrier)) = logHeight q := by
  let K := modularFormCard.gen (fun i => (q i : AlgebraicClosureCarrier))
  have h1 := affineHeightEqLogHeight_2 K (fun i => algebraMap ℚ K.F (q i))
  have h2 := logHeightEqFinrank_5 (K := ℚ) (L := K.F) q
  have e : (fun i => ((algebraMap ℚ K.F (q i) : K.F) : AlgebraicClosureCarrier)) = fun i => (q i : AlgebraicClosureCarrier) :=
    funext fun i => algebraMapIdentity_353 K.F (q i)
  rw [e] at h1
  rw [h1, h2]
  have hd : (Module.finrank ℚ K.F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  field_simp

def iccImage_3 (u : ℕ) : Finset ℚ :=
  (Finset.Icc (1 : ℕ) (3 ^ u) ×ˢ Finset.Icc (-((3 ^ u : ℕ) : ℤ)) ((3 ^ u : ℕ) : ℤ)).image fun p => (p.2 : ℚ) / p.1

theorem rMemIccImage (u : ℕ) (r : ℚ) (h : logHeight₁ r ≤ u) : r ∈ iccImage_3 u := by
  have hH : mulHeight₁ r ≤ (3 : ℝ) ^ u := by
    have e : mulHeight₁ r = Real.exp (logHeight₁ r) := by
      rw [logHeight₁_eq_log_mulHeight₁, Real.exp_log (mulHeight₁_pos r)]
    rw [e]
    calc Real.exp (logHeight₁ r) ≤ Real.exp u := Real.exp_le_exp.mpr h
      _ = Real.exp 1 ^ u := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ 3 ^ u := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) u
  rw [Rat.mulHeight₁_eq_max] at hH
  have h1 : (r.num.natAbs : ℝ) ≤ 3 ^ u := le_trans (by exact_mod_cast le_max_left r.num.natAbs r.den) hH
  have h2 : (r.den : ℝ) ≤ 3 ^ u := le_trans (by exact_mod_cast le_max_right r.num.natAbs r.den) hH
  have h1Impl : r.num.natAbs ≤ 3 ^ u := by exact_mod_cast h1
  have h2' : r.den ≤ 3 ^ u := by exact_mod_cast h2
  have h3 : |r.num| ≤ ((3 ^ u : ℕ) : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast h1Impl
  exact Finset.mem_image.mpr ⟨(r.den, r.num), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt r.pos, h2'⟩,
    Finset.mem_Icc.mpr ⟨(abs_le.mp h3).1, (abs_le.mp h3).2⟩⟩, Rat.num_div_den r⟩

theorem cardLeFinrank_17 (u : ℕ) : (iccImage_3 u).card ≤ 4 ^ (2 * u + 1) := by
  unfold iccImage_3
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Nat.card_Icc, Int.card_Icc]
  have h3 : 3 ^ u ≤ 4 ^ u := Nat.pow_le_pow_left (by norm_num) u
  have h1 : 1 ≤ 3 ^ u := Nat.one_le_pow _ _ (by norm_num)
  generalize 3 ^ u = B at h3 h1 ⊢
  have e : ((B : ℤ) + 1 - -(B : ℤ)).toNat = 2 * B + 1 := by omega
  rw [e, Nat.add_sub_cancel]
  calc B * (2 * B + 1) ≤ 4 ^ u * (4 * 4 ^ u) := Nat.mul_le_mul h3 (by linarith)
    _ = 4 ^ (2 * u + 1) := by ring

theorem isHomogeneousEqZero_2 {M κ δ : ℕ} (D : IsSymmSubCondition M κ δ) (s : SubmoduleSubringCarrier M) :
    ∃ l : subringInProof_4 M AlgebraicClosureCarrier, l.IsHomogeneous 1 ∧ l ∉ D.I ∧ ∀ c : AlgebraicClosureCarrier, eval (c • s) l = 0 := by
  by_contra hno
  have key : ∀ l : subringInProof_4 M AlgebraicClosureCarrier, l.IsHomogeneous 1 → (∀ c : AlgebraicClosureCarrier, eval (c • s) l = 0) → l ∈ D.I :=
    fun l hl hvImpl => by_contra fun hn => hno ⟨l, hl, hn, hvImpl⟩
  obtain ⟨i0, a, ha⟩ : ∃ (i0 : Fin (M + 1)) (a : Fin (M + 1) → AlgebraicClosureCarrier), ∀ j (c : AlgebraicClosureCarrier),
      eval (c • s) (X j - MvPolynomial.C (a j) * X i0 : subringInProof_4 M AlgebraicClosureCarrier) = 0 := by
    by_cases hs : s = 0
    · exact ⟨0, 0, fun j c => by simp [hs]⟩
    · obtain ⟨i0, hi0Impl⟩ := Function.ne_iff.mp hs
      have hMvPolynomialIdentity_9 : s i0 ≠ 0 := hi0Impl
      refine ⟨i0, fun j => s j / s i0, fun j c => ?_⟩
      have e : s j / s i0 * (c * s i0) = c * s j := by
        rw [mul_comm c (s i0), ← mul_assoc, div_mul_cancel₀ _ hMvPolynomialIdentity_9, mul_comm]
      simp only [map_sub, map_mul, eval_X, eval_C, Pi.smul_apply, smul_eq_mul]
      rw [e, sub_self]
  have hh : ∀ j, (X j - MvPolynomial.C (a j) * X i0 : subringInProof_4 M AlgebraicClosureCarrier).IsHomogeneous 1 := fun j => by
    rw [← mem_homogeneousSubmodule, C_mul']
    exact Submodule.sub_mem _ ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X (R := AlgebraicClosureCarrier) (i := j)))
      (Submodule.smul_mem _ _ ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X (R := AlgebraicClosureCarrier) (i := i0))))
  have hI : ∀ j, (X j - MvPolynomial.C (a j) * X i0 : subringInProof_4 M AlgebraicClosureCarrier) ∈ D.I := fun j => key _ (hh j) (ha j)
  let mk := Ideal.Quotient.mkₐ AlgebraicClosureCarrier D.I
  have hx : ∀ j, mk (X j) = a j • mk (X i0) := fun j => by
    have h0 : mk (X j - MvPolynomial.C (a j) * X i0) = 0 := by
      rw [Ideal.Quotient.mkₐ_eq_mk]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (hI j)
    have hc : mk (MvPolynomial.C (a j)) = algebraMap AlgebraicClosureCarrier _ (a j) := mk.commutes (a j)
    rw [map_sub, map_mul, hc, ← Algebra.smul_def, sub_eq_zero] at h0
    exact h0
  let φ : Polynomial AlgebraicClosureCarrier →ₐ[AlgebraicClosureCarrier] (subringInProof_4 M AlgebraicClosureCarrier ⧸ D.I) := Polynomial.aeval (mk (X i0))
  let ψ : subringInProof_4 M AlgebraicClosureCarrier →ₐ[AlgebraicClosureCarrier] Polynomial AlgebraicClosureCarrier := aeval fun j => Polynomial.C (a j) * Polynomial.X
  have hc : φ.comp ψ = mk := by
    apply MvPolynomial.algHom_ext; intro j
    simp only [AlgHom.comp_apply, ψ, φ, aeval_X, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    rw [hx j, Algebra.smul_def]
  have hs : Function.Surjective φ := fun z => by
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mkₐ_surjective AlgebraicClosureCarrier D.I z
    exact ⟨ψ P, by rw [← AlgHom.comp_apply, hc]⟩
  have h1 := trdeg_le_of_surjective φ hs
  rw [Polynomial.trdeg_of_isDomain, D.dim] at h1
  have h2 : κ + 1 ≤ 1 := by exact_mod_cast h1
  have := D.pos
  omega

theorem piFinsetIccImage {M κ δ : ℕ} (D : IsSymmSubCondition M κ δ) (k G : ℕ) (ok : D.SubringLamCondition k G) (u : ℕ) (hu : EffectiveElimination.T 6 (k + u) ≤ G)
    (hl : D.SubmoduleCondition 1 u) : False := by
  classical
  let S : Finset (SubmoduleSubringCarrier M) := (Fintype.piFinset fun _ : Fin (M + 1) => iccImage_3 u).image fun r j => (r j : AlgebraicClosureCarrier)
  choose l hl1Impl hl2Impl realInProof_36 using isHomogeneousEqZero_2 D
  have hH : (∏ s ∈ S, l s).IsHomogeneous S.card := by
    rw [Finset.card_eq_sum_ones]; exact IsHomogeneous.prod S l _ fun s _ => hl1Impl s
  have hHIPos : (∏ s ∈ S, l s) ∉ D.I := fun h => by
    obtain ⟨s, _, hs⟩ := (Ideal.IsPrime.prod_mem_iff (hp := D.prime)).mp h
    exact hl2Impl s hs
  have hk : M + 1 ≤ k := by have := ok.le; have := D.two; omega
  have hR : k + u ≤ EffectiveElimination.T 0 (k + u) := EffectiveElimination.xBound_2 0 (k + u)
  have hT : 4 ^ ((2 * u + 1) * (M + 1)) ≤ EffectiveElimination.T 6 (k + u) := by
    refine EffectiveElimination.cMFieldProperties 4 0 ?_
    refine EffectiveElimination.Le.pow EffectiveElimination.Le.ackBound ?_
    refine EffectiveElimination.Le.lamInProof_2 (b := (4 * EffectiveElimination.T 0 (k + u)) * EffectiveElimination.T 0 (k + u)) ?_
      ((EffectiveElimination.Le.mul EffectiveElimination.Le.ackBound (EffectiveElimination.Le.subInProof_2 le_rfl)).mul (EffectiveElimination.Le.mono (k := 1) (EffectiveElimination.Le.subInProof_2 (j := 0) le_rfl) (by norm_num)))
    exact Nat.mul_le_mul (by omega) (by omega)
  have hcard : S.card ≤ G := by
    calc S.card ≤ (iccImage_3 u).card ^ (M + 1) := by
          refine Finset.card_image_le.trans ?_
          rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ (4 ^ (2 * u + 1)) ^ (M + 1) := Nat.pow_le_pow_left (cardLeFinrank_17 u) _
      _ = 4 ^ ((2 * u + 1) * (M + 1)) := (pow_mul _ _ _).symm
      _ ≤ EffectiveElimination.T 6 (k + u) := hT
      _ ≤ G := hu
  obtain ⟨x, hxP, hx⟩ := ok.dense _ ⟨hHIPos, S.card, hcard, hH⟩
  apply hx
  choose q hq using hxP.2.2.1
  have hxq : x = fun j => (q j : AlgebraicClosureCarrier) := funext hq
  have hq0Impl : q ≠ 0 := fun h => hxP.1 (by rw [hxq, h]; funext j; simp)
  obtain ⟨i0, hi0Impl⟩ := Function.ne_iff.mp hq0Impl
  have hMvPolynomialIdentity_9 : q i0 ≠ 0 := hi0Impl
  set r : Fin (M + 1) → ℚ := (q i0)⁻¹ • q with maxInProof_116
  have hr0 : r i0 = 1 := by simp [maxInProof_116, hMvPolynomialIdentity_9]
  have hgr : logHeight r ≤ u := by
    rw [maxInProof_116, logHeight_smul_eq_logHeight q (inv_ne_zero hMvPolynomialIdentity_9), ← affineHeightEqLogHeight_4, ← hxq]
    simpa [Matrix.one_mulVec] using hl x (D.normLeSingle (le_trans (le_trans (by norm_num) (EffectiveElimination.containsSpecialLinear _ _)) hu) hxP)
  have hrR : ∀ j, r j ∈ iccImage_3 u := fun j => rMemIccImage u (r j) (by
    rw [logHeight₁_eq_logHeight]
    have e : ![r j, 1] = r ∘ ![j, i0] := by funext i; fin_cases i <;> simp [hr0]
    rw [e]; exact (logHeight_comp_le _ _).trans hgr)
  have hsS : (fun j => (r j : AlgebraicClosureCarrier)) ∈ S := Finset.mem_image.mpr ⟨r, Fintype.mem_piFinset.mpr hrR, rfl⟩
  have hc : (q i0 : AlgebraicClosureCarrier) ≠ 0 := by exact_mod_cast hMvPolynomialIdentity_9
  have hxs : x = (q i0 : AlgebraicClosureCarrier) • fun j => (r j : AlgebraicClosureCarrier) := by
    rw [hxq]; funext j; simp [maxInProof_116, hc]
  rw [map_prod]
  exact Finset.prod_eq_zero hsS (by rw [hxs]; exact realInProof_36 _ _)

theorem algebraMapEqP_2 {σ : Type} (K : IntermediateField ℚ AlgebraicClosureCarrier) (P : MvPolynomial σ AlgebraicClosureCarrier) (h : ∀ d, P.coeff d ∈ K) :
    ∃ P' : MvPolynomial σ K, map (algebraMap K AlgebraicClosureCarrier) P' = P := by
  classical
  refine ⟨∑ d ∈ P.support, monomial d ⟨P.coeff d, h d⟩, ?_⟩
  rw [map_sum]
  conv_rhs => rw [P.as_sum]
  exact Finset.sum_congr rfl fun d _ => by rw [map_monomial]; rfl

theorem isHomogeneousInProof_75 {σ : Type} (K : IntermediateField ℚ AlgebraicClosureCarrier) {P : MvPolynomial σ K} {n : ℕ}
    (h : (map (algebraMap K AlgebraicClosureCarrier) P).IsHomogeneous n) : P.IsHomogeneous n := fun d hd =>
  h (by rwa [coeff_map, map_ne_zero_iff _ (algebraMap K AlgebraicClosureCarrier).injective])

theorem aevalEqEval_77 {σ : Type} (K : IntermediateField ℚ AlgebraicClosureCarrier) (P : MvPolynomial σ K) (y : σ → K) :
    aeval (fun i => (y i : AlgebraicClosureCarrier)) (map (algebraMap K AlgebraicClosureCarrier) P) = ((eval y P : K) : AlgebraicClosureCarrier) := by
  apply MvPolynomial.induction_on P
  · intro a; rw [map_C, aeval_C, eval_C]; rfl
  · intro p q hp hq; simp only [map_add, hp, hq] <;> rfl
  · intro p i hp; simp only [map_mul, map_X, aeval_X, eval_X, hp] <;> rfl

theorem mapsRingHomLe {M κ δ : ℕ} (D : IsSymmSubCondition M κ δ) {z : SubmoduleSubringCarrier M} (h : D.I ≤ colLeSpan AlgebraicClosureCarrier z) : D.I ≤ colLeSpan AlgebraicClosureCarrier (eNNRealIdentity D.F z) :=
  fun P hP => by
    have := h (D.maps P hP)
    rw [colLeSpan, RingHom.mem_ker] at this ⊢
    rw [aeval_bind₁] at this; exact this

theorem existsSubalgebraPoly (submoduleFgSpanIffFgSpanFinset : TranscendentalSubmoduleCondition) {M κ δ : ℕ} (D : IsSymmSubCondition M κ δ) (k G : ℕ) (ok : D.SubringLamCondition k G) : ∃ U : ℝ, D.SubmoduleCondition 1 U := by
  classical
  obtain ⟨t, -, subalgebraInProof_8, hG⟩ := submoduleFgSpanIffFgSpanFinset M κ δ D k G ok
  let poly : Fin (M + 1) ⊕ (Fin (M + 1) × Fin (M + 1)) → subringInProof_4 M AlgebraicClosureCarrier := Sum.elim D.F fun p => subalgebraInProof_8 p.1 p.2
  let c : (Σ o, (poly o).support) → AlgebraicClosureCarrier := fun z => (poly z.1).coeff z.2.1
  have hcf : ∀ o d, (poly o).coeff d ∈ (modularFormCard.gen c).F := fun o d => by
    by_cases h : d ∈ (poly o).support
    · exact modularFormCard.genMembership c ⟨o, d, h⟩
    · have : (poly o).coeff d = 0 := by by_contra h'; exact h (mem_support_iff.mpr h')
      rw [this]; exact zero_mem _
  set K := modularFormCard.gen c with hLogIdentity_4
  choose F' hF' using fun j => algebraMapEqP_2 K.F (D.F j) (hcf (Sum.inl j))
  choose G' hG' using fun i j => algebraMapEqP_2 K.F (subalgebraInProof_8 i j) (hcf (Sum.inr (i, j)))
  have hCoeffEqBy : ∀ i j, (G' i j).IsHomogeneous t := fun i j => isHomogeneousInProof_75 K.F (by rw [hG' i j]; exact (hG i).2 j)
  have logHeightLeFinrank : ∀ (P : subringInProof_4 M K.F) (y : Fin (M + 1) → K.F),
      aeval (fun i => (y i : AlgebraicClosureCarrier)) (map (algebraMap K.F AlgebraicClosureCarrier) P) = ((eval y P : K.F) : AlgebraicClosureCarrier) :=
    fun P y => aevalEqEval_77 K.F P y
  have happ : ∀ y : Fin (M + 1) → K.F, eNNRealIdentity D.F (fun i => (y i : AlgebraicClosureCarrier)) = fun j => ((eval y (F' j) : K.F) : AlgebraicClosureCarrier) :=
    fun y => by funext j; simp only [eNNRealIdentity]; rw [← hF' j, logHeightLeFinrank]
  have hidImpl : ∀ y : Fin (M + 1) → K.F, D.I ≤ colLeSpan AlgebraicClosureCarrier (fun i => (y i : AlgebraicClosureCarrier)) →
      ∀ i, ∑ j, eval y (G' i j) * eval y (F' j) = y i ^ (t + δ) := fun y hy i => by
    have hm := hy (hG i).1
    rw [colLeSpan, RingHom.mem_ker, map_sub, map_pow, aeval_X, map_sum] at hm
    simp only [map_mul, ← hG', ← hF', logHeightLeFinrank] at hm
    rw [sub_eq_zero] at hm
    apply Subtype.ext
    push_cast
    exact hm.symm
  obtain ⟨C0, hC0Impl⟩ := logHeight_eval_ge' (K := K.F) (ι := Fin (M + 1)) (ι' := Fin (M + 1)) (M := t) (N := δ)
    (q := fun p => G' p.1 p.2) fun p => hCoeffEqBy p.1 p.2
  have hd : (0 : ℝ) < Module.finrank ℚ K.F := Nat.cast_pos.mpr Module.finrank_pos
  obtain ⟨C1, hcomapImpl⟩ : ∃ C1 : ℝ, ∀ y : Fin (M + 1) → K.F, D.I ≤ colLeSpan AlgebraicClosureCarrier (fun i => (y i : AlgebraicClosureCarrier)) →
      C1 + δ * affineHeightImpl (fun i => (y i : AlgebraicClosureCarrier)) ≤ affineHeightImpl (eNNRealIdentity D.F fun i => (y i : AlgebraicClosureCarrier)) := by
    refine ⟨C0 / Module.finrank ℚ K.F, fun y hy => ?_⟩
    have h1 := hC0Impl F' (x := y) (hidImpl y hy)
    rw [happ y, affineHeightEqLogHeight_2 K, affineHeightEqLogHeight_2 K]
    calc _ = (C0 + δ * logHeight y) / (Module.finrank ℚ K.F : ℝ) := by ring
      _ ≤ _ := by gcongr
  refine ⟨2 + |C1|, fun x hxP => ?_⟩
  rw [Matrix.one_mulVec]
  choose q hq using hxP.2.2.1
  have hx0 : x = fun i => ((algebraMap ℚ K.F (q i) : K.F) : AlgebraicClosureCarrier) := funext fun i => by rw [hq i, algebraMapIdentity_353]
  have hColMembership : ∀ n, ∃ y : Fin (M + 1) → K.F, (eNNRealIdentity D.F)^[n] x = (fun i => (y i : AlgebraicClosureCarrier)) ∧
      D.I ≤ colLeSpan AlgebraicClosureCarrier (fun i => (y i : AlgebraicClosureCarrier)) ∧ (fun i => (y i : AlgebraicClosureCarrier)) ≠ 0 := by
    intro n
    induction n with
    | zero => exact ⟨_, hx0, by rw [← hx0]; exact hxP.2.1, by rw [← hx0]; exact hxP.1⟩
    | succ n ih =>
      obtain ⟨y, hy, hyI, hy0⟩ := ih
      refine ⟨fun j => eval y (F' j), ?_, ?_, ?_⟩
      · rw [Function.iterate_succ_apply', hy, happ]
      · rw [← happ y]; exact mapsRingHomLe D hyI
      · rw [← happ y]; exact fun h => hy0 (D.nd _ hyI h)
  have hstepImpl : ∀ n, C1 + δ * affineHeightImpl ((eNNRealIdentity D.F)^[n] x) ≤ affineHeightImpl ((eNNRealIdentity D.F)^[n + 1] x) := fun n => by
    obtain ⟨y, hy, hyI, -⟩ := hColMembership n
    rw [Function.iterate_succ_apply', hy]; exact hcomapImpl y hyI
  obtain ⟨n, h⟩ := hxP.2.2.2.fixedFieldMemIcc D.two affineHeightImpl (C := 0) fun _ => (add_zero _).ge
  have h1 := hstepImpl n
  rw [Function.iterate_succ_apply'] at h1
  rcases h with h | h <;> linarith [abs_nonneg C1, neg_abs_le C1]

theorem logHeightBound (submoduleFgSpanIffFgSpanFinset : TranscendentalSubmoduleCondition) : IsAlgClosedMvPolynomialCondition := fun M κ δ D k G ok => ⟨existsSubalgebraPoly submoduleFgSpanIffFgSpanFinset D k G ok, fun u hu hl => piFinsetIccImage D k G ok u hu hl⟩

end
end SmallPointsDescent.LogHeightEvalGeTrdegLeOfSurjectiveTheory
