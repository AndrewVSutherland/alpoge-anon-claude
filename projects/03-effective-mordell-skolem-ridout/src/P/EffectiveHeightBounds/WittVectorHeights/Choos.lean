module
public import P.EffectiveHeightBounds.WittVectorHeights.Omega
import P.EffectiveHeightBounds.WittVectorHeights.HeightEqFinrank

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial NumberField Height Module

private lemma logHeightIdentity_23 {K : Type} [Field K] [NumberField K] (x : K) :
    logHeight ![(1 : K), x] = logHeight₁ x := by
  rw [logHeight_swap, ← logHeight₁_eq_logHeight]

private lemma logHeightIdentity_12 {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] (x : L) :
    logHeight ![(1 : L'), algebraMap L L' x] / finrank ℚ L' =
      logHeight ![(1 : L), x] / finrank ℚ L := by
  have _ : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  have hvImpl : algebraMap L L' ∘ ![(1 : L), x] = ![(1 : L'), algebraMap L L' x] := by
    funext i
    fin_cases i <;> simp
  have h := Arithmetic.MatrixConditionSubmonoidSingleData.heightEqFinrank (L' := L') ![(1 : L), x]
  rw [hvImpl] at h
  have algebraMapInProof_150 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have he : (0 : ℝ) < finrank L L' := by exact_mod_cast Module.finrank_pos
  rw [h, ← Module.finrank_mul_finrank ℚ L L']
  push_cast
  field_simp

private lemma logHeightBound_23 {K : Type} [Field K] [NumberField K] (x y : K) :
    logHeight ![(1 : K), x * y] ≤ logHeight ![(1 : K), x] + logHeight ![(1 : K), y] := by
  simp only [logHeightIdentity_23]
  exact logHeight₁_mul_le x y

private lemma logHeightIdentity_10 {K : Type} [Field K] [NumberField K] (x : K) (m : ℕ) :
    logHeight ![(1 : K), x ^ m] = m * logHeight ![(1 : K), x] := by
  simp only [logHeightIdentity_23]
  exact logHeight₁_pow x m

private lemma logHeightIdentity_11 {K : Type} [Field K] [NumberField K] (x : K) :
    logHeight ![(1 : K), x⁻¹] = logHeight ![(1 : K), x] := by
  simp only [logHeightIdentity_23]
  exact logHeight₁_inv x

section Local

variable {K : Type*} [Field K] {σ : Type*}

private lemma natAbsIsNonarchimedean_2 (v : AbsoluteValue K ℝ) (c : ℤ) : v (c : K) ≤ |(c : ℝ)| := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg c <;> simpa using v.apply_nat_le_self m

private lemma supportLeProd [Fintype σ] (v : AbsoluteValue K ℝ) {x : σ → K} {ρ : σ → ℝ}
    (hρ : ∀ i, v (x i) ≤ ρ i) (d : σ →₀ ℕ) :
    v (∏ i ∈ d.support, x i ^ d i) ≤ ∏ i, ρ i ^ d i := by
  rw [map_prod]
  simp_rw [map_pow]
  calc ∏ i ∈ d.support, v (x i) ^ d i ≤ ∏ i ∈ d.support, ρ i ^ d i := by
        gcongr with i hi
        exact hρ i
    _ = ∏ i, ρ i ^ d i := Finset.prod_subset (Finset.subset_univ _)
          (fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi, pow_zero])

private lemma aevalLeSupport_4 (v : AbsoluteValue K ℝ) (G : MvPolynomial σ ℤ) (x : σ → K) {β : ℝ}
    (h : ∀ d ∈ G.support, v (∏ i ∈ d.support, x i ^ d i) ≤ β) :
    v (aeval x G) ≤ (∑ d ∈ G.support, |(G.coeff d : ℝ)|) * β := by
  rw [aeval_def, eval₂_eq, Finset.sum_mul]
  refine (AbsoluteValue.sum_le v _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [map_mul, algebraMap_int_eq, Int.coe_castRingHom]
  exact mul_le_mul (natAbsIsNonarchimedean_2 v _) (h d hd) (v.nonneg _) (abs_nonneg _)

private lemma aevalBound_2 {v : AbsoluteValue K ℝ} (hvImpl : IsNonarchimedean v)
    (G : MvPolynomial σ ℤ) (x : σ → K) {β : ℝ} (hβ : 0 ≤ β)
    (h : ∀ d ∈ G.support, v (∏ i ∈ d.support, x i ^ d i) ≤ β) : v (aeval x G) ≤ β := by
  rw [aeval_def, eval₂_eq]
  refine hvImpl.apply_sum_le.trans (Real.iSup_le (fun d => ?_) hβ)
  rw [map_mul, algebraMap_int_eq, Int.coe_castRingHom]
  have h1 : v ((G.coeff d : ℤ) : K) ≤ 1 :=
    hvImpl.apply_intCast_le_one (by simp) (by simp) (fun a => v.map_neg a)
  exact (mul_le_mul h1 (h d d.prop) (v.nonneg _) zero_le_one).trans_eq (one_mul β)

end Local

section NumberFieldFinrankCondition_13

open AdmissibleAbsValues

variable {K : Type*} [Field K] [AdmissibleAbsValues K]

private lemma admissibleAbsValuesNonarchAbsVal {ι : Type*} [Finite ι] {x : ι → K} (hx : x ≠ 0) :
    (fun v : nonarchAbsVal (K := K) ↦ ⨆ i, v.val (x i)).HasFiniteMulSupport := by
  have : Nonempty {j // x j ≠ 0} := nonempty_subtype.mpr <| Function.ne_iff.mp hx
  suffices (fun v : nonarchAbsVal (K := K) ↦
      ⨆ i : {j // x j ≠ 0}, v.val (x i)).HasFiniteMulSupport by
    convert this using 2 with v
    obtain ⟨i, hi⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
    have : Nonempty ι := .intro i
    refine le_antisymm (ciSup_le fun j ↦ ?_)
      (ciSup_le fun ⟨j, hj⟩ ↦ Finite.le_ciSup_of_le j le_rfl)
    rcases eq_or_ne (x j) 0 with h | h
    · rw [h, v.val.map_zero]
      exact Real.iSup_nonneg' ⟨⟨i, hi⟩, v.val.nonneg ..⟩
    · exact Finite.le_ciSup_of_le ⟨j, h⟩ le_rfl
  exact Function.HasFiniteMulSupport.iSup fun j => hasFiniteMulSupport j.prop

private lemma nonarchAbsValMulHeight {ι ι' : Type*} [Finite ι] [Finite ι'] {x : ι → K}
    (hx : x ≠ 0) (z : ι' → K) (k : ℕ) {B : ℝ} (hB : 1 ≤ B)
    (hExpBound_8 : ∀ v ∈ archAbsVal (K := K), ∀ j, v (z j) ≤ B * (⨆ i, v (x i)) ^ k)
    (hnon : ∀ v ∈ nonarchAbsVal (K := K), ∀ j, v (z j) ≤ (⨆ i, v (x i)) ^ k) :
    mulHeight z ≤ B ^ totalWeight K * mulHeight x ^ k := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [mulHeight_zero]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) (one_le_pow₀ (one_le_mulHeight x))
  have := (Function.ne_iff.mp hz).nonempty
  have subgroupRingAut := admissibleAbsValuesNonarchAbsVal hx
  have TopIsAlgebraicCondition := admissibleAbsValuesNonarchAbsVal hz
  rw [Height.mulHeight_eq hz, Height.mulHeight_eq hx, mul_pow, ← mul_assoc]
  have e1 : B ^ totalWeight K * ((archAbsVal (K := K)).map fun v => ⨆ i, v (x i)).prod ^ k =
      ((archAbsVal (K := K)).map fun v => B * (⨆ i, v (x i)) ^ k).prod := by
    rw [Multiset.prod_map_mul, Multiset.prod_map_pow, Multiset.map_const', Multiset.prod_replicate]
    rfl
  have hA : ((archAbsVal (K := K)).map fun v => ⨆ j, v (z j)).prod ≤
      B ^ totalWeight K * ((archAbsVal (K := K)).map fun v => ⨆ i, v (x i)).prod ^ k := by
    rw [e1]
    exact Multiset.prod_map_le_prod_map₀ _ _ (fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _)
      fun v hvImpl => Real.iSup_le (hExpBound_8 v hvImpl) (mul_nonneg (zero_le_one.trans hB)
        (pow_nonneg (Real.iSup_nonneg_of_nonnegHomClass v _) _))
  have hN : ∏ᶠ v : nonarchAbsVal (K := K), ⨆ j, v.val (z j) ≤
      (∏ᶠ v : nonarchAbsVal (K := K), ⨆ i, v.val (x i)) ^ k := by
    rw [finprod_pow subgroupRingAut]
    exact finprod_le_finprod₀ TopIsAlgebraicCondition (fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _) (subgroupRingAut.pow k)
      fun v => Real.iSup_le (hnon v.val v.prop) (pow_nonneg
        (Real.iSup_nonneg_of_nonnegHomClass v.val _) _)
  exact mul_le_mul hA hN (finprod_nonneg fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _)
    (mul_nonneg (pow_nonneg (zero_le_one.trans hB) _) (pow_nonneg
      (Multiset.prod_map_nonneg fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _) _))

end NumberFieldFinrankCondition_13

private lemma logHeightBound_18 {K : Type} [Field K] [NumberField K] {σ : Type} [Fintype σ]
    (x : σ → K) :
    logHeight (fun o : Option σ => o.elim 1 x) ≤ ∑ i, logHeight ![(1 : K), x i] := by
  classical
  let f : Option σ → σ → Fin 2 := fun o a => o.elim 0 fun i => if a = i then 1 else 0
  have hY : (fun o : Option σ => o.elim 1 x) =
      (fun I : σ → Fin 2 => ∏ a, ![(1 : K), x a] (I a)) ∘ f := by
    funext o
    cases o with
    | none => simp [f]
    | some i =>
      simp only [Function.comp_apply, Option.elim_some, f]
      rw [Finset.prod_eq_single i]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
  rw [hY]
  refine (logHeight_comp_le _ _).trans (le_of_eq ?_)
  exact logHeight_fun_prod_eq (x := fun a => ![(1 : K), x a]) fun a h => by
    simpa using congr_fun h 0

private lemma logHeightLeFinrank_55 {σ : Type} [Fintype σ] (P : MvPolynomial σ ℤ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (K : Type) [Field K] [NumberField K] (x : σ → K),
      logHeight ![(1 : K), aeval x P] ≤
        finrank ℚ K * B + P.totalDegree * ∑ i, logHeight ![(1 : K), x i] := by
  classical
  set A : ℝ := ∑ d ∈ P.support, |(P.coeff d : ℝ)| with hA
  have hA0Impl : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set B : ℝ := 1 + A with hB
  have hB1 : 1 ≤ B := by linarith
  refine ⟨Real.log B, Real.log_nonneg hB1, fun K _ _ x => ?_⟩
  set X : Option σ → K := fun o => o.elim 1 x with hX
  have hClosedBallMembership : X ≠ 0 := fun h => one_ne_zero (congr_fun h none)
  set N := P.totalDegree
  have hM : ∀ v : AbsoluteValue K ℝ, 1 ≤ ⨆ o, v (X o) := fun v =>
    le_trans (by simp [X]) (Finite.le_ciSup (fun o => v (X o)) none)
  have hmono : ∀ v : AbsoluteValue K ℝ, ∀ d ∈ P.support,
      v (∏ i ∈ d.support, x i ^ d i) ≤ (⨆ o, v (X o)) ^ N := by
    intro v d hd
    have hM1 := hM v
    have hρ : ∀ i, v (x i) ≤ ⨆ o, v (X o) := fun i =>
      Finite.le_ciSup (fun o => v (X o)) (some i)
    refine (supportLeProd v hρ d).trans ?_
    rw [Finset.prod_pow_eq_pow_sum]
    refine pow_le_pow_right₀ hM1 ?_
    have := MvPolynomial.le_totalDegree hd
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
  have hExpBound_8 : ∀ v ∈ AdmissibleAbsValues.archAbsVal (K := K), ∀ j,
      v (![(1 : K), aeval x P] j) ≤ B * (⨆ o, v (X o)) ^ N := by
    intro v _ j
    have hM1 := hM v
    have hpowImpl : 1 ≤ (⨆ o, v (X o)) ^ N := one_le_pow₀ hM1
    fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, map_one]
      nlinarith
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      refine (aevalLeSupport_4 v P x (hmono v)).trans ?_
      gcongr
      linarith
  have hnon : ∀ v ∈ AdmissibleAbsValues.nonarchAbsVal (K := K), ∀ j,
      v (![(1 : K), aeval x P] j) ≤ (⨆ o, v (X o)) ^ N := by
    intro v hvImpl j
    have hM1 := hM v
    fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, map_one]
      exact one_le_pow₀ hM1
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact aevalBound_2 (AdmissibleAbsValues.isNonarchimedean v hvImpl) P x
        (pow_nonneg (zero_le_one.trans hM1) _) (hmono v)
  have h := nonarchAbsValMulHeight hClosedBallMembership ![(1 : K), aeval x P] N hB1 hExpBound_8 hnon
  rw [totalWeight_eq_finrank] at h
  have hl : logHeight ![(1 : K), aeval x P] ≤ finrank ℚ K * Real.log B + N * logHeight X := by
    rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight]
    calc _ ≤ Real.log (B ^ finrank ℚ K * mulHeight X ^ N) := Real.log_le_log (mulHeight_pos _) h
      _ = _ := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have hX' := logHeightBound_18 x
  exact hl.trans (by gcongr)

private lemma valuationLeOne_4 {K : Type} [Field K] [NumberField K]
    (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {x : K} (hx : IsIntegral ℤ x) :
    w.valuation K x ≤ 1 :=
  w.valuation_le_one (K := K) (⟨x, hx⟩ : 𝓞 K)

private lemma valuationEqOne_46 {L L' : Type} [Field L] [NumberField L]
    [Field L'] [NumberField L'] [Algebra L L'] {ι : Type} {q : ℕ} (hq : q.Prime) (u : ι → L)
    (hint : ∀ a, IsIntegral ℤ (u a))
    (hprim : ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L), (q : 𝓞 L) ∈ w.asIdeal →
      ∃ a, w.valuation L (u a) = 1)
    (w' : IsDedekindDomain.HeightOneSpectrum (𝓞 L')) (hw' : (q : 𝓞 L') ∈ w'.asIdeal) :
    ∃ a, w'.valuation L' (algebraMap L L' (u a)) = 1 := by
  let φ : 𝓞 L →+* 𝓞 L' := algebraMap (𝓞 L) (𝓞 L')
  have hcoe : ∀ r : 𝓞 L, algebraMap (𝓞 L') L' (φ r) = algebraMap L L' (algebraMap (𝓞 L) L r) :=
    fun r => rfl
  have hq0Impl : (q : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hmem : (q : 𝓞 L) ∈ w'.asIdeal.comap φ := by
    rw [Ideal.mem_comap, map_natCast]
    exact hw'
  have := w'.isPrime
  let w : IsDedekindDomain.HeightOneSpectrum (𝓞 L) :=
    ⟨w'.asIdeal.comap φ, inferInstance, fun h => hq0Impl (by rw [h] at hmem; simpa using hmem)⟩
  obtain ⟨a, ha⟩ := hprim w hmem
  refine ⟨a, ?_⟩
  let r : 𝓞 L := ⟨u a, (mem_integralClosure_iff ℤ L).mpr (hint a)⟩
  have hr : u a = algebraMap (𝓞 L) L r := rfl
  rw [hr, IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem] at ha
  rw [hr, ← hcoe, IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem]
  exact ha

private lemma logNonneg (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have h := Int.one_le_abs (NumberField.discr_ne_zero K)
  exact_mod_cast h

private lemma subtypeEqLog (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) :
    ∑ q ∈ (S.subtype Nat.Prime : Finset Nat.Primes), Real.log ((q : ℕ) : ℝ) =
      ∑ q ∈ S, Real.log (q : ℝ) := by
  rw [Finset.sum_subtype_eq_sum_filter (f := fun q : ℕ => Real.log (q : ℝ)),
    Finset.filter_true_of_mem hS]

private lemma aevalIdentity_399 {σ R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    {w : σ → ℕ} {n : ℕ} {φ : MvPolynomial σ R} (hφ : φ.IsWeightedHomogeneous w n) (c : A)
    (x : σ → A) : aeval (fun i => c ^ w i * x i) φ = c ^ n * aeval x φ := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = n := hφ (mem_support_iff.mp hd)
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  rw [← hw, Finsupp.weight_apply, Finsupp.sum]
  have he : ∑ i ∈ d.support, w i * d i = ∑ i ∈ d.support, d i • w i :=
    Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, Nat.mul_comm]
  rw [he]
  ring

private lemma aevalEqAlgebraMap_4 (𝒞 : Cone) {L L' : Type} [Field L] [Field L'] [Algebra L L']
    (s : L) (t : 𝒞.θ → L) (y : 𝒞.η → L') (f : 𝒞.Φ) :
    aeval (𝒞.aevalIdentityLaurentPolynomial s t y) (𝒞.W f) =
      algebraMap L L' s ^ 𝒞.k₁ * aeval (𝒞.elimAlgebraMap t y) (𝒞.W f) := by
  have h : 𝒞.aevalIdentityLaurentPolynomial s t y =
      fun v => algebraMap L L' s ^ 𝒞.expBound v * 𝒞.elimAlgebraMap t y v := by
    funext v
    rcases v with a | j
    · simp [Cone.aevalIdentityLaurentPolynomial, Cone.elimAlgebraMap, Cone.expBound, map_mul]
    · simp [Cone.aevalIdentityLaurentPolynomial, Cone.elimAlgebraMap, Cone.expBound]
  rw [h]
  exact aevalIdentity_399 (𝒞.hIsWeightedHomogeneousGt f) _ _

private lemma addBound_211 {h C X Y Z d a E Λ : ℝ} (hd : 0 < d) (hClosedBallMembership : 0 ≤ X)
    (hY0Impl : 0 ≤ Y) (hZ0 : 0 ≤ Z) (hh : h ≤ C * (X + Y + d * Z)) (hX : X / d ≤ a * Λ)
    (hY : Y / d ≤ E * Λ) (hZImpl : Z ≤ E * Λ) : h / d ≤ |C| * (a + 2 * E) * Λ := by
  have h1 : h ≤ |C| * (X + Y + d * Z) :=
    hh.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  have e : X + Y + d * Z = d * (X / d + Y / d + Z) := by field_simp
  rw [e] at h1
  have h2 : h / d ≤ |C| * (X / d + Y / d + Z) := by
    rw [div_le_iff₀ hd]
    linarith
  calc h / d ≤ |C| * (X / d + Y / d + Z) := h2
    _ ≤ |C| * (a * Λ + E * Λ + E * Λ) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C)
    _ = |C| * (a + 2 * E) * Λ := by ring

private lemma sumLeCard_11 {ι : Type} [Fintype ι] {h : ι → ℝ} {d M : ℝ}
    (hb : ∀ i, h i / d ≤ M) : (∑ i, h i) / d ≤ Fintype.card ι * M := by
  rw [Finset.sum_div]
  calc ∑ i, h i / d ≤ ∑ _i : ι, M := Finset.sum_le_sum fun i _ => hb i
    _ = Fintype.card ι * M := by simp

theorem choos : PadicValNatCondition_9 := by
  intro submoduleFrame_35 computableInProof_150 computableInProof_152 computableInProof_149 computableInProof_148 𝒞 g d K C₀ a₀ α
  obtain ⟨c₀, FiniteDimensionalStarCondition, hc₀, submoduleFrame_35⟩ := submoduleFrame_35 d
  obtain ⟨hISupNonnegOfNonnegHomClass_2, evalAeval_8⟩ := computableInProof_150 d 𝒞.θ
  obtain ⟨hISupNonnegOfNonnegHomClass, hCoeffEqSubtype⟩ := computableInProof_150 d 𝒞.Φ
  obtain ⟨CardBoxCondition, hB⟩ := computableInProof_152 d g 𝒞.Φ
  obtain ⟨_, hBallMembership⟩ := computableInProof_149 𝒞
  obtain ⟨InlPolynomialCondition, hD⟩ := computableInProof_148 𝒞 d
  choose BallEvalCondition hSumNonnegIdentity_9 hBMemW using fun f => logHeightLeFinrank_55 (𝒞.W f)
  obtain ⟨E, hE0, hBoundedDegreeMemUniv, hECImpl⟩ : ∃ E : ℝ, 0 ≤ E ∧ K + |InlPolynomialCondition| ≤ E ∧ C₀ + 1 ≤ E :=
    ⟨|K| + |InlPolynomialCondition| + |C₀| + 1, by positivity, by linarith [le_abs_self K, abs_nonneg C₀],
      by linarith [le_abs_self C₀, abs_nonneg K, abs_nonneg InlPolynomialCondition]⟩
  have hSumIdentity_17 : ∀ j, (𝒞.wt j : ℝ) ≤ 1 + ∑ j, (𝒞.wt j : ℝ) := fun j =>
    (Finset.single_le_sum (f := fun j => (𝒞.wt j : ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le_one)
  have hSumIdentity_44 : (1 : ℝ) ≤ 1 + ∑ j, (𝒞.wt j : ℝ) :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
  have hN : ∀ f, ((𝒞.W f).totalDegree : ℝ) ≤ ∑ f, ((𝒞.W f).totalDegree : ℝ) := fun f =>
    Finset.single_le_sum (f := fun f => ((𝒞.W f).totalDegree : ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (Finset.mem_univ f)
  have inlInr : 0 ≤ ∑ f, ((𝒞.W f).totalDegree : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hSumIdentity_76 : ∀ f, BallEvalCondition f ≤ ∑ f, BallEvalCondition f := fun f =>
    Finset.single_le_sum (f := BallEvalCondition) (fun f _ => hSumNonnegIdentity_9 f) (Finset.mem_univ f)
  have hSumEqSumNonneg_7 : 0 ≤ ∑ f, BallEvalCondition f := Finset.sum_nonneg fun f _ => hSumNonnegIdentity_9 f
  obtain ⟨hCommuteIdentity_3, hSubmoduleFrameIdentity, hMulNonnegIdentity_9⟩ : ∃ hCommuteIdentity_3 : ℝ, hCommuteIdentity_3 = |FiniteDimensionalStarCondition| * (0 + 2 * E) ∧ 0 ≤ hCommuteIdentity_3 :=
    ⟨_, rfl, mul_nonneg (abs_nonneg _) (by linarith)⟩
  obtain ⟨submoduleResidueField, hClosureMembership, hByIdentity_118⟩ : ∃ submoduleResidueField : ℝ, submoduleResidueField = |hISupNonnegOfNonnegHomClass_2| * (Fintype.card 𝒞.θ * |C₀| + 2 * E) ∧ 0 ≤ submoduleResidueField :=
    ⟨_, rfl, mul_nonneg (abs_nonneg _) (add_nonneg (by positivity) (by linarith))⟩
  obtain ⟨affineHeightIdeal, hAddIdentity_11, hAddNonnegIdentity_3⟩ : ∃ affineHeightIdeal : ℝ, affineHeightIdeal = (1 + ∑ j, (𝒞.wt j : ℝ)) * submoduleResidueField + |C₀| ∧ 0 ≤ affineHeightIdeal :=
    ⟨_, rfl, add_nonneg (mul_nonneg (by linarith) hByIdentity_118) (abs_nonneg _)⟩
  obtain ⟨CastCharZeroIntegerData, hCwImpl, hByIdentity_10⟩ : ∃ CastCharZeroIntegerData : ℝ, CastCharZeroIntegerData = ∑ f, BallEvalCondition f +
      (∑ f, ((𝒞.W f).totalDegree : ℝ)) * (Fintype.card (𝒞.θ ⊕ 𝒞.η) * affineHeightIdeal) ∧ 0 ≤ CastCharZeroIntegerData :=
    ⟨_, rfl, add_nonneg hSumEqSumNonneg_7 (mul_nonneg inlInr (mul_nonneg (Nat.cast_nonneg _) hAddNonnegIdentity_3))⟩
  obtain ⟨CsImpl, hCs, hValueNonneg_74⟩ : ∃ CsImpl : ℝ, CsImpl = |hISupNonnegOfNonnegHomClass| * (Fintype.card 𝒞.Φ * CastCharZeroIntegerData + 2 * E) ∧ 0 ≤ CsImpl :=
    ⟨_, rfl, mul_nonneg (abs_nonneg _) (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hByIdentity_10)
      (by linarith))⟩
  obtain ⟨CA, hCA, hByIdentity_82⟩ : ∃ CA : ℝ, CA = |CardBoxCondition| * (Fintype.card 𝒞.Φ * (CsImpl + CastCharZeroIntegerData) + 2 * E) ∧
      0 ≤ CA :=
    ⟨_, rfl, mul_nonneg (abs_nonneg _) (add_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg hValueNonneg_74 hByIdentity_10)) (by linarith))⟩
  refine ⟨c₀, hCommuteIdentity_3 + submoduleResidueField + affineHeightIdeal + CsImpl + CA, hc₀, ?_⟩
  intro L L' _ _ _ _ _ t y D n S hgood hvalid _ hptImpl hSp _ hLogIdentity_10
  obtain ⟨hdegImpl, hgen, hrel, -, ht0Impl, ⟨f₀, hf₀⟩, hdisc⟩ := hgood
  obtain ⟨-, -, hDs, -, -⟩ := hvalid
  have hJImpl : 0 ≤ logHeightFinrank t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, logHeightFinrank t + 1 = Λ := ⟨_, rfl⟩
  rw [hΛ] at hptImpl hLogIdentity_10 hdisc ⊢
  have realInProof_47 : 1 ≤ Λ := by linarith
  have hValueNonneg_23 : 0 ≤ Λ := by linarith
  have _ : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  have hfin : finrank ℚ L * finrank L L' = finrank ℚ L' := Module.finrank_mul_finrank ℚ L L'
  have he : 1 ≤ finrank L L' := Module.finrank_pos
  have hAlgebraMapEqBy_2 : finrank ℚ L ≤ d :=
    le_trans (by rw [← hfin]; exact Nat.le_mul_of_pos_right _ he) hdegImpl
  have algebraMapInProof_150 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hFinrankEqFinrankPos_2 : (0 : ℝ) < finrank ℚ L' := by exact_mod_cast Module.finrank_pos
  have hLogEqLogNonneg_25 := logNonneg L
  have hLogEqLogNonneg_29 := logNonneg L'
  have liminfInProof : Real.log |(discr L : ℝ)| / finrank ℚ L ≤ E * Λ :=
    hdisc.trans (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg InlPolynomialCondition]) hValueNonneg_23)
  have hESImpl : ∑ q ∈ S, Real.log (q : ℝ) + 1 ≤ E * Λ := by
    have h2 := mul_le_mul_of_nonneg_right hECImpl hValueNonneg_23
    nlinarith
  have hLogEqBy_79 : Real.log |(discr L' : ℝ)| / finrank ℚ L' ≤ E * Λ := by
    have h := hD L L' hdegImpl t y hgen hrel
    have hlt : logHeight t + finrank ℚ L = finrank ℚ L * Λ := by
      rw [← hΛ]
      unfold logHeightFinrank
      field_simp
    have hfin' : (finrank ℚ L' : ℝ) = finrank ℚ L * finrank L L' := by exact_mod_cast hfin.symm
    have heImpl : (1 : ℝ) ≤ finrank L L' := by exact_mod_cast he
    have P : 0 ≤ finrank ℚ L * Λ := mul_nonneg algebraMapInProof_150.le hValueNonneg_23
    have he0 : (0 : ℝ) ≤ finrank L L' := by linarith
    have A1 := mul_le_mul_of_nonneg_left ((div_le_iff₀ algebraMapInProof_150).mp hdisc) he0
    have A2 := mul_le_mul_of_nonneg_right (le_abs_self InlPolynomialCondition) P
    have BallEncardCondition := le_mul_of_one_le_right (mul_nonneg (abs_nonneg InlPolynomialCondition) P) heImpl
    have BallSigCondition := mul_le_mul_of_nonneg_right hBoundedDegreeMemUniv (mul_nonneg P he0)
    rw [hlt] at h
    rw [div_le_iff₀ hFinrankEqFinrankPos_2, hfin']
    linarith
  obtain ⟨S', hS'⟩ : ∃ S' : Finset Nat.Primes, S' = S.subtype Nat.Prime := ⟨_, rfl⟩
  have hLogIdentity_53 : ∑ q ∈ S', Real.log ((q : ℕ) : ℝ) = ∑ q ∈ S, Real.log (q : ℝ) := by
    subst hS'
    exact subtypeEqLog S hSp
  have hPrimesIdentity : ∀ q (hq : q ∈ S), (⟨q, hSp q hq⟩ : Nat.Primes) ∈ S' := fun q hq => by
    subst hS'
    exact Finset.mem_subtype.mpr hq
  have hZ0 : 0 ≤ ∑ q ∈ S, Real.log (q : ℝ) + 1 :=
    add_nonneg (Finset.sum_nonneg fun q _ => Real.log_natCast_nonneg q) zero_le_one
  obtain ⟨θ, hSubfieldEqTop, -, hHlocMon, logHeightInProof_14⟩ := submoduleFrame_35 L hAlgebraMapEqBy_2 S'
  obtain ⟨θ', hLogHeight_15, -, hHlocMon_2, hHlocMon_3⟩ := submoduleFrame_35 L' hdegImpl S'
  rw [hLogIdentity_53] at logHeightInProof_14 hHlocMon_3
  have hu : (fun a => D.s * t a) ≠ 0 := fun h => (mul_ne_zero hDs ht0Impl) (congr_fun h a₀)
  obtain ⟨l, hAlgebraMapNeZero, hENNRealIdentity_4, hComputable_22, hlh⟩ := evalAeval_8 L hAlgebraMapEqBy_2 (fun a => D.s * t a) hu S'
  rw [hLogIdentity_53] at hlh
  have hsS : ∀ a, IsIntegral ℤ (l * D.s * t a) := fun a => by
    simpa only [mul_assoc] using hENNRealIdentity_4 a
  set x := 𝒞.aevalIdentityLaurentPolynomial (l * D.s) t y with hx
  have hWx : (fun f => aeval x (𝒞.W f)) ≠ 0 := by
    intro h
    apply hf₀
    have := congr_fun h f₀
    simp only [hx, aevalEqAlgebraMap_4, Pi.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_left
      (pow_ne_zero _ ((map_ne_zero _).mpr (mul_ne_zero hAlgebraMapNeZero hDs)))
  obtain ⟨σ, algebraMapInProof_146, hIsIntegralIdentity_16, hComputable_20, hEqInvOfMulEqOneLeftIdentity⟩ := hCoeffEqSubtype L' hdegImpl _ hWx S'
  rw [hLogIdentity_53] at hEqInvOfMulEqOneLeftIdentity
  have hω : (fun f => σ * aeval x (𝒞.W f)) ≠ 0 := by
    intro h
    apply hWx
    funext f
    have := congr_fun h f
    simpa [algebraMapInProof_146] using this
  obtain ⟨A, hPolynomialIdentity_7, hAint, coeffInProof_56⟩ := hB L' hdegImpl _ S' hω hIsIntegralIdentity_16 hComputable_20
  rw [hLogIdentity_53] at coeffInProof_56
  have hLogBound_44 : logHeight ![(1 : L), l] / finrank ℚ L ≤ submoduleResidueField * Λ := by
    have hb : ∀ a, logHeight ![(1 : L), D.s * t a] / finrank ℚ L ≤ |C₀| * Λ := fun a => by
      rw [← logHeightIdentity_12 (L' := L')]
      exact (hptImpl (Sum.inl a)).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hValueNonneg_23)
    have hX := sumLeCard_11 hb
    have h := addBound_211 algebraMapInProof_150 (Finset.sum_nonneg fun a _ => logHeight_nonneg _) hLogEqLogNonneg_25
      hZ0 hlh (a := Fintype.card 𝒞.θ * |C₀|) (by linarith) liminfInProof hESImpl
    rw [hClosureMembership]
    exact h
  have hLogHeightEqBy_4 : logHeight ![(1 : L'), algebraMap L L' l] / finrank ℚ L' ≤ submoduleResidueField * Λ := by
    rw [logHeightIdentity_12]
    exact hLogBound_44
  have hLogHeightIdentity_6 : ∀ v, logHeight ![(1 : L'), x v] / finrank ℚ L' ≤ affineHeightIdeal * Λ := fun v => by
    have e : x v = algebraMap L L' l ^ 𝒞.expBound v * D.valuationIdentity_4 t y v := by
      rcases v with a | j <;>
        simp [hx, Cone.aevalIdentityLaurentPolynomial, PadicValNatData.valuationIdentity_4, Cone.expBound, mul_pow, mul_assoc]
    have hw : (𝒞.expBound v : ℝ) ≤ 1 + ∑ j, (𝒞.wt j : ℝ) := by
      rcases v with a | j
      · simpa [Cone.expBound] using hSumIdentity_44
      · simpa [Cone.expBound] using hSumIdentity_17 j
    have h1 := logHeightBound_23 (algebraMap L L' l ^ 𝒞.expBound v) (D.valuationIdentity_4 t y v)
    rw [logHeightIdentity_10] at h1
    have h2 := (div_le_iff₀ hFinrankEqFinrankPos_2).mp (hptImpl v)
    have hcoordEach := mul_le_mul_of_nonneg_left ((div_le_iff₀ hFinrankEqFinrankPos_2).mp hLogHeightEqBy_4)
      (Nat.cast_nonneg (𝒞.expBound v))
    have NumberFieldLamCondition := mul_le_mul_of_nonneg_right hw (mul_nonneg (mul_nonneg hByIdentity_118 hValueNonneg_23) hFinrankEqFinrankPos_2.le)
    have hscalarImpl := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C₀) hValueNonneg_23)
      hFinrankEqFinrankPos_2.le
    rw [e, div_le_iff₀ hFinrankEqFinrankPos_2, hAddIdentity_11]
    linarith
  have hW : ∀ f, logHeight ![(1 : L'), aeval x (𝒞.W f)] /
      finrank ℚ L' ≤ CastCharZeroIntegerData * Λ := fun f => by
    have h := hBMemW f L' x
    have hs : (∑ v, logHeight ![(1 : L'), x v]) ≤
        Fintype.card (𝒞.θ ⊕ 𝒞.η) * (affineHeightIdeal * Λ) * finrank ℚ L' := by
      have := sumLeCard_11 (d := (finrank ℚ L' : ℝ)) hLogHeightIdentity_6
      rwa [div_le_iff₀ hFinrankEqFinrankPos_2] at this
    have submonoidInProof : ((𝒞.W f).totalDegree : ℝ) * (∑ v, logHeight ![(1 : L'), x v]) ≤
        (∑ f, ((𝒞.W f).totalDegree : ℝ)) * (Fintype.card (𝒞.θ ⊕ 𝒞.η) * (affineHeightIdeal * Λ) * finrank ℚ L') :=
      mul_le_mul (hN f) hs (Finset.sum_nonneg fun v _ => logHeight_nonneg _) inlInr
    have G2 : (finrank ℚ L' : ℝ) * BallEvalCondition f ≤ finrank ℚ L' * ((∑ f, BallEvalCondition f) * Λ) :=
      mul_le_mul_of_nonneg_left ((hSumIdentity_76 f).trans (le_mul_of_one_le_right hSumEqSumNonneg_7 realInProof_47)) hFinrankEqFinrankPos_2.le
    rw [div_le_iff₀ hFinrankEqFinrankPos_2, hCwImpl]
    linarith
  have ballInProof_13 : logHeight ![(1 : L'), σ] / finrank ℚ L' ≤ CsImpl * Λ := by
    have hX := sumLeCard_11 hW
    have h := addBound_211 hFinrankEqFinrankPos_2 (Finset.sum_nonneg fun f _ => logHeight_nonneg _) hLogEqLogNonneg_29
      hZ0 hEqInvOfMulEqOneLeftIdentity (a := Fintype.card 𝒞.Φ * CastCharZeroIntegerData) (by linarith) hLogEqBy_79 hESImpl
    rw [hCs]
    exact h
  have hLogHeightAeval : ∀ f, logHeight ![(1 : L'), σ * aeval x (𝒞.W f)] /
      finrank ℚ L' ≤ (CsImpl + CastCharZeroIntegerData) * Λ := fun f => by
    have h1 := logHeightBound_23 σ (aeval x (𝒞.W f))
    have h2 := ballInProof_13
    have h3 := hW f
    rw [div_le_iff₀ hFinrankEqFinrankPos_2] at h2 h3 ⊢
    linarith
  have hASImpl : ∀ f, logHeight ![(1 : L'), A f] / finrank ℚ L' ≤ CA * Λ := fun f => by
    have hX := sumLeCard_11 hLogHeightAeval
    have h := addBound_211 hFinrankEqFinrankPos_2 (Finset.sum_nonneg fun f _ => logHeight_nonneg _) hLogEqLogNonneg_29
      hZ0 (coeffInProof_56 f) (a := Fintype.card 𝒞.Φ * (CsImpl + CastCharZeroIntegerData)) (by linarith) hLogEqBy_79 hESImpl
    rw [hCA]
    exact h
  have hle : ∀ {c : ℝ}, c ≤ hCommuteIdentity_3 + submoduleResidueField + affineHeightIdeal + CsImpl + CA → c * Λ ≤ (hCommuteIdentity_3 + submoduleResidueField + affineHeightIdeal + CsImpl + CA) * Λ :=
    fun hc => mul_le_mul_of_nonneg_right hc hValueNonneg_23
  refine ⟨⟨θ', θ, l * D.s, σ⁻¹, A⟩, ⟨hLogHeight_15, hSubfieldEqTop, mul_ne_zero hAlgebraMapNeZero hDs, inv_ne_zero algebraMapInProof_146, ?_⟩,
    ⟨⟨θ, rfl, fun q hq => hHlocMon _ (hPrimesIdentity q hq)⟩, ⟨θ', rfl, fun q hq => hHlocMon_2 _ (hPrimesIdentity q hq)⟩,
      fun q hq => ⟨?_, ?_, ?_, ?_⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show ∑ f, A f * aeval x (𝒞.W f) ^ g = σ⁻¹ ^ g
    rw [inv_pow]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← hPolynomialIdentity_7, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by simp only [mul_pow]; ring
  · intro w hw
    refine ⟨fun a => valuationLeOne_4 w ((hsS a).algebraMap), ?_⟩
    exact valuationEqOne_46 (hSp q hq) (fun a => l * D.s * t a) hsS
      (fun w hw => (hComputable_22 _ (hPrimesIdentity q hq) w hw).imp fun a ha => by simpa only [mul_assoc] using ha)
      w hw
  · intro j w _
    exact valuationLeOne_4 w ((hBallMembership L L' t y hrel).1 (l * D.s) hsS j)
  · intro f w hw
    exact hAint f _ (hPrimesIdentity q hq) w hw
  · intro w hw
    have hMulIdentity_29 : ∀ f, (⟨θ', θ, l * D.s, σ⁻¹, A⟩ : PadicValNatData 𝒞 L L').omega t y f =
        σ * aeval x (𝒞.W f) := fun f => by
      simp only [hx, PadicValNatData.omega, PadicValNatData.valuationIdentity_4, div_inv_eq_mul, mul_comm]
    simp only [hMulIdentity_29]
    exact ⟨fun f => valuationLeOne_4 w (hIsIntegralIdentity_16 f), hComputable_20 _ (hPrimesIdentity q hq) w hw⟩
  · have h := addBound_211 hFinrankEqFinrankPos_2 le_rfl hLogEqLogNonneg_29 hZ0 (X := 0) (C := FiniteDimensionalStarCondition) (a := 0)
      (show logHeight ![(1 : L'), (θ' : L')] ≤ FiniteDimensionalStarCondition * (0 + Real.log |(discr L' : ℝ)| +
        finrank ℚ L' * (∑ q ∈ S, Real.log (q : ℝ) + 1)) by rw [zero_add]; exact hHlocMon_3)
      (by simp) hLogEqBy_79 hESImpl
    rw [← hSubmoduleFrameIdentity] at h
    exact h.trans (hle (by linarith))
  · have h := addBound_211 algebraMapInProof_150 le_rfl hLogEqLogNonneg_25 hZ0 (X := 0) (C := FiniteDimensionalStarCondition) (a := 0)
      (show logHeight ![(1 : L), (θ : L)] ≤ FiniteDimensionalStarCondition * (0 + Real.log |(discr L : ℝ)| +
        finrank ℚ L * (∑ q ∈ S, Real.log (q : ℝ) + 1)) by rw [zero_add]; exact logHeightInProof_14)
      (by simp) liminfInProof hESImpl
    rw [← hSubmoduleFrameIdentity] at h
    exact h.trans (hle (by linarith))
  · show logHeight ![(1 : L), l * D.s / D.s] / finrank ℚ L ≤ _
    rw [mul_div_cancel_right₀ _ hDs]
    exact hLogBound_44.trans (hle (by linarith))
  · exact fun v => (hLogHeightIdentity_6 v).trans (hle (by linarith))
  · show logHeight ![(1 : L'), σ⁻¹] / finrank ℚ L' ≤ _
    rw [logHeightIdentity_11]
    exact ballInProof_13.trans (hle (by linarith))
  · exact fun f => (hASImpl f).trans (hle (by linarith))

end Arithmetic.AbelianHeights
