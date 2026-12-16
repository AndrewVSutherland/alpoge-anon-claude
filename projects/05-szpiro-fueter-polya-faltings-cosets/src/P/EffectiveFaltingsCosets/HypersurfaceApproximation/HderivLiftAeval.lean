module
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.DiscrHt
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.ExistsLift
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.ValuationSubring

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Module MvPolynomial

namespace CorollariesLogCotangentCondition_15

section Values
variable {K F : Type} [Field K] [Field F]

private lemma algebraMapInProof_2 (z : Arithmetic.V.PointImpl K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  simp only [Arithmetic.V.PointImpl.val, hx, hy, mul_mem hx hy, dite_true, ← map_mul]
  rfl

private lemma valuationEqOne (z : Arithmetic.V.PointImpl K F) : z.val 1 = 1 := by
  simp only [Arithmetic.V.PointImpl.val, one_mem, dite_true, ← map_one z.φ]
  rfl

private lemma valuationNeZero (z : Arithmetic.V.PointImpl K F) {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) :
    z.val x ≠ 0 := fun h =>
  one_ne_zero (by rw [← valuationEqOne z, ← mul_inv_cancel₀ h0, algebraMapInProof_2 z hx hx', h, zero_mul] : (1 : F) = 0)

private lemma valueEqZero_2 (z : Arithmetic.V.PointImpl K F) : z.val 0 = 0 := by
  simp only [Arithmetic.V.PointImpl.val, zero_mem, dite_true, ← map_zero z.φ]
  rfl

private lemma padicValNatIdentity (z : Arithmetic.V.PointImpl K F) (n : ℕ) : z.val (n : K) = n := by
  have h : (n : K) ∈ z.A := natCast_mem z.A n
  simp only [Arithmetic.V.PointImpl.val, h, dite_true]
  rw [show (⟨(n : K), h⟩ : z.A) = (n : z.A) from Subtype.ext (by simp), map_natCast]

private lemma mvPolynomialIdentity_3 {k σ : Type} [Field k] [Algebra k K] (z : Arithmetic.V.PointImpl K F)
    (hk : ∀ c : k, algebraMap k K c ∈ z.A) {x : σ → K} (hx : ∀ l, x l ∈ z.A) (p : MvPolynomial σ k) :
    aeval x p ∈ z.A ∧
      z.val (aeval x p) = eval₂ (z.φ.comp ((algebraMap k K).codRestrict z.A hk)) (fun l => z.val (x l)) p := by
  set xA : σ → z.A := fun l => ⟨x l, hx l⟩
  have h1 : ((eval₂ ((algebraMap k K).codRestrict z.A hk) xA p : z.A) : K) = aeval x p := by
    rw [aeval_def]
    exact eval₂_comp_left z.A.subtype _ xA p
  have h2 := eval₂_comp_left z.φ ((algebraMap k K).codRestrict z.A hk) xA p
  have hvImpl : ∀ y : z.A, z.val y = z.φ y := fun y => by simp [Arithmetic.V.PointImpl.val]
  refine ⟨h1 ▸ (eval₂ _ xA p).2, ?_⟩
  rw [← h1, hvImpl, h2]
  exact congrArg (fun y => eval₂ _ y p) (funext fun l => (hvImpl (xA l)).symm)

end Values

private lemma evalLeOne_4 {k F σ : Type} [Field k] [Field F] [NumberField F] (w : FinitePlace F)
    (φ : k →+* F) (p : MvPolynomial σ k) (y : σ → F) (hc : ∀ m, w (φ (p.coeff m)) ≤ 1) (hy : ∀ l, w (y l) ≤ 1) :
    w (eval₂ φ y p) ≤ 1 := by
  rw [MvPolynomial.eval₂_eq]
  refine CorollariesLogCotangentCondition.sumLeM w _ _ zero_le_one fun m _ => ?_
  rw [map_mul]
  have hmonImpl : w (∏ l ∈ m.support, y l ^ m l) ≤ 1 := by
    rw [map_prod]
    exact Finset.prod_le_one₀ (fun l _ => apply_nonneg w _)
      fun l _ => by rw [map_pow]; exact pow_le_one₀ (apply_nonneg w _) (hy l)
  exact mul_le_one₀ (hc m) (apply_nonneg w _) hmonImpl

private lemma isIntegralPos_9 {k : Type} [Field k] [NumberField k] (S : Finset k) :
    ∃ R : ℕ, 0 < R ∧ ∀ c ∈ S, IsIntegral ℤ ((R : k) * c) := by
  classical
  have hnatImpl : ∀ n : ℕ, IsIntegral ℤ (n : k) := fun n => by
    simpa using isIntegral_algebraMap (R := ℤ) (A := k) (x := (n : ℤ))
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a S ha ih =>
    obtain ⟨R, hR, hRS⟩ := ih
    obtain ⟨d, hd, hda⟩ := CorollariesLogCotangentCondition.isIntegralPos (F := k) a
    refine ⟨d * R, Nat.mul_pos hd hR, fun c hc => ?_⟩
    rcases Finset.mem_insert.1 hc with rfl | hc
    · have e : ((d * R : ℕ) : k) * c = (R : k) * ((d : k) * c) := by push_cast; ring
      rw [e]
      exact (hnatImpl R).mul hda
    · have e : ((d * R : ℕ) : k) * c = (d : k) * ((R : k) * c) := by push_cast; ring
      rw [e]
      exact (hnatImpl d).mul (hRS c hc)

private lemma logBound_321 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {ι₀ : Type} [Finite ι₀]
    (P : ι₀ → Prop) (subringInProof_8 : F) (hf : subringInProof_8 ≠ 0) (g d : ι₀ → F) (hP : ∀ i, g i ≠ 0 → P i) (hg : ∀ i, w (g i) ≤ 1)
    (hgd : ∀ i, w (g i) ≤ w (d i)) (N : ℝ) (hN : 0 ≤ Real.log N) :
    ∃ c : Option {i // P i}, -Real.log (w subringInProof_8) - Real.log N ≤
      -Real.log (⨆ j : Option ι₀, w (j.elim subringInProof_8 g)) +
        (Real.log (w (c.elim 1 fun β => d β.1 / subringInProof_8)) -
          if ∃ _ : Unit, w (c.elim 1 fun _ => subringInProof_8) ≠ 1 then Real.log N else 0) := by
  classical
  have hS : 0 < w subringInProof_8 := FinitePlace.pos_iff.2 hf
  have hbdd : BddAbove (Set.range fun j : Option ι₀ => w (j.elim subringInProof_8 g)) := (Set.finite_range _).bddAbove
  have hSM : w subringInProof_8 ≤ ⨆ j : Option ι₀, w (j.elim subringInProof_8 g) := le_ciSup hbdd none
  by_cases hc : ∃ i, w subringInProof_8 < w (g i)
  · obtain ⟨i, hi⟩ := hc
    have hGLeM : w (g i) ≤ ⨆ j : Option ι₀, w (j.elim subringInProof_8 g) := le_ciSup hbdd (some i)
    obtain ⟨j₀, hMulLeAdd⟩ := exists_eq_ciSup_of_finite (f := fun j : Option ι₀ => w (j.elim subringInProof_8 g))
    cases j₀ with
    | none =>
      change w subringInProof_8 = _ at hMulLeAdd
      exact absurd hi (not_lt.2 (hGLeM.trans hMulLeAdd.ge))
    | some i₀ =>
      change w (g i₀) = _ at hMulLeAdd
      have hMPos : 0 < ⨆ j : Option ι₀, w (j.elim subringInProof_8 g) := hS.trans (hi.trans_le hGLeM)
      have hMdImpl : (⨆ j : Option ι₀, w (j.elim subringInProof_8 g)) ≤ w (d i₀) := by rw [← hMulLeAdd]; exact hgd i₀
      have hg0 : g i₀ ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hMulLeAdd
        linarith
      have hd0Impl : 0 < w (d i₀) := hMPos.trans_le hMdImpl
      have hNeInProof : w subringInProof_8 ≠ 1 := by
        have h1 := hi.trans_le hGLeM
        rw [← hMulLeAdd] at h1
        exact (h1.trans_le (hg i₀)).ne
      refine ⟨some ⟨i₀, hP i₀ hg0⟩, ?_⟩
      have hif : ∃ _ : Unit, w subringInProof_8 ≠ 1 := ⟨(), hNeInProof⟩
      simp only [Option.elim_some, hif, if_true, map_div₀]
      rw [Real.log_div hd0Impl.ne' hS.ne']
      have := Real.log_le_log hMPos hMdImpl
      linarith
  · push_neg at hc
    have submoduleFrame_2 : (⨆ j : Option ι₀, w (j.elim subringInProof_8 g)) ≤ w subringInProof_8 := ciSup_le fun j => by
      cases j with
      | none => exact le_rfl
      | some i => exact hc i
    refine ⟨none, ?_⟩
    simp only [Option.elim_none, map_one, Real.log_one, ne_eq, not_true_eq_false, exists_const, if_false, sub_zero,
      zero_add, add_zero]
    rw [le_antisymm submoduleFrame_2 hSM]
    linarith

open Classical in
private lemma arithmeticEqLog_5 {F B ι₀ : Type} [Field F] [NumberField F] (j : Option B → F)
    (u : Option B → ι₀ → F) (hj : j none = 1) (hu : ∀ i, u none i = 1) (T : Finset (FinitePlace F))
    (c : FinitePlace F → Option B) (hc : ∀ w ∉ T, c w = none) :
    Arithmetic.V.infinitePlaceMult j u (fun _ => none) c =
      ∑ w ∈ T, (Real.log (w (j (c w))) -
        if ∃ i, w (u (c w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
  classical
  rw [Arithmetic.V.infinitePlaceMult]
  simp only [hj, map_one, Real.log_one, mul_zero, Finset.sum_const_zero, zero_add]
  refine finsum_eq_sum_of_support_subset _ fun w hw => ?_
  by_contra hwTImpl
  apply hw
  simp [hc w hwTImpl, hj, hu]

end CorollariesLogCotangentCondition_15

open CorollariesLogCotangentCondition_15 in
theorem hderivLiftAeval : CorollariesLogCotangentCondition_15 := by
  classical
  intro hderivLift hCompInProof_16 k _ _ r ι ρ hρ ω K _ _ o ξ Φ hspImpl b hb hValueNeZero_22 s hs hradImpl
  set x : Fin (r + 1) → K := fun l => ξ l / ξ b
  set f : K := aeval x s
  obtain ⟨h, hh⟩ := exists_liftImpl Φ hb
  let δ : Fin Φ.n → Derivation k (MvPolynomial (Fin (r + 1)) k) (MvPolynomial (Fin (r + 1)) k) :=
    fun i => derivationMvPolynomial_4 (h i)
  have hδ : ∀ i y, aeval x (δ i y) = Φ.D i (aeval x y) := fun i y => aevalIdentity_112 (Φ.D i) (hh i) y
  obtain ⟨R, hR0Impl, hR⟩ := isIntegralPos_9
    (Finset.univ.biUnion fun i => (δ i s).support.image fun m => (δ i s).coeff m)
  have houseCoeff : ∀ i m, IsIntegral ℤ ((R : k) * (δ i s).coeff m) := by
    intro i m
    by_cases hm : m ∈ (δ i s).support
    · exact hR _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hm⟩)
    · rw [MvPolynomial.notMem_support_iff.1 hm, mul_zero]
      exact isIntegral_zero
  have aevalCoeff_5 : (R : k) ≠ 0 := by exact_mod_cast hR0Impl.ne'
  let τ : Option (Fin Φ.n) → MvPolynomial (Fin (r + 1)) k := fun j => j.elim s fun i => C (R : k) * δ i s
  have hcodim : ∀ (L : Type) [Field L] [Algebra k L] (x' : Fin (r + 1) → L), MvPolynomialAevalCondition_3 k x x' →
      (∀ j, aeval x' (τ j) = 0) → Algebra.trdeg k (IntermediateField.adjoin k (Set.range x')) + 2 ≤ Φ.n := by
    intro L _ _ x' hx' h0
    refine trdegBound hρ Φ hb hValueNeZero_22 hh hs hradImpl L x' hx' (h0 none) fun i => ?_
    have e := h0 (some i)
    simp only [τ, Option.elim_some, map_mul, aeval_C] at e
    exact (mul_eq_zero.1 e).resolve_left ((map_ne_zero (algebraMap k L)).2 aevalCoeff_5)
  have h₁ := hCompInProof_16 k r ι ρ hρ ω K o ξ Φ hspImpl b hb hValueNeZero_22 (Option (Fin Φ.n)) τ hcodim
  have h₂ := hderivLift k r ι ρ hρ ω K o ξ Φ {i : Fin Φ.n // Φ.D i f ≠ 0} (fun _ => f) Subtype.val fun β => β.2
  refine (h₁.add h₂).mono ({f, f⁻¹} ∪ (Finset.univ.image fun i => Φ.D i f) ∪ Finset.univ.image x) 0
    fun d => ⟨0, fun F _ _ _ z hz hk t ⟨T, hT, ht⟩ => ?_⟩
  have hfA : f ∈ z.A := hz f (by simp)
  have hHmono_2 : f⁻¹ ∈ z.A := hz f⁻¹ (by simp)
  have hDA : ∀ i, Φ.D i f ∈ z.A := fun i => hz _ (by simp)
  have hxA : ∀ l, x l ∈ z.A := fun l => hz _ (by simp)
  have hfz : z.val f ≠ 0 := valuationNeZero z hfA hHmono_2 hs
  have hRA : ((R : ℕ) : K) ∈ z.A := natCast_mem z.A R
  have hτ : ∀ i, aeval x (τ (some i)) = (R : K) * Φ.D i f := by
    intro i
    simp only [τ, Option.elim_some, map_mul, aeval_C, map_natCast, hδ, f]
  have hg : ∀ i, z.val (aeval x (τ (some i))) = (R : F) * z.val (Φ.D i f) := by
    intro i
    rw [hτ, algebraMapInProof_2 z hRA (hDA i), padicValNatIdentity]
  have hinv : z.val f⁻¹ = (z.val f)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← algebraMapInProof_2 z hfA hHmono_2, mul_inv_cancel₀ hs, valuationEqOne])
  have hDistStrictBound : ∀ i, z.val (Φ.D i f / f) = z.val (Φ.D i f) / z.val f := by
    intro i
    rw [div_eq_mul_inv, algebraMapInProof_2 z (hDA i) hHmono_2, hinv, div_eq_mul_inv]
  have key : ∀ w ∈ T, ∃ c : Option {i : Fin Φ.n // Φ.D i f ≠ 0},
      -Real.log (w (z.val f)) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤
        -Real.log (⨆ j, w (z.val (aeval x (τ j)))) +
          (Real.log (w (c.elim 1 fun β => z.val (Φ.D β.1 f / f))) -
            if ∃ _ : Unit, w (c.elim 1 fun _ => z.val f) ≠ 1 then
              Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro w hw
    have hP : ∀ i, z.val (aeval x (τ (some i))) ≠ 0 → Φ.D i f ≠ 0 := by
      intro i hgi hD
      apply hgi
      rw [hg, hD, valueEqZero_2, mul_zero]
    have hg1 : ∀ i, w (z.val (aeval x (τ (some i)))) ≤ 1 := by
      intro i
      rw [(mvPolynomialIdentity_3 z hk hxA _).2]
      refine evalLeOne_4 w _ _ _ (fun m => ?_) fun l => hT w hw l
      simp only [τ, Option.elim_some, coeff_C_mul]
      refine CorollariesLogCotangentCondition.oneBound_25 w ?_
      exact (houseCoeff i m).map (z.φ.comp ((algebraMap k K).codRestrict z.A hk)).toIntAlgHom
    have hgd : ∀ i, w (z.val (aeval x (τ (some i)))) ≤ w (z.val (Φ.D i f)) := by
      intro i
      rw [hg, map_mul]
      have hw1 : w (R : F) ≤ 1 := CorollariesLogCotangentCondition.oneBound_25 w
        (by simpa using isIntegral_algebraMap (R := ℤ) (A := F) (x := (R : ℤ)))
      exact mul_le_of_le_one_left (apply_nonneg w _) hw1
    obtain ⟨c, hc⟩ := logBound_321 w (fun i => Φ.D i f ≠ 0) (z.val f) hfz
      (fun i => z.val (aeval x (τ (some i)))) (fun i => z.val (Φ.D i f)) hP hg1 hgd
      (Ideal.absNorm w.maximalIdeal.asIdeal) (Real.log_natCast_nonneg _)
    refine ⟨c, ?_⟩
    have e1 : (fun j => w (z.val (aeval x (τ j)))) =
        fun j : Option (Fin Φ.n) => w (j.elim (z.val f) fun i => z.val (aeval x (τ (some i)))) := by
      funext j
      cases j <;> rfl
    have e2 : (c.elim 1 fun β => z.val (Φ.D β.1 f / f)) = c.elim 1 fun β => z.val (Φ.D β.1 f) / z.val f := by
      cases c <;> simp [hDistStrictBound]
    rw [e1, e2]
    exact hc
  choose! c hc using key
  refine ⟨_, ⟨_, _, ⟨T, hT, rfl⟩, ⟨fun _ => none, fun w => if w ∈ T then c w else none, rfl⟩, le_rfl⟩, ?_⟩
  simp only [zero_mul, add_zero]
  rw [ht, arithmeticEqLog_5 _ _ (by simp) (by simp) T _ fun w hw => by simp [hw], ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun w hw => by simpa only [hw, if_true] using hc w hw

end Corollaries.LogCotangent
