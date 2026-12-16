import P.EllipticTranscendence.NonstandardPointCounting.ZetaToContinuousLinearMap

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SiegelModularVarieties.CountImpl.LstSubgroupCondition

noncomputable section

open Filter Topology Matrix UnlikelyIntersections.F UnlikelyIntersections.ModelPointCounting SiegelModularVarieties.CountImpl.subringInProof_4

theorem normLeCard_14 {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℂ) (x : ℝ) (hx : 0 ≤ x)
    (hA : ∀ i j, ‖A i j‖ ≤ x) (v : n → ℂ) : ‖A *ᵥ v‖ ≤ Fintype.card n * x * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  calc ‖(A *ᵥ v) i‖ = ‖∑ j, A i j * v j‖ := rfl
    _ ≤ ∑ j, ‖A i j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : n, x * ‖v‖ := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]
        exact mul_le_mul (hA i j) (norm_le_pi_norm v j) (norm_nonneg _) hx
    _ = _ := by simp [mul_assoc]

def countableMvPolynomial {K : ℕ} {κ : Type} (A : κ → Fin K → ℤ) : Matrix κ (Fin K) ℂ := Matrix.of fun a j => (A a j : ℂ)

theorem algebraMapIdentity_21 {K : ℕ} {κ : Type} (A : κ → Fin K → ℤ) (s : Fin K → ℂ) : natDegreeNeEval A s = countableMvPolynomial A *ᵥ s := rfl

theorem normLeFactorial_9 {κ : Type} [Fintype κ] {ℓ : ℕ} (G : κ → Fin ℓ → ℤ) (x : ℝ) (hx : 1 ≤ x)
    (hG : ∀ k i, |(G k i : ℝ)| ≤ x) (hinj : ∀ E, natDegreeNeEval G E = 0 → E = 0) (E : Fin ℓ → ℂ) :
    ‖E‖ ≤ (ℓ * ℓ.factorial * (Fintype.card κ + 1) ^ ℓ * Fintype.card κ) * x ^ (2 * ℓ + 1) *
      ‖natDegreeNeEval G E‖ := by
  classical
  let ContainsSpecialLinearPrimeCondition : Matrix κ (Fin ℓ) ℤ := Matrix.of G
  have hdetImpl : (ContainsSpecialLinearPrimeConditionᵀ * ContainsSpecialLinearPrimeCondition).det ≠ 0 := by
    intro h0
    obtain ⟨v, hvImpl, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have h1 : (ContainsSpecialLinearPrimeCondition *ᵥ v) ⬝ᵥ (ContainsSpecialLinearPrimeCondition *ᵥ v) = 0 := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec, hz,
        dotProduct_zero]
    have h2 := dotProduct_self_eq_zero.1 h1
    have h3 := hinj (fun i => (v i : ℂ)) (by
      funext k
      have : ∑ j, G k j * v j = 0 := congrFun h2 k
      show ∑ j, (G k j : ℂ) * (v j : ℂ) = 0
      exact_mod_cast this)
    apply hvImpl
    funext i
    have : (v i : ℂ) = 0 := congrFun h3 i
    exact_mod_cast this
  set H : Matrix (Fin ℓ) (Fin ℓ) ℂ := (countableMvPolynomial G)ᵀ * countableMvPolynomial G with hH
  have differentiableOnBall_4 : H.det = (((ContainsSpecialLinearPrimeConditionᵀ * ContainsSpecialLinearPrimeCondition).det : ℤ) : ℂ) := by
    rw [Int.cast_det]
    congr 1
    ext i j
    simp [hH, countableMvPolynomial, ContainsSpecialLinearPrimeCondition, Matrix.mul_apply]
  have hd1Impl : 1 ≤ ‖H.det‖ := by
    rw [differentiableOnBall_4, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hdetImpl
  have hCoeffMemSubring : ∀ k i, ‖countableMvPolynomial G k i‖ ≤ x := fun k i => by
    simpa [countableMvPolynomial, Complex.norm_intCast] using hG k i
  set y : ℝ := (Fintype.card κ + 1) * x ^ 2 with hy
  have hx2 : 1 ≤ x ^ 2 := one_le_pow₀ hx
  have hc0 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have hy1 : 1 ≤ y := by nlinarith
  have hHe : ∀ i j, ‖H i j‖ ≤ y := by
    intro i j
    calc ‖H i j‖ = ‖∑ k, countableMvPolynomial G k i * countableMvPolynomial G k j‖ := by simp [hH, Matrix.mul_apply]
      _ ≤ ∑ k, ‖countableMvPolynomial G k i * countableMvPolynomial G k j‖ := norm_sum_le _ _
      _ ≤ ∑ _k : κ, x * x := Finset.sum_le_sum fun k _ => by
          rw [norm_mul]
          exact mul_le_mul (hCoeffMemSubring k i) (hCoeffMemSubring k j) (norm_nonneg _) (by linarith)
      _ = Fintype.card κ * x ^ 2 := by simp [sq]
      _ ≤ y := by nlinarith
  have hadj : ∀ i j, ‖H.adjugate i j‖ ≤ ℓ.factorial * y ^ ℓ := by
    intro i j
    rw [Matrix.adjugate_apply]
    have := Matrix.det_le (A := H.updateRow j (Pi.single i 1))
      (abv := NormedField.toAbsoluteValue ℂ) (x := y) (fun a b => by
        show ‖H.updateRow j (Pi.single i 1) a b‖ ≤ y
        rw [Matrix.updateRow_apply]
        split_ifs
        · rw [Pi.single_apply]
          split_ifs
          · simpa using hy1
          · simp only [norm_zero]
            linarith
        · exact hHe a b)
    rw [Fintype.card_fin, nsmul_eq_mul] at this
    exact this
  have e : H.det • E = H.adjugate *ᵥ ((countableMvPolynomial G)ᵀ *ᵥ natDegreeNeEval G E) := by
    rw [algebraMapIdentity_21, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← hH,
      Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have b1Impl := normLeCard_14 H.adjugate _ (by positivity) hadj ((countableMvPolynomial G)ᵀ *ᵥ natDegreeNeEval G E)
  have b2Impl := normLeCard_14 (countableMvPolynomial G)ᵀ x (by linarith) (fun i k => hCoeffMemSubring k i) (natDegreeNeEval G E)
  rw [← e, norm_smul, Fintype.card_fin] at b1Impl
  calc ‖E‖ ≤ ‖H.det‖ * ‖E‖ := le_mul_of_one_le_left (norm_nonneg _) hd1Impl
    _ ≤ ℓ * (ℓ.factorial * y ^ ℓ) * (Fintype.card κ * x * ‖natDegreeNeEval G E‖) :=
        b1Impl.trans (mul_le_mul_of_nonneg_left b2Impl (by positivity))
    _ = _ := by rw [hy, mul_pow, ← pow_mul]; ring

theorem denLeNum_2 (κ : Type) [Fintype κ] {K ℓ : ℕ} (κ' : Fin K → Fin ℓ → ℚ) :
    ∃ (c : ℝ) (n : ℕ), 0 ≤ c ∧ ∀ (A : κ → Fin K → ℤ) (T : ℝ), 1 ≤ T → (∀ k j, |(A k j : ℝ)| ≤ T) →
      (∀ E, natDegreeNeEval A (canonicalHeights_3 κ' E) = 0 → E = 0) → ∀ E, ‖E‖ ≤ c * T ^ n * ‖natDegreeNeEval A (canonicalHeights_3 κ' E)‖ := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun p : Fin K × Fin ℓ => κ' p.1 p.2)
  choose k hk using hb
  have hb0Impl : ((b : ℤ) : ℂ) ≠ 0 := by exact_mod_cast nonZeroDivisors.coe_ne_zero b
  have hk' : ∀ j i, (k (j, i) : ℂ) = ((b : ℤ) : ℂ) * (κ' j i : ℂ) := by
    intro j i
    have := hk (j, i)
    simp only [algebraMap_int_eq, eq_intCast, zsmul_eq_mul] at this
    exact_mod_cast this
  set s : ℝ := 1 + ∑ p, |(k p : ℝ)| with hs
  have hs1 : 1 ≤ s := by
    have : 0 ≤ ∑ p, |(k p : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  refine ⟨(ℓ * ℓ.factorial * (Fintype.card κ + 1) ^ ℓ * Fintype.card κ) * s ^ (2 * ℓ + 1) *
    ‖((b : ℤ) : ℂ)‖, 2 * ℓ + 1, by positivity, fun A T hT hA hinj E => ?_⟩
  let G : κ → Fin ℓ → ℤ := fun a i => ∑ j, A a j * k (j, i)
  have hG : ∀ E, natDegreeNeEval G E = ((b : ℤ) : ℂ) • natDegreeNeEval A (canonicalHeights_3 κ' E) := by
    intro E
    funext a
    simp only [natDegreeNeEval, G, canonicalHeightsEqSym, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, hk',
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have h := normLeFactorial_9 G (s * T) (one_le_mul_of_one_le_of_one_le hs1 hT) (by
    intro a i
    simp only [G, Int.cast_sum, Int.cast_mul]
    calc |∑ j, (A a j : ℝ) * (k (j, i) : ℝ)| ≤ ∑ j, |(A a j : ℝ) * (k (j, i) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, (∑ i', |(k (j, i') : ℝ)|) * T := Finset.sum_le_sum fun j _ => by
          rw [abs_mul, mul_comm]
          exact mul_le_mul (Finset.single_le_sum (f := fun i' => |(k (j, i') : ℝ)|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ i)) (hA a j) (abs_nonneg _)
            (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      _ = (∑ p, |(k p : ℝ)|) * T := by rw [← Finset.sum_mul, Fintype.sum_prod_type]
      _ ≤ s * T := by nlinarith) (fun E hE => hinj E (by
    rw [hG] at hE
    exact (smul_eq_zero.1 hE).resolve_left hb0Impl)) E
  rw [hG, norm_smul, mul_pow] at h
  refine h.trans_eq (by ring)

theorem subIdentity_300 {r : ℕ} (e : Fin (r + 1) → ℂ) (he : e ≠ 0) :
    ∃ (B : (Fin (r + 1) → ℂ) →ₗ[ℂ] (Fin r → ℂ)) (ρ : (Fin r → ℂ) →ₗ[ℂ] (Fin (r + 1) → ℂ)),
      ∀ E, ∃ t : ℂ, t • e = E - ρ (B E) := by
  have h1 := Submodule.finrank_quotient_add_finrank (Submodule.span ℂ {e})
  rw [finrank_span_singleton he, Module.finrank_fin_fun] at h1
  let φ : ((Fin (r + 1) → ℂ) ⧸ Submodule.span ℂ {e}) ≃ₗ[ℂ] (Fin r → ℂ) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun]; omega)
  obtain ⟨ρ, hρ⟩ := (φ.toLinearMap.comp (Submodule.mkQ _)).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (φ.surjective.comp (Submodule.mkQ_surjective _)))
  refine ⟨φ.toLinearMap.comp (Submodule.mkQ _), ρ, fun E => Submodule.mem_span_singleton.1 ?_⟩
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
  apply φ.injective
  have := LinearMap.congr_fun hρ ((φ.toLinearMap.comp (Submodule.mkQ _)) E)
  rw [map_sub, map_sub, map_zero, sub_eq_zero]
  exact this.symm

theorem neLinearMapEq {E F : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (B : E →ₗ[ℂ] F) (ρ : F →ₗ[ℂ] E) (b : ℝ) (hb : 0 < b) (x : E) :
    ((b : ℂ) • ρ) (((b : ℂ)⁻¹ • B) x) = ρ (B x) := by
  have : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, smul_smul, mul_inv_cancel₀ this, one_smul]

theorem addLePow_5 {r : ℕ} (w : Fin r → ℂ) (b : ℝ) (hb : 0 < b) (h : ‖w‖ ≤ b) :
    ‖(b : ℂ)⁻¹ • w‖ ≤ 1 := by
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb,
    inv_mul_le_iff₀ hb, mul_one]
  exact h

theorem sizeBound_3 {α : Type} (S : Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    0 < 1 + ∑ x ∈ S, f x ∧ ∀ x ∈ S, f x ≤ 1 + ∑ x ∈ S, f x := by
  have h0 : 0 ≤ ∑ x ∈ S, f x := Finset.sum_nonneg fun x _ => hf x
  exact ⟨by linarith, fun x hx => by
    linarith [Finset.single_le_sum (f := f) (fun x _ => hf x) hx]⟩

theorem sizeBoundCanonicalHeights {K : ℕ} {ι L : Type} (T : ℕ → ℝ) (S : SequenceOfBlowups_2 K 0)
    (subsemiringMvPolynomial : ℕ → L → MvPolynomial (ι ⊕ Fin K) ℂ) : RealZMODConditionCondition T S subsemiringMvPolynomial False := by
  intro s' ℓ μ μ' κ κ' _ _
  have hb := fun m => sizeBound_3 (S m) (fun x => ‖canonicalHeights_3 μ' x.1‖) fun _ => norm_nonneg _
  refine ⟨ℓ, fun m => ((1 + ∑ x ∈ S m, ‖canonicalHeights_3 μ' x.1‖ : ℝ) : ℂ)⁻¹ • LinearMap.id,
    fun m => ((1 + ∑ x ∈ S m, ‖canonicalHeights_3 μ' x.1‖ : ℝ) : ℂ) • LinearMap.id, le_rfl,
    Eventually.of_forall fun m => ⟨0, fun x hx => ?_⟩,
    Eventually.of_forall fun m d ζ E h => ?_, fun h => h.elim⟩
  · rw [sub_zero]
    exact addLePow_5 _ _ (hb m).1 ((hb m).2 x hx)
  · rw [neLinearMapEq _ _ _ (hb m).1]
    simpa using h

theorem hyperfilterCanonicalHeights {K : ℕ} {ι L infinitePlaceInProof : Type} [Fintype infinitePlaceInProof] (T : ℕ → ℝ) (hT : UnlikelyIntersections.GL.submoduleInProof_26 T) (S : SequenceOfBlowups_2 K 0)
    (subsemiringMvPolynomial : ℕ → L → MvPolynomial (ι ⊕ Fin K) ℂ) (A : ℕ → infinitePlaceInProof → Fin K → ℤ)
    (hA : ∀ᶠ m in filterInProof_5, (∀ k j, |(A m k j : ℝ)| ≤ T m) ∧
      (∀ d s ζ, natDegreeNeEval (A m) s = 0 → ValuationSubmonoidCondition (subsemiringMvPolynomial m) d ζ → ValuationSubmonoidCondition (subsemiringMvPolynomial m) d (ζ + s)) ∧
      ∀ x ∈ S m, ‖natDegreeNeEval (A m) x.1‖ ≤ T m) : RealZMODConditionCondition T S subsemiringMvPolynomial True := by
  classical
  intro s' ℓ μ μ' κ κ' hdec ⟨C, hC⟩
  rcases (hyperfilter ℕ).em (fun m => ∀ E, natDegreeNeEval (A m) (canonicalHeights_3 κ' E) = 0 → E = 0) with h | h
  · obtain ⟨c, n, hc, hb⟩ := denLeNum_2 infinitePlaceInProof κ'
    have hPowEqPolynomial : ∀ m, 0 < T m ^ (n + 3) := fun m => pow_pos (by linarith [hT.2 m]) _
    set N := ‖LinearMap.toContinuousLinearMap (canonicalHeights_3 κ)‖ with hN
    have inlInr : 0 ≤ N := norm_nonneg _
    refine ⟨ℓ, fun m => ((T m ^ (n + 3) : ℝ) : ℂ)⁻¹ • LinearMap.id,
      fun m => ((T m ^ (n + 3) : ℝ) : ℂ) • LinearMap.id, le_rfl, ?_,
      Eventually.of_forall fun m d ζ E h => ?_, fun _ _ => ⟨((n + 3 : ℕ) : ℝ),
        Eventually.of_forall fun m E => ?_⟩⟩
    · filter_upwards [h, hA, hC, hT.1.eventually_ge_atTop (c * (2 + K * (N * (2 * |C|))))]
        with m h1 h2 ⟨c0, h3⟩ h4
      by_cases hn : (S m).Nonempty
      swap
      · exact ⟨0, fun x hx => absurd ⟨x, hx⟩ hn⟩
      obtain ⟨x', hx'⟩ := hn
      refine ⟨_, fun x hx => by
        rw [← map_sub _ (canonicalHeights_3 μ' x.1) (canonicalHeights_3 μ' x'.1)]
        refine addLePow_5 _ _ (hPowEqPolynomial m) ?_
        have coefficientNormInProof := hT.2 m
        have hT0Impl : 0 ≤ T m := by linarith
        have b0Impl := hb (A m) (T m) coefficientNormInProof h2.1 h1 (canonicalHeights_3 μ' x.1 - canonicalHeights_3 μ' x'.1)
        have e : natDegreeNeEval (A m) (canonicalHeights_3 κ' (canonicalHeights_3 μ' x.1 - canonicalHeights_3 μ' x'.1)) = natDegreeNeEval (A m) x.1 - natDegreeNeEval (A m) x'.1 -
            countableMvPolynomial (A m) *ᵥ canonicalHeights_3 κ (canonicalHeights_3 μ x.1 - c0 - (canonicalHeights_3 μ x'.1 - c0)) := by
          simp only [algebraMapIdentity_21, ← Matrix.mulVec_sub]
          congr 1
          have e1 := hdec x.1
          have e2 := hdec x'.1
          simp only [map_sub]
          rw [← eq_sub_iff_add_eq'] at e1 e2
          rw [e1, e2]
          abel
        have b1Impl : ‖canonicalHeights_3 μ x.1 - c0 - (canonicalHeights_3 μ x'.1 - c0)‖ ≤ 2 * |C| * T m := by
          have := (norm_sub_le _ _).trans (add_le_add (h3 x hx) (h3 x' hx'))
          nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) hT0Impl]
        have b2Impl : ‖canonicalHeights_3 κ (canonicalHeights_3 μ x.1 - c0 - (canonicalHeights_3 μ x'.1 - c0))‖ ≤ N * (2 * |C| * T m) :=
          ((LinearMap.toContinuousLinearMap (canonicalHeights_3 κ)).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left b1Impl inlInr)
        have b3Impl := (normLeCard_14 (countableMvPolynomial (A m)) (T m) hT0Impl (fun k j => by
          simpa [countableMvPolynomial, Complex.norm_intCast] using h2.1 k j) _).trans
          (mul_le_mul_of_nonneg_left b2Impl (by positivity))
        rw [Fintype.card_fin] at b3Impl
        have b4Impl : ‖natDegreeNeEval (A m) (canonicalHeights_3 κ' (canonicalHeights_3 μ' x.1 - canonicalHeights_3 μ' x'.1))‖ ≤
            (2 + K * (N * (2 * |C|))) * T m ^ 2 := by
          rw [e]
          have := (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
            (add_le_add (h2.2.2 x hx) (h2.2.2 x' hx'))) b3Impl)
          nlinarith
        calc ‖canonicalHeights_3 μ' x.1 - canonicalHeights_3 μ' x'.1‖ ≤ c * T m ^ n * ((2 + K * (N * (2 * |C|))) * T m ^ 2) :=
              b0Impl.trans (mul_le_mul_of_nonneg_left b4Impl (by positivity))
          _ = c * (2 + K * (N * (2 * |C|))) * T m ^ (n + 2) := by ring
          _ ≤ T m * T m ^ (n + 2) := mul_le_mul_of_nonneg_right h4 (by positivity)
          _ = T m ^ (n + 3) := by ring⟩
    · rw [neLinearMapEq _ _ _ (hPowEqPolynomial m)]
      simpa using h
    · rw [Real.rpow_natCast]
      show ‖E‖ ≤ _ * ‖((T m ^ (n + 3) : ℝ) : ℂ)⁻¹ • E‖
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hPowEqPolynomial m),
        mul_inv_cancel_left₀ (hPowEqPolynomial m).ne']
  · obtain _ | r := ℓ
    · obtain ⟨m, hm⟩ := h.exists
      exact absurd (fun E _ => Subsingleton.elim _ _) hm
    have key : ∀ m, ∃ (B : (Fin (r + 1) → ℂ) →ₗ[ℂ] (Fin r → ℂ))
        (ρ : (Fin r → ℂ) →ₗ[ℂ] (Fin (r + 1) → ℂ)), (¬ ∀ E, natDegreeNeEval (A m) (canonicalHeights_3 κ' E) = 0 → E = 0) →
        ∀ E, natDegreeNeEval (A m) (canonicalHeights_3 κ' (E - ρ (B E))) = 0 := by
      intro m
      by_cases hm : ∀ E, natDegreeNeEval (A m) (canonicalHeights_3 κ' E) = 0 → E = 0
      · exact ⟨0, 0, fun h => absurd hm h⟩
      obtain ⟨e, he⟩ := not_forall.1 hm
      obtain ⟨he1, he2Impl⟩ := Classical.not_imp.1 he
      obtain ⟨B, ρ, hB⟩ := subIdentity_300 e he2Impl
      refine ⟨B, ρ, fun _ E => ?_⟩
      obtain ⟨t, ht⟩ := hB E
      rw [← ht, map_smul, algebraMapIdentity_21, Matrix.mulVec_smul, ← algebraMapIdentity_21, he1, smul_zero]
    choose B ρ hB using key
    have hb := fun m => sizeBound_3 (S m) (fun x => ‖B m (canonicalHeights_3 μ' x.1)‖) fun _ => norm_nonneg _
    refine ⟨r, fun m => ((1 + ∑ x ∈ S m, ‖B m (canonicalHeights_3 μ' x.1)‖ : ℝ) : ℂ)⁻¹ • B m,
      fun m => ((1 + ∑ x ∈ S m, ‖B m (canonicalHeights_3 μ' x.1)‖ : ℝ) : ℂ) • ρ m, Nat.le_succ r,
      Eventually.of_forall fun m => ⟨0, fun x hx => ?_⟩, ?_, fun _ h => absurd h (by omega)⟩
    · rw [sub_zero]
      exact addLePow_5 _ _ (hb m).1 ((hb m).2 x hx)
    · filter_upwards [h, hA] with m h1 h2 d ζ E h3
      rw [neLinearMapEq _ _ _ (hb m).1]
      exact h2.2.1 _ _ _ (hB m h1 E) h3

theorem subgroupFrameHS : UnlikelyIntersections.ModelPointCounting.ModelSequenceOfBlowupsCondition_2 :=
  subgroupInProof_44 UnlikelyIntersections.GL.HyperfilterLeCofiniteTendstoAtTopTheory.sequenceOfBlowupsContainsSpecial HBoundVarsBindTheory.frameHS_2 HBoundVarsBindTheory.frameHS_5 HBoundVarsBindTheory.subgroupInProof_38
    SumUpdateAddSupportUpdateZeroTheory.frameHS_3 SumUpdateAddSupportUpdateZeroTheory.frameHS_4 SumUpdateAddSupportUpdateZeroTheory.hcardMvPolynomial_2 HBoundVarsBindTheory.frameHS
    HBoundVarsBindTheory.frameHS_6 SumUpdateAddSupportUpdateZeroTheory.decayLogSubgroup SumUpdateAddSupportUpdateZeroTheory.submoduleIdentityLie

section
variable {K : ℕ} {ι L α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
  (F : α → (Fin K → ℂ) → ℂ) (subringMvPolynomial : ℕ → Finset (Fin K → ℂ)) (v : ℕ → (Fin K → ℂ) → ι → ℤ)
  (a : ℕ → β → α → ℂ) (R : ℕ → L → MvPolynomial (ι ⊕ Fin K) ℂ)

abbrev M1Impl : ModelInProof where
  K := K
  ι := ι
  L := L
  subalgebraInProof_9 m d ζ := MvPolynomialTotalDegreeCondition_2 F (a m) ζ ∧ ValuationSubmonoidCondition (R m) d ζ
  TwoFamGenSymData m d ζ := ζ ∈ subringMvPolynomial m ∧ (∃ p' ∈ subringMvPolynomial m, d = v m p') ∧ ValuationSubmonoidCondition (R m) (matrixInProof_81 d) ζ
  R l m ζ := MvPolynomial.bind₁ (Sum.elim MvPolynomial.X fun j => MvPolynomial.C (ζ j)) (R m l)

def mvPolynomialEmpty_4 (d : ℕ → ι → ℤ) (m : ℕ) (l : L) : MvPolynomial (Empty ⊕ Fin K) ℂ :=
  MvPolynomial.bind₁ (Sum.elim (fun e => MvPolynomial.C (matrixInProof_81 (d m) e))
    fun j => MvPolynomial.X (Sum.inr j)) (R m l)

abbrev modelInProof_2 (d : ℕ → ι → ℤ) : ModelInProof where
  K := K
  ι := Empty
  L := Empty
  subalgebraInProof_9 m d' ζ := MvPolynomialTotalDegreeCondition_2 F (a m) ζ ∧ ValuationSubmonoidCondition (mvPolynomialEmpty_4 R d m) d' ζ
  TwoFamGenSymData m _ ζ := (M1Impl F subringMvPolynomial v a R).TwoFamGenSymData m (d m) ζ
  R l _ _ := l.elim

omit [Fintype ι] [DecidableEq ι] in
theorem matrixIff_45 (d : ℕ → ι → ℤ) (m : ℕ) (d' : Empty → ℂ) (ζ : Fin K → ℂ) :
    ValuationSubmonoidCondition (mvPolynomialEmpty_4 R d m) d' ζ ↔ ValuationSubmonoidCondition (R m) (matrixInProof_81 (d m)) ζ := by
  refine forall_congr' fun l => ?_
  rw [mvPolynomialEmpty_4, HBoundVarsBindTheory.mvPolynomialIdentity_148]
  have : (fun i => MvPolynomial.eval (Sum.elim d' ζ) (Sum.elim (fun e => MvPolynomial.C (matrixInProof_81 (d m) e))
      (fun j => MvPolynomial.X (Sum.inr j)) i)) = Sum.elim (matrixInProof_81 (d m)) ζ := by
    funext i
    rcases i with e | j <;> simp
  rw [this]

theorem relEqENNReal_3 (m : ℕ) (d : ι → ℂ) (ζ : Fin K → ℂ) :
    (∀ l, MvPolynomial.eval d ((M1Impl F subringMvPolynomial v a R).R l m ζ) = 0) ↔ ValuationSubmonoidCondition (R m) d ζ := by
  refine forall_congr' fun l => ?_
  show MvPolynomial.eval d (MvPolynomial.bind₁ _ (R m l)) = 0 ↔ _
  rw [HBoundVarsBindTheory.mvPolynomialIdentity_148]
  have : (fun i => MvPolynomial.eval d (Sum.elim MvPolynomial.X (fun j => MvPolynomial.C (ζ j)) i)) =
      Sum.elim d ζ := by
    funext i
    rcases i with e | j <;> simp
  rw [this]

theorem sMemEval [Fintype L] [Fintype β] (κ : Type) [Fintype κ] (𝔉 : Set (Fin K → ℂ)) (c : ℝ) (δ : ℕ)
    (monotoneInProof_94 : ∀ ζ ∈ 𝔉, ∀ j, 0 ≤ (ζ j).im ∧ |(ζ j).re| ≤ c)
    (hF : ∀ q ∈ closure (ofRealIdentity_5 '' 𝔉), ∀ i, AnalyticAt ℂ (F i) q) (T : ℕ → ℝ) (hT : UnlikelyIntersections.GL.submoduleInProof_26 T)
    (hdegImpl : ∀ m l, (R m l).totalDegree ≤ δ)
    (hptImpl : ∀ m, ∀ p ∈ subringMvPolynomial m, p ∈ 𝔉 ∧ MvPolynomialTotalDegreeCondition_2 F (a m) p ∧ ∀ e, |(v m p e : ℝ)| ≤ T m)
    (hA : ∀ m, ∀ p' ∈ subringMvPolynomial m, ∃ A : κ → Fin K → ℤ, (∀ k j, |(A k j : ℝ)| ≤ T m) ∧
      (∀ s ζ, natDegreeNeEval A s = 0 → ValuationSubmonoidCondition (R m) (matrixInProof_81 (v m p')) ζ → ValuationSubmonoidCondition (R m) (matrixInProof_81 (v m p')) (ζ + s)) ∧
      ∀ p ∈ subringMvPolynomial m, ValuationSubmonoidCondition (R m) (matrixInProof_81 (v m p')) p → ‖natDegreeNeEval A p‖ ≤ T m)
    (S : SequenceOfBlowups_2 K 0) (g : ZetaCarrier_2 (M1Impl F subringMvPolynomial v a R)) (hR : D.SubringCondition_2 (M1Impl F subringMvPolynomial v a R) S g) (hB : ContainsSpecialLinearImpl T S) :
    False := by
  classical
  refine D.algebraMapIdentity_4 (M1Impl F subringMvPolynomial v a R) T ⟨fun m d ζ h => (relEqENNReal_3 F subringMvPolynomial v a R m d ζ).2 h.2,
    fun m d d' ζ ζ' h h' hr => ⟨h.1, h'.2.1, (relEqENNReal_3 F subringMvPolynomial v a R m _ ζ).1 hr⟩⟩ ?_ ?_ S g hT hR hB
  · intro S g _ hR hB hM Pm δ' hd hP
    obtain ⟨S', frameInProof, h1, h2, h3, -⟩ := filterLeFrame (M1Impl F subringMvPolynomial v a R) T S g hT hB hM F a 𝔉 c R δ monotoneInProof_94 hF
      hdegImpl (fun _ _ _ => Iff.rfl) (subringInProof_65 hR fun m x h => by
        obtain ⟨⟨h1, ⟨p', hp', h2⟩, h3⟩, -⟩ := h
        refine ⟨(hptImpl m _ h1).1, ⟨(hptImpl m _ h1).2.1, h3⟩, ?_⟩
        rw [h2]
        exact (hptImpl m _ hp').2.2) False (sizeBoundCanonicalHeights T S R) Pm δ' hd hP
    exact ⟨S', frameInProof, h1, h2, h3⟩
  · intro S g hR hB hC
    obtain ⟨d, hd⟩ : ∃ d : ℕ → ι → ℤ, ∀ᶠ m in filterInProof_5, ∀ x ∈ S m, g m x = d m := Filter.Eventually.choice hC
    have key : ∀ m, ∃ A : κ → Fin K → ℤ, (∃ p' ∈ subringMvPolynomial m, d m = v m p') →
        (∀ k j, |(A k j : ℝ)| ≤ T m) ∧
        (∀ s ζ, natDegreeNeEval A s = 0 → ValuationSubmonoidCondition (R m) (matrixInProof_81 (d m)) ζ → ValuationSubmonoidCondition (R m) (matrixInProof_81 (d m)) (ζ + s)) ∧
        ∀ p ∈ subringMvPolynomial m, ValuationSubmonoidCondition (R m) (matrixInProof_81 (d m)) p → ‖natDegreeNeEval A p‖ ≤ T m := by
      intro m
      by_cases h : ∃ p' ∈ subringMvPolynomial m, d m = v m p'
      · obtain ⟨p', hp', e⟩ := h
        obtain ⟨A, hA'⟩ := hA m p' hp'
        exact ⟨A, fun _ => e ▸ hA'⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose A hA' using key
    refine subgroupFrameHS (modelInProof_2 F subringMvPolynomial v a R d) T ⟨fun l => l.elim, fun _ _ _ _ l => l.elim,
      fun _ _ _ _ _ h _ _ => h⟩ UnlikelyIntersections.ArithmeticCondition_6.unfoldENNRealTendstoHcont_2 UnlikelyIntersections.B.ComputableSizedCondition.mvPolynomialAlgebraMap_2
      UnlikelyIntersections.F.FderivZeroOfNotDifferentiableAtTheory.tendstoFilter_3 UnlikelyIntersections.F.FderivZeroOfNotDifferentiableAtTheory.cardInProof_39 ?_ S (fun _ _ e => e.elim) hT ?_ hB
    · intro S g _ hR hB hM Pm δ' hd hP
      obtain ⟨S', frameInProof, h1, h2, h3, h4⟩ := filterLeFrame (modelInProof_2 F subringMvPolynomial v a R d) T S g hT hB hM F a 𝔉 c
        (mvPolynomialEmpty_4 R d) δ monotoneInProof_94 hF (fun m l => (HBoundVarsBindTheory.mvPolynomialLeTotalDegree_5 _ (by
          rintro (e | j)
          · simp
          · simp) _).trans (hdegImpl m l)) (fun _ _ _ => Iff.rfl) (subringInProof_65 hR fun m x h =>
          ⟨(hptImpl m _ h.1.1).1, ⟨(hptImpl m _ h.1.1).2.1, (matrixIff_45 R d m _ _).2 h.1.2.2⟩,
            fun e => e.elim⟩) True (hyperfilterCanonicalHeights T hT S _ A (by
          filter_upwards [hR, SumUpdateAddSupportUpdateZeroTheory.filterInProof_21 hT hB] with m h1 ⟨x, hx⟩
          obtain ⟨a1, a2, a3⟩ := hA' m (h1 x hx).1.2.1
          refine ⟨a1, fun d' s ζ hs h => (matrixIff_45 R d m _ _).2 (a2 s ζ hs ((matrixIff_45 R d m _ _).1 h)),
            fun y hy => a3 _ (h1 y hy).1.1 (h1 y hy).1.2.2⟩)) Pm δ' hd hP
      exact ⟨S', frameInProof, h1, h2, h3.inj, h3.base, h3.frameInProof_30, h3.hSubringIdentity, h3.hFrameEqMvPolynomial, h3.hFrameEqToC,
        h3.hFrameIdentity_2, h3.injectiveFrame, h3.hFrameIdentity, h3.filterFrame, h3.derivativeEqCoeff, h3.maxIdentity_2, h3.hFrameNotMem, h3.hFrameBound,
        h3.hFrameIdentity_3, h4 trivial, h3.encode, h3.normLePadicAlgCl⟩
    · filter_upwards [hR, hd] with m h1 h2 x hx
      have h3 : (M1Impl F subringMvPolynomial v a R).TwoFamGenSymData m (d m) x.1 := h2 x hx ▸ (h1 x hx).1
      refine ⟨h3, fun ⟨d', ζ, _, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow, _⟩ => (h1 x hx).2 ⟨d m, h3, fun _ => matrixInProof_81 (d m), ζ,
        analyticAt_const, b2Impl, b3Impl, rfl, b4Impl,
        pointSubmoduleLePow.mono fun s hs => ⟨hs.1, (matrixIff_45 R d m _ _).1 hs.2⟩, fun e e' => ?_⟩⟩
      refine ⟨MvPolynomial.X 0 - MvPolynomial.C (matrixInProof_81 (d m) e), ?_, Eventually.of_forall fun s => by simp⟩
      intro h0
      have h1 := congrArg (MvPolynomial.eval (fun _ => matrixInProof_81 (d m) e + 1)) h0
      simp at h1

end

end

end SiegelModularVarieties.CountImpl.LstSubgroupCondition

namespace SiegelModularVarieties.CountImpl

open Filter Topology UnlikelyIntersections.F UnlikelyIntersections.ModelPointCounting

theorem keyNotExists : ClosureAnalyticAtCondition := by
  intro K δ ι L κ α β _ _ _ _ _ F 𝔉 c monotoneInProof_94 hF ε hε
  classical
  by_contra hNeInProof
  have key := fun m : ℕ => not_exists.1 hNeInProof (m : ℝ)
  simp only [not_forall, exists_prop] at key
  choose T subringMvPolynomial v a R coefficientNormInProof hdegImpl hptImpl hA hc hno using key
  let T' : ℕ → ℝ := fun m => max (T m) m
  have hle : ∀ m, T m ≤ T' m := fun m => le_max_left _ _
  let S : SequenceOfBlowups_2 K 0 := fun m => (subringMvPolynomial m).image (fun z => (z, (0 : Fin 0 → ℂ)))
  refine LstSubgroupCondition.sMemEval F subringMvPolynomial v a R κ 𝔉 c δ monotoneInProof_94 hF T' ?_ hdegImpl
    (fun m p hp => ⟨(hptImpl m p hp).1, (hptImpl m p hp).2.1, fun e => ((hptImpl m p hp).2.2.2 e).trans (hle m)⟩)
    (fun m p' hp' => ?_) S (fun m x => v m x.1) ?_ ?_
  · refine ⟨?_, fun m => le_trans (coefficientNormInProof m) (hle m)⟩
    have h1 : Tendsto (fun m : ℕ => (m : ℝ)) filterInProof_5 atTop :=
      tendsto_natCast_atTop_atTop.mono_left
        (hyperfilter_le_cofinite.trans_eq Nat.cofinite_eq_atTop)
    exact tendsto_atTop_mono (fun m => le_max_right _ _) h1
  · obtain ⟨A, h1, h2, h3⟩ := hA m p' hp'
    exact ⟨A, fun k j => (h1 k j).trans (hle m), h2, fun p hp h => (h3 p hp h).trans (hle m)⟩
  · refine Filter.Eventually.of_forall fun m x hx => ?_
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    refine ⟨⟨hz, ⟨z, hz, rfl⟩, (hptImpl m z hz).2.2.1⟩, ?_⟩
    rintro ⟨d₀, ⟨-, ⟨p', hp', rfl⟩, -⟩, hG⟩
    exact hno m ⟨z, hz, p', hp', hG⟩
  · refine ⟨min ε 1, lt_min hε one_pos, ?_⟩
    filter_upwards [HDetHBoundTheory.oneLeM] with m hm
    have hcard : (S m).card = (subringMvPolynomial m).card :=
      Finset.card_image_of_injective _ (fun z w hzw => congrArg Prod.fst hzw)
    rw [hcard]
    have hc' := hc m
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hTe : 1 ≤ T m ^ ε := Real.one_le_rpow (coefficientNormInProof m) hε.le
    rcases le_total (T m) (m : ℝ) with h | h
    · have e : T' m = m := max_eq_right h
      rw [e]
      calc (m : ℝ) ^ min ε 1 ≤ (m : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hm1 (min_le_right _ _)
        _ = m := Real.rpow_one _
        _ ≤ m * T m ^ ε := le_mul_of_one_le_right (by linarith) hTe
        _ ≤ _ := hc'.le
    · have e : T' m = T m := max_eq_left h
      rw [e]
      calc T m ^ min ε 1 ≤ T m ^ ε :=
            Real.rpow_le_rpow_of_exponent_le (coefficientNormInProof m) (min_le_left _ _)
        _ ≤ m * T m ^ ε := le_mul_of_one_le_left (by linarith) hm1
        _ ≤ _ := hc'.le

end SiegelModularVarieties.CountImpl
