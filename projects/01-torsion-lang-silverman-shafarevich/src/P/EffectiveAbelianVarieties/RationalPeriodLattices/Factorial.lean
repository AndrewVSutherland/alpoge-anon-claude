import P.EffectiveAbelianVarieties.TraceHeightBounds.ExistsFinrankFactorial
import P.EffectiveAbelianVarieties.ThetaValueHeights.FinrankBound
import P.EffectiveAbelianVarieties.TraceHeightBounds.EncardLeCard
import P.EffectiveAbelianVarieties.TraceHeightBounds.MulLeRange
import P.EffectiveAbelianVarieties.TraceHeightBounds.LogHeightBound
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.ExistsDotProduct

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K ChartsAndUniformization Height Module

def denseInProof_7 (g k N d : ℕ) : ℕ := 2 * d * (N ^ (2 * g)) ^ d + denseInProof g (2 * k * (d * N ^ 2)) + g

def boundInProof_3 (e : ℕ → ℕ) (N d n : ℕ) : ℕ := (boundInProof e n (formInProof_2 n * d + 1) + n * n) * (d * N ^ 2)

def factorialInProof_58 (g d n c s : ℕ) : ℕ := d * ((formInProof_2 n * d + 1) * (c + (g + 1) * (3 * d * factorialInProof_26 d)) +
  formInProof_2 n * ((4 ^ g + 1) * d + d * factorialInProof_26 d + 1) + s) + ((4 ^ g + 1) * d + d * factorialInProof_26 d)

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} {g k N c r d n : ℕ}

theorem SubgroupRingAutMatrixActionData.MvPolynomialTotalDegreeCondition_7.ringHomLeT (algebraicIndependentIdentity : IsWeightedHomogeneousLogHeightTheory.MvPolynomialCardCondition_3 e C) (mvPolynomialInProof_4 : NumberFieldMatrixCondition_5 g N c) (N₀ : N ≠ 0) (hN : 8 ∣ N)
    {X : SubgroupRingAutMatrixActionData g k ⊤} (sep : X.MvPolynomialTotalDegreeCondition_7 r) (r₀ : r ≠ 0) (hd : d = factorialInProof_15 g k N)
    (hn : n = denseInProof_7 g k N d) (hr : (boundInProof_3 e N d n).factorial ∣ r) : X.isLocalRingIdentity.encard ≤ ((2 * 3 ^ factorialInProof_58 g d n c
      (∑ m ∈ Finset.range (boundInProof e n (formInProof_2 n * d + 1)), C m 1) + 1) ^ n * (k * N * k) ^ (2 * g) : ℕ) := by
  classical
  have even : Even N := even_iff_two_dvd.2 ((by norm_num : 2 ∣ 8).trans hN)
  obtain ⟨L, _, _, _, i, deg, ⟨D⟩⟩ := X.finrankBound_13 N₀ even
  rw [← hd] at deg
  have d₀ : 0 < finrank ℚ L := finrank_pos
  obtain ⟨δ, ω, frame⟩ := existsFinrankFactorial L
  have hF : factorialInProof_26 (finrank ℚ L) ≤ factorialInProof_26 d := by
    unfold factorialInProof_26
    gcongr
  choose a ha using fun m : X.isLocalRingIdentity => QuotientAddGroup.mk_surjective m.1
  choose p hp using D.value
  have point (b) (hb) : IdealSpanCondition i (p b hb) (valuationIdentity_4 N X.Ω ((N : ℝ) • existsEncArr b)) :=
    (hp b hb 1).imp fun _ h => ⟨h.1, (funext (D.valueEqZero_91 · (existsEncArr b))).symm.trans h.2⟩
  have ne (b : ZmultiplesCarrier (Fin g)) (hb : (b : ZmultiplesCarrier (Fin g) ⧸ X.lattice) ∈ X.isLocalRingIdentity) (s) : ∃ l, D.form s l (existsEncArr b) ≠ 0 := by
    obtain ⟨κ, -, h⟩ := point b hb
    obtain ⟨κ', infinitePlaceInProof, h'⟩ := hp b hb s
    obtain ⟨l, hl⟩ := Function.ne_iff.1 (valuationIdentityNeZero X.pNeEval even N₀ ((N : ℝ) • existsEncArr b))
    exact ⟨l, (congrFun h' l).trans_ne (mul_ne_zero infinitePlaceInProof fun z => hl (by simpa [h] using .inr (by simpa using z)))⟩
  have zero : ((0 : ZmultiplesCarrier (Fin g)) : ZmultiplesCarrier (Fin g) ⧸ X.lattice) ∈ X.isLocalRingIdentity := fun σ => map_zero _
  have hy : IdealSpanCondition i (p 0 zero) (intermediateFieldInProof_3 N X.Ω) := by
    convert point 0 zero using 1
    funext b
    rw [valuationIdentityEqIntermediate X.pNeEval, show existsEncArr (0 : ZmultiplesCarrier (Fin g)) = 0 by ext <;> simp [existsEncArr]]
    simp [algebraicIndependentEqZero, intermediateFieldInProof_3, sym, SpanBoundArithmeticActionCondition.oneIdentity]
  choose J hJImpl using ne 0 zero
  have hE := D.latticeGtForm 1 J
  simp only [one_mul] at hE
  have E₀ : (fun x => ∏ s, D.form s (J s) x) ≠ 0 := fun z => Finset.prod_ne_zero_iff.2 (fun s _ => hJImpl s) (congrFun z _)
  have hS (x) (hx : ∏ s, D.form s (J s) x ≠ 0) : x ∈ {x | ∀ s, ∃ b, D.form s b x ≠ 0} := fun s =>
    ⟨_, Finset.prod_ne_zero_iff.1 hx s (Finset.mem_univ s)⟩
  have theta := D.latticeFinrank δ
  have mem (m : X.isLocalRingIdentity) : (a m : ZmultiplesCarrier (Fin g) ⧸ X.lattice) ∈ X.isLocalRingIdentity := ha m ▸ m.2
  have card : Fintype.card ((Fin (finrank ℚ L) ⊕ Fin (finrank ℚ L)) × ((L ≃ₐ[ℚ] L) → toLexInProof (Fin g) N)) ≤ n := by
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_fun, cardEqPts, Fintype.card_eq_nat_card,
      IsGalois.card_aut_eq_finrank, hn, denseInProof_7, add_assoc]
    exact (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by positivity) deg)).trans le_self_add
  set h := logHeight (p 0 zero) / finrank ℚ L with hh
  have h₀ : 0 ≤ h := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have low (b) (hb) : logHeight (traceInProof δ (p b hb)) ≤ d * h + ((4 ^ g + 1) * d + d * factorialInProof_26 d : ℕ) := by
    have h₁ := frame.logHeightBound_10 (p b hb)
    have h₂ := logHeightBound_11 X.pNeEval N₀ hN (by
      obtain ⟨m, m₀, hm⟩ := PadicAlgClRingAutTheory.finitePlaceEqAlgebraMap b
      obtain ⟨l, hl⟩ := PadicAlgClRingAutTheory.submoduleIff_7.1 hm
      exact_mod_cast SpanBoundArithmeticActionCondition.rationalPointSmul (a := existsEncArr b) ⟨m, l, m₀, .trans (by ext <;> simp [existsEncArr]) hl⟩ N) (point b hb) hy
    have h₃ : logHeight (p 0 zero) ≤ d * h := by
      rw [← div_mul_cancel₀ (logHeight (p 0 zero)) (Nat.cast_ne_zero.2 d₀.ne'), mul_comm]
      gcongr
    have h₄ := Nat.cast_le (α := ℝ).2 (add_le_add (Nat.mul_le_mul_left (4 ^ g + 1) deg) (Nat.mul_le_mul deg hF))
    rw [Nat.cast_add] at h₄
    linarith
  have key := mulLeRange_3 algebraicIndependentIdentity (n := n) (r := formInProof_2 n * d + 1) (p := fun (x : {x | ∀ s, ∃ b, D.form s b x ≠ 0}) l =>
      D.trace δ l x) (fun x => matrixInProof_216 (D.trace δ) x) (SubgroupRingAutMatrixActionData.ofFiniteSecGt theta hE E₀ hS)
    (fun j Q hQ z x => evalEqZero_39 (fun l => (theta l).1) hQ
      (SubgroupRingAutMatrixActionData.mvPolynomialEqZero_8 theta hE E₀ hQ fun x hx => z ⟨x, hS x hx⟩) x)
    (fun x => D.traceNeZero frame N₀ even x.2)
    (fun f => (SubgroupRingAutMatrixActionData.qNeIsHomogeneous_2 theta (by positivity) f).imp fun _ q => ⟨q.1, q.2.1, fun x => q.2.2 x⟩) card
    (by
      rw [hn, denseInProof_7]
      refine le_trans ?_ (le_add_self.trans le_self_add)
      unfold denseInProof
      gcongr) (hn ▸ le_add_self)
    (t := fun b : {b : ZmultiplesCarrier (Fin g) // (b : ZmultiplesCarrier (Fin g) ⧸ X.lattice) ∈ X.isLocalRingIdentity} => ⟨existsEncArr b, ne b b.2⟩)
    (fun b => D.algebraMapTrace_2 δ (hp b b.2))
    (fun j hj Q hQ z x => sep.evalEqZero_9 r₀ theta hQ (by positivity)
      (Nat.mul_le_mul hj (Nat.mul_le_mul_right _ deg)) hr (fun b hb => z ⟨b, hb⟩) x)
    (η := h - (c + (g + 1) * (3 * d * factorialInProof_26 d) : ℕ)) (by positivity) (fun b => low b b.2) fun b π hπ => by
      refine le_trans ?_ (D.logHeightBound_17 frame N₀ even mvPolynomialInProof_4 hy (hp b b.2) hπ)
      gcongr
      rw [Fintype.card_sum, Fintype.card_fin]
      omega
  refine (encardLeCard_3 (X.latticeLePow (mul_ne_zero X.ne_zero N₀))
    (x := fun m => traceInProof δ (p _ (mem m))) (fun m z => ?_) (fun m => (low _ (mem m)).trans ?_)
    fun m m' z hz => ?_).trans (Nat.cast_le.2 (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos _) card)))
  · obtain ⟨κ, -, hκ⟩ := D.algebraMapTrace_2 δ (hp _ (mem m))
    obtain ⟨I, hI⟩ := Function.ne_iff.1 (D.traceNeZero frame N₀ even (ne _ (mem m)))
    exact hI (Matrix.det_eq_zero_of_column_eq_zero none fun t => (congrFun hκ (I t)).trans
      (show _ = (0 : ℂ) by simp [z]))
  · rw [factorialInProof_58, Nat.cast_add (d * _), Nat.cast_mul d]
    gcongr
    push_cast at key ⊢
    linarith
  · obtain ⟨κ, -, hκ⟩ := D.algebraMapTrace_2 δ (hp _ (mem m))
    obtain ⟨κ', infinitePlaceInProof, hκ'⟩ := D.algebraMapTrace_2 δ (hp _ (mem m'))
    obtain ⟨z', hz'⟩ := D.existsFormProdNeZeroIff frame (ne _ (mem m)) (z := κ * z / κ') (a' := existsEncArr (a m')) (by
      rw [hκ, hκ', hz]
      funext v
      simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_mul, eq_ratCast]
      field_simp)
    obtain ⟨l, hl⟩ := aEqAdd_3 X.pNeEval N₀ even hz'
    rw [← ha, ← ha, ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, mul_smul]
    refine X.exponent _ (PadicAlgClRingAutTheory.submoduleIff_7.2 ⟨l, ?_⟩)
    rw [← sub_eq_iff_eq_add'.2 hl]
    ext <;> simp [existsEncArr, mul_sub]

private theorem ptsLeEval (f : ℕ × ℕ → ℕ) :
    ∃ m : ℕ → ℕ, (Computable f → Computable m) ∧ ∀ t g k, g + k ≤ t → f (g, k) ≤ m t :=
  ⟨fun t => ((List.range (t + 1)).map fun g => ((List.range (t + 1)).map fun k => f (g, k)).sum).sum,
    fun hf => ComputableAlgebraicNumbers.affineHeightIdeal.computableGtSum (ComputableAlgebraicNumbers.affineHeightIdeal.map (by fun_prop) (ComputableAlgebraicNumbers.affineHeightIdeal.computableGtSum (ComputableAlgebraicNumbers.affineHeightIdeal.map (by fun_prop)
      (hf.comp ((Computable.snd.comp .fst).pair .snd))))), fun t g k h =>
    (rangeBound_3 (fun k => f (g, k)) (by omega)).trans (rangeBound_3
      (fun g => ((List.range (t + 1)).map fun k => f (g, k)).sum) (by omega))⟩

attribute [local irreducible] Computable in
theorem mvPolynomialMatrix_6 (mvPolynomialInProof_4 : ComputableFactorialCondition) : ComputableEvenCondition := by
  intro e C algebraicIndependentIdentity
  obtain ⟨c, hc, mvPolynomialInProof_4⟩ := mvPolynomialInProof_4
  obtain ⟨N, hN, matrixInProof_52⟩ : ∃ N : ℕ × ℕ → ℕ, Computable N ∧ ∀ x, N x = 2 * factorialInProof x.1 :=
    ⟨_, by unfold factorialInProof; fun_prop, fun _ => rfl⟩
  obtain ⟨d, hd, mvPolynomialInProof_20⟩ : ∃ d : ℕ × ℕ → ℕ, Computable d ∧ ∀ x, d x = factorialInProof_15 x.1 x.2 (N x) :=
    ⟨_, by unfold factorialInProof_15; fun_prop, fun _ => rfl⟩
  obtain ⟨n, hn, en⟩ : ∃ n : ℕ × ℕ → ℕ, Computable n ∧ ∀ x, n x = denseInProof_7 x.1 x.2 (N x) (d x) :=
    ⟨_, by unfold denseInProof_7 denseInProof; fun_prop, fun _ => rfl⟩
  obtain ⟨r, hr, le⟩ := ptsLeEval fun x => boundInProof_3 e (N x) (d x) (n x)
  obtain ⟨B, hB, le'⟩ := ptsLeEval fun x => (2 * 3 ^ factorialInProof_58 x.1 (d x) (n x) (c x.1 (N x))
    (∑ m ∈ Finset.range (boundInProof e (n x) (formInProof_2 (n x) * d x + 1)), C m 1) + 1) ^ n x * (x.2 * N x * x.2) ^ (2 * x.1)
  refine ⟨fun t => 2 * (r t).factorial, B, fun he hC => ?_, fun t => ⟨by positivity, even_two_mul _,
    fun g k X ht sep => ?_⟩⟩
  · obtain ⟨s, hs, mvPolynomialSubring⟩ : ∃ s : ℕ × ℕ → ℕ, Computable s ∧ ∀ x, s x = formInProof_2 (n x) :=
      ⟨_, by unfold formInProof_2; fun_prop, fun _ => rfl⟩
    obtain ⟨b, hb, evalIdentity⟩ : ∃ b : ℕ × ℕ → ℕ, Computable b ∧ ∀ x, b x = boundInProof e (n x) (s x * d x + 1) :=
      ⟨_, (IsLeftHeightTheory.computableGtBound he).comp (by fun_prop), fun _ => rfl⟩
    obtain ⟨u, hu, euImpl⟩ : ∃ u : ℕ × ℕ → ℕ, Computable u ∧ ∀ x, u x = ∑ m ∈ Finset.range (b x), C m 1 :=
      ⟨fun x => ((List.range (b x)).map fun m => C m 1).sum,
        ComputableAlgebraicNumbers.affineHeightIdeal.computableGtSum (ComputableAlgebraicNumbers.affineHeightIdeal.map (ComputableAlgebraicNumbers.affineHeightIdeal.computableGtRange hb) (hC.comp .snd (.const 1))), fun _ => rfl⟩
    obtain ⟨w, hw, vAddRingChar⟩ : ∃ w : ℕ × ℕ → ℕ, Computable w ∧ ∀ x, w x = c x.1 (N x) := ⟨_, hc.comp .fst hN, fun _ => rfl⟩
    have := hr (by simp only [boundInProof_3, ← mvPolynomialSubring, ← evalIdentity]; fun_prop)
    exact ⟨by fun_prop, hB (by simp only [factorialInProof_58, factorialInProof_26, ← mvPolynomialSubring, ← evalIdentity, ← euImpl, ← vAddRingChar]; fun_prop)⟩
  · have h8Impl : 8 ∣ N (g, k) := matrixInProof_52 _ ▸ Dvd.dvd.mul_left (Dvd.dvd.mul_right (pow_dvd_pow 2 (show 3 ≤ g + 4 by omega)) _) 2
    exact (sep.ringHomLeT algebraicIndependentIdentity (mvPolynomialInProof_4 g _ (matrixInProof_52 (g, k)).ge ((by norm_num : 4 ∣ 8).trans h8Impl))
      (by rw [matrixInProof_52, factorialInProof]; positivity) h8Impl (by positivity) (mvPolynomialInProof_20 (g, k)) (en (g, k))
      ((Nat.factorial_dvd_factorial (le t g k ht)).mul_left 2)).trans (Nat.cast_le.2 (le' t g k ht))

end ExplicitAbelianVarieties
