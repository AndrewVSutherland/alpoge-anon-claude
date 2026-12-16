import P.ArithmeticHyperbolicity.GeneralTypeModels.PrimeSpectrumOneLeMul
import P.ArithmeticHyperbolicity.GeneralTypeModels.BirationalData

noncomputable section

namespace Arithmetic.GeneralTypeModels

open Arithmetic.V.SchemeSetting

theorem aLeMul_7 {a m e l w : ℕ} {μ : ENNReal} (hμ : μ = (l : ENNReal) / w)
    (h : (a : ENNReal) + m / (e * μ) ≤ m) : a ≤ m ∧ m * w ≤ (m - a) * e * l := by
  have ham : a ≤ m := by
    have : (a : ENNReal) ≤ m := le_trans le_self_add h
    exact_mod_cast this
  refine ⟨ham, ?_⟩
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp
  subst hμ
  have h1 : (m : ENNReal) / (e * ((l : ENNReal) / w)) ≤ ((m - a : ℕ) : ENNReal) := by
    rw [ENNReal.natCast_sub]
    exact ENNReal.le_sub_of_add_le_left (ENNReal.natCast_ne_top _) h
  have hw0 : (w : ENNReal) ≠ 0 := by exact_mod_cast hw.ne'
  have hNeInProof : (e : ENNReal) * ((l : ENNReal) / w) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hw0)
  rw [ENNReal.div_le_iff_le_mul (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl hNeInProof)] at h1
  have h2 : (m : ENNReal) * w ≤ ((m - a : ℕ) : ENNReal) * e * l :=
    calc (m : ENNReal) * w ≤ ((m - a : ℕ) : ENNReal) * (e * ((l : ENNReal) / w)) * w := by gcongr
      _ = ((m - a : ℕ) : ENNReal) * e * l := by
        rw [mul_assoc, mul_assoc, mul_assoc, ENNReal.div_mul_cancel hw0 (ENNReal.natCast_ne_top _)]
  exact_mod_cast h2

theorem addBound_472 {a m e l w k : ℕ} (hl : 0 < l) (hwl : w ≤ l) (injRingHom : k ≤ m)
    (ham : a ≤ m) (h : m * w ≤ (m - a) * e * l) : a * e + k ≤ m * e + k * (l - w) / l := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ham
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hwl
  simp only [Nat.add_sub_cancel_left] at h ⊢
  have hdivImpl := Nat.div_add_mod (k * v) (w + v)
  have hmodImpl := Nat.mod_lt (k * v) hl
  by_contra hc
  push Not at hc
  have h3 : d * e + k * v / (w + v) + 1 ≤ k := by nlinarith
  nlinarith [Nat.mul_le_mul_left (w + v) h3, Nat.mul_le_mul_right w injRingHom]

theorem xLeOne_4 {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {γ x : Γ₀}
    (h0 : γ ≠ 0) (h1 : γ ≤ 1) {N M : ℕ} (hNM : N ≤ M) (h : γ ^ N * x ≤ γ ^ M) : x ≤ 1 :=
  (pow_ne_zero N h0).isUnit.le_of_mul_le_mul_left
    (by rw [mul_one]; exact h.trans (pow_le_pow_right_of_le_one' h1 hNM))

theorem detMemO_4 {K : Type} [Field K] (O : ValuationSubring K) {p : ℕ}
    (M : Matrix (Fin p) (Fin p) K) (h : ∀ a i, M a i ∈ O) : M.det ∈ O := by
  have hM : M = (O.subtype : O →+* K).mapMatrix (Matrix.of fun a i => (⟨M a i, h a i⟩ : O)) := by
    ext a i; rfl
  rw [hM, ← RingHom.map_det]
  exact (Matrix.det (Matrix.of fun a i => (⟨M a i, h a i⟩ : O))).2

theorem valuationBound_96 {K : Type} [Field K] (O : ValuationSubring K) {π U G : K}
    {t m a e : ℕ} {c : Fin t → K} (M : Fin t → Fin m → K) (cf : Fin m → ℕ)
    (hU : O.valuation U = O.valuation π ^ e) (heq : U ^ a * G = ∑ i, c i * ∏ j, M i j)
    (hc : ∀ i, c i ∈ O)
    (hM : ∀ i j, O.valuation (M i j) * O.valuation π ^ cf j ≤ O.valuation π ^ e) :
    O.valuation π ^ (a * e + ∑ j, cf j) * O.valuation G ≤ O.valuation π ^ (m * e) := by
  have hs : O.valuation ((∑ i, c i * ∏ j, M i j) * π ^ ∑ j, cf j) ≤ O.valuation π ^ (m * e) := by
    rw [Finset.sum_mul]
    refine Valuation.map_sum_le _ fun i _ => ?_
    rw [map_mul, map_mul, map_prod, map_pow, ← Finset.prod_pow_eq_pow_sum, mul_assoc,
      ← Finset.prod_mul_distrib]
    calc _ ≤ 1 * ∏ j : Fin m, O.valuation π ^ e :=
          mul_le_mul' ((O.valuation_le_one_iff _).2 (hc i)) (Finset.prod_le_prod fun j _ => hM i j)
      _ = _ := by
        rw [one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
  rw [← heq, map_mul, map_mul, map_pow, map_pow, hU] at hs
  convert hs using 1
  rw [← pow_mul, pow_add, mul_comm e a, mul_right_comm]

theorem cardEqUniv_3 {m p n : ℕ} (J : Fin m → Fin p → Fin n) (i : Fin n) :
    Fintype.card {x : Fin m × Fin p // J x.1 x.2 = i} =
      ∑ e, (Finset.univ.filter fun a => J e a = i).card := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  simp only [Finset.card_filter]

theorem sumBoundParameters : EtaleCoordinatesOrderCondition := by
  intro hquotInProof tprodInProof hPBound_6 cardCondition_61 hdiscInProof_3 hOrdNonneg hLoc L K _ _ _ _ X Δ n p m E Y τ g b q z ι pairInProof_27 natCastNeTop hτ
    sumBound_253 hq sumBound
  obtain ⟨hn, hLogHeight, hwl, -⟩ := pairInProof_27
  obtain ⟨D, hSpanGtWithLp, hAdjoinMembership⟩ := hPBound_6 L K X n b q z hn hq sumBound.parameters
  have hz0Impl : ∀ j i, ι j = some i → z i ≠ 0 := by
    intro j i hji hz
    obtain ⟨l, hl⟩ := Δ.proper j
    have hmem := fractionalIdealMembership q (kerEqIdeal Δ b j) l
    rw [sumBound.ideal j, hji] at hmem
    obtain ⟨c, -, hc⟩ := hmem
    simp only [Option.elim, hz, Fin.sum_univ_one, Matrix.cons_val_zero, mul_zero] at hc
    simp only [kerEqIdeal, div_eq_zero_iff, pow_eq_zero_iff', X.x_ne b, false_and, or_false] at hc
    exact hl hc
  refine ⟨fun J => (g : K) * (∏ e, adjugateEqPerm (D ∘ J e) fun a => (τ a : K)) / (p.factorial : K) ^ m *
    ∏ j, (ι j).elim 1 fun i =>
      z i ^ (Fintype.card {x : Fin m × Fin p // J x.1 x.2 = i} * (Δ.level - Δ.weight j) / Δ.level),
    fun J => ?_, ?_⟩
  swap
  · rw [cardCondition_61 L K n p m D z (fun a => (τ a : K)) (g : K) hSpanGtWithLp]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [mul_div_cancel_right₀]
    refine Finset.prod_ne_zero_iff.2 fun j _ => ?_
    cases hj : ι j with
    | none => exact one_ne_zero
    | some i => exact pow_ne_zero _ (hz0Impl j i hj)
  apply tprodInProof L K X n b q _ hn hLogHeight
  intro O p' hHt'sIdentity hp' hMonoConditionIdentity
  have hmem : ∀ w, w ∈ O ↔ w ∈ X.localRingImpl b p' := fun w => by rw [← hMonoConditionIdentity]; rfl
  have coeEvalRingHom : ∀ c : L, algebraMap L K c ∈ O := fun c =>
    (hmem _).2 (aMemLocalRing p' ((X.chartImpl b).algebraMap_mem c))
  have hMem_2 : ∀ i, ∀ w ∈ O, D i w ∈ O := fun i w hw => (hmem _).2 (hAdjoinMembership p' hp' i w ((hmem w).1 hw))
  have hPolynomialIdentity_4 : X.localRingImpl b q ⊆ O := fun w hw => (hmem w).2 (localRingInclusion hp' hw)
  have hzO : ∀ i, z i ∈ O := fun i =>
    hPolynomialIdentity_4 (localRingInclusion_2 q (by rw [← sumBound.parameters]; exact fractionalIdealMembership q z i))
  have hdInProof : LocalRingCondition X O := ⟨hHt'sIdentity, b, p', hMonoConditionIdentity⟩
  have hfac : ((p.factorial : K) ^ m)⁻¹ ∈ O := by
    have := coeEvalRingHom (((p.factorial : L) ^ m)⁻¹)
    simpa using this
  have hElimEqBy_8 : ∀ (j) (f : Fin n → ℕ), (ι j).elim 1 (fun i => z i ^ f i) ∈ O := by
    intro j f
    cases ι j with
    | none => exact O.one_mem
    | some i => exact pow_mem (hzO i) _
  have hElimIdentity_15 : ∀ f : Fin Δ.count → Fin n → ℕ, (∏ j, (ι j).elim 1 fun i => z i ^ f j i) ∈ O :=
    fun f => prod_mem fun j _ => hElimEqBy_8 j (f j)
  beta_reduce
  rw [div_eq_mul_inv, mul_right_comm]
  refine mul_mem ?_ hfac
  rcases natCastNeTop O hdInProof with hW | hW
  · have hE : ∀ x : E, (x : K) ∈ O := fun x => by
      have : x ∈ O.comap (algebraMap E K) := hW ▸ ValuationSubring.mem_top x
      exact ValuationSubring.mem_comap.1 this
    refine mul_mem (mul_mem (hE g) (prod_mem fun e _ => ?_)) (hElimIdentity_15 _)
    exact detMemO_4 O _ fun a i => hMem_2 _ _ (hE _)
  obtain ⟨u, a, hu, ham, hreg⟩ := sumBound_253 _ hW
  have hIdealEqBy_3 : IsRegularOn L p m (O.comap (algebraMap E K) : Set E) (existsSubalgebraAlgebraicIndependent L m τ (u ^ a * g)) := by
    simpa only [existsSubalgebraAlgebraicIndependent, smul_smul] using hreg
  obtain ⟨t, c, y, hc, hy, hpb⟩ := hdiscInProof_3 L K E p m τ (u ^ a * g) _ hτ hIdealEqBy_3
  have hOneBound_27 : ∀ i, (c i : K) ∈ O := fun i => ValuationSubring.mem_comap.1 (hc i)
  have hyO : ∀ i e i', (y i e i' : K) ∈ O := fun i e i' => ValuationSubring.mem_comap.1 (hy i e i')
  have heq : ∀ J : Fin m → Fin p → Fin n,
      (u : K) ^ a * ((g : K) * ∏ e, adjugateEqPerm (D ∘ J e) fun a => (τ a : K)) =
      ∑ i, (c i : K) * ∏ e, adjugateEqPerm (D ∘ J e) fun i' => (y i e i' : K) := fun J => by
    have h := hpb fun e => D ∘ J e
    push_cast at h
    rw [← h, mul_assoc]
  obtain ⟨-, π, hπ, hdisc⟩ := hquotInProof L K X O hdInProof
  have hu0 : (u : K) ≠ 0 := by simpa using hu.1
  have arithmeticInProof_373 : O.valuation (u : K) < 1 := (comapIffValuation_15 (algebraMap E K) O u).1 hu.valuationLtOne_8
  obtain ⟨j, hj⟩ := hdisc _ hu0
  have hValueNeZero : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).2 hπ.1
  have primrecSuccPolynomial : O.valuation π < 1 := hπ.valuationLtOne_8
  have hjposImpl : 0 ≤ j := by
    by_contra hneg
    push Not at hneg
    have := one_le_zpow_of_nonpos₀ (zero_lt_iff.2 hValueNeZero) primrecSuccPolynomial.le hneg.le
    rw [← hj] at this
    exact absurd arithmeticInProof_373 (not_lt.2 this)
  obtain ⟨e0, rfl⟩ := Int.eq_ofNat_of_zero_le hjposImpl
  rw [zpow_natCast] at hj
  have hEquivFinIff : ComapAlgebraMapCondition E O (O.comap (algebraMap E K)) e0 := ⟨rfl, π, u, hπ, hu, hj⟩
  have he0 := hEquivFinIff.aIdentity
  have hbmImpl : arithmeticInProof_52 X (valuationLevel Δ) E (O.comap (algebraMap E K)) ≤
      e0 * valuationLevel Δ O :=
    iInf_le_of_le O (iInf_le_of_le e0 (iInf_le_of_le ⟨hdInProof, hEquivFinIff⟩ le_rfl))
  have hENNRealIdentity_10 : (a : ENNReal) + m / (e0 * valuationLevel Δ O) ≤ m :=
    le_trans (add_le_add_right (ENNReal.div_le_div_left hbmImpl _) _) ham
  have hTr : HasTrdeg L E p := ⟨τ, hτ⟩
  rcases hLoc L K X Δ n b q z ι D O sumBound hSpanGtWithLp hdInProof hPolynomialIdentity_4 hMem_2 with hμ | ⟨j0Impl, i0, hj0, hzi, hμ⟩
  · obtain ⟨ha, hinImpl⟩ := aLeMul_7 (l := 1) (w := 1) (by rw [hμ]; simp) hENNRealIdentity_10
    refine mul_mem ?_ (hElimIdentity_15 _)
    rw [← O.valuation_le_one_iff]
    refine xLeOne_4 hValueNeZero primrecSuccPolynomial.le (N := a * e0 + ∑ _e : Fin m, 1) (M := m * e0) ?_
      (valuationBound_96 O _ (fun _ => 1) hj (heq J) hOneBound_27 fun i e => ?_)
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one] at hinImpl ⊢
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ha
      simp only [Nat.add_sub_cancel_left] at hinImpl
      nlinarith
    · rw [pow_one, ← hj]
      exact (hOrdNonneg L K E p e0 O π u (D ∘ J e) (y i e) hTr coeEvalRingHom hπ hu hj (fun a' => hMem_2 _)
        (hyO i e)).1
  have hγ : O.valuation π = O.valuation (z i0) := hπ.eq hzi
  rw [hγ] at hj
  have hLogEqBy_6 : O.valuation (z i0) ≠ 0 := (Valuation.ne_zero_iff _).2 hzi.1
  obtain ⟨ha, hinImpl⟩ := aLeMul_7 hμ hENNRealIdentity_10
  by_cases hinj : ∀ e, Function.Injective (J e)
  swap
  · simp only [Function.Injective, not_forall] at hinj
    obtain ⟨e, a1, a2, h12, hNeInProof⟩ := hinj
    have hdetImpl : adjugateEqPerm (D ∘ J e) (fun a => (τ a : K)) = 0 :=
      Matrix.det_zero_of_row_eq hNeInProof (funext fun i => by simp [h12])
    rw [Finset.prod_eq_zero (Finset.mem_univ e) hdetImpl, mul_zero, zero_mul]
    exact O.zero_mem
  set cf : Fin m → ℕ := fun e => (Finset.univ.filter fun a => J e a = i0).card with hcf
  have hCardLeOneIdentity : ∀ e, cf e ≤ 1 := fun e => Finset.card_le_one.2 fun a1 h1 a2 h2 => hinj e (by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1, h2])
  have hk : ∑ e, cf e ≤ m :=
    calc ∑ e, cf e ≤ ∑ _e : Fin m, 1 := Finset.sum_le_sum fun e _ => hCardLeOneIdentity e
      _ = m := by simp
  have hcard : Fintype.card {x : Fin m × Fin p // J x.1 x.2 = i0} = ∑ e, cf e :=
    cardEqUniv_3 J i0
  have hbdImpl := valuationBound_96 O _ cf hj (heq J) hOneBound_27 fun i e => by
    by_cases hce : cf e = 0
    · rw [hce, pow_zero, mul_one, ← hj]
      refine (hOrdNonneg L K E p e0 O (z i0) u (D ∘ J e) (y i e) hTr coeEvalRingHom hzi hu hj (fun a' => hMem_2 _)
        (hyO i e)).2 fun a' => ?_
      have hNeInProof : J e a' ≠ i0 := Finset.card_filter_eq_zero_iff.1 hce a' (Finset.mem_univ _)
      simp [hSpanGtWithLp.1, hNeInProof]
    · rw [le_antisymm (hCardLeOneIdentity e) (Nat.pos_of_ne_zero hce), pow_one, ← hj]
      exact (hOrdNonneg L K E p e0 O (z i0) u (D ∘ J e) (y i e) hTr coeEvalRingHom hzi hu hj (fun a' => hMem_2 _)
        (hyO i e)).1
  have hZLePow : O.valuation (∏ j, (ι j).elim 1 fun i =>
      z i ^ (Fintype.card {x : Fin m × Fin p // J x.1 x.2 = i} * (Δ.level - Δ.weight j) /
        Δ.level)) ≤
      O.valuation (z i0) ^ ((∑ e, cf e) * (Δ.level - Δ.weight j0Impl) / Δ.level) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j0Impl), hj0, map_mul, Option.elim_some, map_pow,
      hcard]
    refine le_trans (mul_le_mul' le_rfl (d := 1) ?_) (le_of_eq (mul_one _))
    rw [map_prod]
    exact Finset.prod_le_one fun j _ => (O.valuation_le_one_iff _).2 (hElimEqBy_8 j _)
  rw [← O.valuation_le_one_iff, map_mul]
  refine xLeOne_4 hLogEqBy_6 hzi.valuationLtOne_8.le (N := a * e0 + ∑ e, cf e)
    (M := m * e0 + (∑ e, cf e) * (Δ.level - Δ.weight j0Impl) / Δ.level)
    (addBound_472 Δ.valuePos_15 (hwl j0Impl) hk ha hinImpl) ?_
  rw [← mul_assoc, pow_add _ (m * e0)]
  exact mul_le_mul' hbdImpl hZLePow


end Arithmetic.GeneralTypeModels
