import P.SiegelThetaBounds.ThetaMapImages.CondForallBool
import P.SiegelThetaBounds.ThetaMapImages.AsIdealLeFinrank

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.U
open Matrix Complex SiegelModularVarieties.IntegralClosureBounds SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition
open MvPolynomial (aeval eval monomial)
open SiegelModularVarieties.F (totalDegreeEqAeval)
open SiegelModularVarieties.GaloisOrbitLemmas (SubringValuationCondition IsAlgebraicValuationCondition natDegreeNeEval_2)
open scoped IntermediateField
open NumberField
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {ζ : ℂ} {m m₀ : ℕ}

theorem matrixSubEqZeroEq_2 {n l : ℕ} {A B : FlipCondition n ℤ} (h : expSym l A B) : fractionRingAlgebraMap l A = fractionRingAlgebraMap l B := Matrix.ext fun i j =>
  sub_eq_zero.1 ((Int.cast_sub _ _).symm.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (h i j)))
theorem mulIdentity_25 {n l : ℕ} (A B : FlipCondition n ℤ) : fractionRingAlgebraMap l (A * B) = fractionRingAlgebraMap l A * fractionRingAlgebraMap l B := Matrix.map_mul (f := Int.castRingHom _)
theorem subalgebraIdentity_2 (uniformPoints_3 : SubringSpanBoundCondition) (fr : RangeGenCondition) (z : IsIntegralSubgroupCondition C ζ) (aevalIff_3 : ExpSymCharZeroCondition C) : ∃ c : ℕ, ∀ (I : CardZModCondition C m) x S X U N v σ₁ u₁, RelativeInequalityAt I ζ x S → Is I X S →
    I.t → (∀ i, IsAlgebraic ℚ (S i)) → LieValuationPrimesCondition_3 D U (x false) → D.AddSubmonoidFormIsHomogeneousData U N v → C.SrcTgtCoreConditionToRData σ₁ (x false) (x true) u₁ →
    ∀ l Y (Λ : Ls C ζ m₀ l Y), 0 < l → 2 ≤ Y → ∃ (M : ℕ) (v' : _), 0 < M ∧ M ≤ 2 ^ Y ^ c ∧ ∀ (O : ValuationSubring ℂ) σ,
      O.valuation (M : ℂ) = 1 → (∀ i, S i ∈ O) → IsAlgebraicValuationCondition O σ → σ ζ = ζ → (∀ c, σ (S (I.u false c)) = S (I.u true c)) →
      subalgebraInProof_6 I Λ (fractionRingAlgebraMap l v) v' X x S O true := by
  obtain ⟨c, fr⟩ := fr D C ζ z m₀
  refine ⟨c, fun I x S X U N v σ₁ u₁ hat his t alg sumBound hpr m1 l Y Λ analyticAtInProof hMap_6 => ?_⟩
  obtain ⟨M, M0, M1Impl, fr⟩ := fr l Y Λ hMap_6
  obtain ⟨u', m', i⟩ := C.inv _ _ _ _ m1
  refine ⟨M, fractionRingAlgebraMap l (u₁ l) * fractionRingAlgebraMap l v * fractionRingAlgebraMap l (u' l), M0, M1Impl, fun O σ valuationInProof_88 hO valuationLtOne_6 e f g rel => ?_⟩
  obtain ⟨a1, a2, a3⟩ := hat.2 false
  obtain ⟨b1Impl, b2Impl, b3Impl⟩ := hat.2 true
  obtain ⟨u, mk⟩ := uniformPoints_3 D C ζ z σ I.c₀ _ a1 _ b1Impl a2 e fun c => by rw [← a3, ← b3Impl, f]
  obtain ⟨g', r, h⟩ := Λ.overSpec σ _ _ u e mk
  obtain ⟨T, q, A, -, A0Impl, hT⟩ := his.1
  obtain rfl : g' = g := Subtype.ext (Equiv.ext fun ω => fr _ b1Impl _ O b2Impl valuationInProof_88 (fun c => b3Impl c ▸ hO _) ⟨T, q, by
      simp only [← b3Impl]
      exact SiegelModularVarieties.InrInlCondition.oneIdentity_33 _ ((O.valuation_le_one_iff _).2 (prod_mem fun c _ => hO _)) ((O.valuation_le_one_iff _).2 (hO (I.χ true)))
        (by rw [mul_comm, hT, A0Impl t, pow_zero, map_one])⟩ _ _ fun a => by
    have b := subringMembership_18 (Λ := Λ) hat false (a, ω)
    have := O.valuation.map_add_lt (valuationLtOne_6 _ (isAlgebraicInProof_19 alg b) (aMemO.1 b O hO)) (rel (a, ω))
    rwa [sub_add_sub_cancel, show σ (Λ.U I.c₀ (x false) (a, ω)) = Λ.U I.c₀ (x true) (a, g'.1 ω) from h _ _ _] at this)
  have i1Impl := matrixSubEqZeroEq_2 (i l analyticAtInProof)
  have i2Impl := matrixSubEqZeroEq_2 (aevalIff_3 _ _ _ U N v (C.mul _ _ _ _ _ _ _ mk m') sumBound hpr l analyticAtInProof)
  simp only [mulIdentity_25] at i1Impl i2Impl
  rw [r, mul_assoc, mul_assoc, ← i2Impl, ← mul_assoc, ← mul_assoc,
    mul_eq_one_comm.1 (i1Impl.trans (Matrix.map_one _ Int.cast_zero Int.cast_one)), one_mul]
theorem heightLeMul_2 (hH : SiegelModularVarieties.GaloisOrbitLemmas.ContainsSpecialLinearCardCondition_5) {k : Type} [Field k] [NumberField k] {y : Fin m → k} {H : ℝ} (h : ∀ i, Height.logHeight₁ (y i) ≤ H) :
    (Height.logHeight fun o : Option (Fin m) => o.elim 1 y) ≤ m * H := by
  simpa using (hH k k _ y).2.2.trans (Finset.sum_le_card_nsmul _ _ _ fun i _ => h i)
theorem heightLeMul {k : Type} [Field k] [NumberField k] {r : ℕ} {u : Fin r → k} {H : ℝ} (h : ∀ c, Height.logHeight₁ (u c) ≤ H)
    (H0 : 0 ≤ H) (T : Finset (Fin r)) : Height.logHeight₁ (∏ c ∈ T, u c) ≤ r * H := by
  have := (Height.logHeight₁_prod_le T u).trans (Finset.sum_le_card_nsmul _ _ _ fun c _ => h c)
  rw [nsmul_eq_mul] at this
  exact this.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by simpa using T.card_le_univ)) H0)
theorem logLeC {c : ℕ} (c0 : 0 < c) (s : Finset ℕ) (h : ∀ p ∈ s, p.Prime ∧ p ∣ c) : ∑ p ∈ s, Real.log p ≤ c :=
  (infinitePlaceLeC s c0 h).trans (logLeA c0 Nat.lt_two_pow_self.le)

def IsNoetherianRingIsAlgebraicCondition (ζ : ℂ) {r : ℕ} (u : Fin r → ℂ) (T : Finset (Fin r)) {k : snocLast} (φ : k →+* ℂ) (c₁ : Fin r) (p : ℕ) : Prop :=
  p.Prime ∧ ∃ (O : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ), O.valuation (p : ℂ) < 1 ∧ IsAlgebraicValuationCondition O σ ∧ σ ζ = ζ ∧ (∀ a : k, σ a = φ a) ∧
    σ (u c₁) ≠ u c₁ ∧ O.valuation (∏ c ∈ T, u c) = 1 ∧ (∀ c, u c ∈ O) ∧ ∀ c, O.valuation (u c - σ (u c)) ≤ O.valuation (u c₁ - σ (u c₁))
theorem existsNumberFieldSubalgebra (uniformPoints_3 : SubringSpanBoundCondition) (fr : RangeGenCondition) (hJImpl : SiegelModularVarieties.GaloisOrbitLemmas.NumberFieldValuationSubringCondition) (hH : SiegelModularVarieties.GaloisOrbitLemmas.ContainsSpecialLinearCardCondition_5) (z : IsIntegralSubgroupCondition C ζ) (aevalIff_3 : ExpSymCharZeroCondition C) (e : submoduleSubmoduleZMod (C.r 3) Empty ↪ Fin m)
    {a : ℕ} (ho : IsOpenAnalyticOnNhdCondition a ζ) : ∃ c : ℕ, ∀ y (k k₁ : snocLast) [NumberField k₁] η U N v c₀ T (φ : k₁ →+* ℂ) c₁ (s : Finset ℕ) (B : ℕ), C.subalgebraInProof k y →
    C.DerivationMvPolynomialCondition k y η → k ≤ k₁ → ζ ∈ k₁ → LieValuationPrimesCondition_3 D U y → D.AddSubmonoidFormIsHomogeneousData U N v → C.θ 3 y c₀ ≠ 0 → T ∈ C.𝒯 3 →
    (m * ((C.r 3 + 6) * (a + 1)) + 1) * Module.finrank ℚ k₁ ^ 2 ≤ B → s.Nonempty →
    (∀ p ∈ s, IsNoetherianRingIsAlgebraicCondition ζ (totalDegreeEqAeval (C.θ 3) c₀ y) T φ c₁ p) → submoduleResidueField C ζ m₀ m c B η y v s := by
  obtain ⟨c, subalgebraIdentity_2⟩ := subalgebraIdentity_2 (m := m) (m₀ := m₀) uniformPoints_3 fr z aevalIff_3
  refine ⟨c, fun y k k₁ _ η U N v c₀ T φ c₁ s B hinImpl hs le aevalIdentity_14 sumBound hpr n0 hT hB ⟨p₁, hp₁⟩ hQ => ?_⟩
  obtain ⟨-, O₁, τ, -, -, f1, f2, f3Impl, f4, -⟩ := hQ p₁ hp₁
  obtain ⟨x', u₁, m1, -⟩ := (C.ex 3 τ three_pos dvd_rfl (eqLocusFieldRingHomEq z f1)).1 y hinImpl.1
  obtain ⟨n1, r1⟩ := PowFstPowSndTheory.iffThreePosDvdRfl z f1 m1 c₀
  obtain ⟨k', _, ι, ι', hk', hι, hι'⟩ := finrankIdentity_20 k₁ φ
  have complexInProof_21 : ∀ b ∈ k₁, b ∈ k' := fun b h => (congrArg (· ∈ k') (hι ⟨b, h⟩)).mp (ι ⟨b, h⟩).2
  have complexInProof_20 : ∀ b ∈ k₁, τ b ∈ k' := fun b h => (congrArg (· ∈ k') ((hι' ⟨b, h⟩).trans (f2 ⟨b, h⟩).symm)).mp (ι' ⟨b, h⟩).2
  have hPowIdentity_18 : ∀ c, totalDegreeEqAeval (C.θ 3) c₀ y c ∈ k₁ := fun c => le (hinImpl.2.2.2 c c₀)
  obtain ⟨u, u1, primrecGtUnpair⟩ : ∃ u : Bool → Fin (C.r 3) → k', (∀ c, (u false c : ℂ) = totalDegreeEqAeval (C.θ 3) c₀ y c) ∧
      ∀ c, (u true c : ℂ) = τ (totalDegreeEqAeval (C.θ 3) c₀ y c) :=
    ⟨fun j c => cond j ⟨_, complexInProof_20 _ (hPowIdentity_18 c)⟩ ⟨_, complexInProof_21 _ (hPowIdentity_18 c)⟩, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨y', yz, hOrd_3, hOrd_4, hLogBound_4, hOrd_5, -, -, hallImpl⟩ := imLmEqReLm e c₀ true (u false c₁ - u true c₁) ⟨ζ, complexInProof_21 _ aevalIdentity_14⟩
    (fun j => (∏ c ∈ T, u j c)⁻¹) u (fun c => (u false c - u true c) / (u false c₁ - u true c₁)) (fun _ => 0) Empty.elim
  have z0 : u false c₁ - u true c₁ ≠ 0 := sub_ne_zero.2 fun e => f3Impl (by rw [← primrecGtUnpair, ← e, u1])
  have p1 : ((∏ c ∈ T, u false c : k') : ℂ) = ∏ c ∈ T, totalDegreeEqAeval (C.θ 3) c₀ y c := by simp [u1]
  have p2 : ((∏ c ∈ T, u true c : k') : ℂ) = τ (∏ c ∈ T, totalDegreeEqAeval (C.θ 3) c₀ y c) := by simp [primrecGtUnpair]
  have p0 : ∏ c ∈ T, totalDegreeEqAeval (C.θ 3) c₀ y c ≠ 0 := fun e => by simp [e] at f4
  have hat : RelativeInequalityAt (elimCond e c₀ true) ζ (cond · x' y) fun i => y' i := ⟨by simp only [hOrd_3], Bool.forall_bool.2
    ⟨⟨hinImpl.1, n0, fun c => by simp only [hLogBound_4, u1]; rfl⟩, (C.wf _ _ _ _ m1).2.1, n1.1 n0, fun c => by simp only [hLogBound_4, primrecGtUnpair, r1]; rfl⟩⟩
  have his : ∀ X, Is (elimCond e c₀ true) X y' := fun X => ⟨⟨T, hT, 0, Nat.zero_le _, fun _ => rfl, fun j => by
      simp only [hOrd_4, hLogBound_4, pow_zero]
      refine inv_mul_cancel₀ fun h => p0 ?_
      cases j
      exacts [p1.symm.trans (congrArg Subtype.val h), (map_eq_zero τ).1 (p2.symm.trans (congrArg Subtype.val h))]⟩,
    fun _ => ⟨⟨c₁, by rw [yz, hLogBound_4, hLogBound_4]⟩, fun c => by rw [yz, hLogBound_4, hLogBound_4, hOrd_5, mul_div_cancel₀ _ z0]⟩, fun h => absurd rfl h⟩
  have hValuePos_3 := hs.1
  obtain ⟨t, idealInProof_2, t0, t1, t2⟩ := existsMvPolynomialMonic hs n0
  obtain ⟨H, expInProof_149, hH2⟩ : ∃ H : ℝ, Module.finrank ℚ k' * (η + a + 1) ≤ H ∧ m * ((C.r 3 + 6) * H) ≤ B * (η + 1) :=
    ⟨Module.finrank ℚ k₁ ^ 2 * ((a + 1) * (η + 1)), mul_le_mul (by exact_mod_cast hk') (by nlinarith [mul_nonneg a.cast_nonneg hValuePos_3])
      (by positivity) (by positivity), by
      have : ((m * ((C.r 3 + 6) * (a + 1)) * Module.finrank ℚ k₁ ^ 2 : ℕ) : ℝ) ≤ B :=
        Nat.cast_le.2 ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans hB)
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right this (by positivity))
      push_cast; ring⟩
  have d0 := Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k')
  have d1 := mul_nonneg d0 hValuePos_3
  have d2 := mul_nonneg d0 a.cast_nonneg
  have hu : ∀ j c, Height.logHeight₁ (u j c) ≤ H := Bool.forall_bool.2
    ⟨fun c => (heightLeFinrank_5 _ (complexInProof_21 _ (le idealInProof_2)) t0 t1 (u1 c ▸ t2 c)).trans (by linarith), fun c => (heightLeFinrank_5 _ (complexInProof_20 _ (le idealInProof_2))
      ((map_ne_zero τ).2 t0) (t1.map τ) (by rw [primrecGtUnpair, ← map_mul]; exact (t2 c).map τ)).trans (by linarith)⟩
  have hd : ∀ c, Height.logHeight₁ (u false c - u true c) ≤ 3 * H := fun c => by
    have a := Height.logHeight₁_sub_le (u false c) (u true c)
    rw [totalWeight_eq_finrank] at a
    have := mul_le_of_le_one_right d0 (show Real.log 2 ≤ 1 by have := Real.log_two_lt_d9; linarith)
    linarith [hu false c, hu true c]
  have H0 : 0 ≤ H := by linarith
  have H1 := mul_nonneg (C.r 3).cast_nonneg H0
  choose! pp O σ vp valuationLtOne_6 g1 g2 _ un mem valuationBound using hQ
  have continuousLinearMapInProof : ∀ p ∈ s, ∀ b ∈ k₁, σ p b = τ b := fun p h b c => (g2 p h ⟨b, c⟩).trans (f2 ⟨b, c⟩).symm
  have lt : ∀ p ∈ s, ∀ b ∈ k₁, b ∈ O p → (O p).valuation (b - τ b) < 1 := fun p h b c d => by
    rw [Valuation.map_sub_swap, ← continuousLinearMapInProof p h b c]; exact valuationLtOne_6 p h b (SiegelModularVarieties.hPowIdentity_8.isAlgebraicInProof _ c) d
  have wyImpl : ∀ p ∈ s, ∀ i, (y' i : ℂ) ∈ O p := fun p h => by
    have zilberPinkConjectureEqToL := fun c => ((O p).valuation_le_one_iff _).1 (lt p h _ (hPowIdentity_18 c) (mem p h c)).le
    refine hallImpl (fun x => (x : ℂ) ∈ O p) (zero_mem _) (by simpa [u1, primrecGtUnpair] using zilberPinkConjectureEqToL c₁) (SiegelModularVarieties.hPowIdentity_8.isIntegralGtPow _ z.1) (fun j => ?_)
      (Bool.forall_bool.2 ⟨fun c => u1 c ▸ mem p h c, fun c => by simpa [primrecGtUnpair] using sub_mem (mem p h c) (zilberPinkConjectureEqToL c)⟩) (fun c => ?_)
      (fun _ => zero_mem _) (·.elim) <;> rw [← ValuationSubring.valuation_le_one_iff]
    · have := lt p h _ (prod_mem fun c _ => hPowIdentity_18 c) (prod_mem (t := T) fun c _ => mem p h c)
      cases j <;> rw [IntermediateField.coe_inv, map_inv₀]
      · rw [p1, un p h, inv_one]
      · rw [p2, ← sub_sub_cancel (∏ c ∈ T, totalDegreeEqAeval (C.θ 3) c₀ y c) (τ _), Valuation.map_sub_eq_of_lt_left _ (this.trans_eq (un p h).symm),
          un p h, inv_one]
    · simpa [u1, primrecGtUnpair, continuousLinearMapInProof p h _ (hPowIdentity_18 _)] using div_le_one_of_le₀ (valuationBound p h c) zero_le
  have wp := fun p h => (comapIffValuation_6 (algebraMap k' ℂ) (O p) (p : k')).2 (by simpa using vp p h)
  refine ⟨elimCond e c₀ true, (cond · x' y), k', ‹_›, y', fun p => (O p).comap (algebraMap k' ℂ), rfl, hat, by rwa [yz],
    hk'.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hB), (heightLeMul_2 hH (hallImpl (Height.logHeight₁ · ≤ (C.r 3 + 6) * H)
      (by rw [Height.logHeight₁_zero]; linarith) (by linarith [hd c₁])
      ((heightLeFinrank_5 _ (one_mem _) one_ne_zero (isIntegralOneNumberField.mono a.cast_nonneg) (by rwa [one_mul])).trans (by linarith))
      (fun j => by rw [Height.logHeight₁_inv]; linarith [heightLeMul (hu j) H0 T]) (fun j c => by linarith [hu j c])
      (fun c => by linarith [hd c, hd c₁, heightBound_4 (u false c - u true c) (u false c₁ - u true c₁)])
      (fun _ => by rw [Height.logHeight₁_zero]; linarith) (·.elim))).trans hH2, fun P _ => ⟨his P, fun p h => ⟨pp p h, wp p h, wyImpl p h,
      (comapIffValuation_6 _ _ _).2 (by simpa [yz, u1, primrecGtUnpair] using lt p h _ (hPowIdentity_18 c₁) (mem p h c₁))⟩, fun l Y Λ lp _ hMap_6 => ?_⟩⟩
  obtain ⟨M, v', M0, M1Impl, hM⟩ := subalgebraIdentity_2 _ _ _ P U N v τ u₁ hat (impGt (algebraMap k' ℂ) (his P) le_rfl) rfl
    (fun i => SiegelModularVarieties.hPowIdentity_8.isAlgebraicInProof _ (y' i).2) sumBound hpr m1 l Y Λ lp.pos hMap_6
  refine ⟨M, v', M0, M1Impl.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left (Nat.le_add_left _ _) _)), fun p h n O' e' => ?_⟩
  replace e' : O'.comap (algebraMap k' ℂ) = (O p).comap (algebraMap k' ℂ) := e'
  obtain ⟨σ', hOrd_6, hσ'⟩ := hJImpl k' (O p) O' (σ p) e'.symm (valuationLtOne_6 p h)
  have subgroupInProof_2 : ∀ b ∈ k₁, σ' b = τ b := fun b c => (hσ' b (complexInProof_21 b c) (continuousLinearMapInProof p h b c ▸ complexInProof_20 b c)).trans (continuousLinearMapInProof p h b c)
  exact hM O' σ' (valuationEqOne_16 O' (by rw [← map_natCast (algebraMap k' ℂ), ← comapIffValuation_6, e']; exact wp p h) (pp p h) n)
    (fun i => (e'.ge (wyImpl p h i) : y' i ∈ O'.comap (algebraMap k' ℂ))) hOrd_6 ((subgroupInProof_2 _ aevalIdentity_14).trans f1) fun c => by
      simp only [hLogBound_4, u1, primrecGtUnpair, subgroupInProof_2 _ (hPowIdentity_18 c)]

end PureShimura.H.U
