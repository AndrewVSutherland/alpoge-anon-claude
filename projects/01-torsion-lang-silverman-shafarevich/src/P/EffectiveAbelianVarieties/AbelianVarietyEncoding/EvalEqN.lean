import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.IsForm
import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.RangeSumCondition

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K ThetaCharacteristics.K.SpanBoundArithmeticActionCondition Matrix GaloisIsCommMonObjOfIsProperOfTheory ThetaConstants.K

theorem rangeSumIdentity_2 : ∃ D T : ℕ → ℕ, Computable D ∧ Computable T ∧ ∀ (g N M : ℕ) (W : ℕ → ℕ → AlgebraicNumbers) (y : ℕ → AlgebraicNumbers)
    (ζ : AlgebraicNumbers) (e : AlgebraicNumbers →+* ℂ), M ≠ 0 → 8 ∣ N → N ∣ M → e ζ = ex (1 / M ^ 2) →
    (∀ j < M ^ g * M ^ g, y j = W (rangeSum_2 (N * M) g (castLEInProof_3 M g j) (castLEInProof_2 M g j)) 0) →
    ((∃ (Ω : _) (κ : ℂ), subringMvPolynomial Ω ∧ κ ≠ 0 ∧ ∀ (l : toLexInProof (Fin g) (N * M)) (b : toLexInProof (Fin g) N),
        valuationIdentity_4 N Ω (nNeValuation M (up l)) b = κ * e (W (finProdFinEquivFinFunctionFinEquiv l) (finProdFinEquivFinFunctionFinEquiv b))) ↔
      ((polynomialInProof_3 fun b => y (ixImpl g M b) ≠ 0) ∧ MvPolynomialTotalDegreeCondition_2 ζ (D (g + M)) (T (g + M)) fun b => y (ixImpl g M b)) ∧
        ∀ L < (N * M) ^ g * (N * M) ^ g, ∀ B < N ^ g * N ^ g, RangeSumCondition g N M ζ W L B) := by
  obtain ⟨D, hD, null⟩ := subringMembership_13
  obtain ⟨A, hA, -, distBound_76⟩ := frameInProof.sumEqZero_8
  refine ⟨D, fun n => A n * (D n + 1), hD, Primrec.nat_mul.to_comp.comp hA (Computable.succ.comp hD),
    fun g N M W y ζ e M₀ h8Impl hM z hy => ?_⟩
  have := NeZero.mk M₀
  have : NeZero N := ⟨ne_zero_of_dvd_ne_zero M₀ hM⟩
  have val (Ω) (c : toLexInProof (Fin g) M) : intermediateFieldInProof Ω (ChartsAndUniformization.existsEncArr (ChartsAndUniformization.natDegreeEqEval c)) = intermediateFieldInProof_3 M Ω c :=
    congrArg _ (by ext <;> simp [mvPolynomialEqAeval, ChartsAndUniformization.existsEncArr, ChartsAndUniformization.natDegreeEqEval])
  have rule {κ} (infinitePlaceInProof : κ ≠ 0) (L B) :
      RangeSumCondition g N M (e ζ) (fun L B => κ * e (W L B)) L B ↔ RangeSumCondition g N M ζ W L B := by
    simp only [RangeSumCondition]
    rw [mul_assoc, mul_left_comm _ κ, mul_right_inj' infinitePlaceInProof, ← map_pow, ← map_pow, ← map_mul, ← map_mul, e.injective.eq_iff]
  refine ⟨fun ⟨Ω, κ, h, infinitePlaceInProof, w⟩ => ?_, fun ⟨⟨mulIdentity_5, aevalNeEval⟩, w⟩ => ?_⟩
  · have col (r : toLexInProof (Fin g) M) : intermediateFieldInProof_3 M Ω r = κ * e (W (rangeSum_2 (N * M) g (castLEInProof_3 M g (finProdFinEquivFinFunctionFinEquiv r))
        (castLEInProof_2 M g (finProdFinEquivFinFunctionFinEquiv r))) 0) := by
      have le := Nat.le_mul_of_pos_left M (NeZero.pos N)
      have := w (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le) 0
      beta_reduce at this
      rw [valuationIdentityEqIntermediate h, algebraicIndependentEqZero, show mvPolynomialEqAeval (0 : toLexInProof (Fin g) N) = 0 by ext <;> simp [mvPolynomialEqAeval], ← rangeSumIdentity (s := N * M)
        (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le) (symmApplyApplyEq r),
        ← rangeSumIdentity (f := 0) (f' := 0) 0 (by simp)] at this
      refine (congrArg (intermediateFieldInProof Ω) (wittVectorIdentity r)).trans (.trans (b := intermediateFieldInProof Ω (nNeValuation M (up (m := N * M)
        (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le)))) rfl ?_)
      simpa [sym, rangeSum_2, ex] using this
    have v (r : toLexInProof (Fin g) M) : intermediateFieldInProof Ω (ChartsAndUniformization.existsEncArr (ChartsAndUniformization.natDegreeEqEval r)) = κ * e (y (ixImpl g M r)) := by
      rw [val, hy _ (ixImpl g M r).2]
      exact col r
    refine ⟨⟨fun b => (frameInProof.polynomialNeZero_3 (h8Impl.trans hM) M₀ h b).imp fun c o =>
      ⟨o.1, fun q => o.2 (by rw [v, q, map_zero, mul_zero])⟩, fun l le x hx => ?_⟩, fun L hL B hB => ?_⟩
    · have := distBound_76 g M l (.trans (by decide) (h8Impl.trans hM)) M₀ (fun m => e (x m)) (fun P lt => by
        simpa only [← z, ThetaConstants.K.row, map_zpow₀, map_sum, map_mul, map_zero] using congrArg e (hx P (Nat.cast_le.2
          (lt.le.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ le)))))) Ω h
      simp only [frameInProof.normedFieldEqNorm, v, Finset.prod_mul_distrib, mul_left_comm _ (∏ _ : Fin l, κ), ← Finset.mul_sum, ← map_prod,
        ← map_mul, ← map_sum] at this
      exact (map_eq_zero e).1 ((mul_eq_zero.1 this).resolve_left (Finset.prod_ne_zero_iff.2 fun _ _ => infinitePlaceInProof))
    · obtain ⟨l, hl⟩ := (ixImpl g (N * M)).surjective ⟨L, hL⟩
      obtain ⟨b, hb⟩ := (ixImpl g N).surjective ⟨B, hB⟩
      obtain rfl : finProdFinEquivFinFunctionFinEquiv l = L := congrArg Fin.val hl
      obtain rfl : finProdFinEquivFinFunctionFinEquiv b = B := congrArg Fin.val hb
      exact (rule infinitePlaceInProof _ _).1 (z ▸ (powIffValuationIdentity hM h col l b).2 (w l b))
  obtain ⟨κ, Ω, infinitePlaceInProof, h, v⟩ := null g M AlgebraicNumbers e ζ z (h8Impl.trans hM) M₀ _ mulIdentity_5 fun l le x hx => aevalNeEval l le x fun P _ => hx P le_top
  exact ⟨Ω, κ, h, infinitePlaceInProof, fun l b => (powIffValuationIdentity (W := fun L B => κ * e (W L B)) hM h (fun r => (val Ω r).symm.trans
    ((v r).trans (congrArg (κ * e ·) (hy _ (ixImpl g M r).2)))) l b).1 (z ▸ (rule infinitePlaceInProof _ _).2 (w _ (ixImpl g _ l).2 _ (ixImpl g _ b).2))⟩

theorem AlgebraicNumbersValuationIdentity_2.evalEqN {ζ : AlgebraicNumbers} {g N M : ℕ} {w : toLexInProof (Fin g) (N * M) → toLexInProof (Fin g) N → AlgebraicNumbers}
    (h : AlgebraicNumbersValuationIdentity_2 ζ (M := M) w) (M₀ : M ≠ 0) (h8Impl : 8 ∣ N) (hM : N ∣ M) {e : AlgebraicNumbers →+* ℂ} (he : e ζ = ex (1 / M ^ 2)) :
    ∃ (Ω : _) (κ : ℂ), subringMvPolynomial Ω ∧ κ ≠ 0 ∧ ∀ l b, valuationIdentity_4 N Ω (nNeValuation M (up l)) b = κ * e (w l b) := by
  obtain ⟨D, T, -, -, key⟩ := rangeSumIdentity_2
  obtain ⟨e', Ω, κ, heImpl, k⟩ := h
  have inj (s : ℕ) : Function.Injective (finProdFinEquivFinFunctionFinEquiv : toLexInProof (Fin g) s → ℕ) :=
    Fin.val_injective.comp (ixImpl g s).injective
  obtain ⟨W, hW⟩ : ∃ W : ℕ → ℕ → AlgebraicNumbers, ∀ l b, w l b = W (finProdFinEquivFinFunctionFinEquiv l) (finProdFinEquivFinFunctionFinEquiv b) :=
    ⟨Function.extend finProdFinEquivFinFunctionFinEquiv (fun l => Function.extend finProdFinEquivFinFunctionFinEquiv (w l) 0) 0, fun l b => by
      rw [(inj _).extend_apply, (inj _).extend_apply]⟩
  simp only [hW] at k ⊢
  exact (key g N M W _ ζ e M₀ h8Impl hM he fun _ _ => rfl).2 ((key g N M W _ ζ e' M₀ h8Impl hM heImpl fun _ _ => rfl).1 ⟨Ω, κ, k⟩)

end ExplicitAbelianVarieties
