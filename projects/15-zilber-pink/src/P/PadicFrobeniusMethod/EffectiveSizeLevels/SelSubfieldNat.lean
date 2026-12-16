import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.PrimrecPrimrecRelConditionMap
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.PrimeSubalgebraCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.TopMatrixCondition
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius
open Matrix Dt TrivSqZeroExt
section
variable {p n l m : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l} {R A A' : Type} [CommRing R] [CommRing A] [CommRing A'] {a : HasDerivAtCondition n m R}
end
theorem selSubfieldNat (elimBound : SubringCountableCondition) (subfieldNat : MvPolynomialTopCondition_12) (fb : MvPolynomialTopCondition_2) (sumIdentity_59 : SpecialPointFrobenius.MvPolynomialTopCondition_56) (grp : MvPolynomialTopCondition_7) (natIdealIdentity : MvPolynomialTopCondition_11) : MvPolynomialTopCondition_100 := fun D C g selImpl => by
  obtain ⟨c1, -, subfieldNat⟩ := subfieldNat D C g selImpl
  obtain ⟨c2, -, fb⟩ := fb _ _ g.H g.hH.1
  obtain ⟨c3Impl, -, sumIdentity_59⟩ := sumIdentity_59 D C g selImpl
  obtain ⟨ofNatCond, -, grp⟩ := grp D C g selImpl
  obtain ⟨ofNatCond_2, -, natIdealIdentity⟩ := natIdealIdentity D C g selImpl
  refine ⟨c1 + c2 + c3Impl + ofNatCond + ofNatCond_2 + 1, by omega, fun p hp e eg hc y u ⟨hy, ⟨T, hT, hν⟩, hq⟩ m0 => ?_⟩
  obtain ⟨γ, hBsInProof, lieSubalgebraLieSpan⟩ := (grp p e eg (by omega)).2.2.2.1 _ _ _ m0
  replace subfieldNat := subfieldNat p e eg (by omega) 3
  replace sumIdentity_59 := sumIdentity_59 p e eg (by omega) 3
  replace natIdealIdentity := (natIdealIdentity p e eg (by omega)).2
  subst eg
  have B := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨i₁, h1⟩ := Function.ne_iff.1 (B.model.ne y hy)
  haveI : Nonempty _ := ⟨i₁⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => e.v.ν (C.θ 3 y i)
  have h2 : 0 < e.v.ν (C.θ 3 y i) := (e.v.ν.pos h1).trans_le (hi i₁)
  have h3 : ∀ j, e.v.ν (C.θ 3 y j / C.θ 3 y i) ≤ 1 := fun j => by rw [map_div₀]; exact div_le_one_of_le₀ (hi j) h2.le
  have ch : matrixInProof_3.HasDerivAtCondition e.w C i y := ⟨hy, e.v.ν.pos_iff.1 h2, fun j => (e.valuationLePow_2 _).2 (h3 j), T, hT, fun j hj => e.ackMembership (by
    rw [SubgroupZModCondition.dNotMemAdjoin, (ciSup_le hi).antisymm (le_ciSup (Finite.bddAbove_range fun i => e.v.ν (C.θ 3 y i)) i),
      ← div_eq_one_iff_eq (pow_pos h2 _).ne', ← map_pow, ← map_div₀, ← Finset.prod_const, ← Finset.prod_div_distrib,
      ← Finset.mul_prod_erase _ _ hj, map_mul] at hν
    exact (h3 j).antisymm (hν.ge.trans (mul_le_of_le_one_right (e.v.ν.nonneg _)
      ((e.valuationLePow_2 _).1 (prod_mem fun k _ => (e.valuationLePow_2 _).2 (h3 k))))))⟩
  have fx : ∀ i j, e.v.σ (C.θ 3 y i / C.θ 3 y j) = C.θ 3 y i / C.θ 3 y j := fun i j => sub_eq_zero.1 (e.v.ν.eq_zero.1
    ((le_of_forall_pos_le_add fun ε h => by
      obtain ⟨q, k⟩ := hq i j _ (half_pos h)
      have := e.v.ν.sub_le (e.v.σ (C.θ 3 y i / C.θ 3 y j)) q (C.θ 3 y i / C.θ 3 y j)
      rw [e.v.ν.map_sub q, show ∀ a, e.v.σ a - (q : ℂ) = e.v.σ (a - q) from fun a => by rw [map_sub, map_ratCast], (e.v.fr _).1] at this
      linarith).antisymm (e.v.ν.nonneg _)))
  obtain ⟨a, ha, x, E, on, fr⟩ := e.matrixInProof_50.hValuationStrictBound 1 i y one_pos ch fun j => e.valuationStrictBound_2.2 (by
    have := (e.v.fr _).2 (h3 j)
    rw [pow_one]
    rwa [fx, e.v.ν.map_sub] at this)
  obtain ⟨i₀, f, co, -⟩ := e.matrixInProof_50.fn 3 a ha
  let σ' : e.w.V →+* e.w.V := (e.v.σ.toRingHom.comp e.w.V.subtype).codRestrict e.w.V fun a =>
    (e.valuationLePow_2 _).2 ((e.v.fr _).1.trans_le ((e.valuationLePow_2 _).1 a.2))
  have mvPolynomialBound_2 : σ'.comp x = x := by
    obtain ⟨y₁, E₁, oneMemPow⟩ := e.matrixInProof_50.all a ha (σ'.comp x)
    have k := co _ _ _ on
    have k1Impl := co _ _ _ oneMemPow
    obtain ⟨γ₀, analyticAtInProof, e0⟩ := (B.sep y₁ k1Impl.1.1 y hy).1 ⟨_, div_ne_zero k.1.2.1 k1Impl.1.2.1, funext fun j => by
      have : C.θ 3 y₁ j / C.θ 3 y₁ i₀ = C.θ 3 y j / C.θ 3 y i₀ := by rw [← k1Impl.2, ← fx, ← k.2]; rfl
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_div_assoc, this, mul_div_cancel₀ _ k.1.2.1]⟩
    refine ((a.metricStrictBound x y E on y).1 ⟨i, ch, ch, fun _ _ _ => by simp⟩).unique ⟨⟨E₁ * matrixInProof_3.idealEqFinrank (algebraMapIffMul γ₀)⁻¹, ((a.fr _ _ _ oneMemPow).2.2 _ _).2
      ⟨γ₀, analyticAtInProof, e0, by rw [← K.castInProof_4, Matrix.mul_assoc, ← castEqMatrix, K.mulEqOne_2 (K.subMembershipAddIff analyticAtInProof), singleIdentity_4, Matrix.mul_one]⟩⟩, fun r => ?_⟩
      ⟨⟨E, on⟩, fun _ => by simp⟩
    have := Valuation.map_add_lt _ (fr r) (e.valuationStrictBound_2.2 ((e.v.fr _).2 ((e.valuationLePow_2 _).1 (x r).2)))
    rw [pow_one, sub_add_sub_cancel', Valuation.map_sub_swap] at this
    exact this
  obtain ⟨h, h4, h5⟩ := e.matrixInProof_50.eta 3 a ha i₀ f co
  have p0 : (p : IsLocalRing.ResidueField e.w.V) = 0 := (map_natCast (IsLocalRing.residue _) p).symm.trans
    ((IsLocalRing.residue_eq_zero_iff _).2 ((e.w.V.valuation_lt_one_iff _).2 e.w.lt))
  obtain ⟨s, hs⟩ := arithmeticEqMvPolynomial ((IsLocalRing.residue _).comp x) a.d a.t a.dt (fun r hr => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hr
    simp [p0]) f h h4 h5
  obtain ⟨ξ, rfl⟩ := sumIdentity_59 a ha x (fun j => f (s j)) ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 hs) fun j =>
    ⟨⟨⟨x (f (s j)), (e.hK.2 _).2 fun ε h => ((co _ _ _ on).2 (s j)).symm ▸ (hq _ _ ε h).elim fun q k =>
      ⟨q, SubfieldClass.ratCast_mem _ q, k⟩⟩, (x _).2⟩, rfl⟩
  have hRingHomIdentity_11 : e.toRingHomSubtype.comp ξ = ξ := RingHom.ext fun r => Subtype.ext (Subtype.ext ((e.hK.1 _).trans
    (congrArg Subtype.val (DFunLike.congr_fun mvPolynomialBound_2 r))))
  obtain ⟨φ, hφ⟩ := (subfieldNat a ha).1
  obtain ⟨⟨G, subgroupInProof_16, mvPolynomialInProof_1031⟩, mvPolynomialEval_5⟩ := fb ⊤ p e.μ hp.out (by omega) (fun i => by
    have := e.hH.2.2 i
    have := (e.s.w i).2
    show |e.H.wt i ⬝ᵥ e.μ| ≤ 1
    rw [abs_le]
    omega) _ _ _ ((subfieldNat a ha).2 φ hφ).1 _ e.toRingHomSubtype ξ (elimBound.2 p e.toLoc).2.1 (elimBound.2 p e.toLoc).2.2.2.1
  have monoMvPolynomial : G.map e.toRingHomSubtype = G := mvPolynomialInProof_1031 _ (by have := subgroupInProof_16.map e.toRingHomSubtype rfl; rwa [hRingHomIdentity_11] at this)
  have u : IsUnit (G.map e.W.subtype) := by
    obtain ⟨k, a, rfl⟩ := (mvPolynomialEval_5 G subgroupInProof_16).1
    rw [Matrix.map_mul, derivationSubmodule, diagonal_map (map_zero _)]
    refine (isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i => Ne.isUnit ?_)).mul (a.1.1.map e.W.subtype.mapMatrix)
    rw [map_pow, map_natCast]
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)
  have polynomialInProof : ∀ k ∈ existsSingle D p 3, ∀ h, h = 1 → RelativeInequalityAt (⟨y, k, E⟩ : Pt e) a (e.ι.comp ξ) h := fun k hk h e1 =>
    ⟨ha, ⟨⟨i, ch⟩, hk.1⟩, _, Eq.rfl' _, hk, E, on, by rw [e1, Matrix.one_mul]⟩
  have mk : intermediateFieldMatrix (⟨y, 1, E⟩ : Pt e) 1 ((p : e.K) • (G.map e.W.subtype)⁻¹) := ⟨one_mem _, a, ξ,
    polynomialInProof 1 K.oneMemExistsSingle _ (Matrix.map_one _ (map_zero _) (map_one _)), φ, G, hφ, subgroupInProof_16, by
      rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, Matrix.smul_mul, (matrixRange u).2]⟩
  have wn := (natIdealIdentity _ _ _ mk).2.1
  rw [inv_one, Matrix.one_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one] at wn
  refine ⟨E, _, γ, lieSubalgebraLieSpan, rfl, ⟨1, one_mem _, isUnit_one, blockTriangularIff.2 blockTriangular_one, mk⟩, ?_, hBsInProof, ⟨a, _, _, 1, polynomialInProof 1 K.oneMemExistsSingle _ rfl,
    polynomialInProof _ (K.mulMemExistsSingle K.oneMemExistsSingle hBsInProof) _ (Matrix.map_one _ (map_zero _) (map_one _)),
    fun r => (congrArg Subtype.val (DFunLike.congr_fun mvPolynomialBound_2 r)).symm, y, _, γ, E, m0, lieSubalgebraLieSpan, ?_⟩, wn⟩
  · rw [Nat.cast_smul_eq_nsmul]
    refine (map_nsmul e.σ.toRingHom.mapMatrix p _).trans (congrArg (p • ·) ((map_inv' u e.σ.toRingHom).trans (congrArg _ ?_)))
    exact congrArg (·.map e.W.subtype) monoMvPolynomial
  · rw [show γ * (1 : FlipCondition D.n (expAevalIdentity p)) = 1 * γ by simp]
    exact Eq.rfl' _
end PureShimura.PadicFrobenius
