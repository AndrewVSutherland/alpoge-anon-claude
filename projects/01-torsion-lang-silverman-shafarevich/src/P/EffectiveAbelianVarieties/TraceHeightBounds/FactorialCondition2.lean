import P.EffectiveAbelianVarieties.TraceHeightBounds.FactorialCondition
import P.EffectiveAbelianVarieties.TraceHeightBounds.ExistsRelInfinitePlace
import P.EffectiveAbelianVarieties.TraceHeightBounds.FourMvPolynomial
import P.EffectiveAbelianVarieties.TraceHeightBounds.EvalEqZero2
import P.FaltingsHeightBounds.ThetaUniformization.InjInjectiveEq

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K AlgebraicNumberSetting AllData ComplexTori.T ChartsAndUniformization ThetaConstants ThetaConstants.repEqZero BotLtDvdMulTheory Matrix Module CategoryTheory

variable {K : snocLast} [NumberField K] {A : OverSpecGrpGaloisData K} {e : AlgebraicNumbers →+* ℂ} {g N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}
  {j : V (Fin g) →+ EncArrTopEncData A e}

theorem existsNumberFieldFinrank_8 (t : subringInProof_7 A Ω j) (principal : ∀ l, j (weierstrassPIdentity l) = 0) (N₀ : N ≠ 0) (h8Impl : 8 ∣ N) :
    ∃ (L : snocLast) (_ : NumberField L), K ≤ L ∧ finrank ℚ L ≤ ((4 * N ^ 2) ^ (2 * g)).factorial * finrank ℚ K * 16 ∧
      ∀ (τ : RingAut ℂ) a, (∀ x : L, τ (e x) = e x) → specMapImpl (τ : ℂ →+* ℂ) ≫ (j a).xIdentity_2 = (j a).xIdentity_2 → ∀ b c,
        τ (periodPair N Ω (mapsToIdentity Ω a) c / periodPair N Ω (mapsToIdentity Ω a) b) = periodPair N Ω (mapsToIdentity Ω a) c / periodPair N Ω (mapsToIdentity Ω a) b := by
  have n₀ : 4 * N ^ 2 ≠ 0 := by positivity
  have fin := E3.nsmulAddMonoidHomInProof ChartsAndUniformization.finInf A n₀
  obtain ⟨M, _, le, deg, fix⟩ := yIdentity_2 (DistribMulAction.toAddMonoidEnd (DualCondition K) (AllData.MatrixMvPolynomialMatrixZeroLocus A)) fin
    (t.dim ▸ (ChartsAndUniformization.finInf _ A _ n₀).2.le) (E3.pIdentity_2 fin)
  obtain ⟨ε, hε⟩ := ThetaConstants.K.algebraicNumbersIdentity_2 e
  have root : e (ε (1 / 8)) = ex (1 / 8) := by simpa using hε (1 / 8)
  obtain ⟨L, _, le', mem, totalDegreeLeMul, -⟩ := zIdentity_5 (K := M) (ζ := ε (1 / 8)) (N := 16) (by decide)
    (e.injective (by
      rw [map_pow, root, map_one, ← zpow_natCast, ← mulEqPow_3]
      exact (congrArg ex (by norm_num)).trans (mulEqOne_10 1)))
  refine ⟨L, ‹_›, le.trans le', totalDegreeLeMul.trans (Nat.mul_le_mul_right _ deg), fun τ a hτ q b c => ?_⟩
  have hσ (z) (m : z ∈ K) : τ (e z) = e z := hτ ⟨z, le' (le m)⟩
  obtain ⟨γ, hγ⟩ := existsIsAlgClosureAlgebraicNumbers e hσ
  obtain ⟨d, hd⟩ := (injInjectiveEq_2 (hσ := hσ) t principal N₀ h8Impl (root ▸ hτ ⟨_, mem⟩) fun Q o => by
    obtain ⟨Q, rfl⟩ := pIdentity_3 (isAlgebraicAlgebraicNumbers ChartsAndUniformization.finInf) rfl n₀ o
    exact ((subgroupRingAut.hIdentity_2 rfl _ _ (algebraMapIdentity_24 hσ) Q).trans (subgroupRingAut.hIdentity_2 (RingHom.ext fun z => (hγ z).symm) _ _ _ Q).symm).trans
      (congrArg _ (show γ • Q = Q from (fix γ).1 (fun z m => e.injective ((hγ z).symm.trans (hτ ⟨z, le' m⟩))) Q
        (injectiveInProof_3 A e rfl (((Pt.map A e rfl).map_nsmul _ _).trans (o.trans (map_zero _).symm)))))).2 a a
    (AllData.Pt.ext q)
  have d₀ : d ≠ 0 := fun o => (addSubgroupInProof_9 t.sg (even_iff_two_dvd.2 (.trans (by decide) h8Impl)) N₀).2
    (mapsToIdentity Ω a) (funext fun c => by simpa [o] using congrFun hd c)
  rw [map_div₀, congrFun hd, congrFun hd]
  exact mul_div_mul_left _ _ d₀

theorem SpaceAnalyticOnNhdCondition.dimKer {d c D : ℕ} (hc : SpaceAnalyticOnNhdCondition g N D c fun _ => True) (N₀ : N ≠ 0) (h8Impl : 8 ∣ N)
    (hD : ((4 * N ^ 2) ^ (2 * g)).factorial * d * 16 = D) : NumberFieldMatrixCondition_32 g N d (c + D) := by
  intro K _ A σ U t u Ω T P a hK dim x s T₀ ker ha dense
  obtain ⟨e, rfl⟩ : ∃ e : AlgebraicNumbers →+* ℂ, e.comp (algebraMap K AlgebraicNumbers) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K AlgebraicNumbers := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : AlgebraicNumbers →ₐ[K] ℂ).comp_algebraMap⟩
  replace x : OpensSurjSurjectiveData (X := comapIffValuation A) t u := ⟨x.1, x.2, x.3, x.4⟩
  obtain ⟨R, hR⟩ := s.algebraMapEqAeval
  let j : V (Fin g) →+ EncArrTopEncData (comapIffValuation A) e := (u.comp T.mulVecLin.toAddMonoidHom).comp R.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = u (T *ᵥ mapsToIdentity Ω a) := by rw [← hR]; rfl
  have principal (l) : j (weierstrassPIdentity l) = 0 := (hj _).trans ((ker _).2 ⟨Sum.elim l.1 l.2, inlEqFromCols Ω (Sum.elim l.1 l.2)⟩)
  obtain ⟨L, _, le, deg, fix⟩ := existsNumberFieldFinrank_8 (A := comapIffValuation A) (j := j) ⟨dim, s, ⟨fun a z => by
    obtain ⟨l, q⟩ := (ker _).1 ((hj a).symm.trans z)
    rw [← inlEqFromCols, ← hR] at q
    exact addSubgroupIff.2 ⟨_, R.injective q⟩, 1, one_ne_zero, fun l q => (addSubgroupIff.1 q).elim fun v q => by
      rw [one_smul, q, principal]⟩, U, t, u, T, x, T₀, hj⟩ principal N₀ h8Impl
  replace deg : finrank ℚ L ≤ D := deg.trans (hD ▸ by gcongr)
  have E := addSubgroupInProof_9 s (even_iff_two_dvd.2 (.trans (by decide) h8Impl)) N₀
  have mor (n : ℕ) : (j (n • a)).xIdentity_2 = specMapImpl (e.comp (algebraMap K AlgebraicNumbers)) ≫ (n • P).xIdentity_2 := by
    rw [map_nsmul, hj]
    exact congrArg GaloisIsCommMonObjOfIsProperOfTheory.Pt.xIdentity_2 ((congrArg (n • ·) ha).trans (map_nsmul _ n P).symm)
  have value (b) : ∃ κ : ℂ, κ ≠ 0 ∧ valuationIdentity_4 N Ω (N • b) = κ • periodPair N Ω (mapsToIdentity Ω b) := ⟨_, SpanBoundArithmeticActionCondition.valueNeZero _, by
    rw [← s.inlIdentityEqPow, ← Nat.cast_smul_eq_nsmul ℝ]
    exact funext fun c => valuationIdentityEqIntermediate s _ c⟩
  have rep (n : ℕ) : ∃ y, IdealSpanCondition (e.comp (algebraMap L AlgebraicNumbers)) y (valuationIdentity_4 N Ω (n • N • a)) := by
    obtain ⟨κ, infinitePlaceInProof, q⟩ := value (n • a)
    obtain ⟨b, hb⟩ := Function.ne_iff.1 (E.2 (mapsToIdentity Ω (n • a)))
    choose _ y hy using fun c => ThetaCharacteristics.K.aMemRange 1 (e.comp (algebraMap L AlgebraicNumbers)).fieldRange fun τ hτ =>
      fix τ (n • a) (fun x => hτ _ ⟨x, rfl⟩) (by
        rw [mor, ← Category.assoc, MvPolynomialAlgebraicNumbers.specMapIdentity_2, algebraMapIdentity_24 fun z m => hτ _ ⟨⟨z, le m⟩, rfl⟩]) b c
    refine ⟨y, _, mul_ne_zero infinitePlaceInProof hb, (congrArg _ (smul_comm ..)).trans (q.trans (funext fun c => ?_))⟩
    rw [Pi.smul_apply, Pi.smul_apply, Function.comp_apply, hy, one_pow, pow_one, smul_eq_mul, smul_eq_mul, mul_assoc,
      mul_div_cancel₀ _ hb]
  choose y hy using rep
  let W := (T.toLinearEquiv' (T.invertibleOfIsUnitDet T₀.isUnit)).toContinuousLinearEquiv
  let o : MatrixValuationIdentityDenseLogData g N L := ⟨Ω, N • a, _, y, s, hy, fun Q n hQ zero b => by
    obtain ⟨κ, -, q⟩ := value ((N : ℝ)⁻¹ • b)
    rw [← aIdentity_8 N₀ b, q, mvPolynomialIdentity_5 hQ, ← W.symm_apply_apply (mapsToIdentity Ω _)]
    refine mul_eq_zero_of_right _ (evalEqZero_49 (A := comapIffValuation A) (P := fun n : ℕ => (n • P :)) x
      (e.comp (algebraMap L AlgebraicNumbers)) (E.1.comp W.symm.differentiable) (fun z => E.2 _) (fun τ z p q => ?_) dense
      (z := fun n => W (mapsToIdentity Ω (n • a))) (fun n => (congrArg Pt.xIdentity_2 (hj _)).symm.trans (mor n)) hQ (fun n => ?_) _)
    · obtain ⟨z, rfl⟩ := W.surjective z
      obtain ⟨z, rfl⟩ := hR ▸ R.surjective z
      rw [Function.comp_apply, W.symm_apply_apply]
      exact fix τ z p (hj z ▸ q)
    · obtain ⟨κ, infinitePlaceInProof, q⟩ := value (n • a)
      have := zero n
      rw [smul_comm, q, mvPolynomialIdentity_5 hQ] at this
      rw [Function.comp_apply, W.symm_apply_apply]
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ infinitePlaceInProof)⟩
  exact ⟨L, ‹_›, o, le_add_left deg, rfl, rfl, o.existsRelInfinitePlace N₀ (.trans (by decide) h8Impl), fun η k =>
    (hc L o η deg trivial k).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 le_self_add) k.valueNonneg_3)⟩

theorem factorialCondition_14 : FactorialCondition_21 := fun algebraicIndependentIdentity g N _ g₀ hN h8Impl =>
  ((fourMvPolynomial g N _ g₀ hN (.trans (by decide) h8Impl)).1 algebraicIndependentIdentity).elim fun _ hc =>
    ⟨_, hc.dimKer (lt_of_lt_of_le (by unfold factorialInProof; positivity) hN).ne' h8Impl rfl⟩

end ExplicitAbelianVarieties
