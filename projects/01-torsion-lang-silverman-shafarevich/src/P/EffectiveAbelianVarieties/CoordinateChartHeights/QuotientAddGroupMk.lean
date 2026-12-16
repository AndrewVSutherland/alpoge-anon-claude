import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.IsAdmissible
import P.EffectiveAbelianVarieties.TraceHeightBounds.IsOfFinOrderEqIntermediateField
import P.EffectiveAbelianVarieties.ComputableUniformBounds.IsHomogeneousIffClosure
import P.EffectiveAbelianVarieties.ThetaValueIntegrality.ExistsIsThetaCastSmulEqNsmul
import P.EffectiveAbelianVarieties.ComputableUniformBounds.UnivIdentity
import P.EffectiveAbelianVarieties.ThetaCharacteristics.SubringMembership

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K ThetaCharacteristics.K.SpanBoundArithmeticActionCondition Matrix GaloisIsCommMonObjOfIsProperOfTheory MvPolynomial

variable {g k m N M r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {κ : ℂ} {e : AlgebraicNumbers →+* ℂ}

def mkInProof (g : ℕ) : ((Fin g → ℤ) × (Fin g → ℤ)) →+ V (Fin g) := .mk' weierstrassPIdentity addIdentity_8

noncomputable def quotientAddGroupMk (h : subringMvPolynomial Ω) (k₀ : k ≠ 0) {L : AddSubgroup ((Fin g → ℤ) × (Fin g → ℤ))}
    (hL : ∀ l, k • l ∈ L) : UniformlyEncardCondition g k (V (Fin g) ⧸ L.map (mkInProof g)) ⊥ where
  Ω := Ω
  map := QuotientAddGroup.mk' _
  action := 1
  pNeEval := h
  ne_zero := k₀
  surjective := QuotientAddGroup.mk'_surjective _
  integral a ha := ((QuotientAddGroup.eq_zero_iff a).1 ha).imp fun _ e => e.2.symm
  exponent l := (QuotientAddGroup.eq_zero_iff _).2 ⟨_, hL l, map_nsmul (mkInProof g) k l⟩
  conjugate σ := by
    obtain rfl : σ = 1 := Subsingleton.elim ..
    refine ⟨intermediateFieldInProof Ω, h.differentiableAtGtTop, fun l hl => ?_, fun n _ => ⟨.id, 1, fun a _ => ⟨rfl, (one_mul _).symm, fun _ _ => rfl⟩⟩⟩
    obtain ⟨l, -, rfl⟩ := (QuotientAddGroup.eq_zero_iff l).1 hl
    rw [← map_nsmul]
    refine (h.intermediateFieldIdentity_2 _).trans ?_
    rw [Even.neg_one_zpow, one_smul]
    rw [Prod.smul_fst, smul_dotProduct, nsmul_eq_mul]
    exact Even.mul_right (by decide) _

theorem WittVectorMvPolynomialCondition.fEqZero_48 {F : V (Fin g) → ℂ} (hF : WittVectorMvPolynomialCondition N Ω r F) (h : subringMvPolynomial Ω) (hN : Even N) (M₀ : M ≠ 0)
    (hM : N * r ∣ M) (z : ∀ l : toLexInProof (Fin g) (N * M), F (nNeValuation M (up l)) = 0) : F = 0 := by
  by_contra F₀
  obtain ⟨l, hl⟩ := hF.evalNeZero_3 h hN M₀ hM F₀
  have := NeZero.mk (mul_ne_zero (left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero M₀ hM)) M₀)
  have M₁ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
  obtain ⟨s, hs⟩ := polynomialIdentity (m := N * M) l
  obtain ⟨q, hq⟩ := hs 0
  rw [show up (0 : toLexInProof (Fin g) (N * M)) = 0 from rfl, zero_add, zero_add] at hq
  have e : nNeValuation M l = nNeValuation M (up s) + (N : ℝ) • weierstrassPIdentity q := by
    rw [hq, nNeValuation, nNeValuation, addIdentity_8, symEq]
    push_cast
    match_scalars <;> field_simp
  exact mul_ne_zero (valueNeZero _) (e ▸ hl) ((congrFun (hF.period q) _).trans (z s))

theorem isAlgebraicValuationIdentity (h : subringMvPolynomial Ω) (infinitePlaceInProof : κ ≠ 0) (alg : ∀ b, IsAlgebraic ℚ (intermediateFieldInProof_3 8 Ω b / κ)) (M₀ : M ≠ 0)
    (two : 2 ∣ M) (hM : N ∣ M) (l) (b : toLexInProof (Fin g) N) : IsAlgebraic ℚ (valuationIdentity_4 N Ω (nNeValuation M l) b / κ) := by
  have root {ζ : ℂ} (k : IsOfFinOrder ζ) : IsAlgebraic ℚ ζ := by
    obtain ⟨n, n₀, e⟩ := isOfFinOrder_iff_pow_eq_one.1 k
    exact .of_pow n₀ (e ▸ isAlgebraic_one)
  obtain ⟨n, s, q⟩ := valuationIdentityEqPow h M₀ hM l b
  rw [q, mul_div_assoc, ← mulEqPow_3]
  refine IsAlgebraic.mul (by simpa using isAlgebraicInProof_12 (n * (1 / M ^ (2 : ℕ))))
    (isAlgebraicInProof_15 (α := toLexInProof (Fin g) 2) (y := fun s => intermediateFieldInProof_3 M Ω s / κ) (fun s => ?_) s)
  obtain ⟨u, s', t, hu, q⟩ := isOfFinOrderEqIntermediateField h M₀ two s
  have two : ((2 ^ g : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
  refine ⟨fun d => ((2 ^ g : ℕ) : ℂ)⁻¹ * (u d * (expInProof_5 Ω (t d) / κ) ^ 3), s', fun d =>
    (isAlgebraic_natCast _).inv.mul ((root (hu d)).mul (.pow ?_ 3)), ?_⟩
  · rw [← (inv_mul_eq_iff_eq_mul₀ (valueNeZero _)).2 (intermediateFieldEqExp h (t d)), mul_div_assoc]
    exact (isAlgebraicInProof_12 _).inv.mul (alg _)
  · rw [div_pow, ← inv_mul_cancel_left₀ two (intermediateFieldInProof_3 M Ω s ^ 4), q, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun d _ => by field_simp

namespace UniformlyEncardCondition
variable {C : Type} [AddCommGroup C] {X : UniformlyEncardCondition g k C ⊥}

theorem AddSubmonoidModelCondition.subsingletonElimInProof {F : V (Fin g) → ℂ} (h : X.AddSubmonoidModelCondition F) (σ) : X.ComplexCondition_3 σ F F := by
  obtain rfl : σ = 1 := Subsingleton.elim ..
  intro n a a' _ ha e
  rw [map_one, Module.End.one_apply, eq_comm, ← sub_eq_zero, ← map_sub] at e
  obtain ⟨z, hz⟩ := symEqZ e ha
  rw [show (16 * n) • a' = (16 * n) • a + 16 • n • (a' - a) by module]
  refine (h.addIdentity_207 (by rw [map_nsmul, e, smul_zero]) (z := 128 * z) ?_).symm
  rw [symIdentity_18] at hz
  rw [symIdentity_23, symIdentity_18]
  push_cast at hz ⊢
  linear_combination 128 * hz

theorem existsIsAlgebraic_2 (infinitePlaceInProof : κ ≠ 0) (M₀ : M ≠ 0) (hM : 16 * k ∣ M)
    (alg : ∀ b, IsAlgebraic ℚ (intermediateFieldInProof_3 8 X.Ω b / κ)) {w : toLexInProof (Fin g) (16 * k * M) → toLexInProof (Fin g) (16 * k) → AlgebraicNumbers}
    (hw : ∀ l b, valuationIdentity_4 (16 * k) X.Ω (nNeValuation M (up l)) b = κ * e (w l b)) {v : Fin m → _ → AlgebraicNumbers}
    (span : Submodule.span AlgebraicNumbers (Set.range v) =
      Submodule.span AlgebraicNumbers ((fun b l => w l b) '' {b | DetIdentityCondition X.map.ker ((16 : ℝ) • mvPolynomialEqAeval b)})) :
    ∃ ψ : Fin m → V (Fin g) → ℂ, X.IsThetaGenEvalIdentityActionData ψ ∧ (∀ i l, ψ i (nNeValuation M (up l)) = e (v i l)) ∧
      ∀ i (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (ψ i x) := by
  have add {F G} (h : X.AddSubmonoidModelCondition F) (h' : X.AddSubmonoidModelCondition G) : X.AddSubmonoidModelCondition (F + G) := ⟨h.1.add h'.1, fun l hl =>
    (_root_.funext fun a => mul_add ..).trans (congrArg₂ (· + ·) (h.2 l hl) (h'.2 l hl))⟩
  have zero : X.AddSubmonoidModelCondition 0 := by simpa using (intermediateFieldInProof_58 (X := X)).smul 0
  have value {b} (hb : DetIdentityCondition X.map.ker ((16 : ℝ) • mvPolynomialEqAeval b)) (x) : X.evalIdentity_10 b x = valuationIdentity_4 (16 * k) X.Ω x b := by
    rw [evalIdentity_10, ite_eq_left hb, valuationIdentityEqIntermediate X.pNeEval]
  have lift : ∀ u ∈ Submodule.span AlgebraicNumbers (Set.range v), ∃ F, X.AddSubmonoidModelCondition F ∧ (∀ l, F (nNeValuation M (up l)) = e (u l)) ∧
      ∀ (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (F x) := fun u hu => by
    rw [span] at hu
    induction hu using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨b, hb, rfl⟩ := h
      refine ⟨_, (evalIdentity_36 b).smul κ⁻¹, fun l => ?_, fun n x n₀ hx => ?_⟩
      · rw [Pi.smul_apply, value hb, hw, smul_eq_mul, inv_mul_cancel_left₀ infinitePlaceInProof]
      · obtain ⟨l, hl⟩ := X.integral _ (valueEqZero_119 hx (dvd_mul_left n M))
        obtain rfl : x = nNeValuation (M * n) l := by
          rw [nNeValuation, ← hl, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.2 (mul_ne_zero M₀ n₀))]
        rw [Pi.smul_apply, value hb, smul_eq_mul, inv_mul_eq_div]
        exact isAlgebraicValuationIdentity X.pNeEval infinitePlaceInProof alg (mul_ne_zero M₀ n₀)
          ((Dvd.dvd.trans ⟨8 * k, by ring⟩ hM).mul_right n) (hM.mul_right n) l b
    | zero => exact ⟨0, zero, fun _ => (map_zero e).symm, fun _ _ _ _ => isAlgebraic_zero⟩
    | add _ _ _ _ h h' =>
      obtain ⟨F, a, b, c⟩ := h
      obtain ⟨G, a', b', c'⟩ := h'
      exact ⟨_, add a a', fun l => by simp [b, b'], fun n x n₀ hx => (c n x n₀ hx).add (c' n x n₀ hx)⟩
    | smul t _ _ h =>
      obtain ⟨F, a, b, c⟩ := h
      exact ⟨_, a.smul (e t), fun l => by simp [b], fun n x n₀ hx =>
        (((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic t).algHom e.toRatAlgHom).mul (c n x n₀ hx)⟩
  choose ψ theta val alg using fun i => lift _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨ψ, ⟨theta, fun σ i => (theta i).subsingletonElimInProof σ, fun b => ?_⟩, val, alg⟩
  by_cases hb : DetIdentityCondition X.map.ker ((16 : ℝ) • mvPolynomialEqAeval b)
  swap
  · rw [evalIdentity_10, ite_eq_right hb]
    exact zero_mem _
  obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun AlgebraicNumbers).1 (span.ge (Submodule.subset_span ⟨b, hb, rfl⟩))
  have := (add (evalIdentity_36 b) (Finset.sum_induction (s := Finset.univ) _ _ (fun _ _ => add) zero
    fun i _ => (theta i).smul (-(κ * e (t i))))).formInProof.fEqZero_48 X.pNeEval (Even.mul_right (by decide) k) M₀
      (by rwa [mul_one]) fun l => by
        simp [value hb, hw, val, show w l b = _ from (congrFun ht l).symm, Finset.mul_sum, mul_assoc]
  rw [eq_neg_of_add_eq_zero_left this]
  exact neg_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

theorem IdealMvPolynomialCutMoveData.sumIff {ψ : Fin m → V (Fin g) → ℂ} {f Λ} (h : X.IdealMvPolynomialCutMoveData ψ f Λ) (s : X.IsThetaGenEvalIdentityActionData ψ) (M₀ : M ≠ 0)
    (hM : 16 * k * denseInProof g (16 * k) ∣ M) {v : Fin m → toLexInProof (Fin g) (16 * k * M) → AlgebraicNumbers}
    (val : ∀ i l, ψ i (nNeValuation M (up l)) = e (v i l)) {S : Set ((Fin (denseInProof g (16 * k)) → Fin m) → AlgebraicNumbers)}
    (kernel : ∀ u, (∀ l, ∑ μ, u μ * ∏ j, v (μ j) l = 0) ↔ u ∈ Submodule.span AlgebraicNumbers S) {y : Fin m → ℂ} (y₀ : y ≠ 0) :
    (∃ z, ∃ a : ℂ, y = a • f z) ↔ ∀ Q ∈ S, ∑ μ, e (Q μ) * ∏ j, y (μ j) = 0 := by
  refine ⟨fun ⟨z, a, q⟩ Q hQ => ?_, fun all => by_contra fun off => ?_⟩
  · obtain ⟨P, hP⟩ := X.pNeEval.algebraMapEqAeval
    obtain ⟨x, rfl⟩ := hP ▸ P.surjective z
    obtain ⟨c, -, hc⟩ := h.value x
    have hom : (∑ μ, MvPolynomial.C (e (Q μ)) * ∏ j, MvPolynomial.X (μ j) : MvPolynomial (Fin m) ℂ).IsHomogeneous
        (denseInProof g (16 * k)) := IsHomogeneous.sum _ _ _ fun μ _ => IsHomogeneous.C_mul (by
      simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ (μ j)) _
    have sec := WittVectorMvPolynomialCondition.eval (w := 1) (x := fun x i => ψ i x) (fun i => (s.isTheta i).formInProof) hom
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at sec
    have zero := congrFun (sec.fEqZero_48 X.pNeEval (Even.mul_right (by decide) k) M₀ hM fun l => by
      simpa [val] using congrArg e ((kernel Q).2 (Submodule.subset_span hQ) l)) (16 • x)
    simp only [q, hc, smul_smul, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, mul_left_comm (e _),
      ← Finset.mul_sum]
    rw [show ∑ μ, e (Q μ) * ∏ j, ψ (μ j) (16 • x) = 0 from zero]
    simp
  · obtain ⟨Q, hQ, zero, ne⟩ := h.isHomogeneousIffClosure s y₀ fun z c q => off ⟨z, c, q⟩
    obtain ⟨w, rfl⟩ := ModelTranscendentalCondition.finsuppMemSupport _ Q hQ
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at zero ne
    clear hQ hM
    generalize denseInProof g (16 * k) = d at *
    refine ne ((ThetaConstants.K.NumberFieldFinrankCondition_7.sumEqZero_2 e (· ∈ Set.univ) (fun (μ : Fin d → Fin m) l => ∏ j, v (μ j) l)
      fun μ => ∏ j, y (μ j)).2 (fun u hu => ?_) w fun l _ => by simpa only [map_prod, ← val] using zero _)
    replace hu := (kernel u).1 fun l => hu l trivial
    induction hu using Submodule.span_induction with
    | mem Q hQ => exact all Q hQ
    | zero => simp
    | add _ _ _ _ a b => simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, a, b, add_zero]
    | smul t _ _ a => simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum, a, mul_zero]

end UniformlyEncardCondition

end ExplicitAbelianVarieties
