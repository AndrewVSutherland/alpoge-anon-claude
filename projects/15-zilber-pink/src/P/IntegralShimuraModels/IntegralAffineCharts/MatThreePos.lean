import P.IntegralShimuraModels.IntegralAffineCharts.MatrixSubmoduleMatrixCondition
import P.IntegralShimuraModels.AutomorphicGradedModel.DomSubgroup
import P.IntegralShimuraModels.AutomorphicGradedModel.ArithmeticAction
import P.PureShimuraVarieties.ProjectiveEmbeddings.PtsTailGtCondition
import P.IntegralShimuraModels.IntegralAffineCharts.TransitionMap2
import P.IntegralShimuraModels.IntegralAffineCharts.ToBilinToBilinApply

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralAffineCharts
open Matrix PureShimura.matrixInProof_3 DetIdentityAlgAlgebraicNumbersToData
open GradedRingModels (subgroupInProof SubgroupMatRangeMatData Is)
open GradedRingModels.subgroupInProof (injectiveInProof_4 fIdentity_2 mulIdentity_26 isFractionRingRingEquivOfRingEquivEq matrixInProof_130 totalDegreeLeC diagonalIdentity matrixAlgebraMap gamIdentity_25 gamEqMonomial matrixGam)
namespace injectiveNeSubmatrix
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {s : DepTauCardDepData} {K : dualNumber} {T : subgroupInProof} {o : SubgroupMatRangeMatData T D} {m : T.AlgebraicNumbersMatrixIntermediate} {ε : m.κ ≃ Fin (C.r 3)} {W : DetIdentityAlgAlgebraicNumbersToData D C s K}
  {ψ : W.F ≃+* T.F} {σ : ℂ ≃+* ℂ} {y y' x x' : MatrixMvPolynomialCondition D.n ℝ} {u v : ℕ → FlipCondition D.n ℤ} {M : ℕ} {a b : W.F} {z w : ℂ}
theorem numMemSpan (m₀ : C.SrcTgtCoreConditionToRData σ y y' u) (mk : C.SrcTgtCoreConditionToRData σ x x' v) (l : PrimesPminLogPminData M) (c : expSym M (v M) (u M)) {L : ℕ} (p : 0 < L) :
    ∃ γ ∈ D.subMembership M, ∃ w, C.SrcTgtCoreConditionToRData σ (arithmeticAction γ x) x' w ∧ expSym L (w L) (u L) := by
  obtain ⟨u', mu, valuationEqOne_8⟩ := fderivIdentity m₀
  obtain ⟨v', mv, lieLeNorm⟩ := fderivIdentity mk
  have t := mul_pos l.1 p
  obtain ⟨x₁, w', hHwHu, c'⟩ := existsExpSym mu t (l.2.mul_right L) (C.wf _ _ _ _ mk).2.1
  obtain ⟨γ, continuousLinearMapInProof, rfl, hCommuteEqUnits⟩ := existsSubMembershipY mv hHwHu
  obtain ⟨w, toSubmoduleInProof_3, submoduleInProof_59⟩ := fderivIdentity hHwHu
  refine ⟨γ, subMembershipIff.2 ⟨(subMembershipIff.1 continuousLinearMapInProof).1, expSymIffCastRingHom.2 ?_⟩, w, toSubmoduleInProof_3, expSymIffCastRingHom.2 ?_⟩
  · rw [← mul_one (r M γ.1), ← (lieLeNorm M l.1).1, ← mul_assoc, ← map_mul, ← expSymIffCastRingHom.1 (hCommuteEqUnits M l.1), expSymIffCastRingHom.1 c,
      expSymIffCastRingHom.1 (transitionMapImpl hHwHu mu t (dvd_mul_right M L) c'), (valuationEqOne_8 M l.1).1, map_one]
  · rw [← mul_one (r L (w L)), ← (valuationEqOne_8 L p).1, ← mul_assoc, ← expSymIffCastRingHom.1 (transitionMapImpl hHwHu mu t (dvd_mul_left L M) c'), (submoduleInProof_59 L p).1, one_mul]
theorem zEqW_2 (h : W.subringInProof_10 y a z) (h' : W.subringInProof_10 y a w) : z = w := h.2.choose_spec.symm.trans h'.2.choose_spec
theorem evalIdentity_16 (h : W.subringInProof_10 y a z) (h' : W.subringInProof_10 y b w) : W.subringInProof_10 y (a - b) (z - w) := by
  obtain ⟨t, p, rfl⟩ := h
  obtain ⟨-, q, rfl⟩ := h'
  exact ⟨t, sub_mem p q, map_sub (W.ev y) ⟨a, p⟩ ⟨b, q⟩⟩
theorem subringIffSubMembership : a ∈ W.subringInProof M ↔ ∀ γ ∈ D.subMembership M, W.π (isAlgebraicIff γ.1) a = a := by
  simp only [DetIdentityAlgAlgebraicNumbersToData.subringInProof, Subring.mem_iInf]
  rfl
theorem matIdentity_3 (g : T.G) : o.mat g⁻¹ = (o.mat g)⁻¹ := (inv_eq_left_inv (by rw [← map_mul, inv_mul_cancel, map_one])).symm
theorem lift {Φ : T.R ≃+* T.R} (h : ∀ j f, T.matrixInProof_16 j f → T.matrixInProof_16 j (Φ f)) : ∃ Ψ : W.F ≃+* W.F, ∀ a, T.φ (ψ (Ψ a)) = T.ext Φ (T.φ (ψ a)) := by
  have h' : ∀ j f, T.matrixInProof_16 j f → T.matrixInProof_16 j (Φ.symm f) := fun j f d => by
    have := congrArg (·.coeff j) (gamIdentity_25 Φ.toRingHom h (Φ.symm f))
    simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.apply_symm_apply, gamEqMonomial d, Polynomial.coeff_monomial_same,
      Polynomial.coeff_map] at this
    rw [(RingEquiv.symm_apply_eq _).2 this]
    exact matrixGam _ j
  refine finrankBound (T.φ.comp ψ.toRingHom) (T.ext Φ) (fun a => ?_) fun a => ?_ <;>
    obtain ⟨j, f, g, differentiableOnGtEval, dg, e⟩ := (T.rangeIff _).1 ⟨ψ a, rfl⟩
  · obtain ⟨b, q⟩ := (T.rangeIff _).2 ⟨j, _, _, h j f differentiableOnGtEval, h j g dg, rfl⟩
    exact ⟨ψ.symm b, show T.φ (ψ (ψ.symm b)) = T.ext Φ (T.φ (ψ a)) by rw [ψ.apply_symm_apply, q, e, map_div₀, isFractionRingRingEquivOfRingEquivEq, isFractionRingRingEquivOfRingEquivEq]⟩
  · obtain ⟨b, q⟩ := (T.rangeIff _).2 ⟨j, _, _, h' j f differentiableOnGtEval, h' j g dg, rfl⟩
    exact ⟨ψ.symm b, show T.φ (ψ a) = T.ext Φ (T.φ (ψ (ψ.symm b))) by
      rw [ψ.apply_symm_apply, q, e, map_div₀, isFractionRingRingEquivOfRingEquivEq, isFractionRingRingEquivOfRingEquivEq, Φ.apply_symm_apply, Φ.apply_symm_apply]⟩
variable (o) in
def SubgroupSubMembershipCondition_3 (C : D.BaseBaseIsAlgebraicYData) (σ : ℂ ≃+* ℂ) (u : ℕ → FlipCondition D.n ℤ) (Φ : T.R ≃+* T.R) : Prop := ∀ N (A : Subgroup T.G), 0 < N →
  (∀ g, ∀ γ ∈ D.subMembership N, 1 * o.mat g = isAlgebraicIff γ.1 * 1 → g ∈ A) → ∀ x x' v, C.SrcTgtCoreConditionToRData σ (algebraicIndependentEqZero 1 (o.pr x)) (algebraicIndependentEqZero 1 (o.pr x')) v →
    expSym (3 * N) (v (3 * N)) (u (3 * N)) → ∃ s : ℂˣ, T.SubgroupEquivSubmoduleCondition σ Φ A x (s • x')
variable (tendstoGtCoeff : periodPair_4 o m ε W ψ)
include tendstoGtCoeff
theorem toRingEquivIdentity (h : a ∈ W.subringInProof M) {G : T.G} {γ} (g : γ ∈ D.subMembership M) (e : o.mat G = isAlgebraicIff γ.1) :
    T.ext (T.ρ G).toRingEquiv (T.φ (ψ a)) = T.φ (ψ a) := by
  have p := tendstoGtCoeff.pi G⁻¹ a
  rw [inv_inv, matIdentity_3, e, invEqRightInvMemPtsEq, subringIffSubMembership.1 h _ (inv_mem g)] at p
  exact p.symm
variable {Φ : T.R ≃+* T.R} {Ψ : W.F ≃+* W.F} (m₀ : C.SrcTgtCoreConditionToRData σ y y' u) (hd : ∀ j f, T.matrixInProof_16 j f → T.matrixInProof_16 j (Φ f)) (mv : SubgroupSubMembershipCondition_3 o C σ u Φ)
  (hΨ : ∀ a, T.φ (ψ (Ψ a)) = T.ext Φ (T.φ (ψ a)))
include m₀ hd mv hΨ
theorem cjImpl (l : PrimesPminLogPminData M) (h : a ∈ W.subringInProof M) : W.numberFieldHeight σ M (u M) a (Ψ a) := fun x x' v z mk c ev => by
  obtain ⟨X, rfl⟩ := o.im.1.ge ev.1
  obtain ⟨X', rfl⟩ := o.im.1.ge (C.wf _ _ _ _ mk).2.1
  obtain ⟨j, f, -, g, -, differentiableOnGtEval, dg, g0Impl, e1, e2⟩ := (tendstoGtCoeff.ev X a z).1 ev
  obtain ⟨A₁, oneMemPow, a1⟩ := T.idealMembership_2 f
  obtain ⟨A₂, powBoundInProof, a2⟩ := T.idealMembership_2 g
  obtain ⟨N, inlInr_2, hN⟩ := (o.op _).1 ((T.up _ oneMemPow).2.1 _ powBoundInProof)
  obtain ⟨γ, idealIdentity, w, toSubmoduleInProof_3, padicIntDistinct⟩ := numMemSpan m₀ mk l c (mul_pos three_pos inlInr_2)
  obtain ⟨G, hG⟩ := (o.inj.2 _).2 ⟨1, subMembershipAddIff idealIdentity⟩
  obtain ⟨t, ht⟩ := mv N ((A₁ ⊓ A₂).comap (MulAut.conj G⁻¹).toMonoidHom) inlInr_2 (fun h δ zilberPinkConjectureEqToL e => by
    obtain ⟨δ', autInProof, e'⟩ := mulIdentity_362 (M := N) (subMembershipAddIff idealIdentity) (δ := δ) (by rwa [one_pow, mul_one])
    rw [one_mul, mul_one] at e
    exact hN (G⁻¹ * h * G⁻¹⁻¹) δ' autInProof (by rw [inv_inv, map_mul, map_mul, e', matIdentity_3, hG, e])) (G • X) X' w
      (by rwa [adjoinIff, adjoinIff, o.eqv, hG, arithmeticActionMulIdentity]) padicIntDistinct
  have k : ∀ f, (∀ h ∈ A₁ ⊓ A₂, T.ρ h f = f) → T.ev (t • X') (Φ (T.ρ G f)) = σ (T.ev X f) := fun f hf => (ht _ fun h q => by
    conv_rhs => rw [← hf (G⁻¹ * h * G⁻¹⁻¹) q, ← mulIdentity_26, inv_inv, mul_assoc, mul_inv_cancel_left, mulIdentity_26]).trans (by rw [T.algebraicNumbersIdentity])
  have bot : ∀ f, f ∈ T.aevalEqU ⊥ := fun f g h => by rw [Subgroup.mem_bot.1 h, map_one]; rfl
  rw [(o.im.2 X' (t • X')).2 ⟨t, rfl⟩]
  refine (tendstoGtCoeff.ev _ _ _).2 ⟨j, Φ (T.ρ G f), bot _, Φ (T.ρ G g), bot _, hd _ _ (matrixInProof_130 differentiableOnGtEval), hd _ _ (matrixInProof_130 dg), ?_, ?_, ?_⟩
  · rw [k g fun h q => a2 h q.2]
    exact (map_ne_zero σ).2 g0Impl
  · have := congrArg (T.ext (T.ρ G).toRingEquiv) e1
    rw [map_mul, toRingEquivIdentity tendstoGtCoeff h idealIdentity hG, isFractionRingRingEquivOfRingEquivEq, isFractionRingRingEquivOfRingEquivEq] at this
    rw [hΨ, ← isFractionRingRingEquivOfRingEquivEq, ← isFractionRingRingEquivOfRingEquivEq, ← map_mul]
    exact congrArg _ this
  · rw [k g fun h q => a2 h q.2, k f fun h q => a1 h q.1, ← map_mul, e2]
omit m₀ hd mv hΨ
theorem sumCongrDotProductSmulEq (polynomialMvPolynomial : AutomorphicModel.DimRangeCondition) (l : PrimesPminLogPminData M) (h : a ∈ W.subringInProof M) : ∃ A : Finset AlgebraicNumbersImpl, ∀ {σ : ℂ ≃+* ℂ} {y y' u Φ} {Ψ : W.F ≃+* W.F},
    (∀ c ∈ A, σ c = c) → σ (C.ζ M) = C.ζ M → C.SrcTgtCoreConditionToRData σ y y' u → expSym M (u M) 1 → (∀ j f, T.matrixInProof_16 j f → T.matrixInProof_16 j (Φ f)) → SubgroupSubMembershipCondition_3 o C σ u Φ →
      (∀ a, T.φ (ψ (Ψ a)) = T.ext Φ (T.φ (ψ a))) → Ψ a = a := by
  classical
  obtain ⟨j, f₀, g₀, differentiableOnGtEval, dg, e⟩ := (T.rangeIff _).1 ⟨ψ a, rfl⟩
  obtain rfl | g0Impl := eq_or_ne g₀ 0
  · rw [map_zero, div_zero, map_eq_zero, map_eq_zero] at e
    exact ⟨∅, fun _ _ _ _ _ _ _ => by rw [e, map_zero]⟩
  let A : Subgroup T.G := ⟨⟨⟨{g | ∃ γ ∈ D.subMembership M, 1 * o.mat g = isAlgebraicIff γ.1 * 1}, fun ⟨γ, p, q⟩ ⟨δ, p', q'⟩ => ⟨γ * δ, mul_mem p p', by
    rw [one_mul, mul_one] at *
    rw [map_mul, q, q', mulIdentity_35]⟩⟩, 1, one_mem _, by rw [map_one, Units.val_one, matrixEqOne_5]⟩, fun ⟨γ, p, q⟩ => ⟨γ⁻¹, inv_mem p, by
    rw [one_mul, mul_one] at *
    rw [matIdentity_3, q, invEqRightInvMemPtsEq]⟩⟩
  obtain ⟨w, wt⟩ := (C.base M l.1 l.2).1.full
  obtain ⟨b, c, b1Impl, b2Impl⟩ := polynomialMvPolynomial T D D o 1 C 3 m M w ⟨1, botLtIdentity⟩ three_pos dvd_rfl tendstoGtCoeff.is.1 l.1 l.2 wt A fun _ => Iff.rfl
  obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero wt.1.ne'
  obtain ⟨ι, _, G, ⟨i₀, hi⟩, n⟩ := m.norm (Polynomial.C g₀)
  have n0 := n 0
  simp only [Polynomial.map_C, ← map_prod, Polynomial.coeff_C_zero, Polynomial.C_inj, RingHom.coe_coe] at n0 hi
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), hi] at n0
  have dp : ∀ t : Finset ι, ∃ J, T.matrixInProof_16 J (∏ i ∈ t, T.ρ (G i) g₀) := fun t => Finset.prod_induction _ (fun f => ∃ J, T.matrixInProof_16 J f)
    (fun _ _ ⟨_, p⟩ ⟨_, q⟩ => ⟨_, totalDegreeLeC p q⟩) ⟨0, map_one (algebraMap GradedRingModels.AlgebraicNumbersImpl T.R) ▸ matrixAlgebraMap 1⟩ fun _ _ => ⟨j, matrixInProof_130 dg⟩
  obtain ⟨J, detIsHomogeneous⟩ := dp (Finset.univ.erase i₀)
  have h0 : ∏ i ∈ Finset.univ.erase i₀, T.ρ (G i) g₀ ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => (map_ne_zero_iff _ (T.ρ _).injective).2 g0Impl
  generalize ∏ i ∈ Finset.univ.erase i₀, T.ρ (G i) g₀ = h₁ at n0 detIsHomogeneous h0
  have ddImpl : ∀ f, T.matrixInProof_16 j f → T.matrixInProof_16 (w.succ * (j + J)) (f * h₁ * (g₀ * h₁) ^ w) := fun f p =>
    (show j + J + (j + J) * w = w.succ * (j + J) by rw [Nat.succ_eq_add_one]; ring) ▸ totalDegreeLeC (totalDegreeLeC p detIsHomogeneous) (diagonalIdentity (totalDegreeLeC dg detIsHomogeneous) w)
  have e2 : T.φ (ψ a) * T.ι (g₀ * h₁ * (g₀ * h₁) ^ w) = T.ι (f₀ * h₁ * (g₀ * h₁) ^ w) := by
    rw [e, mul_assoc g₀, mul_assoc f₀, map_mul, map_mul _ f₀, ← mul_assoc, div_mul_cancel₀ _ ((map_ne_zero_iff _ injectiveInProof_4).2 g0Impl)]
  have g2 : g₀ * h₁ * (g₀ * h₁) ^ w ≠ 0 := mul_ne_zero (mul_ne_zero g0Impl h0) (pow_ne_zero _ (mul_ne_zero g0Impl h0))
  have fg : g₀ * h₁ * (g₀ * h₁) ^ w ∈ T.aevalEqU A := fun g ⟨γ, p, q⟩ => by
    rw [map_mul, map_pow, n0 g ((tendstoGtCoeff.is.1.subMembership g).2 ⟨γ, subMembershipLePow l.2 p, q⟩)]
  have d1 := ddImpl f₀ differentiableOnGtEval
  have d2 := ddImpl g₀ dg
  generalize g₀ * h₁ * (g₀ * h₁) ^ w = g at e2 g2 fg d2
  generalize f₀ * h₁ * (g₀ * h₁) ^ w = f at e2 d1
  have rangeIdentity_3 : f ∈ T.aevalEqU A := fun t ⟨γ, p, q⟩ => injectiveInProof_4 (by
    have := congrArg (T.ext (T.ρ t).toRingEquiv) e2
    rw [map_mul, toRingEquivIdentity tendstoGtCoeff h p ((one_mul _).symm.trans (q.trans (mul_one _))), isFractionRingRingEquivOfRingEquivEq, isFractionRingRingEquivOfRingEquivEq] at this
    exact this.symm.trans ((congrArg (fun r => T.φ (ψ a) * T.ι r) (fg t ⟨γ, p, q⟩)).trans e2))
  obtain ⟨P, p1, p2⟩ := b2Impl _ f rangeIdentity_3 d1
  obtain ⟨Q, q1Impl, q2Impl⟩ := b2Impl _ g fg d2
  refine ⟨P.coeffs ∪ Q.coeffs, fun {σ y y' u Φ Ψ} hA hz m₀ c1 hd mv hΨ => ψ.injective (T.φ.injective ?_)⟩
  have key : Φ f * g = f * Φ g := fIdentity_2 fun X' => by
    obtain ⟨u', mu, -⟩ := fderivIdentity m₀
    obtain ⟨x₁, v', hCardEqBy_5, -⟩ := existsExpSym mu three_pos dvd_rfl (o.im.1.le ⟨X', rfl⟩)
    obtain ⟨v₁, hSpanRangeIdentity_3, -⟩ := fderivIdentity hCardEqBy_5
    have t3Impl := mul_pos three_pos l.1
    obtain ⟨γ, -, v, mk, comapIffValuation⟩ := numMemSpan m₀ hSpanRangeIdentity_3 ⟨three_pos, dvd_rfl⟩
      (expSym_2 (C.wf _ _ _ _ hSpanRangeIdentity_3).2.2.1 (isSymmInProof (C.wf _ _ _ _ m₀).2.2.1)) t3Impl
    obtain ⟨X, hX⟩ := o.im.1.ge (C.wf _ _ _ _ mk).1
    rw [← hX] at mk
    obtain ⟨t, ht⟩ := mv M A l.1 (fun g γ p q => ⟨γ, p, q⟩) X X' v (by rwa [adjoinIff, adjoinIff]) comapIffValuation
    obtain ⟨-, -, ρ, ackBound_4, hρ⟩ := (C.ex M σ l.1 l.2 hz).2 _ _ _ mk (expSym_2 (transitionMapImpl mk m₀ t3Impl (dvd_mul_left M 3) comapIffValuation) c1)
    have q : ∀ I, σ (T.ev X (b I)) = σ (c X) / (c X' * ρ ^ T.k) * T.ev X' (b I) := fun I => by
      have := ((b1Impl I).2.2 X').1
      rw [((b1Impl I).2.2 X).2, ((b1Impl I).2.2 X').2, adjoinIff, adjoinIff, hρ]
      simp only [map_mul, map_prod, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      field_simp
    have k1Impl := (hd _ _ d1 t X').symm.trans ((ht f rangeIdentity_3).trans (p2 ▸ mvPolynomialIdentity_38 p1 σ (fun a m => hA a (Finset.mem_union_left _ m)) _ _ b _ q))
    have k2Impl := (hd _ _ d2 t X').symm.trans ((ht g fg).trans (q2Impl ▸ mvPolynomialIdentity_38 q1Impl σ (fun a m => hA a (Finset.mem_union_right _ m)) _ _ b _ q))
    rw [map_mul, map_mul]
    exact mul_left_cancel₀ (pow_ne_zero (w.succ * (j + J)) t.ne_zero) (by linear_combination T.ev X' g * k1Impl - T.ev X' f * k2Impl)
  have e3Impl := congrArg (T.ext Φ) e2
  have e4 := congrArg T.ι key
  rw [map_mul, isFractionRingRingEquivOfRingEquivEq, isFractionRingRingEquivOfRingEquivEq, ← hΨ] at e3Impl
  rw [map_mul, map_mul, ← e3Impl, ← e2, mul_right_comm] at e4
  exact mul_right_cancel₀ ((map_ne_zero_iff _ injectiveInProof_4).2 g2) (mul_right_cancel₀ ((map_ne_zero_iff _ injectiveInProof_4).2 ((map_ne_zero_iff _ Φ.injective).2 g2)) e4)
end injectiveNeSubmatrix
end PureShimura.IntegralAffineCharts
