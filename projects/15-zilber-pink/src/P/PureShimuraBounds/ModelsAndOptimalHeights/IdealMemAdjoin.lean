import P.PureShimuraBounds.ModelsAndOptimalHeights.RelIndexAnalyticAt
import P.PureShimuraVarieties.DerivativeEstimates.BijDifferentiableOn
import P.MixedShimuraVarieties.MixedShimuraData.ToBlocksFromBlocksN

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.SepSmulRightInjectiveTheory.AdjContDiffPiTheory
open PureShimura PureShimura.Dt MvPolynomial
open AutomorphicForms (idealInProof adjoinEqA)
open AutomorphicForms.P (valuationSubringValuation arithmeticActionMembership arithmeticActionIdentity mulIdentity_14 mvPolynomialEqSum subalgebraInProof_6 sumIdentity_5)
open mvPolynomialInProof_2 (matrixInProof_18)
variable {D : Dt} {M N w : ℕ} {Γ : Subgroup (memPts D.n)} {α β γ δ : memPts D.n} {μ : Type} {u : MatrixMvPolynomialCondition D.n ℝ → Fin N → μ → ℂ}
  {o q q' : Fin N}

theorem zMemRange {ι : Type} {e : ℕ} {P : MvPolynomial ι ℂ} {x : ι → ℂ} {a : ℂ} (h : ∀ s : ℂ, s ≠ 0 → eval (s • x) P = s ^ e * a) :
    eval x (homogeneousComponent e P) = a := by
  have q := congrArg (·.coeff e) (Polynomial.eq_of_infinite_eval_eq
    (∑ i ∈ Finset.range (P.totalDegree + 1), Polynomial.monomial i (eval x (homogeneousComponent i P))) (Polynomial.monomial e a)
    ((Set.finite_singleton 0).infinite_compl.mono fun s s0 => by
      rw [Set.mem_setOf, Polynomial.eval_monomial, mul_comm, ← h s s0, Polynomial.eval_finset_sum]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans ((map_sum _ _ _).symm.trans (congrArg _ (sum_homogeneousComponent P)))
      rw [Polynomial.eval_monomial, OptimalSubvarieties.mvPolynomialIdentity_2 (homogeneousComponent_isHomogeneous i P), mul_comm]))
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', if_true] at q
  split_ifs at q with m
  · exact q
  · rw [homogeneousComponent_eq_zero _ _ (by simpa using m), map_zero, q]

theorem evalIdentity_16 {κ ν ι : Type} (Ψ : MvPolynomial (κ ⊕ Option ν) ℂ) (f : κ → ι) (T : MvPolynomial ι ℂ) (t : ν → ℂ) (z : ι → ℂ) :
    eval z (aeval (Sum.elim (fun i => X (f i)) fun o => o.elim T fun a => C (t a)) Ψ) = ev Ψ (z ∘ f) (eval z T) t := by
  unfold ev
  induction Ψ using MvPolynomial.induction_on with
  | C c => simp
  | add p q u v => simp only [map_add, u, v]
  | mul_X p i u => simp only [map_mul, u]; rcases i with i | _ | i <;> simp

theorem mulIdentity_18 (cn : AutomorphicForms.BasisAevalIdentityCondition) (a : ArithmeticActionCondition_2 D.L D.y₀ β) (h : SubgroupEquivSubmoduleCondition D w u α o q) (h' : SubgroupEquivSubmoduleCondition D w u β q q') : SubgroupEquivSubmoduleCondition D w u (α * β) o q' := fun y m => by
  rw [arithmeticActionIdentity, h _ (arithmeticActionMembership a m), h' y m, mulIdentity_14, (valuationSubringValuation cn a m).2.1, smul_smul, mul_pow]

theorem qIdentity_15 (cn : AutomorphicForms.BasisAevalIdentityCondition) (a : ArithmeticActionCondition_2 D.L D.y₀ β) (i : Function.Injective (u D.y₀)) (h : SubgroupEquivSubmoduleCondition D w u β o q) (h' : SubgroupEquivSubmoduleCondition D w u β o q') :
    q = q' :=
  i (smul_right_injective _ (pow_ne_zero w (valuationSubringValuation cn a mvPolynomialEqSum).1) ((h _ mvPolynomialEqSum).symm.trans (h' _ mvPolynomialEqSum)))

theorem idealEqCastGt_3 (cn : AutomorphicForms.BasisAevalIdentityCondition) {φ : MatrixMvPolynomialCondition D.n ℝ → ℂ} (l : matrixInProof_18 D Γ w φ) (d : δ ∈ Γ) (e : δ * β = α * γ) (a : ArithmeticActionCondition_2 D.L D.y₀ α)
    (b : ArithmeticActionCondition_2 D.L D.y₀ β) (c : ArithmeticActionCondition_2 D.L D.y₀ γ) {y : MatrixMvPolynomialCondition D.n ℝ} (m : y ∈ D.X) :
    idealInProof D α w φ (arithmeticAction γ y) = D.castGt (adjoinEqA D γ) y ^ w * idealInProof D β w φ y := by
  have j := (valuationSubringValuation cn b m).2.1 (adjoinEqA D δ)
  have a0 := (valuationSubringValuation cn a (arithmeticActionMembership c m)).1
  have b0Impl := (valuationSubringValuation cn b m).1
  rw [← mulIdentity_14, e, mulIdentity_14, (valuationSubringValuation cn c m).2.1] at j
  rw [idealInProof, idealInProof, ← arithmeticActionIdentity, ← e, arithmeticActionIdentity, l δ d _ (arithmeticActionMembership b m), eq_div_of_mul_eq b0Impl j.symm, div_pow, mul_pow]
  field_simp

theorem mulMembership_63 (cn : AutomorphicForms.BasisAevalIdentityCondition) (lv : F.CanonicalHeightsImpl) (comapIffValuation : submonoidEnd_2 D M w u Γ o) (a : α ∈ D.subMembership M) (b : β ∈ D.subMembership M) (h : SubgroupEquivSubmoduleCondition D w u α o q)
    (h' : SubgroupEquivSubmoduleCondition D w u β o q) : α * β⁻¹ ∈ Γ := by
  have d := mul_mem a (inv_mem b)
  have i := comapIffValuation.2.1 _ mvPolynomialEqSum
  have B := (((lv D M).1 _).1 b).1
  obtain ⟨e, he⟩ := comapIffValuation.1.2 _ d
  obtain ⟨f, hf⟩ := comapIffValuation.1.2 _ b
  have v := mulIdentity_18 cn B (he o) (hf _)
  rw [inv_mul_cancel_right] at v
  have := he o
  rw [f.injective ((qIdentity_15 cn (((lv D M).1 _).1 a).1 i v h).trans (qIdentity_15 cn B i h' (hf o)))] at this
  exact (comapIffValuation.2.2.2.1 _ d).2 this

theorem openPartialHomeomorphEqTarget [Fintype μ] (cn : AutomorphicForms.BasisAevalIdentityCondition) (subringInProof_501 : AutomorphicForms.SubalgebraCastGtCondition) (lv : F.CanonicalHeightsImpl) {k j i : ℕ} (comapIffValuation : submonoidEnd_2 D M (k * j) u Γ o) {χ φ : MatrixMvPolynomialCondition D.n ℝ → ℂ}
    (c : D.subringInProof_4 M (k * 1) χ) (m : φ ∈ D.castGtDet) (l : matrixInProof_18 D Γ (k * (j + 1) * i) φ) (t : μ → ℂ) : ∃ U : _ → Fin N → Fin 2 → ℂ,
      submoduleInProof_7 D M (k * ((j + 1) * (i + 1))) U ∧ ∀ y ∈ D.X, U y o 1 = χ y ^ (j + 1) * φ y ∧
        ∀ q, U y q 0 = χ y ^ ((j + 1) * i + 1) * t ⬝ᵥ u y q := by
  have auImpl : ∀ {γ}, γ ∈ D.subMembership M → ArithmeticActionCondition_2 D.L D.y₀ γ := fun h => (((lv D M).1 _).1 h).1
  choose ρ r1 r2 using comapIffValuation.2.2.2.2
  refine ⟨fun y q => ![χ y ^ ((j + 1) * i + 1) * t ⬝ᵥ u y q, χ y ^ (j + 1) * idealInProof D (ρ q) (k * (j + 1) * i) φ y],
    ⟨fun q => Fin.forall_fin_two.2 ⟨(subalgebraInProof_6 D).mul_mem ((subalgebraInProof_6 D).pow_mem c.1 _) (sumIdentity_5 _ fun a => (subalgebraInProof_6 D).smul_mem (comapIffValuation.1.1 q a) (t a)),
      (subalgebraInProof_6 D).mul_mem ((subalgebraInProof_6 D).pow_mem c.1 _) (((subringInProof_501 D).2.2 _ _ _ (auImpl (r1 q))).1 m)⟩, fun γ g => ?_⟩, fun y hy => ⟨?_, fun _ => rfl⟩⟩
  · obtain ⟨e, he⟩ := comapIffValuation.1.2 γ g
    refine ⟨e, fun q y hy => ?_⟩
    have c2 : χ (arithmeticAction γ y) = D.castGt (adjoinEqA D γ) y ^ (k * 1) * χ y := c.2 γ g y hy
    simp only [c2, he q y hy, idealEqCastGt_3 cn l (mulMembership_63 cn lv comapIffValuation (mul_mem (r1 q) g) (r1 _) (mulIdentity_18 cn (auImpl g) (r2 q) (he q)) (r2 _))
      (inv_mul_cancel_right _ _) (auImpl (r1 q)) (auImpl (r1 _)) (auImpl g) hy, dotProduct_smul, Matrix.smul_cons, Matrix.smul_empty, smul_eq_mul]
    congr 1
    · ring
    · congr 1; ring
  · show _ * idealInProof D _ _ _ _ = _
    rw [idealInProof, l _ ((comapIffValuation.2.2.2.1 _ (r1 o)).2 (r2 o)) y hy, mul_div_cancel_left₀ _ (pow_ne_zero _ (valuationSubringValuation cn (auImpl (r1 o)) hy).1)]

theorem intermediateFieldGt {κ : Type} [Fintype μ] {𝒯 : Finset (Finset κ)} (p : {p // {p} ∈ 𝒯}) (j i : ℕ) (t : μ → ℂ)
    (Q : MvPolynomial (κ ⊕ Option (Fin 2)) ℂ) : ∃ P : MvPolynomial ({p // {p} ∈ 𝒯} × (κ ⊕ μ)) ℂ, ∀ (x : κ → ℂ) v (s a : ℂ),
      a = x p ^ ((j + 1) * i + 1) * t ⬝ᵥ v →
        eval (s • toSubmoduleInProof 𝒯 j x v) P = ev Q ((s * x p ^ j) • x) ((s * x p ^ j) ^ ((j + 1) * (i + 1)) * a) ![1, 0] := by
  refine ⟨aeval (Sum.elim (fun i => X (p, .inl i)) fun o => o.elim ((∑ a, C (t a) * X (p, .inr a)) * X (p, .inl p) ^ ((j + 1) * i + j))
    fun a => C (![1, 0] a)) Q, fun x v s a e => ?_⟩
  have e1 : (s • toSubmoduleInProof 𝒯 j x v) ∘ (fun i => (p, .inl i)) = (s * x p ^ j) • x := funext fun i => (mul_assoc _ _ _).symm
  have e2 : ∑ a, t a * (s * (x p * v a)) = s * x p * t ⬝ᵥ v := by
    rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
  rw [evalIdentity_16 Q fun i => (p, Sum.inl i), e1, e]
  refine congrArg (ev Q _ · _) ?_
  simp only [map_mul, map_sum, map_pow, eval_C, eval_X, Pi.smul_apply, smul_eq_mul, toSubmoduleInProof, Sum.elim_inl, Sum.elim_inr, e2]
  ring

theorem evalEqUniv_2 (aevalEqPolynomial : SubmoduleAnalyticOnNhdCondition) {κ ι : Type} {Ψ : MvPolynomial (κ ⊕ Option (Fin 2)) ℂ} {J : ℕ} {x : κ → ℂ} {U : Fin N → Fin 2 → ℂ}
    (f : polynomialMvPolynomial_6 Ψ J x U) {c : ℂ} (c0 : c ≠ 0) {z : ι → ℂ} {constantCoeffEqAdd : _ → MvPolynomial ι ℂ}
    (hs : ∀ Q (s : ℂ), eval (s • z) (constantCoeffEqAdd Q) = ev Q ((s * c) • x) ((s * c) ^ J * U o 0) ![1, 0]) :
    eval z (homogeneousComponent (J * (Finset.univ.erase o).card) (constantCoeffEqAdd (pderiv (.inr none) Ψ))) =
      ∏ q ∈ Finset.univ.erase o, c ^ J * (U o 0 - U q 0) ∧
    eval z (homogeneousComponent (J * (Finset.univ.erase o).card + J) (constantCoeffEqAdd (pderiv (.inr (some 1)) Ψ))) =
      -(c ^ J * U o 1 * ∏ q ∈ Finset.univ.erase o, c ^ J * (U o 0 - U q 0)) := by
  have e : ∀ (a : ℂ) q, ![1, 0] ⬝ᵥ (a • U) q = a * U q 0 := fun a q => by simp [dotProduct, Fin.sum_univ_two]
  have d := fun s (s0 : s ≠ 0) => (aevalEqPolynomial _ _ N Ψ _ _ (f _ (mul_ne_zero s0 c0))).2.2 ![1, 0] o
  simp only [e] at d
  have b : ∀ s : ℂ, ∏ q ∈ Finset.univ.erase o, ((s * c) ^ J * U o 0 - (s * c) ^ J * U q 0) =
      s ^ (J * (Finset.univ.erase o).card) * ∏ q ∈ Finset.univ.erase o, c ^ J * (U o 0 - U q 0) := fun s => by
    rw [pow_mul, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun q _ => by ring
  refine ⟨zMemRange fun s s0 => by rw [hs, (d s s0).1, b], zMemRange fun s s0 => ?_⟩
  rw [hs, (d s s0).2, (d s s0).1, b, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem idealMemAdjoin (cn : AutomorphicForms.BasisAevalIdentityCondition) (subringInProof_501 : AutomorphicForms.SubalgebraCastGtCondition) (lv : F.CanonicalHeightsImpl) (sym : SubmoduleMvPolynomialCondition_2) (aevalEqPolynomial : SubmoduleAnalyticOnNhdCondition) : IsOfFinAddOrderLinearIndependent := by
  intro D M k r θ 𝒯 _ _ bs wt h1 j N m u Γ o _ comapIffValuation i φ φm detLog_6 x hx
  obtain ⟨T, T1, T2Impl⟩ := bs.model.aevalIdentity_3 x hx
  obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 (h1 T T1)
  rw [Finset.prod_singleton] at T2Impl
  obtain ⟨Φ, -, pairIdentity⟩ := sym D M k _ _ θ j N u wt comapIffValuation.1
  obtain ⟨t, ht⟩ := ((aevalEqPolynomial _ _ N Φ (θ x) (u x) (by simpa using pairIdentity x hx 1 one_ne_zero)).2.1 (comapIffValuation.2.1 x hx)).1
  obtain ⟨U, sU, hU⟩ := openPartialHomeomorphEqTarget cn subringInProof_501 lv comapIffValuation ((wt.2 1 (θ · p)).2 ⟨X p, isHomogeneous_X _ _, fun y _ => (eval_X _).symm⟩) φm detLog_6 t
  obtain ⟨Ψ, -, f⟩ := sym D M k _ _ θ _ N U wt sU
  obtain ⟨J, hJImpl⟩ : ∃ J, J = (j + 1) * (i + 1) := ⟨_, rfl⟩
  rw [← hJImpl] at f
  choose constantCoeffEqAdd hs using intermediateFieldGt (𝒯 := 𝒯) ⟨p, T1⟩ j i t
  obtain ⟨n, hn⟩ : ∃ n, n = (Finset.univ.erase o).card := ⟨_, rfl⟩
  have key := fun y hy y0Impl => hn ▸ evalEqUniv_2 aevalEqPolynomial (f y hy) (pow_ne_zero j y0Impl) fun Q s => hJImpl ▸ hs Q (θ y) (u y o) s _ ((hU y hy).2 o)
  have z : ∀ y, toSubmoduleInProof 𝒯 j (θ y) (u y o) (⟨p, T1⟩, .inl p) = θ y p ^ j * θ y p := fun _ => rfl
  refine ⟨j * i + j + 2 + J * n, X (⟨p, T1⟩, .inl p) * -homogeneousComponent (J * n + J) (constantCoeffEqAdd (pderiv (.inr (some 1)) Ψ)),
    X (⟨p, T1⟩, .inl p) ^ (j * i + j + 2) * homogeneousComponent (J * n) (constantCoeffEqAdd (pderiv (.inr none) Ψ)), ?_,
    (isHomogeneous_X_pow _ _).mul (homogeneousComponent_isHomogeneous _ _), ?_, fun y hy => ?_⟩
  · rw [show j * i + j + 2 + J * n + i = 1 + (J * n + J) by rw [hJImpl]; ring]
    exact (isHomogeneous_X _ _).mul (homogeneousComponent_isHomogeneous _ _).neg
  · beta_reduce
    rw [map_mul, map_pow, eval_X, z, (key x hx T2Impl).1]
    refine mul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ T2Impl) T2Impl)) (Finset.prod_ne_zero_iff.2 fun q hq =>
      mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ T2Impl)) (sub_ne_zero.2 fun e => (Finset.ne_of_mem_erase hq).symm (ht ?_)))
    rw [(hU x hx).2, (hU x hx).2] at e
    exact mul_left_cancel₀ (pow_ne_zero _ T2Impl) e
  · beta_reduce
    rw [map_mul, map_mul, map_pow, map_neg, eval_X, z]
    by_cases y0Impl : θ y p = 0
    · simp [y0Impl]
    rw [(key y hy y0Impl).1, (key y hy y0Impl).2, (hU y hy).1, hJImpl]
    ring

end PureShimuraBounds.SepSmulRightInjectiveTheory.AdjContDiffPiTheory
