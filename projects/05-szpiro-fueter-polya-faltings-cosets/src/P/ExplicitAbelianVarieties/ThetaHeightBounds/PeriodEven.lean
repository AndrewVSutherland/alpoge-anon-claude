import P.ExplicitAbelianVarieties.ThetaFunctions.TEqZero
import P.ExplicitAbelianVarieties.ThetaHeightBounds.Tangent

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open MvPolynomial Matrix

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {N k k' : ℕ}
    {F G : FinInProof ν → ℂ}

structure WittVectorMvPolynomialCondition (N : ℕ) (Ω : Matrix ν ν ℂ) (k : ℕ) (F : FinInProof ν → ℂ) : Prop where
  differentiableAtGtTop : DifferentiableExpCondition Ω k F
  period : ∀ l, expDifferentiable k ((N : ℝ) • explicitBounds_2 l) F = F

omit [DecidableEq ν] in
theorem szpiroConjectureEqRoot (h : Ω.IsSymm) (a : FinInProof ν) (L : ν → ℂ) :
    (fun i => L i + a.1 i) ⬝ᵥ Ω *ᵥ (fun i => L i + a.1 i) + (fun i =>
      2 * L i + a.1 i) ⬝ᵥ explicitBounds_5 a.2 =
      explicitBounds_5 a.1 ⬝ᵥ explicitBounds_3 Ω a + L ⬝ᵥ (Ω *ᵥ L + 2 • explicitBounds_3 Ω a) := by
  have e₁ : (fun i => L i + a.1 i) = L + explicitBounds_5 a.1 := rfl
  have e₂ : (fun i => 2 * L i + a.1 i) = L + L + explicitBounds_5 a.1 := by
    funext i; simp [explicitBounds_5, two_mul]
  rw [e₁, e₂, explicitBounds_3]
  simp only [add_dotProduct, dotProduct_add, mulVec_add, two_smul,
    dotProductMulVecDotProductCommEq h (explicitBounds_5 a.1) L]
  ring

omit [DecidableEq ν] in
theorem valuationIdentityIdentity_8 (h : IsSymmPosDefCondition Ω) (a : FinInProof ν) (b : FactorialCarrier ν N) :
    valuationIdentity_4 N Ω a b = expDifferentiable 1 (explicitBounds_4 b) (expInProof_6 Ω) a := by
  simp only [valuationIdentity_4, fieldIdentity, of_apply, expDifferentiable, elimInProof_18, expInProof_6, expInProof_21, Option.elim,
    one_mul, Complex.ofReal_one, ← tsum_mul_left,
    ← expIdentity_4]
  exact tsum_congr fun l => by rw [szpiroConjectureEqRoot h.1 (a + explicitBounds_4 b) fun i => l i]

theorem valuationIdentityNeZero (h : IsSymmPosDefCondition Ω) (hN : Even N) (N₀ : N ≠ 0) (a : FinInProof ν) :
    valuationIdentity_4 N Ω a ≠ 0 := by
  have e : valuationIdentity_4 N Ω a = subalgebraOpens_2 N Ω ((N : ℝ)⁻¹ • a) := funext fun b => by
    rw [valuationIdentityIdentity_8 h, subalgebraOpens_2, smul_inv_smul₀ (Nat.cast_ne_zero.2 N₀)]
  exact e ▸ h.subalgebraOpensNeZero hN N₀ _

theorem valuationIdentityGt (h : IsSymmPosDefCondition Ω) (hN : Even N) (b : FactorialCarrier ν N) :
    WittVectorMvPolynomialCondition N Ω 1 fun a => valuationIdentity_4 N Ω a b := by
  simp only [valuationIdentityIdentity_8 h]
  refine ⟨by simpa using h.isOpenUnivDifferentiableOnConst.expDifferentiable h (explicitBounds_4
    b), fun l => funext fun a => ?_⟩
  obtain ⟨u, hu⟩ := existsValuationIntegerSmulInvSmul b
  obtain ⟨j, hj⟩ := hN
  have e := expDifferentiableEqExp h (explicitBounds_4 b) a ((N : ℤ) • l)
  rw [explicitBoundsEq, Int.cast_natCast, explicitBoundsIdentity_2,
    ← explicitBoundsIdentity (explicitBounds_4 b), hu, subIdentity_5,
    ← expEqPow] at e
  rw [expDifferentiable, e, ← mul_assoc, ← expIdentity_4, ← expIdentity_4, ← expIdentity_4,
    expIdentity_9 (t := 0)
    (j * N * (l.1 ⬝ᵥ l.2) + (u.1 ⬝ᵥ l.2 - u.2 ⬝ᵥ l.1)), expEqOne, one_mul]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  rw [show (N : ℂ) = j + j by exact_mod_cast hj]
  ring

namespace WittVectorMvPolynomialCondition

section
omit [DecidableEq ν]

theorem const (c : ℂ) : WittVectorMvPolynomialCondition N Ω 0 fun _ => c :=
  ⟨⟨fun _ => c, differentiable_const _, by simp [expEqOne]⟩, fun l => funext fun a => by
    simp [expDifferentiable, expEqOne]⟩

theorem aevalIff : WittVectorMvPolynomialCondition N Ω k 0 :=
  ⟨⟨fun _ => 0, differentiable_const _, by simp⟩, fun l => funext fun a => by simp [expDifferentiable]⟩

theorem mul (hF : WittVectorMvPolynomialCondition N Ω k F) (hG : WittVectorMvPolynomialCondition N Ω k' G) :
    WittVectorMvPolynomialCondition N Ω (k + k') (F * G) := by
  obtain ⟨f, f₁, f₂⟩ := hF.differentiableAtGtTop
  obtain ⟨g, g₁, g₂⟩ := hG.differentiableAtGtTop
  refine ⟨⟨f * g, f₁.mul g₁, fun a => ?_⟩, fun l => funext fun a => ?_⟩
  · simp only [Pi.mul_apply, f₂, g₂, Nat.cast_add, Complex.ofReal_add, add_mul, expIdentity_4]
    ring
  · rw [Pi.mul_apply, ← congrFun (hF.period l) a, ← congrFun (hG.period l) a]
    simp only [expDifferentiable, Pi.mul_apply, Nat.cast_add, Complex.ofReal_add, add_mul, expIdentity_4]
    ring

theorem inlMemInr {α : Type} (s : Finset α) {d : α → ℕ} {F : α → FinInProof ν → ℂ} (hF : ∀ i ∈ s,
    WittVectorMvPolynomialCondition N Ω (d i) (F i)) :
    WittVectorMvPolynomialCondition N Ω (∑ i ∈ s, d i) (∏ i ∈ s, F i) := by
  induction s using Finset.cons_induction with
  | empty => exact const 1
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.prod_cons]
    exact (hF i (by simp)).mul (ih fun j hj => hF j (by simp [hj]))

theorem pow (hF : WittVectorMvPolynomialCondition N Ω k F) (n : ℕ) : WittVectorMvPolynomialCondition N Ω (n * k) (F ^ n) := by
  simpa using inlMemInr (Finset.range n) fun _ _ => hF

end

theorem add (hF : WittVectorMvPolynomialCondition N Ω k F) (hG : WittVectorMvPolynomialCondition N Ω k G) : WittVectorMvPolynomialCondition N Ω k (F + G) :=
  ⟨hF.differentiableAtGtTop.add hG.differentiableAtGtTop, fun l => funext fun a => by
    rw [Pi.add_apply, ← congrFun (hF.period l) a, ← congrFun (hG.period l) a]
    simp only [expDifferentiable, Pi.add_apply, mul_add]⟩

theorem eval {σ : Type} {w : σ → ℕ} {x : FinInProof ν → σ → ℂ} (hx : ∀ v,
    WittVectorMvPolynomialCondition N Ω (w v) fun a => x a v)
    {Q : MvPolynomial σ ℂ} (hQ : Q.IsWeightedHomogeneous w k) :
      WittVectorMvPolynomialCondition N Ω k fun a => eval (x a) Q := by
  have e : (fun a => MvPolynomial.eval (x a) Q) =
      ∑ d ∈ Q.support, (fun _ => Q.coeff d) * ∏ v ∈ d.support, (fun a => x a v) ^ d v := by
    funext a
    simp [eval_eq]
  rw [e]
  refine Finset.sum_induction _ _ (fun _ _ => add) aevalIff fun d hd => ?_
  have := (const (Q.coeff d)).mul (inlMemInr d.support fun v _ => (hx v).pow (d v))
  rwa [zero_add, show ∑ v ∈ d.support, d v * w v = k from hQ (mem_support_iff.1 hd)] at this

theorem prodNeZero (h : IsSymmPosDefCondition Ω) {α : Type} (s : Finset α) {d : α → ℕ} {F : α →
    FinInProof ν → ℂ}
    (hF : ∀ i ∈ s, WittVectorMvPolynomialCondition N Ω (d i) (F i)) (F₀ : ∀ i ∈ s, F i ≠ 0) : ∏ i ∈ s, F i ≠ 0 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.prod_cons]
    exact (hF i (by simp)).differentiableAtGtTop.valueNeZero_20 h (inlMemInr s fun j hj => hF j (by simp [hj])).differentiableAtGtTop (F₀ i (by
      simp))
      (ih (fun j hj => hF j (by simp [hj])) fun j hj => F₀ j (by simp [hj]))

theorem finrankLeNcard (h : IsSymmPosDefCondition Ω) (hN : Even N) (N₀ : N ≠ 0) (k₀ : k ≠ 0) {α : Type}
    [Fintype α] {F : α → FinInProof ν → ℂ}
    (hF : ∀ i, WittVectorMvPolynomialCondition N Ω k (F i)) (hi : LinearIndependent ℂ F) :
    Fintype.card α ≤ (k * N ^ 2) ^ Fintype.card ν := by
  refine h.cardBound_199 (F := fun i a => F i ((N : ℝ) • a)) (by
    positivity) (fun i => ?_) (fun i l => funext fun a => ?_) ?_
  · obtain ⟨f, f₁, f₂⟩ := (hF i).differentiableAtGtTop
    refine ⟨fun z => f ((N : ℂ) • z), f₁.comp (by fun_prop), fun a => ?_⟩
    simp only [f₂, smulFstSmulSndEq_2, Prod.smul_fst, explicitBoundsIdentity_4, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    push_cast
    congr 2
    ring
  · rw [Even.neg_one_zpow (by
      push_cast
      exact ((((Int.even_coe_nat N).2 hN).pow_of_ne_zero two_ne_zero).mul_left _).mul_right _),
        one_smul,
      ← congrFun ((hF i).period l) _]
    simp only [expDifferentiable, smul_add, explicitBoundsIdentity, explicitBoundsIdentity_2]
    push_cast
    congr 2
    ring
  · rw [Fintype.linearIndependent_iff] at hi ⊢
    refine fun c hc => hi c (funext fun a => ?_)
    simpa [smul_inv_smul₀ (Nat.cast_ne_zero.2 N₀ : (N : ℝ) ≠ 0)] using congrFun hc ((N : ℝ)⁻¹ • a)

end WittVectorMvPolynomialCondition

theorem formInProof_4 (h : IsSymmPosDefCondition Ω) (hN : Even N) {σ : Type} (f : σ →
    FactorialCarrier ν N) {Q : MvPolynomial σ ℂ}
    (hQ : Q.IsHomogeneous k) : WittVectorMvPolynomialCondition N Ω k fun a => eval (valuationIdentity_4 N Ω a ∘ f) Q :=
  WittVectorMvPolynomialCondition.eval (w := 1) (fun v => valuationIdentityGt h hN (f v)) hQ

theorem evalNeZero_20 (h : IsSymmPosDefCondition Ω) (hN : Even N) {σ : Type} (f : σ →
    FactorialCarrier ν N) {Q Q' : MvPolynomial σ ℂ}
    (hQ : Q.IsHomogeneous k) (hQ' : Q'.IsHomogeneous k') (Q₀ : ∃ a, eval (valuationIdentity_4 N Ω a ∘ f) Q ≠ 0)
    (Q₁ : ∃ a, eval (valuationIdentity_4 N Ω a ∘ f) Q' ≠ 0) : ∃ a, eval (valuationIdentity_4 N Ω a ∘ f) (Q * Q') ≠ 0 := by
  simpa [Function.ne_iff] using (formInProof_4 h hN f hQ).differentiableAtGtTop.valueNeZero_20 h
    (formInProof_4 h hN f hQ').differentiableAtGtTop
    (Function.ne_iff.2 Q₀) (Function.ne_iff.2 Q₁)

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {N M k m : ℕ}
    {F G G' : FinInProof ν → ℂ}

structure MatrixPeriodPeriodData (m : ℕ) (Ω : Matrix ν ν ℂ) (G : FinInProof ν → ℂ) : Prop where
  differentiableAtGtTop : DifferentiableExpCondition Ω 1 G
  period : ∀ l, expDifferentiable 1 ((m : ℝ) • explicitBounds_2 l) G = G
  hGIdentity : ∀ u, expDifferentiable 1 (explicitBounds_2 (u, 0)) G = G

theorem addCommEq (l l' : (ν → ℤ) × (ν → ℤ)) (G : FinInProof ν → ℂ) :
    expDifferentiable 1 (explicitBounds_2 l) (expDifferentiable 1 (explicitBounds_2 l') G) = expDifferentiable 1
      (explicitBounds_2 l') (expDifferentiable 1 (explicitBounds_2 l) G) := by
  rw [expIdentity_14, expIdentity_14, add_comm,
    dotProductCommEq (explicitBounds_2 l), subIdentity_5,
    expIdentity_9 (l'.1 ⬝ᵥ l.2 - l'.2 ⬝ᵥ l.1)]
  push_cast
  ring

theorem MatrixPeriodPeriodData.valueEqZero_789 [NeZero m] (hG : MatrixPeriodPeriodData m Ω G) (h : IsSymmPosDefCondition Ω)
    (hm : Even m) {b : FactorialCarrier ν m}
    (hb : submoduleInProof_135 b G ≠ 0) : b.2 = 0 := by
  obtain ⟨c, hc⟩ := submoduleEqExpDifferentiable h hm hG.differentiableAtGtTop hG.period b
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hb
  funext i
  have e : expDifferentiable 1 (explicitBounds_2 (Pi.single i 1, 0)) (submoduleInProof_135 b G) = submoduleInProof_135 b G := by
    rw [submoduleInProof_135, expDifferentiableIdentity_2]
    exact Finset.sum_congr rfl fun c _ => by
      rw [expExpDifferentiable, expDifferentiableIdentity, expDifferentiableIdentity,
        addCommEq, hG.hGIdentity]
  have e₁ := congrFun e w
  rw [hc] at hw e₁
  rw [expDifferentiable, Pi.smul_apply, expDifferentiableEqExp h, smul_eq_mul, Pi.smul_apply,
    smul_eq_mul] at e₁
  have e₂ : expInProof_3 ((1 : ℝ) * explicitBounds (explicitBounds_2 (Pi.single i 1, 0)) w) * expInProof_3
    (-(explicitBounds (explicitBounds_2 (Pi.single i 1, 0)) w : ℝ)) = 1 := by
    rw [← expIdentity_4, Complex.ofReal_one, one_mul, add_neg_cancel, expEqOne]
  obtain ⟨z, hz⟩ :=
    rEqK_2 (r := explicitBounds (explicitBounds_4 b)
    (explicitBounds_2 (Pi.single i 1, 0))) (mul_right_cancel₀ hw (by
    simp only [dotProduct_zero, zpow_zero, one_mul, Pi.smul_apply, smul_eq_mul] at e₁ ⊢
    linear_combination e₁ - expInProof_3 ((2 * explicitBounds (explicitBounds_4 b)
      (explicitBounds_2 (Pi.single i 1, 0)) : ℝ) :
      ℂ) * c * expDifferentiable 1 (explicitBounds_4 b) (expInProof_6 Ω) w * e₂))
  rw [singleIdentity_63] at hz
  simp only [explicitBounds, dotProduct_zero, dotProduct_single, mul_one, zero_sub,
    explicitBounds_4] at hz
  have m₀ : (m : ℝ) ≠ 0 := NeZero.ne _
  have e₃ : ((b.2 i : ℕ) : ℝ) = m * -z := by
    field_simp at hz
    linear_combination -hz
  have e₄ : ((b.2 i : ℕ) : ℤ) = m * -z := by exact_mod_cast e₃
  exact Fin.ext (Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 ⟨_, e₄⟩) (b.2 i).2)

theorem MatrixPeriodPeriodData.valueEqZero_215 (hG : MatrixPeriodPeriodData m Ω G) (hG' : MatrixPeriodPeriodData m Ω G')
    (h : IsSymmPosDefCondition Ω) (hm : Even m)
    (m₀ : m ≠ 0) (G₀ : G ≠ 0) (hz : ∀ u v : ν → ℤ, G (fun i => u i / m, fun i => v i) = 0) :
      G' 0 = 0 := by
  have := NeZero.mk m₀
  have m₁ : (m : ℝ) ≠ 0 := NeZero.ne _
  have card : (Fintype.card (FactorialCarrier ν m) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((submoduleEqCard (m := m) (F := G)).trans_ne (smul_ne_zero card G₀))
  obtain ⟨c, hc⟩ := submoduleEqExpDifferentiable h hm hG.differentiableAtGtTop hG.period b
  have hP : ∀ u : ν → ℤ, submoduleInProof_135 b G (fun i => u i / m, 0) = 0 := fun u => by
    rw [submoduleInProof_135, Finset.sum_apply]
    refine Finset.sum_eq_zero fun d _ => ?_
    have e : ((fun i => u i / m, 0) : FinInProof ν) + explicitBounds_2 (valuationInteger d) =
        (fun i => (((u + (m : ℤ) • (valuationInteger d).1) i : ℤ) : ℝ) / m, fun i =>
          ((valuationInteger d).2 i : ℝ)) := by
      ext i
      · simp only [explicitBounds_2, Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        field_simp
      · simp [explicitBounds_2]
    simp only [expExpDifferentiable, expDifferentiable, Pi.smul_apply, e, hz, mul_zero, smul_zero]
  refine (smul_eq_zero.1 ((congrFun (submoduleEqCard (m := m) (F := G')) 0).symm.trans
    ?_)).resolve_left card
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun b' _ => by_contra fun hb' => hb' ?_
  obtain ⟨c', hc'⟩ := submoduleEqExpDifferentiable h hm hG'.differentiableAtGtTop hG'.period b'
  have e : ((fun i => ((valuationInteger b').1 - (valuationInteger b).1) i / m,
    0) : FinInProof ν) + explicitBounds_4 b = 0 + explicitBounds_4 b' := by
    ext i
    · simp [explicitBounds_4, valuationInteger, sub_div]
    · simp [explicitBounds_4, hG.valueEqZero_789 h hm hb, hG'.valueEqZero_789 h hm (Function.ne_iff.2 ⟨0,
        hb'⟩)]
  have e' := hP ((valuationInteger b').1 - (valuationInteger b).1)
  rw [hc] at hb e'
  rw [Pi.smul_apply, expDifferentiable, e, smul_eq_zero_iff_right (left_ne_zero_of_smul hb),
    mul_eq_zero_iff_left (expNeZero _)] at e'
  rw [hc', Pi.smul_apply, expDifferentiable, e', mul_zero, smul_zero]

omit [DecidableEq ν] in
theorem WittVectorMvPolynomialCondition.powGtMul (hF : WittVectorMvPolynomialCondition N Ω k F) (N₀ : N ≠ 0) (k₀ : k ≠ 0) :
    MatrixPeriodPeriodData (k * N ^ 2) ((k * N ^ 2 : ℂ) • Ω) fun a =>
      F ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2) := by
  have N₁ : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have k₁ : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have N₂ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have k₂ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have key : ∀ (y : FinInProof ν) l,
    ((N : ℝ) • y.1, (k * N : ℝ)⁻¹ • y.2) = (N : ℝ) • explicitBounds_2 l →
      (expDifferentiable 1 y fun a => F ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2)) = fun a =>
        F ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2) :=
    fun y l e => funext fun a => by
      rw [← congrFun (hF.period l) _, ← e]
      simp only [expDifferentiable, explicitBounds, Prod.fst_add, Prod.snd_add, smul_add,
        Prod.mk_add_mk, smul_dotProduct, dotProduct_smul,
        smul_eq_mul]
      push_cast
      congr 2
      field_simp
  obtain ⟨f, f₁, f₂⟩ := hF.differentiableAtGtTop
  refine ⟨⟨fun z => f ((k * N : ℂ)⁻¹ • z), f₁.comp (by fun_prop), fun a => ?_⟩,
    fun l => key _ (((k * N ^ 2 : ℕ) : ℤ) • l.1, l.2) ?_, fun u => key _ (u, 0) ?_⟩
  · have e : explicitBounds_3 Ω ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2) = (k * N : ℂ)⁻¹ • explicitBounds_3
      ((k * N ^ 2 : ℂ) • Ω) a := by
      simp only [explicitBounds_3, explicitBoundsIdentity_4, mulVec_smul, smul_mulVec, smul_add, smul_smul]
      push_cast
      congr 2
      field_simp
    simp only [f₂, e, explicitBoundsIdentity_4, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    congr 2
    field_simp
  · ext i
    · simp [explicitBounds_2]
    · simp only [explicitBounds_2, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      push_cast
      field_simp
  · ext i <;> simp [explicitBounds_2]

theorem WittVectorMvPolynomialCondition.evalNeZero_3 (hF : WittVectorMvPolynomialCondition N Ω k F) (h : IsSymmPosDefCondition Ω) (hN : Even N)
    (M₀ : M ≠ 0) (hM : N * k ∣ M)
    (F₀ : F ≠ 0) : ∃ l, F (nNeValuation M l) ≠ 0 := by
  obtain ⟨j, rfl⟩ := hM
  have N₀ : N ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul M₀)
  have k₀ : k ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul M₀)
  have N₂ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have k₂ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have j₂ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul M₀)
  have h' : IsSymmPosDefCondition ((k * N ^ 2 : ℂ) • Ω) := ⟨h.1.smul _, by
    convert h.2.smul (a := (k * N ^ 2 : ℝ)) (by positivity) using 1
    ext u v
    simp only [map_apply, Matrix.smul_apply, smul_eq_mul, ← Complex.im_ofReal_mul]
    push_cast
    rfl⟩
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (valuationIdentityNeZero h hN N₀ 0)
  have hF' := (valuationIdentityGt h hN b).pow k
  rw [mul_one] at hF'
  by_contra! hz
  have e := (hF.powGtMul N₀ k₀).valueEqZero_215 (hF'.powGtMul N₀ k₀) h'
    ((hN.pow_of_ne_zero two_ne_zero).mul_left _) (by positivity)
    (fun e => F₀ (funext fun a => by
      simpa only [smul_inv_smul₀ N₂, inv_smul_smul₀ (mul_ne_zero k₂ N₂), Pi.zero_apply] using
        congrFun e ((N : ℝ)⁻¹ • a.1, (k * N : ℝ) • a.2)))
    fun u v => (congrArg F (by
      ext i <;> simp only [nNeValuation, explicitBounds_2, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
        smul_eq_mul] <;> push_cast <;>
        field_simp)).trans (hz ((j : ℤ) • (u, v)))
  simp only [Prod.fst_zero, Prod.snd_zero, smul_zero, Pi.pow_apply] at e
  exact pow_ne_zero k hb e

theorem WittVectorMvPolynomialCondition.valueNeZero_99 (hF : WittVectorMvPolynomialCondition N Ω k F) (h : IsSymmPosDefCondition Ω) (hN : Even N)
    (M₀ : M ≠ 0) {K : ℕ}
    (hM : N * K.factorial ∣ M) (hk : k ≤ K) (F₀ : F ≠ 0) : ∃ l, F (nNeValuation M l) ≠ 0 := by
  obtain rfl | k₀ := k.eq_zero_or_pos
  · obtain ⟨b, hb⟩ :=
      Function.ne_iff.1 (valuationIdentityNeZero h hN (left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero M₀ hM)) 0)
    have hb' := valuationIdentityGt h hN b
    exact ((hF.mul hb').evalNeZero_3 h hN M₀ ((mul_dvd_mul_left N (one_dvd _)).trans hM)
      (hF.differentiableAtGtTop.valueNeZero_20 h hb'.differentiableAtGtTop F₀ (Function.ne_iff.2 ⟨0, hb⟩))).imp fun l =>
        left_ne_zero_of_mul
  · exact hF.evalNeZero_3 h hN M₀ ((mul_dvd_mul_left N (Nat.dvd_factorial k₀ hk)).trans hM) F₀

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open MvPolynomial

variable {ν ρ : Type} [Fintype ν] [DecidableEq ν] [DecidableEq ρ] {Ω : Matrix ν ν ℂ} {N : ℕ}

theorem evalGt_18 (h : IsSymmPosDefCondition Ω) (hN : Even N)
    {H : MvPolynomial (ρ × FactorialCarrier ν N) ℂ} {d : ρ → ℕ}
    (hH : H.IsWeightedHomogeneous (fun v => Pi.single v.1 1) d) (a : ρ → FinInProof ν) (i : ρ) :
    WittVectorMvPolynomialCondition N Ω (d i) fun t => eval (fun v => valuationIdentity_4 N Ω (Function.update a i t v.1) v.2) H := by
  refine WittVectorMvPolynomialCondition.eval (w := fun v => (Pi.single v.1 1 : ρ → ℕ) i) (fun v => ?_) fun e he => ?_
  · by_cases hvImpl : v.1 = i
    · simpa [hvImpl] using valuationIdentityGt h hN v.2
    · simpa [hvImpl, Ne.symm hvImpl] using WittVectorMvPolynomialCondition.const _
  · simp [← hH he, Finsupp.weight_apply, Finsupp.sum]

omit [Fintype ν] [DecidableEq ν] in
theorem totalDegreeBound_27 {H : MvPolynomial (ρ × FactorialCarrier ν N) ℂ} {d : ρ →
    ℕ}
    (hH : H.IsWeightedHomogeneous (fun v => Pi.single v.1 1) d) (H₀ : H ≠ 0) (i : ρ) :
      d i ≤ H.totalDegree := by
  obtain ⟨e, he⟩ := exists_coeff_ne_zero H₀
  refine le_trans ?_ (le_totalDegree (mem_support_iff.2 he))
  simp only [← hH he, Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply,
    Pi.single_apply]
  exact Finset.sum_le_sum fun v _ => by split_ifs <;> simp

theorem keyEval : MatrixMvPolynomialCondition_6 := by
  intro g N M k r Ω S h hN M₀ hM hk hS
  choose! d hd using fun H m => (hS H m).1
  have key : ∀ s : Finset (Fin r), ∃ l : Fin r → _, ∀ H ∈ S, ∃ a : Fin r → FinInProof (Fin g),
      (∀ i ∈ s, a i = nNeValuation M (l i)) ∧ eval (fun v => valuationIdentity_4 N Ω (a v.1) v.2) H ≠ 0 := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, fun H m => (hS H m).2.imp fun a ha => ⟨by simp, ha⟩⟩
    | insert i s hi ih =>
      obtain ⟨l, hl⟩ := ih
      choose! a ha ha' using hl
      have sec := fun H m => evalGt_18 h hN (hd H m) (a H) i
      obtain ⟨t, ht⟩ := (WittVectorMvPolynomialCondition.inlMemInr S sec).valueNeZero_99 h hN M₀ hM
        ((Finset.sum_le_sum fun H m => totalDegreeBound_27 (hd H m)
          (fun e => ha' H m (by rw [e, map_zero])) i).trans hk)
        (WittVectorMvPolynomialCondition.prodNeZero h S sec fun H m => Function.ne_iff.2 ⟨a H i, by
          simpa using ha' H m⟩)
      rw [Finset.prod_apply, Finset.prod_ne_zero_iff] at ht
      refine ⟨Function.update l i t, fun H m => ⟨_, fun j hj => ?_, ht H m⟩⟩
      by_cases e : j = i
      · simp [e]
      · simp [e, ha H m j (Finset.mem_of_mem_insert_of_ne hj e)]
  obtain ⟨l, hl⟩ := key Finset.univ
  refine ⟨l, fun H m => ?_⟩
  obtain ⟨a, ha, ha'⟩ := hl H m
  simpa only [ha _ (Finset.mem_univ _)] using ha'

end ExplicitAbelianVarieties

end
