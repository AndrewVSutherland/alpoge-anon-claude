import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import P.ExplicitAbelianVarieties.ThetaFunctions.ExpValuationInteger

section

open ExplicitBounds.IsOpenInterPreimageIsOpenComplTheory
namespace ExplicitBounds.ThetaFunctions

open Complex Matrix Topology

theorem addEqMul_39 {E A : Type} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E]
    [CommGroup A] {S : Set E} (ho : IsOpen S) (hd : Dense S) {h : E → A} {s₀ : E} {c : A}
    (H : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S, x + y + z + w = s₀ → h x * h y * h z * h w = c) :
    ∃ (χ : E → A) (C : A), (∀ x y, χ (x + y) = χ x * χ y) ∧ ∀ w ∈ S, h w = C * χ w := by
  have oneMemPow : ∀ s : E, IsOpen {z | s - z ∈ S} := fun s => ho.preimage (by fun_prop)
  have d1 : ∀ s : E, Dense {z | s - z ∈ S} := fun s =>
    hd.preimage (Homeomorph.subLeft s).isOpenMap
  have powBoundInProof : ∀ s : E, IsOpen {z | s + z ∈ S} := fun s => ho.preimage (by fun_prop)
  have d2 : ∀ s : E, Dense {z | s + z ∈ S} := fun s =>
    hd.preimage (Homeomorph.addLeft s).isOpenMap
  have e1 : ∀ s : E, ∃ z, z ∈ S ∧ s - z ∈ S := fun s =>
    (hd.inter_of_isOpen_left (d1 s) ho).nonempty
  choose w hw using e1
  let φ : E → A := fun s => h (w s) * h (s - w s)
  have i1Impl : ∀ s z, z ∈ S → s - z ∈ S → h z * h (s - z) * φ (s₀ - s) = c := by
    intro s z a b
    rw [← H z a (s - z) b _ (hw (s₀ - s)).1 _ (hw (s₀ - s)).2 (by abel)]
    simp only [φ, mul_assoc]
  have i2Impl : ∀ x y, x ∈ S → y ∈ S → φ (x + y) = h x * h y := by
    intro x y a b
    have p := i1Impl (x + y) x a (by simpa using b)
    have q := i1Impl (x + y) _ (hw _).1 (hw _).2
    rw [← q] at p
    have := mul_right_cancel p
    simp only [add_sub_cancel_left] at this
    exact this.symm
  have i3Impl : ∀ s t, φ s * φ t = φ 0 * φ (s + t) := by
    intro s t
    obtain ⟨z, ⟨⟨z1Impl, z2Impl⟩, powMemAddSubmonoid⟩, finCasesExacts⟩ := (((hd.inter_of_isOpen_left (d1 s) ho).inter_of_isOpen_right
      (d1 0) (oneMemPow 0)).inter_of_isOpen_right (d2 t) (powBoundInProof t)).nonempty
    have a := i2Impl _ _ z1Impl z2Impl
    have b := i2Impl _ _ powMemAddSubmonoid finCasesExacts
    have c := i2Impl _ _ z1Impl powMemAddSubmonoid
    have d := i2Impl _ _ z2Impl finCasesExacts
    rw [show z + (s - z) = s by abel] at a
    rw [show 0 - z + (t + z) = t by abel] at b
    rw [show z + (0 - z) = 0 by abel] at c
    rw [show s - z + (t + z) = s + t by abel] at d
    rw [a, b, c, d]
    exact mul_mul_mul_comm _ _ _ _
  refine ⟨fun s => φ s / φ 0, φ (w 0) / h (w 0), fun x y => ?_, fun x hx => ?_⟩
  · rw [div_mul_div_comm, i3Impl, mul_div_mul_left_eq_div]
  · rw [div_mul_div_comm, i3Impl, i2Impl _ _ (hw 0).1 hx, mul_comm (φ 0), mul_div_mul_right_eq_div,
      mul_div_cancel_left]

theorem denseDistinct_5 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    {f : E → ℂ} (hf : Differentiable ℂ f) (hn : f ≠ 0) : Dense {z | f z ≠ 0} := by
  have ha : AnalyticOnNhd ℂ f Set.univ :=
    analyticOnNhdInProof_4 isOpen_univ hf.differentiableOn
  intro z
  by_contra hz
  apply hn
  have : f =ᶠ[𝓝 z] 0 := by
    rw [mem_closure_iff_frequently, Filter.not_frequently] at hz
    filter_upwards [hz] with y hy
    simpa using hy
  funext y
  exact ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ z)
    this (Set.mem_univ y)

variable {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ} {m : ℕ}

omit [DecidableEq n] in
theorem addIdentity_561 (a b c : FinInProof n) :
    explicitBounds (a + b) c = explicitBounds a c + explicitBounds b c := by
  simp only [explicitBounds, Prod.fst_add, Prod.snd_add, add_dotProduct]; ring

omit [DecidableEq n] in
theorem addIdentity_394 (a b c : FinInProof n) :
    explicitBounds a (b + c) = explicitBounds a b + explicitBounds a c := by
  simp only [explicitBounds, Prod.fst_add, Prod.snd_add, dotProduct_add]; ring

omit [DecidableEq n] in
theorem mulIdentity_925 (r : ℝ) (a b : FinInProof n) :
    explicitBounds (r • a) b = r * explicitBounds a b := by
  simp only [explicitBounds, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem mulIdentity_1453 (r : ℝ) (a b : FinInProof n) :
    explicitBounds a (r • b) = r * explicitBounds a b := by
  simp only [explicitBounds, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem subIdentity_153 (a b : FinInProof n) :
    explicitBounds a b = - explicitBounds b a := by
  simp only [explicitBounds]; rw [dotProduct_comm a.1, dotProduct_comm a.2]; ring

omit [DecidableEq n] in
theorem valueEqZero_102 (a : FinInProof n) : explicitBounds a 0 = 0 := by simp [explicitBounds]

theorem powEqOne_72 (k : ℤ) : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
  rw [← mul_zpow]; simp

theorem addEqPow_2 (h : IsSymmPosDefCondition Ω) (l : (n → ℤ) × (n →
    ℤ)) (y : FinInProof n) :
    expInProof_6 Ω (y + explicitBounds_2 l) = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * expInProof_3
      (-(explicitBounds (explicitBounds_2 l) y : ℝ)) * expInProof_6 Ω y := by
  have := congrFun (h.expDifferentiableEqPow l) y
  simp only [expDifferentiable, Pi.smul_apply, smul_eq_mul, ofReal_one, one_mul] at this
  rw [mul_right_comm, ← this, mul_right_comm, ← expIdentity_4]
  simp [expEqOne]

theorem addGt_54 (h : IsSymmPosDefCondition Ω) {a b c d : FinInProof n}
    (hs : a + b + c + d = 0) :
    DifferentiableExpCondition Ω 1 fun x => expInProof_6 Ω ((1 / 2 : ℝ) • x + a) * expInProof_6 Ω
      ((1 / 2 : ℝ) • x + b) *
      expInProof_6 Ω ((1 / 2 : ℝ) • x + c) * expInProof_6 Ω ((1 / 2 : ℝ) • x + d) := by
  obtain ⟨P, hP⟩ := h.existsToFunMapAdd
  have := DifferentiableExpCondition.inlMemInr (k := 1) h (α := Fin 4) (W := fun _ => Ω) (fun _ =>
    h) (l := fun _ => 1)
    (G := fun i => expDifferentiable 1 (![a, b, c, d] i) (expInProof_6 Ω)) (fun i =>
      h.isOpenUnivDifferentiableOnConst.expDifferentiable h _)
    (fun _ => (1 / 2 : ℝ) • LinearMap.id) (fun _ => (1 / 2 : ℂ) • (1 : Matrix n n ℂ))
    (fun _ x => by
      rw [← hP, Matrix.smul_mulVec, Matrix.one_mulVec]
      simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul]
      funext i
      simp)
    (fun x y => by
      simp only [LinearMap.smul_apply, LinearMap.id_apply, mulIdentity_925,
        mulIdentity_1453, Fin.sum_univ_four]
      ring)
  convert this using 2 with x
  simp only [Fin.prod_univ_four, expDifferentiable, LinearMap.smul_apply, LinearMap.id_apply,
    ofReal_one, one_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  set y := (1 / 2 : ℝ) • x
  have e : expInProof_3 (explicitBounds a y) * expInProof_3 (explicitBounds b y) * expInProof_3
    (explicitBounds c y) * expInProof_3 (explicitBounds d y) = 1 := by
    rw [← expIdentity_4, ← expIdentity_4, ← expIdentity_4, ← ofReal_add, ← ofReal_add, ← ofReal_add,
      ← addIdentity_561, ← addIdentity_561, ← addIdentity_561, hs, subIdentity_153,
      valueEqZero_102]
    simp [expEqOne]
  linear_combination (-(expInProof_6 Ω (y + a) * expInProof_6 Ω (y + b) * expInProof_6 Ω
    (y + c) * expInProof_6 Ω (y + d))) * e

theorem subalgebraOpensEqAdd (h : IsSymmPosDefCondition Ω) (hm : Even m) (h0 : m ≠ 0)
    {a b c d : FinInProof n} (hs : a + b + c + d = 0) :
    ∃ e : FactorialCarrier n m → ℂ, ∀ x : FinInProof n, ∑ i, e i * subalgebraOpens_2 m Ω x i =
      expInProof_6 Ω ((m / 2 : ℝ) • x + a) * expInProof_6 Ω ((m / 2 : ℝ) • x + b) *
      expInProof_6 Ω ((m / 2 : ℝ) • x + c) * expInProof_6 Ω ((m / 2 : ℝ) • x + d) := by
  obtain ⟨e, he⟩ :=
    h.expDifferentiableIdentity_3 hm h0 (addGt_54 h hs) (fun l => by
    obtain ⟨k, rfl⟩ := hm
    funext x
    have e1 : (1 / 2 : ℝ) • (x + ((k + k : ℕ) : ℝ) • explicitBounds_2 l) =
        (1 / 2 : ℝ) • x + explicitBounds_2 ((k : ℤ) • l) := by
      ext i <;> simp [explicitBounds_2] <;> ring
    have e2 : ((k + k : ℕ) : ℝ) • explicitBounds_2 l = (2 : ℝ) • explicitBounds_2 ((k : ℤ) • l) := by
      ext i <;> simp [explicitBounds_2] <;> ring
    simp only [expDifferentiable, e1]
    rw [e2]
    generalize (k : ℤ) • l = l'
    have e3Impl : x = (2 : ℝ) • (1 / 2 : ℝ) • x := by rw [smul_smul]; simp
    generalize (1 / 2 : ℝ) • x = y at e3Impl
    subst e3Impl
    simp only [add_right_comm y (explicitBounds_2 l'), addEqPow_2 h]
    have s := powEqOne_72 (l'.1 ⬝ᵥ l'.2)
    generalize (-1 : ℂ) ^ (l'.1 ⬝ᵥ l'.2) = ε at s
    have e : expInProof_3 ((1 : ℝ) * explicitBounds ((2 : ℝ) • explicitBounds_2 l') ((2 : ℝ) • y)) * expInProof_3
      (-(explicitBounds (explicitBounds_2 l') (y + a) : ℝ)) *
        expInProof_3 (-(explicitBounds (explicitBounds_2 l') (y + b) : ℝ)) * expInProof_3
          (-(explicitBounds (explicitBounds_2 l') (y + c) : ℝ)) *
        expInProof_3 (-(explicitBounds (explicitBounds_2 l') (y + d) : ℝ)) = 1 := by
      have z : explicitBounds (explicitBounds_2 l') a + explicitBounds
        (explicitBounds_2 l') b + explicitBounds (explicitBounds_2 l') c + explicitBounds
        (explicitBounds_2 l') d = 0 := by
        rw [← addIdentity_394, ← addIdentity_394, ← addIdentity_394, hs,
          valueEqZero_102]
      have z' := congrArg (fun r : ℝ => (r : ℂ)) z
      rw [← expIdentity_4, ← expIdentity_4, ← expIdentity_4, ← expIdentity_4, ← expEqOne]
      congr 1
      simp only [addIdentity_394, mulIdentity_925, mulIdentity_1453]
      push_cast at z' ⊢
      linear_combination -z'
    have s2 : ε * ε * ε * ε = 1 := by rw [s, one_mul, s]
    linear_combination (expInProof_6 Ω (y + a) * expInProof_6 Ω (y + b) * expInProof_6 Ω
      (y + c) * expInProof_6 Ω (y + d)) *
      (ε * ε * ε * ε * e + s2))
  refine ⟨e, fun x => ?_⟩
  have := congrFun he ((m : ℝ) • x)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, smul_smul] at this
  rw [show (m / 2 : ℝ) = 1 / 2 * m by ring, this]
  rfl

end ExplicitBounds.ThetaFunctions

end

section

open ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitBounds.ThetaFunctions

open Complex ComplexConjugate NumberField
variable {σ σ' : RingAut ℂ} {τ τ' : ℂ} {κ N M M₀ L : ℕ} {F G W : ℂ → ℂ} {e : algebraicClosureInProof →+* ℂ}

open Matrix in
theorem mulIdentity_460 {n : Type} [Fintype n] [DecidableEq n]
    {Ω Ω' : Matrix n n ℂ} {m : ℕ} [NeZero m]
    {F F' : FinInProof n → ℂ} (h : IsSymmPosDefCondition Ω) (h' : IsSymmPosDefCondition Ω') (hm : Even m)
      (hF : DifferentiableExpCondition Ω 1 F) (hF' : DifferentiableExpCondition Ω' 1 F')
    (hn : F ≠ 0) (hl : ∀ l, expDifferentiable 1 ((m : ℝ) • explicitBounds_2 l) F = F) (hl' : ∀ l,
      expDifferentiable 1 ((m : ℝ) • explicitBounds_2 l) F' = F')
    (T : FinInProof n →ₗ[ℝ] FinInProof n) (Λ : AddSubgroup (FinInProof n)) {c : ℂ}
    (h₁ : ∀ l, ∃ l', T (explicitBounds_2 l) = explicitBounds_2 (l + (2 : ℤ) • l'))
    (h₂ : ∀ l l', T (explicitBounds_2 l) = (m : ℝ) • explicitBounds_2 l' → ∃ l'',
      explicitBounds_2 l = (m : ℝ) • explicitBounds_2 l'')
    (h₃ : ∀ a ∈ Λ, σ (F a) = c * F' (T a))
    (h₄ : ∀ a ∈ Λ, ∀ b ∈ Λ, σ (expInProof_3 (explicitBounds a b)) = expInProof_3 (explicitBounds (T a) (T b)))
    (h₅ : ∀ l, explicitBounds_2 l ∈ Λ) (h₆ : ∀ b : FactorialCarrier n m, explicitBounds_4 b ∈ Λ) :
    ∃ d : ℂ, ∀ a ∈ Λ, σ (expInProof_6 Ω a) = d * expInProof_6 Ω' (T a) := by
  have k : (Fintype.card (FactorialCarrier n m) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((submoduleEqCard (m := m) (F := F)).trans_ne (smul_ne_zero k hn))
  obtain ⟨c₀, hc⟩ := submoduleEqExpDifferentiable h hm hF hl b
  have c0 : c₀ ≠ 0 := by
    rintro rfl
    exact hb (by rw [hc, zero_smul])
  choose U hU using h₁
  obtain ⟨u, hu⟩ := existsValuationIntegerSmulInvSmul b
  have hu' : (m : ℝ) • T (explicitBounds_4 b) = explicitBounds_2 (u + (2 : ℤ) • U u) := by
    rw [← map_smul, hu, hU]
  obtain ⟨c₁, hc'⟩ := expDifferentiableIdentity_4 h' hm hF' hl' hu'
  choose r hr using fun c : FactorialCarrier n m => valuationIntegerIdentity_2 (m := m)
    (valuationInteger c + (2 : ℤ) • U (valuationInteger c))
  choose w hw using fun c => hr c 0
  simp only [show valuationInteger (0 : FactorialCarrier n m) = 0 from rfl, zero_add] at hw
  have inj : Function.Injective r := fun c c' e => by
    obtain ⟨l, hl⟩ := h₂ (valuationInteger c + (-1 : ℤ) • valuationInteger c') (w c + (-1 : ℤ) • w c') (by
      rw [addIdentity_14, explicitBoundsEq, map_add, map_smul, hU, hU, hw, hw, e]
      simp only [addIdentity_14, explicitBoundsEq]
      push_cast
      module)
    rw [← Int.cast_natCast, ← explicitBoundsEq] at hl
    exact cIdentity_37 (l := l) (by rw [← injectiveInProof_106 hl]; simp)
  have key : ∀ a ∈ Λ, σ c₀ * σ (expInProof_6 Ω a) = c * c₁ * expInProof_6 Ω' (T a) := fun a ha => by
    have y := sub_mem ha (h₆ b)
    have e := congrArg σ (congrFun hc (a - explicitBounds_4 b))
    have e' := congrFun hc' (T (a - explicitBounds_4 b))
    rw [expValuationInteger, ← (Finite.injective_iff_bijective.1 inj).sum_comp
      fun c => expInProof_3 (-2 * explicitBounds (T (explicitBounds_4 b))
        (explicitBounds_2 (valuationInteger c))) • expExpDifferentiable (valuationInteger c) F'] at e'
    rw [Finset.sum_congr rfl fun c _ =>
      (expIdentity_147 hm hl' hu' (valuationInteger (r c)) (w c)).symm] at e'
    simp only [← hw] at e'
    simp only [submoduleInProof_135, expExpDifferentiable, expDifferentiable, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, sub_add_cancel, map_sum,
      map_mul, ← hU, ← map_add, ofReal_one, one_mul] at e e'
    rw [h₄ _ (h₆ b) _ y] at e
    refine mul_left_cancel₀ (expNeZero (explicitBounds (T (explicitBounds_4 b))
      (T (a - explicitBounds_4 b)))) ?_
    rw [mul_left_comm, ← e, mul_left_comm, mul_assoc, ← e', Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have a1 := h₄ _ (neg_mem (add_mem (h₆ b) (h₆ b))) _ (h₅ (valuationInteger l))
    rw [map_neg, map_add, explicitBoundsIdentity_8, explicitBoundsIdentity_8, explicitBoundsIdentity_3,
      explicitBoundsIdentity_3, ← two_mul,
      ← two_mul] at a1
    push_cast at a1
    rw [neg_mul, neg_mul, a1, h₄ _ (h₅ _) _ y, h₃ _ (add_mem y (h₅ _)), expEqPow,
      map_zpow₀, map_neg,
      map_one, ← expEqPow,
        expIdentity_9 (s := ((valuationInteger l + (2 : ℤ) • U (valuationInteger l)).1 ⬝ᵥ
        (valuationInteger l + (2 : ℤ) • U (valuationInteger l)).2 :
          ℤ)) (t := ((valuationInteger l).1 ⬝ᵥ (valuationInteger l).2 : ℤ))
        ((valuationInteger l).1 ⬝ᵥ (U (valuationInteger l)).2 + (U (valuationInteger l)).1 ⬝ᵥ
          (valuationInteger l).2 + 2 * ((U (valuationInteger l)).1 ⬝ᵥ (U (valuationInteger l)).2)) (by
      simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, Prod.smul_fst,
        Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      push_cast
      ring)]
    ring
  exact ⟨(σ c₀)⁻¹ * (c * c₁), fun a ha => by
    rw [mul_assoc, ← key a ha, inv_mul_cancel_left₀ ((map_ne_zero σ).2 c0)]⟩

end ExplicitBounds.ThetaFunctions

end
