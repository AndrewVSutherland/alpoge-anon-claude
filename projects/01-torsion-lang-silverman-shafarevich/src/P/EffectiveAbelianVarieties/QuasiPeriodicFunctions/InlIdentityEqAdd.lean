import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SymIsRat

namespace ThetaCharacteristics.K

open Complex Matrix Topology

theorem addEqMul_45 {E A : Type} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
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

theorem denseDistinct_4 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E → ℂ} (hf : Differentiable ℂ f) (hn : f ≠ 0) : Dense {z | f z ≠ 0} := by
  have ha : AnalyticOnNhd ℂ f Set.univ :=
    analyticOnNhdInProof isOpen_univ hf.differentiableOn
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

theorem addEqMul_35 (s t : ℂ) : ex (s + t) = ex s * ex t := by
  simp only [ex, mul_add, Complex.exp_add]

theorem valueNeZero_243 (s : ℂ) : ex s ≠ 0 := Complex.exp_ne_zero _

theorem oneIdentity_130 : ex 0 = 1 := by simp [ex]

omit [DecidableEq n] in
theorem symIdentity_35 (a b c : V n) : sym (a + b) c = sym a c + sym b c := by
  simp only [sym, Prod.fst_add, Prod.snd_add, add_dotProduct]; ring

omit [DecidableEq n] in
theorem symIdentity_38 (a b c : V n) : sym a (b + c) = sym a b + sym a c := by
  simp only [sym, Prod.fst_add, Prod.snd_add, dotProduct_add]; ring

omit [DecidableEq n] in
theorem symIdentity_61 (r : ℝ) (a b : V n) : sym (r • a) b = r * sym a b := by
  simp only [sym, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem symIdentity_64 (r : ℝ) (a b : V n) : sym a (r • b) = r * sym a b := by
  simp only [sym, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem symIdentity_42 (a b : V n) : sym a b = - sym b a := by
  simp only [sym]; rw [dotProduct_comm a.1, dotProduct_comm a.2]; ring

omit [DecidableEq n] in
theorem symEqZero (a : V n) : sym a 0 = 0 := by simp [sym]

theorem powEqOne_19 (k : ℤ) : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
  rw [← mul_zpow]; simp

theorem addEqSym_2 (h : subringMvPolynomial Ω) (l : (n → ℤ) × (n → ℤ)) (y : V n) :
    intermediateFieldInProof Ω (y + weierstrassPIdentity l) = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * ex (-(sym (weierstrassPIdentity l) y : ℝ)) * intermediateFieldInProof Ω y := by
  have := congrFun (h.intermediateFieldIdentity_2 l) y
  simp only [algebraicIndependentEqZero, Pi.smul_apply, smul_eq_mul, ofReal_one, one_mul] at this
  rw [mul_right_comm, ← this, mul_right_comm, ← addEqMul_35]
  simp [oneIdentity_130]

theorem addGt_49 (h : subringMvPolynomial Ω) {a b c d : V n} (hs : a + b + c + d = 0) :
    OpensDifferentiableAtToMulData Ω 1 fun x => intermediateFieldInProof Ω ((1 / 2 : ℝ) • x + a) * intermediateFieldInProof Ω ((1 / 2 : ℝ) • x + b) *
      intermediateFieldInProof Ω ((1 / 2 : ℝ) • x + c) * intermediateFieldInProof Ω ((1 / 2 : ℝ) • x + d) := by
  obtain ⟨P, hP⟩ := h.algebraMapEqAeval
  have := OpensDifferentiableAtToMulData.inlMemInr (k := 1) h (α := Fin 4) (W := fun _ => Ω) (fun _ => h) (l := fun _ => 1)
    (G := fun i => algebraicIndependentEqZero 1 (![a, b, c, d] i) (intermediateFieldInProof Ω)) (fun i => h.differentiableAtGtTop.algebraicIndependentEqZero h _)
    (fun _ => (1 / 2 : ℝ) • LinearMap.id) (fun _ => (1 / 2 : ℂ) • (1 : Matrix n n ℂ))
    (fun _ x => by
      rw [← hP, Matrix.smul_mulVec, Matrix.one_mulVec]
      simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul]
      funext i
      simp)
    (fun x y => by
      simp only [LinearMap.smul_apply, LinearMap.id_apply, symIdentity_61,
        symIdentity_64, Fin.sum_univ_four]
      ring)
  convert this using 2 with x
  simp only [Fin.prod_univ_four, algebraicIndependentEqZero, LinearMap.smul_apply, LinearMap.id_apply, ofReal_one, one_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  set y := (1 / 2 : ℝ) • x
  have e : ex (sym a y) * ex (sym b y) * ex (sym c y) * ex (sym d y) = 1 := by
    rw [← addEqMul_35, ← addEqMul_35, ← addEqMul_35, ← ofReal_add, ← ofReal_add, ← ofReal_add,
      ← symIdentity_35, ← symIdentity_35, ← symIdentity_35, hs, symIdentity_42,
      symEqZero]
    simp [oneIdentity_130]
  linear_combination (-(intermediateFieldInProof Ω (y + a) * intermediateFieldInProof Ω (y + b) * intermediateFieldInProof Ω (y + c) * intermediateFieldInProof Ω (y + d))) * e

theorem inlIdentityEqAdd (h : subringMvPolynomial Ω) (hm : Even m) (h0 : m ≠ 0) {a b c d : V n} (hs : a + b + c + d = 0) :
    ∃ e : toLexInProof n m → ℂ, ∀ x : V n, ∑ i, e i * inlIdentity m Ω x i =
      intermediateFieldInProof Ω ((m / 2 : ℝ) • x + a) * intermediateFieldInProof Ω ((m / 2 : ℝ) • x + b) *
      intermediateFieldInProof Ω ((m / 2 : ℝ) • x + c) * intermediateFieldInProof Ω ((m / 2 : ℝ) • x + d) := by
  obtain ⟨e, he⟩ := h.isUnitGtElim hm h0 (addGt_49 h hs) (fun l => by
    obtain ⟨k, rfl⟩ := hm
    funext x
    have e1 : (1 / 2 : ℝ) • (x + ((k + k : ℕ) : ℝ) • weierstrassPIdentity l) =
        (1 / 2 : ℝ) • x + weierstrassPIdentity ((k : ℤ) • l) := by
      ext i <;> simp [weierstrassPIdentity] <;> ring
    have e2 : ((k + k : ℕ) : ℝ) • weierstrassPIdentity l = (2 : ℝ) • weierstrassPIdentity ((k : ℤ) • l) := by
      ext i <;> simp [weierstrassPIdentity] <;> ring
    simp only [algebraicIndependentEqZero, e1]
    rw [e2]
    generalize (k : ℤ) • l = l'
    have e3Impl : x = (2 : ℝ) • (1 / 2 : ℝ) • x := by rw [smul_smul]; simp
    generalize (1 / 2 : ℝ) • x = y at e3Impl
    subst e3Impl
    simp only [add_right_comm y (weierstrassPIdentity l'), addEqSym_2 h]
    have s := powEqOne_19 (l'.1 ⬝ᵥ l'.2)
    generalize (-1 : ℂ) ^ (l'.1 ⬝ᵥ l'.2) = ε at s
    have e : ex ((1 : ℝ) * sym ((2 : ℝ) • weierstrassPIdentity l') ((2 : ℝ) • y)) * ex (-(sym (weierstrassPIdentity l') (y + a) : ℝ)) *
        ex (-(sym (weierstrassPIdentity l') (y + b) : ℝ)) * ex (-(sym (weierstrassPIdentity l') (y + c) : ℝ)) *
        ex (-(sym (weierstrassPIdentity l') (y + d) : ℝ)) = 1 := by
      have z : sym (weierstrassPIdentity l') a + sym (weierstrassPIdentity l') b + sym (weierstrassPIdentity l') c + sym (weierstrassPIdentity l') d = 0 := by
        rw [← symIdentity_38, ← symIdentity_38, ← symIdentity_38, hs, symEqZero]
      have z' := congrArg (fun r : ℝ => (r : ℂ)) z
      rw [← addEqMul_35, ← addEqMul_35, ← addEqMul_35, ← addEqMul_35, ← oneIdentity_130]
      congr 1
      simp only [symIdentity_38, symIdentity_61, symIdentity_64]
      push_cast at z' ⊢
      linear_combination -z'
    have s2 : ε * ε * ε * ε = 1 := by rw [s, one_mul, s]
    linear_combination (intermediateFieldInProof Ω (y + a) * intermediateFieldInProof Ω (y + b) * intermediateFieldInProof Ω (y + c) * intermediateFieldInProof Ω (y + d)) *
      (ε * ε * ε * ε * e + s2))
  refine ⟨e, fun x => ?_⟩
  have := congrFun he ((m : ℝ) • x)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, smul_smul] at this
  rw [show (m / 2 : ℝ) = 1 / 2 * m by ring, this]
  rfl

end ThetaCharacteristics.K
