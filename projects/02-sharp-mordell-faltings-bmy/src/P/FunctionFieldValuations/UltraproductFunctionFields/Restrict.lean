import P.FunctionFieldValuations.UltraproductFunctionFields.Isomorphic2

noncomputable section
namespace Arithmetic.FunctionFieldValuations.SubringMapsCondition
open CategoryTheory AlgebraicGeometry Module IntermediateField KaehlerDifferential
open SmoothCurve SmoothCurve.NodalFamilyLemmas SmoothCurve.FamilyHeightBounds

namespace FunctionFieldLtIffNeTheory

theorem logGt_3 {L : Type} [Field L] {O : ValuationSubring L} {k n₁ n₂ : ℕ} {A α : Fin n₁ → L} {B β : Fin n₂ → L}
    {γ γ' ν : L} (h0 : γ' ≠ 0) (e : O.valuation γ' = O.valuation γ) (hA : ∀ i, A i = γ ^ k * ν * α i)
    (hB : ∀ j, B j = ν * β j) (hα : (∀ i, α i ∈ O) ∧ ∃ i, O.valuation (α i) = 1)
    (hβ : (∀ j, β j ∈ O) ∧ ∃ j, O.valuation (β j) = 1) : FilterLogCondition O k A B γ' := by
  obtain ⟨m, i, hi⟩ := hα
  obtain ⟨m', j, hj⟩ := hβ
  refine ⟨h0, i, j, fun i' => ?_, fun j' => ?_, ?_⟩
  · rw [hA, hA, map_mul _ _ (α i), map_mul _ _ (α i'), hi]
    exact mul_le_mul_right ((O.valuation_le_one_iff _).2 (m i')) _
  · rw [hB, hB, map_mul, map_mul, hj]
    exact mul_le_mul_right ((O.valuation_le_one_iff _).2 (m' j')) _
  · rw [hA, hB, map_mul, map_mul, map_mul, map_pow, hi, hj, e, mul_assoc]

theorem valuationIffCoeff {Y : Scheme.{0}} [IsIntegral Y] {z : Y} {O : ValuationSubring Y.functionField}
    (hO : O.toSubring = localRing z) {f : Y.functionField} : IsUnitAt z f ↔ O.valuation f = 1 := by
  have m : ∀ g, g ∈ localRing z ↔ O.valuation g ≤ 1 := fun g => by rw [← hO, O.valuation_le_one_iff]; rfl
  rw [IsUnitAt, m, m, map_inv₀]
  refine ⟨fun h => h.2.1.antisymm ((inv_le_one₀ ((Valuation.pos_iff _).2 h.1)).1 h.2.2), fun h => ⟨?_, h.le, ?_⟩⟩
  · rintro rfl
    simp at h
  · rw [h, inv_one]

variable {Φ : WeilFamily} {K : Type} [Field K] [CharZero K] (φ : Φ.ModelValuationSubringFieldAdjoinData K) {z : φ.C.X}
  {O : ValuationSubring φ.C.field} {d : Derivation K φ.C.field φ.C.field}

omit [CharZero K] in
theorem restrictImpl (hO : O.toSubring = localRing z) {f : Φ.K} (hf : f ∈ localRing (φ.i z)) :
    ∃ f', Value φ.q f f' ∧ f' ∈ O ∧ (O.valuation f' = 1 ↔ IsUnitAt (φ.i z) f) := by
  obtain ⟨f', h1, h2, h3, -⟩ := (locInProof_2.restrictInProof_6 φ.C.X Φ.X φ.i).2 z f hf
  exact ⟨f', h1, show f' ∈ O.toSubring from hO ▸ h2, (valuationIffCoeff hO).symm.trans h3⟩

omit [CharZero K] in
theorem fieldEqOne (hO : O.toSubring = localRing z) {n : ℕ} {s : Fin n → Φ.K} {u : Φ.K}
    (h : IsFrame (φ.i z) s u) : ∃ α : Fin n → φ.C.field, (∀ i, Value φ.q (u * s i) (α i)) ∧ (∀ i, α i ∈ O) ∧
      ∃ i, O.valuation (α i) = 1 := by
  choose α h1 h2 h3 using fun i => restrictImpl φ hO (h.1 i)
  obtain ⟨i, hi⟩ := h.2
  exact ⟨α, h1, h2, i, (h3 i).2 hi⟩

def LamHmarkedLePowBoundRaiseData (d : Derivation K φ.C.field φ.C.field) (l : φ.C.field) : Prop := l ≠ 0 ∧
  (∀ f e f' e', Φ.SubgroupEquivBoxPminData (Φ.c (comapAlgebraMap φ.q)) f e → Value φ.q f f' → Value φ.q e e' → d f' = e' * l) ∧ ∀ z : φ.C.X, ∃ κ ≠ 0,
    Value φ.q (Φ.c (φ.i z) / Φ.c (comapAlgebraMap φ.q)) κ ∧ (∀ f ∈ localRing z, ∃ e ∈ localRing z, d f = e * (κ * l)) ∧
      ∃ f ∈ localRing z, ∃ e, IsUnitAt z e ∧ d f = e * (κ * l)

theorem genEqAlgebraMap (hd : d ≠ 0) : ∃ l, LamHmarkedLePowBoundRaiseData φ d l := by
  obtain ⟨ϑ, hValuePos_4⟩ := locInProof_2.restrictInProof_141 _ K φ
  have key : ∀ f e : φ.C.field, D K φ.C.field f = e • ϑ → d f = e * d.liftKaehlerDifferential ϑ := fun f e h => by
    rw [← d.liftKaehlerDifferential_comp_D, h, map_smul, smul_eq_mul]
  refine ⟨d.liftKaehlerDifferential ϑ, fun analyticAtInProof => hd ?_, fun f e f' e' h1 h2 h3 => key _ _ (hValuePos_4.2 f e f' e' h1 h2 h3),
    fun z => ?_⟩
  · obtain ⟨-, e, he⟩ := locInProof_2.dimensionInProof_2 K φ.C
    obtain ⟨z, hz⟩ := e.surjective ⟨⊤, fun _ => trivial⟩
    obtain ⟨κ, -, -, h, -⟩ := locInProof_2.restrictInProof_119 _ K φ ϑ hValuePos_4 z
    ext f
    obtain ⟨e', -, h'⟩ := h f (by rw [← (he z).1, hz]; trivial)
    rw [key _ _ h', analyticAtInProof, mul_zero, Derivation.zero_apply]
  · obtain ⟨κ, mvPolynomialInProof, hκ, h, f, hf, e, he, h'⟩ := locInProof_2.restrictInProof_119 _ K φ ϑ hValuePos_4 z
    refine ⟨κ, mvPolynomialInProof, hκ, fun g hg => ?_, f, hf, e, he, by rw [key _ _ h', mul_assoc]⟩
    obtain ⟨e', m, h''⟩ := h g hg
    exact ⟨e', m, by rw [key _ _ h'', mul_assoc]⟩

omit [CharZero K] in
theorem existsMvPolynomialAeval (h : φ.i z ∉ Set.range Φ.z) : comapAlgebraMap φ.q ∉ Set.range Φ.z := fun m => by
  rw [(locInProof_2.restrictInProof_6 φ.C.X Φ.X φ.i).1] at m
  exact h (((genericPoint_specializes z).map φ.i.continuous).mem_closed Φ.z.isClosedEmbedding.isClosed_range m)

omit [CharZero K] in
theorem algebraMapIdentity (x : φ.C.Point) : φ.q ≫ Φ.π = spec (algebraMap K φ.C.field) ≫ (x.1 ≫ φ.i) ≫ Φ.π := by
  rw [Category.assoc, Category.assoc, φ.isPullback.w, ← Category.assoc, ← Category.assoc x.1, x.2, Category.id_comp,
    (locInProof_2.restrictInProof_5 K φ.C).1]

omit [CharZero K] in
theorem mvPolynomialGtBit {l f₀ : φ.C.field} (hl : LamHmarkedLePowBoundRaiseData φ d l) (h₀ : Value φ.q (Φ.f (comapAlgebraMap φ.q)) f₀) (n₀ : f₀ ≠ 0)
    {u₀ u f g s r : Φ.K} {α β f' a b : φ.C.field} (hα : Value φ.q (u₀ * s) α)
    (hβ : Value φ.q (u₀ * Φ.valuationBound_8 (comapAlgebraMap φ.q) ^ Φ.k * r) β) (hg : D (Base Φ.π) Φ.K f = g • Φ.θ) (hf : Value φ.q f f')
    (ha : Value φ.q (u * s) a) (hb : Value φ.q (u * g ^ Φ.k * r) b) : (l / f₀) ^ Φ.k * α * b = d f' ^ Φ.k * a * β := by
  obtain ⟨e, m, he⟩ := (locInProof_2.restrictInProof_4 _ (comapAlgebraMap φ.q)).2.2.2 f (zModIff hf)
  obtain ⟨e', heImpl⟩ := ex m
  obtain rfl : g = e * Φ.c (comapAlgebraMap φ.q) := smul_left_injective Φ.K Φ.ne (hg.symm.trans he)
  have n := ((evalIff_8 h₀).1 n₀).1
  have key := isomorphicImpl (mul hα hb) (mul (pow (mul heImpl h₀) Φ.k) (mul ha hβ)) (by
    simp only [PointedFamily.valuationBound_8, mul_pow, div_pow]
    field_simp)
  rw [hl.2.1 f e f' e' he hf heImpl, mul_assoc, key]
  simp only [mul_pow, div_pow]
  field_simp

omit [CharZero K] in
theorem size (hO : O.toSubring = localRing z) {l f₀ κ a γ : φ.C.field} (h₀ : Value φ.q (Φ.f (comapAlgebraMap φ.q)) f₀)
    (n₀ : f₀ ≠ 0) (hκ : Value φ.q (Φ.c (φ.i z) / Φ.c (comapAlgebraMap φ.q)) κ) (mvPolynomialInProof : κ ≠ 0) (ha : Value φ.q (Φ.f (φ.i z)) a)
    (a0 : a ≠ 0) {u₀ : Φ.K} {α₀ : Fin Φ.ν → φ.C.field} {β₀ : Fin Φ.ν' → φ.C.field}
    (hα₀ : ∀ i, Value φ.q (u₀ * Φ.s i) (α₀ i)) {i₀ : Fin Φ.ν} (hi₀ : α₀ i₀ ≠ 0)
    (hβ₀ : ∀ j, Value φ.q (u₀ * Φ.valuationBound_8 (comapAlgebraMap φ.q) ^ Φ.k * Φ.r j) (β₀ j)) (g0Impl : γ ≠ 0)
    (hγ : O.valuation γ = O.valuation (κ * l / a)) : FilterLogCondition O Φ.k (fun i => (l / f₀) ^ Φ.k * α₀ i) β₀ γ := by
  obtain ⟨u, hs, hr⟩ := Φ.presentation (φ.i z)
  obtain ⟨α, hα, mα⟩ := fieldEqOne φ hO hs
  obtain ⟨β, hβ, depInProof_7⟩ := fieldEqOne φ hO hr
  have e₁ : ∀ i, α i * α₀ i₀ = α i₀ * α₀ i := fun i => isomorphicImpl (mul (hα i) (hα₀ i₀)) (mul (hα i₀) (hα₀ i)) (by ring)
  have n₁ := ((evalIff_8 h₀).1 n₀).1
  have n₂ := ((evalIff_8 ha).1 a0).1
  have n₃ := (locInProof_2.restrictInProof_4 Φ.toNodalFamily (comapAlgebraMap φ.q)).1
  have e₂ : ∀ j, β j * α₀ i₀ * a ^ Φ.k = α i₀ * β₀ j * (κ * f₀) ^ Φ.k := fun j =>
    isomorphicImpl (mul (mul (hβ j) (hα₀ i₀)) (pow ha _)) (mul (mul (hα i₀) (hβ₀ j)) (pow (mul hκ h₀) _)) (by
      simp only [PointedFamily.valuationBound_8, mul_pow, div_pow]
      field_simp)
  have n₄ : α i₀ ≠ 0 := fun e => by
    obtain ⟨i, hi⟩ := mα.2
    have := e₁ i
    rw [e, zero_mul, mul_eq_zero, or_iff_left hi₀] at this
    simp [this] at hi
  refine logGt_3 (ν := α₀ i₀ * a ^ Φ.k / (α i₀ * (κ * f₀) ^ Φ.k)) g0Impl hγ (fun i => ?_) (fun j => ?_) mα depInProof_7
  · rw [eq_div_of_mul_eq hi₀ (e₁ i)]
    simp only [mul_pow, div_pow]
    field_simp
  · rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero n₄ (pow_ne_zero _ (mul_ne_zero mvPolynomialInProof n₀)))]
    linear_combination (e₂ j).symm

theorem kerEqIdeal (Φ : WeilFamily) (y : Φ.X) : ∃ g : Φ.K, IsUnitAt y (g / Φ.f y) ∧
    (IsUnitAt y g ∨ ∃ e e', Φ.SubgroupEquivBoxPminData (Φ.c y) g (e * e') ∧ IsUnitAt y e ∧ IsUnitAt y e') := by
  have E := filterUpwardsMemNhds locInProof_2
  obtain ⟨ν, U, P, a, hU, h⟩ := opensIsAffineOpen locInProof_2 E (memPresheaf locInProof_2 (algebraMapAlgebraicClosureMap locInProof_2) E)
    Φ.toPointedFamily
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 (show y ∈ ⨆ j, U j from hU ▸ trivial)
  obtain ⟨-, le, h1, h2⟩ := h j
  refine ⟨_, h1 y hj, h2.imp (fun h => h y hj) fun h => ⟨_, _, ?_, h y hj, (P j).unit y (le hj)⟩⟩
  have := (P j).slope (a j)
  rw [NodalFamily.SubgroupEquivBoxPminData] at this ⊢
  rw [this, mul_assoc, div_mul_cancel₀ _ (locInProof_2.restrictInProof_4 Φ.toNodalFamily y).1]

end FunctionFieldLtIffNeTheory
open FunctionFieldLtIffNeTheory

theorem locGen (_h : ValuationData_6) : CharZeroPointCondition_10 := by
  intro Φ K _ _ φ x d hd hx
  obtain ⟨l, hl⟩ := genEqAlgebraMap φ hd
  obtain ⟨co, -, E⟩ := filterUpwardsMemNhds locInProof_2 Φ.toPointedFamily
  have gen := (locInProof_2.restrictInProof_6 φ.C.X Φ.X φ.i).1
  obtain ⟨f₀, h₀⟩ := ex (q := φ.q) (E _).1
  have n₀ := (evalIff_8 h₀).2 ((E _).2.2 (existsMvPolynomialAeval φ hx))
  obtain ⟨u₀, hs, hr⟩ := Φ.presentation (comapAlgebraMap φ.q)
  obtain ⟨α₀, hα₀, i₀, hi₀⟩ := fieldIdentity hs
  obtain ⟨β₀, hβ₀, j₀, hMulLeAdd⟩ := fieldIdentity hr
  refine ⟨⟨φ.q, x.1 ≫ φ.i, fun i => (l / f₀) ^ Φ.k * α₀ i, β₀, algebraMapIdentity φ x, gen ▸ (locInProof_2.restrictInProof_33 _ K φ).1 _, existsMvPolynomialAeval φ hx,
    Function.ne_iff.2 ⟨i₀, mul_ne_zero (pow_ne_zero _ (div_ne_zero hl.1 n₀)) hi₀⟩, Function.ne_iff.2 ⟨j₀, hMulLeAdd⟩,
    fun u f g f' a b i j => mvPolynomialGtBit φ hl h₀ n₀ (hα₀ i) (hβ₀ j)⟩, rfl, fun z O hO => ?_⟩
  have spanInProof_21 : ∀ f, f ∈ localRing z ↔ f ∈ O := fun f => by rw [← hO]; rfl
  obtain ⟨κ, mvPolynomialInProof, hκ, h₁, f, hf, e, he, h₂⟩ := hl.2.2 z
  obtain ⟨a, ha, measureInProof_2, arithmeticActionDistBound⟩ := restrictImpl φ hO (E (φ.i z)).1
  have sp : comapAlgebraMap φ.q ⤳ φ.i z := gen ▸ (genericPoint_specializes z).map φ.i.continuous
  have isUnitComap : IsUnitAt (comapAlgebraMap φ.q) (Φ.f (φ.i z) / Φ.f (comapAlgebraMap φ.q)) := ((co (φ.i z)).filter_mono sp).self_of_nhds
  have a0 : a ≠ 0 := left_ne_zero_of_mul ((evalIff_8 (mul ha (fderivIdentity h₀ n₀))).2 (div_eq_mul_inv (G := Φ.K) _ _ ▸ isUnitComap))
  obtain ⟨g, hg, hg'⟩ := kerEqIdeal Φ (φ.i z)
  obtain ⟨w, hw, toSubmoduleInProof_3, torZMod⟩ := restrictImpl φ hO hg.2.1
  have w1Impl := torZMod.2 hg
  have finsuppStrictBound : w ≠ 0 := fun e => by simp [e] at w1Impl
  have eg : g / Φ.f (φ.i z) * Φ.f (φ.i z) = g := div_mul_cancel₀ _ ((evalIff_8 ha).1 a0).1
  have matrixVandermondeEq : Value φ.q g (w * a) := eg ▸ mul hw ha
  have expInProof_15 : O.valuation (w * a) = O.valuation a := by rw [map_mul, w1Impl, one_mul]
  refine ⟨κ * l, w * a, mul_mem toSubmoduleInProof_3 measureInProof_2, size φ hO h₀ n₀ hκ mvPolynomialInProof ha a0 hα₀ hi₀ hβ₀
    (div_ne_zero (mul_ne_zero mvPolynomialInProof hl.1) (mul_ne_zero finsuppStrictBound a0)) (by rw [map_div₀, map_div₀, expInProof_15]), fun f hf => ?_,
    ⟨f, (spanInProof_21 f).1 hf, by rw [h₂, map_mul, (valuationIffCoeff hO).1 he, one_mul]⟩, fun lt => ?_, ?_⟩
  · obtain ⟨e, m, h⟩ := h₁ f ((spanInProof_21 f).2 hf)
    rw [h, map_mul]
    exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 ((spanInProof_21 e).1 m))
  · rcases hg' with u | ⟨e₁, e₂, s, u₁, lamSubmodule⟩
    · obtain ⟨g', v, -, inlInrSubmodule⟩ := restrictImpl φ hO u.2.1
      exact absurd (isomorphicImpl matrixVandermondeEq v rfl ▸ inlInrSubmodule.2 u) lt.ne
    · obtain ⟨ε₁, v₁, -, x₁⟩ := restrictImpl φ hO u₁.2.1
      obtain ⟨ε₂, v₂, -, x₂⟩ := restrictImpl φ hO lamSubmodule.2.1
      rw [hl.2.1 g _ _ _ ?_ matrixVandermondeEq (mul (mul v₁ v₂) hκ), mul_assoc, map_mul, map_mul, x₁.2 u₁, x₂.2 lamSubmodule, one_mul, one_mul]
      rw [NodalFamily.SubgroupEquivBoxPminData] at s ⊢
      rw [s, mul_assoc (e₁ * e₂), div_mul_cancel₀ _ (locInProof_2.restrictInProof_4 Φ.toNodalFamily _).1]
  · rw [expInProof_15, ((O.valuation_le_one_iff _).2 measureInProof_2).lt_iff_ne, Ne, arithmeticActionDistBound, (E _).2, not_not]

end Arithmetic.FunctionFieldValuations.SubringMapsCondition
