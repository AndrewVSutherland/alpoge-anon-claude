module
public import P.SzpiroConjecture.ModularParametrization.CorollariesCondition

public section

namespace Corollaries

open WeierstrassCurve Polynomial

section PlaceSumIdentityCondition

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]

private lemma algebraMapEqY_9 {y : K} (hy : y ^ p = y) :
    ∃ y₀ : ZMod p, algebraMap (ZMod p) K y₀ = y := by
  classical
  by_contra hNeInProof
  simp only [not_exists] at hNeInProof
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have rEqZero : (X ^ p - X : K[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero K hp
  have oneLeExpExp : ∀ z : K, z ^ p = z → z ∈ (X ^ p - X : K[X]).roots.toFinset := fun z hz => by
    rw [Multiset.mem_toFinset, mem_roots rEqZero]
    simp [hz]
  have hsub : insert y (Finset.univ.image (algebraMap (ZMod p) K)) ⊆
      (X ^ p - X : K[X]).roots.toFinset := by
    intro z hz
    rw [Finset.mem_insert, Finset.mem_image] at hz
    rcases hz with rfl | ⟨z₀, -, rfl⟩
    · exact oneLeExpExp _ hy
    · exact oneLeExpExp _ (by rw [← map_pow, ZMod.pow_card])
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simpa using hNeInProof),
    Finset.card_image_of_injective _ (algebraMap (ZMod p) K).injective, Finset.card_univ,
    ZMod.card] at hcard
  have h1 := (Multiset.toFinset_card_le (X ^ p - X : K[X]).roots).trans (card_roots' _)
  have h2 : (X ^ p - X : K[X]).natDegree = p := FiniteField.X_pow_card_sub_X_natDegree_eq K hp
  omega

private lemma powIffSub [IsAlgClosed K] (b c : K) :
    ∃ y₁ : K, ∀ y, y ^ 2 + b * y = c ↔ y = y₁ ∨ y = -b - y₁ := by
  obtain ⟨y₁, h⟩ := IsAlgClosed.exists_root (C 1 * X ^ 2 + C b * X + C (-c)) (by
    rw [degree_quadratic one_ne_zero]; decide)
  have h' : y₁ ^ 2 + b * y₁ = c := by
    simp only [IsRoot, eval_add, eval_mul, eval_C, eval_pow, eval_X] at h
    linear_combination h
  refine ⟨y₁, fun y => ⟨fun hy => ?_, ?_⟩⟩
  · have : (y - y₁) * (y - (-b - y₁)) = 0 := by linear_combination hy - h'
    rcases mul_eq_zero.1 this with h | h
    · left; linear_combination h
    · right; linear_combination h
  · rintro (rfl | rfl) <;> linear_combination h'

private lemma heightOneSpectrumEqAsIdeal_2 [IsAlgClosed K] (E : WeierstrassCurve K) (x : K) (P : K → Prop) :
    Finite {y // E.toAffine.Equation x y ∧ P y} := by
  classical
  obtain ⟨y₁, hy⟩ :=
    powIffSub (E.a₁ * x + E.a₃) (x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆)
  refine Set.Finite.to_subtype (s := {y | E.toAffine.Equation x y ∧ P y})
    ((Finset.finite_toSet {y₁, -(E.a₁ * x + E.a₃) - y₁}).subset fun y h => ?_)
  have h2 := (Affine.equation_iff x y).1 h.1
  have := (hy y).1 (by linear_combination h2)
  simpa using this

private lemma cardEqFilter_2 {α : Type} [DecidableEq α] (S : Finset α)
    (P : α → Prop) [DecidablePred P] (h : ∀ a, P a → a ∈ S) :
    Nat.card {a // P a} = (S.filter P).card := by
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun a => by
    simp only [Finset.mem_filter]
    exact ⟨fun ha => ⟨h a ha, ha⟩, And.right⟩)

private lemma cardIdentity_188 [IsAlgClosed K] (W₀ : WeierstrassCurve (ZMod p))
    (φ : K →ₐ[ZMod p] K) (x₀ : ZMod p) :
    Nat.card {y // (W₀.baseChange K).toAffine.Equation (algebraMap (ZMod p) K x₀) y ∧
        φ y = y} +
      Nat.card {y // (W₀.baseChange K).toAffine.Equation (algebraMap (ZMod p) K x₀) y ∧
        φ y = (W₀.baseChange K).toAffine.negY (algebraMap (ZMod p) K x₀) y} = 2 := by
  classical
  set x := algebraMap (ZMod p) K x₀ with hx
  set E := W₀.baseChange K with hE
  set b := E.a₁ * x + E.a₃ with hb
  set c := x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆ with hc
  have heq : ∀ y, E.toAffine.Equation x y ↔ y ^ 2 + b * y = c := fun y => by
    rw [Affine.equation_iff]
    constructor <;> intro h <;> linear_combination h
  have hneg : ∀ y, E.toAffine.negY x y = -b - y := fun y => by
    simp only [Affine.negY, hb]; ring
  have startInProof : φ b = b := by simp [hb, hE, hx, WeierstrassCurve.baseChange]
  have hφc : φ c = c := by simp [hc, hE, hx, WeierstrassCurve.baseChange]
  obtain ⟨y₁, hy⟩ := powIffSub b c
  have hy₁ : y₁ ^ 2 + b * y₁ = c := (hy y₁).2 (Or.inl rfl)
  have hSubIdentity_59 : φ y₁ = y₁ ∨ φ y₁ = -b - y₁ := by
    refine (hy _).1 ?_
    have := congrArg φ hy₁
    simpa [map_add, map_mul, map_pow, startInProof, hφc] using this
  have hSubEqMapSub_2 : φ (-b - y₁) = -b - φ y₁ := by simp [map_sub, map_neg, startInProof]
  have hmem : ∀ y, E.toAffine.Equation x y → y ∈ ({y₁, -b - y₁} : Finset K) :=
      fun y h => by simpa using (hy y).1 ((heq y).1 h)
  rw [cardEqFilter_2 {y₁, -b - y₁} _ fun y h => hmem y h.1,
    cardEqFilter_2 {y₁, -b - y₁} _ fun y h => hmem y h.1]
  simp only [hneg]
  have hf : ∀ y ∈ ({y₁, -b - y₁} : Finset K), E.toAffine.Equation x y := fun y h => by
    rw [heq]
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    exact (hy y).2 h
  rw [Finset.filter_congr (p := fun y => E.toAffine.Equation x y ∧ φ y = y)
      (q := fun y => φ y = y) fun y h => ⟨And.right, fun h' => ⟨hf y h, h'⟩⟩,
    Finset.filter_congr (p := fun y => E.toAffine.Equation x y ∧ φ y = -b - y)
      (q := fun y => φ y = -b - y) fun y h => ⟨And.right, fun h' => ⟨hf y h, h'⟩⟩,
    Finset.card_filter, Finset.card_filter]
  by_cases hNeInProof : y₁ = -b - y₁
  · have h1 : φ y₁ = y₁ := hSubIdentity_59.elim id fun h => h.trans hNeInProof.symm
    rw [← hNeInProof, Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.sum_singleton,
      Finset.sum_singleton]
    simp [h1, hNeInProof.symm]
  · rw [Finset.sum_pair hNeInProof, Finset.sum_pair hNeInProof, hSubEqMapSub_2]
    rcases hSubIdentity_59 with h | h <;> rw [h] <;> simp [hNeInProof, Ne.symm hNeInProof]

private lemma cardEqZMod [IsAlgClosed K] (W₀ : WeierstrassCurve (ZMod p)) (hΔ : W₀.Δ ≠ 0)
    (φ : K →ₐ[ZMod p] K) (hφ : ∀ z, φ z = z ^ p) (G : K → K → K)
    (Q : (W₀.baseChange K).toAffine.Point → Prop) (h0 : Q 0)
    (hs : ∀ x y h, Q (.some x y h) ↔ φ x = x ∧ φ y = G x y) :
    Nat.card {T // Q T} = ∑ x₀ : ZMod p, Nat.card {y // (W₀.baseChange K).toAffine.Equation
      (algebraMap (ZMod p) K x₀) y ∧ φ y = G (algebraMap (ZMod p) K x₀) y} + 1 := by
  have hCastRingHomIdentity : (W₀.baseChange K).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, map_Δ]
    exact (map_ne_zero_iff _ (algebraMap (ZMod p) K).injective).2 hΔ
  have hns : ∀ x y, (W₀.baseChange K).toAffine.Equation x y →
      (W₀.baseChange K).toAffine.Nonsingular x y := fun x y h =>
    ((W₀.baseChange K).toAffine.equation_iff_nonsingular_of_Δ_ne_zero hCastRingHomIdentity).1 h
  have hinj := (algebraMap (ZMod p) K).injective
  let g : Option (Σ x₀ : ZMod p, {y // (W₀.baseChange K).toAffine.Equation
      (algebraMap (ZMod p) K x₀) y ∧ φ y = G (algebraMap (ZMod p) K x₀) y}) → {T // Q T} :=
    fun o => match o with
      | none => ⟨0, h0⟩
      | some ⟨x₀, y, hy⟩ =>
        ⟨.some _ _ (hns _ _ hy.1), (hs _ _ _).2 ⟨φ.commutes x₀, hy.2⟩⟩
  have hg : Function.Bijective g := by
    constructor
    · rintro (_ | ⟨x₀, y, hy⟩) (_ | ⟨x₁, y', hy'⟩) h
      · rfl
      · exact absurd (congrArg Subtype.val h).symm (Affine.Point.some_ne_zero _)
      · exact absurd (congrArg Subtype.val h) (Affine.Point.some_ne_zero _)
      · have h' := congrArg Subtype.val h
        simp only [g, Affine.Point.some.injEq] at h'
        obtain ⟨h1, rfl⟩ := h'
        obtain rfl := hinj h1
        rfl
    · rintro ⟨_ | ⟨x, y, h⟩, hq⟩
      · exact ⟨none, rfl⟩
      · obtain ⟨hx, hy⟩ := (hs _ _ _).1 hq
        obtain ⟨x₀, rfl⟩ := algebraMapEqY_9 ((hφ x).symm.trans hx)
        exact ⟨some ⟨x₀, y, h.1, hy⟩, rfl⟩
  have : ∀ x₀ : ZMod p, Finite {y // (W₀.baseChange K).toAffine.Equation
      (algebraMap (ZMod p) K x₀) y ∧ φ y = G (algebraMap (ZMod p) K x₀) y} := fun x₀ =>
    heightOneSpectrumEqAsIdeal_2 _ _ _
  rw [← Nat.card_eq_of_bijective g hg,
    Nat.card_congr (Equiv.optionEquivSumPUnit _ : _ ≃ _ ⊕ Unit), Nat.card_sum, Nat.card_sigma,
    Nat.card_unique]

private lemma cardIdentity_189 (W₀ : WeierstrassCurve (ZMod p)) (φ : K →ₐ[ZMod p] K)
    (hφ : ∀ z, φ z = z ^ p) (x₀ : ZMod p) :
    Nat.card {y // (W₀.baseChange K).toAffine.Equation (algebraMap (ZMod p) K x₀) y ∧
        φ y = y} = Nat.card {y₀ : ZMod p // W₀.toAffine.Equation x₀ y₀} := by
  have hinj := (algebraMap (ZMod p) K).injective
  symm
  refine Nat.card_eq_of_bijective (fun y₀ => ⟨algebraMap (ZMod p) K y₀.1,
    (W₀.toAffine.map_equation hinj _ _).2 y₀.2, φ.commutes _⟩) ⟨?_, ?_⟩
  · rintro ⟨a, _⟩ ⟨b, _⟩ h
    exact Subtype.ext (hinj (congrArg Subtype.val h))
  · rintro ⟨y, hy, hfix⟩
    obtain ⟨y₀, rfl⟩ := algebraMapEqY_9 ((hφ y).symm.trans hfix)
    exact ⟨⟨y₀, (W₀.toAffine.map_equation hinj _ _).1 hy⟩, rfl⟩

end PlaceSumIdentityCondition

open scoped Classical in
theorem castRingHomZMod_2 : WeierstrassCurvePrimeCondition_9 := by
  intro W p _ hp K _ _ _ φ hφ s
  rw [cardZMod]
  set W₀ := W.map (Int.castRingHom (ZMod p)) with monicInProof_36
  have hΔ : W₀.Δ ≠ 0 := by
    rw [monicInProof_36, map_Δ, eq_intCast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hp
  have hN : (Nat.card {z : ZMod p × ZMod p // W₀.toAffine.Equation z.1 z.2} : ℤ) =
      ∑ x₀ : ZMod p, (Nat.card {y₀ : ZMod p // W₀.toAffine.Equation x₀ y₀} : ℤ) := by
    rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun a b => W₀.toAffine.Equation a b),
      Nat.card_sigma]
    push_cast
    rfl
  rw [hN]
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [cardEqZMod W₀ hΔ φ hφ (fun x y => (W₀.baseChange K).toAffine.negY x y) _
      (by simp [baseChangeToAffine_3]) fun x y h => by
        simp only [baseChangeToAffine_3, Units.val_one, one_zsmul, zero_zsmul, add_zero]
        rw [add_comm, ← eq_neg_iff_add_eq_zero, Affine.Point.map_some,
          Affine.Point.neg_some, Affine.Point.some.injEq]]
    have hSLeUniv : ∀ x₀ : ZMod p, (Nat.card {y // (W₀.baseChange K).toAffine.Equation
        (algebraMap (ZMod p) K x₀) y ∧
          φ y = (W₀.baseChange K).toAffine.negY (algebraMap (ZMod p) K x₀) y} : ℤ) =
        2 - Nat.card {y₀ : ZMod p // W₀.toAffine.Equation x₀ y₀} := fun x₀ => by
      have := cardIdentity_188 W₀ φ x₀
      rw [cardIdentity_189 W₀ φ hφ] at this
      omega
    push_cast
    simp only [hSLeUniv, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card]
    simp
    ring
  · rw [cardEqZMod W₀ hΔ φ hφ (fun _ y => y) _ (by simp [baseChangeToAffine_3])
      fun x y h => by
        simp only [baseChangeToAffine_3, Units.val_neg, Units.val_one, neg_one_zsmul, one_zsmul,
          zero_zsmul, add_zero, neg_add_eq_zero, Affine.Point.map_some, Affine.Point.some.injEq]
        exact ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩]
    simp only [cardIdentity_189 _ φ hφ]
    push_cast
    simp
    ring

end Corollaries
