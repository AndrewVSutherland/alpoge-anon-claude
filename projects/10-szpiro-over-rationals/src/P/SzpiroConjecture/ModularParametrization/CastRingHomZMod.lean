module
public import P.SzpiroConjecture.ModularParametrization.CorollariesCondition

public section

namespace Corollaries

open AbcStatement WeierstrassCurve Polynomial
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
  {E : WeierstrassCurve (ZMod p)}

section Degrees

variable {k L : Type} [Field k] [Field L] [Algebra k L] {V : WeierstrassCurve k}

private lemma xRepDistinct_3 (Q : (V.baseChange L).toAffine.Point) :
    Q.xRep 0 ≠ 0 ∨ Q.xRep 1 ≠ 0 := by
  by_contra hc
  simp only [not_or, not_not] at hc
  exact Q.xRep_ne_zero (funext fun i => by fin_cases i <;> simp [hc.1, hc.2])

private lemma maxIdentity_287 (hDS : PolynomialTranscendentalCondition) {ξ : L} (hξ : Transcendental k ξ)
    {Q : (V.baseChange L).toAffine.Point} {N D N' D' : Polynomial k}
    (h : IsCoprimeXRepCondition ξ Q N D) (h' : IsCoprimeXRepCondition ξ Q N' D') :
    max N.natDegree D.natDegree = max N'.natDegree D'.natDegree := by
  have := hDS k L ξ ξ (Q.xRep 0) (Q.xRep 1) Polynomial.X 1 N' D' N D hξ isCoprime_one_right
    h'.1 h.1 (xRepDistinct_3 Q) (by simp) h'.2 h.2
  simpa using this

private lemma baseChangeToAffine_9 (ξ : L) : IsCoprimeXRepCondition ξ (0 : (V.baseChange L).toAffine.Point) 1 0 :=
  ⟨isCoprime_one_left, by simp⟩

private lemma qEqAffine {Q : (V.baseChange L).toAffine.Point} (hQ : Q ≠ 0) :
    ∃ x y h, Q = Affine.Point.some x y h := by
  cases Q with
  | zero => exact absurd rfl hQ
  | some x y h => exact ⟨x, y, h, rfl⟩

private lemma qEqAffine_2 (hDS : PolynomialTranscendentalCondition) {ξ : L} (hξ : Transcendental k ξ)
    {Q : (V.baseChange L).toAffine.Point} {N D : Polynomial k} (h : IsCoprimeXRepCondition ξ Q N D)
    (hpos : 0 < max N.natDegree D.natDegree) :
    ∃ η y hh, Q = Affine.Point.some η y hh ∧ Transcendental k η := by
  by_cases hQ : Q = 0
  · subst hQ
    have := maxIdentity_287 hDS hξ h (baseChangeToAffine_9 ξ)
    simp at this
    omega
  obtain ⟨η, y, hh, rfl⟩ := qEqAffine hQ
  refine ⟨η, y, hh, rfl, ?_⟩
  rintro ⟨m, hm0, hm⟩
  have h2 : η * Polynomial.aeval ξ D = Polynomial.aeval ξ N := by simpa using h.2
  have := hDS k L ξ η 0 1 N D m 1 0 1 hξ h.1 isCoprime_one_right isCoprime_one_right
    (Or.inr one_ne_zero) h2 (by simp [hm]) (by simp)
  have hz : m.natDegree * max N.natDegree D.natDegree = 0 := by simpa [eq_comm] using this
  have hm' : m.natDegree = 0 := by
    rcases Nat.mul_eq_zero.mp hz with h | h
    · exact h
    · omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero hm'] at hm hm0
  simp at hm hm0
  exact hm0 hm

end Degrees

private lemma isAlgebraicZMod_2 {x y : K} (h : (E.baseChange K).toAffine.Nonsingular x y)
    (hx : IsAlgebraic (ZMod p) x) : IsAlgebraic (ZMod p) y := by
  set L := algebraicClosure (ZMod p) K
  have hxL : x ∈ L := mem_algebraicClosure_iff.mpr hx
  have hm : ∀ a : ZMod p, algebraMap (ZMod p) K a ∈ L := fun a => L.algebraMap_mem a
  let b : L := ⟨algebraMap (ZMod p) K E.a₁ * x + algebraMap (ZMod p) K E.a₃,
    add_mem (mul_mem (hm _) hxL) (hm _)⟩
  let c : L := ⟨x ^ 3 + algebraMap (ZMod p) K E.a₂ * x ^ 2 + algebraMap (ZMod p) K E.a₄ * x +
    algebraMap (ZMod p) K E.a₆, add_mem (add_mem (add_mem (pow_mem hxL 3)
      (mul_mem (hm _) (pow_mem hxL 2))) (mul_mem (hm _) hxL)) (hm _)⟩
  have hq : (X ^ 2 + C b * X - C c : L[X]).Monic := by monicity!
  have hint : IsIntegral L y := by
    refine ⟨_, hq, ?_⟩
    have he := (Affine.equation_iff _ _).mp h.1
    simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆] at he
    simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_C, eval₂_X, b, c]
    change y ^ 2 + (algebraMap (ZMod p) K E.a₁ * x + algebraMap (ZMod p) K E.a₃) * y -
      (x ^ 3 + algebraMap (ZMod p) K E.a₂ * x ^ 2 + algebraMap (ZMod p) K E.a₄ * x +
        algebraMap (ZMod p) K E.a₆) = 0
    linear_combination he
  have : IsIntegral (ZMod p) y := isIntegral_trans y hint
  exact this.isAlgebraic

private lemma affineMembership {x y : K} (h : (E.baseChange K).toAffine.Nonsingular x y)
    (hx : IsAlgebraic (ZMod p) x) :
    Affine.Point.some x y h ∈ (Affine.Point.map (W' := E)
      (algebraicClosure (ZMod p) K).val).range := by
  set L := algebraicClosure (ZMod p) K
  have hxL : x ∈ L := mem_algebraicClosure_iff.mpr hx
  have hyL : y ∈ L := mem_algebraicClosure_iff.mpr (isAlgebraicZMod_2 h hx)
  have h' : (E.baseChange L).toAffine.Nonsingular ⟨x, hxL⟩ ⟨y, hyL⟩ :=
    (Affine.baseChange_nonsingular E L.val.injective _ _).mp h
  exact ⟨Affine.Point.some _ _ h', by rw [Affine.Point.map_some]; rfl⟩

private lemma algebraicClosureZMod_5 {x y : K} (h : (E.baseChange K).toAffine.Nonsingular x y)
    (hm : Affine.Point.some x y h ∈ (Affine.Point.map (W' := E)
      (algebraicClosure (ZMod p) K).val).range) : IsAlgebraic (ZMod p) x := by
  obtain ⟨Q, hQ⟩ := hm
  cases Q with
  | zero => exact absurd hQ (fun h' => by cases h')
  | some x' y' h' =>
    rw [Affine.Point.map_some, Affine.Point.some.injEq] at hQ
    rw [← hQ.1]
    exact mem_algebraicClosure_iff.mp x'.2

private lemma isAlgebraicZMod (φ : K →ₐ[ZMod p] K) (hφ : ∀ z, φ z = z ^ p)
    (s : ℤˣ)
    {x y : K} (h : (E.baseChange K).toAffine.Nonsingular x y)
    (hT : baseChangeToAffine_3 E φ s 1 0 (.some x y h) = 0) : IsAlgebraic (ZMod p) x := by
  have hF : Affine.Point.map (W' := E) φ (.some x y h) =
      -((s : ℤ) • Affine.Point.some x y h) := by
    simp only [baseChangeToAffine_3, one_smul, zero_smul, add_zero] at hT
    exact eq_neg_of_add_eq_zero_right hT
  have hx : x ^ p = x := by
    have := congrFun (congrArg Affine.Point.xRep hF) 0
    rw [Affine.Point.map_some, Affine.Point.xRep_some, hφ, Affine.Point.xRep_neg] at this
    rcases Int.units_eq_one_or s with rfl | rfl
    · simpa using this
    · simpa using this
  refine ⟨X ^ p - X, FiniteField.X_pow_card_sub_X_ne_zero _ (Fact.out : p.Prime).one_lt, ?_⟩
  simp [hx]

private lemma addIdentity_7 (φ : K →ₐ[ZMod p] K) (i j l : ℤ)
    (Q R : (E.baseChange K).toAffine.Point) :
    baseChangeToAffine_3 E φ i j l (Q + R) =
      baseChangeToAffine_3 E φ i j l Q + baseChangeToAffine_3 E φ i j l R := by
  simp only [baseChangeToAffine_3, map_add, smul_add]
  abel

private lemma mapNegSmulNegEq_2 (φ : K →ₐ[ZMod p] K) (i j l : ℤ)
    (Q : (E.baseChange K).toAffine.Point) :
    baseChangeToAffine_3 E φ i j l (-Q) = -baseChangeToAffine_3 E φ i j l Q := by
  simp only [baseChangeToAffine_3, map_neg, smul_neg]
  abel

private lemma spanIdentity_52 (φ : K →ₐ[ZMod p] K) (s : ℤ) (Q : (E.baseChange K).toAffine.Point) :
    baseChangeToAffine_3 E φ (2 * s) 2 0 Q =
      baseChangeToAffine_3 E φ s 1 0 Q + baseChangeToAffine_3 E φ s 1 0 Q := by
  simp only [baseChangeToAffine_3, zero_smul, add_zero, one_smul, two_mul, add_smul, two_zsmul]
  abel

private theorem cardLeMax [IsAlgClosed K] (φ : K →ₐ[ZMod p] K) (hφ : ∀ z, φ z = z ^ p)
    (s : ℤˣ)
    (N D : Polynomial (ZMod p)) (transcendentalZMod : ∀ x y h, Transcendental (ZMod p) x →
      IsCoprimeXRepCondition x (baseChangeToAffine_3 E φ s 1 0 (.some x y h)) N D)
    {x y : K} (h : (E.baseChange K).toAffine.Nonsingular x y) (hx : Transcendental (ZMod p) x)
    (hr : Transcendental (ZMod p) ((baseChangeToAffine_3 E φ s 1 0 (.some x y h)).xRep 0))
    (hNeInProof : baseChangeToAffine_3 E φ s 1 0 (.some x y h) ≠ 0)
    (h2 : baseChangeToAffine_3 E φ (2 * s) 2 0 (.some x y h) ≠ 0) :
    Nat.card {T // baseChangeToAffine_3 E φ s 1 0 T = 0} ≤ max N.natDegree D.natDegree := by
  have hcop : IsCoprime N D := (transcendentalZMod x y h hx).1
  obtain ⟨r, r', hr', hAlgebraMapEqPolynomial⟩ := qEqAffine hNeInProof
  have hrtImpl : Transcendental (ZMod p) r := by simpa [hAlgebraMapEqPolynomial] using hr
  have key : ∀ T : {T // baseChangeToAffine_3 E φ s 1 0 T = 0}, ∃ ξ η hh,
      Affine.Point.some x y h + T.1 = Affine.Point.some ξ η hh ∧
        Transcendental (ZMod p) ξ := by
    intro T
    have hne0 : Affine.Point.some x y h + T.1 ≠ 0 := by
      intro h0
      apply hNeInProof
      have hT : T.1 = -Affine.Point.some x y h := eq_neg_of_add_eq_zero_right h0
      have h1 := T.2
      rw [hT, mapNegSmulNegEq_2] at h1
      exact neg_eq_zero.mp h1
    obtain ⟨ξ, η, hh, hq⟩ := qEqAffine hne0
    refine ⟨ξ, η, hh, hq, fun halg => hx ?_⟩
    have hS1 : Affine.Point.some x y h + T.1 ∈ (Affine.Point.map (W' := E)
        (algebraicClosure (ZMod p) K).val).range := by
      rw [hq]; exact affineMembership hh halg
    have hS2 : T.1 ∈ (Affine.Point.map (W' := E) (algebraicClosure (ZMod p) K).val).range := by
      obtain ⟨T', hT'⟩ := T
      cases T' with
      | zero => exact zero_mem _
      | some u v hvImpl => exact affineMembership hvImpl (isAlgebraicZMod φ hφ s hvImpl hT')
    have hS := sub_mem hS1 hS2
    rw [add_sub_cancel_right] at hS
    exact algebraicClosureZMod_5 h hS
  choose ξ η hh hPdimT hξ using key
  set f : K[X] := N.map (algebraMap (ZMod p) K) - C r * D.map (algebraMap (ZMod p) K) with hfdefImpl
  have oneLeExpExp : ∀ T, f.eval (ξ T) = 0 := by
    intro T
    have h1 := (transcendentalZMod _ _ (hh T) (hξ T)).2
    rw [← hPdimT T, addIdentity_7, T.2, add_zero, hAlgebraMapEqPolynomial, Affine.Point.xRep_some] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at h1
    simp only [hfdefImpl, eval_sub, eval_mul, eval_C, eval_map_algebraMap]
    rw [← h1, sub_self]
  have rEqZero : f ≠ 0 := by
    intro hf
    have hMatrixBound_9 : N.map (algebraMap (ZMod p) K) = C r * D.map (algebraMap (ZMod p) K) :=
      sub_eq_zero.mp hf
    by_cases hD : D = 0
    · have hu : IsUnit N := isCoprime_zero_right.mp (hD ▸ hcop)
      rw [hD, Polynomial.map_zero, mul_zero] at hMatrixBound_9
      exact hu.ne_zero ((Polynomial.map_eq_zero_iff (algebraMap (ZMod p) K).injective).mp hMatrixBound_9)
    · have hc := congrArg (fun q => q.coeff D.natDegree) hMatrixBound_9
      simp only [coeff_map, coeff_C_mul] at hc
      have hlc : D.coeff D.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hD
      apply hrtImpl
      have hr2Impl : r = algebraMap (ZMod p) K (N.coeff D.natDegree / D.coeff D.natDegree) := by
        rw [map_div₀, hc, mul_div_assoc, div_self ((_root_.map_ne_zero _).mpr hlc), mul_one]
      rw [hr2Impl]
      exact isAlgebraic_algebraMap _
  have hinj : Function.Injective ξ := by
    intro T T' hT
    have hx2 : (Affine.Point.some x y h + T.1).xRep = (Affine.Point.some x y h + T'.1).xRep := by
      rw [hPdimT, hPdimT, Affine.Point.xRep_some, Affine.Point.xRep_some, hT]
    rcases Affine.Point.xRep_eq_xRep_iff.mp hx2 with h1 | h1
    · exact Subtype.ext (add_left_cancel h1)
    · exfalso
      apply h2
      have h0 : Affine.Point.some x y h + T.1 + (Affine.Point.some x y h + T'.1) = 0 := by
        rw [h1]; exact neg_add_cancel _
      have h3 : Affine.Point.some x y h + Affine.Point.some x y h = -(T.1 + T'.1) :=
        eq_neg_of_add_eq_zero_left (by
          calc _ = Affine.Point.some x y h + T.1 + (Affine.Point.some x y h + T'.1) := by abel
            _ = 0 := h0)
      rw [spanIdentity_52, ← addIdentity_7, h3, mapNegSmulNegEq_2, addIdentity_7, T.2, T'.2, add_zero, neg_zero]
  have hmem : ∀ T, ξ T ∈ f.roots.toFinset := fun T =>
    Multiset.mem_toFinset.mpr ((mem_roots rEqZero).mpr (oneLeExpExp T))
  have hfin : Nat.card {T // baseChangeToAffine_3 E φ s 1 0 T = 0} ≤ f.natDegree :=
    calc Nat.card {T // baseChangeToAffine_3 E φ s 1 0 T = 0} ≤ Nat.card f.roots.toFinset :=
          Nat.card_le_card_of_injective (fun T => ⟨ξ T, hmem T⟩)
            (fun T T' hT => hinj (congrArg Subtype.val hT))
      _ = f.roots.toFinset.card := Nat.card_eq_finsetCard _
      _ ≤ Multiset.card f.roots := Multiset.toFinset_card_le _
      _ ≤ f.natDegree := card_roots' f
  have hdegImpl : f.natDegree ≤ max N.natDegree D.natDegree :=
    (natDegree_sub_le _ _).trans (max_le_max natDegree_map_le
      ((natDegree_C_mul_le _ _).trans natDegree_map_le))
  omega

section mapAInProof

variable {G : Type} [AddCommGroup G] {f : G → ℤ}

private lemma evalIff_2 (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) : f 0 = 0 := by
  have := hf 0 0
  simp only [add_zero, sub_zero] at this
  linarith

private lemma submoduleSize_6 (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) (x : G) :
    f (-x) = f x := by
  have := hf 0 x
  simp only [zero_add, zero_sub] at this
  rw [evalIff_2 hf] at this
  linarith

private lemma addIdentity_1232 (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y)
    (x x' y : G) : f (x + x' + y) - f (x + x' - y) =
      (f (x + y) - f (x - y)) + (f (x' + y) - f (x' - y)) := by
  have j : ∀ a b : G, (f (a + b + y) - f (a + b - y)) + (f (a - b + y) - f (a - b - y)) =
      2 * (f (a + y) - f (a - y)) := by
    intro a b
    have h1 := hf (a + y) b
    have h2 := hf (a - y) b
    rw [show a + y + b = a + b + y by abel, show a + y - b = a - b + y by abel] at h1
    rw [show a - y + b = a + b - y by abel, show a - y - b = a - b - y by abel] at h2
    linarith
  have h1 := j x x'
  have h2 := j x' x
  have h3 : f (-(x - x') + y) - f (-(x - x') - y) = -(f (x - x' + y) - f (x - x' - y)) := by
    rw [show -(x - x') + y = -(x - x' - y) by abel, show -(x - x') - y = -(x - x' + y) by abel,
      submoduleSize_6 hf, submoduleSize_6 hf]
    ring
  rw [show x' - x = -(x - x') by abel, show x' + x = x + x' by abel] at h2
  linarith

private def existsIsRelPrimePderiv (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) (y : G) :
    G →+ ℤ :=
  AddMonoidHom.mk' (fun x => f (x + y) - f (x - y)) (fun x x' => addIdentity_1232 hf x x' y)

private lemma mulEqPow_59 {F : ℤ × ℤ × ℤ → ℤ}
    (hf : ∀ x y, F (x + y) + F (x - y) = 2 * F x + 2 * F y) (i j l : ℤ) :
    4 * F (i, j, l) = 4 * i ^ 2 * F (1, 0, 0) + 4 * j ^ 2 * F (0, 1, 0) + 4 * l ^ 2 * F (0, 0, 1) +
      2 * i * j * (F (1, 1, 0) - F (1, -1, 0)) + 2 * i * l * (F (1, 0, 1) - F (1, 0, -1)) +
      2 * j * l * (F (0, 1, 1) - F (0, 1, -1)) := by
  set e₁ : ℤ × ℤ × ℤ := (1, 0, 0)
  set e₂ : ℤ × ℤ × ℤ := (0, 1, 0)
  set e₃ : ℤ × ℤ × ℤ := (0, 0, 1)
  set v : ℤ × ℤ × ℤ := (i, j, l)
  have hvImpl : v = i • e₁ + j • e₂ + l • e₃ := by simp [v, e₁, e₂, e₃]
  have val : ∀ x y, existsIsRelPrimePderiv hf y x = F (x + y) - F (x - y) := fun _ _ => rfl
  have lin : ∀ y, existsIsRelPrimePderiv hf y v =
      i * existsIsRelPrimePderiv hf y e₁ + j * existsIsRelPrimePderiv hf y e₂ + l * existsIsRelPrimePderiv hf y e₃ := by
    intro y
    rw [hvImpl, map_add, map_add, map_zsmul, map_zsmul, map_zsmul]
    simp
  have sym : ∀ x y, existsIsRelPrimePderiv hf y x = existsIsRelPrimePderiv hf x y := by
    intro x y
    rw [val, val, show y - x = -(x - y) by abel, submoduleSize_6 hf, add_comm]
  have singleEqDiagonal : ∀ x, existsIsRelPrimePderiv hf x x = 4 * F x := by
    intro x
    have := hf x x
    rw [val, sub_self, evalIff_2 hf]
    rw [sub_self, evalIff_2 hf] at this
    linarith
  have n₁ : F (-1, 1, 0) = F (1, -1, 0) := by rw [← submoduleSize_6 hf (1, -1, 0)]; simp
  have n₂ : F (-1, 0, 1) = F (1, 0, -1) := by rw [← submoduleSize_6 hf (1, 0, -1)]; simp
  have n₃ : F (0, -1, 1) = F (0, 1, -1) := by rw [← submoduleSize_6 hf (0, 1, -1)]; simp
  have subgroupEquiv_8 : existsIsRelPrimePderiv hf e₁ e₂ = F (1, 1, 0) - F (1, -1, 0) := by rw [val]; simp [e₁, e₂, n₁]
  have hSubIdentity_57 : existsIsRelPrimePderiv hf e₂ e₁ = F (1, 1, 0) - F (1, -1, 0) := by rw [val]; simp [e₁, e₂]
  have subalgebraSubmoduleMatrix : existsIsRelPrimePderiv hf e₁ e₃ = F (1, 0, 1) - F (1, 0, -1) := by rw [val]; simp [e₁, e₃, n₂]
  have hSubIdentity_45 : existsIsRelPrimePderiv hf e₃ e₁ = F (1, 0, 1) - F (1, 0, -1) := by rw [val]; simp [e₁, e₃]
  have subgroupEquiv_10 : existsIsRelPrimePderiv hf e₂ e₃ = F (0, 1, 1) - F (0, 1, -1) := by rw [val]; simp [e₂, e₃, n₃]
  have hDualIdentity_3 : existsIsRelPrimePderiv hf e₃ e₂ = F (0, 1, 1) - F (0, 1, -1) := by rw [val]; simp [e₂, e₃]
  rw [← singleEqDiagonal v, lin v, sym e₁ v, sym e₂ v, sym e₃ v, lin e₁, lin e₂, lin e₃, singleEqDiagonal, singleEqDiagonal, singleEqDiagonal, subgroupEquiv_8, hSubIdentity_57, subalgebraSubmoduleMatrix, hSubIdentity_45, subgroupEquiv_10, hDualIdentity_3]
  ring

end mapAInProof


private lemma addIdentity_696 (φ : K →ₐ[ZMod p] K) (i j l i' j' l' : ℤ)
    (Q : (E.baseChange K).toAffine.Point) :
    baseChangeToAffine_3 E φ (i + i') (j + j') (l + l') Q =
      baseChangeToAffine_3 E φ i j l Q + baseChangeToAffine_3 E φ i' j' l' Q := by
  simp only [baseChangeToAffine_3, add_smul]
  abel

private lemma subIdentity_224 (φ : K →ₐ[ZMod p] K) (i j l i' j' l' : ℤ)
    (Q : (E.baseChange K).toAffine.Point) :
    baseChangeToAffine_3 E φ (i - i') (j - j') (l - l') Q =
      baseChangeToAffine_3 E φ i j l Q - baseChangeToAffine_3 E φ i' j' l' Q := by
  simp only [baseChangeToAffine_3, sub_smul]
  abel

private lemma affinePoint (φ : K →ₐ[ZMod p] K) (i j : ℤ) (Q : (E.baseChange K).toAffine.Point) :
    Affine.Point.map (W' := E) φ (baseChangeToAffine_3 E φ i j 0 Q) =
      baseChangeToAffine_3 E φ 0 i j Q := by
  simp only [baseChangeToAffine_3, map_add, map_zsmul, zero_smul, add_zero, zero_add]

private lemma mapAddZeroSmulEq (φ : K →ₐ[ZMod p] K) (Q : (E.baseChange K).toAffine.Point) :
    baseChangeToAffine_3 E φ (-1) 1 0 (baseChangeToAffine_3 E φ 1 1 0 Q) =
      baseChangeToAffine_3 E φ (-1) 0 1 Q := by
  simp only [baseChangeToAffine_3, map_add, zero_smul, add_zero, one_smul, neg_smul, smul_add]
  abel

private lemma existsBaseChangeToAffine_3 [IsAlgClosed K] (hE : E.Δ ≠ 0) (x : K) :
    ∃ y, (E.baseChange K).toAffine.Nonsingular x y := by
  set b := algebraMap (ZMod p) K E.a₁ * x + algebraMap (ZMod p) K E.a₃
  set c := x ^ 3 + algebraMap (ZMod p) K E.a₂ * x ^ 2 + algebraMap (ZMod p) K E.a₄ * x +
    algebraMap (ZMod p) K E.a₆
  have hdegImpl : (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X - Polynomial.C c : K[X]).degree
      = 2 := by compute_degree!
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X - Polynomial.C c : K[X])
    (by rw [hdegImpl]; norm_num)
  refine ⟨y, (Affine.equation_iff_nonsingular_of_Δ_ne_zero ?_).mp ?_⟩
  · simpa [baseChange, map_Δ] using hE
  · rw [Affine.equation_iff]
    simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
    simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, b, c] at hy
    change y ^ 2 + algebraMap (ZMod p) K E.a₁ * x * y + algebraMap (ZMod p) K E.a₃ * y =
      x ^ 3 + algebraMap (ZMod p) K E.a₂ * x ^ 2 + algebraMap (ZMod p) K E.a₄ * x +
        algebraMap (ZMod p) K E.a₆
    linear_combination hy

theorem castRingHomZMod_4 : CorollariesCondition_140 := by
  intro polynomialInProof_117 hDS emptyInProof_10 hKC W p _ hp
  set E := W.map (Int.castRingHom (ZMod p)) with hBallIdentity_2
  have hE : E.Δ ≠ 0 := by rw [hBallIdentity_2, map_Δ]; simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using hp
  choose Nf logDet transcendentalZMod using emptyInProof_10 p E hE
  obtain ⟨ddImpl, hdd⟩ : ∃ ddImpl : ℤ → ℤ → ℤ → ℕ, ∀ i j l,
      ddImpl i j l = max (Nf i j l).natDegree (logDet i j l).natDegree := ⟨_, fun _ _ _ => rfl⟩
  set a := cardZMod W p with ha
  let K₀ := AlgebraicClosure (RatFunc (ZMod p))
  let φ₀ : K₀ →ₐ[ZMod p] K₀ := FiniteField.frobeniusAlgHom (ZMod p) K₀
  have hφ₀ : ∀ z, φ₀ z = z ^ p := fun z => by simp [φ₀, ZMod.card]
  set mvPolynomialInProof_1018 : K₀ := algebraMap (RatFunc (ZMod p)) K₀ RatFunc.X
  have stepCondition_30 : Transcendental (ZMod p) mvPolynomialInProof_1018 :=
    (transcendental_algebraMap_iff (algebraMap (RatFunc (ZMod p)) K₀).injective).mpr
      RatFunc.transcendental_X
  obtain ⟨y₀, hy₀⟩ := existsBaseChangeToAffine_3 hE mvPolynomialInProof_1018
  set P₀ := Affine.Point.some mvPolynomialInProof_1018 y₀ hy₀
  have rat : ∀ i j l,
      IsCoprimeXRepCondition mvPolynomialInProof_1018 (baseChangeToAffine_3 E φ₀ i j l P₀) (Nf i j l) (logDet i j l) :=
    fun i j l => transcendentalZMod i j l K₀ φ₀ hφ₀ mvPolynomialInProof_1018 y₀ hy₀ stepCondition_30
  have hz : ∀ i j l, baseChangeToAffine_3 E φ₀ i j l P₀ = 0 → ddImpl i j l = 0 := by
    intro i j l h0
    have := maxIdentity_287 hDS stepCondition_30 (rat i j l) (by rw [h0]; exact baseChangeToAffine_9 mvPolynomialInProof_1018)
    rw [hdd, this]
    simp
  have hmarkedImpl : ddImpl 1 0 0 = 1 := by
    have h1 : baseChangeToAffine_3 E φ₀ 1 0 0 P₀ = P₀ := by simp [baseChangeToAffine_3]
    have h2 : IsCoprimeXRepCondition mvPolynomialInProof_1018 P₀ Polynomial.X 1 := ⟨isCoprime_one_right, by simp [P₀]⟩
    rw [hdd, maxIdentity_287 hDS stepCondition_30 (rat 1 0 0) (h1 ▸ h2)]
    simp
  have isIntegralInProof_184 : ∀ i j : ℤ, ddImpl 0 i j = p * ddImpl i j 0 := by
    intro i j
    have h2 := rat 0 i j
    rw [← affinePoint] at h2
    have h1 := rat i j 0
    by_cases hq : baseChangeToAffine_3 E φ₀ i j 0 P₀ = 0
    · rw [hq, map_zero] at h2
      rw [hz i j 0 hq, hdd, maxIdentity_287 hDS stepCondition_30 h2 (baseChangeToAffine_9 mvPolynomialInProof_1018)]
      simp
    obtain ⟨x, y, h, hxy⟩ := qEqAffine hq
    rw [hxy, Affine.Point.map_some] at h2
    rw [hxy] at h1
    have := hDS (ZMod p) K₀ mvPolynomialInProof_1018 x (x ^ p) 1 (Nf i j 0) (logDet i j 0) (Polynomial.X ^ p) 1
      (Nf 0 i j) (logDet 0 i j) stepCondition_30 h1.1 isCoprime_one_right h2.1 (Or.inr one_ne_zero)
      (by simpa using h1.2) (by simp) (by simpa [hφ₀] using h2.2)
    rw [hdd, hdd, this]
    simp
  have hTopEqBox : ∀ i j l i' j' l' : ℤ,
      ddImpl (i + i') (j + j') (l + l') + ddImpl (i - i') (j - j') (l - l') =
        2 * ddImpl i j l + 2 * ddImpl i' j' l' := by
    intro i j l i' j' l'
    have h1 := rat (i + i') (j + j') (l + l')
    have h2 := rat (i - i') (j - j') (l - l')
    rw [addIdentity_696] at h1
    rw [subIdentity_224] at h2
    have := polynomialInProof_117 (ZMod p) K₀ E hE mvPolynomialInProof_1018 stepCondition_30 _ _
      ![Nf i j l, Nf i' j' l', Nf (i + i') (j + j') (l + l'), Nf (i - i') (j - j') (l - l')]
      ![logDet i j l, logDet i' j' l', logDet (i + i') (j + j') (l + l'), logDet (i - i') (j - j') (l - l')]
      (rat i j l) (rat i' j' l') h1 h2
    simp only [hdd]
    simpa using this
  obtain ⟨F, hF⟩ : ∃ F : ℤ × ℤ × ℤ → ℤ, ∀ i j l, F (i, j, l) = ddImpl i j l :=
    ⟨fun v => ddImpl v.1 v.2.1 v.2.2, fun _ _ _ => rfl⟩
  have hparImpl : ∀ x y, F (x + y) + F (x - y) = 2 * F x + 2 * F y := by
    rintro ⟨i, j, l⟩ ⟨i', j', l'⟩
    simp only [Prod.mk_add_mk, Prod.mk_sub_mk, hF]
    exact_mod_cast hTopEqBox i j l i' j' l'
  have hneg : ∀ i j l, F (-i, -j, -l) = F (i, j, l) := fun i j l => submoduleSize_6 hparImpl (i, j, l)
  have hnn : ∀ i j l, 0 ≤ F (i, j, l) := fun i j l => by rw [hF]; positivity
  have hMulEqDivDiv : F (1, 0, 0) = 1 := by rw [hF, hmarkedImpl]; rfl
  have hCrossProduct : F (0, 1, 0) = p := by rw [hF, isIntegralInProof_184, hmarkedImpl]; simp
  have hHmarkedIdentity : F (0, 0, 1) = p ^ 2 := by rw [hF, isIntegralInProof_184, isIntegralInProof_184, hmarkedImpl]; push_cast; ring
  have hMulIdentity_269 : F (0, 1, 1) = p * F (1, 1, 0) := by rw [hF, hF, isIntegralInProof_184]; push_cast; ring
  have hMulIdentity_262 : F (0, 1, -1) = p * F (1, -1, 0) := by rw [hF, hF, isIntegralInProof_184]; push_cast; ring
  have hAddIdentity_428 : F (1, 1, 0) + F (1, -1, 0) = 2 + 2 * p := by
    have := hparImpl (1, 0, 0) (0, 1, 0)
    simp only [Prod.mk_add_mk, Prod.mk_sub_mk] at this
    norm_num [hMulEqDivDiv, hCrossProduct] at this
    linarith
  have hAddEqPow_6 : F (1, 0, 1) + F (1, 0, -1) = 2 + 2 * p ^ 2 := by
    have := hparImpl (1, 0, 0) (0, 0, 1)
    simp only [Prod.mk_add_mk, Prod.mk_sub_mk] at this
    norm_num [hMulEqDivDiv, hHmarkedIdentity] at this
    linarith
  set s := F (1, 1, 0) - 1 - p with hs
  have hs2Impl : s ^ 2 ≤ 4 * p := by
    have := mulEqPow_59 hparImpl (-s) 2 0
    have h0 := hnn (-s) 2 0
    rw [hMulEqDivDiv, hCrossProduct, hHmarkedIdentity] at this
    have hd : F (1, 1, 0) - F (1, -1, 0) = 2 * s := by linarith
    rw [hd] at this
    nlinarith
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hNormEqLtOfLeOfLt_3 : 0 < F (1, 1, 0) := by nlinarith
  have hExpIdentity_7 : 0 < F (1, -1, 0) := by nlinarith
  have hcountImpl : ∀ σ : ℤˣ, 0 < F (σ, 1, 0) → (p : ℤ) + 1 + σ * a ≤ F (σ, 1, 0) := by
    intro σ hσ
    rw [hF] at hσ ⊢
    have hσ' : 0 < ddImpl σ 1 0 := by exact_mod_cast hσ
    obtain ⟨η, hMapA_5, hη, hQ, algebraMapInProof_172⟩ :=
      qEqAffine_2 hDS stepCondition_30 (rat σ 1 0) (hdd σ 1 0 ▸ hσ')
    have hNeInProof : baseChangeToAffine_3 E φ₀ σ 1 0 P₀ ≠ 0 := fun h0 => by
      have := hz _ _ _ h0; omega
    have h2 : baseChangeToAffine_3 E φ₀ (2 * σ) 2 0 P₀ ≠ 0 := by
      intro h0
      have h4 := hz _ _ _ h0
      have := hTopEqBox σ 1 0 σ 1 0
      simp only [sub_self] at this
      have hz0Impl : ddImpl 0 0 0 = 0 := by have := hTopEqBox 0 0 0 0 0 0; simp at this; omega
      rw [hz0Impl, show (σ : ℤ) + σ = 2 * σ by ring, show (1 : ℤ) + 1 = 2 by norm_num,
        show (0 : ℤ) + 0 = 0 by norm_num, h4] at this
      omega
    have hle := cardLeMax φ₀ hφ₀ σ (Nf σ 1 0) (logDet σ 1 0)
      (fun x y h hx => transcendentalZMod σ 1 0 K₀ φ₀ hφ₀ x y h hx) hy₀ stepCondition_30
      (by rw [hQ]; simpa using algebraMapInProof_172) hNeInProof h2
    rw [← hdd] at hle
    have hk := hKC W p hp K₀ φ₀ hφ₀ σ
    have : ((Nat.card {T // baseChangeToAffine_3 E φ₀ σ 1 0 T = 0} : ℕ) : ℤ) ≤
        ddImpl σ 1 0 := by
      exact_mod_cast hle
    rw [← hBallIdentity_2] at hk
    linarith
  have c1 := hcountImpl 1 (by simpa using hNormEqLtOfLeOfLt_3)
  have c2 := hcountImpl (-1) (by
    have := hneg 1 (-1) 0
    simp at this
    simpa [this] using hExpIdentity_7)
  have hmid : F (-1, 1, 0) = F (1, -1, 0) := by have := hneg 1 (-1) 0; simpa using this
  simp only [Units.val_one, Units.val_neg, one_mul, neg_mul] at c1 c2
  rw [hmid] at c2
  have hasImpl : a = s := by linarith
  have hcomp : F (-1, 0, 1) = F (-1, 1, 0) * F (1, 1, 0) := by
    rw [hF, hF, hF]
    have hpos : 0 < ddImpl 1 1 0 := by have h' := hNormEqLtOfLeOfLt_3; rw [hF] at h'; exact_mod_cast h'
    obtain ⟨η, hMapA_5, hη, hQ, algebraMapInProof_172⟩ :=
      qEqAffine_2 hDS stepCondition_30 (rat 1 1 0) (hdd 1 1 0 ▸ hpos)
    have hr := transcendentalZMod (-1) 1 0 K₀ φ₀ hφ₀ η hMapA_5 hη algebraMapInProof_172
    rw [← hQ, mapAddZeroSmulEq] at hr
    have h1 := rat 1 1 0
    rw [hQ] at h1
    have := hDS (ZMod p) K₀ mvPolynomialInProof_1018 η _ _ (Nf 1 1 0) (logDet 1 1 0) (Nf (-1) 1 0) (logDet (-1) 1 0)
      (Nf (-1) 0 1) (logDet (-1) 0 1) stepCondition_30 h1.1 hr.1 (rat (-1) 0 1).1 (xRepDistinct_3 _)
      (by simpa using h1.2) hr.2 (rat (-1) 0 1).2
    rw [hdd, hdd, hdd, this]
    push_cast
    ring
  have hMapA_4 : F (1, 0, -1) = F (-1, 0, 1) := by have := hneg 1 0 (-1); simpa using this.symm
  have hfinalImpl := mulEqPow_59 hparImpl p (-a) 1
  rw [hMulEqDivDiv, hCrossProduct, hHmarkedIdentity, hMulIdentity_269, hMulIdentity_262] at hfinalImpl
  have hzeroImpl : F (p, -a, 1) = 0 := by
    rw [hmid] at hcomp
    have hAddIdentity_278 : F (1, 1, 0) = 1 + a + p := by rw [hasImpl]; linarith
    have hAddIdentity_202 : F (1, -1, 0) = 1 - a + p := by linarith
    rw [hAddIdentity_278, hAddIdentity_202] at hfinalImpl hcomp
    have hmarkedIff : F (1, 0, 1) = 2 + 2 * p ^ 2 - (1 - a + p) * (1 + a + p) := by
      rw [← hcomp, ← hMapA_4]; linarith
    rw [hmarkedIff, hMapA_4, hcomp] at hfinalImpl
    nlinarith
  have hd0Impl : max (Nf p (-a) 1).natDegree (logDet p (-a) 1).natDegree = 0 := by
    rw [← hdd]
    have := hF p (-a) 1
    rw [hzeroImpl] at this
    exact_mod_cast this.symm
  refine ⟨by rw [hasImpl]; exact hs2Impl, ?_⟩
  intro K _ _ φ hφ x y h hx
  have hr := transcendentalZMod p (-a) 1 K φ hφ x y h hx
  have hN : (Nf p (-a) 1).natDegree = 0 := by omega
  have hD : (logDet p (-a) 1).natDegree = 0 := by omega
  obtain ⟨hcop, heq⟩ := hr
  rw [Polynomial.eq_C_of_natDegree_eq_zero hN, Polynomial.eq_C_of_natDegree_eq_zero hD] at heq hcop
  simp only [Polynomial.aeval_C] at heq
  set Q := baseChangeToAffine_3 E φ p (-a) 1 (Affine.Point.some x y h)
  by_cases hQ : Q = 0
  · rw [hQ]
    simpa using isAlgebraic_one
  obtain ⟨x', y', h', hxy⟩ := qEqAffine hQ
  rw [hxy] at heq ⊢
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_mul] at heq ⊢
  by_cases he : (logDet p (-a) 1).coeff 0 = 0
  · rw [he] at hcop heq
    simp only [map_zero, mul_zero] at heq
    rw [eq_comm, map_eq_zero_iff _ (algebraMap (ZMod p) K).injective] at heq
    rw [heq] at hcop
    simp only [map_zero] at hcop
    exact (not_isUnit_zero (isCoprime_zero_left.mp hcop)).elim
  · have : x' = algebraMap (ZMod p) K ((Nf p (-a) 1).coeff 0 / (logDet p (-a) 1).coeff 0) := by
      have hne' : algebraMap (ZMod p) K ((logDet p (-a) 1).coeff 0) ≠ 0 :=
        (_root_.map_ne_zero _).mpr he
      rw [map_div₀, ← heq, mul_div_assoc, div_self hne', mul_one]
    rw [this]
    exact isAlgebraic_algebraMap _

end Corollaries
