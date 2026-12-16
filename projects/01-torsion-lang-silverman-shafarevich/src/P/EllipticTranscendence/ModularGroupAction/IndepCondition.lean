import Mathlib
import P.EllipticTranscendence.ModularGroupAction.OverLinearEquiv

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.I

open scoped MatrixGroups

noncomputable section

namespace EmptyValDiscriminantNeZeroTheory

theorem mulIdentity_990 (x : ℚ) (t : ℕ) (h : x.den ∣ t) : ∃ m : ℤ, (m : ℚ) = (t : ℚ) * x := by
  obtain ⟨s, rfl⟩ := h
  refine ⟨x.num * s, ?_⟩
  push_cast
  rw [← Rat.mul_den_eq_num x]
  ring

theorem mulIdentity_549 (q : Matrix (Fin 2) (Fin 2) ℚ) :
    ∃ (D : ℚ) (g : Matrix (Fin 2) (Fin 2) ℤ), 0 < D ∧ ∀ r s, (g r s : ℚ) = D * q r s := by
  have ht : 0 < ∏ p : Fin 2 × Fin 2, (q p.1 p.2).den :=
    Finset.prod_pos fun p _ => (q p.1 p.2).den_pos
  have hd : ∀ r s, (q r s).den ∣ ∏ p : Fin 2 × Fin 2, (q p.1 p.2).den := fun r s =>
    Finset.dvd_prod_of_mem (fun p : Fin 2 × Fin 2 => (q p.1 p.2).den) (Finset.mem_univ (r, s))
  choose m hm using fun r s => mulIdentity_990 (q r s) _ (hd r s)
  exact ⟨_, m, by exact_mod_cast ht, hm⟩

theorem valueEqZero_502 (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (z w : ℂ) (h : polynomialInProof_2 θ z w = 0) :
    matrixPowerSeries θ z w = 0 := by
  unfold polynomialInProof_2 at h
  have hz : modularFormDiscriminant_6 z ≠ 0 := ModularForm.discriminant_ne_zero _
  have hw : modularFormDiscriminant_6 w ≠ 0 := ModularForm.discriminant_ne_zero _
  exact (pow_eq_zero_iff (n := 6) (by norm_num)).1
    ((mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_right hw)).resolve_right hz)

theorem mapSmulSmulSmulLt (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (b s : Fin 3 → ℚ) (hb : b ≠ 0) (e : ℚ)
    (he : 0 < e) (t : ℕ) (h : (t : ℚ) • s = θ (e • b)) :
    0 < (t : ℚ) / e ∧ θ b = ((t : ℚ) / e) • s := by
  have h2 : θ b = ((t : ℚ) / e) • s := by
    rw [map_smul] at h
    have : θ b = e⁻¹ • (e • θ b) := by rw [smul_smul, inv_mul_cancel₀ he.ne', one_smul]
    rw [this, ← h, smul_smul, div_eq_inv_mul]
  refine ⟨lt_of_le_of_ne (div_nonneg (Nat.cast_nonneg _) he.le) (fun h0 => hb ?_), h2⟩
  rw [← h0, zero_smul] at h2
  exact θ.injective (h2.trans θ.map_zero.symm)

theorem mvPolynomialDistinct_10 (lamInProof_94 : LamColIdentityCondition_2) (lamInProof_96 : LamColIdentityCondition) (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ))
    (lam mu a c a' c' : ℚ) (hbrImpl : ∀ p r, θ (colIdentity p r) = colIdentity (θ p) (θ r)) (hl : 0 < lam)
    (hm : 0 < mu) (h1 : θ ![1, 0, 0] = lam • sNeMass a c) (h2 : θ ![0, 0, 1] = mu • sNeMass a' c') :
    ∃ g : Matrix (Fin 2) (Fin 2) ℤ, ∀ z w : ℂ, polynomialInProof_2 θ z w = 0 → DetCondition g w z := by
  have hW1Impl := (lamInProof_94 θ lam mu a c a' c' hbrImpl hl hm h1 h2).1
  have hPolynomialGtAlgebraMap : c * a' - a * c' ≠ 0 := by
    intro h0
    rw [h0] at hW1Impl
    norm_num at hW1Impl
  have hL : lam * (c * a' - a * c') ≠ 0 := mul_ne_zero hl.ne' hPolynomialGtAlgebraMap
  obtain ⟨D, g, hD, hg⟩ := mulIdentity_549 !![-c', a'; -(lam * (c * a' - a * c')) * c,
    (lam * (c * a' - a * c')) * a]
  refine ⟨g, fun z w hz => ?_⟩
  have mulPos_20 := valueEqZero_502 θ z w hz
  rw [lamInProof_96 θ lam mu a c a' c' hbrImpl hl hm h1 h2 z w] at mulPos_20
  have hContDiffAtIdentity : (lam : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have hinImpl := (pow_eq_zero_iff (n := 2) (by norm_num)).1 ((mul_eq_zero.1 mulPos_20).resolve_left hContDiffAtIdentity)
  have locInProof_62 : (((lam * (c * a' - a * c') : ℚ)) : ℂ) ≠ 0 := by exact_mod_cast hL
  have key := (div_eq_iff locInProof_62).1 (sub_eq_zero.1 hinImpl)
  have hgcImpl : ∀ r s, ((g r s : ℤ) : ℂ) = ((D * (!![-c', a'; -(lam * (c * a' - a * c')) * c,
      (lam * (c * a' - a * c')) * a] : Matrix (Fin 2) (Fin 2) ℚ) r s : ℚ) : ℂ) := fun r s => by
    rw [← hg r s, Rat.cast_intCast]
  refine ⟨?_, ?_⟩
  · have hdetImpl : ((g.det : ℤ) : ℚ) = D ^ 2 * (lam * (c * a' - a * c') ^ 2) := by
      rw [Matrix.det_fin_two]
      push_cast
      rw [hg, hg, hg, hg]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      ring
    have hpos : (0 : ℚ) < D ^ 2 * (lam * (c * a' - a * c') ^ 2) :=
      mul_pos (pow_pos hD 2)
        (mul_pos hl (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hPolynomialGtAlgebraMap))))
    rw [← hdetImpl] at hpos
    exact_mod_cast hpos
  · rw [hgcImpl, hgcImpl, hgcImpl, hgcImpl]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    push_cast at key ⊢
    linear_combination (D : ℂ) * key

theorem finCasesEq_33 (e : ℚ) : (![e, 0, 0] : Fin 3 → ℚ) = e • ![1, 0, 0] := by
  ext j; fin_cases j <;> simp

theorem finCasesEq_24 (e : ℚ) : (![0, 0, e] : Fin 3 → ℚ) = e • ![0, 0, 1] := by
  ext j; fin_cases j <;> simp

end EmptyValDiscriminantNeZeroTheory

open EmptyValDiscriminantNeZeroTheory

theorem binaryPolynomialHsmul (h3bImpl : MvPolynomialColIdentityCondition) (lamInProof_81 : IndepConditionOverCondition_2) (lamInProof_82 : IndepConditionOverCondition) {n : ℕ} (X : IndepCondition n) : MvPolynomialCondition_35 X := by
  intro i hi p
  obtain ⟨⟨gcdInProof_2, colIdentityMemValuationSubring, hPrimrecSuccIdentity, hg1, e1, he1, hx1⟩, ⟨gcdInProof_3, BinaryPolynomialImpl, hPrimrecSuccIdentity_2, hg2, e2, he2Impl, hx2⟩⟩ := lamInProof_82 n X i hi
  have m1 := lamInProof_81 n X gcdInProof_2 colIdentityMemValuationSubring hPrimrecSuccIdentity hg1
  have prodEqMul := lamInProof_81 n X gcdInProof_3 BinaryPolynomialImpl hPrimrecSuccIdentity_2 hg2
  obtain ⟨-, haddImpl, hsmulImpl, hbrImpl⟩ := h3bImpl n X.α0 X.S0
  refine ⟨(p 0 / e1) • overInProof_3 gcdInProof_2 colIdentityMemValuationSubring X.S0 + ((p 1 / (2 * e1 * e2)) •
      colIdentity_4 (overInProof_3 gcdInProof_2 colIdentityMemValuationSubring X.S0) (overInProof_3 gcdInProof_3 BinaryPolynomialImpl X.S0) + (p 2 / e2) • overInProof_3 gcdInProof_3 BinaryPolynomialImpl X.S0),
    haddImpl _ (hsmulImpl _ _ m1) _ (haddImpl _ (hsmulImpl _ _ (hbrImpl _ m1 _ prodEqMul)) _ (hsmulImpl _ _ prodEqMul)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, colIdentity_4, hx1, hx2]
  have h1 := he1.ne'
  have h2 := he2Impl.ne'
  ext j; fin_cases j <;> simp [colIdentity] <;> field_simp

theorem lamInProof_53 (h3bImpl : MvPolynomialColIdentityCondition) (lamInProof_81 : IndepConditionOverCondition_2) (lamInProof_82 : IndepConditionOverCondition) : IndepConditionCondition :=
  fun _ X => binaryPolynomialHsmul h3bImpl lamInProof_81 lamInProof_82 X

theorem indepCondition_6 (h3bImpl : MvPolynomialColIdentityCondition) (lamInProof_81 : IndepConditionOverCondition_2) (lamInProof_82 : IndepConditionOverCondition) (lamInProof_87 : IndepConditionMvPolynomialCondition) (lamInProof_97 : IndepConditionMvPolynomialCondition_2) (lamInProof_94 : LamColIdentityCondition_2)
    (lamInProof_96 : LamColIdentityCondition) (h6Impl : IndepConditionColIdentityCondition) : SequenceOfBlowupsCondition := by
  intro n C α0 S0 hov hNeInProof hsub
  let X : IndepCondition n := ⟨C, α0, S0, hov, hNeInProof, hsub⟩
  have errInProof_14 : MvPolynomialCondition_35 X := binaryPolynomialHsmul h3bImpl lamInProof_81 lamInProof_82 X
  by_cases hallImpl : ∀ (i : Fin n) (hi : i ∈ X.S0) (k : Fin n) (hk : k ∈ X.S0), i ≠ k →
      ∃ ξ ∈ mvPolynomialInProof_305 X.α0 X.S0, ξ ⟨i, hi⟩ = 0 ∧ ξ ⟨k, hk⟩ ≠ 0
  · exact Or.inl (lamInProof_87 n X errInProof_14 hallImpl)
  right
  push Not at hallImpl
  obtain ⟨i, hi, k, hk, hik, hz⟩ := hallImpl
  obtain ⟨θ, hLam_43, hθ⟩ := lamInProof_97 n X errInProof_14 i hi k hk hik hz
  refine ⟨i, hi, k, hk, hik, ?_⟩
  obtain ⟨⟨gcdInProof_2, colIdentityMemValuationSubring, hPrimrecSuccIdentity, hg1, e1, he1, hx1⟩, ⟨gcdInProof_3, BinaryPolynomialImpl, hPrimrecSuccIdentity_2, hg2, e2, he2Impl, hx2⟩⟩ := lamInProof_82 n X i hi
  have t1 : ((colIdentityMemValuationSubring.e k : ℕ) : ℚ) • sNeMass (gcdInProof_2 k 0 0 : ℚ) (gcdInProof_2 k 1 0 : ℚ) = θ (e1 • ![1, 0, 0]) := by
    have := hθ _ (lamInProof_81 n X gcdInProof_2 colIdentityMemValuationSubring hPrimrecSuccIdentity hg1)
    rw [hx1, finCasesEq_33] at this
    exact this
  have t2 : ((BinaryPolynomialImpl.e k : ℕ) : ℚ) • sNeMass (gcdInProof_3 k 0 0 : ℚ) (gcdInProof_3 k 1 0 : ℚ) = θ (e2 • ![0, 0, 1]) := by
    have := hθ _ (lamInProof_81 n X gcdInProof_3 BinaryPolynomialImpl hPrimrecSuccIdentity_2 hg2)
    rw [hx2, finCasesEq_24] at this
    exact this
  obtain ⟨hl, h1⟩ := mapSmulSmulSmulLt θ ![1, 0, 0] _ (by
    intro h; have := congrFun h 0; simp at this) e1 he1 _ t1
  obtain ⟨hm, h2⟩ := mapSmulSmulSmulLt θ ![0, 0, 1] _ (by
    intro h; have := congrFun h 2; simp at this) e2 he2Impl _ t2
  obtain ⟨g, hg⟩ := mvPolynomialDistinct_10 lamInProof_94 lamInProof_96 θ _ _ _ _ _ _ hLam_43 hl hm h1 h2
  exact ⟨g, fun u hu => hg _ _ (h6Impl n X i hi k hk hik θ hLam_43 hθ u hu)⟩

theorem indepCondition_15 (h3bImpl : MvPolynomialColIdentityCondition) (lamInProof_81 : IndepConditionOverCondition_2) (lamInProof_82 : IndepConditionOverCondition) (lamInProof_87 : IndepConditionMvPolynomialCondition) (lamInProof_97 : IndepConditionMvPolynomialCondition_2) (lamInProof_94 : LamColIdentityCondition_2)
    (lamInProof_96 : LamColIdentityCondition) (h6Impl : IndepConditionColIdentityCondition) : OverCondition_2 :=
  indepCondition_6 h3bImpl lamInProof_81 lamInProof_82 lamInProof_87 lamInProof_97 lamInProof_94 lamInProof_96 h6Impl

theorem indepCondition_12 (h1a : CountableValuationConditionCondition) (h1b : CountableCondition_3) (lamInProof_88 : ValuationConditionCountableCondition) (lamInProof_83 : ValuationConditionArithmeticAction_2) (lamInProof_79 : ValuationConditionArithmeticAction) (h2 : countInProof)
    (h3a : ColIdentityCondition_2) (h3bImpl : MvPolynomialColIdentityCondition) (lamInProof_81 : IndepConditionOverCondition_2) (lamInProof_82 : IndepConditionOverCondition) (lamInProof_86 : SubmoduleColIdentityCondition_2) (lamInProof_87 : IndepConditionMvPolynomialCondition) (lamInProof_97 : IndepConditionMvPolynomialCondition_2)
    (lamInProof_94 : LamColIdentityCondition_2) (lamInProof_96 : LamColIdentityCondition) (lamInProof_100 : PushColIdentityCondition) (lamInProof_92 : IndepConditionColIdentityCondition_2) (lamInProof_111 : PushPolynomialCondition) (h6Impl : IndepConditionColIdentityCondition) : CountableConditionCondition_3 :=
  ⟨⟨h1a, h1b, lamInProof_88, lamInProof_83, lamInProof_79⟩, h2, ⟨h3a, h3bImpl, lamInProof_81, lamInProof_82, lamInProof_53 h3bImpl lamInProof_81 lamInProof_82⟩, ⟨lamInProof_86, lamInProof_87, lamInProof_97⟩,
    ⟨lamInProof_94, lamInProof_96, lamInProof_100, lamInProof_92, lamInProof_111⟩, h6Impl, indepCondition_15 h3bImpl lamInProof_81 lamInProof_82 lamInProof_87 lamInProof_97 lamInProof_94 lamInProof_96 h6Impl⟩

end

end JInvariantUnlikelyIntersections.I
