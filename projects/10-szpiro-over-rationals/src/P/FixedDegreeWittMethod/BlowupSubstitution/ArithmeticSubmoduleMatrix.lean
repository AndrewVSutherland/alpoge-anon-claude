module
public import P.FixedDegreeWittMethod.BlowupSubstitution.AlgIcc
public import P.EffectiveVojtaInequality.SizeArithmetic.PowLePowRightTotalDegreeNeg
public import P.FixedDegreeWittMethod.BlowupSubstitution.Bounded

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.ArithmeticCondition_3.NatDegreeXLeCoreTheory
open ArithmeticProofFramework MvPolynomial Arithmetic.WittVectorMethod.Core Arithmetic.WittVectorMethod.BlowupSubstitution Arithmetic.WittVectorMethod.NumberFieldSide

section Calculus
variable {σ : Type} {a b : ℕ} {P Q : MvPolynomial σ ℤ} {q q' : Polynomial (MvPolynomial σ ℤ)}

theorem boundedDegree_8 (h : Bounded a P) (hab : a ≤ b) : Bounded b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right two_pos hab)⟩

theorem boundedDegreeMvPolynomial_3 : Bounded a (0 : MvPolynomial σ ℤ) := ⟨by simp, by simp⟩

theorem boundedDegreeMvPolynomial_2 : Bounded a (1 : MvPolynomial σ ℤ) := ⟨by simp, supportCoeffEqOne.le.trans Nat.one_le_two_pow⟩

theorem boundedDegreeMvPolynomial (i : σ) : Bounded 1 (X i : MvPolynomial σ ℤ) :=
  ⟨(totalDegree_X i).le, (supportCoeffLeNatAbs (Finsupp.single i 1) 1).le.trans (by norm_num)⟩

theorem boundedDegree_3 (h : Bounded a P) (h' : Bounded b Q) : Bounded (a + b) (P * Q) :=
  (powLePowRightTotalDegreeNeg σ 2 a b P Q le_rfl).2.2.2.1 h h'

theorem boundedDegree_4 (h : Bounded a P) {k n : ℕ} (hk : k ≤ n) : Bounded (a * n) (P ^ k) := by
  refine boundedDegree_8 ?_ (Nat.mul_le_mul_left a hk)
  clear hk
  induction k with
  | zero => exact pow_zero P ▸ boundedDegreeMvPolynomial_2
  | succ k ih => exact pow_succ P k ▸ boundedDegree_3 ih h

theorem boundedDegreeMembership_3 {ι : Type} (t : Finset ι) {f : ι → MvPolynomial σ ℤ} (h : ∀ i, Bounded a (f i)) {n : ℕ}
    (hn : t.card ≤ n) : Bounded (a * n) (∏ i ∈ t, f i) := by
  classical
  refine boundedDegree_8 ?_ (Nat.mul_le_mul_left a hn)
  clear hn
  induction t using Finset.induction_on with
  | empty => exact boundedDegreeMvPolynomial_2
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, mul_add_one, add_comm]
    exact boundedDegree_3 (h i) ih

theorem boundedDegreeRename {τ : Type} (e : σ → τ) (h : Bounded a P) : Bounded (2 * a) (rename e P) := by
  rw [rename_eq_aeval]
  exact boundedDegree_8 ((powLePowRightTotalDegreeNeg σ 2 a 1 P P le_rfl).2.2.2.2.2 τ (X ∘ e) h fun i => boundedDegreeMvPolynomial (e i))
    (by omega)

theorem boundedDegree_29 (h : NatDegreeBoundedDegreeCondition a q) (hab : a ≤ b) : NatDegreeBoundedDegreeCondition b q :=
  ⟨h.1.trans hab, fun k => boundedDegree_8 (h.2 k) hab⟩

theorem polynomialInProof_9 (h : Bounded a P) : NatDegreeBoundedDegreeCondition a (Polynomial.C P) := by
  refine ⟨by simp, fun k => ?_⟩
  rw [Polynomial.coeff_C]
  split_ifs
  exacts [h, boundedDegreeMvPolynomial_3]

theorem effectiveFormPolynomial : NatDegreeBoundedDegreeCondition 1 (Polynomial.X : Polynomial (MvPolynomial σ ℤ)) := by
  refine ⟨Polynomial.natDegree_X_le, fun k => ?_⟩
  rw [Polynomial.coeff_X]
  split_ifs
  exacts [boundedDegreeMvPolynomial_2, boundedDegreeMvPolynomial_3]

theorem polynomialInProof_31 (h : Bounded a P) (h' : NatDegreeBoundedDegreeCondition b q) : NatDegreeBoundedDegreeCondition (a + b) (Polynomial.C P * q) :=
  ⟨(Polynomial.natDegree_C_mul_le P q).trans (h'.1.trans (Nat.le_add_left _ _)), fun k => by
    rw [Polynomial.coeff_C_mul]
    exact boundedDegree_3 h (h'.2 k)⟩

theorem mvPolynomialOptionEquivLeft (h : NatDegreeBoundedDegreeCondition a q) (h' : NatDegreeBoundedDegreeCondition b q') : NatDegreeBoundedDegreeCondition (2 * (a + b)) (q * q') := by
  have deg : (q * q').natDegree ≤ a + b := Polynomial.natDegree_mul_le.trans (Nat.add_le_add h.1 h'.1)
  refine ⟨deg.trans (by omega), fun k => ?_⟩
  by_cases hk : a + b < k
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (deg.trans_lt hk)]
    exact boundedDegreeMvPolynomial_3
  have term : ∀ x : ℕ × ℕ, Bounded (a + b) (q.coeff x.1 * q'.coeff x.2) := fun x => boundedDegree_3 (h.2 _) (h'.2 _)
  rw [Polynomial.coeff_mul]
  refine ⟨totalDegree_finsetSum_le fun x _ => (term x).1.trans (by omega), (supportCoeffBound _ _).trans
    ((Finset.sum_le_card_nsmul _ _ (2 ^ (a + b)) fun x _ => (term x).2).trans ?_)⟩
  rw [Finset.Nat.card_antidiagonal, smul_eq_mul, two_mul (a + b), pow_add 2 (a + b) (a + b)]
  exact Nat.mul_le_mul_right _ ((Nat.succ_le_succ (not_lt.1 hk)).trans (Nat.succ_le_of_lt Nat.lt_two_pow_self))

theorem powZeroPolynomial (h : NatDegreeBoundedDegreeCondition a q) (l : ℕ) : NatDegreeBoundedDegreeCondition (4 ^ l * a) (q ^ l) := by
  induction l with
  | zero =>
    rw [pow_zero q, ← Polynomial.C_1]
    exact polynomialInProof_9 boundedDegreeMvPolynomial_2
  | succ l ih =>
    have ha : a ≤ 4 ^ l * a := Nat.le_mul_of_pos_left a (by positivity)
    rw [pow_succ q, pow_succ' 4, mul_assoc]
    exact boundedDegree_29 (mvPolynomialOptionEquivLeft ih h) (by omega)

end Calculus

variable {γ Φ B : Type} [Fintype B] {s A : ℕ}

theorem algIccSingleMembership (𝓜 : ModelInProof γ s Φ B) (l c W D₀ : ℕ) (singleMembership : icc_4 B s A) :
    RenameInlCondition 𝓜 l c W D₀ (algIcc_2 𝓜 A l c W D₀ singleMembership) := by
  unfold RenameInlCondition
  dsimp only
  refine ⟨fun f => by simp [algIcc_2], rfl, fun f => ⟨rfl, rfl⟩, fun f i => ⟨rfl, rfl⟩,
    fun κ S _ x Θ => ⟨?_, fun f => ⟨fun a => ?_, ?_, fun i => ?_, ?_, ?_, fun i Ξ => ?_⟩⟩⟩
  · simp only [algIcc_2, mvPolynomialIcc_4, map_mul, map_pow, map_prod, inlIdentity_72, inrIdentity_27, inrIdentity_29,
      IsUnit.mul_iff, isUnit_pow_iff (by omega : l + 1 ≠ 0), isUnit_pow_iff (by omega : A + W + D₀ + 1 ≠ 0),
      IsUnit.prod_univ_iff, Prod.forall, Bool.forall_bool]
  · have h := congrArg (polynomialAlgebraicNumbers κ x) (powIdentity_327 𝓜 A l (A + W + D₀ + 1) f (j := 1) (a := 0) (b := 0)
      (by omega) (by omega) (by omega))
    simp only [map_mul, map_pow, inlIdentity_72, inrIdentity_27, inrIdentity_29] at h
    simp only [algIcc_2, Sum.elim_inl, mulIdentity_578, polynomialIdentity_101, inlIdentity_80, map_mul, inrIdentity_29]
    linear_combination (x (.inr (f, true)) * subInProof_4 κ (fun i => x (.inl i)) Θ (𝓜.el a)) * h
  · simp only [algIcc_2, Sum.elim_inr, Sum.elim_inl, mulIdentity_578, polynomialIdentity_101, map_mul, inrIdentity_29]
  · have he := f.iccLe i
    have h := congrArg (polynomialAlgebraicNumbers κ x) (powIdentity_327 𝓜 A l (A + W + D₀ + 1) f (j := 1)
      (a := (-(f.addSubmonoidIffCoeff i + f.inlEqOne)).toNat) (b := 0) (by omega) (by omega) (by omega))
    simp only [map_mul, map_pow, inlIdentity_72, inrIdentity_27, inrIdentity_29] at h
    simp only [algIcc_2, Sum.elim_inr, mulIdentity_578, polynomialIdentity_101, powIdentity_351, inlIdentity_80, map_mul, map_pow, inrIdentity_27]
    linear_combination (x (.inr (f, false)) ^ (f.addSubmonoidIffCoeff i + f.inlEqOne).toNat *
      subInProof_4 κ (fun i => x (.inl i)) Θ (𝓜.el (𝓜.inv (𝓜.fr f.1 i)))) * h
  · have hu := f.wBound_2 l c W
    have h := congrArg (polynomialAlgebraicNumbers κ x) (powIdentity_327 𝓜 A l (A + W + D₀ + 1) f (j := l)
      (a := f.minNatAbsInProof l c W) (b := D₀) (by omega) (by omega) (by omega))
    simp only [map_mul, map_pow, inlIdentity_72, inrIdentity_27, inrIdentity_29] at h
    simp only [algIcc_2, mulIdentity_578, polynomialIdentity_101, powIdentity_351, inlIdentity_80]
    linear_combination (subInProof_4 κ (fun i => x (.inl i)) Θ (𝓜.el (𝓜.primrecGtUnpair_2 f.1)) ^ l) * h
  · simp only [algIcc_2, Option.elim, mulIdentity_578, polynomialIdentity_101, map_mul, inrIdentity_27]
  · have he := f.iccLe i
    have h := congrArg (polynomialAlgebraicNumbers κ x) (powIdentity_327 𝓜 A l (A + W + D₀ + 1) f (j := 1)
      (a := (f.addSubmonoidIffCoeff i).toNat) (b := 0) (by omega) (by omega) (by omega))
    simp only [map_mul, map_pow, inlIdentity_72, inrIdentity_27, inrIdentity_29] at h
    simp only [algIcc_2, Option.elim, mulIdentity_578, polynomialIdentity_101, polynomialIdentity_100, powIdentity_351, map_mul, map_pow, inrIdentity_27]
    linear_combination (x (.inr (f, false)) ^ (-f.addSubmonoidIffCoeff i).toNat * Ξ) * h

def arithmeticSubmoduleMatrix_32 (b n l E : ℕ) : ℕ := 2 * b * (l + 1) + 2 * E * n + 3 * E + 4 ^ l * (2 * b) + 1

theorem algIccSingleMembership_2 {𝓜 : ModelInProof γ s Φ B} {b n l c W D₀ E g : ℕ} (h : CardBoundedDegreeCondition b 𝓜)
    (hn : Fintype.card (icc_4 B s A) ≤ n) (hE : A + W + D₀ + 1 ≤ E) (hg : arithmeticSubmoduleMatrix_32 b n l E ≤ g)
    (singleMembership : icc_4 B s A) : BoundedDegreeModelCondition g (algIcc_2 𝓜 A l c W D₀ singleMembership) := by
  classical
  obtain ⟨hdl, hW, hOneIdentity_13, hmp, -⟩ := h
  have supportEqAlgebraMap : ∀ {q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}, NatDegreeBoundedDegreeCondition b q →
      NatDegreeBoundedDegreeCondition (2 * b) (q.map (mvPolynomialIcc_2 γ B s A)) := fun hq =>
    ⟨Polynomial.natDegree_map_le.trans (hq.1.trans (by omega)), fun k => by
      rw [Polynomial.coeff_map]
      exact boundedDegreeRename _ (hq.2 k)⟩
  have dl : Bounded (2 * b) (mvPolynomialIcc_2 γ B s A 𝓜.dl) := boundedDegreeRename _ hdl
  have u : ∀ f : icc_4 B s A, Bounded 1 (mvPolynomialIcc (γ := γ) f) := fun _ => boundedDegreeMvPolynomial _
  have w : ∀ f : icc_4 B s A, Bounded 1 (mvPolynomialIcc_3 (γ := γ) f) := fun _ => boundedDegreeMvPolynomial _
  have torZMod : ∀ f : icc_4 B s A, Bounded (2 * E) ((mvPolynomialIcc (γ := γ) f * mvPolynomialIcc_3 f) ^ (A + W + D₀ + 1)) := fun f =>
    boundedDegree_4 (boundedDegree_3 (u f) (w f)) hE
  have den : Bounded (2 * b * (l + 1) + 2 * E * n) (mvPolynomialIcc_4 𝓜 A l (A + W + D₀ + 1)) :=
    boundedDegree_3 (boundedDegree_4 dl le_rfl) (boundedDegreeMembership_3 _ torZMod hn)
  have cof : ∀ f j x y, Bounded (2 * b * (l + 1) + 2 * E * n + 1 * E + 1 * E)
      (mvPolynomialIcc_5 𝓜 A l (A + W + D₀ + 1) f j x y) := fun f j x y =>
    boundedDegree_3 (boundedDegree_3 (boundedDegree_3 (boundedDegree_4 dl (Nat.sub_le _ _))
      (boundedDegreeMembership_3 _ torZMod ((Finset.card_le_univ _).trans hn))) (boundedDegree_4 (u f) ((Nat.sub_le _ _).trans hE)))
      (boundedDegree_4 (w f) ((Nat.sub_le _ _).trans hE))
  have hb : 2 * b ≤ 4 ^ l * (2 * b) := Nat.le_mul_of_pos_left _ (by positivity)
  rw [arithmeticSubmoduleMatrix_32] at hg
  generalize 2 * b * (l + 1) + 2 * E * n = Z at den cof hg
  refine ⟨boundedDegree_8 den (by omega), boundedDegree_29 (supportEqAlgebraMap hW) (by omega),
    fun f => boundedDegree_29 (polynomialInProof_31 (cof _ _ _ _) (powZeroPolynomial (supportEqAlgebraMap (hOneIdentity_13 _)) l)) (by omega),
    ?_, ?_, ?_, ?_⟩
  · rintro f (a | _ | i)
    · exact boundedDegree_29 (polynomialInProof_31 (boundedDegree_3 (cof _ _ _ _) (w f)) (supportEqAlgebraMap (hOneIdentity_13 a))) (by omega)
    · exact boundedDegree_29 (polynomialInProof_9 (boundedDegree_3 den (w f))) (by omega)
    · have he := f.iccLe i
      have hε : f.inlEqOne ≤ 1 := by
        unfold icc_4.inlEqOne
        split_ifs <;> omega
      have hk : (f.addSubmonoidIffCoeff i + f.inlEqOne).toNat ≤ E := by omega
      exact boundedDegree_29 (polynomialInProof_31 (boundedDegree_3 (cof _ _ _ _) (boundedDegree_4 (u f) hk)) (supportEqAlgebraMap (hOneIdentity_13 _)))
        (by omega)
  · rintro f (_ | i)
    · exact ⟨Nat.zero_le _, fun _ => boundedDegreeMvPolynomial_3⟩
    · exact boundedDegree_29 (supportEqAlgebraMap (hOneIdentity_13 _)) (by omega)
  · rintro f (_ | i)
    · exact boundedDegree_29 effectiveFormPolynomial (by omega)
    · exact boundedDegree_29 (supportEqAlgebraMap (hmp _)) (by omega)
  · rintro f (_ | i)
    · exact boundedDegree_29 (polynomialInProof_9 (boundedDegree_3 den (u f))) (by omega)
    · have he := f.iccLe i
      have hk : (-f.addSubmonoidIffCoeff i).toNat ≤ E := by omega
      exact boundedDegree_29 (polynomialInProof_31 (boundedDegree_3 (cof _ _ _ _) (boundedDegree_4 (u f) hk)) effectiveFormPolynomial)
        (by omega)

theorem cardLePow_50 {b A' : ℕ} (hB : Fintype.card B ≤ b) (hs : s ≤ b) (hA : A ≤ A') :
    Fintype.card (icc_4 B s A) ≤ b * (3 * (2 * A' + 1) ^ b) := by
  have card : Fintype.card (Set.Icc (-(A : ℤ)) A) ≤ 2 * A' + 1 := by
    have h := Int.card_fintype_Icc_of_le (a := -(A : ℤ)) (b := A) (by omega)
    omega
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  exact Nat.mul_le_mul hB (Nat.mul_le_mul_left 3
    ((Nat.pow_le_pow_left card s).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hs)))

end Arithmetic.WittVectorMethod.ArithmeticCondition_3.NatDegreeXLeCoreTheory
