module
public import P.AbcRelativeForms.MinimalPolynomialModels.MonotoneConditionCondition
public import P.AbcRelativeForms.MinimalPolynomialModels.NatDegree

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic.WittVectorMethod.NumberFieldSide.FinrankBotMulRelfinrankEqSelfTheory
open Polynomial IntermediateField

section
open Polynomial IntermediateField

section Degrees

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem aLeFiniteDimensional (A : IntermediateField F K) [FiniteDimensional F A] (x : K)
    (p : K[X]) (hp : p.Monic) (hcoeff : ∀ k, p.coeff k ∈ A) (hx : p.eval x = 0) :
    ∃ B : IntermediateField F K, A ≤ B ∧ x ∈ B ∧ FiniteDimensional F B ∧
      Module.finrank F B ≤ Module.finrank F A * p.natDegree := by
  obtain ⟨p', hmapImpl, hdegImpl, hmonImpl⟩ := lifts_and_natDegree_eq_and_monic
    ((lifts_iff_coeff_lifts (f := algebraMap A K) p).2 fun k => ⟨⟨p.coeff k, hcoeff k⟩, rfl⟩) hp
  have hint : IsIntegral A x := ⟨p', hmonImpl, by rw [← eval_map, hmapImpl, hx]⟩
  let E : IntermediateField A K := A⟮x⟯
  have hle : A ≤ E.restrictScalars F := fun a ha => E.algebraMap_mem ⟨a, ha⟩
  have hE : extendScalars hle = E := IntermediateField.ext fun _ => Iff.rfl
  have h1 := finrank_bot_mul_relfinrank hle
  rw [relfinrank_eq_finrank_of_le hle, hE, adjoin.finrank hint] at h1
  have h2 : (minpoly A x).natDegree ≤ p.natDegree := by
    rw [← hdegImpl]
    exact natDegree_le_natDegree (minpoly.degree_le_of_ne_zero A x hmonImpl.ne_zero
      (by rw [aeval_def, ← eval_map, hmapImpl, hx]))
  have hpos : 0 < Module.finrank F (E.restrictScalars F) := by
    rw [← h1]
    exact Nat.mul_pos Module.finrank_pos (minpoly.natDegree_pos hint)
  refine ⟨E.restrictScalars F, hle, mem_adjoin_simple_self A x, Module.finite_of_finrank_pos hpos, ?_⟩
  rw [← h1]
  exact Nat.mul_le_mul_left _ h2

theorem evalLeFiniteDimensional (n : ℕ) :
    ∀ (m : ℕ) (A : IntermediateField F K) [FiniteDimensional F A] (x : Fin m → K) (p : Fin m → K[X]),
      (∀ k, (p k).Monic) → (∀ k j, (p k).coeff j ∈ A) → (∀ k, (p k).eval (x k) = 0) →
      (∀ k, (p k).natDegree ≤ n) →
      ∃ B : IntermediateField F K, A ≤ B ∧ (∀ k, x k ∈ B) ∧ FiniteDimensional F B ∧
        Module.finrank F B ≤ Module.finrank F A * n ^ m := by
  intro m
  induction m with
  | zero =>
    intro A _ x p _ _ _ _
    exact ⟨A, le_rfl, fun k => k.elim0, inferInstance, by rw [pow_zero, mul_one]⟩
  | succ m ih =>
    intro A _ x p hmonImpl hcoeff oneLeExpExp hdegImpl
    obtain ⟨B₁, hScale_10, hx₁, hSupportEqBy, hHcast_2⟩ :=
      aLeFiniteDimensional A (x 0) (p 0) (hmonImpl 0) (hcoeff 0) (oneLeExpExp 0)
    obtain ⟨B, hHrankSucc, hx, hfin, hrank⟩ := ih B₁ (fun k => x k.succ) (fun k => p k.succ)
      (fun k => hmonImpl _) (fun k j => hScale_10 (hcoeff _ j)) (fun k => oneLeExpExp _) fun k => hdegImpl _
    refine ⟨B, hScale_10.trans hHrankSucc, Fin.cases (hHrankSucc hx₁) hx, hfin, hrank.trans ?_⟩
    calc Module.finrank F B₁ * n ^ m ≤ Module.finrank F A * n * n ^ m :=
          Nat.mul_le_mul_right _ (hHcast_2.trans (Nat.mul_le_mul_left _ (hdegImpl 0)))
      _ = Module.finrank F A * n ^ (m + 1) := by ring

end Degrees

theorem scaleRootsEqProd {R ι : Type} [CommRing R] [IsDomain R] (s : Finset ι) (z : ι → R)
    (g : R) : (∏ i ∈ s, (X - C (z i))).scaleRoots g = ∏ i ∈ s, (X - C (z i * g)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [one_scaleRoots]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_scaleRoots_of_noZeroDivisors, ih,
      X_sub_C_scaleRoots]

end

def arithmeticSubmoduleMatrix_37 (b : ℕ) : ℕ := b ^ (3 * b) + b ^ 2 + 5 * b + 2

def rangeInProof_84 (G : ℕ → ℕ) (c : ℕ) : ℕ := ∑ k ∈ Finset.range (c + 1), G k

def rangeInProof_45 (G₁ : ℕ → ℕ) (b : ℕ) : ℕ := rangeInProof_84 G₁ (arithmeticSubmoduleMatrix_37 b) + arithmeticSubmoduleMatrix_37 b

theorem monotoneRange_5 (G : ℕ → ℕ) : Monotone (rangeInProof_84 G) := fun a c h =>
  Finset.sum_le_sum_of_subset fun k hk =>
    Finset.mem_range.2 ((Finset.mem_range.1 hk).trans_le (Nat.succ_le_succ h))

theorem rangeBound_30 (G : ℕ → ℕ) (c : ℕ) : G c ≤ rangeInProof_84 G c :=
  Finset.single_le_sum (f := G) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ c)

theorem supportCoeffLeNatAbs_4 {σ : Type} (n : ℤ) : supportCoeff (MvPolynomial.C n : MvPolynomial σ ℤ) = n.natAbs := by
  classical
  rw [supportCoeff, Finset.sum_eq_single (0 : σ →₀ ℕ)]
  · rw [MvPolynomial.coeff_C, ite_cond_eq_true _ _ (eq_self 0)]
  · intro m _ hm
    rw [MvPolynomial.coeff_C, ite_cond_eq_false _ _ (eq_false (Ne.symm hm))]
    rfl
  · intro h0
    rw [not_not.1 (MvPolynomial.mem_support_iff.not.1 h0)]
    rfl

theorem supportCoeffEqOne_2 {σ : Type} (j : σ) : supportCoeff (MvPolynomial.X j : MvPolynomial σ ℤ) = 1 := by
  classical
  simp [supportCoeff, MvPolynomial.X, MvPolynomial.support_monomial]

section House

variable {s : ℕ} (hH : MaxDerivationCondition) {X : ℕ} (hX : 2 ≤ X)
include hH hX

theorem mvPolynomialTotalDegreeC {a : ℕ} {n : ℤ} (hn : n.natAbs ≤ X ^ a) : DerivationMvPolynomialCondition X a (n : integralClosureIntermediateField s) := by
  have h := (hH s X a a 0 0 hX).2.2.2.2.1 (MvPolynomial.C n)
    ⟨by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _, by rw [supportCoeffLeNatAbs_4]; exact hn⟩
  rwa [eq_intCast, map_intCast] at h

theorem derivationMvPolynomial_8 (j : Fin s) : DerivationMvPolynomialCondition X 1 (derivationInProof_4 (MvPolynomial.X j) : integralClosureIntermediateField s) :=
  (hH s X 1 1 0 0 hX).2.2.2.2.1 _ ⟨(MvPolynomial.totalDegree_X j).le, by
    rw [supportCoeffEqOne_2, pow_one]; omega⟩

theorem lmulInProof {a c : ℕ} {y : integralClosureIntermediateField s} (h : DerivationMvPolynomialCondition X a y) (hac : a ≤ c) : DerivationMvPolynomialCondition X c y :=
  (hH s X a c y y hX).1 h hac

theorem cardMembership_27 {ι : Type} (t : Finset ι) (f : ι → integralClosureIntermediateField s) {a : ℕ}
    (h : ∀ i ∈ t, DerivationMvPolynomialCondition X a (f i)) : DerivationMvPolynomialCondition X (a + t.card) (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using mvPolynomialTotalDegreeC (s := s) hH hX (a := a) (n := 0) (by simp)
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    have h3 := (hH s X a (a + t.card) (f i) (∑ j ∈ t, f j) hX).2.2.1 (h i (Finset.mem_insert_self i t))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    rwa [max_eq_right (Nat.le_add_right a _), add_assoc] at h3

theorem lmulInProof_2 {a c : ℕ} {y y' : integralClosureIntermediateField s} (h : DerivationMvPolynomialCondition X a y) (h' : DerivationMvPolynomialCondition X c y') :
    DerivationMvPolynomialCondition X (a + c) (y * y') :=
  (hH s X a c y y' hX).2.2.2.1 h h'

end House

theorem polynomialIdentity_17 {R : Type} [CommRing R] {d : ℕ} (c : Fin d → R) (k : ℕ) :
    (X ^ d + ∑ l : Fin d, C (c l) * X ^ (l : ℕ)).coeff k =
      if h : k < d then c ⟨k, h⟩ else if k = d then 1 else 0 := by
  classical
  rw [coeff_add, coeff_X_pow, finset_sum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases h : k < d
  · rw [dif_pos h, if_neg h.ne, zero_add, Finset.sum_eq_single ⟨k, h⟩]
    · simp
    · intro l _ hl
      rw [ite_eq_right_iff]
      intro existsDenCast
      exact absurd (Fin.ext existsDenCast.symm) hl
    · simp
  · rw [dif_neg h, Finset.sum_eq_zero fun l _ => by
      rw [ite_eq_right_iff]; intro existsDenCast; exact absurd (existsDenCast ▸ l.2) h, add_zero]

theorem monicEqD_3 {R : Type} [CommRing R] [Nontrivial R] {d : ℕ} (c : Fin d → R) :
    (X ^ d + ∑ l : Fin d, C (c l) * X ^ (l : ℕ)).Monic ∧
      (X ^ d + ∑ l : Fin d, C (c l) * X ^ (l : ℕ)).natDegree = d := by
  have h := degree_sum_fin_lt c
  refine ⟨monic_X_pow_add h, ?_⟩
  rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

theorem algebraMapEqZero_25 {s : ℕ} {p : Polynomial (integralClosureIntermediateField s)} {z : integralClosureIntermediateField s} (h : p.IsRoot z) :
    (p.map (algebraMap (integralClosureIntermediateField s) (algebraicClosureIntegralClosure s))).eval (z : algebraicClosureIntegralClosure s) = 0 := by
  rw [eval_map, show (z : algebraicClosureIntegralClosure s) = algebraMap (integralClosureIntermediateField s) (algebraicClosureIntegralClosure s) z from rfl, eval₂_at_apply,
    h.eq_zero, map_zero]

theorem isRootInProof_7 {R : Type} [CommRing R] {n : ℕ} (y : Fin n → R) (i : Fin n) :
    (∏ j, (X - C (y j))).IsRoot (y i) := by
  rw [IsRoot, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem sumIdentity_815 {R ι κ : Type} [CommRing R] [Fintype ι] [Fintype κ] [DecidableEq ι]
    {M : Matrix ι κ ℤ} {N : Matrix κ ι ℤ} (h : M * N = 1) (l m : ι) :
    ∑ o, (M l o : R) * (N o m : R) = if l = m then 1 else 0 := by
  have h' := congrArg (fun P : Matrix ι ι ℤ => ((P l m : ℤ) : R)) h
  simp only [Matrix.mul_apply, Matrix.one_apply, Int.cast_sum, Int.cast_mul] at h'
  rw [h']
  split_ifs <;> simp

section ValuationValuationSubringIsLocalData

variable {H b s r d : ℕ} {a : Fin d → ℚ}

def elimScale (S : MvPolynomialSmallAevalIsLeftData H b s r a) : Fin s ⊕ Fin r → ℤ := Sum.elim (fun _ => S.scale) fun _ => 1

def elimDerivation (w : Fin r → integralClosureIntermediateField s) : Fin s ⊕ Fin r → integralClosureIntermediateField s :=
  Sum.elim (fun j => derivationInProof_4 (MvPolynomial.X j)) w

def elimScaleElimDerivation (S : MvPolynomialSmallAevalIsLeftData H b s r a) (w : Fin r → integralClosureIntermediateField s) (l : Fin d) : integralClosureIntermediateField s :=
  ∑ o, ((elimScale S o * S.right l o : ℤ) : integralClosureIntermediateField s) * elimDerivation w o

def scaleInProof_4 (S : MvPolynomialSmallAevalIsLeftData H b s r a) (w : Fin r → integralClosureIntermediateField s) (l : Fin d) : integralClosureIntermediateField s :=
  ((S.scale ^ (d - 1 - l) : ℤ) : integralClosureIntermediateField s) * elimScaleElimDerivation S w l

def polynomialInProof_94 (S : MvPolynomialSmallAevalIsLeftData H b s r a) (w : Fin r → integralClosureIntermediateField s) : Polynomial (integralClosureIntermediateField s) :=
  X ^ d + ∑ l : Fin d, C (scaleInProof_4 S w l) * X ^ (l : ℕ)

theorem scaleIdentity (S : MvPolynomialSmallAevalIsLeftData H b s r a) (w : Fin r → integralClosureIntermediateField s) (χ : integralClosureIntermediateField s →+* ℂ)
    (hχ : ∀ j, χ (derivationInProof_4 (MvPolynomial.X j)) = (S.imLmEqReLm j : ℂ))
    (hw : ∀ i, χ (w i) = algebraMap ℚ ℂ (S.scale * ∑ l, (S.left (.inr i) l : ℚ) * a l)) (l : Fin d) :
    χ (elimScaleElimDerivation S w l) = S.scale * (a l : ℂ) := by
  have hg : ∀ o, (elimScale S o : ℂ) * χ (elimDerivation w o) =
      S.scale * ∑ m, (S.left o m : ℂ) * (a m : ℂ) := by
    rintro (j | i)
    · simp [elimScale, elimDerivation, hχ, MvPolynomialSmallAevalIsLeftData.imLmEqReLm]
    · simp [elimScale, elimDerivation, hw]
  rw [elimScaleElimDerivation, map_sum]
  simp_rw [map_mul, map_intCast]
  calc ∑ o, ((elimScale S o * S.right l o : ℤ) : ℂ) * χ (elimDerivation w o)
      = ∑ o, (S.right l o : ℂ) * (S.scale * ∑ m, (S.left o m : ℂ) * (a m : ℂ)) := by
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [← hg o]
        push_cast
        ring
    _ = S.scale * ∑ m, (∑ o, (S.right l o : ℂ) * (S.left o m : ℂ)) * (a m : ℂ) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun o _ => by ring
    _ = S.scale * (a l : ℂ) := by
        simp_rw [sumIdentity_815 (R := ℂ) S.inv.2.1]
        simp

theorem inlEqScale (S : MvPolynomialSmallAevalIsLeftData H b s r a) (w : Fin r → integralClosureIntermediateField s) (j : Fin s) :
    ∑ l, (S.left (.inl j) l : integralClosureIntermediateField s) * elimScaleElimDerivation S w l = S.scale * derivationInProof_4 (MvPolynomial.X j) := by
  classical
  simp_rw [elimScaleElimDerivation, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc ∑ o, ∑ l, (S.left (.inl j) l : integralClosureIntermediateField s) * (((elimScale S o * S.right l o : ℤ) : integralClosureIntermediateField s) *
        elimDerivation w o)
      = ∑ o, (elimScale S o : integralClosureIntermediateField s) * (∑ l, (S.left (.inl j) l : integralClosureIntermediateField s) * (S.right l o : integralClosureIntermediateField s)) *
          elimDerivation w o := by
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        push_cast
        ring
    _ = S.scale * derivationInProof_4 (MvPolynomial.X j) := by
        simp_rw [sumIdentity_815 (R := integralClosureIntermediateField s) S.inv.1]
        simp [elimScale, elimDerivation]

theorem polynomialEqAlgebraMap_4 (S : MvPolynomialSmallAevalIsLeftData H b s r a) (w : Fin r → integralClosureIntermediateField s) (χ : integralClosureIntermediateField s →+* ℂ)
    (hχ : ∀ j, χ (derivationInProof_4 (MvPolynomial.X j)) = (S.imLmEqReLm j : ℂ))
    (hw : ∀ i, χ (w i) = algebraMap ℚ ℂ (S.scale * ∑ l, (S.left (.inr i) l : ℚ) * a l))
    (p : Polynomial ℚ) (hp : p.Monic) (hpd : p.natDegree = d) (hpa : ∀ l : Fin d, p.coeff l = a l) :
    (polynomialInProof_94 S w).map χ = (p.map (algebraMap ℚ ℂ)).scaleRoots (S.scale : ℂ) := by
  have hdegImpl : (p.map (algebraMap ℚ ℂ)).natDegree = d := by
    rw [natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective, hpd]
  ext k
  rw [coeff_map, polynomialInProof_94, polynomialIdentity_17, coeff_scaleRoots, hdegImpl, coeff_map]
  by_cases hk : k < d
  · rw [dif_pos hk, scaleInProof_4, map_mul, map_intCast, scaleIdentity S w χ hχ hw,
      hpa ⟨k, hk⟩, show d - k = d - 1 - k + 1 by omega]
    simp only [eq_ratCast]
    push_cast
    ring
  · rw [dif_neg hk]
    by_cases factorialInProof_2 : k = d
    · have h1 : p.coeff k = 1 := by rw [factorialInProof_2, ← hpd]; exact hp.coeff_natDegree
      rw [ite_cond_eq_true _ _ (eq_true factorialInProof_2), h1, factorialInProof_2, Nat.sub_self]
      simp
    · rw [ite_cond_eq_false _ _ (eq_false factorialInProof_2), map_zero,
        coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k)]
      simp

end ValuationValuationSubringIsLocalData

theorem powBoundInProof_1122 (b : ℕ) : b ^ (3 * b) ≤ arithmeticSubmoduleMatrix_37 b := by
  unfold arithmeticSubmoduleMatrix_37
  omega

theorem addBound_718 (b : ℕ) : b * b + (4 * b + 1) + 1 ≤ arithmeticSubmoduleMatrix_37 b := by
  unfold arithmeticSubmoduleMatrix_37
  nlinarith [Nat.zero_le (b ^ (3 * b))]

theorem mvPolynomialEqDerivation {H b s r d : ℕ} {a : Fin d → ℚ} (S : MvPolynomialSmallAevalIsLeftData H b s r a)
    (w : Fin r → integralClosureIntermediateField s) (y : Fin d → integralClosureIntermediateField s) (hqyImpl : polynomialInProof_94 S w = ∏ i, (X - C (y i))) (j : Fin s) :
    ∃ P : MvPolynomial (Fin d) ℤ, MvPolynomial.aeval (fun i => (y i : algebraicClosureIntegralClosure s) / S.scale) P =
      ((derivationInProof_4 (MvPolynomial.X j) : integralClosureIntermediateField s) : algebraicClosureIntegralClosure s) := by
  classical
  have hinj : Function.Injective (algebraMap (mvPolynomialFractionRing_2 s) (algebraicClosureIntegralClosure s)) := by
    rw [IsScalarTower.algebraMap_eq (mvPolynomialFractionRing_2 s) (fractionRingAlgebraicClosure s) (algebraicClosureIntegralClosure s)]
    exact (algebraMap (fractionRingAlgebraicClosure s) (algebraicClosureIntegralClosure s)).injective.comp (IsFractionRing.injective _ _)
  have hscImpl : (S.scale : algebraicClosureIntegralClosure s) ≠ 0 := by
    rw [← map_intCast (algebraMap (mvPolynomialFractionRing_2 s) (algebraicClosureIntegralClosure s))]
    exact (map_ne_zero_iff _ hinj).2 (Int.cast_ne_zero.2 S.hScaleDistinct.1)
  have hNatDegreeStrictBound := (monicEqD_3 (scaleInProof_4 S w)).2
  set xs : Fin d → algebraicClosureIntegralClosure s := fun i => (y i : algebraicClosureIntegralClosure s) / S.scale with hxs
  have hprodImpl : ∏ i, (X - C (xs i)) =
      ((polynomialInProof_94 S w).map (algebraMap (integralClosureIntermediateField s) (algebraicClosureIntegralClosure s))).scaleRoots (S.scale : algebraicClosureIntegralClosure s)⁻¹ := by
    rw [hqyImpl, Polynomial.map_prod]
    simp only [Polynomial.map_sub, map_X, map_C]
    rw [scaleRootsEqProd]
    simp only [hxs, div_eq_mul_inv]
    rfl
  have hnd : ((polynomialInProof_94 S w).map (algebraMap (integralClosureIntermediateField s) (algebraicClosureIntegralClosure s))).natDegree = d := by
    rw [natDegree_map_eq_of_injective (f := algebraMap (integralClosureIntermediateField s) (algebraicClosureIntegralClosure s)) Subtype.val_injective]
    exact hNatDegreeStrictBound
  have hcoeff : ∀ l : Fin d, (∏ i, (X - C (xs i))).coeff l =
      algebraMap (integralClosureIntermediateField s) (algebraicClosureIntegralClosure s) (elimScaleElimDerivation S w l) / S.scale := by
    intro l
    rw [hprodImpl, coeff_scaleRoots, hnd, coeff_map, polynomialInProof_94, polynomialIdentity_17, dif_pos l.2,
      scaleInProof_4, map_mul, map_intCast, show d - (l : ℕ) = d - 1 - l + 1 by omega]
    push_cast
    rw [inv_pow, pow_succ]
    have hm : (S.scale : algebraicClosureIntegralClosure s) ^ (d - 1 - (l : ℕ)) ≠ 0 := pow_ne_zero _ hscImpl
    field_simp
  have hCoeffIdentity_53 : ∀ l : Fin d, (∏ i, (X - C (xs i))).coeff l =
      (-1) ^ (d - l) * MvPolynomial.aeval xs (MvPolynomial.esymm (Fin d) ℤ (d - l)) := by
    intro l
    have h1 : ∏ i, (X - C (xs i)) = ((Finset.univ.val.map xs).map fun t => X - C t).prod := by
      rw [Multiset.map_map]
      rfl
    have hcard : Multiset.card (Finset.univ.val.map xs) = d := by simp
    rw [h1, Multiset.prod_X_sub_C_coeff _ (by rw [hcard]; exact l.2.le), hcard,
      MvPolynomial.aeval_esymm_eq_multiset_esymm]
  refine ⟨∑ l : Fin d, MvPolynomial.C (S.left (.inl j) l) *
    ((-1) ^ (d - l) * MvPolynomial.esymm (Fin d) ℤ (d - l)), ?_⟩
  rw [map_sum]
  calc ∑ l, MvPolynomial.aeval xs (MvPolynomial.C (S.left (.inl j) l) *
        ((-1) ^ (d - l) * MvPolynomial.esymm (Fin d) ℤ (d - l)))
      = ∑ l, (S.left (.inl j) l : algebraicClosureIntegralClosure s) *
          (algebraMap (integralClosureIntermediateField s) (algebraicClosureIntegralClosure s) (elimScaleElimDerivation S w l) / S.scale) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul, MvPolynomial.aeval_C, map_mul, map_pow, map_neg, map_one, ← hCoeffIdentity_53, hcoeff,
          eq_intCast]
    _ = algebraMap (integralClosureIntermediateField s) (algebraicClosureIntegralClosure s) (∑ l, (S.left (.inl j) l : integralClosureIntermediateField s) * elimScaleElimDerivation S w l) /
          S.scale := by
        rw [map_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul, map_intCast, mul_div_assoc]
    _ = ((derivationInProof_4 (MvPolynomial.X j) : integralClosureIntermediateField s) : algebraicClosureIntegralClosure s) := by
        rw [inlEqScale, map_mul, map_intCast]
        field_simp
        rfl

theorem oneLePowTransLe (scaleInProof_5 : NumberFieldFinrankCondition_61) (hEvalGtElim : DerivationMvPolynomialCondition_3) (hH : MaxDerivationCondition)
    (hR : PolynomialMonicCondition_3) (hRs : PolynomialMonicCondition_4) {G₁ : ℕ → ℕ}
    (hpreimageSub : ∀ G, Monotone G → (∀ b, G₁ b ≤ G b) → FinrankAdjoinCondition G) {G : ℕ → ℕ}
    (hG : ∀ b, rangeInProof_45 G₁ b ≤ G b) : NumberFieldLmulCharpolyCondition G := by
  intro N b s r d F _ _ x₀ S σ hd hsr hd0Impl hN hdb
  classical
  have eqnsInProof_3 : 1 ≤ N ^ b := Nat.one_le_pow _ _ (by omega)
  have hb : 1 ≤ b := hd0Impl.trans_le hdb
  have hbG : arithmeticSubmoduleMatrix_37 b ≤ G b := (Nat.le_add_left _ _).trans (hG b)
  obtain ⟨χ, hχ⟩ := hEvalGtElim s fun j => ((S.imLmEqReLm j : ℚ) : ℂ)
  have hNormIdentity_6 : χ.comp derivationInProof_4 = (algebraMap ℚ ℂ).comp
      (MvPolynomial.aeval fun j => ∑ l, (S.left (.inl j) l : ℚ) * lmulCharpoly d x₀ l).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun n => ?_) (fun j => ?_)
    · simp only [RingHom.comp_apply, eq_intCast MvPolynomial.C n, map_intCast]
    · rw [RingHom.comp_apply, hχ j, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_X, eq_ratCast]
      rfl
  have hw : ∀ i : Fin r, ∃ w : integralClosureIntermediateField s, ((S.eqn i).map derivationInProof_4).IsRoot w ∧
      χ w = algebraMap ℚ ℂ (S.scale * ∑ l, (S.left (.inr i) l : ℚ) * lmulCharpoly d x₀ l) := by
    intro i
    refine natDegreeInProof s _ χ _ ((S.eqnMonic i).1.map _) ?_
    rw [IsRoot, Polynomial.map_map, eval_map, hNormIdentity_6, ← hom_eval₂, (S.eqnMonic i).2.2, map_zero]
  choose w scaleInProof_9 scaleInProof_8 using hw
  have hwH : ∀ i, DerivationMvPolynomialCondition N (b + 1) (w i) := fun i =>
    hR N b s _ (w i) hN ((S.eqnMonic i).1.map _)
      (fun k => by rw [coeff_map]; exact (hH s N b b 0 0 hN).2.2.2.2.1 _ ((S.eqnMonic i).2.1.2 k))
      (scaleInProof_9 i)
  obtain ⟨hqm, hNatDegreeStrictBound⟩ : (polynomialInProof_94 S w).Monic ∧ (polynomialInProof_94 S w).natDegree = d :=
    monicEqD_3 (scaleInProof_4 S w)
  have hmapImpl : (polynomialInProof_94 S w).map χ = ∏ i, (X - C ((S.scale : ℂ) * σ i x₀)) := by
    rw [polynomialEqAlgebraMap_4 S w χ hχ scaleInProof_8 _ (LinearMap.charpoly_monic _)
      (by rw [LinearMap.charpoly_natDegree, hd]) (fun l => rfl), scaleInProof_5 F σ x₀ hd,
      scaleRootsEqProd]
    exact Finset.prod_congr rfl fun i _ => by rw [mul_comm]
  obtain ⟨y, hqyImpl, hScale_3⟩ := hRs s d (polynomialInProof_94 S w) χ (fun i => S.scale * σ i x₀) hqm hmapImpl
  have hMulEqMulNonneg : ∀ o, DerivationMvPolynomialCondition N (b + 1) (elimDerivation w o) := by
    rintro (j | i)
    · exact lmulInProof hH hN (derivationMvPolynomial_8 hH hN j) (by omega)
    · exact hwH i
  have hwt : ∀ o l, (elimScale S o * S.right l o).natAbs ≤ N ^ (2 * b) := by
    intro o l
    rw [Int.natAbs_mul, two_mul, pow_add]
    refine Nat.mul_le_mul ?_ (S.inv.2.2.2 l o)
    rcases o with j | i
    · simpa [elimScale] using S.hScaleDistinct.2
    · simpa [elimScale] using eqnsInProof_3
  have hCLeH : ∀ l, DerivationMvPolynomialCondition N (3 * b + 1 + d) (elimScaleElimDerivation S w l) := by
    intro l
    have h := cardMembership_27 hH hN Finset.univ
      (fun o => ((elimScale S o * S.right l o : ℤ) : integralClosureIntermediateField s) * elimDerivation w o) (a := 2 * b + (b + 1))
      fun o _ => lmulInProof_2 hH hN (mvPolynomialTotalDegreeC hH hN (hwt o l)) (hMulEqMulNonneg o)
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hsr] at h
    exact lmulInProof hH hN h (by omega)
  have hMvPolynomialDivisibility : ∀ l, DerivationMvPolynomialCondition N (b * b + (4 * b + 1)) (scaleInProof_4 S w l) := by
    intro l
    refine lmulInProof_2 hH hN (mvPolynomialTotalDegreeC hH hN ?_) (lmulInProof hH hN (hCLeH l) (by omega))
    rw [Int.natAbs_pow]
    calc S.scale.natAbs ^ (d - 1 - (l : ℕ)) ≤ (N ^ b) ^ (d - 1 - (l : ℕ)) :=
          Nat.pow_le_pow_left S.hScaleDistinct.2 _
      _ ≤ (N ^ b) ^ b := Nat.pow_le_pow_right eqnsInProof_3 (by omega)
      _ = N ^ (b * b) := by rw [← pow_mul]
  have hqcH : ∀ k, DerivationMvPolynomialCondition N (b * b + (4 * b + 1)) ((polynomialInProof_94 S w).coeff k) := by
    intro k
    rw [polynomialInProof_94, polynomialIdentity_17]
    split_ifs
    · exact hMvPolynomialDivisibility _
    · simpa using mvPolynomialTotalDegreeC hH hN (s := s) (a := b * b + (4 * b + 1)) (n := 1)
        (by simpa using Nat.one_le_pow _ _ (by omega))
    · simpa using mvPolynomialTotalDegreeC hH hN (s := s) (a := b * b + (4 * b + 1)) (n := 0) (by simp)
  have fractionInProof : ∀ i, DerivationMvPolynomialCondition N (b * b + (4 * b + 1) + 1) (y i) := fun i =>
    hR N _ s _ (y i) hN hqm hqcH (by rw [hqyImpl]; exact isRootInProof_7 y i)
  have hn0Impl : d.factorial ≠ 0 := Nat.factorial_ne_zero d
  obtain ⟨ζ, hIsAlgClosedExistsRoot, hDown⟩ := natDegreeInProof s (X ^ d.factorial - C 1 : Polynomial (integralClosureIntermediateField s)) χ
    (Complex.exp (2 * Real.pi * Complex.I / d.factorial)) (monic_X_pow_sub_C 1 hn0Impl) (by
      rw [IsRoot, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, map_one, eval_sub, eval_pow,
        eval_X, eval_C, (Complex.isPrimitiveRoot_exp _ hn0Impl).pow_eq_one, sub_self])
  have hFactorialIdentity_14 : ζ ^ d.factorial = 1 := by
    have h := hIsAlgClosedExistsRoot
    rw [IsRoot, eval_sub, eval_pow, eval_X, eval_C] at h
    exact sub_eq_zero.1 h
  have h01Impl : ∀ n : ℤ, n.natAbs ≤ 1 → DerivationMvPolynomialCondition N 0 (n : integralClosureIntermediateField s) := fun n hn =>
    mvPolynomialTotalDegreeC hH hN (by simpa using hn)
  have cardInProof_140 : DerivationMvPolynomialCondition N 1 ζ := hR N 0 s _ ζ hN (monic_X_pow_sub_C 1 hn0Impl) (fun k => by
      rw [coeff_sub, coeff_X_pow, coeff_C]
      split_ifs
      all_goals first
        | simpa using h01Impl 0 (by simp)
        | simpa using h01Impl 1 (by simp)
        | simpa using h01Impl (-1) (by simp)) hIsAlgClosedExistsRoot
  obtain ⟨A₁, -, hScale_14, hSupportEqBy, hHcast_2⟩ := evalLeFiniteDimensional b r
    (⊥ : IntermediateField (fractionRingAlgebraicClosure s) (algebraicClosureIntegralClosure s)) (fun i => (w i : algebraicClosureIntegralClosure s))
    (fun i => (S.eqn i).map (algebraMap (mvPolynomialFractionRing_2 s) (algebraicClosureIntegralClosure s))) (fun i => (S.eqnMonic i).1.map _)
    (fun i k => by
      rw [coeff_map, IsScalarTower.algebraMap_apply (mvPolynomialFractionRing_2 s) (fractionRingAlgebraicClosure s) (algebraicClosureIntegralClosure s)]
      exact IntermediateField.algebraMap_mem _ _)
    (fun i => by
      rw [IsScalarTower.algebraMap_eq (mvPolynomialFractionRing_2 s) (integralClosureIntermediateField s) (algebraicClosureIntegralClosure s), ← Polynomial.map_map]
      exact algebraMapEqZero_25 (scaleInProof_9 i))
    (fun i => natDegree_map_le.trans (S.eqnMonic i).2.1.1)
  haveI := hSupportEqBy
  obtain ⟨A₂, hInlInrIdentity_4, hScale_15, hSMembershipIdentity, hScale_18⟩ := aLeFiniteDimensional A₁ (ζ : algebraicClosureIntegralClosure s)
    (X ^ d.factorial - C 1) (monic_X_pow_sub_C 1 hn0Impl)
    (fun k => by
      rw [coeff_sub, coeff_X_pow, coeff_C]
      exact A₁.sub_mem (by split_ifs <;> simp) (by split_ifs <;> simp))
    (by
      have h := congrArg Subtype.val hFactorialIdentity_14
      push_cast at h
      rw [eval_sub, eval_pow, eval_X, eval_C, h, sub_self])
  haveI := hSMembershipIdentity
  have hT : ∀ P : mvPolynomialFractionRing_2 s, ((derivationInProof_4 P : integralClosureIntermediateField s) : algebraicClosureIntegralClosure s) =
      algebraMap (fractionRingAlgebraicClosure s) (algebraicClosureIntegralClosure s) (algebraMap (mvPolynomialFractionRing_2 s) (fractionRingAlgebraicClosure s) P) := fun P =>
    (IsScalarTower.algebraMap_apply (mvPolynomialFractionRing_2 s) (integralClosureIntermediateField s) (algebraicClosureIntegralClosure s) P).symm.trans
      (IsScalarTower.algebraMap_apply (mvPolynomialFractionRing_2 s) (fractionRingAlgebraicClosure s) (algebraicClosureIntegralClosure s) P)
  have hElimDerivationEqBy : ∀ o, (elimDerivation w o : algebraicClosureIntegralClosure s) ∈ A₂ := by
    rintro (j | i)
    · show ((derivationInProof_4 (MvPolynomial.X j) : integralClosureIntermediateField s) : algebraicClosureIntegralClosure s) ∈ A₂
      rw [hT]
      exact A₂.algebraMap_mem _
    · exact hInlInrIdentity_4 (hScale_14 i)
  have hPolynomialEqBy_6 : ∀ k, ((polynomialInProof_94 S w).map (algebraMap (integralClosureIntermediateField s) (algebraicClosureIntegralClosure s))).coeff k ∈ A₂ := by
    intro k
    rw [coeff_map, polynomialInProof_94, polynomialIdentity_17]
    split_ifs
    · rw [scaleInProof_4, elimScaleElimDerivation, map_mul, map_intCast, map_sum]
      refine A₂.mul_mem (intCast_mem A₂ _) (A₂.sum_mem fun o _ => ?_)
      rw [map_mul, map_intCast]
      exact A₂.mul_mem (intCast_mem A₂ _) (hElimDerivationEqBy o)
    · rw [map_one]
      exact A₂.one_mem
    · rw [map_zero]
      exact A₂.zero_mem
  obtain ⟨A₃, hScale_8, hScale_19, hScale_13, hScale_17⟩ := evalLeFiniteDimensional d d A₂
    (fun i => (y i : algebraicClosureIntegralClosure s)) (fun _ => (polynomialInProof_94 S w).map (algebraMap (integralClosureIntermediateField s) (algebraicClosureIntegralClosure s)))
    (fun _ => hqm.map _) (fun _ => hPolynomialEqBy_6)
    (fun i => algebraMapEqZero_25 (by rw [hqyImpl]; exact isRootInProof_7 y i))
    (fun _ => natDegree_map_le.trans hNatDegreeStrictBound.le)
  have hfinalImpl : Module.finrank (fractionRingAlgebraicClosure s) A₃ ≤ b ^ (3 * b) := by
    rw [IntermediateField.finrank_bot, one_mul] at hHcast_2
    rw [natDegree_X_pow_sub_C] at hScale_18
    calc Module.finrank (fractionRingAlgebraicClosure s) A₃ ≤ b ^ r * d.factorial * d ^ d :=
          hScale_17.trans (Nat.mul_le_mul_right _ (hScale_18.trans (Nat.mul_le_mul_right _ hHcast_2)))
      _ ≤ b ^ b * b ^ b * b ^ b := by
          refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right hb (by omega)) ?_) ?_
          · exact (Nat.factorial_le_pow d).trans
              ((Nat.pow_le_pow_left hdb d).trans (Nat.pow_le_pow_right hb hdb))
          · exact (Nat.pow_le_pow_left hdb d).trans (Nat.pow_le_pow_right hb hdb)
      _ = b ^ (3 * b) := by ring
  let g : Fin (d + 1) → integralClosureIntermediateField s := Fin.cases ζ y
  have hByIdentity_789 : ∀ k, (g k : algebraicClosureIntegralClosure s) ∈ A₃ := by
    intro k
    refine Fin.cases ?_ (fun i => ?_) k
    · exact hScale_8 hScale_15
    · exact hScale_19 i
  have hadj : Module.finrank (fractionRingAlgebraicClosure s) (adjoin (fractionRingAlgebraicClosure s) (Set.range fun k => (g k : algebraicClosureIntegralClosure s))) ≤
      arithmeticSubmoduleMatrix_37 b := by
    haveI := hScale_13
    refine (IntermediateField.finrank_le_of_le_right (adjoin_le_iff.2 ?_)).trans
      (hfinalImpl.trans (powBoundInProof_1122 b))
    rintro _ ⟨k, rfl⟩
    exact hByIdentity_789 k
  have hByIdentity_399 : ∀ k, DerivationMvPolynomialCondition N (arithmeticSubmoduleMatrix_37 b) (g k) := by
    intro k
    refine Fin.cases ?_ (fun i => ?_) k
    · exact lmulInProof hH hN cardInProof_140 (by have := addBound_718 b; omega)
    · exact lmulInProof hH hN (fractionInProof i) (addBound_718 b)
  obtain ⟨Θ, hHpreimageSubRange, hFramesMonotone_2, hFramesMonotone⟩ := hpreimageSub (rangeInProof_84 G₁) (monotoneRange_5 G₁)
    (rangeBound_30 G₁) N (arithmeticSubmoduleMatrix_37 b) s (d + 1) g hN
    (by have := addBound_718 b; nlinarith) hByIdentity_399 hadj
  refine ⟨{ Θ := Θ
            hΘ := ⟨lmulInProof hH hN hHpreimageSubRange ((Nat.le_add_right _ _).trans (hG b)), hFramesMonotone_2.trans hbG⟩
            χ := χ
            hχ := hχ
            g₀ := S.scale
            hg := ⟨S.hScaleDistinct.1, S.hScaleDistinct.2.trans (Nat.pow_le_pow_right (by omega)
              ((by have := addBound_718 b; nlinarith : b ≤ arithmeticSubmoduleMatrix_37 b).trans hbG))⟩
            y := y
            hy := fun i => ⟨hFramesMonotone i.succ, lmulInProof hH hN (fractionInProof i) ((addBound_718 b).trans hbG),
              hScale_3 i⟩
            ζ := ζ
            hζ := ⟨hFramesMonotone 0, hFactorialIdentity_14, by rw [hDown]; exact Complex.isPrimitiveRoot_exp _ hn0Impl⟩
            coords := mvPolynomialEqDerivation S w y hqyImpl }⟩

end Arithmetic.WittVectorMethod.NumberFieldSide.FinrankBotMulRelfinrankEqSelfTheory
