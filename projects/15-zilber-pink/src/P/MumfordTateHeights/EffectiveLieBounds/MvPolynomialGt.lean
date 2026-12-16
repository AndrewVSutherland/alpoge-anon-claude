import P.MumfordTateHeights.EffectiveLieBounds.MkIff
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.EffectiveLieBounds
open Matrix Complex SiegelModularVarieties NumberField
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast sInfAlg AlgImpl rtImpl IsSymmSubCondition LieTCondition SubValuationSubringCondition ArtinLSeriesCarrier SubNumberFieldCondition NumberFieldSubCondition submoduleField subInProof_28 ht submoduleInProof_3 NotInPrimeSubalgebraCondition IsAlgebraicValuationCondition MvPolynomialAevalCondition SubNumberFieldCondition_2 kroneckerMapTraceEnd ValuationCondition_3 DimFinrankCondition PrimrecConstCondition idealSpan_2)
open OptimalSubvarieties.ThetaValueBounds (SubmoduleMatrixCondition valuationLePow Ext PolynomialMonicCondition OnePointCenterInvariantCondition SubmoduleSubmonoidMatrixCondition NumberFieldFiniteDimensional MatrixSubmoduleMatrixCondition)
open OptimalSubvarieties.ThetaGaloisOrbits.G (matrixInProof_23 submoduleMatrixMembership vMembership_3 submoduleMatrixIff aMemU submoduleMatrixMembership_2 lieInProof_8 wMembership normalizerIffMul_2 ddImpl atTopElim pp ConeCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

def aevalIdentity_26 (x : ℂ) : ℝ := sInfAlg ![1, x]
section
variable (h0 : submoduleField) (k : snocLast) [NumberField k] {x y : ℂ}
include h0
theorem aevalIdentityEqHeight (x : k) : aevalIdentity_26 x = Height.logHeight₁ x / Module.finrank ℚ k :=
  ((h0.1 _ _).1 _ ⟨k, inferInstance, ![1, x], 1, one_ne_zero, Function.ne_iff.2 ⟨0, by simp⟩,
    fun i => by fin_cases i <;> simp, by
      rw [Height.logHeight_swap, Height.logHeight₁_eq_logHeight,
        div_mul_cancel₀ _ (Nat.cast_ne_zero.2 Module.finrank_pos.ne')]⟩).1
theorem aevalIdentityNonneg_2 (hx : x ∈ k) : 0 ≤ aevalIdentity_26 x :=
  (aevalIdentityEqHeight h0 k ⟨x, hx⟩).symm ▸ div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
theorem monoLeRfl_2 (hx : x ∈ k) (hy : y ∈ k) : aevalIdentity_26 (x * y) ≤ aevalIdentity_26 x + aevalIdentity_26 y := by
  rw [aevalIdentityEqHeight h0 k ⟨x, hx⟩, aevalIdentityEqHeight h0 k ⟨y, hy⟩, ← add_div]
  rw [show x * y = ((⟨x, hx⟩ * ⟨y, hy⟩ : k) : ℂ) from rfl, aevalIdentityEqHeight h0 k]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le _ _) (Nat.cast_nonneg _)
theorem aevalIdentityEqNatAbs (hx : x ∈ k) (n : ℤ) : aevalIdentity_26 (x ^ n) = n.natAbs * aevalIdentity_26 x := by
  rw [aevalIdentityEqHeight h0 k ⟨x, hx⟩, ← mul_div_assoc, ← Height.logHeight₁_zpow, ← aevalIdentityEqHeight h0 k]
  exact congrArg aevalIdentity_26 (map_zpow₀ (algebraMap k ℂ) ⟨x, hx⟩ n).symm
theorem natAbsInProof_3 (hx : x ∈ k) {n : ℤ} (n0 : n ≠ 0) : aevalIdentity_26 x ≤ aevalIdentity_26 (x ^ n) := by
  rw [aevalIdentityEqNatAbs h0 k hx]
  exact le_mul_of_one_le_left (aevalIdentityNonneg_2 h0 k hx) (Nat.one_le_cast.2 (Int.natAbs_pos.2 n0))
variable {k} {κ : Type} [Fintype κ]
theorem logIdentity_2 (y : κ → k) : ht y = ∑ i, aevalIdentity_26 (y i) := by simp only [ht, aevalIdentityEqHeight h0 k, Finset.sum_div]
theorem aevalIdentityBound_3 (y : κ → k) (i : κ) : aevalIdentity_26 (y i) ≤ ht y :=
  logIdentity_2 h0 y ▸ Finset.single_le_sum (f := fun i => aevalIdentity_26 (y i)) (fun j _ => aevalIdentityNonneg_2 h0 k (y j).2) (Finset.mem_univ i)
end

theorem aevalIdentity_13 {a : ℤ} (a0 : a ≠ 0) (b : ℂ) : ∃ S : Finset ℂ, S.card ≤ a.natAbs ∧ ∀ x, x ^ a = b → x ∈ S := by
  have key : ∀ (n : ℕ) (b : ℂ), 0 < n → ∃ S : Finset ℂ, S.card ≤ n ∧ ∀ x, x ^ n = b → x ∈ S := fun n b h =>
    ⟨(Polynomial.nthRoots n b).toFinset, (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots n b),
      fun x e => Multiset.mem_toFinset.2 ((Polynomial.mem_nthRoots h).2 e)⟩
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · simpa using key n b (by omega)
  · simpa [inv_eq_iff_eq_inv] using key n b⁻¹ (by omega)
theorem finiteDimensionalLeFinrank_4 (k : snocLast) [FiniteDimensional ℚ k] {a : ℤ} (a0 : a ≠ 0) {x : ℂ} (h : x ^ a ∈ k) : ∃ K : snocLast,
    FiniteDimensional ℚ K ∧ k ≤ K ∧ Module.finrank ℚ K ≤ Module.finrank ℚ k * a.natAbs ∧ x ∈ K := by
  classical
  obtain ⟨S, c, m⟩ := aevalIdentity_13 a0 (x ^ a)
  obtain ⟨K, a, b, d, e⟩ := pairEqBase k Unit (fun _ => x) (S.image fun y _ => y) fun σ hσ =>
    Finset.mem_image_of_mem (fun y (_ : Unit) => y) (m _ (by rw [← map_zpow₀, hσ _ h]))
  exact ⟨K, a, b, d.trans (Nat.mul_le_mul_left _ (Finset.card_image_le.trans c)), e ()⟩
theorem addEqMul (a b : ℂ) : ex (a + b) = ex a * ex b := by simp [ex, mul_add, exp_add]
theorem powEqMul_4 (a : ℂ) (n : ℤ) : ex (n * a) = ex a ^ n := by rw [ex, ex, ← exp_int_mul]; congr 1; ring
theorem valueNeZero (a : ℂ) : ex a ≠ 0 := exp_ne_zero _
theorem oneIdentity : ex 0 = 1 := by simp [ex]
theorem xIdentity_121 {x : ℂ} (h : x ≠ 0) : ∃ w, ex w = x :=
  ⟨log x / (2 * Real.pi * I), by rw [ex, mul_div_cancel₀ _ two_pi_I_ne_zero, exp_log h]⟩

def subalgebraInProof_77 {R : Type} [CommRing R] (f : PrimrecConstCondition r → R) : subalgebraInProof_3 r R := of fun i j =>
  if i = j then 2 * f ⟨(i, i), le_rfl⟩ else f ⟨(min i j, max i j), min_le_max⟩ - f ⟨(i, i), le_rfl⟩ - f ⟨(j, j), le_rfl⟩
theorem subalgebraIsSymm {R : Type} [CommRing R] (f : PrimrecConstCondition r → R) : (subalgebraInProof_77 f).IsSymm := IsSymm.ext fun i j => by
  by_cases e : i = j
  · rw [e]
  · simp only [subalgebraInProof_77, of_apply, if_neg e, if_neg (Ne.symm e), min_comm j, max_comm j]; ring
theorem subalgebraEqMul_2 {R : Type} [CommRing R] (f : PrimrecConstCondition r → R) (m : PrimrecConstCondition r) :
    (fun j => if j = m.1.1 ∨ j = m.1.2 then (1 : R) else 0) ⬝ᵥ subalgebraInProof_77 f *ᵥ (fun j => if j = m.1.1 ∨ j = m.1.2 then 1 else 0) =
      2 * f m := by
  obtain ⟨⟨i, j⟩, h⟩ := m
  rcases eq_or_ne i j with rfl | ijImpl
  · have e : (fun k => if k = i ∨ k = i then (1 : R) else 0) = Pi.single i 1 := by ext k; simp [Pi.single_apply]
    simp only [e, single_dotProduct, mulVec_single_one, col_apply, one_mul]
    simp [subalgebraInProof_77]
  have e : (fun k => if k = i ∨ k = j then (1 : R) else 0) = Pi.single i 1 + Pi.single j 1 := by
    ext k
    by_cases a : k = i
    · subst a; simp [ijImpl]
    · by_cases b : k = j
      · subst b; simp [a]
      · simp [a, b]
  simp only [e, mulVec_add, add_dotProduct, single_dotProduct, mulVec_single_one, col_apply, Pi.add_apply]
  simp [subalgebraInProof_77, ijImpl, ijImpl.symm, min_eq_left h, max_eq_right h, min_eq_right h, max_eq_left h]
  ring
def mvPolynomialGt (S : Pt r) (o : Ox r) : ℂ := (fun j => (inlIdentity o j : ℂ)) ⬝ᵥ S *ᵥ fun j => (inlIdentity o j : ℂ)
theorem mulIdentity_196 (c : ℂ) (S : Pt r) (o : Ox r) : mvPolynomialGt (c • S) o = c * mvPolynomialGt S o := by simp [mvPolynomialGt, smul_mulVec]
theorem valueEqZero_247 (S : Pt r) : mvPolynomialGt S none = 0 := by simp [mvPolynomialGt, inlIdentity, dotProduct]
theorem subalgebraEqMul_3 (f : PrimrecConstCondition r → ℂ) (m : PrimrecConstCondition r) : mvPolynomialGt (subalgebraInProof_77 f) (some m) = 2 * f m := by
  rw [← subalgebraEqMul_2]; simp only [mvPolynomialGt, inlIdentity, Option.elim, apply_ite (Rat.cast : ℚ → ℂ), Rat.cast_one, Rat.cast_zero]

section
variable (E : Ext)
include E
theorem distBoundEqMul (M : ℕ) {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) {S : Pt r} (hS : S.IsSymm) (k : elimAddCases g r M) :
    co M (T + distBound_6 g S) k = co M T k * ex (mvPolynomialGt S k.1 / 2) := by
  obtain ⟨m, e1, e2, e3Impl, -⟩ := shift E hT hS
  rw [(((E.b.2.1 g r).1 _ m).2.2.2 M k).1, (((E.b.2.1 g r).1 _ hT).2.2.2 M k).1, e1, e2, e3Impl, mul_assoc, ← addEqMul,
    ← add_div, add_mulVec, dotProduct_add]
  rfl
theorem matrixBound_15 {𝔲 𝔳 : Sub r} (h : 𝔲 ≤ 𝔳) : detNeAlgebraMap g 𝔲 ≤ detNeAlgebraMap g 𝔳 := fun _ x =>
  ((isUnitIff E).1 x).elim fun S s => (isUnitIff E).2 ⟨S, h s.1, s.2⟩
theorem toSubmoduleInProof_4 {𝔳 : Sub r} (h : IsSymmSubCondition 𝔳) : ConeConditionCastAddCondition id (detNeAlgebraMap g 𝔳) ∧ ∀ N, SubmoduleSpanCondition 𝔳 N → SubmoduleSpanCondition (detNeAlgebraMap g 𝔳).toSubmodule N := by
  have t : ConstVarSaturationData (⊥ : Lie 0) (⊥ : Submodule ℚ (OptimalSubvarieties.subringInProof_9 0 r ℚ)) 𝔳 := ⟨fun _ _ => Subsingleton.elim _ _, h,
    fun _ _ _ _ => Subsingleton.elim _ _, fun v _ w _ => by rw [Subsingleton.elim v w, bkImpl, sub_self]; exact zero_mem _⟩
  have i : Function.Injective (Fin.elim0 : Fin 0 → Fin g) := fun a => a.elim0
  have e : detNeAlgebraMap g 𝔳 = lieInProof_16 (ih r Fin.elim0) (mk false ⊥ ⊥ 𝔳) := LieSubalgebra.ext _ _ fun A => by
    simp [isUnitIff E, lieIff_3 (injectiveInProof_35 i), iffMkIffToC E t, mulIdentity_155, onePointIdentity_2]
  rw [e]
  exact ⟨lieInProof_24 E t i fun _ b => b.elim0, fun N s => lieToSubmodule (injectiveInProof_35 i) (toSubmoduleInProof_5 E ⟨t, bot_le, bot_le, s⟩)⟩
theorem lieLeL {𝔲 𝔳 : Sub r} (hu : IsSymmSubCondition 𝔲) {T T₁ : Pt (g + r)} (hT : T ∈ detEqUniv g r) (le : detNeAlgebraMap g 𝔳 ≤ lieInProof_2 𝔲 T)
    (h : T₁ ∈ OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g 𝔳) T) : lieInProof_2 (𝔲 ⊔ 𝔳) T₁ ≤ lieInProof_2 𝔲 T := by
  refine sup_le (((E.matrixIdentity_5.2.2.2.2.1 g r).2.2 T₁ h.1).2.1 _ ?_) fun x y => ?_
  · simpa using add_mem (integralBoundBound_2 le h.2) (((E.matrixIdentity_5.2.2.2.2.1 g r).2.2 T hT).2.2.2.2.2 𝔲 hu).1.2.2
  · obtain ⟨_, s0, rfl⟩ := (isUnitIff E).1 y
    obtain ⟨S, s, S', s', rfl⟩ := Submodule.mem_sup.1 s0
    simpa [lieInProof_2, addIdentity_33 _ _ _ _ _ _ _ _ E.matrixIdentity_5.1] using add_mem ((le_sup_right : detNeAlgebraMap g 𝔲 ≤ lieInProof_2 𝔲 T) ((isUnitIff E).2 ⟨S, s, rfl⟩) :
      _ ∈ lieInProof_2 𝔲 T) (le ((isUnitIff E).2 ⟨S', s', rfl⟩))
theorem valuationEqOne_67 {𝔳 : Sub r} (h : IsSymmSubCondition 𝔳) {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) {A : matrixSymplecticGroup (g + r) ℂ}
    (x : grImpl T - A ∈ OptimalSubvarieties.integralBound (detNeAlgebraMap g 𝔳)) : ∃ X ∈ detEqUniv g r, grImpl X = A := by
  obtain ⟨S, s, e⟩ := (integralBoundIffSubmoduleMatrix E).1 (neg_mem x)
  obtain ⟨X, a, b⟩ := polynomialEqEval E hT (isSymmInProof_3 h s)
  exact ⟨X, a, by rw [b, ← e]; abel⟩
theorem lieTCondition (hCardBound_3 : LieCondition) {𝔲 𝔳 : Sub r} (hu : IsSymmSubCondition 𝔲) (hvImpl : IsSymmSubCondition 𝔳) {N : ℕ} (s : SubmoduleSpanCondition 𝔳 N) {T T' T₁ T₁' : Pt (g + r)}
    (hT : T ∈ detEqUniv g r) (hT' : T' ∈ detEqUniv g r) (le : detNeAlgebraMap g 𝔳 ≤ lieInProof_2 𝔲 T') (h : T₁ ∈ OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g 𝔳) T)
    (h' : T₁' ∈ OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g 𝔳) T') {Y : ℝ} (nb : LieTCondition (𝔲 ⊔ 𝔳) Y T₁ T₁') : LieTCondition 𝔲 (N + Y) T T' := by
  obtain ⟨𝔞, N₀, hN, ad, sz, fib⟩ := nb
  obtain ⟨nil, sp⟩ := toSubmoduleInProof_4 E (g := g) hvImpl
  have gb : ∀ {X X' : Pt (g + r)}, X ∈ detEqUniv g r → X' ∈ detEqUniv g r →
      boundedDegreeMembership X X' ∈ detEqUniv _ _ ∧ grImpl (boundedDegreeMembership X X') = rootMultiplicityEqD (grImpl X) (grImpl X') := fun x y =>
    ⟨((hCardBound_3 _ r _ r).1 _ _).1.2 ⟨x, y⟩, ((hCardBound_3 _ r _ r).1 _ _).2.2 (((hCardBound_3 _ r _ r).1 _ _).1.2 ⟨x, y⟩)⟩
  obtain ⟨𝔮, par, z, isAdicCompleteIdeal⟩ := integralBoundIff_3 Function.injective_id nil nil ad.2.1 (prodLeDegree sz (Nat.le_add_left N₀ N))
    (sp _ (wordInProof s (Nat.le_add_right N N₀))) (sp _ (wordInProof s (Nat.le_add_right N N₀)))
  simp only [idIdentity, aIdentity_105] at isAdicCompleteIdeal
  refine ⟨𝔮, N + N₀, by push_cast; linarith, ⟨(gb hT hT').1, par, (gb hT hT').2 ▸ (isAdicCompleteIdeal _ _).2
    ⟨_, _, (gb h.1 h'.1).2 ▸ ad.2.2, by simpa using neg_mem h.2, by simpa using neg_mem h'.2⟩⟩, z,
    fun U ⟨mU, hU⟩ W maxInProof_2 addLtR => ⟨maxInProof_2, ?_⟩⟩
  obtain ⟨A', A, hA, n', n⟩ := (isAdicCompleteIdeal _ _).1 ((gb mU maxInProof_2).2 ▸ addLtR.2.2)
  obtain ⟨X', x', rfl⟩ := valuationEqOne_67 E hvImpl mU n'
  obtain ⟨X, x, rfl⟩ := valuationEqOne_67 E hvImpl maxInProof_2 n
  have := (fib X' ⟨x', by
    convert sub_mem (integralBoundBound_2 (matrixBound_15 E le_sup_left) hU) (integralBoundBound_2 (matrixBound_15 E le_sup_right) (add_mem n' h.2)) using 1
    abel⟩ X x ⟨(gb x' x).1, ad.2.1, (gb x' x).2 ▸ hA⟩).2
  convert add_mem (integralBoundBound_2 (lieLeL E hu hT' le h') this) (integralBoundBound_2 le (add_mem n h'.2)) using 1
  abel
theorem nilToSubmodule {𝔲 𝔳 : Sub r} (hu : IsSymmSubCondition 𝔲) (le : 𝔳 ≤ 𝔲) {N B : ℕ} (s : SubmoduleSpanCondition 𝔳 N) {T T₁ : Pt (g + r)}
    (hT : T ∈ detEqUniv g r) (h : T₁ ∈ OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g 𝔳) T) (i : SubValuationSubringCondition 𝔲 B T₁) : SubValuationSubringCondition 𝔲 (N + B) T := by
  obtain ⟨𝔫, inlEqMvPolynomial, sub, evalEqOne, sz⟩ := i
  have hvImpl : IsSymmSubCondition 𝔳 := fun S x => hu S (le x)
  obtain ⟨nil, sp⟩ := toSubmoduleInProof_4 E (g := g) hvImpl
  obtain ⟨𝔮, par, z, isAdicCompleteIdeal⟩ := finiteDimensionalAdjoin Function.injective_id nil inlEqMvPolynomial.2.1 (prodLeDegree sz (Nat.le_add_left B N))
    (sp _ (wordInProof s (Nat.le_add_right N B)))
  simp only [idIdentity, aIdentity_105] at isAdicCompleteIdeal
  have l2Impl : detNeAlgebraMap g 𝔳 ≤ lieInProof_2 𝔲 T := (matrixBound_15 E le).trans le_sup_right
  have ad : ∀ {𝔩 : Lie (g + r)} {X}, OptimalSubvarieties.SubSubmoduleCondition 𝔩 X → ∀ a ∈ OptimalSubvarieties.integralBound 𝔩, grImpl X * a - a * grImpl X ∈ OptimalSubvarieties.integralBound 𝔩 := fun x a y =>
    vMembership_14 (LinearMap.mulLeft ℂ _ - LinearMap.mulRight ℂ _) _ x.2.2 y
  refine ⟨𝔮, ⟨hT, par, fun A x => ?_⟩, fun X x => ⟨x.1, ?_⟩, fun x => evalEqOne fun X y => ⟨y.1, ?_⟩, z⟩
  · obtain ⟨a, y, n⟩ := (isAdicCompleteIdeal _).1 (toCMemIntegralBound_2 x)
    refine (isAdicCompleteIdeal _).2 ⟨_, ad inlEqMvPolynomial a y, ?_⟩
    have b := submoduleMatrixMembership_2 (isNilpotentInProof_7 Function.injective_id nil inlEqMvPolynomial.2.1) a ((integralBoundIff_6 (injectiveInProof_35 Function.injective_id)).2
      ⟨a, y, by rw [idIdentity, aIdentity_105]⟩) _ h.2
    convert add_mem (ad (((E.matrixIdentity_5.2.2.2.2.1 g r).2.2 T hT).2.2.2.2.2 𝔳 hvImpl).2.1 _ n) b using 1
    noncomm_ring
  · obtain ⟨a, y, n⟩ := (isAdicCompleteIdeal _).1 x.2
    obtain ⟨X₁, x₁, e⟩ := valuationEqOne_67 E hvImpl x.1 (A := grImpl T₁ + a) (by convert sub_mem n h.2 using 1; abel)
    have := (sub ⟨x₁, by simpa [e] using y⟩).2
    rw [e, add_sub_cancel_left, ← sup_eq_left.2 le] at this
    simpa using add_mem (integralBoundBound_2 (lieLeL E hu hT l2Impl h) this) (integralBoundBound_2 l2Impl n)
  · have := (x ⟨y.1, (isAdicCompleteIdeal _).2 ⟨_, y.2, by simpa using h.2⟩⟩).2
    simpa using sub_mem this (integralBoundBound_2 (matrixBound_15 E le) h.2)
theorem submoduleSubmoduleMembership_2 {𝔲 : Sub r} {Γ : Subgroup (submoduleAddSubmonoid (g + r))} (hΓ : ∀ γ ∈ Γ, baseVarInProof γ) {T T' T₁ T₁' : Pt (g + r)}
    (hT' : T' ∈ detEqUniv g r) (h : T₁ ∈ OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g 𝔲) T) (h' : T₁' ∈ OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g 𝔲) T')
    (o : T₁' ∈ fixedFieldMemIcc Γ (OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g 𝔲) T₁)) : T' ∈ fixedFieldMemIcc Γ (OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g 𝔲) T) := by
  obtain ⟨γ, hγ, X, x, rfl⟩ := o
  obtain ⟨-, a, -, b⟩ := E.matrixIdentity_5.2.2.2.2.2.1 g r _ ((E.matrixIdentity_5.2.1 g r).2.2.1 γ (hΓ γ hγ)).1
  have : T' ∈ OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g 𝔲) (arithmeticActionImpl γ.1 X) := ⟨hT', by simpa using neg_mem h'.2⟩
  rw [(E.fr.hL2 _).1, ← ((b _ _ (a 𝔲)).2.2 X x.1).2.2.1] at this
  obtain ⟨X', x', rfl⟩ := this
  exact ⟨γ, hγ, X', ⟨x'.1, by simpa using add_mem (add_mem x'.2 x.2) h.2⟩, ((E.fr.hL2 _).1 _ _).symm⟩
end
end OptimalSubvarieties.EffectiveLieBounds
