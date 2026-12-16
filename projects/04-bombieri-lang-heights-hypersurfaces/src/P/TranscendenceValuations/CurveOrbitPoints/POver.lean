import P.TranscendenceValuations.ValuationHeightBounds.DetLogIff
import P.TranscendenceValuations.ProjectiveEndomorphisms.DPosPull

namespace FunctionFieldHeights
open MvPolynomial IntermediateField
noncomputable section
variable {k : Type} [Field k]

section
variable {Φ : Type} [Field Φ] [Algebra k Φ] {ι : Type} [Fintype ι]
def PlaceImpl.norm (v : PlaceImpl k Φ) (y : ι → Φ) : ι → Φ := v.valuationIdentity_2 ^ (-v.logUniv_3 y) • y
def PlaceImpl.AevalNormCondition (v : PlaceImpl k Φ) (y : ι → Φ) (A : MvPolynomial ι k) (n : ℤ) : Prop := v.WithTopCondition (aeval (v.norm y) A) n
def PlaceImpl.AlgebraMapCondition_3 (v : PlaceImpl k Φ) (y : ι → Φ) (x : ι → k) : Prop :=
  x ≠ 0 ∧ ∃ c : Φ, ∀ i, v.WithTopCondition (c * y i - algebraMap k Φ (x i)) 1

variable {v : PlaceImpl k Φ} {y : ι → Φ} {A B : MvPolynomial ι k} {m n : ℤ}
theorem PlaceImpl.mulIffValuationIdentity {c u : Φ} (hc : c ≠ 0) : v.WithTopCondition (c * u) n ↔ v.WithTopCondition u (n - v.valuationIdentity c) := by
  by_cases hu : u = 0
  · simp [hu]
  · rw [v.valuationIff_3 (mul_ne_zero hc hu), v.valuationIff_3 hu, v.orderIdentity_2 hc hu]; omega
theorem PlaceImpl.nIdentity_10 {i : ι} (h : ∀ j, v.WithTopCondition (y j) n) (hi : ¬ v.WithTopCondition (y i) (n + 1)) : v.logUniv_3 y = n := by
  obtain ⟨j, h1, h2⟩ := v.valuationIdentityDistinct_3 (y := y) fun e => hi (by simp [e])
  have := (v.valuationIff_3 h1).1 (h j)
  have : ¬ n + 1 ≤ v.logUniv_3 y := fun e => hi ((v.placeNegNeg y i).mono e)
  omega
theorem PlaceImpl.normInProof_2 (v : PlaceImpl k Φ) (y : ι → Φ) (i : ι) : v.WithTopCondition (v.norm y i) 0 :=
  (PlaceImpl.mulIffValuationIdentity (zpow_ne_zero _ v.valuationIdentityNeZero_2)).2 (by simpa using v.placeNegNeg y i)
omit [Fintype ι] in
theorem PlaceImpl.aevalAlgebraMap {x : ι → k} (h : ∀ i, v.WithTopCondition (y i - algebraMap k Φ (x i)) 1) (A : MvPolynomial ι k) :
    v.WithTopCondition (aeval y A - algebraMap k Φ (eval x A)) 1 := by
  induction A using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa [add_sub_add_comm] using hp.add hq
  | mul_X p i hp =>
    have h0 : v.WithTopCondition (y i) 0 := by simpa using ((h i).mono zero_le_one).add (v.algebraMapInProof_4 (x i))
    have h1 := ((hp.mul h0).mono (m := 1) (by norm_num)).add ((h i).smul (eval x p))
    convert h1 using 1
    simp only [map_mul, aeval_X, eval_X, Algebra.smul_def]
    ring
omit [Fintype ι] in
theorem existsNeIffIsHomogeneousCMulX {x x' : ι → k} (hx : x ≠ 0)
    (h : ∀ A : MvPolynomial ι k, A.IsHomogeneous 1 → eval x A = 0 → eval x' A = 0) : ∃ c : k, x' = c • x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  refine ⟨x' i / x i, funext fun j => ?_⟩
  have h1 := h (C (x i) * X j - C (x j) * X i) ((isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _))
    (by simp [mul_comm])
  simp only [map_sub, map_mul, eval_C, eval_X] at h1
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi]
  linear_combination h1
omit [Fintype ι] in
theorem aevalIdentity_91 {L : Type} [CommRing L] [Algebra k L] (φ : Φ →ₐ[k] L) (y : ι → Φ) (A : MvPolynomial ι k) :
    φ (aeval y A) = aeval (fun i => φ (y i)) A := comp_aeval_apply y φ A
omit [Fintype ι] in
theorem aevalIdentity_151 (G : MvPolynomial ι k) (b : ι) {D : ℕ} (hD : G.totalDegree ≤ D) : ∃ A : MvPolynomial ι k,
    A.IsHomogeneous D ∧ ∀ (L : Type) [CommRing L] [Algebra k L] (y : ι → L), y b = 1 → aeval y A = aeval y G :=
  ⟨∑ n ∈ Finset.range (G.totalDegree + 1), X b ^ (D - n) * homogeneousComponent n G,
    IsHomogeneous.sum _ _ _ fun n hn => by
      have := (isHomogeneous_X_pow (R := k) b (D - n)).mul (homogeneousComponent_isHomogeneous n G)
      rwa [Nat.sub_add_cancel (by have := Finset.mem_range.1 hn; omega)] at this, fun L _ _ y hy => by
    conv_rhs => rw [← sum_homogeneousComponent G]
    simp [hy]⟩
omit [Fintype ι] in
theorem primeEqZero (y : ι → Φ) (A : MvPolynomial ι k) (h0 : A ≠ 0) (h : aeval y A = 0) :
    ∃ H, Prime H ∧ H ∣ A ∧ aeval y H = 0 := by
  induction A using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl h0
  | h₂ x hx => exact absurd h (hx.map _).ne_zero
  | h₃ a p ha hp ih =>
    rw [map_mul, mul_eq_zero] at h
    exact h.elim (fun h => ⟨p, hp, dvd_mul_right _ _, h⟩) fun h =>
      (ih ha h).imp fun _ h => ⟨h.1, h.2.1.mul_left _, h.2.2⟩
theorem PlaceImpl.placeAeval (v : PlaceImpl k Φ) (y : ι → Φ) (A : MvPolynomial ι k) : v.AevalNormCondition y A 0 := PlaceImpl.WithTopCondition.aeval (v.normInProof_2 y) A
theorem PlaceImpl.AevalNormCondition.mono (h : v.AevalNormCondition y A n) (hm : m ≤ n) : v.AevalNormCondition y A m := PlaceImpl.WithTopCondition.mono h hm
theorem PlaceImpl.AevalNormCondition.mul (hA : v.AevalNormCondition y A m) (hB : v.AevalNormCondition y B n) : v.AevalNormCondition y (A * B) (m + n) := by
  simpa only [PlaceImpl.AevalNormCondition, map_mul] using PlaceImpl.WithTopCondition.mul hA hB
theorem PlaceImpl.AevalNormCondition.actionInProof (hA : v.AevalNormCondition y A n) (h : A ∣ B) : v.AevalNormCondition y B n := by
  obtain ⟨D, rfl⟩ := h
  simpa using hA.mul (v.placeAeval y D)
theorem PlaceImpl.AevalNormCondition.aInProof (h : v.AevalNormCondition y (A * B) (m + n)) (hA : ¬ v.AevalNormCondition y A (m + 1)) : v.AevalNormCondition y B n := by
  rw [PlaceImpl.AevalNormCondition, map_mul] at h
  exact h.aInProof hA
theorem PlaceImpl.AevalNormCondition.placeSucc {r : ℕ} (h : v.AevalNormCondition y (A ^ r) 1) : v.AevalNormCondition y A 1 := by
  by_contra h0
  induction r with
  | zero => simp [PlaceImpl.AevalNormCondition, PlaceImpl.valuationIdentityIff_4] at h
  | succ r ih => exact ih (PlaceImpl.AevalNormCondition.aInProof (m := 0) (by rwa [← pow_succ', zero_add]) (by rwa [zero_add]))
theorem PlaceImpl.aevalIff_9 {r : ℕ} (hA : A.IsHomogeneous r) : v.AevalNormCondition y A n ↔ v.WithTopCondition (aeval y A) (r * v.logUniv_3 y + n) := by
  rw [PlaceImpl.AevalNormCondition, PlaceImpl.norm, mvPolynomialIdentity_14 hA, PlaceImpl.mulIffValuationIdentity (pow_ne_zero _ (zpow_ne_zero _ v.valuationIdentityNeZero_2)),
    show n - _ = r * v.logUniv_3 y + n by simp; ring]
theorem PlaceImpl.AlgebraMapCondition_3.aevalIff_9 {x : ι → k} (h : v.AlgebraMapCondition_3 y x) {r : ℕ} (hA : A.IsHomogeneous r) :
    v.AevalNormCondition y A 1 ↔ eval x A = 0 := by
  obtain ⟨hx, c, hc⟩ := h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  have h1 : ∀ j, v.WithTopCondition ((c • y) j) 0 := fun j => by simpa using ((hc j).mono zero_le_one).add (v.algebraMapInProof_4 (x j))
  have h2 : ¬ v.WithTopCondition ((c • y) i) (0 + 1) := fun h =>
    hi (v.algebraMapIff_6.1 (by simpa using PlaceImpl.WithTopCondition.intermediateFieldGt (n := 1) h (hc i)))
  have h3 : c ≠ 0 := by rintro rfl; simp at h2
  have h4 : y ≠ 0 := by rintro rfl; simp at h2
  have h5 := (v.valuationIdentityIdentity_43 h4 h3).symm.trans (PlaceImpl.nIdentity_10 h1 h2)
  have h6Impl := PlaceImpl.aevalAlgebraMap (y := c • y) hc A
  rw [PlaceImpl.aevalIff_9 hA, show r * v.logUniv_3 y + 1 = 1 - v.valuationIdentity (c ^ r) by rw [PlaceImpl.orderIdentity_3]; linear_combination r * h5,
    ← PlaceImpl.mulIffValuationIdentity (pow_ne_zero _ h3), ← mvPolynomialIdentity_14 hA, ← v.algebraMapIff_6]
  exact ⟨fun h => by simpa using h.intermediateFieldGt h6Impl, fun h => by simpa using h6Impl.add h⟩
theorem PlaceImpl.AlgebraMapCondition_3.isomorphicImpl {x x' : ι → k} (h : v.AlgebraMapCondition_3 y x) (h' : v.AlgebraMapCondition_3 y x') : ∃ c : k, x' = c • x := existsNeIffIsHomogeneousCMulX h.1 fun _ hA h0 => (h'.aevalIff_9 hA).1 ((h.aevalIff_9 hA).2 h0)
variable [IsAlgClosed k] [CharZero k] [IrreducibleSubmoduleCondition k Φ]
theorem PlaceImpl.aevalEqMvPolynomial (v : PlaceImpl k Φ) (hy : y ≠ 0) : ∃ x, v.AlgebraMapCondition_3 y x := by
  choose x hx using fun i => v.bNeMvPolynomial (v.normInProof_2 y i)
  refine ⟨x, ?_, _, hx⟩
  rintro rfl
  obtain ⟨i, h1, h2⟩ := v.valuationIdentityDistinct_3 hy
  have h3 := hx i
  rw [Pi.zero_apply, map_zero, sub_zero, PlaceImpl.norm, Pi.smul_apply, smul_eq_mul,
    PlaceImpl.mulIffValuationIdentity (zpow_ne_zero _ v.valuationIdentityNeZero_2), v.valuationIff_3 h1, h2] at h3
  simp at h3
theorem supportGt_2 (y : ι → Φ) : (Function.support fun v : PlaceImpl k Φ => -v.logUniv_3 y).Finite :=
  (placeDistinct_4 y).subset fun _ hvImpl => neg_ne_zero.1 hvImpl
theorem sumLeMul_7 {r : ℕ} (hA : A.IsHomogeneous r) (h0 : aeval y A ≠ 0) (S : Finset (PlaceImpl k Φ)) (n : PlaceImpl k Φ → ℤ)
    (hS : ∀ v ∈ S, v.AevalNormCondition y A (n v)) : ∑ v ∈ S, n v ≤ r * ht k y := by
  classical
  have h1 : ∀ (v : PlaceImpl k Φ) (m : ℤ), v.AevalNormCondition y A m → m ≤ v.valuationIdentity (aeval y A) + r * -v.logUniv_3 y := fun v m h => by
    linarith [(v.valuationIff_3 h0).1 ((PlaceImpl.aevalIff_9 hA).1 h)]
  have e1 := placeEqZero (k := k) (aeval y A)
  set T := S ∪ ((placeDistinct_2 (k := k) (aeval y A)).toFinset ∪ (supportGt_2 (k := k) y).toFinset) with hT
  rw [finsum_eq_sum_of_support_subset (s := T) _ fun v hvImpl => Finset.mem_coe.2 (Finset.mem_union_right _
    (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 hvImpl)))] at e1
  rw [ht, finsum_eq_sum_of_support_subset (s := T) _ fun v hvImpl => Finset.mem_coe.2 (Finset.mem_union_right _
    (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 hvImpl))), Finset.mul_sum]
  refine ((Finset.sum_le_sum fun v hvImpl => h1 v _ (hS v hvImpl)).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (t := T) Finset.subset_union_left fun v _ _ => h1 v 0 (v.placeAeval y A))).trans_eq ?_
  rw [Finset.sum_add_distrib, e1, zero_add]
theorem mulIdentity_658 {N : ℕ} (f : EncPrimrecCondition k N) {y : Fin (N + 1) → Φ} (hy : y ≠ 0) (v : PlaceImpl k Φ) :
    v.logUniv_3 (f.eNNRealIdentity y) = f.d * v.logUniv_3 y := by
  obtain ⟨x, hx⟩ := v.aevalEqMvPolynomial hy
  obtain ⟨i, hi⟩ := not_forall.1 fun h => hx.1 (f.hYEqZero x h)
  exact PlaceImpl.nIdentity_10 (i := i) (fun j => ((PlaceImpl.aevalIff_9 (f.hom j)).1 (v.placeAeval y _)).mono (add_zero _).ge)
    fun h => hi ((hx.aevalIff_9 (f.hom i)).1 ((PlaceImpl.aevalIff_9 (f.hom i)).2 h))
theorem finrankBoundIdentity_51 {L : Type} [Field L] [Algebra k L] [IrreducibleSubmoduleCondition k L] (φ : Φ →ₐ[k] L) (w : PlaceImpl k L) (hy : y ≠ 0) :
    w.logUniv_3 (fun i => φ (y i)) = comapDistinct φ w * (finrankBound φ w).logUniv_3 y := by
  obtain ⟨i, h1, h2⟩ := (finrankBound φ w).valuationIdentityDistinct_3 hy
  refine PlaceImpl.nIdentity_10 (i := i) (fun j => (comapDistinctIffFinrankBound φ w _ _).2 (PlaceImpl.placeNegNeg _ y j)) fun h => ?_
  rw [w.valuationIff_3 ((map_ne_zero φ).2 h1), valuationIdentityEqComapDistinct, h2] at h
  omega
theorem cardLeMul_3 {r : ℕ} (hA : A.IsHomogeneous r) (h0 : aeval y A ≠ 0) (S : Finset (PlaceImpl k Φ))
    (hS : ∀ v ∈ S, v.AevalNormCondition y A 1) : (S.card : ℤ) ≤ r * ht k y := by
  simpa using sumLeMul_7 hA h0 S (fun _ => 1) hS
theorem placeInProof_8 {r : ℕ} (hA : A.IsHomogeneous r) (h0 : aeval y A ≠ 0) : {v : PlaceImpl k Φ | v.AevalNormCondition y A 1}.Finite := by
  by_contra h
  obtain ⟨S, h1, h2⟩ := Set.Infinite.exists_subset_card_eq h ((r * ht k y).toNat + 1)
  have := cardLeMul_3 hA h0 S fun v hvImpl => h1 hvImpl
  omega
end

structure Pt (k : Type) [Field k] (N : ℕ) : Type 1 where
  Φ : Type
  [field : Field Φ]
  [algebra : Algebra k Φ]
  [aevalEqAlgebraMap : IrreducibleSubmoduleCondition k Φ]
  y : Fin (N + 1) → Φ
  b : Fin (N + 1)
  one : y b = 1
  gen : adjoin k (Set.range y) = ⊤

attribute [instance] Pt.field Pt.algebra Pt.aevalEqAlgebraMap

theorem Pt.valueNeZero_94 {N : ℕ} (P : Pt k N) : P.y ≠ 0 := fun h => one_ne_zero (P.one.symm.trans (congrFun h _))
structure Over {N : ℕ} (f : EncPrimrecCondition k N) (P' P : Pt k N) where
  φ : P.Φ →ₐ[k] P'.Φ
  c : P'.Φ
  eq : ∀ i, φ (P.y i) = c * f.eNNRealIdentity P'.y i

variable [IsAlgClosed k] [CharZero k]

namespace Over
variable {N : ℕ} {f g : EncPrimrecCondition k N} {P'' P' P : Pt k N}
def comp (o' : Over f P'' P') (o : Over g P' P) : Over (f.pullDPos g) P'' P where
  φ := o'.φ.comp o.φ
  c := o'.φ o.c * o'.c ^ g.d
  eq := fun i => by
    have h : (fun j => o'.φ (P'.y j)) = o'.c • f.eNNRealIdentity P''.y := funext o'.eq
    rw [AlgHom.comp_apply, o.eq, map_mul, EncPrimrecCondition.eNNRealIdentity, aevalIdentity_91, h, mvPolynomialIdentity_14 (g.hom i), EncPrimrecCondition.pullDPosIdentity, mul_assoc]
    rfl
variable (o : Over f P' P)
omit [IsAlgClosed k] [CharZero k] in
theorem isAlgClosedCharZeroGt : (fun i => o.φ (P.y i)) = o.c • f.eNNRealIdentity P'.y := funext o.eq
omit [IsAlgClosed k] [CharZero k] in
theorem valueNeZero_337 : o.c ≠ 0 := fun h => by simpa [P.one, h] using o.eq P.b
theorem pullIffAeval {A : addSubmonoidInProof k N} {r : ℕ} (hA : A.IsHomogeneous r) (w : PlaceImpl k P'.Φ) (n : ℤ) :
    w.AevalNormCondition P'.y (f.pull A) n ↔ w.WithTopCondition (o.φ (aeval ((finrankBound o.φ w).norm P.y) A)) n := by
  have h1 := finrankBoundIdentity_51 o.φ w P.valueNeZero_94
  rw [o.isAlgClosedCharZeroGt, w.valuationIdentityIdentity_43 (f.valueNeZero_29 P'.valueNeZero_94) o.valueNeZero_337, mulIdentity_658 f P'.valueNeZero_94] at h1
  rw [PlaceImpl.aevalIff_9 (f.pullIsHomogeneous hA), f.aevalIdentity_22, PlaceImpl.norm, mvPolynomialIdentity_14 hA, map_mul,
    PlaceImpl.mulIffValuationIdentity ((map_ne_zero _).2 (pow_ne_zero _ (zpow_ne_zero _ (PlaceImpl.valuationIdentityNeZero_2 _)))), aevalIdentity_91, o.isAlgClosedCharZeroGt,
    mvPolynomialIdentity_14 hA, PlaceImpl.mulIffValuationIdentity (pow_ne_zero _ o.valueNeZero_337), valuationIdentityEqComapDistinct]
  refine iff_of_eq (congrArg _ ?_)
  simp only [PlaceImpl.orderIdentity_3, PlaceImpl.valuationIdentityIdentity, PlaceImpl.valuationIdentityEqOne, Nat.cast_mul]
  linear_combination r * h1
theorem logIdentity_2 : finrankLeMinpoly o.φ * ht k P.y = f.d * ht k P'.y := by
  rw [← toAlgebraFinrankEq, o.isAlgClosedCharZeroGt, placeIdentityFinsumCongrEq _ o.valueNeZero_337, ht, ht]
  simp only [mulIdentity_658 f P'.valueNeZero_94, ← mul_neg]
  exact ((AddMonoidHom.mulLeft (f.d : ℤ)).map_finsum (supportGt_2 P'.y)).symm
include o in
theorem mvPolynomialIffPowerSeries {A : addSubmonoidInProof k N} {r : ℕ} (hA : A.IsHomogeneous r) :
    aeval P'.y (f.pull A) = 0 ↔ aeval P.y A = 0 := by
  rw [← map_eq_zero o.φ, aevalIdentity_91, o.isAlgClosedCharZeroGt, mvPolynomialIdentity_14 hA, f.aevalIdentity_22,
    mul_eq_zero_iff_left (pow_ne_zero _ o.valueNeZero_337)]
theorem aevalIff_9 {A : addSubmonoidInProof k N} {r : ℕ} (hA : A.IsHomogeneous r) (w : PlaceImpl k P'.Φ) (n : ℤ) :
    w.AevalNormCondition P'.y (f.pull A) (comapDistinct o.φ w * n) ↔ (finrankBound o.φ w).AevalNormCondition P.y A n := (o.pullIffAeval hA w _).trans (comapDistinctIffFinrankBound _ _ _ _)
theorem pullIffFinrankBound {A : addSubmonoidInProof k N} {r : ℕ} (hA : A.IsHomogeneous r) (w : PlaceImpl k P'.Φ) :
    w.AevalNormCondition P'.y (f.pull A) 1 ↔ (finrankBound o.φ w).AevalNormCondition P.y A 1 := (o.pullIffAeval hA w _).trans (finrankBoundIff_3 _ _ _)
theorem valuationLtOne_4 {w : PlaceImpl k P'.Φ} {x : Fin (N + 1) → k} (h : w.AlgebraMapCondition_3 P'.y x) :
    (finrankBound o.φ w).AlgebraMapCondition_3 P.y (f.eNNRealIdentity x) := by
  obtain ⟨z, hz⟩ := (finrankBound o.φ w).aevalEqMvPolynomial P.valueNeZero_94
  obtain ⟨c, hc⟩ := existsNeIffIsHomogeneousCMulX (x' := f.eNNRealIdentity x) hz.1 fun A hA h0 => (f.aevalIdentity_22 x A).symm.trans
    ((h.aevalIff_9 (f.pullIsHomogeneous hA)).1 ((o.pullIffFinrankBound hA w).2 ((hz.aevalIff_9 hA).2 h0)))
  obtain ⟨-, a, ha⟩ := hz
  refine ⟨f.valueNeZero_29 h.1, c • a, fun i => ?_⟩
  simpa [hc, Algebra.smul_def, mul_sub, mul_assoc] using (ha i).smul c
end Over

namespace Pt
theorem existsTranscendental {N : ℕ} (P : Pt k N) : ∃ i, Transcendental k (P.y i) := by
  by_contra h
  obtain ⟨t, ht, -⟩ := IrreducibleSubmoduleCondition.out (k := k) (Φ := P.Φ)
  have h1 : adjoin k (Set.range P.y) ≤ ⊥ := adjoin_le_iff.2 (Set.range_subset_iff.2 fun i => by
    by_contra h2
    exact h ⟨i, FunctionFieldHeights.transcendentalIffAlgebraMap.2 fun c hc => h2 (IntermediateField.mem_bot.2 ⟨c, hc.symm⟩)⟩)
  rw [P.gen] at h1
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 (h1 (IntermediateField.mem_top (x := t)))
  exact FunctionFieldHeights.transcendentalIffAlgebraMap.1 ht c hc.symm
variable (P : Pt k 2)
theorem isHomogeneousIdentity_11 {β : addSubmonoidInProof k 2} {e : ℕ} (he : ht k P.y = e) (hβ : SubfieldWittVectorCondition β) (h : e < β.totalDegree) :
    ∃ (A : addSubmonoidInProof k 2) (r : ℕ), A.IsHomogeneous r ∧ aeval P.y A = 0 ∧ ¬ β ∣ A := by
  obtain ⟨v⟩ : Nonempty (PlaceImpl k P.Φ) := by
    obtain ⟨i, hi⟩ := P.existsTranscendental
    by_contra h0
    rw [not_nonempty_iff] at h0
    have h1 := placeIdentity_2 (k := k) (P.y i)
    rw [finsum_of_isEmpty] at h1
    exact (finrankBound_5 hi).ne (by exact_mod_cast h1)
  obtain ⟨A, a1, a2⟩ := cEqZero_3 hβ (β.totalDegree * e + 2)
  obtain ⟨c, c0, hc⟩ := sumDistinct_5 (fun i => aeval (v.norm P.y) (A i)) {v}
    ((β.totalDegree * e + 2 + β.totalDegree) * e + 1) (fun w hw i => by
      rw [Finset.mem_singleton.1 hw]; exact v.placeAeval _ _) (by
      rw [Finset.card_singleton, Fintype.card_fin]
      have := Nat.mul_le_mul_right (β.totalDegree * e + 2) (show e + 1 ≤ _ from h)
      linarith)
  have hA := IsHomogeneous.sum Finset.univ (fun i => c i • A i) _ fun i _ =>
    (homogeneousSubmodule _ k _).smul_mem (c i) (a1 i)
  refine ⟨_, _, hA, by_contra fun h0 => ?_, fun h => c0 (a2 c h)⟩
  have h1 := sumLeMul_7 hA h0 {v} (fun _ => ((β.totalDegree * e + 2 + β.totalDegree) * e + 1 : ℕ)) fun w hw => by
    rw [Finset.mem_singleton.1 hw]
    simpa only [PlaceImpl.AevalNormCondition, map_sum, map_smul] using hc v (Finset.mem_singleton_self v)
  rw [Finset.sum_singleton, he] at h1
  push_cast at h1
  linarith
theorem iioLePow {H : addSubmonoidInProof k 2} (hH : SubfieldWittVectorCondition H) (h0 : aeval P.y H = 0) : ht k P.y ≤ H.totalDegree := by
  classical
  obtain ⟨c, -, hc⟩ := placeIdentity_3 (k := k) P.y P.one
  have hT : (∑ i, C (c i) * X i : addSubmonoidInProof k 2).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _
  have eT : aeval P.y (∑ i, C (c i) * X i : addSubmonoidInProof k 2) = ∑ i, c i • P.y i := by simp [Algebra.smul_def]
  generalize (∑ i, C (c i) * X i : addSubmonoidInProof k 2) = T at hT eT
  generalize ∑ i, c i • P.y i = t at hc eT
  rw [← hc, Nat.cast_le]
  by_contra hlt
  have ht : Transcendental k t := FunctionFieldHeights.transcendentalIffAlgebraMap.2 fun a ha => by
    have h1 := placeIdentity_2 (k := k) t
    conv_lhs at h1 => simp [ha]
    omega
  obtain ⟨ω, -, hω⟩ := linearIndependentIffSubmodule ht
  have h1 : ∀ j, ∃ a b : addSubmonoidInProof k 2, aeval P.y b ≠ 0 ∧ aeval P.y a = ω j * aeval P.y b := fun j => by
    obtain ⟨a, b, h⟩ := (mem_adjoin_range_iff k P.y (ω j)).1 (P.gen ▸ IntermediateField.mem_top)
    by_cases hb : aeval P.y b = 0
    · exact ⟨0, 1, by simp, by simp [h, hb]⟩
    · exact ⟨a, b, hb, by rw [h, div_mul_cancel₀ _ hb]⟩
  choose a b b0Impl hab using h1
  choose A a1 a2 using fun j => aevalIdentity_151 (a j * ∏ l ∈ Finset.univ.erase j, b l) P.b
    (Finset.le_sup (f := fun j => (a j * ∏ l ∈ Finset.univ.erase j, b l).totalDegree) (Finset.mem_univ j))
  generalize Finset.univ.sup (fun j => (a j * ∏ l ∈ Finset.univ.erase j, b l).totalDegree) = D at a1
  have eA : ∀ j, aeval P.y (A j) = ω j * ∏ l, aeval P.y (b l) := fun j => by
    rw [a2 j _ _ P.one, map_mul, hab, map_prod, mul_assoc,
      Finset.mul_prod_erase _ (fun l => aeval P.y (b l)) (Finset.mem_univ j)]
  obtain ⟨n, hn⟩ : ∃ n, n = H.totalDegree * (D + 2) + 1 := ⟨_, rfl⟩
  obtain ⟨z, z0, U, hU⟩ := sumDistinct hH (n + D)
    (fun p : Fin n × Fin (asIdealEqP k t) => T ^ (p.1 : ℕ) * X P.b ^ (n - p.1) * A p.2) (fun p => by
      have := ((hT.pow p.1).mul (isHomogeneous_X_pow P.b (n - p.1))).mul (a1 p.2)
      rwa [one_mul, Nat.add_sub_cancel' p.1.2.le] at this) (by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      have := Nat.mul_le_mul_left n (show H.totalDegree + 1 ≤ asIdealEqP k t by omega)
      linarith)
  have h2 := congrArg (aeval P.y) hU
  simp only [map_sum, map_smul, map_mul, map_pow, aeval_X, P.one, one_pow, mul_one, eT, eA, h0, zero_mul] at h2
  refine z0 (funext (Fintype.linearIndependent_iff.1 (hω.comp (Prod.map (Fin.val : Fin n → ℕ) id)
    (Fin.val_injective.prodMap Function.injective_id)) z (mul_right_cancel₀
      (Finset.prod_ne_zero_iff.2 fun l (_ : l ∈ Finset.univ) => b0Impl l) ?_)))
  rw [Finset.sum_mul, zero_mul, ← h2]
  exact Finset.sum_congr rfl fun p _ => by simp [mul_assoc]
theorem idealMembership_5 : ∃ H : addSubmonoidInProof k 2, SubfieldWittVectorCondition H ∧ Prime H ∧ (H.totalDegree : ℤ) = ht k P.y ∧
    ∀ (A : addSubmonoidInProof k 2) (r : ℕ), A.IsHomogeneous r → (aeval P.y A = 0 ↔ H ∣ A) := by
  obtain ⟨e, he⟩ := Int.eq_ofNat_of_zero_le (valueNonneg_2 (k := k) P.y)
  obtain ⟨b1Impl, b2Impl⟩ := SubfieldWittVectorCondition.totalDegreeEqM (isHomogeneous_X_pow (R := k) (0 : Fin 3) (e + 1))
    (pow_ne_zero _ (X_ne_zero _))
  obtain ⟨A, r, a1, a2, a3⟩ := P.isHomogeneousIdentity_11 he b1Impl (by omega)
  have a0 : A ≠ 0 := fun h => a3 (h ▸ dvd_zero _)
  obtain ⟨H, h1, h2, h3⟩ := primeEqZero P.y A a0 a2
  have hH := (SubfieldWittVectorCondition.totalDegreeEqM a1 a0).1.actionInProof h2
  have key : ∀ (A : addSubmonoidInProof k 2) (r : ℕ), A.IsHomogeneous r → (aeval P.y A = 0 ↔ H ∣ A) := fun A r hA =>
    ⟨fun h => by_contra fun hn => by
      obtain ⟨j, hj⟩ := P.existsTranscendental
      obtain ⟨ρ, U, V, g1, g2⟩ := elim hH (SubfieldWittVectorCondition.totalDegreeEqM hA fun h => hn (h ▸ dvd_zero _)).1
        (h1.irreducible.isRelPrime_iff_not_dvd.2 hn) P.b j fun e => hj (by rw [← e, P.one]; exact isAlgebraic_one)
      exact hj ⟨ρ, g1, by rw [g2 _ P.y P.one, h3, h]; simp⟩, by rintro ⟨D, rfl⟩; simp [h3]⟩
  refine ⟨H, hH, h1, le_antisymm ?_ (P.iioLePow hH h3), key⟩
  by_contra hlt
  obtain ⟨A, r, a1, a2, a3⟩ := P.isHomogeneousIdentity_11 he hH (by omega)
  exact a3 ((key A r a1).1 a2)
def H : addSubmonoidInProof k 2 := P.idealMembership_5.choose
def e : ℕ := P.H.totalDegree
theorem idealMembershipPrime : SubfieldWittVectorCondition P.H := P.idealMembership_5.choose_spec.1
theorem primeInProof_5 : Prime P.H := P.idealMembership_5.choose_spec.2.1
theorem fderivEqElim : (P.e : ℤ) = ht k P.y := P.idealMembership_5.choose_spec.2.2.1
theorem mvPolynomialIffPowerSeries {A : addSubmonoidInProof k 2} {r : ℕ} (hA : A.IsHomogeneous r) : aeval P.y A = 0 ↔ P.H ∣ A :=
  P.idealMembership_5.choose_spec.2.2.2 A r hA
theorem valuePos : 0 < P.e := Nat.pos_of_ne_zero fun h => by
  have h1 := totalDegree_eq_zero_iff_eq_C.1 h
  have h2 := P.primeInProof_5
  rw [h1] at h2
  exact h2.not_unit ((isUnit_iff_ne_zero.2 fun h0 => h2.ne_zero (by rw [h0, map_zero])).map C)
theorem mvPolynomialNeZero {A : addSubmonoidInProof k 2} (hA : SubfieldWittVectorCondition A) (h : A.totalDegree < P.e) : aeval P.y A ≠ 0 := fun h0 =>
  h.not_ge (totalDegree_le_of_dvd_of_isDomain ((P.mvPolynomialIffPowerSeries hA.2).1 h0) hA.1)
theorem valuationEqIdeal {x : Fin 3 → k} (hx : x ≠ 0) (h : eval x P.H = 0) : ∃ v : PlaceImpl k P.Φ, v.AlgebraMapCondition_3 P.y x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  replace hi : x i ≠ 0 := hi
  have hz : ∀ (A : addSubmonoidInProof k 2) (r : ℕ), A.IsHomogeneous r → aeval P.y A = 0 → aeval x A = 0 := fun A r hA h0 => by
    obtain ⟨D, rfl⟩ := (P.mvPolynomialIffPowerSeries hA).1 h0
    rw [map_mul, show aeval x P.H = 0 from h, zero_mul]
  have hy : P.y i ≠ 0 := fun h0 => hi (by simpa using hz (X i) 1 (isHomogeneous_X k i) (by simpa using h0))
  obtain ⟨v, hvImpl⟩ := existsPlaceAlgebraMap ((P.y i)⁻¹ • P.y) ((x i)⁻¹ • x) (by
    by_contra hc
    have h1 : ∀ j, IsAlgebraic k ((P.y i)⁻¹ * P.y j) := fun j => by_contra fun h => hc ⟨j, h⟩
    obtain ⟨j, hj⟩ := P.existsTranscendental
    have h2 := (h1 P.b).inv.mul (h1 j)
    rw [P.one, mul_one, inv_inv, mul_inv_cancel_left₀ hy] at h2
    exact hj h2) fun G hG => by
      obtain ⟨A, a1, a2⟩ := aevalIdentity_151 G i le_rfl
      rw [← a2 _ _ (inv_mul_cancel₀ hy), mvPolynomialIdentity_14 a1, mul_eq_zero_iff_left (pow_ne_zero _ (inv_ne_zero hy))] at hG
      exact (a2 k ((x i)⁻¹ • x) (inv_mul_cancel₀ hi)).symm.trans (by rw [mvPolynomialIdentity_14 a1, hz A _ a1 hG, mul_zero])
  refine ⟨v, hx, x i • (P.y i)⁻¹, fun j => ?_⟩
  have h1 := (hvImpl j).smul (x i)
  rwa [smul_sub, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← smul_mul_assoc,
    Algebra.smul_def (x i) (algebraMap _ _ _), ← map_mul, mul_inv_cancel_left₀ hi] at h1
end Pt

namespace Over
variable {f : EncPrimrecCondition k 2} {P' P : Pt k 2} (o : Over f P' P)
include o
theorem pullDivisibility_2 : P'.H ∣ f.pull P.H := (P'.mvPolynomialIffPowerSeries (f.pullIsHomogeneous P.idealMembershipPrime.2)).1
  ((o.mvPolynomialIffPowerSeries P.idealMembershipPrime.2).2 ((P.mvPolynomialIffPowerSeries P.idealMembershipPrime.2).2 dvd_rfl))
theorem addLeLog : P'.e ≤ f.d * P.e := (totalDegree_le_of_dvd_of_isDomain o.pullDivisibility_2 (f.pullEqTotalDegree P.idealMembershipPrime).1.1).trans_eq (f.pullEqTotalDegree P.idealMembershipPrime).2
theorem rankBound_3 : finrankLeMinpoly o.φ * P.e = f.d * P'.e := by
  have h := o.logIdentity_2
  rw [← P.fderivEqElim, ← P'.fderivEqElim] at h
  exact_mod_cast h
theorem finrankBound_2 : finrankLeMinpoly o.φ ≤ f.d ^ 2 := Nat.le_of_mul_le_mul_right
  (o.rankBound_3.trans_le ((Nat.mul_le_mul_left _ o.addLeLog).trans_eq (by ring))) P.valuePos
end Over

end
end FunctionFieldHeights
