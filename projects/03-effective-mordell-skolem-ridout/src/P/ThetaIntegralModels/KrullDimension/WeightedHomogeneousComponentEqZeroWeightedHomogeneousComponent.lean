module
public import P.ThetaNullHeights.SiegelMatrices.Derivation2
public import P.ThetaIntegralModels.SiegelModularForms.HfFderiv

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

variable {g : ℕ}

private theorem subalgebraOpens_43 : MatrixOpensCondition 0 (1 : subalgebraOpens g) :=
  ⟨fun _ => 1, fun x => by rw [pow_zero, one_mul]; rfl⟩

private theorem MatrixOpensCondition.inlMemInr {ι : Type*} (t : Finset ι) (deg : ι → ℕ) (F : ι → subalgebraOpens g)
    (hF : ∀ i ∈ t, MatrixOpensCondition (deg i) (F i)) : MatrixOpensCondition (∑ i ∈ t, deg i) (∏ i ∈ t, F i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty]
    exact subalgebraOpens_43
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (hF a (Finset.mem_insert_self a t)).mul (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private theorem MatrixOpensCondition.mprInProof {ι : Type*} (t : Finset ι) {d : ℕ} (F : ι → subalgebraOpens g)
    (hF : ∀ i ∈ t, MatrixOpensCondition d (F i)) : MatrixOpensCondition d (∑ i ∈ t, F i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact subalgebraOpens_10 d
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a t)).add (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

theorem subalgebraOpens_18 (M : ℕ) (f : Frame g M) : MatrixOpensCondition (arithmeticAbelianHeights_2 g) (subalgebraOpens_3 M f) :=
  ⟨fun τ => genFinsuppMembership M τ f, subalgebraOpensEqMatrix M f⟩

private theorem MatrixOpensCondition.subalgebraOpens_17 {d : ℕ} (n : ℤ) {F : subalgebraOpens g} (hF : MatrixOpensCondition d F) :
    MatrixOpensCondition d ((n : subalgebraOpens g) * F) := by
  have h := (algebraMapSubalgebraOpens_2 (g := g) (n : ℂ)).mul hF
  rwa [map_intCast, zero_add] at h

theorem subalgebraOpensExp (M : ℕ) (n : (CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) → ℤ) :
    MatrixOpensCondition (4 ^ g) (subalgebraOpens_6 M n) := by
  refine MatrixOpensCondition.mprInProof _ _ fun σ _ => MatrixOpensCondition.subalgebraOpens_17 _ ?_
  have hσ : (expInProof_16 M σ).1 = ∏ s, expInProof_5 M (σ s) := by
    rw [expInProof_16]
    exact SubmonoidClass.coe_finsetProd _ _
  have hc : (∑ _s : CharZeroDerivationRankGermData g 2, (1 : ℕ)) = 4 ^ g := by
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, ← mul_pow]
    norm_num
  rw [hσ, ← hc]
  exact MatrixOpensCondition.inlMemInr _ _ _ fun s _ => expInProof_23 M (σ s)

private theorem valueEqZero_1209 {s : Finset ℕ} (E : ℕ) {F : ℕ → subalgebraOpens g}
    (hF : ∀ d ∈ s, MatrixOpensCondition (d + E) (F d)) (h : ∑ d ∈ s, F d = 0) : ∀ d ∈ s, F d = 0 := by
  classical
  choose! f hf using hF
  intro d hd
  refine Subtype.ext (funext fun x => ?_)
  have hτ : SiegelImpl (matrixInProof_68 x.1) := x.2
  have hp : (∑ d ∈ s, Polynomial.C (f d (matrixInProof_68 x.1)) * Polynomial.X ^ (d + E)) = 0 := by
    refine Polynomial.funext fun κ => ?_
    obtain ⟨y, hy, hMatrixIdentity_243⟩ := matrixIdentity_48 hτ κ
    have h2 := map_sum (Arithmetic.MatrixConditionSubmonoidSingleData.subalgebraInProof_12.valueImpl y) F s
    rw [h, map_zero] at h2
    rw [Polynomial.eval_zero, Polynomial.eval_finsetSum]
    refine Eq.trans ?_ h2.symm
    refine Finset.sum_congr rfl fun d' hd' => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    change _ = (F d').1 y
    rw [hf d' hd' y, hy, hMatrixIdentity_243, mul_comm]
  have hc := congrArg (fun p => Polynomial.coeff p (d + E)) hp
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single d (fun d' _ hNeInProof => ite_eq_right (by omega)) (fun hn => absurd hd hn), ite_eq_left rfl] at hc
  change (F d).1 x = 0
  rw [hf d hd x, hc, mul_zero]

theorem MatrixOpensCondition.valueEqZero_56 {s : Finset ℕ} {F : ℕ → subalgebraOpens g}
    (hF : ∀ d ∈ s, MatrixOpensCondition d (F d)) (h : ∑ d ∈ s, F d = 0) : ∀ d ∈ s, F d = 0 :=
  valueEqZero_1209 0 hF h

theorem algebraMapSubalgebraOpens_3 {d : ℕ} {F : subalgebraOpens g} (hF : MatrixOpensCondition d F) :
    SubalgebraOpensAlgebraMapCondition d (algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) F) :=
  ⟨0, F, 1, one_ne_zero, hF, subalgebraOpens_43, by rw [map_one, mul_one]⟩

private theorem oneNeZeroSubalgebraOpens (d : ℕ) : SubalgebraOpensAlgebraMapCondition d (0 : FractionRingSubalgebraOpensCarrier g) :=
  ⟨0, 0, 1, one_ne_zero, subalgebraOpens_10 _, subalgebraOpens_43, by rw [zero_mul, map_zero]⟩

private theorem subalgebraOpensMapOne : SubalgebraOpensAlgebraMapCondition 0 (1 : FractionRingSubalgebraOpensCarrier g) := by
  have h := algebraMapSubalgebraOpens_3 (g := g) subalgebraOpens_43
  rwa [map_one] at h

theorem SubalgebraOpensAlgebraMapCondition.mul {d e : ℕ} {x y : FractionRingSubalgebraOpensCarrier g} (hx : SubalgebraOpensAlgebraMapCondition d x)
    (hy : SubalgebraOpensAlgebraMapCondition e y) : SubalgebraOpensAlgebraMapCondition (d + e) (x * y) := by
  obtain ⟨e₁, P, Q, hQ, hP, hQf, hxe⟩ := hx
  obtain ⟨e₂, P', Q', hQ', hP', hHQHP, hyeImpl⟩ := hy
  refine ⟨e₁ + e₂, P * P', Q * Q', mul_ne_zero hQ hQ', ?_, hQf.mul hHQHP, ?_⟩
  · convert hP.mul hP' using 1
    omega
  · rw [map_mul, map_mul, ← hxe, ← hyeImpl]
    ring

theorem SubalgebraOpensAlgebraMapCondition.add {d : ℕ} {x y : FractionRingSubalgebraOpensCarrier g} (hx : SubalgebraOpensAlgebraMapCondition d x)
    (hy : SubalgebraOpensAlgebraMapCondition d y) : SubalgebraOpensAlgebraMapCondition d (x + y) := by
  obtain ⟨e₁, P, Q, hQ, hP, hQf, hxe⟩ := hx
  obtain ⟨e₂, P', Q', hQ', hP', hHQHP, hyeImpl⟩ := hy
  refine ⟨e₁ + e₂, P * Q' + P' * Q, Q * Q', mul_ne_zero hQ hQ', ?_, hQf.mul hHQHP, ?_⟩
  · refine MatrixOpensCondition.add ?_ ?_
    · convert hP.mul hHQHP using 1
      omega
    · convert hP'.mul hQf using 1
      omega
  · rw [map_add, map_mul, map_mul, map_mul, ← hxe, ← hyeImpl]
    ring

theorem SubalgebraOpensAlgebraMapCondition.subalgebraOpens_17 {d : ℕ} (n : ℤ) {x : FractionRingSubalgebraOpensCarrier g} (hx : SubalgebraOpensAlgebraMapCondition d x) :
    SubalgebraOpensAlgebraMapCondition d ((n : FractionRingSubalgebraOpensCarrier g) * x) := by
  obtain ⟨e, P, Q, hQ, hP, hQf, hxe⟩ := hx
  exact ⟨e, (n : subalgebraOpens g) * P, Q, hQ, hP.subalgebraOpens_17 n, hQf, by rw [map_mul, map_intCast, mul_assoc, hxe]⟩

private theorem SubalgebraOpensAlgebraMapCondition.inlMemInr {ι : Type*} (t : Finset ι) (deg : ι → ℕ) (x : ι → FractionRingSubalgebraOpensCarrier g)
    (hx : ∀ i ∈ t, SubalgebraOpensAlgebraMapCondition (deg i) (x i)) :
    SubalgebraOpensAlgebraMapCondition (∑ i ∈ t, deg i) (∏ i ∈ t, x i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty]
    exact subalgebraOpensMapOne
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (hx a (Finset.mem_insert_self a t)).mul (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

private theorem SubalgebraOpensAlgebraMapCondition.mprInProof {ι : Type*} (t : Finset ι) {d : ℕ} (x : ι → FractionRingSubalgebraOpensCarrier g)
    (hx : ∀ i ∈ t, SubalgebraOpensAlgebraMapCondition d (x i)) : SubalgebraOpensAlgebraMapCondition d (∑ i ∈ t, x i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact oneNeZeroSubalgebraOpens d
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hx a (Finset.mem_insert_self a t)).add (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

private theorem SubalgebraOpensAlgebraMapCondition.pow {w : ℕ} {x : FractionRingSubalgebraOpensCarrier g} (hx : SubalgebraOpensAlgebraMapCondition w x) (n : ℕ) :
    SubalgebraOpensAlgebraMapCondition (n * w) (x ^ n) := by
  induction n with
  | zero =>
    rw [zero_mul, pow_zero]
    exact subalgebraOpensMapOne
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hx

theorem aevalCardCarrier_2 {σ : Type*} {w : σ → ℕ} {x : σ → FractionRingSubalgebraOpensCarrier g}
    (hx : ∀ s, SubalgebraOpensAlgebraMapCondition (w s) (x s)) {G : MvPolynomial σ ℤ} {d : ℕ}
    (hG : G.IsWeightedHomogeneous w d) : SubalgebraOpensAlgebraMapCondition d (aeval x G) := by
  classical
  rw [aeval_def, eval₂_eq]
  refine SubalgebraOpensAlgebraMapCondition.mprInProof _ _ fun m hm => ?_
  rw [eq_intCast]
  refine SubalgebraOpensAlgebraMapCondition.subalgebraOpens_17 _ ?_
  rw [← hG (mem_support_iff.mp hm), Finsupp.weight_apply, Finsupp.sum]
  exact SubalgebraOpensAlgebraMapCondition.inlMemInr _ (fun i => m i • w i) (fun i => x i ^ m i) fun i _ => by
    rw [smul_eq_mul]
    exact (hx i).pow (m i)

theorem SubalgebraOpensAlgebraMapCondition.valueEqZero_56 {s : Finset ℕ} {x : ℕ → FractionRingSubalgebraOpensCarrier g}
    (hx : ∀ d ∈ s, SubalgebraOpensAlgebraMapCondition d (x d)) (h : ∑ d ∈ s, x d = 0) : ∀ d ∈ s, x d = 0 := by
  classical
  choose! e P Q hQ hP hQf hxq using hx
  have hR : ∀ d ∈ s, MatrixOpensCondition (d + ∑ d' ∈ s, e d') (P d * ∏ d' ∈ s.erase d, Q d') := by
    intro d hd
    convert (hP d hd).mul (MatrixOpensCondition.inlMemInr (s.erase d) e Q fun d' hd' =>
      hQf d' (Finset.mem_of_mem_erase hd')) using 1
    rw [← Finset.add_sum_erase s e hd]
    omega
  have hxR : ∀ d ∈ s, x d * algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (∏ d' ∈ s, Q d') =
      algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (P d * ∏ d' ∈ s.erase d, Q d') := by
    intro d hd
    rw [← Finset.mul_prod_erase s Q hd, map_mul, map_mul, ← mul_assoc, hxq d hd]
  have hsum : ∑ d ∈ s, P d * ∏ d' ∈ s.erase d, Q d' = 0 := by
    apply IsFractionRing.injective (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g)
    rw [map_sum, map_zero, ← Finset.sum_congr rfl hxR, ← Finset.sum_mul, h, zero_mul]
  have hAevalGtElim : algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (∏ d' ∈ s, Q d') ≠ 0 := by
    rw [map_ne_zero_iff _ (IsFractionRing.injective (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g))]
    exact Finset.prod_ne_zero_iff.mpr hQ
  intro d hd
  have hd' := hxR d hd
  rw [valueEqZero_1209 _ hR hsum d hd, map_zero] at hd'
  exact (mul_eq_zero.mp hd').resolve_right hAevalGtElim

theorem aevalEqZero_25 {σ : Type*} {w : σ → ℕ} {x : σ → FractionRingSubalgebraOpensCarrier g}
    (hx : ∀ s, SubalgebraOpensAlgebraMapCondition (w s) (x s)) {G : MvPolynomial σ ℤ} (hG : aeval x G = 0) (m : ℕ) :
    aeval x (weightedHomogeneousComponent w m G) = 0 := by
  classical
  have hsub : (Function.support fun n => weightedHomogeneousComponent w n G) ⊆
      ((G.support.image (Finsupp.weight w) : Finset ℕ) : Set ℕ) := by
    intro n hn
    by_contra hnt
    exact hn (weightedHomogeneousComponent_eq_zero' n G fun d hd hdn =>
      hnt (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨d, hd, hdn⟩)))
  have hG' := sum_weightedHomogeneousComponent w G
  rw [finsum_eq_sum_of_support_subset _ hsub] at hG'
  have hsum : ∑ n ∈ G.support.image (Finsupp.weight w), aeval x (weightedHomogeneousComponent w n G) = 0 := by
    rw [← map_sum, hG', hG]
  by_cases hm : m ∈ G.support.image (Finsupp.weight w)
  · exact SubalgebraOpensAlgebraMapCondition.valueEqZero_56
      (fun n _ => aevalCardCarrier_2 hx (weightedHomogeneousComponent_isWeightedHomogeneous n G)) hsum m hm
  · rw [weightedHomogeneousComponent_eq_zero' m G fun d hd hdm => hm (Finset.mem_image.mpr ⟨d, hd, hdm⟩), map_zero]

end Arithmetic.AbelianHeights
