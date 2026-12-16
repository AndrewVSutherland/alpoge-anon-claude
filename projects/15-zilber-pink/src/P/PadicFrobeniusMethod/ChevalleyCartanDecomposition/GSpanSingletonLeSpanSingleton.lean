import P.PadicFrobeniusMethod.WeightSupportedMatrices.JacobsonFactorial
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.PolynomialIdentity

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.GMemOfEqOfMemTheory
open Matrix PadicFrobenius PadicFrobenius.FrobeniusMatrices
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open Lie (IsUnitCondition)
open ChevalleyGroups (G submoduleInProof_7 StdIsUnitSepData)
open Ideal (span)
open Ideal.Quotient (mk)
variable {n l p c k : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {Λ : ChevalleyGroups.LtImpl l} {A B : Type} [CommRing A] [CommRing B] {g g' g'' : FlipCondition n A}

theorem supportIdentity (γ : ChevalleyGroups.TwoFamGenSymData H A) {S} {y : MatrixMvPolynomialCondition n A} (h : ∀ a, -H.wt a ∉ S → (isKillingDistinct H.L A *ᵥ y) a = 0) : y ∈ ChevalleyGroups.submoduleInProof_108 H A S := by
  obtain ⟨v, a, b, -⟩ := ChevalleyGroups.vMemSubmodule_4 (H := H) S y
  have : isKillingDistinct H.L A *ᵥ (v - y) = 0 := funext fun i => by
    by_cases e : -H.wt i ∈ S
    · exact ChevalleyGroups.submatrixEqMul b (not_not.2 e)
    · rw [mulVec_sub, Pi.sub_apply, ChevalleyGroups.submatrixEqMul a e, h i e, sub_zero]; rfl
  have : v - y = 0 := by rw [← one_mulVec (v - y), ← nonsing_inv_mul _ γ.isKillingDistinct, ← mulVec_mulVec, this, mulVec_zero]
  exact sub_eq_zero.1 this ▸ a
theorem isNilpotentMemSubmodule (u : IsUnit (isKillingDistinct H.L A).det) : ∑ i, ad H.L A ((isKillingDistinct H.L A)⁻¹ *ᵥ Pi.single i 1) * ad H.L A (Pi.single i 1) = 1 := by
  have d : ∀ i x, ((isKillingDistinct H.L A)⁻¹ *ᵥ Pi.single i 1) ⬝ᵥ isKillingDistinct H.L A *ᵥ x = x i := fun i x => by
    rw [L.traceIdentityTraceMulCommEq, mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec, dotProduct_single, mul_one]
  have : isKillingDistinct H.L A * ∑ i, ad H.L A ((isKillingDistinct H.L A)⁻¹ *ᵥ Pi.single i 1) * ad H.L A (Pi.single i 1) = isKillingDistinct H.L A := L.mvPolynomialIdentity_4 fun x y => by
    rw [L.traceIdentity, ← mulVec_mulVec, sum_mulVec, mulVec_sum, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mulVec_mulVec, ← neg_neg (x ⬝ᵥ _), ← L.vecMulTransposeDotProductMulVecEq, L.mulVecDotProductEq _ x, L.mulVecDotProductEq _ y, mulVec_neg, neg_dotProduct, dotProduct_neg,
      neg_neg, L.vecMulTransposeDotProductMulVecEq, neg_neg, d, mulVec_mulVec, mulVec_single_one]; rfl
  rw [← nonsing_inv_mul_cancel_left _ (∑ i, _) u, this, nonsing_inv_mul _ u]
theorem sq0Impl (γ : ChevalleyGroups.TwoFamGenSymData H A) (q : A →+* B) (s : Function.Surjective q) (sq : ∀ x ∈ RingHom.ker q, ∀ y ∈ RingHom.ker q, x * y = 0)
    {h : FlipCondition n B} (a : DerivationSubmoduleDiagonalCondition H Λ h) : ∃ g, DerivationSubmoduleDiagonalCondition H Λ g ∧ g.map q = h := by
  classical
  have un : ∀ g : FlipCondition n A, g.map q = h → IsUnit g.det := fun g e => by
    obtain ⟨y, hy⟩ := (analyticAtGtDet a).exists_right_inv
    obtain ⟨y, rfl⟩ := s y
    have : g.det * y - 1 ∈ RingHom.ker q := by
      rw [RingHom.mem_ker, map_sub, map_mul, q.map_det, RingHom.mapMatrix_apply, e, hy, map_one, sub_self]
    exact .of_mul_eq_one (y * (2 - g.det * y)) (by linear_combination -sq _ this _ this)
  choose t ht using s
  let g : FlipCondition n A := of fun i j => if H.wt i - H.wt j ∈ Λ then t (h i j) else 0
  have e : g.map q = h := Matrix.ext fun i j => by
    by_cases z : H.wt i - H.wt j ∈ Λ
    · exact (congrArg q (if_pos z)).trans (ht _)
    · exact (congrArg q (if_neg z)).trans ((map_zero q).trans (submoduleIff_23.2 a.2 i j z).symm)
  have sg : g ∈ submoduleInProof_7 H A Λ := fun i j z => if_neg z
  have hI : ∀ x, (ad H.L A (g *ᵥ x) * g - g * ad H.L A x).map q = 0 := fun x => by
    rw [Matrix.map_sub _ (map_sub q), Matrix.map_mul, Matrix.map_mul, ← algebraMapIdentity_2, ← algebraMapIdentity_2, ← ringHomMapMulVecEq, e, a.1.2, sub_self]
  have N := polynomialIdentity_7 (L.matrixInProof_14 H.L A) L.mulVecDotProductEq L.arithmeticEqMvPolynomial (isNilpotentMemSubmodule γ.isKillingDistinct) (fun y => by
      rw [← L.matrixIdentity_13, ← mul_nonsing_inv_cancel_right _ (ad H.L A y)ᵀ γ.isKillingDistinct, L.mulIdentity_13, neg_mul, mul_neg, mul_assoc,
        nonsing_inv_mul_cancel_left _ _ γ.isKillingDistinct])
    sq (mul_nonsing_inv _ (un g e)) (fun x i j => congrFun₂ (hI x) i j) rfl
  simp only [← L.matrixIdentity_13] at N
  refine (fun {f : FlipCondition n A} (N : L.MvPolynomialIsHomogeneousCondition H.L f) (s : f ∈ submoduleInProof_7 H A Λ) (e' : f.map q = h) =>
    (⟨f, ⟨⟨(isUnit_iff_isUnit_det _).2 (un _ e'), N⟩, submoduleIff_23.1 s⟩, e'⟩ : ∃ g, DerivationSubmoduleDiagonalCondition H Λ g ∧ g.map q = h)) N
      (sub_mem sg (sum_mem fun i _ => ?_)) ?_
  · have s1 := ChevalleyGroups.singleMemSubmodule_3 (H := H) (R := A) (S := {H.wt i}) rfl
    refine ChevalleyGroups.mulMemSubmodule (S := {v | v + H.wt i ∈ Λ}) (S' := {v | v - H.wt i ∈ Λ})
      (ChevalleyGroups.submoduleMembership_7 (ChevalleyGroups.submoduleMembership_10 sg (supportIdentity γ (S := {-H.wt i}) fun b z => ?_) ?_)) (sub_mem (ChevalleyGroups.mulMemSubmodule (S := {v | v - H.wt i ∈ Λ})
        (ChevalleyGroups.submoduleMembership_7 (ChevalleyGroups.submoduleMembership_10 sg s1 ?_)) sg fun v x w y => ?_) (ChevalleyGroups.mulMemSubmodule sg (ChevalleyGroups.submoduleMembership_7 s1) ?_)) fun v x w y => ?_
    · rw [mulVec_mulVec, mul_nonsing_inv _ γ.isKillingDistinct, one_mulVec]; exact Pi.single_eq_of_ne (fun f => z (by rw [f]; rfl)) _
    · rintro v x _ rfl; simpa using x
    · rintro v x _ rfl; simpa using x
    · have := Λ.add_mem x y; rwa [sub_add_eq_add_sub] at this
    · rintro v x _ rfl; simpa using x
    · exact Set.mem_of_eq_of_mem (show v + w = v + H.wt i + (w - H.wt i) by abel) (Λ.add_mem x y)
  · rw [Matrix.map_sub _ (map_sub q), e, sub_eq_self, ← RingHom.mapMatrix_apply, map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [RingHom.mapMatrix_apply, Matrix.map_mul, hI, mul_zero]

theorem spanIff_2 : affineHeightIdeal p k g g' ↔ g.map (mk (span {(p : A) ^ k})) = g'.map (mk (span {(p : A) ^ k})) :=
  (forall₂_congr fun _ _ => Ideal.Quotient.eq.symm).trans Matrix.ext_iff
theorem adjugateIdentity_2 : affineHeightIdeal p k g g' ↔ ∃ X, g = g' + (p : A) ^ k • X := ⟨fun h => by
    choose X hX using fun i j => Ideal.mem_span_singleton.1 (h i j)
    exact ⟨of X, eq_add_of_sub_eq' (Matrix.ext hX)⟩,
  fun ⟨X, e⟩ i j => Ideal.mem_span_singleton.2 ⟨X i j, congrFun₂ (sub_eq_of_eq_add' e) i j⟩⟩
theorem spanIffG_3 : affineHeightIdeal p k g g := spanIff_2.2 rfl
theorem spanIffG (h : affineHeightIdeal p k g g') : affineHeightIdeal p k g' g := spanIff_2.2 (spanIff_2.1 h).symm
theorem gInProof_2 (h : affineHeightIdeal p k g g') (h' : affineHeightIdeal p k g' g'') : affineHeightIdeal p k g g'' := spanIff_2.2 ((spanIff_2.1 h).trans (spanIff_2.1 h'))
theorem mulEqLinearMap {f f' : FlipCondition n A} (h : affineHeightIdeal p k g g') (h' : affineHeightIdeal p k f f') : affineHeightIdeal p k (g * f) (g' * f') :=
  spanIff_2.2 (by rw [Matrix.map_mul, Matrix.map_mul, spanIff_2.1 h, spanIff_2.1 h'])
theorem idealSpanSingletonLeSpanSingleton {j : ℕ} (e : j ≤ k) (h : affineHeightIdeal p k g g') : affineHeightIdeal p j g g' := fun a b =>
  Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ e) (h a b)
theorem sumIdentity_24 (h : affineHeightIdeal p k g g') (f : A →+* B) : affineHeightIdeal p k (g.map f) (g'.map f) := fun i j => Ideal.mem_span_singleton.2 (by
  simpa using map_dvd f (Ideal.mem_span_singleton.1 (h i j)))
theorem idealMemSpanSingleton : affineHeightIdeal p 0 g g' := fun _ _ => Ideal.mem_span_singleton.2 (by simp)
theorem mulNonsingInvCancelRightMatrix {f : FlipCondition n A} (u : IsUnit f.det) (h : affineHeightIdeal p k (g * f) (g' * f)) : affineHeightIdeal p k g g' := by
  simpa only [mul_nonsing_inv_cancel_right _ _ u] using mulEqLinearMap h (spanIffG_3 (g := f⁻¹))
theorem matrixSubEqZeroEq (h : affineHeightIdeal p (k + 1) g g') {f : A →+* B} (e : (p : B) = 0) : g.map f = g'.map f := Matrix.ext fun i j =>
  sub_eq_zero.1 (by simpa [e] using sumIdentity_24 h f i j)
theorem mvPowerSeriesDvdDiagonal (P : IsRegularIsAdicCompleteCondition p A) {x : A} (h : ∀ j, mk (span {(p : A) ^ j}) x = 0) : x = 0 :=
  MvPowerSeriesSliceCondition.isHausdorff P.2 fun j => Ideal.span_singleton_pow (p : A) j ▸ Ideal.Quotient.eq_zero_iff_mem.1 (h j)
theorem isUnitInProof_2 (P : IsRegularIsAdicCompleteCondition p A) {x : A} (h : IsUnit (mk (span {(p : A) ^ (k + 1)}) x)) : IsUnit x :=
  haveI := isLocalHom_of_le_jacobson_bot (span {(p : A) ^ (k + 1)})
    ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.pow_mem_of_mem _ (arithmeticEqMvPolynomial P) _ k.succ_pos))
  (isUnit_map_iff _ x).1 h
theorem existsIsAlgebraic_5 (P : IsRegularIsAdicCompleteCondition p A) (h : ∀ j, DerivationSubmoduleDiagonalCondition H Λ (g.map (mk (span {(p : A) ^ j})))) : DerivationSubmoduleDiagonalCondition H Λ g :=
  ⟨⟨(isUnit_iff_isUnit_det _).2 (isUnitInProof_2 (k := 0) P (by rw [RingHom.map_det]; exact analyticAtGtDet (h 1))), fun x => Matrix.ext fun a b =>
    sub_eq_zero.1 (mvPowerSeriesDvdDiagonal P fun j => by
      have := (h j).1.2 (mk _ ∘ x)
      rw [ringHomMapMulVecEq, algebraMapIdentity_2, algebraMapIdentity_2, ← Matrix.map_mul, ← Matrix.map_mul] at this
      exact (map_sub _ _ _).trans (sub_eq_zero.2 (congrFun₂ this a b)))⟩,
   submoduleIff_23.1 fun a b z => mvPowerSeriesDvdDiagonal P fun j => submoduleIff_23.2 (h j).2 a b z⟩
theorem existsSpanIdeal (γ : StdIsUnitSepData H A) (P : IsRegularIsAdicCompleteCondition p A) (a : DerivationSubmoduleDiagonalCondition H Λ (g.map (mk (span {(p : A) ^ (k + 1)})))) :
    ∃ g', DerivationSubmoduleDiagonalCondition H Λ g' ∧ affineHeightIdeal p (k + 1) g' g := by
  have le : ∀ {i j : ℕ}, i ≤ j → span {(p : A) ^ j} ≤ span {(p : A) ^ i} := fun e =>
    Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ e)
  let X := fun j => {f : FlipCondition n A // DerivationSubmoduleDiagonalCondition H Λ (f.map (mk (span {(p : A) ^ (k + 1 + j)})))}
  have st : ∀ j (f : X j), ∃ f' : X (j + 1), affineHeightIdeal p (k + 1 + j) f'.1 f.1 := fun j f => by
    obtain ⟨y, hy, e⟩ := sq0Impl (γ.map (mk _)).toTwoFamGenSymData (Ideal.Quotient.factor (le (k + 1 + j).le_succ))
      (Ideal.Quotient.factor_surjective _) (fun x hx y hy => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
        refine (map_mul _ x y).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 (le (j := k + 1 + j + (k + 1 + j)) (by omega) ?_))
        rw [pow_add, ← Ideal.span_singleton_mul_span_singleton]
        exact Ideal.mul_mem_mul (Ideal.Quotient.eq_zero_iff_mem.1 hx) (Ideal.Quotient.eq_zero_iff_mem.1 hy)) f.2
    choose t ht using fun a b => Ideal.Quotient.mk_surjective (y a b)
    obtain rfl : (of t).map (mk _) = y := Matrix.ext ht
    exact ⟨⟨of t, hy⟩, spanIff_2.2 e⟩
  choose F hF using st
  let s : ∀ j, X j := Nat.rec ⟨g, a⟩ F
  have hs : ∀ j, affineHeightIdeal p (k + 1 + j) (s (j + 1)).1 (s j).1 := fun j => hF j _
  choose t ht using fun a b => MvPowerSeriesSliceCondition.subMemPow P.2 (fun j => (s j).1 a b) fun j =>
    Ideal.span_singleton_pow (p : A) j ▸ idealSpanSingletonLeSpanSingleton (by omega) (spanIffG (hs j)) a b
  have ht' : ∀ j, affineHeightIdeal p j (of t) (s j).1 := fun j => spanIffG fun a b => Ideal.span_singleton_pow (p : A) j ▸ ht a b j
  have h0 : ∀ j, affineHeightIdeal p (k + 1) (s j).1 g := Nat.rec spanIffG_3 fun j h => gInProof_2 (idealSpanSingletonLeSpanSingleton (by omega) (hs j)) h
  exact ⟨of t, existsIsAlgebraic_5 P fun j => spanIff_2.1 (ht' j) ▸ aevalIdentity_7 (s j).2 (Ideal.Quotient.factor (le (by omega))), 
    gInProof_2 (ht' (k + 1)) (h0 (k + 1))⟩

theorem contDiffAtInProof_2 : SmoothAdjoinCondition := fun _ _ _ σ => let ⟨c, c0, existsIsUnitFactorial⟩ := σ.existsIsUnitFactorial
  ⟨c, c0, fun _ _ _ hp hc _ A _ _ k P mvPolynomialInProof => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero mvPolynomialInProof.ne'
    exact existsSpanIdeal (existsIsUnitFactorial c le_rfl A (isUnitFactorial_2 hp hc (arithmeticEqMvPolynomial P))).1 P⟩

end PureShimura.PadicEtaleCharts.GMemOfEqOfMemTheory
