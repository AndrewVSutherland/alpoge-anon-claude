import P.TranscendenceValuations.ValuationHeightBounds.OverAlgebraicClosure
import P.TranscendenceValuations.ValuationHeightBounds.PlaceAlgebraMap

set_option autoImplicit false
noncomputable section
namespace UniformPoints.MemSetOfEqOfInjectiveTheory
open MvPolynomial FunctionFieldHeights
open Filter hiding map
section
variable {k K ι τ τ' τ'' : Type} [Field k] [Field K] [Algebra k K] [Fintype ι] {y : ι → K}
theorem uniformPoints_175 {g g' : ℕ} {F : MvPolynomial τ K} {G : MvPolynomial τ' K} {H : MvPolynomial τ'' K} (h : UniformPoints.Le k y g F G) (h' : UniformPoints.Le k y g' G H) : UniformPoints.Le k y (g + g') F H := by
  obtain ⟨φ, toOverBaseChange, h⟩ := h
  obtain ⟨ψ, castAddEqEval, h'⟩ := h'
  refine ⟨ψ * φ, mul_ne_zero castAddEqEval toOverBaseChange, fun O o => ?_⟩
  rw [map_mul, mul_assoc, add_comm g, pow_add, ← mul_assoc (genIdentity O H)]
  exact (mul_le_mul_right (h O o) _).trans ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_left (h' O o) _))
theorem uniformPoints_156 (valuationBound_15 : UniformPoints.ValuationSubringMvPolynomial_2) {F G : MvPolynomial τ K} (h : F ∣ G) (EvalEvalCondition : G ≠ 0) (g : ℕ) : UniformPoints.Le k y g F G := by
  obtain ⟨R, rfl⟩ := h
  obtain ⟨a, ha⟩ := support_nonempty.2 (right_ne_zero_of_mul EvalEvalCondition)
  refine ⟨R.coeff a, mem_support_iff.1 ha, fun O _ => ?_⟩
  rw [valuationBound_15, mul_comm]
  exact (mul_le_mul_right (Finset.le_sup (f := fun α => O.valuation (R.coeff α)) ha) _).trans (le_mul_of_one_le_right' (one_le_pow_of_one_le' (le_max_left _ _) g))
end

theorem powIffCast (prodLeSum : submoduleInProof_65.DifferentiableContinuousCondition) (sym : UniformPoints.SubmoduleMvPolynomialCondition_2) (oneLtLog : UniformPoints.MvPolynomialSubgroupCondition) (uniformPoints_18 : UniformPoints.MvPolynomialCoeffCondition_3) (uniformPoints_67 : UniformPoints.MatrixMvPolynomialCondition_15) (valuationBound_15 : UniformPoints.ValuationSubringMvPolynomial_2) : UniformPoints.MvPolynomialMatrixCondition_6 := by
  classical
  rintro k K _ _ _ _ fg ι _ _ ac ne τ y hy ν _ μ W δ x x' hX ⟨E, _, _, _, α, v, v', hvImpl, hv', hw⟩
  have oneLtLog := oneLtLog k K fg ι ac ne τ y hy
  have d0 (F : MvPolynomial τ K) (n : ℕ) (h : matrixInProof_16 k y n F) : F ≠ 0 := (uniformPoints_18 k K fg ι ac ne τ y hy F).2.2 ⟨n, h⟩
  obtain ⟨d1, d2⟩ := uniformPoints_67 k K fg ι ac ne τ y hy
  obtain ⟨r1, r2, -⟩ := prodLeSum k E
  obtain ⟨κ, a, inj, sp, li⟩ := exists_linearIndependent' k μ
  have : Finite κ := .of_injective a inj
  have := Fintype.ofFinite κ
  choose c hc using fun j => (Submodule.mem_span_range_iff_exists_fun k).1 (sp.ge (Submodule.subset_span ⟨j, rfl⟩))
  clear sp
  generalize μ ∘ a = β at li hc
  let F : (κ → k) → MvPolynomial τ K := fun t => ∑ l, t l • β l
  let p : (ν → k) → κ → k := fun t l => ∑ j, c j l * t j
  let α' : κ → E := fun l => ∑ j, c j l • α j
  have morGt_2 (t) : F (p t) = ∑ j, t j • μ j := by
    simp only [F, p, ← hc, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  let TwoFamGenSymData (w : PlaceImpl k E) (T : κ → k) : Prop := subringInProof_34 w α' T ∧ matrixInProof_16 k y δ (F T)
  have valuationLtOne (w) (t) (h : subringInProof_34 w α t) : TwoFamGenSymData w (p t) := ⟨fun l => by
    convert PlaceImpl.WithTopCondition.mprInProof (s := Finset.univ) fun j _ => (h j).smul (c j l) using 1
    simp only [α', p, mul_sub, Finset.sum_sub_distrib, Algebra.smul_def, map_sum, map_mul], morGt_2 t ▸ hX t (hw w t h)⟩
  have supportLeLog : {w | ¬ ∃ T, TwoFamGenSymData w T}.Finite := (placeAlgebraMap α).subset fun w h ⟨t, ht⟩ => h ⟨_, valuationLtOne w t ht⟩
  have subfieldInProof_4 (t) (h : t ≠ 0) : F t ≠ 0 := fun e => h (funext (Fintype.linearIndependent_iff.1 li t e))
  have powerSeries {w T} (h : TwoFamGenSymData w T) : T ≠ 0 := fun e => d0 _ _ h.2 (by simp [F, e])
  have Fs (c : k) (t) : F (c • t) = C (algebraMap k K c) * F t := by
    refine Eq.trans ?_ (Algebra.smul_def c (F t))
    simp only [F, Finset.smul_sum, smul_smul, Pi.smul_apply, smul_eq_mul]
  have key {w T t} (h : TwoFamGenSymData w T) (h' : t ≠ 0 ∧ ∃ e : E, subringInProof_34 w (e • α') t) : matrixInProof_16 k y δ (F t) ∧ F T ∣ F t ∧ F t ∣ F T := by
    obtain ⟨t0, e, he⟩ := h'
    obtain ⟨c, c0, rfl⟩ := tIdentity_24 h.1 he (powerSeries h) t0
    refine ⟨?_, Fs c T ▸ dvd_mul_left _ _, Dvd.intro_left _ ((Fs c⁻¹ _).symm.trans (by rw [inv_smul_smul₀ c0]))⟩
    have := (d2 _ _ δ (d1 _ ((map_ne_zero (algebraMap k K)).2 c0))).1 _ h.2
    rwa [zero_add, ← Fs] at this
  have dp {I : Type} (s : Finset I) (G : I → MvPolynomial τ K) (h : ∀ i ∈ s, matrixInProof_16 k y δ (G i)) : matrixInProof_16 k y (s.card * δ) (∏ i ∈ s, G i) := by
    induction s using Finset.cons_induction with
    | empty => simpa using d1 1 one_ne_zero
    | cons i s n ih =>
      rw [Finset.prod_cons, Finset.card_cons, add_mul, one_mul, add_comm]
      exact (d2 _ _ _ (h i (Finset.mem_cons_self _ _))).1 _ (ih fun j m => h j (Finset.mem_cons_of_mem m))
  have mulIdentity_9 {G : MvPolynomial τ K} (h : matrixInProof_16 k y δ G) (n : ℕ) : matrixInProof_16 k y (n * δ) (G ^ n) := by simpa using dp (Finset.range n) (fun _ => G) fun _ _ => h
  have α0 : α' ≠ 0 := fun e => powerSeries (valuationLtOne v x hvImpl) (funext fun l => xEqY_43 ((valuationLtOne v x hvImpl).1 l) (by simp [e]))
  generalize submoduleInProof_65.genusImpl k E = g at r1 r2
  have mulMemOfReal {P S} (hP : TwoFamGenSymData P S) {Z : Finset (PlaceImpl k E)} (ne : Z.Nonempty) (n : P ∉ Z) {T : PlaceImpl k E → κ → k} (hT : ∀ w ∈ Z, TwoFamGenSymData w (T w)) :
      UniformPoints.Le k y 0 (∏ w ∈ Z, F (T w)) (F S ^ (g + Z.card)) := by
    obtain ⟨χ, c1, c2, c3Impl, ofNatCond⟩ := aevalIdentity_3 (fun D D' => (r1 D).2.2 D') P Z ne n
    obtain ⟨R, hR⟩ := sym k E χ c1 κ α' α0
    choose u t e1 e2 e3Impl using hR
    have e4 (c : k) : aevalEqPolynomial_2 (algebraMap k K c) (aeval (fun o : Option κ => o.elim (X none) fun l => rename some (β l)) R) = ∏ i, F (t c i) := by
      refine (aevalIdentity_346 β c R).trans ((congrArg (aeval β) (e1 c)).trans ?_)
      simp only [F, map_prod, map_sum, map_mul, aeval_C, aeval_X, Algebra.smul_def]
    have e5 (c) : ∏ i, F (t c i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => subfieldInProof_4 _ (e3Impl c i).1
    obtain ⟨m, B, b1Impl, b2Impl, b3Impl⟩ := oneLtLog _ fun c => e4 c ▸ e5 c
    simp only [e4] at b2Impl b3Impl
    have fb (c) (i) : (u c i).WithTopCondition (χ - algebraMap k E c) 1 := (e2 c).le ⟨i, rfl⟩
    have b4Impl : ∀ᶠ c in cofinite, ∀ i, ∃ T, TwoFamGenSymData (u c i) T := by
      refine (supportLeLog.biUnion (t := fun w => {c | w.WithTopCondition (χ - algebraMap k E c) 1}) fun w _ => Set.Subsingleton.finite fun c h c' h' => xEqY_43 h h').subset fun c h => ?_
      obtain ⟨i, hi⟩ := not_forall.1 h
      exact Set.mem_biUnion hi (fb c i)
    obtain ⟨c, pointSubmoduleLePow, phiInProof⟩ := (b3Impl.and b4Impl).exists
    have phiInProof_2 := ((d2 _ _ _ pointSubmoduleLePow).2 _ _ (dp Finset.univ _ fun i _ => (phiInProof i).elim fun _ h => (key h (e3Impl c i)).1) (uniformPoints_156 valuationBound_15 dvd_rfl (e5 c) 0)).1
    have mvPolynomialInProof (i) := key (c3Impl _ (fb 0 i) ▸ hP : TwoFamGenSymData (u 0 i) S) (e3Impl 0 i)
    have aclInProof := ((d2 _ _ _ (dp Finset.univ _ fun i _ => (mvPolynomialInProof i).1)).2 _ _ b1Impl (b2Impl 0)).2
    rw [Nat.sub_eq_zero_of_le phiInProof_2] at aclInProof
    choose j hj using fun w : Z => (e2 1).ge (ofNatCond w w.2)
    have mulIdentity_23 : Function.Injective j := fun w w' e => Subtype.ext ((hj w).symm.trans ((congrArg _ e).trans (hj w')))
    have v1 : ∏ w ∈ Z, F (T w) ∣ ∏ i, F (t 1 i) := by
      rw [← Finset.prod_coe_sort]
      refine (Finset.prod_dvd_prod_of_dvd _ (fun w => F (t 1 (j w))) fun w _ => (key ((hj w).symm ▸ hT w w.2 : TwoFamGenSymData (u 1 (j w)) (T w)) (e3Impl 1 _)).2.1).trans ?_
      rw [← Finset.prod_image (f := fun i => F (t 1 i)) mulIdentity_23.injOn]
      exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
    have v0 : ∏ i, F (t 0 i) ∣ F S ^ (g + Z.card) := (Finset.prod_dvd_prod_of_dvd _ (fun _ => F S) fun i _ => (mvPolynomialInProof i).2.2).trans (by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; exact pow_dvd_pow _ c2)
    exact uniformPoints_175 (g := 0) (g' := 0) (uniformPoints_175 (g := 0) (g' := 0) (uniformPoints_175 (g := 0) (g' := 0) (uniformPoints_156 valuationBound_15 v1 (e5 1) 0) (b2Impl 1)) aclInProof) (uniformPoints_156 valuationBound_15 v0 (pow_ne_zero _ (d0 _ _ hP.2)) 0)
  refine ⟨0 + g * δ + (0 + g * δ), fun J => ?_⟩
  rcases J.eq_zero_or_pos with rfl | J0Impl
  · exact uniformPoints_156 valuationBound_15 (by simp) (by simp) _
  have := (r2 v).elim fun ζ h => infinitePlaceInProof_26 h.1.1
  obtain ⟨Z, z1Impl, rfl⟩ := ((supportLeLog.insert v).insert v').infinite_compl.exists_subset_card_eq J
  have z2Impl (w) (h : w ∈ Z) : w ≠ v' ∧ w ≠ v ∧ ∃ T, TwoFamGenSymData w T := by simpa only [Set.mem_compl_iff, Set.mem_insert_iff, not_or, Set.mem_setOf_eq, not_not] using z1Impl h
  choose! T hT using fun w h => (z2Impl w h).2.2
  have ne := Finset.card_pos.1 J0Impl
  have s : (g + Z.card) * δ - Z.card * δ = g * δ := by rw [add_mul, Nat.add_sub_cancel]
  have g1 := valuationLtOne v x hvImpl
  have g2 := valuationLtOne v' x' hv'
  have l {P S} (h : TwoFamGenSymData P S) : UniformPoints.Le k y 0 (F S ^ Z.card) (F S ^ (g + Z.card)) := uniformPoints_156 valuationBound_15 (pow_dvd_pow _ (Nat.le_add_left _ _)) (pow_ne_zero _ (d0 _ _ h.2)) 0
  rw [← morGt_2, ← morGt_2]
  exact uniformPoints_175 (uniformPoints_175 (l g2) (s ▸ ((d2 _ _ _ (dp Z _ fun w h => (hT w h).2)).2 _ _ (mulIdentity_9 g2.2 _) (mulMemOfReal g2 ne (fun h => (z2Impl _ h).1 rfl) hT)).2))
    (uniformPoints_175 (mulMemOfReal g1 ne (fun h => (z2Impl _ h).2.1 rfl) hT) (s ▸ ((d2 _ _ _ (mulIdentity_9 g1.2 _)).2 _ _ (mulIdentity_9 g1.2 _) (l g1)).2))

end UniformPoints.MemSetOfEqOfInjectiveTheory
