import P.TranscendenceValuations.UltraproductPlaces.Option
import P.TranscendenceValuations.UltraproductPlaces.OfPrimeLocalSubring
import P.TranscendenceValuations.UltraproductPlaces.IntermediateField
set_option autoImplicit false

namespace UniformBoundedness.OverValuationCondition_3
open Polynomial IntermediateField
variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsAlgClosed L]

theorem conj {a b : L} (h : IsAlgebraic K a) (e : aeval b (minpoly K a) = 0) : ∃ σ : L ≃ₐ[K] L, σ a = b := by
  have := algebraicClosure.isAlgClosure K L
  have b' : IsAlgebraic K b := ⟨_, minpoly.ne_zero h.isIntegral, e⟩
  obtain ⟨τ, t⟩ := minpoly.exists_algEquiv_of_root' (K := K) (L := algebraicClosure K L) (x := ⟨b, mem_algebraicClosure_iff.2 b'⟩)
    (y := ⟨a, mem_algebraicClosure_iff.2 h⟩) (Algebra.IsAlgebraic.isAlgebraic _) (Subtype.ext (by
      rw [IntermediateField.minpoly_eq]; exact (aeval_algHom_apply (algebraicClosure K L).val _ _).symm.trans e))
  exact (ValuationHeightToolkit.D.existsToRingEquivAlgEquiv _ τ).imp fun σ s => (s ⟨a, _⟩).trans (congrArg _ t)
variable (K) in
def subgroupInProof_8 (O : ValuationSubring L) (x : L) : Prop := O.valuation x ≤ 1 ∧
  ∀ (p : K[X]) m, O.valuation (algebraMap K L (p.coeff m)) ≤ O.valuation (aeval x p)
variable (K) in
def ValuationAlgebraMapCondition (O O' : ValuationSubring L) : Prop := ∀ a b : K, O.valuation (algebraMap K L a) ≤ O.valuation (algebraMap K L b) ↔
  O'.valuation (algebraMap K L a) ≤ O'.valuation (algebraMap K L b)
omit [IsAlgClosed L] in
theorem algebraicIndependentIdentity (O : ValuationSubring L) {x : L} (h : Transcendental K x) : ∃ O', ValuationAlgebraMapCondition K O' O ∧ subgroupInProof_8 K O' x ∧ O'.valuation x = 1 := by
  obtain ⟨O', a, b⟩ := ValuationHeightToolkit.comapEqMvPolynomial (O.comap (algebraMap K L)) (fun _ : Unit => x) (algebraicIndependent_unique_type_iff.2 h)
  have e : O'.valuation x = 1 := by simpa [MvPolynomial.support_X] using b (.X ())
  refine ⟨O', fun r s => by rw [← comapIffValuation_2, ← comapIffValuation_2, a], ⟨e.le, fun p m => ?_⟩, e⟩
  obtain ⟨P, p1, p2⟩ : ∃ P : MvPolynomial Unit K, p.coeff m = P.coeff (.single () m) ∧ aeval x p = MvPolynomial.aeval (fun _ => x) P := by
    induction p using Polynomial.induction_on' with
    | add p q a b => exact a.elim fun P a => b.elim fun Q b => ⟨P + Q, by simp [a, b]⟩
    | monomial i a => exact ⟨.monomial (.single () i) a, by simp [coeff_monomial, MvPolynomial.aeval_monomial]⟩
  rw [p1, p2, b]
  by_cases z : P.coeff (.single () m) = 0
  · simp [z]
  · exact Finset.le_sup (f := fun α => O'.valuation (algebraMap K L (P.coeff α))) (MvPolynomial.mem_support_iff.2 z)

theorem polynomialIdentity_2 [IsAlgClosed K] [CharZero K] {x : L} (hx : Transcendental K x) {l : ℕ} {H : Fin l → L} (alg : ∀ i, IsAlgebraic K⟮x⟯ (H i))
    (O : ValuationSubring L) {Z : Set K} (ne : Z.Nonempty) (z0 : 0 ∉ Z)
    (h : ∀ c : K, ∀ ζ ∈ Z, ∀ i, O.valuation (H i) ≤ O.valuation ((x - algebraMap K L c) * algebraMap K L ζ)) :
    ∃ (l' : ℕ) (H' : Fin l' → K), (∀ ζ ∈ Z, ∀ i, O.valuation (algebraMap K L (H' i)) ≤ O.valuation (algebraMap K L ζ)) ∧
      ∀ (O' : ValuationSubring L) (ζ : K), ζ ≠ 0 → (∀ q : ℚ, O'.valuation (algebraMap K L q) ≤ 1) →
        (∀ i, O'.valuation (algebraMap K L (H' i)) ≤ O'.valuation (algebraMap K L ζ)) → ∃ (valuationSubringK : ValuationSubring L) (c a : K), a ≠ 0 ∧
          ValuationAlgebraMapCondition K valuationSubringK O' ∧ subgroupInProof_8 K valuationSubringK ((x - algebraMap K L c) / algebraMap K L a) ∧
            ∀ i, valuationSubringK.valuation (H i) ≤ valuationSubringK.valuation ((x - algebraMap K L c) * algebraMap K L ζ) := by
  classical
  have := charZero_of_injective_algebraMap (algebraMap K L).injective
  have nz : ∀ p : K[X], p ≠ 0 → aeval x p ≠ 0 := fun p a b => hx ⟨p, a, b⟩
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin l → L), ∀ σ : L ≃ₐ[K⟮x⟯] L, σ ∘ H ∈ S := ⟨(Set.Finite.pi' fun i =>
    rootSet_finite (minpoly K⟮x⟯ (H i)) L).toFinset, fun σ => (Set.Finite.mem_toFinset _).2 fun i =>
      (mem_rootSet_of_ne (minpoly.ne_zero (alg i).isIntegral)).2 (by simp [aeval_algHom_apply])⟩
  obtain ⟨g, hg⟩ : ∃ g : Fin (S.card * l + 1) → L, ∀ t, g t = ∑ k, (t.1 : L) ^ k.1 * H k := ⟨_, fun _ => rfl⟩
  have ga : ∀ t, IsIntegral K⟮x⟯ (g t) := fun t => hg t ▸ IsIntegral.sum _ fun k _ =>
    ((isAlgebraic_nat _).isIntegral.pow _).mul (alg k).isIntegral
  obtain ⟨χ, hχ⟩ : ∃ χ : _ → L[X], ∀ t, χ t = (minpoly K⟮x⟯ (g t)).map (algebraMap _ L) := ⟨_, fun _ => rfl⟩
  have hYIdentity : ∀ t, χ t ≠ 0 := fun t => hχ t ▸ map_ne_zero (minpoly.ne_zero (ga t))
  choose P Q LatticeSubmoduleCondition natDegreeEqEval using fun t i => show ∃ P Q : K[X], Q ≠ 0 ∧ (χ t).coeff 0 / (χ t).coeff (i + 1) = aeval x P / aeval x Q by
    obtain ⟨P, Q, e⟩ := (mem_adjoin_simple_iff K _).1 ((minpoly K⟮x⟯ (g t)).coeff 0 / (minpoly K⟮x⟯ (g t)).coeff (i + 1)).2
    rw [hχ, coeff_map, coeff_map]
    by_cases z : Q = 0
    exacts [⟨0, 1, one_ne_zero, e.trans (by simp [z])⟩, ⟨P, Q, z, e⟩]
  obtain ⟨c, -, hc⟩ := Set.exists_min_image (insert 0 (⋃ p : (t : _) × Fin (χ t).natDegree, (P p.1 p.2).rootSet K))
    (fun c => O.valuation (x - algebraMap K L c)) ((Set.finite_iUnion fun _ => rootSet_finite _ _).insert _) ⟨0, .inl rfl⟩
  have h := h c
  have matrixAddBoundGt : ∀ a : K, a ≠ 0 → Transcendental K ((x - algebraMap K L c) / algebraMap K L a) := fun a a0 t => hx (by
    simpa [a0] using (t.mul (isAlgebraic_algebraMap a)).add (isAlgebraic_algebraMap c))
  have ev : ∀ p : K[X], ((taylor c p).map (algebraMap K L)).eval (x - algebraMap K L c) = aeval x p := fun p => by
    rw [map_taylor, taylor_eval_sub, eval_map_algebraMap]
  have x0 : x - algebraMap K L c ≠ 0 := by simpa using nz _ (X_sub_C_ne_zero c)
  have fx : ∀ σ : L ≃ₐ[K⟮x⟯] L, σ (x - algebraMap K L c) = x - algebraMap K L c ∧ ∀ a, σ (algebraMap K L a) = algebraMap K L a :=
    fun σ => ⟨σ.commutes (AdjoinSimple.gen K x - algebraMap K _ c), fun a => σ.commutes (algebraMap K _ a)⟩
  have finrankEqProd : ∀ t, ∀ i < (χ t).natDegree, ∀ m, O.valuation (algebraMap K L ((taylor c (P t i)).coeff m)) *
      O.valuation (x - algebraMap K L c) ^ m ≤ O.valuation (aeval x (P t i)) := fun t i p m => by
    rw [← ev, ← coeff_map]
    refine isOpenMemTarget _ _ _ (fun r a b => ?_) m
    obtain ⟨r, rfl⟩ := (IsAlgClosed.splits _).mem_range_of_isRoot ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).1 a) b
    rw [sub_sub, ← map_add]
    refine hc _ (.inr (Set.mem_iUnion.2 ⟨⟨t, i, p⟩, mem_rootSet.2 ⟨fun z : P t i = 0 => a (by simp [z]), ?_⟩⟩))
    rw [add_comm]
    exact (taylor_eval c _ r).symm.trans ((isRoot_map_iff (algebraMap K L).injective).1 b)
  obtain ⟨z, hz⟩ : ∃ z, x - algebraMap K L c = z := ⟨_, rfl⟩
  rw [hz] at h matrixAddBoundGt ev x0 fx finrankEqProd
  choose i i1Impl i2Impl i3Impl using fun t => option O.valuation (hYIdentity t) (x := g t) (by simp [hχ])
    (ne.image fun ζ => O.valuation (z * algebraMap K L ζ)) (Set.forall_mem_image.2 fun ζ a => hg t ▸ O.valuation.map_sum_le fun k _ =>
      (map_mul _ _ _).trans_le ((mul_le_mul' ((O.valuation_le_one_iff _).2 (pow_mem (natCast_mem O _) _)) (h ζ a k)).trans_eq (one_mul _)))
  choose j hj using fun t => evalLeCoeff O.valuation ((taylor c (Q t (i t))).map (algebraMap K L)) z
  simp only [ev, coeff_map] at hj
  have q0 : ∀ t, algebraMap K L ((taylor c (Q t (i t))).coeff (j t)) ≠ 0 := fun t e => nz _ (LatticeSubmoduleCondition t (i t)) (by simpa [e] using hj t)
  obtain ⟨H', f⟩ := isHomogeneousIdentity (ι := (t : _) × Fin ((taylor c (P t (i t))).natDegree + 1))
    (fun p => (taylor c (P p.1 (i p.1))).coeff p.2 / (taylor c (Q p.1 (i p.1))).coeff (j p.1)) (·.2) (fun p => j p.1 + (i p.1 + 1))
    (fun p => i p.1 + 1) fun _ => Nat.succ_pos _
  refine ⟨_, H' ∘ (Fintype.equivFin _).symm, fun ζ a k => (f _ (O.valuation.comap (algebraMap K L)) ζ (ne_of_mem_of_not_mem a z0)).1 _
    (O.valuation.ne_zero_iff.2 x0) (fun ⟨t, m⟩ => ?_) _, fun O' ζ n r b => ?_⟩
  · have := i3Impl t _ ⟨ζ, a, rfl⟩
    rw [natDegreeEqEval, map_div₀, div_le_iff₀' (O.valuation.pos_iff.2 (nz _ (LatticeSubmoduleCondition _ _)))] at this
    simp only [Valuation.comap_apply, map_div₀]
    rw [div_mul_eq_mul_div, div_le_iff₀' (O.valuation.pos_iff.2 (q0 t)), pow_add, mul_assoc, ← mul_pow, ← map_mul, ← mul_assoc]
    exact ((finrankEqProd t _ (i1Impl t) m).trans this).trans (mul_le_mul_left (hj t) _)
  obtain ⟨a, a0, k⟩ := (f _ (O'.valuation.comap (algebraMap K L)) ζ n).2 fun p => by simpa using b (Fintype.equivFin _ p)
  clear f b h i3Impl finrankEqProd hj hc
  obtain ⟨W, w1Impl, ⟨submoduleInProof_20, w2Impl⟩, submoduleExpSym⟩ := algebraicIndependentIdentity O' (matrixAddBoundGt a a0)
  have a1 := (map_ne_zero (algebraMap K L)).2 a0
  rw [map_div₀, div_eq_one_iff_eq (W.valuation.ne_zero_iff.2 a1)] at submoduleExpSym
  choose σ hσ using fun t => show ∃ σ : L ≃ₐ[K⟮x⟯] L, W.valuation (σ (g t)) ≤ W.valuation (z * algebraMap K L ζ) by
    by_contra u
    refine (polynomialIdentity_7 W.valuation _ (hYIdentity t) (W.valuation (z * algebraMap K L ζ)) (fun s e => not_le.1 fun y => u ?_) (i t)).not_ge ?_
    · rw [hχ, IsRoot, eval_map_algebraMap] at e
      exact (conj (ga t).isAlgebraic e).imp fun _ e => (congrArg _ e).trans_le y
    have primrecGtUnpair := w2Impl ((taylor c (Q t (i t))).comp (C a * X)) (j t)
    rw [comp_C_mul_X_coeff, aeval_comp, map_mul (aeval _), aeval_C, aeval_X, mul_div_cancel₀ _ a1, ← eval_map_algebraMap, ev] at primrecGtUnpair
    rw [← div_le_iff₀' (W.valuation.pos_iff.2 (i2Impl t)), ← map_div₀, natDegreeEqEval, map_div₀, div_le_iff₀' (W.valuation.pos_iff.2 (nz _ (LatticeSubmoduleCondition _ _))),
      ← ev (P _ _), eval_map_algebraMap, aeval_eq_sum_range, Finset.sum_range]
    refine W.valuation.map_sum_le fun m _ => le_trans ?_ (mul_le_mul_left primrecGtUnpair _)
    have := (w1Impl (_ * a ^ m.1) (a ^ (j t + (i t + 1)) * ζ ^ (i t + 1))).2 (by simpa only [map_mul, map_pow, Valuation.comap_apply] using k ⟨t, m⟩)
    simp only [map_mul, map_pow, map_div₀, Algebra.smul_def, submoduleExpSym] at this ⊢
    rwa [div_mul_eq_mul_div, div_le_iff₀' (W.valuation.pos_iff.2 (q0 t)), pow_add, mul_assoc, ← mul_pow, ← mul_assoc] at this
  clear k q0 natDegreeEqEval ev i2Impl
  obtain ⟨s, -, u⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := Finset.univ) (f := fun t => σ t ∘ H) (n := l)
    (fun t _ => hS _) (by simp)
  obtain ⟨t₀, u0⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt u)
  refine ⟨W.comap (σ t₀ : L →+* L), c, a, a0, ?_⟩
  rw [hz]
  have padicIntDistinct : ∀ a b, (W.comap (σ t₀ : L →+* L)).valuation a ≤ (W.comap (σ t₀ : L →+* L)).valuation b ↔
      W.valuation (σ t₀ a) ≤ W.valuation (σ t₀ b) := comapIffValuation_2 W _
  have subringInProof_8 : σ t₀ (z / algebraMap K L a) = z / algebraMap K L a := by rw [map_div₀, (fx _).1, (fx _).2]
  refine ⟨fun p q => by rw [padicIntDistinct, (fx _).2, (fx _).2, w1Impl], ⟨((padicIntDistinct _ 1).2 (by rwa [subringInProof_8, map_one, map_one])).trans_eq (map_one _),
    fun p m => (padicIntDistinct _ _).2 ?_⟩, fun m => (padicIntDistinct _ _).2 ?_⟩
  · rw [(fx _).2]
    exact (w2Impl p m).trans_eq (congrArg _ ((congrArg (aeval · p) subringInProof_8.symm).trans (aeval_algHom_apply ((σ t₀).restrictScalars K) _ p)))
  rw [map_mul (σ t₀), (fx _).1, (fx _).2]
  refine homogeneousComponentMemV W.valuation (fun q => by simpa using (w1Impl q 1).2 (by simpa using r q)) (Fin.val_injective.comp
    (Finset.orderEmbOfCardLe _ u.le).injective) (σ t₀ ∘ H) (fun y => le_of_eq_of_le (congrArg _ ?_)
      (hσ (Finset.orderEmbOfCardLe _ u.le y))) m
  rw [(Finset.mem_filter.1 u0).2.trans (Finset.mem_filter.1 (Finset.orderEmbOfCardLe_mem _ u.le y)).2.symm, hg]
  simp

end UniformBoundedness.OverValuationCondition_3
