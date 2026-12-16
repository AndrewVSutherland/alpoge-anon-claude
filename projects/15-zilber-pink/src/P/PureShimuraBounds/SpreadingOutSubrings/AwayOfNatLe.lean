import P.PureShimuraBounds.SpreadingOutSubrings.LiePlaceMaxCondition
import P.PureShimuraBounds.ModelsAndOptimalHeights.ValuationLtOne

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PureShimuraBounds.C.submoduleInProof_25
open Matrix MvPolynomial K K.P AckLeAckLtAckRightTheory
variable {c : Sc} {τ τ' ι U U' : Type} [Fintype τ] [Fintype τ'] [CommRing U] [CommRing U'] {υ : τ → U} {a b : U} {i j k R : ℕ}

attribute [local irreducible] finrankEqSubmodule
omit [Fintype τ] in
theorem pullPosSemidef {f : MvPolynomial τ ℤ} (p : matrixInProof_9 R f) (l : 2 ≤ R) (t : τ) : matrixInProof_9 (finrankEqSubmodule^[4] R) (pderiv t f) := by
  classical
  refine ⟨le_trans (Finset.sup_le fun m h => le_trans ?_ (le_totalDegree (s := m + Finsupp.single t 1)
    (mem_support_iff.2 (left_ne_zero_of_mul (coeff_pderiv f m ▸ mem_support_iff.1 h))))) (p.1.trans (xLePow_2 4 _)), fun m => ?_⟩
  · rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl]
    exact Nat.le_add_right _ _
  rw [coeff_pderiv]
  by_cases o : m + Finsupp.single t 1 ∈ f.support
  · have := (monomial_le_degreeOf t o).trans ((degreeOf_le_totalDegree f t).trans p.1)
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this
    exact subringCard_2 (p.2 _) (subringInProof_14 (K := ℤ) (c := m t + 1) (abs_le.2 ⟨by omega, by omega⟩) (by omega)) l
  · rw [notMem_support_iff.1 o, zero_mul]; exact subringCard ((by omega : 1 ≤ R).trans (xLePow_2 4 _))
class subringInProof (c : Sc) (υ : τ → U) (a : U) (j : outParam ℕ) : Prop where
  n : Fintype.card τ ≤ c.mvPolynomialInProof_3 j
  h : ∃ f : MvPolynomial τ ℤ, matrixInProof_9 (c.mvPolynomialInProof_3 j) f ∧ a = aeval υ f
namespace subringInProof
theorem up (h : subringInProof c υ a i) (l : i ≤ j := by omega) : subringInProof c υ a j := ⟨h.n.trans (c.up l), h.h.imp fun _ q => ⟨matrixInProof_46 q.1 (c.up l), q.2⟩⟩
theorem subringLinearMap (k : ℕ) [h : subringInProof c υ a j] (l : j ≤ k := by decide) : subringInProof c υ a k := h.up l
theorem existsArithmeticAbelianHeights [h : mulIdentity c (Fintype.card τ) k] (t : τ) : subringInProof c υ (υ t) k := ⟨h.le, X t, matrixMvPolynomial_2 (starIdentity (c.factorialBoundIdentity k)) t, (aeval_X _ _).symm⟩
section
variable [mulIdentity c (Fintype.card τ) k]
instance int {z : ℤ} [h : mulIdentity c z.natAbs i] : subringInProof c υ (z : U) (max k i) := ⟨subgroupEquivEval c _ _, C z, matrixMvPolynomial_4 (subringInProof_14 (K := ℤ)
  ((Int.natCast_natAbs z).ge.trans (Int.ofNat_le.2 (subgroupEquivEval c _ _))) (starIdentity (c.factorialBoundIdentity _))), by simp⟩
instance contDiffAtEqFderiv_2 {n : ℕ} [h : mulIdentity c n i] : subringInProof c υ (n : U) (max k i) := Int.cast_natCast (R := U) n ▸ int (z := n) (h := h)
instance aevalIff : subringInProof c υ (0 : U) (max k 0) := Nat.cast_zero (R := U) ▸ contDiffAtEqFderiv_2 (h := ⟨Nat.zero_le _⟩)
instance ackMembership : subringInProof c υ (1 : U) (max k 0) := Nat.cast_one (R := U) ▸ contDiffAtEqFderiv_2 (h := ⟨starIdentity c.factorialBound⟩)
instance mapDomainEqDegree : subringInProof c υ (2 : U) (max k 0) := contDiffAtEqFderiv_2 (n := 2) (h := ⟨starIdentity c.factorialBound⟩)
variable {t : Finset ι} {f : ι → U} [mulIdentity c t.card i]
theorem mprInProof (h : ∀ x ∈ t, subringInProof c υ (f x) j) : subringInProof c υ (∑ x ∈ t, f x) (max k (max i j) + 1) := by
  choose! g p e using fun x q => ((h x q).up (j := max k (max i j))).h
  exact ⟨subgroupEquivEval c _ _, ∑ x ∈ t, g x, matrixInProof_46 (matrixMonomial (subgroupEquivEval c _ _) p) (c.mulEqDiagonal _ 4), by rw [map_sum]; exact Finset.sum_congr rfl e⟩
theorem inlMemInr (h : ∀ x ∈ t, subringInProof c υ (f x) j) : subringInProof c υ (∏ x ∈ t, f x) (max k (max i j) + 1) := by
  choose! g p e using fun x q => ((h x q).up (j := max k (max i j))).h
  exact ⟨subgroupEquivEval c _ _, ∏ x ∈ t, g x, matrixInProof_46 (submoduleMemCard (subgroupEquivEval c _ _) (subgroupEquivEval c _ _) p) (c.mulEqDiagonal _ 8), by rw [map_prod]; exact Finset.prod_congr rfl e⟩
instance [h : ∀ x, subringInProof c υ (f x) j] : subringInProof c υ (∑ x ∈ t, f x) (max k (max i j) + 1) := mprInProof fun x _ => h x
instance [h : ∀ x, subringInProof c υ (f x) j] : subringInProof c υ (∏ x ∈ t, f x) (max k (max i j) + 1) := inlMemInr fun x _ => h x
end
section
variable [h : subringInProof c υ a i] [h' : subringInProof c υ b j]
instance computableGt_2 {p : Prop} {_ : Decidable p} : subringInProof c υ (if p then a else b) (max i j) := by split_ifs; exacts [h.up, h'.up]
instance add : subringInProof c υ (a + b) (max i j + 1) := by
  have : mulIdentity c (Fintype.card τ) i := ⟨h.n⟩
  simpa using (inferInstance : subringInProof c υ (∑ x : Bool, if x then a else b) _).up
instance mul : subringInProof c υ (a * b) (max i j + 1) := by
  have : mulIdentity c (Fintype.card τ) i := ⟨h.n⟩
  simpa using (inferInstance : subringInProof c υ (∏ x : Bool, if x then a else b) _).up
omit h' in
instance existsCharZeroIsAlgClosed : subringInProof c υ (-a) (i + 1) := by
  have : mulIdentity c (Fintype.card τ) i := ⟨h.n⟩
  have : mulIdentity c (-1 : ℤ).natAbs 0 := ⟨starIdentity c.factorialBound (k := 1)⟩
  simpa using (inferInstance : subringInProof c υ ((-1 : ℤ) * a) _).up
omit h' in
instance pow {n : ℕ} [mulIdentity c n j] : subringInProof c υ (a ^ n) (max i j + 1) := by
  have : mulIdentity c (Fintype.card τ) i := ⟨h.n⟩
  simpa using (inferInstance : subringInProof c υ (∏ _ ∈ Finset.range n, a) _).up
instance intermediateFieldGt : subringInProof c υ (a - b) (max i (j + 1) + 1) := (sub_eq_add_neg a b).symm ▸ inferInstance
end
section
variable [mulIdentity c (Fintype.card τ) k] {n : ℕ} [mulIdentity c n i] {M : Matrix (Fin n) (Fin n) U} [h : ∀ p q, subringInProof c υ (M p q) j]
instance det : subringInProof c υ M.det (max k (max i j) + 3) := by
  have : mulIdentity c (Fintype.card (Equiv.Perm (Fin n))) (i + 1) := mulIdentity.continuousAtGt Fintype.card_perm
  have (e : ℤˣ) : mulIdentity c (e : ℤ).natAbs 0 := ⟨(Int.units_natAbs e).trans_le (starIdentity c.factorialBound)⟩
  rw [det_apply']
  exact up inferInstance
instance countableLeIntermediateField {p q} : subringInProof c υ (M.adjugate p q) (max k (max i j) + 3) := by
  have (u v : Fin n) : subringInProof c υ (M.updateRow q (Pi.single p 1) u v) (max k j) := by
    rw [updateRow_apply, Pi.single_apply]; exact up inferInstance
  rw [adjugate_apply]
  exact up inferInstance
end
variable {x : τ' → U'} {a' : U'} (ψ : U' →+* U) [n : mulIdentity c (Fintype.card τ) j] (h : subringInProof c x a' j) (h' : ∀ t, subringInProof c υ (ψ (x t)) j)
include h h'
theorem ev : subringInProof c υ (ψ a') (j + 1) := by
  obtain ⟨f, p, rfl⟩ := h.h
  choose g q e using fun t => (h' t).h
  refine ⟨subgroupEquivEval c _ _, bind₁ g f, matrixInProof_46 (matrixBind n.le h.n (starIdentity (c.factorialBoundIdentity j)) q p) (c.mulEqDiagonal _ 28), ?_⟩
  rw [aeval_bind₁, ← funext e]
  exact comp_aeval_apply x ψ.toIntAlgHom f
theorem aevalEqPolynomial (d : Derivation ℤ U U) (hd : ∀ t, subringInProof c υ (d (ψ (x t))) j) : subringInProof c υ (d (ψ a')) (j + 4) := by
  classical
  obtain ⟨f, p, rfl⟩ := h.h
  have e (f : MvPolynomial τ' ℤ) : d (ψ (aeval x f)) = ∑ t, ψ (aeval x (pderiv t f)) * d (ψ (x t)) := by
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add p q u v => simp only [map_add, u, v, add_mul, Finset.sum_add_distrib]
    | mul_X p i u =>
      simp only [map_mul, map_add, aeval_X, Derivation.leibniz, u, smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
        mul_assoc, pderiv_X, Pi.single_apply]
      simp [apply_ite]
  have (t : τ') : subringInProof c υ (ψ (aeval x (pderiv t f))) (j + 1 + 1) := ev ψ (n := ⟨subgroupEquivEval c _ _⟩) ⟨h.n.trans c.up, _,
    matrixInProof_46 (pullPosSemidef p (starIdentity (c.factorialBoundIdentity j)) t) (c.mulEqDiagonal _ 4), rfl⟩ fun t => (h' t).up
  have : mulIdentity c (Fintype.card τ') j := ⟨h.n⟩
  rw [e]
  exact up inferInstance
omit n h h'
theorem logHeightLeFinrank_2 [n : mulIdentity c (Fintype.card τ) j] [mulIdentity c R 0] {f : MvPolynomial τ ℤ} (h : TotalDegreeCondition R f) : subringInProof c υ (aeval υ f) j :=
  ⟨n.le, f, ⟨h.1.trans (subgroupEquivEval c _ _), fun m => subringInProof_14 (K := ℤ) ((h.2 m).trans (Int.ofNat_le.2 (subgroupEquivEval c _ _))) (starIdentity (c.factorialBoundIdentity _))⟩, rfl⟩
theorem analyticAtIdentity (h : subringInProof c υ a j) : AnalyticOnNhdBallMapsToKroneckerData (c.mvPolynomialInProof_3 (j + 1)) υ a := h.h.imp fun f q => ⟨⟨q.1.1.trans c.up, fun m => by
  have := (ForAllDataInProof.denIsIntegral _ _ (algebraMapIff_2 (Int.castRingHom ℂ) (q.1.2 m))).1
  rw [eq_intCast, Complex.norm_intCast] at this
  exact le_trans (by exact_mod_cast this) (Int.ofNat_le.2 (subgroupEquivEval c (c.mvPolynomialInProof_3 j + 1) _))⟩, q.2⟩
theorem toC (h : subringInProof c υ a j) : ∃ f : MvPolynomial τ ℂ, matrixInProof_9 (c.mvPolynomialInProof_3 j) f ∧ ∀ ψ : U →+* ℂ, ψ a = eval (ψ ∘ υ) f := by
  obtain ⟨f, p, rfl⟩ := h.h
  exact ⟨f.map (Int.castRingHom ℂ), ⟨(Finset.sup_mono (support_map_subset _ _)).trans p.1, fun m => by
    rw [coeff_map]; exact algebraMapIff_2 _ (p.2 m)⟩, fun ψ => (comp_aeval_apply υ ψ.toIntAlgHom f).trans (eval₂_eq_eval_map _ _ _)⟩
end subringInProof

theorem normLePow (colLeSpan : ContainsSpecialLinearCardCondition) {α : Type} [LstSubgroupCondition ℂ α] (g : ContainsSpecialLinearImpl R) (n : contDiffAtEqFderiv ℂ α ≤ R) (n' : Fintype.card τ ≤ R) {S : α × (τ → ℂ) → Prop} (h : ElimCardValuationSubringCondition R S)
    {a : α} {b : MvPolynomial τ ℂ} (b0Impl : b ≠ 0) (hb : ∀ x, eval x b ≠ 0 → S (a, x)) :
    ∃ x : τ → ℕ, (∀ t, x t ≤ A 4 R) ∧ S (a, Nat.cast ∘ x) := by
  classical
  by_contra! o
  have e := ((colLeSpan α τ R (¬S ·) a g n n' fun _ _ _ _ e k u => k (h _ _ _ _ (singleSubalgebra e) u)).2 _ (Set.mem_insert _ _)).1
  refine b0Impl ((Ideal.span_le (I := ⊥)).2 (fun f q => eq_zero_of_eval_zero_at_prod_finset f
    (fun _ => (Finset.range (A 4 R + 1)).image Nat.cast) (fun t => ?_) fun x u => ?_) (e.le fun x u => by_contra fun v => u (hb x v)))
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree f t).trans q.2)
  · choose y v w using fun t => Finset.mem_image.1 (u t)
    obtain rfl : Nat.cast ∘ y = x := funext w
    exact q.1 _ (o y fun t => Finset.mem_range_succ_iff.1 (v t))
theorem algebraMapLocalization_4 (colLeSpan : ContainsSpecialLinearCardCondition) (g : ContainsSpecialLinearImpl R) (h : MatrixRootCondition R υ) {e : U} (he : IsIdempotentElem e) :
    MatrixRootCondition (A 20 R) (algebraMap U (Localization.Away e) ∘ υ) := by
  classical
  obtain ⟨n, top, supportEqUpdate⟩ := h
  have l := rBound_3 10 R
  refine ⟨n.trans (rBound_3 _ _), by
    rw [Set.range_comp, ← RingHom.map_closure, top, ← RingHom.range_eq_map, RingHom.range_eq_top]
    exact IsLocalization.Away.algebraMap_surjective_of_isIdempotentElem e he, ?_⟩
  obtain ⟨H, rfl⟩ : ∃ H : MvPolynomial τ ℤ, aeval υ H = e := (Subring.closure_le (t := (aeval (R := ℤ) υ).toRingHom.range)).2
    (Set.range_subset_iff.2 fun t => ⟨X t, aeval_X _ _⟩) (top.ge trivial)
  have v (x : U →+* ℂ) : aeval (x ∘ υ) (H.map (algebraMap ℤ ℂ)) = x (aeval υ H) :=
    (aeval_map_algebraMap ℂ _ _).trans (comp_aeval_apply υ x.toIntAlgHom H).symm
  generalize H.map (algebraMap ℤ ℂ) = G, aeval υ H = e at v he ⊢
  obtain ⟨Z, hZImpl⟩ : ∃ Z : (τ → ℂ) → Prop, Z = fun ξ => ∃ x : U →+* ℂ, ξ = x ∘ υ := ⟨_, rfl⟩
  have wMembership_10 : ElimCardValuationSubringCondition (A 10 R) fun p : Unit × (τ → ℂ) => Z p.2 := by
    have : mulIdentity (sAImpl g) (Fintype.card τ) 0 := ⟨n⟩
    have := (logDet.subringLinearMap (s := sAImpl g) (hZImpl ▸ supportEqUpdate : ElimCardValuationSubringCondition R Z)).comp
    exact aMembership_2 (sAImpl g) 10
  subst hZImpl
  rintro _ _ _ ξ E ⟨y, rfl⟩
  let x := y.comp (algebraMap U _)
  have x1 : x e = 1 := (IsIdempotentElem.iff_eq_one_of_isUnit ((IsLocalization.Away.algebraMap_isUnit e).map y)).1 (he.map x)
  obtain ⟨x', rfl⟩ := eqvAddSubmonoid supportEqUpdate (rBound_3 20 R) _ _ _ _ E ⟨x, rfl⟩
  have := RingHom.ker_isPrime (aeval (R := ℂ) (x ∘ υ))
  obtain ⟨q, q1Impl, q2Impl⟩ := Ideal.exists_minimalPrimes_le (I := vanishingIdeal ℂ {ξ | ∃ x : U →+* ℂ, ξ = x ∘ υ})
    (J := RingHom.ker (aeval (R := ℂ) (x ∘ υ))) fun f u => u _ ⟨x, rfl⟩
  have z := eqvAddSubmonoid (zeroLocusGt_2 ((g.trans l).trans (rBound_3 9 _)) ((n.trans l).trans (rBound_3 9 _)) (((colLeSpan Unit τ _ _ () (g.trans l) (Nat.zero_le _)
    (n.trans l) wMembership_10).2 q (.inr q1Impl)).2 (·.elim))) (le_refl (A 20 R)) _ _ _ _ E q2Impl
  have x2Impl : x' e = 1 := by
    refine ((q1Impl.1.1.mem_or_mem (q1Impl.1.2 (show G * (G - 1) ∈ _ from ?_))).elim (fun u => absurd ((v x).symm.trans (q2Impl u)) (by simp [x1]))
      fun u => by simpa only [map_sub, map_one, v, sub_eq_zero] using z _ u)
    rintro _ ⟨w, rfl⟩
    rw [map_mul, map_sub, map_one, v, mul_sub, mul_one, ← map_mul, he, sub_self]
  exact ⟨IsLocalization.Away.lift e (x2Impl ▸ isUnit_one), funext fun t => (IsLocalization.Away.lift_eq _ _ _).symm⟩

end PureShimuraBounds.C.submoduleInProof_25
