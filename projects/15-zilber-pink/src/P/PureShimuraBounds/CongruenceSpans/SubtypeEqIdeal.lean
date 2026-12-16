import P.PureShimuraBounds.CongruenceSpans.RelativeInequalityAt

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.M.hMap_29
open PureShimura PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.IntegralExpansions PureShimura.HeckeFrobenius Matrix MvPolynomial AckLeAckLtAckRightTheory
attribute [local irreducible] finrankEqSubmodule
variable {F : ℕ → ℕ} (g : submoduleCompletion F) {T : subgroupInProof} {m : T.AlgebraicNumbersMatrixIntermediate} {R : ℕ}
include g
theorem existsValuationSubringAlgebraMap (fl : CardConditionCardCondition F) (ne : CardAlgebraicIndependentCondition F) (h : modelInProof_2 m R) (o : m.DifferentiableExpCondition_2 ⊤) : Ab (F (F (F R))) fun _ V => m.DifferentiableExpCondition_2 V := fun p a b V c i => by
  classical
  have l : R ≤ F R := relIntermediateField g 0 R
  have b1Impl : 65536 ≤ F R := le_trans h.1 l
  have finsuppAntidiagIffDegree : ∀ c, aeval m.z (monomial c (1 : AlgebraicNumbersImpl)) = m.optionEquivLeftEqZero c := fun c => by rw [aeval_monomial, map_one, one_mul]; rfl
  obtain ⟨G, g1, g2⟩ : ∃ G : Finset (MvPolynomial m.κ AlgebraicNumbersImpl), G.card ≤ F (F R) ∧
      ∀ P, P ∈ G ↔ matrixInProof_9 (F R) P ∧ (aeval m.z P = 0 ∨ ∃ c ∈ m.χ, monomial c 1 = P) := by
    obtain ⟨f, n⟩ := primePadicAlgCl_2.countableMemPts (σ := m.κ) (primePadicAlgCl_2.polynomialBUnionRootsFinite (K := AlgebraicNumbersImpl) (F R)) (F R)
    exact ⟨f.toFinset.filter _, (Finset.card_filter_le _ _).trans ((Set.ncard_eq_toFinset_card _ f).ge.trans (n.trans ((derivIdealSheafIterate_pow_le ((primePadicAlgCl_2.ncardLePow_3 _).trans
      (Nat.le_add_right _ 2)) ((derivIdealSheafIterate_pow_le (x := F R) (by omega) (h.2.1.trans (by omega))).trans ((xLePow_2 2 _).trans (Nat.le_add_right _ 2)))).trans
        ((powBoundUnfold (k := 4) b1Impl).trans (relIntermediateField g 1 _))))), fun P => Finset.mem_filter.trans (and_congr_left' f.mem_toFinset)⟩
  obtain ⟨N, u, e⟩ := o i
  choose P q using fun c => m.powBoundInProof_5 (S := (aeval m.z : _ →ₐ[AlgebraicNumbersImpl] T.R).range.toSubring) (fun c _ => Subalgebra.algebraMap_mem _ c)
    (fun i => ⟨X i, aeval_X _ i⟩) (u c).2
  replace q : ∀ c, aeval m.z (P c) = u c := q
  obtain ⟨x, hx⟩ := Ideal.mem_span_range_iff_exists_fun.1 (show X i ^ N ∈ Ideal.span (Set.range (Subtype.val : G → _)) by
    rw [← sub_add_cancel (X i ^ N) (∑ c ∈ m.χ, P c * monomial c 1)]
    refine add_mem (((ne T m R h).1.trans_le (Ideal.span_mono (t := .range (Subtype.val : G → _)) fun P k =>
      ⟨⟨P, (g2 P).2 ⟨k.1, .inl k.2⟩⟩, rfl⟩)) (RingHom.mem_ker.2 (by
      simp only [map_sub, map_pow, map_sum, map_mul, aeval_X, q, finsuppAntidiagIffDegree, e, sub_self]))) (sum_mem fun c k => Ideal.mul_mem_left _ _
        (Ideal.subset_span ⟨⟨_, (g2 _).2 ⟨⟨(totalDegree_monomial_le _ _).trans (((m.hDegreeEqE.2 c k).trans_le h.2.2.1).trans l), fun d => ?_⟩,
          .inr ⟨c, k, rfl⟩⟩⟩, rfl⟩))
    rw [coeff_monomial]
    split_ifs
    exacts [by simpa using subringInProof_14 (K := AlgebraicNumbersImpl) (R := F R) (c := 1) (abs_le.2 ⟨by omega, by omega⟩) (by omega), subringCard (by omega)])
  replace hx : ∀ j, ((of fun (_ : Unit) (j : G) => j.1) *ᵥ x) j = X i ^ N := fun _ => (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans hx
  obtain ⟨y, y1Impl, y2⟩ := fl m.κ Unit G _ (of fun _ j => j.1) (b1Impl.trans (relIntermediateField g 0 _)) (h.2.1.trans (l.trans (relIntermediateField g 0 _)))
    ((Fintype.card_coe G).trans_le g1) (fun _ j => matrixInProof_46 ((g2 _).1 j.2).1 (relIntermediateField g 0 _)) p a b V c ⊤ le_top x fun j d => ⟨by
      rw [hx, X_pow_eq_monomial, coeff_monomial]; split_ifs; exacts [one_mem _, zero_mem _], trivial⟩
  have : m.z i ^ N ∈ Submodule.span (m.A V ⊤) (m.optionEquivLeftEqZero '' m.χ) := by
    rw [← aeval_X (R := AlgebraicNumbersImpl) m.z i, ← map_pow, ← hx (), ← y1Impl, mulVec, dotProduct, map_sum]
    refine sum_mem fun j _ => ?_
    rw [map_mul, mul_comm]
    refine Submodule.smul_mem _ (⟨aeval m.z (y j), ?_⟩ : m.A V ⊤) (?_ : aeval m.z j.1 ∈ _)
    · rw [aeval_def, eval₂_eq]
      exact sum_mem fun d _ => mul_mem (m.supportedMembership (y2 j d).1) (m.aevalMemDegree V d)
    obtain k | ⟨c, k, k'⟩ := ((g2 _).1 j.2).2
    · rw [k]; exact zero_mem _
    · rw [← k', finsuppAntidiagIffDegree]; exact Submodule.subset_span ⟨c, k, rfl⟩
  exact ⟨N, ((Submodule.mem_span_image_finset_iff_exists_fun' _).1 this).imp fun _ => Eq.symm⟩
omit g in
theorem swapGt {α β : Type} [LstSubgroupCondition ℂ α] [LstSubgroupCondition ℂ β] {S : β × α → Prop} (h : ElimCardValuationSubringCondition R S) : ElimCardValuationSubringCondition R fun w : α × β => S w.swap := fun _ a _ a' e =>
  have k : ∀ (a : α × β) (P : MvPolynomial (LstSubgroupCondition.ι ℂ (β × α)) ℂ), PureShimuraBounds.ev a (rename Sum.swap P) = PureShimuraBounds.ev a.swap P := fun a P =>
    (eval_rename _ _ P).trans (congrArg (eval · P) (funext fun i => by cases i <;> rfl))
  h () a.swap () a'.swap fun P Q p q => by
    rw [← k a P, ← k a Q, ← k a' P, ← k a' Q]
    exact e _ _ (submoduleRename Sum.swap_leftInverse.injective p) (submoduleRename Sum.swap_leftInverse.injective q)
theorem valuationLtIsAlgebraic (en : GeneralPositionMatrixCondition F) (subInProof_11 : AddSubgroupMatrixCondition_2 F) (h : modelInProof_2 m R) {m' : T.AlgebraicNumbersMatrixIntermediate} (h' : modelInProof_2 m' R) {γ : T.G} {ξ : T.X} (j : GeneralPositionImpl ξ) (s : subgroupInProof_8 m R m' γ) :
    subgroupInProof_8 m' (F (F (F R))) m γ⁻¹ := fun i => by
  have l : R ≤ F R := relIntermediateField g 0 R
  have w := K.ForAllDataInProof.intermediateFieldInProof_10 (m'.κ → ℂ) (m.κ → ℂ) (F R) (le_trans h.1 l) (cardIdentity_17.trans_le (h'.2.1.trans l)) (cardIdentity_17.trans_le (h.2.1.trans l)) _
    (swapGt (subInProof_11 T m R h _ _ h'.2.1 s)) () (inlEqPow m' (γ • ξ)) (inlEqPow m ξ) ⟨ξ, Prod.ext rfl (funext fun i => mvPolynomialGerm γ ξ (m'.z i))⟩
  have singleMembership := Set.Finite.pi' fun i => ringHomBound m' (T.ρ γ (m.z i)) (γ • ξ)
  replace w := impAevalIff (w.2 (singleMembership.countable.mono (by
    rintro b ⟨x, e⟩ i
    obtain ⟨rfl, e⟩ := Prod.mk.inj e
    exact ⟨γ • x, (funext fun i => (mvPolynomialGerm γ x (m'.z i)).symm).trans e, T.algebraicNumbersIdentity γ (m.z i) x⟩))).1 (relIntermediateField g 2 (F R))
  refine (en T m' _ (modelInProof_7 h' (l.trans (relIntermediateField g 0 (F R)))) _).1 (γ • ξ) (fun _ _ e => (T.ρ γ⁻¹).injective (j (by rw [mvPolynomialGerm, mvPolynomialGerm]; exact e))) ?_
  rw [mvPolynomialGerm, inv_smul_smul]
  exact fun _ => w (i, ())
theorem subtypeEqIdeal (topIdentity_2 : PureShimura.MBImpl.FullCondition_2) (r1 : SubringMatrixCondition_5 F) (fl : CardConditionCardCondition F) (ne : CardAlgebraicIndependentCondition F) (en : GeneralPositionMatrixCondition F) (subInProof_11 : AddSubgroupMatrixCondition_2 F) : M.FullCondition_2 (casesZero F) := fun T m R h => by
  have x : ∀ j, j ≤ 99 → F^[j] R ≤ casesZero F R := fun j h => rangeIdentity_2 g j h
  refine ⟨fun m' γ h' s => ?_, fun x k p a b V c => supportIff.2 ⟨fun i => ?_, ((m.pts _).1 ⟨x, rfl⟩).1.imp fun _ => .imp_right fun u i w => ?_⟩,
    fun o => transLtSubgroup (existsValuationSubringAlgebraMap g fl ne h o) (x 3 (by omega))⟩
  rotate_left
  · exact (hMap_23.valuationIdentity_102 (z := inlEqPow m x i) K.ForAllDataInProof.denIsIntegral a b c (k (i, ()))).trans_le (by split_ifs <;> simp)
  · exact (map_one _).trans_le ((hMap_23.valuationIdentity_102 (z := inlEqPow m x i) K.ForAllDataInProof.denIsIntegral a b c (k (i, ()))).trans (if_neg (u i w))).ge
  have l : R ≤ F R := relIntermediateField g 0 R
  have l2Impl : R ≤ F (F R) := l.trans (relIntermediateField g 0 (F R))
  have powBoundInProof_2 : F (F (F R)) ≤ casesZero F R := x 3 (by omega)
  have x2Impl : F (F R) ≤ casesZero F R := x 2 (by omega)
  have b1Impl : ContainsSpecialLinearImpl (F R) := le_trans h.1 l
  have c := cardIdentity_17.trans_le (h.2.1.trans l)
  have c' := cardIdentity_17.trans_le (h'.2.1.trans l)
  obtain ⟨-, ⟨ξ, j⟩, -⟩ := ne T m R h
  have rtImpl : ∀ x, SubmoduleMatrixCondition ℂ (F R) (inlEqPow m x) (inlEqPow m' (γ • x)) := fun x i => by
    have := ((en T m R h _).2 (s i.1)).1 x
    rw [mvPolynomialGerm] at this
    exact this ()
  have s' := valuationLtIsAlgebraic g en subInProof_11 h h' j s
  refine ⟨fun i => impImpLeft (s' i) powBoundInProof_2, fun f k => impImpLeft ((en T m _ (modelInProof_7 h l2Impl) _).1 ξ j ?_) powBoundInProof_2, fun x k i => subringMono
    (K.ForAllDataInProof.algebraicIndependentAlgebraic_2.1 _ _ _ b1Impl c c' (inlEqPow m x) (inlEqPow m' (γ • x)) (fun i => subringMono (k i) l) (rtImpl x) i) ((relIntermediateField g 1 (F R)).trans x2Impl),
    fun p a b V d => ⟨fun f => ⟨fun k => ?_, fun k => ?_⟩, fun x => ?_⟩⟩
  · rw [mvPolynomialGerm]
    exact r1 _ _ _ b1Impl c c' _ _ _ (rtImpl ξ) (renameInr_2 (((en T m' R h' f).2 k).1 (γ • ξ)))
  · rw [← rangeInclusion γ⁻¹ f, inv_inv]
    exact botMembership (T.ρ γ⁻¹).toAlgHom (fun i => transLtSubgroup ((en T m R h _).2 (s i)).2.1 (l2Impl.trans x2Impl) p a b V d) k
  · rw [← inv_inv γ]
    exact botMembership (T.ρ γ⁻¹⁻¹).toAlgHom (fun i => transLtSubgroup ((en T m' _ (modelInProof_7 h' (l2Impl.trans (relIntermediateField g 0 (F (F R))))) _).2 (s' i)).2.1 powBoundInProof_2 p a b V d) k
  have e : ∀ V x, (m'.Pt V (γ • x) ↔ m.Pt V x) ↔ (idealInProof_3 m'.χ V (fun i => T.ev x (T.ρ γ⁻¹ (m'.z i))) ↔ idealInProof_3 m.χ V (inlEqPow m x)) := fun V x => by
    simp only [mvPolynomialGerm, supportIff]; rfl
  exact (e V x).2 (transLtSubgroup (grImpl g subInProof_11 h _ h'.2.1 s (fun V w => idealInProof_3 m'.χ V w.2 ↔ idealInProof_3 m.χ V w.1) (fun _ _ _ _ k u =>
    (k.evalIdentity_12 _ fun i => .inr (i, ())).symm.trans (u.trans (k.evalIdentity_12 _ fun i => .inl (i, ())))) (ValuationMapSumLtTheory.isAlgebraicAdjoin_8 ((topIdentity_2 T m m').1 γ)
      fun _ V k x => (e V x).1 (k.2 x))) x2Impl p a b V d x)
end PureShimuraBounds.M.hMap_29
