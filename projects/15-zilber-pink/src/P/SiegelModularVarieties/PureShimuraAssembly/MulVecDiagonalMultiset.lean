import P.PureShimuraVarieties.HermitianSymmetricDomains.Submodule
import P.PadicFrobeniusMethod.WeightSupportedMatrices.StatementEqProofType
import P.PureShimuraVarieties.GeneralPosition.RootSetCharpoly

set_option autoImplicit false
noncomputable section
namespace PureShimura.PowerSeriesExpansions.Q
open Matrix Complex PureShimura.PadicFrobenius PureShimura.L PureShimura.ChevalleyGroups PureShimura.ChevalleyGroups.Decompositions
section
variable {n l : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l} (σ : Std H) {V W : Submodule ℂ (MatrixMvPolynomialCondition n ℂ)} {a : MatrixMvPolynomialCondition n ℂ} {i j : Fin n}
theorem singleInProof_5 (h : H.wt i = 0) : AddSubgroupIsOpenDifferentiableOn H (Pi.single i 1 : MatrixMvPolynomialCondition n ℂ) := fun _ e =>
  Pi.single_eq_of_ne (fun c => e (by rw [c, h])) _
theorem valueEqZero_1181 {z : MatrixMvPolynomialCondition n ℂ} (h : AddSubgroupIsOpenDifferentiableOn H a) (k : AddSubgroupIsOpenDifferentiableOn H z) : ad H.L ℂ a *ᵥ z = 0 := funext fun i =>
  show ∑ j, ad H.L ℂ a i j * z j = 0 from Finset.sum_eq_zero fun j _ => by_contra fun e => by
    obtain ⟨c, -, f⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((FrobeniusMatrices.sumIdentity_18 a i j).symm.trans_ne (left_ne_zero_of_mul e))
    obtain ⟨rfl, g⟩ := aIdentity_34 (by_contra fun g => left_ne_zero_of_mul f (h c g)) (Int.cast_ne_zero.1 (right_ne_zero_of_mul f))
    exact right_ne_zero_of_mul e (k _ g)
include σ
theorem toSubringMembership_3 (k : Fin l) : ∃ h, AddSubgroupIsOpenDifferentiableOn H h ∧ ad H.L ℂ h = diagonal fun a => (H.wt a k : ℂ) := by
  obtain ⟨h, e⟩ := (intermediateFieldIff σ ℂ).valuationBound_6 (singleIdentity_22 (Pi.single k 1))
  exact ⟨h, fun i c => (intermediateFieldIff σ ℂ).valueEqZero_7 (e ▸ submoduleMembership_24 _) c, e.symm.trans (by simp [ringHomEqSupport])⟩
theorem isTranscendenceBasisEqTrdeg (st : ∀ h, AddSubgroupIsOpenDifferentiableOn H h → ∀ a ∈ V, ad H.L ℂ h *ᵥ a ∈ V) (m : a ∈ V) (i : Fin n) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ b ∈ V, b i = c * a i ∧ ∀ j, H.wt j ≠ H.wt i → b j = 0 := by
  suffices ∀ s : Finset (Fin n), ∃ c : ℂ, c ≠ 0 ∧ ∃ b ∈ V, b i = c * a i ∧ ∀ j ∈ s, H.wt j ≠ H.wt i → b j = 0 from
    (this Finset.univ).imp fun _ => And.imp_right (Exists.imp fun _ h => ⟨h.1, h.2.1, fun j => h.2.2 j (Finset.mem_univ j)⟩)
  refine Finset.induction ⟨1, one_ne_zero, a, m, (one_mul _).symm, fun _ h => (Finset.notMem_empty _ h).elim⟩
    fun j s _ ⟨c, c0, b, b1Impl, b2Impl, b3Impl⟩ => ?_
  by_cases e : H.wt j = H.wt i
  · exact ⟨c, c0, b, b1Impl, b2Impl, (Finset.forall_mem_insert _ _ _).2 ⟨fun f => (f e).elim, b3Impl⟩⟩
  obtain ⟨k, e⟩ := Function.ne_iff.1 e
  obtain ⟨h, h1, h2⟩ := toSubringMembership_3 σ k
  refine ⟨((H.wt i k : ℂ) - H.wt j k) * c, mul_ne_zero (sub_ne_zero.2 (Int.cast_injective.ne e.symm)) c0, _,
    sub_mem (st h h1 b b1Impl) (V.smul_mem (H.wt j k : ℂ) b1Impl), ?_, (Finset.forall_mem_insert _ _ _).2 ⟨fun _ => ?_, fun r p q => ?_⟩⟩ <;>
    simp only [h2, Pi.sub_apply, Pi.smul_apply, mulVec_diagonal, smul_eq_mul]
  exacts [by rw [b2Impl]; ring, sub_self _, by rw [b3Impl r p q]; ring]
theorem singleMemV (st : ∀ h, AddSubgroupIsOpenDifferentiableOn H h → ∀ a ∈ V, ad H.L ℂ h *ᵥ a ∈ V) (m : a ∈ V) (e : a i ≠ 0) (w : H.wt i ≠ 0) :
    Pi.single i 1 ∈ V := by
  obtain ⟨c, c0, b, b1Impl, b2Impl, b3Impl⟩ := isTranscendenceBasisEqTrdeg σ st m i
  refine (V.smul_mem_iff (b2Impl ▸ mul_ne_zero c0 e : b i ≠ 0)).1 ((congrArg (· ∈ V) (funext fun j => ?_)).mp b1Impl)
  obtain rfl | d := eq_or_ne j i
  · simp
  · simp [d, b3Impl j fun f => d (H.one i j f.symm w).symm]
theorem adjoinEqTop (co : ∀ a ∈ V, ∀ i, a i ≠ 0 → H.wt i ≠ 0 ∧ Pi.single i 1 ∈ V) (k : ℕ) : ∀ M : Multiset (Fin n), M.card = k →
    (∀ j ∈ M, ∀ a ∈ V, ad H.L ℂ (Pi.single j 1) *ᵥ a ∈ V) → ∀ i, Pi.single i 1 ∈ V → H.wt i + (M.map H.wt).sum ≠ 0 := by
  induction k with
  | zero => intro M c _ i m; simpa [Multiset.card_eq_zero.1 c] using (co _ m i (by simp)).1
  | succ k ih =>
    intro M c st i m e
    obtain ⟨j, o⟩ := topInProof σ i
    obtain ⟨μ, ν, r⟩ := σ.arithmeticActionIdentity_3 (co _ m i (by simp)).1 o
    obtain ⟨b, b1Impl, b2Impl⟩ : ∃ b ∈ M, H.wt b ⬝ᵥ ν < 0 := by
      by_contra! p
      have := Multiset.sum_induction (0 ≤ · ⬝ᵥ ν) (M.map H.wt) (fun a b p q => add_dotProduct a b ν ▸ add_nonneg p q)
        (by simp) (Multiset.forall_mem_map_iff.2 p)
      simp only [eq_neg_of_add_eq_zero_right e, neg_dotProduct, r.two] at this
      omega
    obtain ⟨M, rfl⟩ := Multiset.exists_cons_of_mem b1Impl
    obtain ⟨d, f⟩ := Function.ne_iff.1 (show ad H.L ℂ (Pi.single b 1) *ᵥ Pi.single i 1 ≠ 0 from fun z => by
      have := r.singleIdentity_5 (intermediateFieldIff σ ℂ) (mul_div_cancel₀ (μ : ℂ) two_ne_zero) (singleMemSubmodule_4 b)
      rw [r.z (singleMemSubmodule_5 (singleMemSubmodule_4 b) r.j2Impl) (.inl (by omega)), mulVecDotProductEq _ (Pi.single b 1), z] at this
      simpa [b2Impl.ne, r.ne] using congrFun this b)
    refine ih M (by simpa using c) (fun j p => st j (Multiset.mem_cons_of_mem p)) d (co _ (st b b1Impl _ m) d f).2 ?_
    rw [H.grImpl b i d (by simpa [derivativeEqCoeff] using f), ← e, Multiset.map_cons, Multiset.sum_cons, add_comm (H.wt b), add_assoc]
theorem weierstrassPIdentity (constantCoeffEqAdd : ∀ a ∈ W, ∀ b ∈ W, ad H.L ℂ a *ᵥ b ∈ W) (caImpl : ∀ h, AddSubgroupIsOpenDifferentiableOn H h → h ∈ W) (ce : ∀ z, AddSubgroupIsOpenDifferentiableOn H z →
    (∀ a ∈ W, ∀ b ∈ W, a ⬝ᵥ isKillingDistinct H.L ℂ *ᵥ ad H.L ℂ b *ᵥ z = 0) → ∀ a ∈ W, ad H.L ℂ z *ᵥ a = 0) :
    ∃ Λ : LtImpl l, ∀ a, a ∈ W ↔ ∀ i, a i ≠ 0 → H.wt i ∈ Λ := by
  classical
  obtain ⟨P, hP⟩ : ∃ P : Submodule ℂ (MatrixMvPolynomialCondition n ℂ), ∀ v, v ∈ P ↔ ∀ a ∈ W, a ⬝ᵥ isKillingDistinct H.L ℂ *ᵥ v = 0 :=
    ⟨(toBilin' (isKillingDistinct H.L ℂ)).orthogonal W, fun v => by
      simp only [LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.BilinForm.isOrtho_def, toBilin'_apply']⟩
  have placeValuationIdentity : ∀ a ∈ W, ∀ v ∈ P, ad H.L ℂ a *ᵥ v ∈ P := fun a m v p => (hP _).2 fun b q => by
    rw [← neg_eq_zero, ← vecMulTransposeDotProductMulVecEq, (hP v).1 p _ (constantCoeffEqAdd a m b q)]
  have cW : ∀ a ∈ W, ∀ i, a i ≠ 0 → Pi.single i 1 ∈ W := fun a m i e => (eq_or_ne (H.wt i) 0).elim
    (fun w => caImpl _ (singleInProof_5 w)) (singleMemV σ (fun h c => constantCoeffEqAdd h (caImpl h c)) m e)
  have kw : ∀ (R : Type) [CommRing R] i j, H.wt i + H.wt j ≠ 0 → isKillingDistinct H.L R i j = 0 := fun R _ i j e => by
    have := traceIdentity (L := H.L) (R := R) (Pi.single i 1) (Pi.single j 1)
    rw [single_one_dotProduct, mulVec_single_one] at this
    exact this.trans (Finset.sum_eq_zero fun a _ => mulMemSubmodule (S'' := {H.wt i + H.wt j}) (singleMemSubmodule_2 (S := {H.wt i}) rfl)
      (singleMemSubmodule_2 (S := {H.wt j}) rfl) (by rintro _ rfl _ rfl; rfl) a a (by simpa [eq_comm] using e))
  have countablePolynomial : ∀ a ∈ P, ∀ i, a i ≠ 0 → H.wt i ≠ 0 ∧ Pi.single i 1 ∈ P := fun a m i e => by
    refine (and_iff_left_of_imp (singleMemV σ (fun h c => placeValuationIdentity h (caImpl h c)) m e)).2 fun w => ?_
    obtain ⟨c, c0, b, b1Impl, b2Impl, b3Impl⟩ := isTranscendenceBasisEqTrdeg σ (fun h c => placeValuationIdentity h (caImpl h c)) m i
    refine mul_ne_zero c0 e (b2Impl.symm.trans (congrFun (eq_zero_of_mulVec_eq_zero (v := b) (intermediateFieldIff σ ℂ).isKillingDistinct.ne_zero
      (funext fun j => ?_)) i))
    exact (eq_or_ne (H.wt j) 0).elim (fun q => (single_one_dotProduct j _).symm.trans ((hP b).1 b1Impl _ (caImpl _ (singleInProof_5 q))))
      fun q => show ∑ r, isKillingDistinct H.L ℂ j r * b r = 0 from Finset.sum_eq_zero fun r _ => (eq_or_ne (H.wt r) (H.wt i)).elim (fun u => mul_eq_zero_of_left
        (kw ℂ j r (by rwa [u, w, add_zero])) _) fun u => mul_eq_zero_of_right _ (b3Impl r u)
  have op : ∀ i j, H.wt i + H.wt j = 0 → Pi.single i 1 ∉ W → Pi.single j 1 ∈ P := fun i j o e => (hP _).2 fun a m => by
    rw [mulVec_single_one]
    exact Finset.sum_eq_zero fun r _ => by_contra fun u => e (H.one i r (add_right_cancel (o.trans (by_contra fun z =>
      right_ne_zero_of_mul u (kw ℂ r j (Ne.symm z))))) (fun w => e (caImpl _ (singleInProof_5 w))) ▸ cW a m r (left_ne_zero_of_mul u))
  have em : ∀ i, Pi.single i 1 ∈ W → Pi.single i 1 ∉ P := fun i m p => by
    obtain ⟨R, hR⟩ : ∃ R : Finset (Fin n), ∀ i, i ∈ R ↔ Pi.single i 1 ∈ W ⊓ P := ⟨Finset.univ.filter
      (Pi.single · 1 ∈ W ⊓ P), fun _ => Finset.mem_filter_univ _⟩
    have c2 : ∀ a ∈ W ⊓ P, ∀ i, a i ≠ 0 → H.wt i ≠ 0 ∧ Pi.single i 1 ∈ W ⊓ P := fun a m i e =>
      ⟨(countablePolynomial a m.2 i e).1, cW a m.1 i e, (countablePolynomial a m.2 i e).2⟩
    have s2 : ∀ a ∈ W, ∀ v ∈ W ⊓ P, ad H.L ℂ a *ᵥ v ∈ W ⊓ P := fun a m v p => ⟨constantCoeffEqAdd a m v p.1, placeValuationIdentity a m v p.2⟩
    obtain ⟨z, hz⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 σ.leRflCastNeZero.isKillingDistinct) fun j => ∑ r ∈ R, (H.L.c j r r : ℝ)
    have z1Impl : ∀ u, u ⬝ᵥ isKillingDistinct H.L ℂ *ᵥ comapIdentity z = ∑ r ∈ R, ad H.L ℂ u r r := fun u => by
      rw [show isKillingDistinct H.L ℂ = (isKillingDistinct H.L ℝ).map ofReal from (FrobeniusMatrices.mapMatrixIdentity_6 ofRealHom).symm, ← comapIdentityEqOfReal, hz]
      simp only [FrobeniusMatrices.sumIdentity_18, dotProduct, comapIdentity, ofReal_sum, ofReal_intCast, Finset.mul_sum]
      exact Finset.sum_comm
    have z2Impl : AddSubgroupIsOpenDifferentiableOn H z := fun j w => by
      have := congrFun (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 σ.leRflCastNeZero.isKillingDistinct) (a₁ := diagonalFMembership H ℝ 0 *ᵥ z) (a₂ := z) (by
        rw [mulVec_mulVec, diagonalFMembershipIdentity_2, ← mulVec_mulVec, hz]
        refine funext fun r => (mulVec_diagonal _ _ r).trans ?_
        split_ifs with q
        exacts [one_mul _, (zero_mul _).trans (Finset.sum_eq_zero fun u _ => Int.cast_eq_zero.2 (by_contra fun f =>
          q (by simpa using H.grImpl _ _ _ f))).symm])) j
      rwa [diagonalFMembership, mulVec_diagonal, if_neg w, zero_mul, eq_comm] at this
    have powMemAddSubmonoid := ce (comapIdentity z) (fun j w => ofReal_eq_zero.2 (z2Impl j w)) fun a p b q => by
      have k : ∀ a, ∀ b ∈ W, ∀ r ∈ R, (ad H.L ℂ a * ad H.L ℂ b) r r = ∑ u ∈ R, ad H.L ℂ a r u * ad H.L ℂ b u r :=
        fun a b q r o => (Finset.sum_subset R.subset_univ fun u _ f => mul_eq_zero_of_right _ (by_contra fun g =>
          f ((hR u).2 (c2 _ (s2 b q _ ((hR r).1 o)) u (by rwa [mulVec_single_one])).2))).symm
      rw [← neg_eq_zero, ← vecMulTransposeDotProductMulVecEq, z1Impl, mulIdentity_3]
      simp only [Matrix.sub_apply, Finset.sum_sub_distrib, Finset.sum_congr rfl (k a b q), Finset.sum_congr rfl (k b a p)]
      rw [Finset.sum_comm]
      simp only [mul_comm, sub_self]
    obtain ⟨τ, e⟩ := σ.natDegreeNeEval z2Impl
    have finCasesExacts := (z1Impl (comapIdentity z)).trans (Finset.sum_eq_zero fun r o =>
      congrFun ((mulVec_single_one _ r).symm.trans (powMemAddSubmonoid _ ((hR r).1 o).1)) r)
    rw [traceIdentity, comapIdentityEqOfRealHom, e, ringHomEqSupport, diagonal_map ofReal_zero, diagonal_mul_diagonal, trace_diagonal] at finCasesExacts
    norm_cast at finCasesExacts
    obtain rfl : z = 0 := σ.leRflCastNeZero.inj (e.trans ((congrArg diagonal (funext fun a =>
      (Finset.sum_mul_self_eq_zero_iff _ _).1 finCasesExacts a (Finset.mem_univ a))).trans diagonal_zero))
    refine adjoinEqTop σ c2 _ (R.erase i).1 rfl (fun j o => s2 _ ((hR j).1 (Finset.mem_of_mem_erase o)).1) i ⟨m, p⟩
      ((Finset.add_sum_erase R H.wt ((hR i).2 ⟨m, p⟩)).trans (funext fun k => ?_))
    obtain ⟨h, -, f⟩ := toSubringMembership_3 σ k
    have := z1Impl h
    simp only [f, diagonal_apply_eq, show comapIdentity (0 : MatrixMvPolynomialCondition n ℝ) = 0 from rfl, mulVec_zero, dotProduct_zero] at this
    rw [Finset.sum_apply]
    exact_mod_cast this.symm
  refine ⟨.closure (H.wt '' {i | Pi.single i 1 ∈ W}), fun a => ⟨fun m i e => AddSubgroup.subset_closure ⟨i, cW a m i e, rfl⟩,
    fun h => ?_⟩⟩
  rw [pi_eq_sum_univ' a]
  refine sum_mem fun i _ => (eq_or_ne (a i) 0).elim (fun e => by rw [e, zero_smul]; exact zero_mem _) fun e =>
    W.smul_mem _ (by_contra fun u => ?_)
  obtain ⟨M, m1, prodEqMul⟩ : ∃ M : Multiset (Fin n), (∀ j ∈ M, Pi.single j 1 ∈ W) ∧ (M.map H.wt).sum = H.wt i := by
    refine AddSubgroup.closure_induction_left (p := fun v _ => ∃ M : Multiset (Fin n), (∀ j ∈ M, Pi.single j 1 ∈ W) ∧
      (M.map H.wt).sum = v) ⟨0, by simp, rfl⟩ ?_ ?_ (h i e) <;> rintro _ ⟨j, o, rfl⟩ _ - ⟨M, m, rfl⟩
    · exact ⟨j ::ₘ M, Multiset.forall_mem_cons.2 ⟨o, m⟩, by simp⟩
    · obtain ⟨r, q⟩ := topInProof σ j
      exact ⟨r ::ₘ M, Multiset.forall_mem_cons.2 ⟨by_contra fun f => em j o (op r j ((add_comm _ _).trans q) f), m⟩, by
        simp [eq_neg_of_add_eq_zero_right q]⟩
  obtain ⟨j, o⟩ := topInProof σ i
  exact adjoinEqTop σ countablePolynomial _ M rfl (fun r q => placeValuationIdentity _ (m1 r q)) j (op i j o u) (by rw [prodEqMul, add_comm, o])
end
variable {D : Dt} {s : submoduleInProof_7} {E : frameInProof s D} {S : Matrix (Fin D.n) (Fin s.s.N) ℂ} {y b : MatrixMvPolynomialCondition D.n ℝ}
theorem mvPowerSeries_2.ssImpl (h : mvPowerSeries_2 E S) (m : y ∈ D.X) (e : ad D.L ℝ y *ᵥ b = 0) :
    Module.End.IsSemisimple (toLin' (ad s.H.L ℂ (E *ᵥ comapIdentity b))) := by
  classical
  generalize hf : toLin' (ad s.H.L ℂ (E *ᵥ comapIdentity b)) = f
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero ((Polynomial.separable_prod_X_sub_C_iff'
    (s := (minpoly ℂ f).roots.toFinset) (f := id)).2 fun _ _ _ _ => id).squarefree (LinearMap.ext fun z => ?_)
  generalize hg : Polynomial.aeval (R := ℂ) f _ = g
  have c : ad D.L ℝ y * ad D.L ℝ b = ad D.L ℝ b * ad D.L ℝ y := sub_eq_zero.1 ((mulIdentity_3 y b).symm.trans (by rw [e, valueEqZero]))
  have := congrArg (E *ᵥ · *ᵥ S *ᵥ z) (AdelicGaloisAction.ExistsEvalEqIffExistsEqMulSelfTheory.equivPerm_3 (connectedComponentIn_subset _ _ m).2 (A := ad D.L ℝ b)
    (M := S * LinearMap.toMatrix' g * E) (M' := 0) (by
      linear_combination (norm := (simp only [two_smul]; noncomm_ring)) -(mulIdentity_13 (L := D.L) b * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2)) -
        (2 : ℝ) • (isKillingDistinct D.L ℝ * (c * ad D.L ℝ y + ad D.L ℝ y * c))) fun μ v q => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, zero_mulVec]
    obtain o | o := eq_or_ne (E *ᵥ v) 0
    · rw [o, map_zero, mulVec_zero]
    have u : Module.End.HasEigenvector f μ (E *ᵥ v) := ⟨Module.End.mem_eigenspace_iff.2 (by
      rw [← hf, toLin'_apply, ← h.singleIdentity, comapIdentityEqOfRealHom, q, mulVec_smul]), o⟩
    rw [← hg, Module.End.aeval_apply_of_hasEigenvector u, Polynomial.eval_prod, Finset.prod_eq_zero (Multiset.mem_toFinset.2
      ((Polynomial.mem_roots (minpoly.ne_zero_of_finite ℂ f)).2 (Module.End.isRoot_of_hasEigenvalue
        (Module.End.hasEigenvalue_of_hasEigenvector u)))) (by simp), zero_smul, mulVec_zero])
  simpa only [← mulVec_mulVec, h.mvPolynomialSubring, LinearMap.toMatrix'_mulVec, zero_mulVec, mulVec_zero, LinearMap.zero_apply] using this
theorem tor (ssImpl : ChevalleyGroups.SSImpl) {z : MatrixMvPolynomialCondition s.s.N ℂ} (a : Module.End.IsSemisimple (toLin' (ad s.H.L ℂ z)))
    (c : ∀ v, ad s.H.L ℂ z *ᵥ v = 0 → ad s.H.L ℂ (coeffEqF s) *ᵥ v = 0) : ∃ q ∈ G s.H ⊤ (⊤ : Subring ℂ), AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ q ∧
      ∀ v, AddSubgroupIsOpenDifferentiableOn s.H (q *ᵥ v) → ad s.H.L ℂ z *ᵥ v = 0 := by
  obtain ⟨n, -, ssImpl⟩ := ssImpl _ _ s.H s.hH.1
  obtain ⟨-, s2, s3Impl⟩ := ssImpl ⊤ ℂ ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero)⟩
  obtain ⟨n, γ⟩ := existsIsUnitFactorial_3 s.hH.1
  replace γ := γ n le_rfl ℂ (Nat.cast_ne_zero.2 n.factorial_ne_zero).isUnit
  obtain ⟨h, h1, h2⟩ := s2 z a
  rw [valuationIdentityIdentity_5 γ.two] at h1
  obtain ⟨-, i, i'⟩ := emptyMembership s.hH.1 h1
  have hm : MvPolynomialIsHomogeneousCondition _ h := (submonoidAddMem h1).1.2
  have k : ∀ v, AddSubgroupIsOpenDifferentiableOn s.H (h *ᵥ v) → ad s.H.L ℂ z *ᵥ v = 0 := fun v d => by
    rw [← one_mulVec (_ *ᵥ v), ← i', ← mulVec_mulVec, hm.colIdentity, valueEqZero_1181 h2 d, mulVec_zero]
  have u := (hm.mul (aevalSingleIdentity s.μ γ.two.unit)).mul (hm.fderivIdentity i)
  obtain ⟨w, w1Impl, w2Impl⟩ := s3Impl _ (submonoidSubsetClosureMem s.μ trivial trivial) _ (γ.tor u (mulEqOne_6 (mulEqOne_6 i ((ofIsomorphicEquiv _ _ _).trans (by
    rw [mul_inv_cancel, singleIdentity_10]))) i') (γ.aevalEqU u (ext_iff_mulVec.2 fun v => by
      have d := c _ (k (h⁻¹ *ᵥ diagonalFMembership s.H ℂ 0 *ᵥ v) (by
        rw [mulVec_mulVec, i, one_mulVec]; exact fun j e => (mulVec_diagonal _ _ j).trans (by rw [if_neg e, zero_mul])))
      rw [coeffEqF, matrixMapSmulEq, FrobeniusMatrices.TwoFamGenSymData.submoduleMvPolynomialEq, smul_mulVec, smul_eq_zero_iff_right I_ne_zero] at d
      rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, show s.H.finrankEqSubmodule s.μ γ.two.unit *ᵥ h⁻¹ *ᵥ diagonalFMembership s.H ℂ 0 *ᵥ v =
        h⁻¹ *ᵥ diagonalFMembership s.H ℂ 0 *ᵥ v from funext fun j => (mulVec_diagonal _ _ j).trans ((mul_eq_zero.1 ((mulVec_diagonal _ _ j).symm.trans
          (congrFun d j))).elim (fun e => by rw [Int.cast_eq_zero.1 e, _root_.zpow_zero, Units.val_one, one_mul])
            fun e => by rw [e, mul_zero]), mulVec_mulVec, i, one_mulVec])) fun _ => trivial) h h1 (by
    rw [mul_assoc, i', mul_one])
  obtain ⟨submoduleExpSym, j, j'⟩ := emptyMembership s.hH.1 w1Impl.1
  obtain ⟨-, ω, o, -⟩ := γ.gMemRangeFilter w1Impl
  refine ⟨w⁻¹ * h, mul_mem submoduleExpSym h1, fun a b d => ?_, fun v d => k v fun a e => ?_⟩
  · have := Matrix.ext_iff.2 (show w⁻¹ * h * s.H.finrankEqSubmodule s.μ γ.two.unit = s.H.finrankEqSubmodule s.μ γ.two.unit * (w⁻¹ * h) by
      rw [← one_mul (_ * (_ * h)), ← j', mul_assoc _ w, ← mul_assoc w, w2Impl, mul_assoc _ w, ← mul_assoc w, j, one_mul,
        mul_assoc _ _ h, i', mul_one, mul_assoc]) a b
    rw [SubgroupZModCondition.SingleSubmoduleSpanCoprimeData.finrankEqSubmodule, mul_diagonal, diagonal_mul, mul_comm, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val] at this
    exact (mul_eq_mul_right_iff.1 this).resolve_left fun f => d.ne' (zpow_right_injective₀ (a := (2 : ℝ)) two_pos
      (by norm_num) (by simpa using congrArg norm f))
  · rw [← one_mul h, ← j, mul_assoc, ← mulVec_mulVec]
    exact show ∑ b, w a b * ((w⁻¹ * h) *ᵥ v) b = 0 from Finset.sum_eq_zero fun b _ => (eq_or_ne (s.H.wt b) 0).elim (fun f => mul_eq_zero_of_left
      (o a b (by rwa [f, map_zero])) _) fun f => mul_eq_zero_of_right _ (d b f)
theorem subringSubmoduleMatrix (ssImpl : ChevalleyGroups.SSImpl) : GeneralPositionSubalgebraCondition := fun D s E y p U t g => by
  obtain ⟨n, l, f, e, -⟩ := oneLtLog p
  have a := (valuationLtOne s).existsCharZeroIsAlgClosed.submoduleIsUnitIffIsUnitDet l
  have k : ex s.H n ∈ G s.H ⊤ (⊤ : Subring ℂ) := Decompositions.gMembership_2 ((mvPolynomialIffSubmodule (ν := s.μ) (intermediateFieldIff s.hH.1 ℂ)).2 ⟨a.1.2, by
    have : ad s.H.L ℂ n ∈ ChevalleyGroups.submoduleInProof_7 s.H ℂ (mvPolynomialInProof_3 (⊤ : LtImpl s.l) s.μ 0) := submoduleMembership_7 fun i c => by_contra fun d => c ⟨trivial, by
      have := (l i d).1; rw [dotProduct_neg] at this; omega⟩
    rw [ex, add_assoc, add_sub_cancel_left, pow_two]
    exact add_mem this (Submodule.smul_mem _ _ (mulMemSubmodule this this fun v c w d => ⟨trivial, by
      rw [add_dotProduct]; exact add_pos c.2 d.2⟩))⟩)
  have f' := FrobeniusMatrices.insertDistinct f (FrobeniusMatrices.analyticAtGtDet a)
  have p₁ := matrixInProof_249 p (FrobeniusMatrices.isAlgebraicValuation a).1 f'
  obtain ⟨m, ⟨S, h⟩, -⟩ := matrixMvPolynomial_5.1 p₁
  obtain ⟨b, b1Impl, b2Impl, b3Impl⟩ := algebIdentity g
  obtain ⟨q, q1Impl, q2Impl, q3Impl⟩ := tor ssImpl (h.ssImpl m b2Impl) fun v c => by
    rw [← one_mulVec (coeffEqF s), ← nonsing_inv_mul _ (FrobeniusMatrices.analyticAtGtDet a), ← mulVec_mulVec, e, mulVec_mulVec, ← h.mvPolynomialSubring v, ← h.singleIdentity]
    exact (congrArg _ (b3Impl _ (by rw [h.as, c, mulVec_zero])).2).trans (mulVec_zero _)
  have i := (emptyMembership s.hH.1 q1Impl).2.1
  have h' := h.subgroupEquiv_2 (submonoidAddMem q1Impl).1.2 i
  have c : ∀ z, AddSubgroupIsOpenDifferentiableOn s.H z → (S * q⁻¹) *ᵥ z ∈ integralBound U := fun z c => (b3Impl _ (by
    rw [← mulVec_mulVec, h.as, q3Impl _ (by rwa [mulVec_mulVec, i, one_mulVec]), mulVec_zero])).1
  have p₂ := matrixInProof_249 p₁ (submonoidAddMem q1Impl).1 q2Impl
  rw [← Matrix.mul_assoc] at h' p₂
  refine ⟨_, mul_mem q1Impl (emptyMembership s.hH.1 k).1, FrobeniusMatrices.mulEqSubmodule q2Impl f', (fun (F : frameInProof s D) T (h' : mvPowerSeries_2 F T) (p₂ : matrixInProof_9 s F 0 y)
    (c : ∀ z, AddSubgroupIsOpenDifferentiableOn s.H z → T *ᵥ z ∈ integralBound U) => show ∃ Λ, GeneralPositionMatrixCondition_2 s U t y Λ F from ?_) _ _ h' p₂ c⟩
  have u : ∀ v ∈ integralBound U, F *ᵥ v ∈ (submoduleInProof_65 U t y).map F.mulVecLin := fun v c => ⟨v, submoduleIff_52.2 (vMembership_17 g c), rfl⟩
  obtain ⟨Λ, hΛ⟩ := weierstrassPIdentity s.hH.1 (W := (submoduleInProof_65 U t y).map F.mulVecLin) (by
    rintro _ ⟨a, c, rfl⟩ _ ⟨b, d, rfl⟩; exact ⟨_, submoduleMembership_90 g c d, h'.singleIdentity a b⟩) (fun z d => h'.mvPolynomialSubring z ▸ u _ (c z d)) (by
      rintro z d o _ ⟨a, r, rfl⟩
      rw [mulVecLin_apply, ← h'.mvPolynomialSubring z, ← h'.singleIdentity, valueEqZero_577 g (c z d) (fun v w => bEqZero_2 (submoduleSpanInduction g.1) (integralBoundLeLinearMap (mulVecLin _) (fun x j =>
        (congrArg (· ∈ integralBound U) (MonodromyFramework.AlgImpl.comapIdentityIdentity_10 _ x)).mpr (comapIdentityIffSubmodule (lieSub_2 g.1.2.1 _ (submoduleMembership w) x j))) (c z d)) fun v' w' => ?_)
          (submoduleIffComapIdentity.1 r).1, mulVec_zero]
      rw [h'.as, ← o _ (u _ (comapIdentityIffSubmodule (submoduleMembership w'))) _ (u _ (comapIdentityIffSubmodule (submoduleMembership w))), traceIdentity, traceIdentity, (ext_iff_mulVec.2 fun x => by
        rw [h'.mulBoundInProof, ← mulVec_mulVec, ← mulVec_mulVec] : ad D.L ℂ (T *ᵥ _) = T * ad s.H.L ℂ _ * F), ← Matrix.mul_assoc,
        trace_mul_comm]
      exact congrArg trace (ext_iff_mulVec.2 fun x => by simp only [← mulVec_mulVec, h'.singleIdentity, h'.mvPolynomialSubring]))
  exact ⟨Λ, g, p₂, Set.ext fun z => Iff.trans (exists_congr fun _ => and_congr_left' submoduleIff_52.symm) (hΛ z)⟩

end PureShimura.PowerSeriesExpansions.Q
