import P.SiegelModularVarieties.UniformOptimalBounds.HImageDisjoint
import P.SiegelModularVarieties.LieNormalizers.Term

set_option autoImplicit false
noncomputable section
namespace SiegelOptimalBounds.U.IdealInjectiveCondition
open SiegelModularVarieties Matrix Complex SiegelModularVarieties.ThetaGaloisAction
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g j : ℕ}

section
variable {n κ R : Type} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ] [CommRing R] (e : n × Fin j ≃ κ)
def valuationLePow (R : Type) [CommRing R] : (Fin j → Matrix n n R) →ₐ[R] Matrix κ κ R := .ofLinearMap
  { toFun := fun A => (blockDiagonal A).submatrix e.symm e.symm
    map_add' := fun A B => by rw [blockDiagonal_add]; rfl
    map_smul' := fun c A => by rw [blockDiagonal_smul]; rfl }
  (by show (blockDiagonal 1).submatrix _ _ = 1; rw [blockDiagonal_one, submatrix_one_equiv])
  fun A B => by
    show (blockDiagonal fun k => A k * B k).submatrix _ _ = (blockDiagonal A).submatrix _ _ * (blockDiagonal B).submatrix _ _
    rw [blockDiagonal_mul, submatrix_mul_equiv]
theorem finProdFinEquivIdentity (A : Fin j → Matrix n n R) (p q : n) (i k : Fin j) :
    valuationLePow e R A (e (p, i)) (e (q, k)) = if i = k then A i p q else 0 := by
  show blockDiagonal A (e.symm (e _)) (e.symm (e _)) = _
  rw [e.symm_apply_apply, e.symm_apply_apply, blockDiagonal_apply]
theorem containsSpecialLinearLeTrans (A : Fin j → Matrix n n R) : (valuationLePow e R A)ᵀ = valuationLePow e R fun i => (A i)ᵀ := by
  show ((blockDiagonal A).submatrix _ _)ᵀ = _
  rw [transpose_submatrix, blockDiagonal_transpose]; rfl
theorem coeffIdentityMapZero {R' : Type} [CommRing R'] (f : R → R') (h : f 0 = 0) (A : Fin j → Matrix n n R) :
    (valuationLePow e R A).map f = valuationLePow e R' fun i => (A i).map f := by
  show ((blockDiagonal A).map f).submatrix e.symm e.symm = _
  rw [blockDiagonal_map _ _ h]; rfl
theorem injectiveInProof_66 : Function.Injective (valuationLePow e R) := fun A B h => funext fun i => Matrix.ext fun p q => by
  simpa [finProdFinEquivIdentity] using congrFun (congrFun h (e (p, i))) (e (q, i))
theorem castMatrixLinearCombination {A : Fin j → Matrix n n R} (h : ∀ i, IsUnit (A i).det) : (valuationLePow e R A)⁻¹ = valuationLePow e R fun i => (A i)⁻¹ :=
  inv_eq_right_inv (by rw [← map_mul, ← map_one (valuationLePow e R)]; exact congrArg _ (funext fun i => mul_nonsing_inv _ (h i)))
omit [DecidableEq n] [DecidableEq κ] in
theorem sumIdentity_764 (x y : κ → R) : x ⬝ᵥ y = ∑ i, (fun p => x (e (p, i))) ⬝ᵥ fun p => y (e (p, i)) := by
  rw [dotProduct, ← e.sum_comp, Fintype.sum_prod_type_right]; rfl
theorem sumIdentity_700 (A : Fin j → Matrix n n R) (x y : κ → R) :
    x ⬝ᵥ valuationLePow e R A *ᵥ y = ∑ i, (fun p => x (e (p, i))) ⬝ᵥ A i *ᵥ fun p => y (e (p, i)) := by
  rw [sumIdentity_764 e]
  refine Finset.sum_congr rfl fun i _ => congrArg _ (funext fun p => ?_)
  rw [mulVec, sumIdentity_764 e, Finset.sum_eq_single i (fun k _ h => by simp [dotProduct, finProdFinEquivIdentity, h.symm]) (by simp)]
  simp [dotProduct, mulVec, finProdFinEquivIdentity]
theorem posDefInProof_29 {A : Fin j → Matrix n n ℝ} (h : ∀ i, (A i).PosDef) : (valuationLePow e ℝ A).PosDef := by
  refine .of_dotProduct_mulVec_pos ((containsSpecialLinearLeTrans e A).trans (congrArg _ (funext fun i => (h i).1))) fun x hx => ?_
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hx
  obtain ⟨⟨p, i⟩, rfl⟩ := e.surjective a
  rw [sumIdentity_700]
  exact Finset.sum_pos' (fun i _ => (h i).posSemidef.dotProduct_mulVec_nonneg _)
    ⟨i, Finset.mem_univ i, (h i).dotProduct_mulVec_pos (Function.ne_iff.2 ⟨p, ha⟩)⟩
end

def expIdentity_5 (g j : ℕ) : Fin g × Fin j ≃ Fin (j * g) := (Equiv.prodComm _ _).trans finProdFinEquiv
def e2 (g j : ℕ) : idealMvPowerSeries_2 g × Fin j ≃ idealMvPowerSeries_2 (j * g) := (Equiv.sumProdDistrib _ _ _).trans ((expIdentity_5 g j).sumCongr (expIdentity_5 g j))
abbrev φ (R : Type) [CommRing R] : (Fin j → matrixSymplecticGroup g R) →ₐ[R] matrixSymplecticGroup (j * g) R := valuationLePow (e2 g j) R
theorem elimBoundEq (τ : Fin j → Pt g) : fromBlocksIdentity τ = valuationLePow (expIdentity_5 g j) ℂ τ := rfl
variable {R : Type} [CommRing R]
theorem fromBlocksIdentity_24 (a b c d : Fin j → Matrix (Fin g) (Fin g) R) : φ R (fun i => fromBlocks (a i) (b i) (c i) (d i)) =
    fromBlocks (valuationLePow (expIdentity_5 g j) R a) (valuationLePow (expIdentity_5 g j) R b) (valuationLePow (expIdentity_5 g j) R c) (valuationLePow (expIdentity_5 g j) R d) := by
  ext (x | x) (y | y) <;> rfl
theorem mulIdentity_720 : φ R (fun _ : Fin j => J (Fin g) R) = J (Fin (j * g)) R :=
  (fromBlocksIdentity_24 0 (-1) 1 0).trans (by rw [map_zero, map_neg, map_one]; rfl)
theorem iffMulIdentityMapMul (A : Fin j → matrixSymplecticGroup g R) : SubringIsHomogeneousOneData (φ R A) ↔ ∀ i, SubringIsHomogeneousOneData (A i) := by
  rw [SubringIsHomogeneousOneData, containsSpecialLinearLeTrans, ← mulIdentity_720, ← map_mul, ← map_mul, ← map_add, map_eq_zero_iff _ (injectiveInProof_66 _), funext_iff]; rfl
theorem toRIdentity_11 (A : Fin j → matrixSymplecticGroup g ℚ) : toR (φ ℚ A) = φ ℝ fun i => toR (A i) := coeffIdentityMapZero _ _ Rat.cast_zero A
theorem mulMembership_4 {τ : Fin j → Pt g} (h : ∀ i, τ i ∈ pNeEval g) : fromBlocksIdentity τ ∈ pNeEval (j * g) :=
  ⟨(containsSpecialLinearLeTrans (expIdentity_5 g j) τ).trans (congrArg _ (funext fun i => (h i).1)), by rw [elimBoundEq, coeffIdentityMapZero _ _ zero_im]; exact posDefInProof_29 _ fun i => (h i).2⟩
theorem coeffMembershipOfRealGt {τ : Fin j → Pt g} (h : ∀ i, τ i ∈ pNeEval g) : ofRealIdentity (fromBlocksIdentity τ) = φ ℝ fun i => ofRealIdentity (τ i) := by
  refine Eq.trans ?_ (fromBlocksIdentity_24 _ _ _ _).symm
  rw [ofRealIdentity, elimBoundEq, coeffIdentityMapZero _ _ zero_im, coeffIdentityMapZero _ _ zero_re, castMatrixLinearCombination _ fun i => (h i).2.det_pos.ne'.isUnit]
  simp only [← map_mul, ← map_add, ← map_neg]
  rfl
def symplecticGroupMemIff_2 (γ : Fin j → submoduleAddSubmonoid g) : submoduleAddSubmonoid (j * g) := ⟨φ ℤ fun i => (γ i).1, SymplecticGroup.mem_iff.2 (by
  rw [← mulIdentity_720, containsSpecialLinearLeTrans, ← map_mul, ← map_mul]; exact congrArg _ (funext fun i => SymplecticGroup.mem_iff.1 (γ i).2))⟩
theorem arithmeticActionIdentity_74 (l2Impl : TendstoFilterCondition) (γ : Fin j → submoduleAddSubmonoid g) {τ : Fin j → Pt g} (h : ∀ i, τ i ∈ pNeEval g) :
    arithmeticActionImpl (symplecticGroupMemIff_2 γ).1 (fromBlocksIdentity τ) = fromBlocksIdentity fun i => arithmeticActionImpl (γ i).1 (τ i) := by
  have e : (symplecticGroupMemIff_2 γ).1.map (Int.cast : ℤ → ℂ) = _ := (coeffIdentityMapZero _ _ Int.cast_zero _).trans
    ((congrArg _ (funext fun i => (fromBlocks_toBlocks _).symm)).trans (fromBlocksIdentity_24 _ _ _ _))
  rw [arithmeticActionImpl, den, e, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, elimBoundEq, elimBoundEq]
  simp only [← map_mul, ← map_add]
  rw [castMatrixLinearCombination, ← map_mul]
  · rfl
  · exact fun i => (((l2Impl g).2.1 (γ i)).2 _ (h i)).1.isUnit
theorem prodEqSum_11 {κ : Type} (j : ℕ) (f : Fin j → κ → ℂ) (h : ∀ i, Summable fun k => ‖f i k‖) :
    (Summable fun n : Fin j → κ => ‖∏ i, f i (n i)‖) ∧ ∑' n : Fin j → κ, ∏ i, f i (n i) = ∏ i, ∑' k, f i k := by
  induction j with
  | zero => exact ⟨.of_finite, by simp⟩
  | succ j ih =>
    obtain ⟨a, b⟩ := ih (fun i => f i.succ) fun i => h _
    rw [← (Fin.consEquiv fun _ => κ).summable_iff, ← (Fin.consEquiv fun _ => κ).tsum_eq, Fin.prod_univ_succ, ← b,
      tsum_mul_tsum_of_summable_norm (h 0) a]
    have e : ∀ x : κ × (Fin j → κ), f 0 x.1 * ∏ i : Fin j, f i.succ (x.2 i) = ∏ i, f i (Fin.consEquiv (fun _ => κ) x i) :=
      fun x => by rw [Fin.prod_univ_succ]; rfl
    have s := Summable.mul_norm (f := f 0) (g := fun n : Fin j → κ => ∏ i : Fin j, f i.succ (n i)) (h 0) a
    exact ⟨s.congr fun x => congrArg norm (e x), tsum_congr fun x => (e x).symm⟩
theorem intermediateFieldIdentity_57 {τ : Fin j → Pt g} (h : ∀ i, τ i ∈ pNeEval g) (y : idealMvPowerSeries_2 (j * g) → ℂ) :
    intermediateFieldInProof_2 (fromBlocksIdentity τ) y = ∏ i, intermediateFieldInProof_2 (τ i) (y ∘ Sum.map (idealInProof i) (idealInProof i)) := by
  refine Eq.trans ?_ (prodEqSum_11 j _ fun i => summableGtTerm (h i) _).2
  rw [← ((finProdFinEquiv.symm.arrowCongr (Equiv.refl ℤ)).trans (Equiv.curry _ _ _)).tsum_eq]
  refine tsum_congr fun n => ?_
  rw [term, elimBoundEq, sumIdentity_700, sumIdentity_764 (expIdentity_5 g j), sumIdentity_764 (expIdentity_5 g j) (y ∘ .inr), Finset.sum_div, Finset.sum_div,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ex, Finset.mul_sum, exp_sum]
  rfl

theorem detEqFromCols (l2Impl : TendstoFilterCondition) : IdealInjectiveCondition := fun _ _ => ⟨fun _ h => ⟨mulMembership_4 h, fun M c => by
    simp only [spanBound, inrIdentity_2]; exact intermediateFieldIdentity_57 h _⟩,
  ⟨fun R _ => φ R, fun _ _ => ⟨injectiveInProof_66 _, iffMulIdentityMapMul⟩, toRIdentity_11, fun _ => coeffMembershipOfRealGt⟩, fun γ => ⟨symplecticGroupMemIff_2 γ, fun _ => arithmeticActionIdentity_74 l2Impl γ⟩⟩

theorem toRMemSubmodule (𝔩 : Lie g) (Y : matrixSymplecticGroup g ℝ) : Y ∈ submoduleInProof_2 𝔩 ↔ ∀ l : ℝ →ₗ[ℚ] ℚ, Y.map l ∈ 𝔩 := by
  classical
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      intro l
      convert 𝔩.smul_mem (l 1) hA using 1
      ext a b
      simp only [map_apply, Matrix.smul_apply, smul_eq_mul]
      rw [mul_comm, ← smul_eq_mul, ← map_smul, Rat.smul_one_eq_cast]
    | zero => intro l; rw [Matrix.map_zero _ (map_zero l)]; exact zero_mem _
    | add x y _ _ a b => intro l; rw [Matrix.map_add _ (map_add l)]; exact add_mem (a l) (b l)
    | smul c x _ a => exact fun l => a (l.comp (LinearMap.mulLeft ℚ c))
  · let b := Module.Basis.ofVectorSpace ℚ ℝ
    have e : Y = ∑ k ∈ Finset.univ.biUnion fun q : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g => (b.repr (Y q.1 q.2)).support, b k • toR (Y.map (b.coord k)) := by
      ext p q
      conv_lhs => rw [← b.linearCombination_repr (Y p q), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
        (Finset.subset_biUnion_of_mem (fun q : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g => (b.repr (Y q.1 q.2)).support) (Finset.mem_univ (p, q)))
        (fun i a => a • b i) fun _ _ => zero_smul _ _]
      simp only [Matrix.sum_apply, Matrix.smul_apply, toR, map_apply, smul_eq_mul, Rat.smul_def, mul_comm]
      rfl
    rw [e]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h _, rfl⟩)
theorem submoduleBound {𝔩 𝔪 : Lie g} (h : 𝔩 ≤ 𝔪) : submoduleInProof_2 𝔩 ≤ submoduleInProof_2 𝔪 := Submodule.span_mono (Set.image_mono h)
theorem toRMemSubmodule_5 (𝔩 : Lie g) (A : matrixSymplecticGroup g ℚ) (h : A ∈ 𝔩) : toR A ∈ submoduleInProof_2 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩
theorem iffMapMulMapAdd {τ : Fin j → Pt g} (h : ∀ i, τ i ∈ pNeEval g) (Y : Fin j → matrixSymplecticGroup g ℝ) :
    φ ℝ Y ∈ normLeSingle (fromBlocksIdentity τ) ↔ ∀ i, Y i ∈ normLeSingle (τ i) := by
  show ofRealIdentity (fromBlocksIdentity τ) * φ ℝ Y + φ ℝ Y * ofRealIdentity (fromBlocksIdentity τ) = 0 ↔ _
  rw [coeffMembershipOfRealGt h, ← map_mul, ← map_mul, ← map_add, map_eq_zero_iff _ (injectiveInProof_66 _), funext_iff]; rfl

end SiegelOptimalBounds.U.IdealInjectiveCondition
