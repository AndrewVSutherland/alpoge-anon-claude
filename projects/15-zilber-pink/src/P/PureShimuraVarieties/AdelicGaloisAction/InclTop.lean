import P.PureShimuraVarieties.AdelicGaloisAction.MulDistinct
import P.PureShimuraVarieties.RootsAndWeights.BaseSuppBaseSupportEquiv
import P.PureShimuraVarieties.RootsAndWeights.ValueEqZero

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.matrixInProof_3.TopAdjoinIUnionTheory
open Matrix LieAlgebra LieModule LieSubalgebra PureShimura.LT PureShimura.LT.A PureShimura.Lie PureShimura.L Complex
open Module (finrank finBasis)
open Top (dualNumber)
variable {n r : ℕ} {L : LieLattice n} {J : MatrixMvPolynomialCondition n ℝ} {E : dualNumber} {A : Matrix (Fin r) (Fin r) ℤ} {U : CoeffConstantZeroCondition n} {V : Submodule ℂ (MatrixMvPolynomialCondition n ℂ)}
  {s : Set (MatrixMvPolynomialCondition n ℂ)} {t x y : MatrixMvPolynomialCondition n ℂ} {v : Fin r → ℤ} {σ : valuationSubringArithmeticAction}

def aevalIff_2 (V : Submodule ℂ (MatrixMvPolynomialCondition n ℂ)) : CoeffConstantZeroCondition n := (V.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _)
def SubalgebraInsertCondition (V : Submodule ℂ (MatrixMvPolynomialCondition n ℂ)) : Prop := ∀ σ, ∀ v ∈ V, S σ v ∈ V
theorem integralBoundLeLinearMap : integralBound U ≤ V ↔ ∀ u ∈ U, LT.A.idealEqFinrank u ∈ V := Submodule.span_le.trans Set.image_subset_iff
theorem integralBoundIff {u} : LT.A.idealEqFinrank u ∈ integralBound U ↔ u ∈ U := (comapIdentityIffSubmodule (y := isAdicCompleteIdeal u)).trans submoduleIff_8
theorem valueEqZero_49 {U' : CoeffConstantZeroCondition n} (h : ∀ u ∈ U, ∀ w ∈ U', B L (LT.A.idealEqFinrank u) (LT.A.idealEqFinrank w) ∈ V) (a : x ∈ integralBound U) (b : y ∈ integralBound U') : B L x y ∈ V :=
  iffSubmoduleMemIInf_3.1 (integralBoundLeLinearMap.2 (fun u c => iffSubmoduleMemIInf_3.2 fun _ d => integralBoundLeLinearMap (V := V.comap (B L (LT.A.idealEqFinrank u))).2 (h u c) d) a) y b
theorem integralBoundEqV (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) (h : SubalgebraInsertCondition V) : integralBound (aevalIff_2 V) = V := by
  classical
  refine le_antisymm (integralBoundLeLinearMap.2 fun _ m => m) fun v m => ?_
  suffices k : ∀ s : Finset (Fin n), ∀ v ∈ V, (∀ i ∉ s, v i = 0) → v ∈ integralBound (aevalIff_2 V) from k Finset.univ v m (by simp)
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro v m z
    have e : ∀ k ∈ s, ∀ w ∈ V, (∀ i ∉ s, w i = 0) → w k = 0 → w ∈ integralBound (aevalIff_2 V) := fun k a w b c d =>
      ih _ (Finset.erase_ssubset a) w b fun i t => (eq_or_ne i k).elim (· ▸ d) fun q => c i fun u => t (Finset.mem_erase.2 ⟨q, u⟩)
    obtain rfl | v0 := eq_or_ne v 0
    · exact zero_mem _
    obtain ⟨w, finsuppStrictBound, w1Impl, w2Impl, submoduleExpSym⟩ : ∃ w, w ≠ 0 ∧ w ∈ V ∧ (∀ i ∉ s, w i = 0) ∧ w ∈ integralBound (aevalIff_2 V) := by
      by_contra! c
      obtain ⟨k, a : v k ≠ 0⟩ := Function.ne_iff.1 v0
      have u1 := V.smul_mem (v k)⁻¹ m
      have primrecGtUnpair : ∀ i ∉ s, ((v k)⁻¹ • v) i = 0 := fun i t => by simp [z i t]
      have wittVector : ((v k)⁻¹ • v) k = 1 := inv_mul_cancel₀ a
      generalize (v k)⁻¹ • v = u at u1 primrecGtUnpair wittVector
      have u4 : ∀ σ : valuationSubringArithmeticAction, ∀ i ∉ s, (S σ u - u) i = 0 := fun σ i t => show σ (u i) - u i = 0 by simp [primrecGtUnpair i t]
      choose q hq using fun i => aIdentity_6 a2 (c := u i) fun σ => congrFun (sub_eq_zero.1 (by_contra fun d =>
        c (S σ u - u) d (sub_mem (h σ u u1) u1) (u4 σ) (e k (by_contra fun t => a (z k t)) _ (sub_mem (h σ u u1) u1) (u4 σ)
          (show σ (u k) - u k = 0 by simp [wittVector])))) i
      obtain rfl : LT.A.idealEqFinrank q = u := funext hq
      exact c _ (fun d => by simp [d] at wittVector) u1 primrecGtUnpair (integralBoundIff.2 u1)
    obtain ⟨k, a : w k ≠ 0⟩ := Function.ne_iff.1 finsuppStrictBound
    simpa using add_mem (e k (by_contra fun t => a (w2Impl k t)) _ (sub_mem m (V.smul_mem (v k / w k) w1Impl))
      (fun i t => by simp [z i t, w2Impl i t]) (by simp [a])) (Submodule.smul_mem _ (v k / w k) submoduleExpSym)
theorem finrankIdentity_49 : finrank ℂ (integralBound U) = finrank ℚ U := by
  have b := finBasis ℚ U
  have e : integralBound U = Submodule.span ℂ (Set.range fun k => LT.A.idealEqFinrank (b k)) := le_antisymm (integralBoundLeLinearMap.2 fun x h =>
    (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨fun k => b.repr ⟨x, h⟩ k, funext fun i => by
      simpa [LT.A.idealEqFinrank, -Module.Basis.sum_repr] using congrArg (fun z : U => (z.1 i : ℂ)) (b.sum_repr ⟨x, h⟩)⟩)
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun k => integralBoundIff.2 (b k).2))
  rw [e, finrank_span_eq_card, Fintype.card_fin]
  exact ((linearIndependent_algebraMap_comp_iff (S := ℂ)).2 (b.linearIndependent.map' U.subtype U.ker_subtype) :)
def rangeLeStar (s : Set (MatrixMvPolynomialCondition n ℂ)) : Submodule ℂ (MatrixMvPolynomialCondition n ℂ) := Submodule.span ℂ {y | ∃ σ, ∃ x ∈ s, S σ x = y}
theorem subgroupSubfieldSubset (h : ∀ σ, ∀ x ∈ s, S σ x ∈ V) : rangeLeStar s ≤ V := Submodule.span_le.2 (by rintro _ ⟨σ, x, m, rfl⟩; exact h σ x m)
theorem submoduleSubsetSpanMem_5 (σ : valuationSubringArithmeticAction) (h : x ∈ s) : S σ x ∈ rangeLeStar s := Submodule.subset_span ⟨σ, x, h, rfl⟩
theorem comapSubmodule_16 : SubalgebraInsertCondition (rangeLeStar s) := fun σ _ m => subgroupSubfieldSubset (V := (rangeLeStar s).comap (S σ)) (fun ρ _ a => submoduleSubsetSpanMem_5 (ρ.trans σ) a) m
theorem comapSubmoduleSubmoduleMem (σ : valuationSubringArithmeticAction) (h : x ∈ Submodule.span ℂ s) : S σ x ∈ rangeLeStar s :=
  comapSubmodule_16 σ x (Submodule.span_le.2 (fun _ m => submoduleSubsetSpanMem_5 (.refl ℂ) m) h)
theorem nMembership_9 {M : Type} [AddCommGroup M] [Module ℂ M] (f : MatrixMvPolynomialCondition n ℂ →ₗ[ℂ] M) {N : Submodule ℂ M} {ι : Type} {g : ι → MatrixMvPolynomialCondition n ℂ}
    (h : ∀ σ i, f (S σ (g i)) ∈ N) (m : y ∈ rangeLeStar (Set.range g)) : f y ∈ N :=
  subgroupSubfieldSubset (V := N.comap f) (fun σ => Set.forall_mem_range.2 (h σ)) m
theorem nMembership_8 {M : Type} [AddCommGroup M] [Module ℂ M] {τ : ℂ →+* ℂ} (f : MatrixMvPolynomialCondition n ℂ →ₛₗ[τ] M) {N : Submodule ℂ M} {ι : Type}
    {g : ι → MatrixMvPolynomialCondition n ℂ} (h : ∀ i, f (g i) ∈ N) (m : y ∈ Submodule.span ℂ (Set.range g)) : f y ∈ N :=
  Submodule.span_le (p := N.comap f).2 (Set.range_subset_iff.2 h) m
theorem vMembership_24 (f : MatrixMvPolynomialCondition n ℂ →ₗ[ℂ] MatrixMvPolynomialCondition n ℂ) (h : ∀ u ∈ U, f (LT.A.idealEqFinrank u) ∈ V) (m : y ∈ integralBound U) : f y ∈ V := integralBoundLeLinearMap (V := V.comap f).2 h m
theorem aevalIffIff {u} : u ∈ aevalIff_2 V ↔ LT.A.idealEqFinrank u ∈ V := Iff.rfl
theorem mvPolynomialEqSum (h : x = 0) : x ∈ V := h ▸ zero_mem V
theorem valueEqZero_245 : LT.A.idealEqFinrank (0 : MatrixMvPolynomialCondition n ℚ) = 0 := funext fun _ => Rat.cast_zero
theorem aevalIffMembership_3 {U' : Submodule ℂ (MatrixMvPolynomialCondition n ℂ)} (h : ∀ t ∈ U', ∀ w ∈ V, B L t w ∈ V) : ∀ u ∈ aevalIff_2 U', ∀ w ∈ aevalIff_2 V, PureShimura.ad L ℚ u *ᵥ w ∈ aevalIff_2 V :=
  fun u a w b => (congrArg (· ∈ V) (mulVecDotProductEq_4 u w)).mpr (h _ a _ b)
theorem evenRankSingleEq (σ : valuationSubringArithmeticAction) (t x : MatrixMvPolynomialCondition n ℂ) : B L t (S σ x) = S σ (B L (S σ.symm t) x) := by rw [mulVecDotProductEq_2, xIdentity_8]
theorem evenRank {𝓜 : Set (Fin r → ℤ)} (c : TwoNegPosLieSubalgebraData A) (subIsSymm : Aᵀ = A) (r2 : 2 ≤ r) (ne : 𝓜.Nonempty)
    (h : ∀ μ ∈ 𝓜, ∀ l, μ - A *ᵥ Pi.single l (μ l) ∈ 𝓜) (a : SubmonoidMatrixSubmoduleIdealData A v) : ∃ μ ∈ 𝓜, Even (v ⬝ᵥ μ) := by
  obtain ⟨i, m, o, rfl⟩ := a
  induction o with
  | s m l _ ih =>
    obtain ⟨μ, a, b⟩ := ih
    refine ⟨_, h μ a l, (congrArg Even ?_).mp b⟩
    rw [← sub_sub, sub_dotProduct (_ - m), dotProduct_sub, dotProduct_mulVec, sub_vecMul, single_one_vecMul]
    simp [c.two, row]; ring
  | z =>
    obtain ⟨j, d, e⟩ : ∃ j, i ≠ j ∧ A i j ≠ 0 := by
      by_contra! k
      have := c.con {i} ⟨i, rfl⟩ fun _ a j b => by_contra fun z => b (a ▸ k j (Ne.symm z))
      have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.2 r2
      exact Set.singleton_ne_univ i ‹_›
    have e' : A j i = A i j := congrFun₂ subIsSymm i j
    obtain ⟨δ, δ0, p⟩ := c.pos
    have p1 := congrFun₂ p.isHermitian i j
    have p2 := p.dotProduct_mulVec_pos (x := Pi.single i 1 + Pi.single j 1) fun z => by simpa [d] using congrFun z i
    simp [mulVec_add, c.two, e', e] at p1 p2
    replace e : A i j = -1 := by
      have := c.neg i j d
      have : -2 < A i j := by rw [p1] at p2; nlinarith [δ0 j]
      omega
    obtain ⟨μ, a⟩ := ne
    by_contra! k
    have k1Impl := k _ a
    have k2Impl := k _ (h _ a j)
    have k3 := k _ (h _ (h _ a i) j)
    simp [e, e', c.two, Int.odd_iff] at k1Impl k2Impl k3
    omega

variable (P : IntermediateFieldMatrixSubmoduleData L J E A U)
abbrev W := submoduleInProof_24 L P.e P.f
abbrev differentiableAtGtIntegral (i : Fin r) := B L (P.e i) (P.f i)
def arithmeticRoth (v : Fin r → ℤ) (x : MatrixMvPolynomialCondition n ℂ) : Prop := x ∈ W P ∧ ∀ i, B L (differentiableAtGtIntegral P i) x = ((v ᵥ* A) i : ℂ) • x
theorem singleInProof_14 (i : Fin r) : arithmeticRoth P (Pi.single i 1) (P.e i) := ⟨submoduleMembership_5 i, fun j => by rw [single_one_vecMul]; exact (triImpl P).he i j⟩
include P in
theorem valueNeZero_143 (h : v ≠ 0) : ∃ i, ((v ᵥ* A) i : ℂ) ≠ 0 := by_contra fun z => Top.U.detNeZero_3 P.aevalIff_3.1
  (exists_vecMul_eq_zero_iff.1 ⟨v, h, funext fun i => Int.cast_eq_zero (α := ℂ).1 (by_contra fun d => z ⟨i, d⟩)⟩)
variable {P}
theorem arithmeticRoth.tor (h : arithmeticRoth P v x) {a : Fin r → ℂ} (e : ∀ i, B L t (P.e i) = a i • P.e i) (f : ∀ i, ∃ b : ℂ, B L t (P.f i) = b • P.f i) :
    B L t x = (∑ k, v k * a k) • x := by
  obtain ⟨m, rfl⟩ : ∃ m, A.map (Int.cast : ℤ → ℂ) *ᵥ m = a := ⟨(A.map Int.cast)⁻¹ *ᵥ a, by
    rw [mulVec_mulVec, mul_nonsing_inv _ (by rw [← Int.cast_det]; exact (Int.cast_ne_zero.2 (Top.U.detNeZero_3 P.aevalIff_3.1)).isUnit),
      one_mulVec]⟩
  have k : B L (t - ∑ j, m j • differentiableAtGtIntegral P j) x = 0 := iffSubmoduleMemIInf_3.1 (valueNonneg_61 submoduleMembership_18 fun i => by
    obtain ⟨b, f⟩ := f i
    have := evalInProof (L := L) t (differentiableAtGtIntegral P i) (P.e i)
    simp only [evalInProof t (P.e i), e, f, map_smul, map_add, LinearMap.add_apply, LinearMap.smul_apply, (triImpl P).evalIdentity_22, smul_smul,
      ← add_smul] at this
    obtain rfl : b = -(A.map (Int.cast : ℤ → ℂ) *ᵥ m) i := by
      linear_combination -(2 : ℂ)⁻¹ * smul_left_injective ℂ ((triImpl P).e0 i) this
    simp only [Submodule.mem_bot, map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, e, f,
      (triImpl P).he, (triImpl P).relIndexIdentity, smul_smul, ← Finset.sum_smul, ← sub_smul]
    simp [mulVec, dotProduct, mul_comm]) x h.1
  simp only [map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, h.2, smul_smul,
    ← Finset.sum_smul, sub_eq_zero] at k
  rw [k]
  simp only [vecMul, mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum, map_apply]
  rw [Finset.sum_comm]
  simp only [mul_comm (m _), mul_assoc]
theorem arithmeticRoth.torsionPoints (h : arithmeticRoth P v x) (cm : FiniteDimensionalStarCondition E) (σ : valuationSubringArithmeticAction) : B L (comapIdentity J) (S σ x) = (I * (v ⬝ᵥ P.μ σ : ℤ)) • S σ x := by
  rw [evenRankSingleEq, h.tor (a := fun i => σ.symm (I * P.μ σ i)) (fun i => by rw [← xIdentity_12 σ (P.e i), ← mulVecDotProductEq_2, LT.A.torsionPoints, mapMulMulVecEq])
    fun i => ⟨_, by rw [← xIdentity_12 σ (P.f i), ← mulVecDotProductEq_2, hdfImpl P cm, mapMulMulVecEq]⟩, mapMulMulVecEq]
  simp [dotProduct, Finset.mul_sum, mul_left_comm]
theorem arithmeticRoth.existsCharZeroIsAlgClosed (h : arithmeticRoth P v x) (a : S σ x ∈ W P) (e : ∀ i, S σ (differentiableAtGtIntegral P i) = -differentiableAtGtIntegral P i) : arithmeticRoth P (-v) (S σ x) := ⟨a, fun i => by
  have := congrArg (S σ) (h.2 i)
  rw [mulVecDotProductEq_2, e, mapMulMulVecEq, map_neg, LinearMap.neg_apply, neg_eq_iff_eq_neg] at this
  rw [this, neg_vecMul, map_intCast, Pi.neg_apply, Int.cast_neg, neg_smul]⟩
theorem arithmeticRoth.cjImpl (h : arithmeticRoth P v x) : arithmeticRoth P (-v) (S cjImpl x) := h.existsCharZeroIsAlgClosed ((triImpl P).submoduleMembership_60 h.1) (triImpl P).mvPolynomialPolynomial_2
theorem triToSubmoduleMap (cm : FiniteDimensionalStarCondition E) (p : LT.A.valuationSubringInProof E σ (.refl ℂ)) : (∀ v x, arithmeticRoth P v x → arithmeticRoth P v (S σ x)) ∨ ∀ v x, arithmeticRoth P v x → arithmeticRoth P (-v) (S σ x) :=
  have i := fun i => ((triImpl P).toSubmoduleInProof_2 i).colIdentity (L := L) ((triImpl P).memSupportIffCoeffSum i)
  (LT.A.valuationSubringInProof.starIdentity cm p.symm).imp (fun k v x h => ⟨(triImpl P).submoduleMembership_20 cm p h.1, fun j => by
    have := congrArg (S σ) (h.2 j)
    rwa [mulVecDotProductEq_2, (i j).congr k, mapMulMulVecEq, map_intCast] at this⟩) fun k v x h =>
      h.existsCharZeroIsAlgClosed ((triImpl P).submoduleMembership_20 cm p h.1) fun j => ((i j).conj (σ := .refl ℂ) k).trans ((triImpl P).mvPolynomialPolynomial_2 j)
variable (P) in
structure MemLineSpanInclData (p : FlipCondition n ℂ) : Prop where
  mem : ∀ x, p *ᵥ x ∈ W P
  mvPolynomialNeAeval : ∀ x y, p *ᵥ B L x y = B L x (p *ᵥ y)
  id : ∀ x ∈ W P, p *ᵥ x = x
  line : ∀ v x y, v ≠ 0 → arithmeticRoth P v x → x ≠ 0 → arithmeticRoth P v y → ∃ c : ℂ, c • x = y
  span : W P ≤ Submodule.span ℂ (Set.range (differentiableAtGtIntegral P) ∪ {x | x ≠ 0 ∧ ∃ v, v ≠ 0 ∧ SubmonoidMatrixSubmoduleIdealData A v ∧ arithmeticRoth P v x})
variable (hJImpl : J ∈ pts L)
include hJImpl
theorem cardEqNatDegree (id : ∀ x, ∀ y ∈ W P, B L x y ∈ W P) : ∃ p, MemLineSpanInclData P p := by
  letI := mulMemToSubmodule L ℂ
  letI := la L ℂ
  have := letIInProof_2 L ℂ hJImpl
  let K : LieIdeal ℂ (MatrixMvPolynomialCondition n ℂ) := { W P with lie_mem := fun h => id _ _ h }
  have := Top.U.isKillingInProof K
  have t := triImpl P
  obtain ⟨H, b, b1Impl, b2Impl, b3Impl⟩ := Top.U.existsLieSubalgebraBasis (𝔤 := K) (Top.U.detNeZero_3 P.aevalIff_3.1) P.aevalIff_3.1.two (e := fun i => ⟨P.e i, submoduleMembership_5 i⟩)
    (f := fun i => ⟨P.f i, submoduleMembership_9 i⟩) (fun i z => t.e0 i (congrArg Subtype.val z)) (fun i j => Subtype.ext (P.rel i j).1)
    (fun i j => Subtype.ext ((t.relIndexIdentity i j).trans (by rw [← Int.cast_neg, Int.cast_smul_eq_zsmul]; rfl)))
    (fun i j d => Subtype.ext (t.efImpl i j d)) (eq_top_iff.2 fun x _ => by
      obtain ⟨y, a, e⟩ := powBoundInProof_71 (W := (LieSubalgebra.map K.incl (lieSpan ℂ K (Set.range (fun i => ⟨P.e i, submoduleMembership_5 i⟩) ∪
        Set.range fun i => ⟨P.f i, submoduleMembership_9 i⟩))).toSubmodule) (fun _ a _ b => LieSubalgebra.lie_mem _ a b)
        (fun i => ⟨⟨_, subset_lieSpan (.inl ⟨i, rfl⟩), rfl⟩, _, subset_lieSpan (.inr ⟨i, rfl⟩), rfl⟩) x.2
      exact (Subtype.ext e : y = x) ▸ a)
  obtain ⟨p, p1, p2, p3Impl⟩ := Top.U.killingComplIdentity K
  obtain ⟨ι, _, β, w, hw⟩ := existsBasisSubmodule b
  have discriminantDeriv : ∀ i, (b.h i).1 = differentiableAtGtIntegral P i := fun i => by rw [← (b.sl2 i).lie_e_f, b2Impl, b3Impl]; rfl
  have hs : ∀ x ∈ H, x.1 ∈ Submodule.span ℂ (Set.range (differentiableAtGtIntegral P)) := fun x m => Submodule.span_le
    (p := (Submodule.span ℂ (Set.range (differentiableAtGtIntegral P))).comap K.incl.toLinearMap).2
      (Set.range_subset_iff.2 fun i => Submodule.subset_span ⟨i, (discriminantDeriv i).symm⟩) (b.coe_cartan_eq_span.le m)
  have k : ∀ v x (a : arithmeticRoth P v x) j, β.repr ⟨x, a.1⟩ j ≠ 0 → w j = v := fun v x a j => hw.wt fun z => Subtype.ext (a.tor
    (fun i => by have := congrArg Subtype.val (b.baseSupp_apply_smul_e i z); rw [b2Impl] at this; exact this.symm) fun i =>
      (Submodule.mem_span_singleton.1 (Submodule.span_le (p := (ℂ ∙ P.f i).comap ((B L).flip (P.f i))).2
        (Set.range_subset_iff.2 fun j => Submodule.mem_span_singleton.2 ⟨_, (t.relIndexIdentity i j).symm⟩) (hs _ z.2))).imp fun _ => Eq.symm)
  refine ⟨LinearMap.toMatrix' p, fun x => ?_, fun x y => ?_, fun x a => ?_, fun v x y v0 a x0 a' => ?_, fun x a =>
    coeffMemE β (W := (Submodule.span ℂ _).comap K.incl.toLinearMap) (y := ⟨x, a⟩) fun j _ => ?_⟩
  · rw [LinearMap.toMatrix'_mulVec]; exact (p1 x).1
  · simp only [LinearMap.toMatrix'_mulVec]; exact p3Impl x y
  · rw [LinearMap.toMatrix'_mulVec]; exact p2 x a
  · obtain ⟨j, d⟩ := Finsupp.ne_iff.1 (β.repr.map_ne_zero_iff.2 fun z : (⟨x, a.1⟩ : K) = 0 => x0 (congrArg Subtype.val z))
    have l : ∀ y (a : arithmeticRoth P v y), ∃ c : ℂ, c • (β j).1 = y := fun y a' => (Submodule.mem_span_singleton.1 (coeffMemE β (y := ⟨y, a'.1⟩)
      fun j' d' => hw.inj j j' ((k v x a j d).trans (k v y a' j' d').symm) ((k v x a j d).trans_ne v0) ▸
        Submodule.mem_span_singleton_self _)).imp fun _ => congrArg Subtype.val
    obtain ⟨⟨c, e⟩, c', rfl⟩ := And.intro (l x a) (l y a')
    exact ⟨c' / c, by rw [← e, smul_smul, div_mul_cancel₀ _ (left_ne_zero_of_smul (e.trans_ne x0))]⟩
  · by_cases z : w j = 0
    · exact Submodule.span_mono Set.subset_union_left (hs _ (hw.tor j z))
    refine Submodule.subset_span (.inr ⟨fun d => β.ne_zero j (Subtype.ext d), w j, z, b1Impl ▸ hw.rtImpl j z, (β j).2, fun i => ?_⟩)
    have := congrArg Subtype.val (hw.mulEqDiagonal_2 (b.h' i) j)
    simp only [b.baseSupp_apply_h', b1Impl] at this
    rw [← discriminantDeriv]
    exact this.trans (congrArg (· • (β j).1) (by simp [vecMul, dotProduct]))
variable {p : FlipCondition n ℂ} (R : MemLineSpanInclData P p)
include R
theorem MemLineSpanInclData.aevalElim (h : ∀ y ∈ W P, B L x y = 0) : p *ᵥ x = 0 := xEqZero_2 hJImpl (ext_iff_mulVec.2 fun y => by
  rw [← fderivIdentityEvalEq, evalEqCoeff_2, ← R.mvPolynomialNeAeval, evalEqCoeff_2, mulVec_neg, R.mvPolynomialNeAeval, h _ (R.mem y), neg_neg, zero_mulVec])
variable (F : P.FullImpl)
include F
theorem MemLineSpanInclData.existsMvPolynomialAeval (q : ¬ LT.A.valuationSubringInProof E σ (.refl ℂ)) (a : x ∈ W P) : p *ᵥ S σ x = 0 := R.aevalElim hJImpl fun _ b => (triImpl P).mvPolynomialNeAeval F q a b
theorem MemLineSpanInclData.dim (cm : FiniteDimensionalStarCondition E) : ∃ d : ℕ, ∀ (k : ℕ) (g : Fin k → MatrixMvPolynomialCondition n ℂ), LinearIndependent ℂ g → (∀ i, g i ∈ W P) →
    (∀ σ, LT.A.valuationSubringInProof E σ (.refl ℂ) → ∀ i, S σ (g i) ∈ Submodule.span ℂ (Set.range g)) → finrank ℂ (rangeLeStar (Set.range g)) = d * k := by
  obtain ⟨θ, hEMembership_2, -, hStarIdentity, valuationSubringInProof_117, T, t1, t2⟩ := mvPolynomialIffValuation cm
  refine ⟨T.card, fun k g li m h => ?_⟩
  have e : rangeLeStar (Set.range g) = Submodule.span ℂ (Set.range fun q : T × Fin k => S q.1.1 (g q.2)) :=
    le_antisymm (subgroupSubfieldSubset fun σ => Set.forall_mem_range.2 fun i => by
      obtain ⟨τ, a, b⟩ := t1 σ
      rw [← xIdentity_8 τ (S σ _), symmApplyApplyApplySymmApplyEq τ.symm]
      exact Submodule.span_le (p := (Submodule.span ℂ (Set.range fun q : T × Fin k => S q.1.1 (g q.2))).comap (S τ)).2
        (Set.range_subset_iff.2 fun j => Submodule.subset_span ⟨(⟨τ, a⟩, j), rfl⟩) (h (σ.trans τ.symm)
          (fun u c d => τ.symm_apply_eq.2 (valuationSubringInProof_117 _ _ b u c d).symm) i))
      (Submodule.span_le.2 (Set.range_subset_iff.2 fun q => submoduleSubsetSpanMem_5 _ ⟨_, rfl⟩))
  refine (congrArg (fun V : Submodule ℂ (MatrixMvPolynomialCondition n ℂ) => finrank ℂ V) e).trans ((finrank_span_eq_card
    (Fintype.linearIndependent_iff.2 fun c z ⟨ρ, i⟩ => ?_)).trans (by simp))
  have := congrArg (fun u => p *ᵥ S ρ.1.symm u) z
  simp only [map_sum, mapMulMulVecEq, mulVec_sum, mulVec_smul, map_zero, mulVec_zero, Fintype.sum_prod_type] at this
  rw [Finset.sum_eq_single_of_mem ρ (Finset.mem_univ ρ) fun σ _ d => Finset.sum_eq_zero fun j _ => by
    rw [symmApplyApplyApplySymmApplyEq, R.existsMvPolynomialAeval hJImpl F (fun q => d (Subtype.ext (t2 _ σ.2 _ ρ.2 (ρ.1.symm_apply_eq.1 (q θ hEMembership_2 hStarIdentity))))) (m j), smul_zero]] at this
  simp only [xIdentity_12, R.id _ (m _)] at this
  exact (map_eq_zero ρ.1.symm).1 (Fintype.linearIndependent_iff.1 li _ this i)
end PureShimura.matrixInProof_3.TopAdjoinIUnionTheory
