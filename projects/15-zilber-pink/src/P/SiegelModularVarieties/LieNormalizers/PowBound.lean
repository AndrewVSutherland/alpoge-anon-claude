import P.SiegelThetaBounds.ThetaNullValues.Shift
import P.SiegelModularVarieties.ProductLieSubalgebras.MsHT
import P.SiegelModularVarieties.LieNormalizers.StatementEqProofType
set_option autoImplicit false
noncomputable section

section
namespace OptimalSubvarieties.ThetaGaloisOrbits.subgroupInProof_6
open Matrix Complex SiegelModularVarieties Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 sym inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData HsInProof inrIdentity submoduleInProof_13)
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 ModelInProof SubmoduleLiftCondition IsSaturatedImpl HsImpl submoduleInProof_10)
open SiegelModularVarieties.GaloisOrbitLemmas (LtImpl aevalIdentity_2 matrixInProof_49 CardSubalgebraCondition Dv Bd CardNatAbsCondition mvPolynomialInProof_16 mvPolynomialInProof_26 padicIntDistinct CardInrIdentityCondition AnalyticOnNhdSubfieldCondition mvPolynomialEqLam ArithmeticSubmoduleMatrixCondition finrankBound AnalyticOnNhdPolynomialCondition TendstoComapCondition ValuationLamCondition finSuccEquivIdentity aMembership_5)
variable {g r M m n : ℕ}
open NumberField
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
theorem aMemSubmodule_17 {A : matrixSymplecticGroup (g + r) ℚ} (h : LowLieCondition A) :
    A ∈ Submodule.span ℚ {x | LowLieCondition x ∧ ∃ B : matrixSymplecticGroup (g + r) ℤ, (∀ i j, |B i j| ≤ 2) ∧ derivationInProof B = x} := by
  obtain ⟨h1, c, h2⟩ := h
  let W : matrixSymplecticGroup (g + r) ℤ := diagonal (Sum.elim 1 (-1))
  have w1Impl : SubringIsHomogeneousOneData (derivationInProof W) := by
    ext (i | i) (j | j) <;> simp [W, derivationInProof, J, diagonal_map, one_apply] <;> split_ifs <;> simp
  have w2Impl : ∀ j, derivationInProof W *ᵥ low ℚ g j = low ℚ g j := fun j => by simp [W, derivationInProof, low, diagonal_map]
  have submoduleExpSym : ∀ i j, |W i j| ≤ 2 := by
    rintro (i | i) (j | j) <;> simp only [W, diagonal_apply] <;> split_ifs <;> simp
  have idealInProof_4 := J_squared (Fin (g + r)) ℚ
  have matrixSubmodule_3 : derivationInProof (J (Fin (g + r)) ℤ) = J (Fin (g + r)) ℚ := by ext (i | i) (j | j) <;> simp [derivationInProof, J, one_apply]
  obtain ⟨s, hs⟩ : ∃ s, J (Fin (g + r)) ℚ * (A - c • derivationInProof W) = s := ⟨_, rfl⟩
  have s1 : sᵀ = s := by
    rw [← hs, transpose_mul, J_transpose, transpose_sub, transpose_smul, mul_neg, sub_mul, mul_sub, smul_mul_assoc,
      mul_smul_comm, eq_neg_of_add_eq_zero_left h1, eq_neg_of_add_eq_zero_left w1Impl]
    module
  have s2 : ∀ p j, s p (.inl (Fin.natAdd g j)) = 0 := fun p j => by
    have : s *ᵥ low ℚ g j = 0 := by rw [← hs, ← mulVec_mulVec, sub_mulVec, smul_mulVec, h2, w2Impl, sub_self, mulVec_zero]
    rw [low, mulVec_single_one] at this
    exact congrFun this p
  have e1 : s = ∑ p, ∑ q, s p q • single p q (1 : ℚ) := (matrix_eq_sum_single s).trans (by simp)
  have e : s + s = ∑ p, ∑ q, s p q • (single p q (1 : ℚ) + single q p 1) := by
    have e2 := congrArg transpose e1
    simp only [transpose_sum, transpose_smul, transpose_single, s1] at e2
    simp only [smul_add, Finset.sum_add_distrib]
    rw [← e1, ← e2]
  have eA : A = c • derivationInProof W + (-2⁻¹ : ℚ) • (J (Fin (g + r)) ℚ * (s + s)) := by
    rw [← hs, mul_add, ← mul_assoc, idealInProof_4, neg_mul, one_mul]; module
  rw [eA, e, Finset.mul_sum]
  refine add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨w1Impl, 1, fun j => by rw [w2Impl, one_smul]⟩, W, submoduleExpSym, rfl⟩))
    (Submodule.smul_mem _ _ (sum_mem fun p _ => ?_))
  rw [Finset.mul_sum]
  refine sum_mem fun q _ => ?_
  rw [mul_smul_comm]
  by_cases z : s p q = 0
  · rw [z, zero_smul]; exact zero_mem _
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨?_, 0, fun j => ?_⟩,
    J (Fin (g + r)) ℤ * (single p q 1 + single q p 1), fun a b => ?_, ?_⟩)
  · unfold SubringIsHomogeneousOneData
    rw [transpose_mul, J_transpose, transpose_add, transpose_single, transpose_single, add_comm (single q p _), mul_assoc,
      neg_mul, idealInProof_4, ← mul_assoc, idealInProof_4]
    simp
  · have a : q ≠ .inl (Fin.natAdd g j) := fun e => z (e ▸ s2 p j)
    have b : p ≠ .inl (Fin.natAdd g j) := fun e => z ((congrFun (congrFun s1 p) q).symm.trans (e ▸ s2 q j))
    have z0 : (single p q (1 : ℚ) + single q p 1) *ᵥ low ℚ g j = 0 := by
      rw [low, mulVec_single_one]
      funext x
      simp [single_apply, a, b]
    rw [← mulVec_mulVec, zero_smul, z0, mulVec_zero]
  · have k : ∀ p q, |(J (Fin (g + r)) ℤ * single p q (1 : ℤ) : matrixSymplecticGroup (g + r) ℤ) a b| ≤ 1 := fun p q => by
      by_cases e : b = q
      · rw [e, mul_single_apply_same, mul_one]
        rcases a with a | a <;> rcases p with p | p <;> simp [J, one_apply] <;> split_ifs <;> simp
      · simp [e]
    rw [mul_add, Matrix.add_apply]
    linarith [abs_add_le ((J (Fin (g + r)) ℤ * single p q (1 : ℤ) : matrixSymplecticGroup (g + r) ℤ) a b)
      ((J (Fin (g + r)) ℤ * single q p (1 : ℤ) : matrixSymplecticGroup (g + r) ℤ) a b), k p q, k q p]
  · rw [show derivationInProof (J (Fin (g + r)) ℤ * (single p q 1 + single q p 1)) = derivationInProof (J (Fin (g + r)) ℤ) *
      derivationInProof (single p q 1 + single q p 1) from Matrix.map_mul (f := Int.castRingHom ℚ), matrixSubmodule_3]
    congr 1
    ext x y
    simp [derivationInProof, single_apply, apply_ite (Int.cast : ℤ → ℚ)]
open OptimalSubvarieties.ThetaGaloisOrbits.G in
theorem mulEqDiagonal_3 (l : submoduleFrame) (g r : ℕ) : ∃ 𝔥 : Lie ((g + g) + (r + r)), TotalDegreeCondition 𝔥 2 ∧ (∀ T ∈ detEqUniv g r, OptimalSubvarieties.IntegralIdentityLogCondition 𝔥 (boundedDegreeMembership T T)) ∧
    ∀ S ∈ detEqUniv g r, ∀ S' ∈ detEqUniv g r, OptimalSubvarieties.IntegralIdentityLogCondition 𝔥 (boundedDegreeMembership S S') → S' ∈ OptimalSubvarieties.submoduleSubmodule ⊥ S := by
  obtain ⟨𝔭, p1, p2⟩ := (l.extInProof_3 g r).2.1
  let d : matrixSymplecticGroup (g + r) ℚ →ₗ[ℚ] matrixSymplecticGroup ((g + g) + (r + r)) ℚ :=
    ⟨⟨fun a => mvPolynomialIdentity_20 fun _ => a, fun a b => yEqZ fun s t => by simp only [addIdentity_256, mulIdentitySubmatrixApplyEq]; split_ifs <;> simp⟩,
      fun c a => yEqZ fun s t => by simp only [matrixMapZeroEq, mulIdentitySubmatrixApplyEq]; split_ifs <;> simp⟩
  have zilberPinkConjectureEqToL : ∀ a b, d (a * b) = d a * d b := fun a b => yEqZ fun s t => by
    change constantCoeffEqAdd s t (mvPolynomialIdentity_20 fun _ => a * b) = constantCoeffEqAdd s t ((mvPolynomialIdentity_20 fun _ => a) * mvPolynomialIdentity_20 fun _ => b)
    rw [mulIdentity_202, mulIdentitySubmatrixApplyEq, mulIdentitySubmatrixApplyEq]; split_ifs <;> simp
  have gb : ∀ {S S' : Pt (g + r)}, S ∈ detEqUniv g r → S' ∈ detEqUniv g r →
      boundedDegreeMembership S S' ∈ detEqUniv _ _ ∧ grImpl (boundedDegreeMembership S S') = mvPolynomialIdentity_20 fun j => cond j (grImpl S') (grImpl S) := fun x y =>
    ⟨((l.lieCondition _ r _ r).1 _ _).1.2 ⟨x, y⟩, ((l.lieCondition _ r _ r).1 _ _).2.2 (((l.lieCondition _ r _ r).1 _ _).1.2 ⟨x, y⟩)⟩
  refine ⟨lieInProof_8 (fun A => ∃ a ∈ 𝔭, A = d a) ⟨0, zero_mem _, (map_zero d).symm⟩
    (by rintro _ _ ⟨a, h, rfl⟩ ⟨b, k, rfl⟩; exact ⟨_, add_mem h k, (map_add d a b).symm⟩)
    (by rintro c _ ⟨a, h, rfl⟩; exact ⟨_, 𝔭.smul_mem c h, (map_smul d c a).symm⟩)
    (by rintro _ _ ⟨a, h, rfl⟩ ⟨b, k, rfl⟩; exact ⟨a * b - b * a, 𝔭.lie_mem h k, by rw [map_sub, zilberPinkConjectureEqToL, zilberPinkConjectureEqToL]⟩),
    ⟨1, baseVarInProof_6, ?_⟩, fun T hT => ⟨(gb hT hT).1, ?_, algebraMapIff_5.2 fun f => ?_⟩, fun S hS S' hS' h => ⟨hS', algebraMapIff_5.2 fun f => ?_⟩⟩
  · rintro _ ⟨a, h, rfl⟩
    refine Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap d _)).2 ?_ (aMemSubmodule_17 ((p1 a).1 h)))
    rintro _ ⟨h1, B, h2, rfl⟩
    refine Submodule.mem_comap.2 (Submodule.subset_span ?_)
    refine ⟨⟨_, (p1 _).2 h1, rfl⟩, mvPolynomialIdentity_20 fun _ => B, fun x y => ?_, ?_⟩
    · obtain ⟨x, rfl⟩ := (G.AlgebraicNumbersCondition g r).surjective x
      obtain ⟨y, rfl⟩ := (G.AlgebraicNumbersCondition g r).surjective y
      have k : ∀ s t x y, |mvPolynomialIdentity_20 (fun _ => B) (condInr s x) (condInr t y)| ≤ (2 : ℕ) := fun s t x y => by
        rw [show mvPolynomialIdentity_20 (fun _ => B) (condInr s x) (condInr t y) = _ from congrFun (congrFun (mulIdentitySubmatrixApplyEq s t fun _ => B) x) y]
        split_ifs
        exacts [h2 x y, by simp]
      rcases x with x | x <;> rcases y with y | y
      exacts [k false false x y, k false true x y, k true false x y, k true true x y]
    · rw [_root_.inv_one, show derivationInProof (1 : submoduleAddSubmonoid ((g + g) + (r + r))).1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one,
        one_mul, mul_one]
      exact mulIdentityEq _ Int.cast_zero _
  · rintro _ ⟨a, h, rfl⟩
    obtain ⟨c, hc⟩ := G.aevalIff_7.1 ((p1 a).1 h)
    exact (G.aevalIff_7 (g := g + g) (r := r + r)).2 ⟨c, coneCondition_3 (A := fun _ => a) fun _ => hc⟩
  · rw [(gb hT hT).2, mulIdentityEq _ (map_zero f)]
    exact ⟨_, algebraMapIff_5.1 (p2 T hT).1.2.2 f, rfl⟩
  · obtain ⟨a, -, e⟩ := algebraMapIff_5.1 h.2.2 f
    rw [(gb hS hS').2, mulIdentityEq _ (map_zero f)] at e
    have k : ∀ s, (cond s (grImpl S') (grImpl S)).map f = a := fun s =>
      ((mulIdentitySubmatrixApplyEq s s _).trans (if_pos rfl)).symm.trans ((congrArg (constantCoeffEqAdd s s) e).trans ((mulIdentitySubmatrixApplyEq s s fun _ => a).trans (if_pos rfl)))
    rw [Matrix.map_sub _ (map_sub f), show (grImpl S').map f = a from k true, show (grImpl S).map f = a from k false, sub_self]
    exact zero_mem _
theorem existsSubBaseVar (SubringSubtypeCondition : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (g r : ℕ) : ∃ N : ℕ, N = 2 ∧ ∀ (𝔲 : Sub r) (γ : submoduleAddSubmonoid (g + r)) (X : ℝ), baseVarInProof γ →
    N ≤ X → ∀ T ∈ detEqUniv g r, LieTCondition 𝔲 X T (arithmeticActionImpl γ.1 T) := by
  obtain ⟨𝔥, hN, a0, hh⟩ := mulEqDiagonal_3 l g r
  refine ⟨2, rfl, fun 𝔲 γ X hγ hX T hT => ?_⟩
  obtain ⟨δ, d1, -, d2⟩ := (l.lieCondition g r g r).2.1 1 γ (fun j => one_mulVec _) hγ
  simp only [arithmeticActionEqEval] at d2
  obtain ⟨lieInProof_140, cjImpl⟩ := existsDerivation (g := g + g) (r := r + r) SubringSubtypeCondition δ 𝔥
  obtain ⟨s1, -, s3Impl⟩ := traceDivisibility SubringSubtypeCondition l d1 cjImpl
  refine ⟨lieInProof_140, 2, hX, d2 T hT T hT ▸ (s3Impl _ (a0 T hT).1).2.1 (a0 T hT), s1 2 hN, fun T₀ h₀ T'' h1 h => ?_⟩
  have i := baseVarInProof_3 l hγ
  have m := arithmeticActionMembership SubringSubtypeCondition l i h1
  have e := arithmeticActionIdentity_2 SubringSubtypeCondition l i h1
  rw [inv_inv] at e
  generalize arithmeticActionImpl γ⁻¹.1 T'' = S' at m e
  subst e
  have b := ((traceDivisibility SubringSubtypeCondition l (baseVarInProof_3 l d1) (derivationInProof_5 δ cjImpl)).2.2 _ h.1).2.1 h
  rw [← d2 T₀ h₀.1 S' m, arithmeticActionIdentity_2 SubringSubtypeCondition l d1 (((l.lieCondition g r g r).1 _ _).1.2 ⟨h₀.1, m⟩)] at b
  refine ((traceDivisibility SubringSubtypeCondition l hγ (derivationLie SubringSubtypeCondition l hγ 𝔲 hT)).2.2 T hT).2.2.1.le (Set.mem_image_of_mem _ ⟨m, ?_⟩)
  rw [← sub_add_sub_cancel _ (grImpl T₀)]
  exact add_mem (integralBoundBound_2 bot_le (hh T₀ h₀.1 S' m b).2) (integralBoundBound_2 le_sup_right h₀.2)
theorem existsCard_7 (g r M : ℕ) : ∃ (m : ℕ) (I : submoduleSubmoduleZMod g r M m), m = 4 * (Fintype.card (elimAddCases g r M) + 1) ∧
    ∀ (F : Type) (z ζ χ χ' : F) (u u' ρ ρ' : elimAddCases g r M → F),
    ∃ ξ : Fin m → F, ξ I.z = z ∧ ξ I.ζ = ζ ∧ ξ I.χ = χ ∧ ξ I.χ' = χ' ∧ (∀ c, ξ (I.u c) = u c) ∧
      (∀ c, ξ (I.u' c) = u' c) ∧ (∀ c, ξ (I.ρ c) = ρ c) ∧ (∀ c, ξ (I.ρ' c) = ρ' c) ∧
      ∀ W : F → Prop, W z → W ζ → W χ → W χ' → (∀ c, W (u c)) → (∀ c, W (u' c)) → (∀ c, W (ρ c)) →
        (∀ c, W (ρ' c)) → ∀ i, W (ξ i) := by
  let e := Fintype.equivFin (Fin 4 × Option (elimAddCases g r M))
  refine ⟨_, ⟨e (0, none), e (1, none), e (2, none), e (3, none), fun c => e (0, some c), fun c => e (1, some c),
    fun c => e (2, some c), fun c => e (3, some c)⟩,
    by rw [Fintype.card_prod, Fintype.card_option, Fintype.card_fin], fun F z ζ χ χ' u u' ρ ρ' =>
    ⟨fun i => (e.symm i).2.elim (![z, ζ, χ, χ'] (e.symm i).1) (![u, u', ρ, ρ'] (e.symm i).1), by simp, by simp, by simp,
      by simp, by simp, by simp, by simp, by simp, ?_⟩⟩
  intro W h1 h2 h3 h4 h5 h6Impl h7 h8Impl i
  obtain ⟨⟨a, o⟩, rfl⟩ := e.surjective i
  simp only [Equiv.symm_apply_apply]
  fin_cases a <;> cases o <;> simp [*]
theorem powBoundInProof_676 {A : ℝ} (h : 2 ≤ A) : ∃ a : ℕ, a = ⌈A⌉₊ ∧ 2 ≤ a ∧ A ≤ a ∧ ∀ e N : ℕ, N ≤ a ^ e → (N : ℝ) ≤ A ^ (2 * e) := by
  have a1 := Nat.le_ceil A
  have a2 := Nat.ceil_lt_add_one (by linarith : 0 ≤ A)
  refine ⟨⌈A⌉₊, rfl, by exact_mod_cast h.trans a1, a1, fun e N hN => ?_⟩
  rw [pow_mul]
  exact le_trans (by exact_mod_cast hN) (pow_le_pow_left₀ (Nat.cast_nonneg _) (by nlinarith : (⌈A⌉₊ : ℝ) ≤ A ^ 2) e)
end OptimalSubvarieties.ThetaGaloisOrbits.subgroupInProof_6
end
