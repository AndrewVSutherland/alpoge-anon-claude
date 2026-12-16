import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SubIffIdeal
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.ComputablePredComputable
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SpecMap2
import P.EffectiveAbelianVarieties.ThetaCharacteristics.NormLeExp

namespace subgroupInProof_3

open AlgebraicNumberSetting ChartsAndUniformization ThetaCharacteristics.K Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → Type} [∀ i, Fintype (n i)]
  [∀ i, DecidableEq (n i)]

def continuousLinearMapProj (i : ι) : ZmultiplesCarrier (Σ i, n i) →ₗ[ℚ] ZmultiplesCarrier (n i) :=
  (LinearMap.funLeft ℚ ℚ (Sigma.mk i)).prodMap (LinearMap.funLeft ℚ ℚ (Sigma.mk i))

def linearIndependentIdentity (a : ∀ i, ZmultiplesCarrier (n i)) : ZmultiplesCarrier (Σ i, n i) := (fun x => (a x.1).1 x.2, fun x => (a x.1).2 x.2)

def subgroupInProof_116 {R : Type} (x : (Σ i, n i) → R) (i : ι) : n i → R := fun t => x ⟨i, t⟩

def subgroupInProof_98 {R : Type} (a : ((Σ i, n i) → R) × ((Σ i, n i) → R)) (i : ι) : (n i → R) × (n i → R) :=
  (subgroupInProof_116 a.1 i, subgroupInProof_116 a.2 i)

omit [DecidableEq ι] [∀ i, DecidableEq (n i)] in
theorem sumIdentity_707 {R : Type} [CommRing R] (x y : (Σ i, n i) → R) :
    x ⬝ᵥ y = ∑ i, subgroupInProof_116 x i ⬝ᵥ subgroupInProof_116 y i := Fintype.sum_sigma _

omit [∀ i, DecidableEq (n i)] in
theorem blockDiagonalIdentity_9 {R : Type} [CommRing R] (A : ∀ i, Matrix (n i) (n i) R) (x : (Σ i, n i) → R) (i) :
    subgroupInProof_116 (blockDiagonal' A *ᵥ x) i = A i *ᵥ subgroupInProof_116 x i := by
  funext t
  change blockDiagonal' A ⟨i, t⟩ ⬝ᵥ x = _
  rw [sumIdentity_707, Finset.sum_eq_single i (fun i' _ c => ?_) (by simp)]
  · exact congrArg (· ⬝ᵥ _) (funext fun s => blockDiagonal'_apply_eq _ _ _ _)
  · exact (congrArg (· ⬝ᵥ _) (funext fun s => blockDiagonal'_apply_ne _ _ _ c.symm)).trans
      (zero_dotProduct _)

section
variable {Ω : ∀ i, Matrix (n i) (n i) ℂ}

omit [∀ i, DecidableEq (n i)] in
theorem blockDiagonalIdentity_2 (a : V (Σ i, n i)) (i) :
    subgroupInProof_116 (mapsToIdentity (blockDiagonal' Ω) a) i = mapsToIdentity (Ω i) (subgroupInProof_98 a i) :=
  congrArg (· + ofRealIdentity (subgroupInProof_116 a.2 i)) (blockDiagonalIdentity_9 Ω (ofRealIdentity a.1) i)

omit [∀ i, DecidableEq (n i)] in
theorem blockDiagonalInProof (h : ∀ i, subringMvPolynomial (Ω i)) : subringMvPolynomial (blockDiagonal' Ω) := by
  have s : (blockDiagonal' Ω).IsSymm := by
    rw [IsSymm, blockDiagonal'_transpose]
    simp only [fun i => (h i).1.eq]
  refine ⟨s, .of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.2 (s.map _)) fun x hx => ?_⟩
  obtain ⟨⟨i, t⟩, hi⟩ := Function.ne_iff.1 hx
  rw [blockDiagonal'_map _ _ Complex.zero_im, star_trivial, sumIdentity_707]
  simp only [blockDiagonalIdentity_9]
  exact Finset.sum_pos' (fun i _ => (h i).2.posSemidef.dotProduct_mulVec_nonneg _)
    ⟨i, Finset.mem_univ _, (h i).2.dotProduct_mulVec_pos (Function.ne_iff.2 ⟨t, hi⟩)⟩

end

theorem sumEqProd_9 {k κ : Type} [Field k] {m : Type} [Fintype m] [DecidableEq m] {r : ℕ} {E : ℚ → k}
    {θ : ZmultiplesCarrier m → k} (h : EvenSubmoduleCardZmultiplesData r E θ) (s : Finset κ) (t : κ → ℚ) :
    E (∑ i ∈ s, t i) = ∏ i ∈ s, E (t i) := by
  have h0 : E 0 = 1 := by
    have := h.add 0 1
    rw [zero_add, h.one] at this
    linear_combination this
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, h.add, ih]

theorem submoduleIdentity_256 (a b : ZmultiplesCarrier (Σ i, n i)) (x : ∀ i, ZmultiplesCarrier (n i)) : (∀ i, continuousLinearMapProj i (linearIndependentIdentity x) = x i) ∧
    (linearIndependentIdentity fun i => continuousLinearMapProj i a) = a ∧ subIsSymm a b = ∑ i, subIsSymm (continuousLinearMapProj i a) (continuousLinearMapProj i b) ∧
      (a ∈ ChartsAndUniformization.submoduleInProof_19 _ ↔ ∀ i, continuousLinearMapProj i a ∈ ChartsAndUniformization.submoduleInProof_19 _) := by
  refine ⟨fun _ => rfl, rfl, ?_, ?_⟩
  · simp only [subIsSymm, sumIdentity_707, ← Finset.sum_sub_distrib]
    rfl
  · simp only [ChartsAndUniformization.submoduleInProof_19, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ, true_imp_iff,
      Sigma.forall, forall_and]
    rfl

theorem sumIdentity_40 (a b : ZmultiplesCarrier (Σ i, n i)) : subIsSymm a b = ∑ i, subIsSymm (continuousLinearMapProj i a) (continuousLinearMapProj i b) :=
  (submoduleIdentity_256 a b 0).2.2.1

theorem submoduleIff_18 {a : ZmultiplesCarrier (Σ i, n i)} : a ∈ ChartsAndUniformization.submoduleInProof_19 _ ↔ ∀ i, continuousLinearMapProj i a ∈ ChartsAndUniformization.submoduleInProof_19 _ :=
  (submoduleIdentity_256 a a 0).2.2.2

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] in
theorem aEqB_76 {a b : ZmultiplesCarrier (Σ i, n i)} (h : ∀ i, continuousLinearMapProj i a = continuousLinearMapProj i b) : a = b :=
  congrArg linearIndependentIdentity (funext h)

def toFunMapAdd_2 (U : ∀ i, ZmultiplesCarrier (n i) →ₗ[ℚ] ZmultiplesCarrier (n i)) : ZmultiplesCarrier (Σ i, n i) →ₗ[ℚ] ZmultiplesCarrier (Σ i, n i) where
  toFun a := linearIndependentIdentity fun i => U i (continuousLinearMapProj i a)
  map_add' a b := aEqB_76 fun i => by rw [map_add]; exact (U i ∘ₗ continuousLinearMapProj i).map_add a b
  map_smul' c a := aEqB_76 fun i => by rw [map_smul]; exact (U i ∘ₗ continuousLinearMapProj i).map_smul c a

noncomputable def addMonoidHomMk_10 {m : Type} [Fintype m] [DecidableEq m] (Ω : Matrix m m ℂ) :
    ZmultiplesCarrier m →+ m → ℂ :=
  AddMonoidHom.mk' (fun a => mapsToIdentity Ω (existsEncArr a)) fun a b => by
    rw [← addIdentity_23]
    congr 1
    ext <;> simp [existsEncArr]

end subgroupInProof_3
