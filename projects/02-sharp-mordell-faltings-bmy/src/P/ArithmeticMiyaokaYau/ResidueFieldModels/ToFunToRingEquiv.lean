import P.ArithmeticMiyaokaYau.ResidueFieldModels.TowerConstants

noncomputable section

namespace Arithmetic.Parshin.Scheme

open Module FunctionFieldCurves IntermediateField NumberField DynamicalSetting SmoothCurve KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

section isPushoutInProof_5

variable {F K₀ K : Type} [Field F] [Field K₀] [Field K] [Algebra F K₀]
  [Algebra F AlgebraicClosureCarrier] [Algebra K₀ K] [Algebra AlgebraicClosureCarrier K] [Algebra F K] [IsScalarTower F K₀ K]
  [IsScalarTower F AlgebraicClosureCarrier K]

lemma isGaloisInProof_4 [NumberField F] : IsGalois F AlgebraicClosureCarrier := by
  have : Algebra.IsAlgebraic F AlgebraicClosureCarrier := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  have : IsAlgClosure F AlgebraicClosureCarrier := ⟨inferInstance, this⟩
  exact {}

def isPushoutEquiv [Algebra.IsPushout F K₀ AlgebraicClosureCarrier K] (γ : AlgebraicClosureCarrier ≃ₐ[F] AlgebraicClosureCarrier) : K ≃ₐ[F] K :=
  ((Algebra.IsPushout.equiv F K₀ AlgebraicClosureCarrier K).symm.restrictScalars F).trans
    ((Algebra.TensorProduct.congr (AlgEquiv.refl (R := F) (A₁ := K₀)) γ).trans
      ((Algebra.IsPushout.equiv F K₀ AlgebraicClosureCarrier K).restrictScalars F))

lemma isPushoutEquiv_2 [Algebra.IsPushout F K₀ AlgebraicClosureCarrier K] (γ : AlgebraicClosureCarrier ≃ₐ[F] AlgebraicClosureCarrier)
    (t : K₀ ⊗[F] AlgebraicClosureCarrier) :
    isPushoutEquiv (K₀ := K₀) γ (Algebra.IsPushout.equiv F K₀ AlgebraicClosureCarrier K t) =
      Algebra.IsPushout.equiv F K₀ AlgebraicClosureCarrier K
        (Algebra.TensorProduct.congr (AlgEquiv.refl (R := F) (A₁ := K₀)) γ t) := by
  simp [isPushoutEquiv]

lemma algebraMapIsPushout [Algebra.IsPushout F K₀ AlgebraicClosureCarrier K] (γ : AlgebraicClosureCarrier ≃ₐ[F] AlgebraicClosureCarrier) (a : K₀)
    (c : AlgebraicClosureCarrier) :
    isPushoutEquiv (K₀ := K₀) γ (algebraMap K₀ K a * algebraMap AlgebraicClosureCarrier K c) =
      algebraMap K₀ K a * algebraMap AlgebraicClosureCarrier K (γ c) := by
  rw [← Algebra.IsPushout.equiv_tmul F K₀ AlgebraicClosureCarrier K a c, isPushoutEquiv_2,
    Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
    Algebra.IsPushout.equiv_tmul]
  rfl

lemma algebraMapMapOne [Algebra.IsPushout F K₀ AlgebraicClosureCarrier K] (γ : AlgebraicClosureCarrier ≃ₐ[F] AlgebraicClosureCarrier) (c : AlgebraicClosureCarrier) :
    isPushoutEquiv (K₀ := K₀) γ (algebraMap AlgebraicClosureCarrier K c) = algebraMap AlgebraicClosureCarrier K (γ c) := by
  have h := algebraMapIsPushout (K₀ := K₀) (K := K) γ 1 c
  simpa only [map_one, one_mul] using h

lemma algebraMapMapOne_2 [Algebra.IsPushout F K₀ AlgebraicClosureCarrier K] (γ : AlgebraicClosureCarrier ≃ₐ[F] AlgebraicClosureCarrier) (a : K₀) :
    isPushoutEquiv (K₀ := K₀) γ (algebraMap K₀ K a) = algebraMap K₀ K a := by
  have h := algebraMapIsPushout (K₀ := K₀) (K := K) γ a 1
  simpa only [map_one, mul_one] using h

lemma isPushoutAlgHomExtEq [Algebra.IsPushout F K₀ AlgebraicClosureCarrier K] (f g : K →ₐ[F] K)
    (h₁ : ∀ c, f (algebraMap AlgebraicClosureCarrier K c) = g (algebraMap AlgebraicClosureCarrier K c))
    (h₂ : ∀ a, f (algebraMap K₀ K a) = g (algebraMap K₀ K a)) (x : K) : f x = g x := by
  have : f = g := Algebra.IsPushout.algHom_ext (R := F) (S := K₀) (R' := AlgebraicClosureCarrier)
    (S' := K) (h₁ := AlgHom.ext h₁) (h₂ := AlgHom.ext h₂)
  rw [this]

def toFunToRingEquiv [Algebra.IsPushout F K₀ AlgebraicClosureCarrier K] : (AlgebraicClosureCarrier ≃ₐ[F] AlgebraicClosureCarrier) →* (K ≃+* K) where
  toFun γ := (isPushoutEquiv (K₀ := K₀) γ).toRingEquiv
  map_one' := by
    ext x
    change isPushoutEquiv (K₀ := K₀) 1 x = x
    exact isPushoutAlgHomExtEq (K₀ := K₀) (isPushoutEquiv (K₀ := K₀) 1).toAlgHom (AlgHom.id F K)
      (fun c => by rw [AlgEquiv.toAlgHom_apply, algebraMapMapOne]; rfl)
      (fun a => by rw [AlgEquiv.toAlgHom_apply, algebraMapMapOne_2]; rfl) x
  map_mul' γ δ := by
    ext x
    change isPushoutEquiv (K₀ := K₀) (γ * δ) x =
      isPushoutEquiv (K₀ := K₀) γ (isPushoutEquiv (K₀ := K₀) δ x)
    exact isPushoutAlgHomExtEq (K₀ := K₀) (isPushoutEquiv (K₀ := K₀) (γ * δ)).toAlgHom
      ((isPushoutEquiv (K₀ := K₀) γ).toAlgHom.comp (isPushoutEquiv (K₀ := K₀) δ).toAlgHom)
      (fun c => by
        rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.toAlgHom_apply,
          AlgEquiv.toAlgHom_apply, algebraMapMapOne, algebraMapMapOne, algebraMapMapOne]
        rfl)
      (fun a => by
        rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.toAlgHom_apply,
          AlgEquiv.toAlgHom_apply, algebraMapMapOne_2, algebraMapMapOne_2, algebraMapMapOne_2]) x

end isPushoutInProof_5

theorem closedCondition_3 : ClosedCondition_13 := by
  intro schemeInProof F K₀ _ _ _ _ logHeightInProof_9 K _ _ _ _ _ _ _ _ X d hadj hx hD
  have schemeInProof_20 : IsGalois F AlgebraicClosureCarrier := isGaloisInProof_4
  have halg : Algebra.IsAlgebraic F AlgebraicClosureCarrier := inferInstance
  have hpo : Algebra.IsPushout F K₀ AlgebraicClosureCarrier K := (schemeInProof.fieldInProof F K₀ AlgebraicClosureCarrier K logHeightInProof_9 halg hadj).1
  have hbc : IsBaseChange AlgebraicClosureCarrier (IsScalarTower.toAlgHom F K₀ K).toLinearMap := hpo.symm.out
  refine ⟨⟨toFunToRingEquiv (K₀ := K₀), fun γ c => algebraMapMapOne γ c,
    fun γ a => algebraMapMapOne_2 γ a⟩, ?_, ?_⟩
  · intro φ hφ
    let b := Module.Basis.ofVectorSpace F K₀
    let B := hbc.basis b
    have hB : ∀ i, B i = algebraMap K₀ K (b i) := fun i => by
      simp [B, IsBaseChange.basis_apply]
    have hfix : ∀ (γ : AlgebraicClosureCarrier ≃ₐ[F] AlgebraicClosureCarrier) i, γ (B.repr φ i) = B.repr φ i := by
      intro γ i
      have h1 : isPushoutEquiv (K₀ := K₀) γ φ = φ :=
        hφ (toFunToRingEquiv (K₀ := K₀) γ) (fun a => algebraMapMapOne_2 γ a)
      set c := B.repr φ with hc
      have hsum : φ = Finsupp.linearCombination AlgebraicClosureCarrier B c := (B.linearCombination_repr φ).symm
      have h2 : isPushoutEquiv (K₀ := K₀) γ φ =
          Finsupp.linearCombination AlgebraicClosureCarrier B (c.mapRange γ (map_zero γ)) := by
        conv_lhs => rw [hsum]
        rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
          Finsupp.sum_mapRange_index (by simp), Finsupp.sum, Finsupp.sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hB, Algebra.smul_def, Algebra.smul_def, mul_comm, mul_comm (algebraMap AlgebraicClosureCarrier K _)]
        exact algebraMapIsPushout γ (b j) (c j)
      have h3 := congrArg (fun y => B.repr y i) (h2.symm.trans h1)
      simpa [Module.Basis.repr_linearCombination] using h3
    have hmem : φ ∈ (IsScalarTower.toAlgHom F K₀ K).range := by
      rw [← B.linearCombination_repr φ, Finsupp.linearCombination_apply]
      refine Subalgebra.sum_mem _ fun i _ => ?_
      obtain ⟨f, hf⟩ :=
        (InfiniteGalois.mem_range_algebraMap_iff_fixed (B.repr φ i)).2 (fun γ => hfix γ i)
      have hbiImpl : B i ∈ (IsScalarTower.toAlgHom F K₀ K).range := by
        rw [hB]; exact AlgHom.mem_range_self (IsScalarTower.toAlgHom F K₀ K) (b i)
      beta_reduce
      rw [← hf, algebraMap_smul]
      exact Subalgebra.smul_mem _ hbiImpl f
    obtain ⟨y, hy⟩ := hmem
    exact ⟨y, by simpa using hy⟩
  · intro N e he
    have hs : LinearIndepOn F id (Set.range e) := he.linearIndepOn_id
    let b := Module.Basis.extend hs
    let B := hbc.basis b
    let g : Fin N → hs.extend (Set.subset_univ _) :=
      fun i => ⟨e i, hs.subset_extend _ ⟨i, rfl⟩⟩
    have hg : Function.Injective g := fun i j h => he.injective (congrArg Subtype.val h)
    have := B.linearIndependent.comp g hg
    convert this using 1
    funext i
    simp [B, g, IsBaseChange.basis_apply, b, Module.Basis.coe_extend]

end Arithmetic.Parshin.Scheme
