module
public import P.FaltingsHeightBounds.GaussValuationExtensions.ArithmeticAbelianHeightsCondition
public import P.FaltingsHeightBounds.GaussValuationResidues.DifferentiableCountable

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Dual
open Filter

namespace ArithmeticAbelianHeightsCondition_51

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}

theorem zModEqA_7 (hM : 0 < M) (a : GenElimCondition g M) :
    ∃ n : Fin g ⊕ Fin g → ℤ, (fun j => (n j : ZMod (M ^ 2))) = a := by
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero _ hM.ne'⟩
  exact ⟨fun j => (a j).val, funext fun j => by simp⟩

theorem addIdentity_1171 (n n' : Fin g ⊕ Fin g → ℤ) :
    mapsToIdentity τ (fun j => ((n + n') j : ℚ) / M) =
      mapsToIdentity τ (fun j => (n j : ℚ) / M) + mapsToIdentity τ (fun j => (n' j : ℚ) / M) := by
  rw [mapsToIdentity, mapsToIdentity, mapsToIdentity, ← Matrix.mulVec_add]
  congr 1
  ext j
  simp [add_div]

variable [Algebra AlgebraicClosureCarrier ℂ]

theorem toFunMapAdd_12 (h : MatrixEvenCondition) (hM : 0 < M) (he : Even M) (hτ : SiegelAlgebraMapCondition τ) {σ : ℂ ≃ₐ[AlgebraicClosureCarrier] ℂ}
    {z w z' w' : Fin g → ℂ} (a : MatrixAlgCondition τ M σ z w) (b : MatrixAlgCondition τ M σ z' w') :
    MatrixAlgCondition τ M σ (z + z') (w + w') := by
  obtain ⟨T, hT⟩ : ∃ T : (Fin 2 → Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ), ∀ y, T y = y 0 + y 1 :=
    ⟨{ toFun := fun y => y 0 + y 1
       map_add' := fun y y' => by simp only [Pi.add_apply]; abel
       map_smul' := fun c y => by simp [smul_add] }, fun _ => rfl⟩
  have key := h g M hM τ he hτ g M τ (Fin 2) T hM he hτ (fun y hy => by
    obtain ⟨n, hn⟩ := hy 0
    obtain ⟨n', hn'⟩ := hy 1
    refine ⟨n + n', ?_⟩
    rw [hT, hn, hn', mapsToIdentity, mapsToIdentity, mapsToIdentity, ← Matrix.mulVec_add]
    congr 1
    ext j
    simp [mul_add]) σ ![z, z'] ![w, w'] (Fin.forall_fin_two.2 ⟨a, b⟩)
  rwa [hT, hT, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_one] at key

def restrictImpl {E : Type} [Field E] [Algebra AlgebraicClosureCarrier E] (f : E →ₐ[AlgebraicClosureCarrier] ℂ) (Φ : IntermediateField AlgebraicClosureCarrier ℂ)
    (hf : ∀ y, f y ∈ Φ) : E →ₐ[AlgebraicClosureCarrier] Φ where
  toFun y := ⟨f y, hf y⟩
  map_one' := Subtype.ext (map_one f)
  map_mul' a b := Subtype.ext (map_mul f a b)
  map_zero' := Subtype.ext (map_zero f)
  map_add' a b := Subtype.ext (map_add f a b)
  commutes' c := Subtype.ext (f.commutes c)

end ArithmeticAbelianHeightsCondition_51

open ArithmeticAbelianHeightsCondition_51 in
theorem genTendsto_2 : FilterConditionCondition_17 := by
  intro hG _ hL hN hV _ g M hM τ he hτ E _ _ x hx Θ hΘ
  obtain ⟨_, gen⟩ := hN g M hM τ he hτ E x hx
  have V := hV g M hM τ he hτ E x hx
  have hs : Tendsto (fun z : Fin 2 → Fin g → ℂ => fun _ : Unit => z 0 + z 1) (residual _) (residual _) := by
    refine tendsto_residual_of_isOpenMap
      (continuous_pi fun _ => (continuous_apply 0).add (continuous_apply 1))
      (IsOpenMap.of_sections fun z => ⟨fun w => ![z 0, w () - z 0], ?_, ?_, fun w => ?_⟩)
    · refine Continuous.continuousAt (continuous_pi fun i => ?_)
      fin_cases i
      · exact continuous_const
      · exact (continuous_apply ()).sub continuous_const
    · funext i
      fin_cases i <;> simp
    · funext u
      cases u
      simp
  obtain ⟨z, ⟨ev, logHeightLeFinrank, hind⟩, hResidual, hResidual_2, -⟩ :=
    (dense_of_mem_residual ((gen (Fin 2)).and (hs.eventually (gen Unit)))).nonempty
  replace hResidual_2 : ExpCondition_5 τ x (z 0 + z 1) (hResidual ()) := hResidual_2 ()
  set S : Set ℂ := Set.range (ev 0 ∘ x) ∪ Set.range (ev 1 ∘ x)
  set Φ : IntermediateField AlgebraicClosureCarrier ℂ := IntermediateField.adjoin AlgebraicClosureCarrier S
  have hmem : ∀ j y, ev j y ∈ Φ := by
    intro j y
    have hy : y ∈ IntermediateField.adjoin AlgebraicClosureCarrier (Set.range x) := hx.1 ▸ IntermediateField.mem_top
    have h1 := (IntermediateField.mem_map (IntermediateField.adjoin AlgebraicClosureCarrier (Set.range x)) (f := ev j)).2 ⟨y, hy, rfl⟩
    rw [IntermediateField.adjoin_map] at h1
    refine IntermediateField.adjoin.mono _ _ _ ?_ h1
    rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    fin_cases j
    · exact Or.inl ⟨c, rfl⟩
    · exact Or.inr ⟨c, rfl⟩
  have hTop : IntermediateField.adjoin AlgebraicClosureCarrier (((↑) : Φ → ℂ) ⁻¹' S) = ⊤ := by
    apply IntermediateField.lift_injective Φ
    have himgImpl : ((↑) : Φ → ℂ) '' (((↑) : Φ → ℂ) ⁻¹' S) = S := by
      ext c
      constructor
      · rintro ⟨φ, hφ, rfl⟩
        exact hφ
      · intro hc
        exact ⟨⟨c, IntermediateField.subset_adjoin _ _ hc⟩, hc, rfl⟩
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, himgImpl]
  haveI : Countable Φ := by
    have hfin : (((↑) : Φ → ℂ) ⁻¹' S).Finite :=
      Set.Finite.preimage Subtype.val_injective.injOn ((Set.finite_range _).union (Set.finite_range _))
    haveI := hfin.to_subtype
    exact FilterCondition.countableInProof_5 (fun s : (((↑) : Φ → ℂ) ⁻¹' S) => (s : Φ))
      (by rw [Subtype.range_coe]; exact hTop)
  have hμ : ∀ y, hResidual () y ∈ Φ := by
    intro y
    obtain ⟨φ, hφ⟩ := (hG Φ Φ.val).1 (hResidual () y) fun σ hWittVector_2 => by
      have fix : ∀ j : Fin 2, MatrixAlgCondition τ M σ (z j) (z j) := fun j => ((V _ _ (logHeightLeFinrank j)).2.1 σ _).2 (by
        convert logHeightLeFinrank j using 1
        ext y'
        exact hWittVector_2 ⟨_, hmem j y'⟩)
      exact ((V _ _ hResidual_2).2.2.2 _).1 ⟨y, rfl⟩ σ (toFunMapAdd_12 hL hM he hτ (fix 0) (fix 1))
    rw [← hφ]
    exact φ.2
  obtain ⟨i, hi⟩ : ∃ i : Fin 2 → E →ₐ[AlgebraicClosureCarrier] Φ, ∀ j y, (i j y : ℂ) = ev j y :=
    ⟨fun j => restrictImpl (ev j) Φ (hmem j), fun _ _ => rfl⟩
  obtain ⟨μ, hValuePos_29⟩ : ∃ μ : E →ₐ[AlgebraicClosureCarrier] Φ, ∀ y, (μ y : ℂ) = hResidual () y := ⟨restrictImpl _ Φ hμ, fun _ => rfl⟩
  refine ⟨Φ, inferInstance, inferInstance, i 0, i 1, μ, ?_⟩
  unfold AddSubgroupAddGtFaithfulRelIndexData.MeasureMassUnivIntegrableData IsCompositumAlgebraMapCondition_2 IsCompositum
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [AlgHom.comp_algebraMap, AlgHom.comp_algebraMap]
  · intro n y hy
    have hA : (algebraMap AlgebraicClosureCarrier E).toAlgebra = ‹Algebra AlgebraicClosureCarrier E› := Algebra.algebra_ext _ _ fun _ => rfl
    rw [hA] at hy
    have hI := hind 0 n y hy
    letI : Algebra E Φ := (↑(i 1) : E →+* Φ).toAlgebra
    rw [Fintype.linearIndependent_iff] at hI ⊢
    intro c hc k
    have hA1 : ∀ k, ev 1 (c k) ∈
        IntermediateField.adjoin AlgebraicClosureCarrier (⋃ (j' : Fin 2) (_ : j' ≠ 0), Set.range (ev j')) := fun k =>
      IntermediateField.subset_adjoin _ _ (Set.mem_iUnion₂.2 ⟨1, by decide, c k, rfl⟩)
    have hc' : ∑ k, i 1 (c k) * i 0 (y k) = 0 := hc
    have hcImpl := congrArg (fun φ : Φ => (φ : ℂ)) hc'
    simp only [IntermediateField.coe_sum, IntermediateField.coe_mul, hi, IntermediateField.coe_zero] at hcImpl
    have h0 := hI (fun k => ⟨ev 1 (c k), hA1 k⟩) hcImpl k
    have h1 : ev 1 (c k) = ev 1 0 := by
      rw [map_zero]
      exact congrArg Subtype.val h0
    exact (ev 1).injective h1
  · rw [eq_top_iff]
    intro φ _
    have hφ : φ ∈ (IntermediateField.adjoin AlgebraicClosureCarrier (((↑) : Φ → ℂ) ⁻¹' S)).toSubfield := by
      rw [hTop]
      trivial
    rw [IntermediateField.adjoin_toSubfield] at hφ
    refine Subfield.closure_mono ?_ hφ
    rintro w (⟨c, rfl⟩ | hw)
    · exact Or.inr ⟨algebraMap AlgebraicClosureCarrier E c, (i 0).commutes c⟩
    · rcases hw with ⟨c, hc⟩ | ⟨c, hc⟩
      · exact Or.inr ⟨x c, Subtype.ext ((hi 0 _).trans hc)⟩
      · exact Or.inl ⟨x c, Subtype.ext ((hi 1 _).trans hc)⟩
  · intro σ' a b h₁ h₂ y
    obtain ⟨σ, hσ⟩ := (hG Φ Φ.val).2 (Φ.val.comp σ'.toAlgHom)
    have hσ' : ∀ φ : Φ, σ (φ : ℂ) = (σ' φ : ℂ) := fun φ => hσ φ
    obtain ⟨sumLeMul, rfl⟩ := zModEqA_7 hM a
    obtain ⟨nb, rfl⟩ := zModEqA_7 hM b
    have mv : ∀ (j : Fin 2) (n : Fin g ⊕ Fin g → ℤ),
        (∀ y, σ' (i j y) = i j (Θ.t (fun k => (n k : ZMod (M ^ 2))) y)) →
          MatrixAlgCondition τ M σ (z j) (z j + mapsToIdentity τ fun k => n k / M) := by
      intro j n hj
      refine ((V _ _ (logHeightLeFinrank j)).2.1 σ _).2 ?_
      convert hΘ.value n (z j) (ev j) (logHeightLeFinrank j) using 1
      ext y'
      simp only [AlgHom.comp_apply, AlgEquiv.coe_algHom]
      rw [← hi, hσ', hj, hi]
    have hm := toFunMapAdd_12 hL hM he hτ (mv 0 sumLeMul h₁) (mv 1 nb h₂)
    have hvImpl := ((V _ _ hResidual_2).2.1 σ _).1 hm
    have hv' := hΘ.value (sumLeMul + nb) _ _ hResidual_2
    rw [addIdentity_1171, show z 0 + z 1 + (mapsToIdentity τ (fun j => (sumLeMul j : ℚ) / M) + mapsToIdentity τ (fun j => (nb j : ℚ) / M)) =
      z 0 + mapsToIdentity τ (fun j => (sumLeMul j : ℚ) / M) + (z 1 + mapsToIdentity τ (fun j => (nb j : ℚ) / M)) by abel] at hv'
    have heq := (V _ _ hv').1 _ hvImpl
    have hab : ((fun j => (sumLeMul j : ZMod (M ^ 2))) + fun j => (nb j : ZMod (M ^ 2))) =
        fun j => ((sumLeMul + nb) j : ZMod (M ^ 2)) := by
      funext j
      simp
    apply Subtype.ext
    rw [← hσ', hValuePos_29, hValuePos_29, hab]
    exact congrArg (fun f : E →ₐ[AlgebraicClosureCarrier] ℂ => f y) heq

end Arithmetic.AbelianHeights.Dual
