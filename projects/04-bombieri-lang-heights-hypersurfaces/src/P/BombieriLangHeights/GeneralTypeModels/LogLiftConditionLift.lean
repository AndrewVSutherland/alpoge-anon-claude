import P.BombieriLangHeights.GeneralTypeModels.LogLiftCondition
import P.BombieriLangHeights.GeneralTypeModels.WIdentity
import P.BombieriLangHeights.GeneralTypeModels.MvPolynomial
import P.BombieriLangHeights.HeightTransferSites.FinsumNonnegBasis

noncomputable section

namespace Arithmetic.ProjectiveHeights

open MvPolynomial NumberField Module V.SchemeSetting V.EffectiveForm HeightTransfer Hyperbolic Brody

namespace LogLiftCondition

variable {M : ℕ} (b : Fin (M + 1))

def evalEqUniv : Option (Fin (M + 1)) → Fin (M + 2) :=
  fun o => o.elim (Fin.last (M + 1)) fun i => (Equiv.swap 0 b i).castSucc

def lift {R : Type} [Field R] (y : Fin (M + 1) → R) (θ : R) : Fin (M + 2) → R :=
  Fin.snoc (α := fun _ => R) (fun j => y (Equiv.swap 0 b j) / y b) θ

variable {b}

theorem liftIdentity_38 {R : Type} [Field R] (y : Fin (M + 1) → R) (θ : R) : lift b y θ (Fin.last (M + 1)) = θ := by
  simp [lift]

theorem liftEqElim {R : Type} [Field R] (y : Fin (M + 1) → R) (θ : R) :
    lift b y θ ∘ evalEqUniv b = fun o => o.elim θ ((y b)⁻¹ • y) := by
  funext o
  cases o <;> simp [lift, evalEqUniv, div_eq_inv_mul]

theorem valuationEqZero {R : Type} [Field R] {y : Fin (M + 1) → R} (θ : R) (hb : y b ≠ 0) : lift b y θ 0 = 1 := by
  change lift b y θ (Fin.castSucc 0) = 1
  simp [lift, hb]

theorem heightBound_29 {F : Type} [Field F] [NumberField F] {y : Fin (M + 1) → F} (θ : F)
    (hb : y b ≠ 0) : Height.logHeight y ≤ Height.logHeight (lift b y θ) := by
  rw [← Height.logHeight_smul_eq_logHeight y (inv_ne_zero hb)]
  have : (y b)⁻¹ • y = lift b y θ ∘ fun i => (Equiv.swap 0 b i).castSucc :=
    funext fun i => by simp [lift, div_eq_inv_mul]
  rw [this]
  exact Height.logHeight_comp_le _ _

theorem aevalEqEval_3 {σ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (f : σ → A)
    (P : MvPolynomial σ ℤ) : φ (aeval f P) = aeval (fun i => φ (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

end LogLiftCondition

theorem cNeAlgebraMap {σ : Type} (Q : MvPolynomial σ ℚ) :
    ∃ (P : MvPolynomial σ ℤ) (c : ℤ), c ≠ 0 ∧ map (algebraMap ℤ ℚ) P = Q * C (algebraMap ℤ ℚ c) := by
  let _ := MvPolynomial.algebraMvPolynomial (σ := σ) (R := ℤ) (S := ℚ)
  obtain ⟨⟨P, s⟩, hP⟩ := IsLocalization.surj (Submonoid.map (C (σ := σ)) (nonZeroDivisors ℤ)) Q
  obtain ⟨c, hc, hcs⟩ := Submonoid.mem_map.mp s.2
  refine ⟨P, c, mem_nonZeroDivisors_iff_ne_zero.mp hc, ?_⟩
  rw [MvPolynomial.algebraMap_def] at hP
  rw [← hP, ← hcs, map_C]

theorem aevalEqF {M : ℕ} {α : ℂ} (hα : IsIntegral ℚ α)
    (f : MvPolynomial (Fin (M + 1)) (IntermediateField.adjoin ℚ {α})) :
    ∃ Q : MvPolynomial (Option (Fin (M + 1))) ℚ,
      aeval (fun o : Option (Fin (M + 1)) => o.elim (C (IntermediateField.AdjoinSimple.gen ℚ α)) X) Q = f := by
  let Φ : MvPolynomial (Option (Fin (M + 1))) ℚ →ₐ[ℚ] MvPolynomial (Fin (M + 1)) (IntermediateField.adjoin ℚ {α}) :=
    aeval fun o => o.elim (C (IntermediateField.AdjoinSimple.gen ℚ α)) X
  suffices f ∈ Φ.range from (AlgHom.mem_range Φ).mp this
  induction f using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨p, -, hp⟩ := (IntermediateField.adjoin.powerBasis hα).exists_eq_aeval c
    rw [IntermediateField.adjoin.powerBasis_gen] at hp
    refine ⟨Polynomial.aeval (X none) p, ?_⟩
    have hX : Φ (X none) = algebraMap _ _ (IntermediateField.AdjoinSimple.gen ℚ α) := by simp [Φ, algebraMap_eq]
    show Φ (Polynomial.aeval (X none) p) = C c
    rw [← Polynomial.aeval_algHom_apply Φ, hX, Polynomial.aeval_algebraMap_apply, algebraMap_eq, hp]
  | add p q hp hq => exact Subalgebra.add_mem _ hp hq
  | mul_X p i hp => exact Subalgebra.mul_mem _ hp ⟨X (some i), by simp [Φ]⟩

open LogLiftCondition in
theorem aevalEqSearchHeights (logHeightInProof_12 : SearchHeights.NumberFieldCharZeroCondition_6) {G : ℕ → ℕ} (hPW : FamGenCondition G) {g M : ℕ}
    {E : Set (MvPolynomial (Option (Fin (M + 1))) ℤ)} (hMg : M ≤ g) (hE : ∀ P ∈ E, ∃ a, IsForm g a P)
    {F : Type} [Field F] [NumberField F] (σ : F →+* ℂ) {θ : F} (hθ : Exceptional g ![θ])
    {y : Fin (M + 1) → F} (hy : y ∈ zerosAt θ E) :
    Height.logHeight y ≤ G (g + finrank ℚ F + 1) * (1 + Real.log |(discr F : ℝ)|) ∨
      ∃ (k : IntermediateField ℚ ℂ) (_ : NumberField k) (η : Fin (M + 1) → ℂ) (b : Fin (M + 1)),
        σ θ ∈ k ∧ η b = 1 ∧ η ∈ zerosAt (σ θ) E ∧
        (∀ a (f : MvPolynomial (Fin (M + 1)) k), f.IsHomogeneous a → aeval η f = 0 → aeval (σ ∘ y) f = 0) ∧
        ¬ SearchHeights.CharZeroIntermediateFieldCondition (IntermediateField.adjoin k (Set.range η)) := by
  obtain ⟨hy0, isAlgebraicInProof_148⟩ := hy
  obtain ⟨b, hb⟩ : ∃ b, y b ≠ 0 := Function.ne_iff.mp hy0
  rcases hPW (g + 1) (M + 1) (by omega) F (lift b y θ) (valuationEqZero θ hb) with hle | ⟨V, -, -, hspImpl, hclImpl, hgen⟩
  · left
    refine ((heightBound_29 θ hb).trans hle).trans_eq ?_
    rw [Nat.add_right_comm]
  right
  have hAevalIdentity_16 : ∀ P ∈ E, aeval V.x (rename (evalEqUniv b) P) = 0 := by
    intro P hP
    obtain ⟨a, ha⟩ := hE P hP
    refine hclImpl _ (boundedDegree (Nat.le_succ g) (boundedDegreeRename ha.2 _)) ?_
    rw [aeval_rename, liftEqElim]
    change value θ ((y b)⁻¹ • y) P = 0
    rw [valueIdentity_3 ha.1, isAlgebraicInProof_148 P hP, mul_zero]
  obtain ⟨H, hH0, boundedDegree_138, hUniqueAlgEquiv_4⟩ := hθ
  have hHt : aeval (fun _ : Fin 1 => V.x (Fin.last (M + 1))) H = 0 := by
    have h1 := hclImpl (rename (fun _ => Fin.last (M + 1)) H) (boundedDegree (Nat.le_succ g) (boundedDegreeRename boundedDegree_138 _)) (by
      rw [aeval_rename]
      refine (congrArg (fun f => aeval f H) (funext fun i => ?_)).trans hUniqueAlgEquiv_4
      fin_cases i
      simp [liftIdentity_38])
    rwa [aeval_rename] at h1
  have hIsAlgebraicEqBy_3 : IsAlgebraic ℤ (V.x (Fin.last (M + 1))) := by
    by_contra h
    have hind : AlgebraicIndependent ℤ fun _ : Fin 1 => V.x (Fin.last (M + 1)) :=
      algebraicIndependent_unique_type_iff.mpr h
    exact hH0 (algebraicIndependent_iff_injective_aeval.mp hind (hHt.trans (map_zero _).symm))
  have hIsIntegralIdentity_17 : IsIntegral ℚ (V.x (Fin.last (M + 1))) :=
    isAlgebraic_iff_isIntegral.mp (hIsAlgebraicEqBy_3.extendScalars (algebraMap ℤ ℚ).injective_int)
  obtain ⟨c, hc, hcqImpl⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ)
    (minpoly ℚ (V.x (Fin.last (M + 1))))
  have hqt := IsLocalization.integerNormalization_aeval_eq_zero (nonZeroDivisors ℤ)
    (minpoly ℚ (V.x (Fin.last (M + 1)))) (minpoly.aeval ℚ (V.x (Fin.last (M + 1))))
  have hPolynomialAeval : Polynomial.aeval θ (IsLocalization.integerNormalization (nonZeroDivisors ℤ)
      (minpoly ℚ (V.x (Fin.last (M + 1))))) = 0 := by
    have h1 := hspImpl (Polynomial.aeval (X (Fin.last (M + 1)) : MvPolynomial (Fin (M + 2)) ℤ)
      (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ (V.x (Fin.last (M + 1))))))
      (by rw [← Polynomial.aeval_algHom_apply, aeval_X]; exact hqt)
    rwa [← Polynomial.aeval_algHom_apply, aeval_X, liftIdentity_38] at h1
  have hw : Polynomial.aeval (σ θ) (minpoly ℚ (V.x (Fin.last (M + 1)))) = 0 := by
    have h2 := Polynomial.aeval_algHom_apply σ.toIntAlgHom θ
      (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ (V.x (Fin.last (M + 1)))))
    rw [hPolynomialAeval, map_zero] at h2
    change Polynomial.aeval (σ θ) _ = 0 at h2
    rw [← Polynomial.aeval_map_algebraMap ℚ, hcqImpl, map_zsmul] at h2
    exact (smul_eq_zero.mp h2).resolve_left (mem_nonZeroDivisors_iff_ne_zero.mp hc)
  obtain ⟨φ, hφ⟩ := wIdentity_29 V.basis hIsIntegralIdentity_17 hw
  let η : Fin (M + 1) → ℂ := fun i => φ (V.x (evalEqUniv b (some i)))
  have polynomialCondition_13 : η b = 1 := by simp [η, evalEqUniv, V.one]
  have hSubalgebraOpensEqMvPolynomial : ∀ P, φ (aeval V.x (rename (evalEqUniv b) P)) = value (σ θ) η P := by
    intro P
    rw [aeval_rename, aevalEqEval_3, value]
    refine congrArg (fun f => aeval f P) (funext fun o => ?_)
    cases o
    · exact hφ
    · rfl
  have hint : IsIntegral ℚ (σ θ) := (Algebra.IsIntegral.isIntegral θ).map σ.toRatAlgHom
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {σ θ}) := IntermediateField.adjoin.finiteDimensional hint
  have : NumberField (IntermediateField.adjoin ℚ {σ θ}) := ⟨⟩
  refine ⟨IntermediateField.adjoin ℚ {σ θ}, inferInstance, η, b, IntermediateField.mem_adjoin_simple_self ℚ (σ θ),
    polynomialCondition_13, ⟨fun h0 => one_ne_zero (polynomialCondition_13.symm.trans (congrFun h0 b)), fun P hP => ?_⟩, ?_, ?_⟩
  · rw [← hSubalgebraOpensEqMvPolynomial, hAevalIdentity_16 P hP, map_zero]
  ·
    intro a f hf hSmoothTransition
    obtain ⟨Qq, hQq⟩ := aevalEqF hint f
    obtain ⟨Q, c, hc, hQ⟩ := cNeAlgebraMap Qq
    have hvalImpl : ∀ x : Fin (M + 1) → ℂ, value (σ θ) x Q = aeval x f * c := by
      intro x
      rw [show value (σ θ) x Q = value (algebraMap _ ℂ (IntermediateField.AdjoinSimple.gen ℚ (σ θ))) x Q from rfl,
        ← aevalEqValue (IntermediateField.AdjoinSimple.gen ℚ (σ θ)) Q x, mvPolynomialInProof_295,
        ← MvPolynomial.aeval_map_algebraMap ℚ
          (fun o : Option (Fin (M + 1)) => o.elim (C (IntermediateField.AdjoinSimple.gen ℚ (σ θ))) X) Q,
        hQ, map_mul, hQq, map_mul]
      simp
    have h1 : aeval V.x (rename (evalEqUniv b) Q) = 0 := by
      rw [← map_eq_zero φ, hSubalgebraOpensEqMvPolynomial, hvalImpl, hSmoothTransition, zero_mul]
    have h2 := hspImpl _ h1
    rw [aeval_rename, liftEqElim] at h2
    have h3 := congrArg σ h2
    rw [aevalEqEval_3, map_zero] at h3
    have h4 : value (σ θ) (σ (y b)⁻¹ • (σ ∘ y)) Q = 0 := by
      rw [value]
      refine (congrArg (fun f => aeval f Q) (funext fun o => ?_)).trans h3
      cases o <;> simp
    have e : σ (y b)⁻¹ • (⇑σ ∘ y) = fun i => σ (y b)⁻¹ ^ (1 : Fin (M + 1) → ℕ) i * (σ ∘ y) i :=
      funext fun i => by simp
    rw [hvalImpl, e, aevalIdentity_176 hf] at h4
    rcases mul_eq_zero.mp h4 with h | h
    · exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ ((map_ne_zero σ).mpr (inv_ne_zero hb)))
    · exact absurd h (Int.cast_ne_zero.mpr hc)
  · intro leMaxRight
    have hrange : Set.range (fun j => φ (V.x j)) = insert (σ θ) (Set.range η) := by
      ext z
      constructor
      · rintro ⟨j, rfl⟩
        induction j using Fin.lastCases with
        | last => exact Or.inl hφ
        | cast i =>
          refine Or.inr ⟨Equiv.swap 0 b i, ?_⟩
          simp [η, evalEqUniv]
      · rintro (rfl | ⟨i, rfl⟩)
        · exact ⟨_, hφ⟩
        · exact ⟨_, rfl⟩
    have hL : (IntermediateField.adjoin (IntermediateField.adjoin ℚ {σ θ}) (Set.range η)).restrictScalars ℚ =
        φ.toRatAlgHom.fieldRange := by
      rw [IntermediateField.adjoin_adjoin_left, Set.singleton_union, ← hrange,
        show Set.range (fun j => φ (V.x j)) = φ.toRatAlgHom '' Set.range V.x from Set.range_comp _ _,
        ← IntermediateField.adjoin_map, V.top]
      apply SetLike.coe_injective
      rw [IntermediateField.coe_map, AlgHom.coe_fieldRange]
      simp
    let e : V.K ≃+* (IntermediateField.adjoin (IntermediateField.adjoin ℚ {σ θ}) (Set.range η)).restrictScalars ℚ :=
      ((AlgHom.equivFieldRange φ.toRatAlgHom).trans (IntermediateField.equivOfEq hL.symm)).toRingEquiv
    exact hgen (logHeightInProof_12.2 _ _ e.symm leMaxRight)

end Arithmetic.ProjectiveHeights
