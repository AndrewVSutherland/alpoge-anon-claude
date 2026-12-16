import P.NumberFieldHouses.RestrictionOfScalars.NumberFieldBasisCondition2

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework NumberField Module

universe u

section leftMulMatrixInProof_3
variable {K G T : Type} [Field K] [CommRing G]

private theorem submoduleEqTop_18 (s : Finset T) (χ : T → G →+* K) (hχ : Set.InjOn χ s) :
    Submodule.span K (Set.range fun a : G => fun τ : s => χ τ a) = ⊤ := by
  classical
  by_contra hNeInProof
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hNeInProof)
  have lin : LinearIndependent K (fun τ : s => ((χ τ : G →* K) : G → K)) :=
    (linearIndependent_monoidHom G K).comp (fun τ : s => (χ τ : G →* K)) fun τ τ' h =>
      Subtype.ext (hχ τ.2 τ'.2 (RingHom.ext fun a => DFunLike.congr_fun h a))
  have coef : ∀ τ : s, f (fun σ => if τ = σ then 1 else 0) = 0 := by
    refine Fintype.linearIndependent_iff.1 lin (fun τ => f (fun σ => if τ = σ then 1 else 0)) (funext fun a => ?_)
    have h0 : f (fun τ : s => χ τ a) = 0 := hle (Submodule.subset_span ⟨a, rfl⟩)
    rw [LinearMap.pi_apply_eq_sum_univ] at h0
    simpa [Finset.sum_apply, mul_comm] using h0
  exact hf (LinearMap.ext fun v => by rw [LinearMap.pi_apply_eq_sum_univ]; simp [coef])

private def matrixInProof_610 {κ μ : Type} (s : Finset T) (R : T → Matrix κ μ K) : Matrix (κ × s) μ K :=
  Matrix.of fun p i => R p.2 p.1 i

variable {μ κ : Type} [Fintype μ] [Fintype κ] {M : FiniteMassSubmoduleSystem.{u} K}

private theorem matrixEqSubmoduleSystem_2 (s : Finset T) (χ : T → G →+* K) (hχ : Set.InjOn χ s) (R : T → Matrix κ μ K)
    (ρ : G → Matrix μ μ K) (hR : ∀ τ a, R τ * ρ a = χ τ a • R τ) {Z : M.Sub μ} (hZImpl : ∀ a, Z.map (ρ a) ≤ Z) :
    Z.map (matrixInProof_610 s R) = SubmoduleSystem.Sub.pi fun τ : s => Z.map (R τ) := by
  classical
  have row : ∀ (τ : s) (x : μ → M.W), arithmeticAction M.W (R τ) x = fun k => arithmeticAction M.W (matrixInProof_610 s R) x (k, τ) :=
    fun _ _ => rfl
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact SubmoduleSystem.Sub.submoduleSystemIff.2 fun τ => ⟨x, hx, row τ x⟩
  · intro x hx
    choose z hz hzx using fun τ : s => SubmoduleSystem.Sub.specIffTop.1 (SubmoduleSystem.Sub.submoduleSystemIff.1 hx τ)
    have idem : ∀ σ : s, ∃ w ∈ Z.1, ∀ τ : s,
        arithmeticAction M.W (R τ) w = (if τ = σ then (1 : K) else 0) • arithmeticAction M.W (R τ) (z σ) := by
      intro σ
      have span : ∀ v ∈ Submodule.span K (Set.range fun a : G => fun τ : s => χ τ a),
          ∃ w ∈ Z.1, ∀ τ : s, arithmeticAction M.W (R τ) w = v τ • arithmeticAction M.W (R τ) (z σ) := by
        intro v hvImpl
        induction hvImpl using Submodule.span_induction with
        | mem v hvImpl =>
          obtain ⟨a, rfl⟩ := hvImpl
          exact ⟨arithmeticAction M.W (ρ a) (z σ), hZImpl a ⟨z σ, hz σ, rfl⟩, fun τ => by rw [← arithmeticActionIdentity, hR, actIdentity]⟩
        | zero => exact ⟨0, Z.1.zero_mem, fun τ => by simp⟩
        | add v v' _ _ hvImpl hv' =>
          obtain ⟨w, hw, e⟩ := hvImpl
          obtain ⟨w', hw', e'⟩ := hv'
          exact ⟨w + w', Z.1.add_mem hw hw', fun τ => by rw [map_add, e, e', Pi.add_apply, add_smul]⟩
        | smul c v _ hvImpl =>
          obtain ⟨w, hw, e⟩ := hvImpl
          exact ⟨c • w, Z.1.smul_mem c hw, fun τ => by rw [map_smul, e, Pi.smul_apply, smul_eq_mul, mul_smul]⟩
      exact span _ (by rw [submoduleEqTop_18 s χ hχ]; trivial)
    choose w hw hwz using idem
    refine ⟨∑ σ, w σ, Z.1.sum_mem fun σ _ => hw σ, funext fun p => ?_⟩
    obtain ⟨k, τ⟩ := p
    have h := congrFun (row τ (∑ σ, w σ)) k
    rw [← h, map_sum, Finset.sum_apply]
    simp only [hwz, Pi.smul_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact congrFun (hzx τ) k

private theorem relBound_57 (s : Finset T) (χ : T → G →+* K) (hχ : Set.InjOn χ s) (R : T → Matrix κ μ K)
    (ρ : G → Matrix μ μ K) (hR : ∀ τ a, R τ * ρ a = χ τ a • R τ) {Z Z' : M.Sub μ} (hZImpl : ∀ a, Z.map (ρ a) ≤ Z)
    (hZ' : ∀ a, Z'.map (ρ a) ≤ Z') :
    ∑ τ ∈ s, M.rel (Z'.map (R τ)) (Z.map (R τ)) ≤ M.rel Z' Z :=
  calc ∑ τ ∈ s, M.rel (Z'.map (R τ)) (Z.map (R τ)) = ∑ τ : s, M.rel (Z'.map (R τ)) (Z.map (R τ)) :=
        (Finset.sum_coe_sort s _).symm
    _ = M.rel (SubmoduleSystem.Sub.pi fun τ : s => Z'.map (R τ)) (SubmoduleSystem.Sub.pi fun τ : s => Z.map (R τ)) :=
        (MeasuredSubmoduleSystem.relIdentity_12 _ _ _).symm
    _ = M.rel (Z'.map (matrixInProof_610 s R)) (Z.map (matrixInProof_610 s R)) := by
        rw [matrixEqSubmoduleSystem_2 s χ hχ R ρ hR hZ', matrixEqSubmoduleSystem_2 s χ hχ R ρ hR hZImpl]
    _ ≤ M.rel Z' Z := MeasuredSubmoduleSystem.relBound_5 _ _ _ _

end leftMulMatrixInProof_3


section Extension
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}

private theorem matrixEqLeftMulMatrix {R S n ι : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype n]
    [DecidableEq n] [DecidableEq ι] (b : Basis n R S) (a : S) (k i : ι) (j j' : n) :
    funcGtCardIdentity b (a • (1 : Matrix ι ι S)) (k, j) (i, j') = if k = i then Algebra.leftMulMatrix b a j j' else 0 := by
  by_cases h : k = i
  · subst h
    simp [funcGtCardIdentity]
  · simp [funcGtCardIdentity, h]

private theorem mulIdentity_580 (L : Type) [CommRing L] {ι κ μ : Type} [Fintype κ] (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) : intMatrixCast L (s * t) = intMatrixCast L s * intMatrixCast L t :=
  Matrix.map_mul (f := Int.castRingHom L)

private theorem matrixOfApplyEq_2 {n ι κ : Type} [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽) (t : Matrix κ ι ℤ) :
    funcGtCardIdentity b (intMatrixCast 𝔽 t) = intMatrixCast ℚ (matrixInProof_109 n t) := by
  ext ⟨k, j⟩ ⟨i, j'⟩
  simp only [funcGtCardIdentity, matrixInProof_109, intMatrixCast, Matrix.of_apply, Matrix.map_apply]
  rw [map_intCast (Algebra.leftMulMatrix b), ← Matrix.diagonal_intCast]
  by_cases h : j = j'
  · subst h
    simp
  · simp [h]

private theorem reprIdentity_3 {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (hb : ∀ j, b j = ω j) (y : 𝓞 𝔽)
    (j : Fin (finrank ℚ 𝔽)) : b.repr (y : 𝔽) j = (ω.repr y j : ℚ) := by
  have e : (y : 𝔽) = ∑ i, ((ω.repr y i : ℤ) : ℚ) • b i := by
    conv_lhs => rw [← ω.sum_repr y]
    simp [hb, Int.cast_smul_eq_zsmul]
  rw [e, b.repr_sum_self]

private theorem matrixIdentity_589 {ι : Type} [DecidableEq ι] {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽}
    (hb : ∀ j, b j = ω j) (a : 𝓞 𝔽) :
    funcGtCardIdentity b ((a : 𝔽) • (1 : Matrix ι ι 𝔽)) = intMatrixCast ℚ (funcGtCardIdentity ω (a • (1 : Matrix ι ι (𝓞 𝔽)))) := by
  ext ⟨k, j⟩ ⟨i, j'⟩
  simp only [matrixEqLeftMulMatrix, intMatrixCast, Matrix.map_apply]
  split_ifs
  · rw [Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul, hb, ← reprIdentity_3 hb]
    push_cast
    rfl
  · simp

private theorem matrixIdentity_631 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (a : 𝓞 𝔽)
    (t : Matrix κ ι ℤ) :
    funcGtCardIdentity ω (a • (1 : Matrix κ κ (𝓞 𝔽))) * matrixInProof_109 (Fin (finrank ℚ 𝔽)) t =
      matrixInProof_109 (Fin (finrank ℚ 𝔽)) t * funcGtCardIdentity ω (a • (1 : Matrix ι ι (𝓞 𝔽))) := by
  ext ⟨k, j⟩ ⟨i, j'⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, matrixEqLeftMulMatrix, matrixInProof_109, mul_comm]

private theorem matrixFinrankEqFinrankBound (π : Pair 𝔽) {κ : Type} [Fintype κ] [DecidableEq κ] (a : 𝓞 𝔽) :
    matrixFinrank ω π κ * intMatrixCast (AlgebraicClosureZMod π.1) (funcGtCardIdentity ω (a • (1 : Matrix κ κ (𝓞 𝔽)))) = π.finrankBound a • matrixFinrank ω π κ := by
  ext k ⟨i, j⟩
  have key : ∑ j', π.finrankBound (ω j') * ((Algebra.leftMulMatrix ω a j' j : ℤ) : AlgebraicClosureZMod π.1) = π.finrankBound a * π.finrankBound (ω j) := by
    have h1 : ∀ j', π.finrankBound (ω j') * ((Algebra.leftMulMatrix ω a j' j : ℤ) : AlgebraicClosureZMod π.1) =
        π.finrankBound ((Algebra.leftMulMatrix ω a j' j) • ω j') := fun j' => by rw [map_zsmul, zsmul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl fun j' _ => h1 j', ← map_sum, ← map_mul]
    congr 1
    simp only [Algebra.leftMulMatrix_eq_repr_mul]
    exact ω.sum_repr (a * ω j)
  by_cases h : k = i
  · subst h
    simp [Matrix.mul_apply, Fintype.sum_prod_type, matrixFinrank, matrixEqLeftMulMatrix, intMatrixCast, key]
  · simp [Matrix.mul_apply, Fintype.sum_prod_type, matrixFinrank, matrixEqLeftMulMatrix, intMatrixCast, h]

private theorem matrixFinrankIdentity_4 (π : Pair 𝔽) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) :
    intMatrixCast (AlgebraicClosureZMod π.1) t * matrixFinrank ω π ι = matrixFinrank ω π κ * intMatrixCast (AlgebraicClosureZMod π.1) (matrixInProof_109 (Fin (finrank ℚ 𝔽)) t) := by
  classical
  ext k ⟨i, j⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, matrixFinrank, matrixInProof_109, intMatrixCast, mul_comm]

end Extension

section Stable
variable {A : ArithmeticGaussianGeometry} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : NumberFieldBasisFinrankActData A.toGaussianGeometry 𝔽 ω)

private theorem matrixBound_159 {μ : Type} [Fintype μ] [DecidableEq μ] (U : E.B.M.Sub μ) (a : 𝓞 𝔽) :
    (E.st.e μ U).map (intMatrixCast ℚ (funcGtCardIdentity ω (a • (1 : Matrix μ μ (𝓞 𝔽))))) ≤ E.st.e μ U := by
  rw [← matrixIdentity_589 E.b_eq, ← E.st.map]
  refine OrderHomClass.mono (E.st.e μ) ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [actIdentity, arithmeticActionEqEval]
  exact U.1.smul_mem _ hx

private theorem redBound_7 (P : Nat.Primes) {μ : Type} [Fintype μ] [DecidableEq μ] (U : E.B.M.Sub μ) (a : 𝓞 𝔽) :
    (A.red P (E.st.e μ U)).map (intMatrixCast (AlgebraicClosureZMod P) (funcGtCardIdentity ω (a • (1 : Matrix μ μ (𝓞 𝔽))))) ≤
      A.red P (E.st.e μ U) :=
  (A.map_red_le_and_rel_le P _ _).1.trans ((A.red P).monotone (matrixBound_159 E U a))

end Stable

theorem primeMatrix : ArithmeticAllDegreesFormCondition_49 := by
  intro prime A 𝔽 _ _ ω E P s ι κ _ _ t S
  classical
  have hY : E.st.e κ (S.map (intMatrixCast 𝔽 t)) = (E.st.e ι S).map (intMatrixCast ℚ (matrixInProof_109 (Fin (finrank ℚ 𝔽)) t)) := by
    rw [E.st.map, matrixOfApplyEq_2]
  refine le_trans ?_ (A.map_red_le_and_rel_le P (matrixInProof_109 (Fin (finrank ℚ 𝔽)) t) (E.st.e ι S)).2
  have e1 : ∀ τ : 𝓞 𝔽 →+* WittVectorSubfieldCarrier P, E.polynomialIdentity ⟨P, τ⟩ (S.map (intMatrixCast 𝔽 t)) =
      (A.red P ((E.st.e ι S).map (intMatrixCast ℚ (matrixInProof_109 (Fin (finrank ℚ 𝔽)) t)))).map (matrixFinrank ω ⟨P, τ⟩ κ) :=
    fun τ => by rw [NumberFieldBasisFinrankActData.polynomialIdentity, hY]
  have e2 : ∀ τ : 𝓞 𝔽 →+* WittVectorSubfieldCarrier P, (E.polynomialIdentity ⟨P, τ⟩ S).map (intMatrixCast _ t) =
      ((A.red P (E.st.e ι S)).map (intMatrixCast (AlgebraicClosureZMod P) (matrixInProof_109 (Fin (finrank ℚ 𝔽)) t))).map (matrixFinrank ω ⟨P, τ⟩ κ) :=
    fun τ => by rw [NumberFieldBasisFinrankActData.polynomialIdentity, SubmoduleSystem.Sub.hIdentity, SubmoduleSystem.Sub.hIdentity, matrixFinrankIdentity_4]
  simp only [e1, e2]
  have hZ' : ∀ a : 𝓞 𝔽, (A.red P ((E.st.e ι S).map (intMatrixCast ℚ (matrixInProof_109 (Fin (finrank ℚ 𝔽)) t)))).map
      (intMatrixCast (AlgebraicClosureZMod P) (funcGtCardIdentity ω (a • (1 : Matrix κ κ (𝓞 𝔽))))) ≤
        A.red P ((E.st.e ι S).map (intMatrixCast ℚ (matrixInProof_109 (Fin (finrank ℚ 𝔽)) t))) := fun a => by
    rw [← hY]
    exact redBound_7 E P _ a
  have hZImpl : ∀ a : 𝓞 𝔽, ((A.red P (E.st.e ι S)).map (intMatrixCast (AlgebraicClosureZMod P) (matrixInProof_109 (Fin (finrank ℚ 𝔽)) t))).map
      (intMatrixCast (AlgebraicClosureZMod P) (funcGtCardIdentity ω (a • (1 : Matrix κ κ (𝓞 𝔽))))) ≤
        (A.red P (E.st.e ι S)).map (intMatrixCast (AlgebraicClosureZMod P) (matrixInProof_109 (Fin (finrank ℚ 𝔽)) t)) := fun a => by
    rw [SubmoduleSystem.Sub.hIdentity, ← mulIdentity_580, matrixIdentity_631, mulIdentity_580, ← SubmoduleSystem.Sub.hIdentity]
    exact SubmoduleSystem.Sub.monoIdentity _ (redBound_7 E P S a)
  refine relBound_57 s (fun τ => Pair.finrankBound ⟨P, τ⟩) ?_ (fun τ => matrixFinrank ω ⟨P, τ⟩ κ)
    (fun a => intMatrixCast (AlgebraicClosureZMod P) (funcGtCardIdentity ω (a • (1 : Matrix κ κ (𝓞 𝔽))))) (fun τ a => matrixFinrankEqFinrankBound ⟨P, τ⟩ a)
    hZImpl hZ'
  intro τ _ τ' _ h
  exact (prime 𝔽 P).2 τ τ' fun a => DFunLike.congr_fun h a

end Arithmetic.AllDegreesForm
