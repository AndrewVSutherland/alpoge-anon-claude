import P.NumberFieldAbc.NumberFieldGaussianGeometry.NumberFieldBasisFinrankActData

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework NumberField Module

namespace SymmCompSelfSelfCompSymmTheory

private theorem mulIdentity_45 (R : Type) [CommRing R] {ι κ μ : Type} [Fintype κ] (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) : intMatrixCast R (s * t) = intMatrixCast R s * intMatrixCast R t :=
  Matrix.map_mul (f := Int.castRingHom R)

private theorem matrixEqOne_10 (R : Type) [CommRing R] {ι : Type} [DecidableEq ι] :
    intMatrixCast R (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

private theorem selIdentity_2 (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) : intMatrixCast R (selImpl ℤ f) =
    selImpl R f :=
  mulVecLinInProof_2 (Int.castRingHom R) f

private theorem matrixIdentity_642 (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) :
    intMatrixCast R (Matrix.transpose (selImpl ℤ f)) = Matrix.transpose (selImpl R f) := by
  show (Matrix.transpose (selImpl ℤ f)).map _ = _
  rw [Matrix.transpose_map]
  exact congrArg Matrix.transpose (selIdentity_2 R f)

private theorem selEqOne (R : Type) [CommRing R] {α β : Type} [Fintype α] [DecidableEq β]
    (e : α ≃ β) :
    selImpl R e.symm * selImpl R e = 1 := by
  rw [selIdentity, e.self_comp_symm, oneIdentity_6]

private theorem selEqOne_3 (R : Type) [CommRing R] {α β : Type} [Fintype β] [DecidableEq α]
    (e : α ≃ β) :
    selImpl R e * selImpl R e.symm = 1 := by
  rw [selIdentity, e.symm_comp_self, oneIdentity_6]

private theorem redIdentity_16 (A : ArithmeticGaussianGeometry) (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι]
    [DecidableEq κ] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (hst : s * t = 1) (htsImpl : t * s = 1)
    (X : A.M.Sub ι) :
    A.red P (X.map (intMatrixCast ℚ t)) = (A.red P X).map (intMatrixCast _ t) := by
  refine le_antisymm ?_ (A.map_red_le_and_rel_le P t X).1
  have h := (A.map_red_le_and_rel_le P s (X.map (intMatrixCast ℚ t))).1
  rw [SubmoduleSystem.Sub.hIdentity, ← mulIdentity_45, hst, matrixEqOne_10, SubmoduleSystem.Sub.matrixEqS] at h
  calc A.red P (X.map (intMatrixCast ℚ t))
      = ((A.red P (X.map (intMatrixCast ℚ t))).map (intMatrixCast _ s)).map (intMatrixCast _ t) := by
        rw [SubmoduleSystem.Sub.hIdentity, ← mulIdentity_45, htsImpl, matrixEqOne_10, SubmoduleSystem.Sub.matrixEqS]
    _ ≤ (A.red P X).map (intMatrixCast _ t) := SubmoduleSystem.Sub.monoIdentity _ h

private theorem redIdentity_20 (A : ArithmeticGaussianGeometry) (P : Nat.Primes) {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β)
    (Z : A.M.Sub α) : A.red P (Z.comap (selImpl ℚ e)) = (A.red P Z).comap (selImpl _ e) := by
  classical
  rw [← SubmoduleSystem.Sub.comapSubmoduleIdentity (selEqOne ℚ e) (selEqOne_3 ℚ e),
    ← SubmoduleSystem.Sub.comapSubmoduleIdentity (selEqOne _ e) (selEqOne_3 _ e), ← selIdentity_2,
    redIdentity_16 A P (selEqOne_3 ℤ e) (selEqOne ℤ e), selIdentity_2]

private theorem selIdentity_3 {R S n ι κ : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype n]
    [DecidableEq n]
    (b : Basis n R S) (f : κ → ι) : funcGtCardIdentity b (selImpl S f) =
        selImpl R (fun k : κ × n => (f k.1, k.2)) := by
  classical
  ext ⟨k, a⟩ ⟨i, c⟩
  by_cases h : i = f k
  · subst h
    by_cases h' : c = a
    · subst h'; simp [funcGtCardIdentity, selImpl]
    · simp [funcGtCardIdentity, selImpl, h', Ne.symm h']
  · simp [funcGtCardIdentity, selImpl, h]

private theorem arithmeticActionEqFinrankBound {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (π : Pair 𝔽) {W : Type*} [AddCommGroup W] [Module (AlgebraicClosureZMod π.1) W] {ι : Type} [Fintype ι]
    (x : ι × Fin (finrank ℚ 𝔽) → W) (i : ι) : arithmeticAction W (matrixFinrank ω π ι) x i = ∑ j,
        π.finrankBound (ω j) • x (i, j) := by
  classical
  rw [arithmeticActionEqSum, Fintype.sum_prod_type]
  simp [matrixFinrank, ite_smul]

private theorem reprEqFinrankBound {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (π : Pair 𝔽) (y : 𝓞 𝔽) : ∑ a, ((ω.repr y a : ℤ) : AlgebraicClosureZMod π.1) * π.finrankBound (ω a) = π.finrankBound y := by
  conv_rhs => rw [← ω.sum_repr y]
  simp [map_sum, zsmul_eq_mul]

private theorem matrixFinrankEqFinrankBound {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (π : Pair 𝔽) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) :
    matrixFinrank ω π κ * intMatrixCast (AlgebraicClosureZMod π.1) (funcGtCardIdentity ω t) = t.map π.finrankBound * matrixFinrank ω π ι := by
  classical
  ext k ⟨i, j⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [matrixFinrank, funcGtCardIdentity, intMatrixCast, Matrix.of_apply, Matrix.map_apply,
      Algebra.leftMulMatrix_eq_repr_mul]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single k (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [ite_true]
  rw [← map_mul, ← reprEqFinrankBound ω π]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

private theorem matrixOfApplyEq {A : ArithmeticGaussianGeometry} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)} (E : NumberFieldBasisFinrankActData A.toGaussianGeometry 𝔽 ω) {ι κ : Type}
        [Fintype ι]
    [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) : funcGtCardIdentity E.b (mvPolynomialFractionRing t) = intMatrixCast ℚ (funcGtCardIdentity ω t) := by
  ext ⟨k, a⟩ ⟨i, j⟩
  simp only [funcGtCardIdentity, mvPolynomialFractionRing, intMatrixCast, Matrix.of_apply, Matrix.map_apply,
      Algebra.leftMulMatrix_eq_repr_mul, E.b_eq]
  set y := t k i * ω j
  have hy : algebraMap (𝓞 𝔽) 𝔽 y = ∑ c, ((ω.repr y c : ℤ) : ℚ) • E.b c := by
    conv_lhs => rw [← ω.sum_repr y]
    simp [map_sum, E.b_eq, Int.cast_smul_eq_zsmul]
  have hy' : (algebraMap (𝓞 𝔽) 𝔽 (t k i)) * (ω j : 𝔽) = algebraMap (𝓞 𝔽) 𝔽 y := by simp [y]
  rw [hy', hy]
  simp [map_sum, Finsupp.single_apply]

private theorem arithmeticActionIdentity_130 {R : Type} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]
    {ι J : Type}
    [Fintype ι] [Fintype J] [DecidableEq J] (j : J) (u : ι → W) (i : ι) (j' : J) :
    arithmeticAction W (Matrix.transpose (selImpl R fun i : ι => (i, j))) u (i, j') = if j' = j then u i else 0 := by
  classical
  rw [arithmeticActionEqSum]
  by_cases h : j' = j
  · subst h; simp [selImpl, Matrix.transpose_apply]
  · simp [selImpl, Matrix.transpose_apply, h]

private theorem redEqSubmoduleSystem (A : ArithmeticGaussianGeometry) (P : Nat.Primes) {ι J : Type} [Fintype ι] [Fintype J]
    (U : A.M.Sub ι) :
    A.red P (SubmoduleSystem.Sub.pi fun _ : J => U) = SubmoduleSystem.Sub.pi fun _ : J => A.red P U := by
  classical
  apply le_antisymm
  · intro x hx
    refine SubmoduleSystem.Sub.submoduleSystemIff.2 fun j => ?_
    have hU : (SubmoduleSystem.Sub.pi fun _ : J => U).map (selImpl ℚ fun i : ι => (i, j)) ≤ U := by
      rintro _ ⟨y, hy, rfl⟩
      rw [arithmeticActionIdentity_7]
      exact SubmoduleSystem.Sub.submoduleSystemIff.1 hy j
    have hle : (A.red P (SubmoduleSystem.Sub.pi fun _ : J => U)).map (selImpl _ fun i : ι => (i, j)) ≤
        A.red P U := by
      rw [← selIdentity_2]
      refine le_trans (A.map_red_le_and_rel_le P _ _).1 ((A.red P).monotone ?_)
      rwa [selIdentity_2]
    have := hle ⟨x, hx, rfl⟩
    rwa [arithmeticActionIdentity_7] at this
  · intro x hx
    have hx' : x = ∑ j, arithmeticAction (A.res P).M.W (Matrix.transpose (selImpl (AlgebraicClosureZMod P) fun i : ι => (i, j)))
        (fun i => x (i, j)) := by
      funext ⟨i, j'⟩
      simp [Finset.sum_apply, arithmeticActionIdentity_130]
    rw [hx']
    refine Submodule.sum_mem _ fun j _ => ?_
    have hU : U.map (Matrix.transpose (selImpl ℚ fun i : ι => (i, j))) ≤ SubmoduleSystem.Sub.pi fun _ : J => U := by
      rintro _ ⟨u, hu, rfl⟩
      refine SubmoduleSystem.Sub.submoduleSystemIff.2 fun j' => ?_
      by_cases h : j' = j
      · subst h; simpa [arithmeticActionIdentity_130] using hu
      · convert U.1.zero_mem using 1
        funext i
        simp [arithmeticActionIdentity_130, h]
    have hle : (A.red P U).map (Matrix.transpose (selImpl _ fun i : ι => (i, j))) ≤
        A.red P (SubmoduleSystem.Sub.pi fun _ : J => U) := by
      rw [← matrixIdentity_642]
      refine le_trans (A.map_red_le_and_rel_le P _ _).1 ((A.red P).monotone ?_)
      rwa [matrixIdentity_642]
    exact hle ⟨_, SubmoduleSystem.Sub.submoduleSystemIff.1 hx j, rfl⟩

private theorem submoduleSystemEqV {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (π : Pair 𝔽) {M : SubmoduleSystem.{0} (AlgebraicClosureZMod π.1)} (V : M.Sub Unit) :
    (SubmoduleSystem.Sub.pi fun _ : Fin (finrank ℚ 𝔽) => V).map (matrixFinrank ω π Unit) = V := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have h : arithmeticAction M.W (matrixFinrank ω π Unit) x = ∑ j, π.finrankBound (ω j) • fun i : Unit => x (i, j) := by
      funext i
      rw [arithmeticActionEqFinrankBound]
      simp [Finset.sum_apply]
    rw [h]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (SubmoduleSystem.Sub.submoduleSystemIff.1 hx j)
  · intro v hvImpl
    refine ⟨fun p => ((ω.repr 1 p.2 : ℤ) : AlgebraicClosureZMod π.1) • v p.1, SubmoduleSystem.Sub.submoduleSystemIff.2 fun j => ?_, ?_⟩
    · exact Submodule.smul_mem V.1 ((ω.repr 1 j : ℤ) : AlgebraicClosureZMod π.1) hvImpl
    · funext i
      rw [arithmeticActionEqFinrankBound]
      calc ∑ j, π.finrankBound (ω j) • ((ω.repr 1 j : ℤ) : AlgebraicClosureZMod π.1) • v i
          = (∑ j, ((ω.repr 1 j : ℤ) : AlgebraicClosureZMod π.1) * π.finrankBound (ω j)) • v i := by
            rw [Finset.sum_smul]
            exact Finset.sum_congr rfl fun j _ => by rw [smul_smul, mul_comm]
        _ = v i := by rw [reprEqFinrankBound, map_one, one_smul]

private theorem polynomialIdentityIdentity_3 {A : ArithmeticGaussianGeometry} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)} (E : NumberFieldBasisFinrankActData A.toGaussianGeometry 𝔽 ω) (π : Pair 𝔽)
    {ι κ : Type}
    [Fintype ι] [Fintype κ] (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ) :
    E.polynomialIdentity π (S.directSum S' : E.B.M.Sub (ι ⊕ κ)) = (E.polynomialIdentity π S).directSum (E.polynomialIdentity π S') := by
  classical
  set e := (Equiv.sumProdDistrib ι κ (Fin (finrank ℚ 𝔽))).symm
  have hY : E.st.e (ι ⊕ κ) (S.directSum S') = ((E.st.e ι S).directSum (E.st.e κ S')).comap (selImpl ℚ e) := by
    rw [SubmoduleSystem.Sub.directSumSubmodulesEqComap, map_inf, E.st.comap, E.st.comap, selIdentity_3, selIdentity_3]
    ext x
    simp only [SubmoduleSystem.Sub.subMatrixEq, Submodule.mem_inf, SubmoduleSystem.Sub.comapSubmoduleIff_2, SubmoduleSystem.Sub.directSumSubmodulesIffInl]
    rfl
  simp only [NumberFieldBasisFinrankActData.polynomialIdentity]
  rw [hY, redIdentity_20, A.red_directSum]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h1, h2⟩ := SubmoduleSystem.Sub.directSumSubmodulesIffInl.1 (SubmoduleSystem.Sub.comapSubmoduleIff_2.1 hx)
    refine SubmoduleSystem.Sub.directSumSubmodulesIffInl.2 ⟨⟨_, h1, ?_⟩, ⟨_, h2, ?_⟩⟩ <;> funext i <;> simp [arithmeticActionEqFinrankBound, e]
  · rintro ⟨⟨u, hu, hu'⟩, ⟨u', hvImpl, hv'⟩⟩
    refine ⟨fun p => Sum.elim (fun i => u (i, p.2)) (fun k => u' (k, p.2)) p.1, ?_, ?_⟩
    · exact SubmoduleSystem.Sub.comapSubmoduleIff_2.2 (SubmoduleSystem.Sub.directSumSubmodulesIffInl.2 ⟨hu, hvImpl⟩)
    · funext s
      rcases s with i | k
      · calc _ = arithmeticAction _ (matrixFinrank ω π ι) u i := by rw [arithmeticActionEqFinrankBound, arithmeticActionEqFinrankBound]; rfl
          _ = y (Sum.inl i) := congrFun hu' i
      · calc _ = arithmeticAction _ (matrixFinrank ω π κ) u' k := by rw [arithmeticActionEqFinrankBound, arithmeticActionEqFinrankBound]; rfl
          _ = y (Sum.inr k) := congrFun hv' k

end SymmCompSelfSelfCompSymmTheory

open SymmCompSelfSelfCompSymmTheory in
theorem polynomialIdentityAct : ArithmeticAllDegreesFormCondition_38 := by
  intro A 𝔽 _ _ ω E π
  refine ⟨fun g ι _ S => ?_, fun ι κ _ _ S S' => polynomialIdentityIdentity_3 E π S S', fun ι κ _ _ t S => ?_,
      fun U => ?_⟩
  · simp only [NumberFieldBasisFinrankActData.polynomialIdentity]
    rw [E.act, A.red_act, ← ((A.res π.1).act.hom g).app_map]
  · simp only [NumberFieldBasisFinrankActData.polynomialIdentity]
    rw [E.st.map, matrixOfApplyEq]
    calc ((A.red π.1 (E.st.e ι S)).map (matrixFinrank ω π ι)).map (t.map π.finrankBound)
        = ((A.red π.1 (E.st.e ι S)).map (intMatrixCast _ (funcGtCardIdentity ω t))).map (matrixFinrank ω π κ) := by
          rw [SubmoduleSystem.Sub.hIdentity, SubmoduleSystem.Sub.hIdentity, matrixFinrankEqFinrankBound]
      _ ≤ (A.red π.1 ((E.st.e ι S).map (intMatrixCast ℚ (funcGtCardIdentity ω t)))).map (matrixFinrank ω π κ) :=
          SubmoduleSystem.Sub.monoIdentity _ (A.map_red_le_and_rel_le π.1 _ _).1
  · simp only [NumberFieldBasisFinrankActData.polynomialIdentity]
    rw [E.zEqW, redEqSubmoduleSystem, submoduleSystemEqV]

end Arithmetic.AllDegreesForm
