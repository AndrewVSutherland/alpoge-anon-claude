import P.Framework.GaussianModels.StepRankIntegrals.NumberFieldFinrankCondition
import P.Framework.GaussianModels.StepRankIntegrals.CardIdentity2
import P.Framework.SubmoduleSystems.FiniteMassSystems.BaseChange
import P.Framework.SubmoduleSystems.FiniteMassSystems.Length

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework

section Tower
variable {K K' W : Type} [Field K] [Field K'] [Algebra K K'] [AddCommGroup W] [Module K' W]
  [Module K W]
  [IsScalarTower K K' W] {ι κ : Type}

theorem arithmeticActionEqAlgebraMap [Fintype ι] (t : Matrix κ ι K) (x : ι → W) :
    arithmeticAction W (t.map (algebraMap K K')) x = arithmeticAction W t x := by
  funext k
  simp only [arithmeticActionEqSum, Matrix.map_apply, algebraMap_smul]

theorem arithmeticActionEqRestrictScalars [Fintype ι] (t : Matrix κ ι K) (B : Submodule K' (ι → W)) :
    (B.map (arithmeticAction W (t.map (algebraMap K K')))).restrictScalars K =
        (B.restrictScalars K).map (arithmeticAction W t) := by
  ext x
  simp only [Submodule.restrictScalars_mem, Submodule.mem_map, arithmeticActionEqAlgebraMap]

theorem comapEqRestrictScalars_2 [Fintype ι] (t : Matrix κ ι K) (B : Submodule K' (κ → W)) :
    (B.comap (arithmeticAction W (t.map (algebraMap K K')))).restrictScalars K =
        (B.restrictScalars K).comap (arithmeticAction W t) := by
  ext x
  simp only [Submodule.restrictScalars_mem, Submodule.mem_comap, arithmeticActionEqAlgebraMap]

theorem comapEqRestrictScalars (f : κ → ι) (B : Submodule K' (κ → W)) :
    (B.comap (LinearMap.funLeft K' W f)).restrictScalars K =
      (B.restrictScalars K).comap (LinearMap.funLeft K W f) := by
  ext x
  simp only [Submodule.restrictScalars_mem, Submodule.mem_comap]
  exact Iff.rfl
end Tower

theorem algebraMapIdentity_161 {K K' : Type} [Field K] [Field K'] [Algebra K K'] {ι κ : Type}
    (t : Matrix κ ι ℤ) :
    (intMatrixCast K t).map (algebraMap K K') = intMatrixCast K' t := by
  ext k i
  simp

section Restrict
variable (K : Type) {K' : Type} [Field K] [Field K'] [Algebra K K'] (M : FiniteMassSubmoduleSystem.{0} K')

@[reducible] def compHomAlgebraMap : Module K M.W := Module.compHom M.W (algebraMap K K')

attribute [local instance 10] compHomAlgebraMap

theorem ofAlgebraMapSmul : IsScalarTower K K' M.W := IsScalarTower.of_algebraMap_smul fun _ _ => rfl

attribute [local instance] ofAlgebraMapSmul

def submoduleInProof_465 (ι : Type) : Set (Submodule K (ι → M.W)) := {A | ∃ B ∈ M.D ι, B.restrictScalars K = A}

theorem submoduleInProof_491 : SubmoduleBotMemInfMemBotMemData K M.W (submoduleInProof_465 K M) where
  bot_mem ι _ := ⟨⊥, M.bot_mem ι, by simp⟩
  inf_mem := by
    rintro ι _ _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨A ⊓ B, M.inf_mem hA hB, Submodule.restrictScalars_inf K A B⟩
  sup_mem := by
    rintro ι _ _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨A ⊔ B, M.sup_mem hA hB, Submodule.restrictScalars_sup K A B⟩
  map_mem t := by
    rintro A ⟨B, hB, rfl⟩
    exact ⟨_, M.map_mem (t.map (algebraMap K K')) hB, arithmeticActionEqRestrictScalars t B⟩
  aMemComap t := by
    rintro B ⟨C, hC, rfl⟩
    exact ⟨_, M.comap_mem (t.map (algebraMap K K')) hC, comapEqRestrictScalars_2 t C⟩

def submoduleSystem_22 : SubmoduleSystem.{0} K := SubmoduleSystem.subringLinearMap M.W (submoduleInProof_465 K M) (submoduleInProof_491 K M)

theorem restrictScalarsEqA {ι : Type} {A : Submodule K (ι → M.W)} (h : A ∈ (submoduleSystem_22 K M).D ι) :
    ∃ B ∈ M.D ι, B.restrictScalars K = A := h

def subSubmoduleSystem_3 (ι : Type) [Fintype ι] : M.Sub ι ≃o (submoduleSystem_22 K M).Sub ι where
  toFun B := ⟨B.1.restrictScalars K, B.1, B.2, rfl⟩
  invFun A := ⟨(restrictScalarsEqA K M A.2).choose, (restrictScalarsEqA K M A.2).choose_spec.1⟩
  left_inv B := Subtype.ext <| Submodule.restrictScalars_injective K _ _
    (show ∃ C ∈ M.D ι, C.restrictScalars K =
        B.1.restrictScalars K from ⟨B.1, B.2, rfl⟩).choose_spec.2
  right_inv A := Subtype.ext (restrictScalarsEqA K M A.2).choose_spec.2
  map_rel_iff' := Iff.rfl

variable {K M} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem algebraMapIdentity_220 (t : Matrix κ ι K) (B : M.Sub ι) :
    subSubmoduleSystem_3 K M κ (B.map (t.map (algebraMap K K'))) = (subSubmoduleSystem_3 K M ι B).map t :=
  Subtype.ext (arithmeticActionEqRestrictScalars t B.1)

theorem comapSubmoduleIdentity_68 (t : Matrix κ ι K) (B : M.Sub κ) :
    subSubmoduleSystem_3 K M ι (B.comap (t.map (algebraMap K K'))) = (subSubmoduleSystem_3 K M κ B).comap t :=
  Subtype.ext (comapEqRestrictScalars_2 t B.1)

theorem algebraMapIdentity_236 (t : Matrix κ ι K) (A : (submoduleSystem_22 K M).Sub ι) :
    (subSubmoduleSystem_3 K M κ).symm (A.map t) =
        ((subSubmoduleSystem_3 K M ι).symm A).map (t.map (algebraMap K K')) := by
  rw [OrderIso.symm_apply_eq, algebraMapIdentity_220, OrderIso.apply_symm_apply]

theorem comapSubmoduleIdentity_76 (t : Matrix κ ι K) (A : (submoduleSystem_22 K M).Sub κ) :
    (subSubmoduleSystem_3 K M ι).symm (A.comap t) =
        ((subSubmoduleSystem_3 K M κ).symm A).comap (t.map (algebraMap K K')) := by
  rw [OrderIso.symm_apply_eq, comapSubmoduleIdentity_68, OrderIso.apply_symm_apply]

theorem directSumSubmodulesIdentity_13 (B : M.Sub ι) (C : M.Sub κ) :
    subSubmoduleSystem_3 K M (ι ⊕ κ) (B.directSum C) = (subSubmoduleSystem_3 K M ι B).directSum (subSubmoduleSystem_3 K M κ C) :=
  Subtype.ext <| by
    show (ArithmeticProofFramework.directSum B.1 C.1).restrictScalars K =
        ArithmeticProofFramework.directSum (B.1.restrictScalars K) (C.1.restrictScalars K)
    simp only [ArithmeticProofFramework.directSum, Submodule.restrictScalars_inf, comapEqRestrictScalars]

theorem submoduleSystemIdentity_39 {J : Type} [Fintype J] (B : J → M.Sub ι) :
    subSubmoduleSystem_3 K M (ι × J) (SubmoduleSystem.Sub.pi B) = SubmoduleSystem.Sub.pi fun j => subSubmoduleSystem_3 K M ι (B j) :=
  Subtype.ext <| by
    show (⨅ j, (B j).1.comap (LinearMap.funLeft K' M.W fun i => (i, j))).restrictScalars K =
      ⨅ j, ((B j).1.restrictScalars K).comap (LinearMap.funLeft K M.W fun i => (i, j))
    simp only [Submodule.restrictScalars_iInf, comapEqRestrictScalars]

variable (K M) in
abbrev relInProof_12 {ι : Type} [Fintype ι] (A B : (submoduleSystem_22 K M).Sub ι) : ℝ≥0∞ :=
  M.rel ((subSubmoduleSystem_3 K M ι).symm A) ((subSubmoduleSystem_3 K M ι).symm B)

variable (K M) in
theorem submoduleSystemRel_5 : SubmoduleSystemRelSubRelMapData_2 (submoduleSystem_22 K M) (relInProof_12 K M) where
  relEqZero h := M.rel_eq_zero_of_le ((subSubmoduleSystem_3 K M _).symm.monotone h)
  hRelIdentity A B := by simp only [relInProof_12, map_inf, M.rel_inf]
  rel_add h h' := M.rel_add ((subSubmoduleSystem_3 K M _).symm.monotone h)
      ((subSubmoduleSystem_3 K M _).symm.monotone h')
  rel_map t A B := by
    simp only [relInProof_12, map_sup, algebraMapIdentity_236, comapSubmoduleIdentity_76]
    exact M.rel_map _ _ _

variable (K M) in
theorem submoduleSystemRel_3 : StrictSubRelRelMapData_2 (MeasuredSubmoduleSystem.subringLinearMap (submoduleSystem_22 K M) (relInProof_12 K M)
    (submoduleSystemRel_5 K M)) where
  strict h := (subSubmoduleSystem_3 K M _).symm.le_iff_le.1 (M.strict h)
  complete :=
    ⟨fun A hA h => by
      obtain ⟨B, le, lim⟩ := M.complete.up (fun n => (subSubmoduleSystem_3 K M _).symm (A n))
        ((subSubmoduleSystem_3 K M _).symm.monotone.comp hA) h
      exact ⟨subSubmoduleSystem_3 K M _ B, fun n => by simpa [relInProof_12] using le n, by
          simpa [relInProof_12] using lim⟩,
    fun A hA h => by
      obtain ⟨B, le, lim⟩ := M.complete.down (fun n => (subSubmoduleSystem_3 K M _).symm (A n))
        ((subSubmoduleSystem_3 K M _).symm.monotone.comp_antitone hA) h
      exact ⟨subSubmoduleSystem_3 K M _ B, fun n => by simpa [relInProof_12] using le n, by
          simpa [relInProof_12] using lim⟩⟩
  fin := by simpa [relInProof_12] using M.fin

variable (K M) in
def submoduleSystemRel_2 : FiniteMassSubmoduleSystem.{0} K :=
  FiniteMassSubmoduleSystem.subringLinearMap (MeasuredSubmoduleSystem.subringLinearMap (submoduleSystem_22 K M) (relInProof_12 K M) (submoduleSystemRel_5 K M))
      (submoduleSystemRel_3 K M)

variable (K M) in
def subInProof_143 (ι : Type) [Fintype ι] : M.Sub ι ≃o (submoduleSystemRel_2 K M).Sub ι := subSubmoduleSystem_3 K M ι

theorem algebraMapIdentity_288 (t : Matrix κ ι K) (B : M.Sub ι) :
    subInProof_143 K M κ (B.map (t.map (algebraMap K K'))) = (subInProof_143 K M ι B).map t :=
  algebraMapIdentity_220 t B

theorem comapSubmoduleIdentity_56 (t : Matrix κ ι K) (B : M.Sub κ) :
    subInProof_143 K M ι (B.comap (t.map (algebraMap K K'))) = (subInProof_143 K M κ B).comap t :=
  comapSubmoduleIdentity_68 t B

theorem algebraMapIdentity_223 (t : Matrix κ ι K) (A : (submoduleSystemRel_2 K M).Sub ι) :
    (subInProof_143 K M κ).symm (A.map t) =
        ((subInProof_143 K M ι).symm A).map (t.map (algebraMap K K')) :=
  algebraMapIdentity_236 t A

theorem comapSubmoduleIdentity_77 (t : Matrix κ ι K) (A : (submoduleSystemRel_2 K M).Sub κ) :
    (subInProof_143 K M ι).symm (A.comap t) =
        ((subInProof_143 K M κ).symm A).comap (t.map (algebraMap K K')) :=
  comapSubmoduleIdentity_76 t A

theorem directSumSubmodulesIdentity_15 (B : M.Sub ι) (C : M.Sub κ) :
    subInProof_143 K M (ι ⊕ κ) (B.directSum C) = (subInProof_143 K M ι B).directSum (subInProof_143 K M κ C) :=
  directSumSubmodulesIdentity_13 B C

theorem submoduleSystemIdentity_49 {J : Type} [Fintype J] (B : J → M.Sub ι) :
    subInProof_143 K M (ι × J) (SubmoduleSystem.Sub.pi B) = SubmoduleSystem.Sub.pi fun j => subInProof_143 K M ι (B j) :=
  submoduleSystemIdentity_39 B

theorem relToReal_3 (A : (submoduleSystemRel_2 K M).Sub ι) :
    FiniteMassSubmoduleSystem.rank (M := submoduleSystemRel_2 K M) A = FiniteMassSubmoduleSystem.rank ((subInProof_143 K M ι).symm A) := by
  show (M.rel ((subSubmoduleSystem_3 K M ι).symm A) ((subSubmoduleSystem_3 K M ι).symm ⊥)).toReal = _
  rw [map_bot]
  rfl

theorem orderIsoSymmApplyApply (B : M.Sub ι) : FiniteMassSubmoduleSystem.rank (M := submoduleSystemRel_2 K M) (subInProof_143 K M ι B) =
    FiniteMassSubmoduleSystem.rank B := by
  rw [relToReal_3, OrderIso.symm_apply_apply]

theorem submoduleSystemIdentity_46 {ρ : Type} [Fintype ρ] (v : Matrix ρ κ K) (U : κ → M.Sub Unit) :
    (⨆ i, SubmoduleSystem.Sub.columnImage (fun r => v r i) (subInProof_143 K M Unit (U i)) : (submoduleSystemRel_2 K M).Sub ρ) =
      subInProof_143 K M ρ (⨆ i, SubmoduleSystem.Sub.columnImage (fun r => v.map (algebraMap K K') r i) (U i)) := by
  rw [FiniteMassSubmoduleSystem.submoduleSystemIdentity_2 (M := submoduleSystemRel_2 K M) v fun i => subInProof_143 K M Unit (U i),
    FiniteMassSubmoduleSystem.submoduleSystemIdentity_2 (M := M) (v.map (algebraMap K K')) U, ← submoduleSystemIdentity_49, ← algebraMapIdentity_288]
  rfl

def appToFun_2 {G : Type} [Group G] (a : FiniteMassSubmoduleSystem.ClosedAppSubAppData G M) : FiniteMassSubmoduleSystem.ClosedAppSubAppData G (submoduleSystemRel_2 K M) where
  hom g :=
    { app ι _ :=
        { toFun A := subInProof_143 K M ι ((a.hom g).app ι ((subInProof_143 K M ι).symm A))
          map_sup' A B := by simp only [map_sup]
          map_inf' A B := by simp only [map_inf]
          map_top' := by simp only [map_top]
          map_bot' := by simp only [map_bot] }
      app_map t A := by
        show subInProof_143 K M _ ((a.hom g).app _ ((subInProof_143 K M _).symm (A.map t))) =
          (subInProof_143 K M _ ((a.hom g).app _ ((subInProof_143 K M _).symm A))).map t
        rw [algebraMapIdentity_223, (a.hom g).app_map, algebraMapIdentity_288]
      app_comap t A := by
        show subInProof_143 K M _ ((a.hom g).app _ ((subInProof_143 K M _).symm (A.comap t))) =
          (subInProof_143 K M _ ((a.hom g).app _ ((subInProof_143 K M _).symm A))).comap t
        rw [comapSubmoduleIdentity_77, (a.hom g).app_comap, comapSubmoduleIdentity_56] }
  one ι _ A := by
    show subInProof_143 K M ι ((a.hom 1).app ι ((subInProof_143 K M ι).symm A)) = A
    rw [a.one, OrderIso.apply_symm_apply]
  mul g h ι _ A := by
    show subInProof_143 K M ι ((a.hom (g * h)).app ι ((subInProof_143 K M ι).symm A)) =
      subInProof_143 K M ι ((a.hom g).app ι ((subInProof_143 K M ι).symm
        (subInProof_143 K M ι ((a.hom h).app ι ((subInProof_143 K M ι).symm A)))))
    rw [a.mul, OrderIso.symm_apply_apply]
  logLeNatAbs g ι _ A := by
    show FiniteMassSubmoduleSystem.rank (M := submoduleSystemRel_2 K M)
        (subInProof_143 K M ι ((a.hom g).app ι ((subInProof_143 K M ι).symm A))) = _
    rw [orderIsoSymmApplyApply, a.logLeNatAbs, relToReal_3]

end Restrict

section Reduction
variable (K : Type) {K' : Type} [Field K] [Field K'] [Algebra K K'] {A : GaussianGeometry ℚ} {T : ClosedSubmoduleSystem}
  {b : ClosedSubPurePureData A.M T}

theorem resMonotone (r : NumberFieldFinrankCondition A b K') :
    r.res.SubSubgroupEquivTopPairData (submoduleSystemRel_2 K r.res.M)
        ⟨subInProof_143 K r.res.M Unit, (subInProof_143 K r.res.M Unit).monotone⟩
      (appToFun_2 (⟨r.res.act, r.res.rank_act⟩ : FiniteMassSubmoduleSystem.ClosedAppSubAppData (renamingGroup MixedAlphabetIndex) r.res.M)) where
  logLeNatAbs := orderIsoSymmApplyApply
  top := (subInProof_143 K r.res.M Unit).map_top
  act g S := by
    show subInProof_143 K _ Unit ((r.res.act.hom g).app Unit
        ((subInProof_143 K _ Unit).symm (subInProof_143 K _ Unit S))) = _
    rw [OrderIso.symm_apply_apply]
    rfl
  pair _ _ _ _ a a' := by
    show FiniteMassSubmoduleSystem.rank (subInProof_143 K _ Unit _ ⊓ subInProof_143 K _ Unit _) = FiniteMassSubmoduleSystem.rank _
    rw [← map_inf, orderIsoSymmApplyApply]
  power c _ _ _ _ v x a hx := by
    show FiniteMassSubmoduleSystem.rank (M := submoduleSystemRel_2 K r.res.M)
        (⨆ i, SubmoduleSystem.Sub.columnImage (fun k => v k i) (subInProof_143 K _ Unit _)) =
      FiniteMassSubmoduleSystem.rank (M := submoduleSystemRel_2 K r.res.M)
          (⨆ i, SubmoduleSystem.Sub.columnImage (fun k => v k i) (subInProof_143 K _ Unit _))
    rw [submoduleSystemIdentity_46, submoduleSystemIdentity_46, orderIsoSymmApplyApply, orderIsoSymmApplyApply]
    exact r.res.power c (v.map (algebraMap K K')) x a hx

def resResMonotone (r : NumberFieldFinrankCondition A b K') : NumberFieldFinrankCondition A b K where
  res := (resMonotone K r).cardIdentity
  red {ι} _ := ⟨fun S => subInProof_143 K r.res.M ι (r.red S), fun _ _ h =>
      (subInProof_143 K r.res.M ι).monotone (r.red.monotone h)⟩
  finrankBoundPolynomialIdentity S := (orderIsoSymmApplyApply _).trans (r.finrankBoundPolynomialIdentity S)
  polynomialIdentityMemResidueField x a hx := congrArg (subInProof_143 K r.res.M Unit) (r.polynomialIdentityMemResidueField x a hx)
  polynomialIdentityEqFinrankBound g ι _ S := by
    show subInProof_143 K _ ι (r.red _) = subInProof_143 K _ ι ((r.res.act.hom g).app ι
      ((subInProof_143 K _ ι).symm (subInProof_143 K _ ι (r.red S))))
    rw [OrderIso.symm_apply_apply, r.polynomialIdentityEqFinrankBound]
  polynomialIdentityIdentity_3 S S' := by
    show subInProof_143 K _ _ (r.red (S.directSum S')) =
        (subInProof_143 K _ _ (r.red S)).directSum (subInProof_143 K _ _ (r.red S'))
    rw [r.polynomialIdentityIdentity_3, directSumSubmodulesIdentity_15]
  polynomialIdentityBound t S := by
    obtain ⟨le, rel⟩ := r.polynomialIdentityBound t S
    have e : (subInProof_143 K r.res.M _ (r.red S)).map (intMatrixCast K t) =
        subInProof_143 K r.res.M _ ((r.red S).map (intMatrixCast K' t)) := by
      rw [← algebraMapIdentity_288, algebraMapIdentity_161]
    refine ⟨?_, ?_⟩
    · show (subInProof_143 K r.res.M _ (r.red S)).map (intMatrixCast K t) ≤
          subInProof_143 K r.res.M _ (r.red _)
      rw [e]
      exact (subInProof_143 K r.res.M _).monotone le
    · show (submoduleSystemRel_2 K r.res.M).rel (subInProof_143 K r.res.M _ (r.red _))
        ((subInProof_143 K r.res.M _ (r.red S)).map (intMatrixCast K t)) ≤ _
      rw [e]
      show r.res.M.rel ((subInProof_143 K r.res.M _).symm (subInProof_143 K r.res.M _ _))
        ((subInProof_143 K r.res.M _).symm (subInProof_143 K r.res.M _ _)) ≤ _
      rw [OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]
      exact rel

end Reduction

def resRed_3 (A : ArithmeticGaussianGeometry) (P : Nat.Primes) : NumberFieldFinrankCondition A.toGaussianGeometry (A.grpOverPrimes_2 P) (AlgebraicClosureZMod P) where
  res := A.res P
  red := A.red P
  finrankBoundPolynomialIdentity := A.rank_red P
  polynomialIdentityMemResidueField := A.red_step_F P
  polynomialIdentityEqFinrankBound := A.red_act P
  polynomialIdentityIdentity_3 := A.red_directSum P
  polynomialIdentityBound := A.map_red_le_and_rel_le P

end Arithmetic.AllDegreesForm

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework

theorem leftMulMatrixIdentity_3 {K F n : Type} [Field K] [Field F] [Algebra K F] [Fintype n]
    [DecidableEq n]
    (b : Module.Basis n K F) (φ : F ≃ₐ[K] F) (x : F) :
    Algebra.leftMulMatrix (b.map φ.toLinearEquiv) (φ x) = Algebra.leftMulMatrix b x := by
  ext i j
  simp [Algebra.leftMulMatrix_eq_repr_mul, ← map_mul]

variable {K K' : Type} [Field K] [Field K'] [Algebra K K']

def baseChangeHomImpl {M : FiniteMassSubmoduleSystem.{0} K} {N : FiniteMassSubmoduleSystem.{0} K'} (B : FiniteMassSubmoduleSystem.BaseChange M N) (ι : Type)
    [Fintype ι] :
    M.Sub ι →o N.Sub ι :=
  ⟨B.app ι, OrderHomClass.mono _⟩

theorem relIdentity_63 {M : FiniteMassSubmoduleSystem.{0} K} {N : FiniteMassSubmoduleSystem.{0} K'} (B : FiniteMassSubmoduleSystem.BaseChange M N) {ι : Type}
    [Fintype ι]
    (S S' : M.Sub ι) : N.rel (B.app ι S) (B.app ι S') = M.rel S S' := by
  simp only [FiniteMassSubmoduleSystem.relEqENNReal_2, RealValuedLattice.rel, FiniteMassSubmoduleSystem.subCardEq, ← InfHomClass.map_inf, B.hSubGt]

variable [Algebra.IsAlgebraic K K']

theorem valuationIdentity_51 (A : GaussianGeometry K) {N : FiniteMassSubmoduleSystem.{0} K'} (B : FiniteMassSubmoduleSystem.BaseChange A.M N)
    {b : FiniteMassSubmoduleSystem.ClosedAppSubAppData (renamingGroup MixedAlphabetIndex) N}
    (hb : ∀ g S, (b.hom g).app Unit (B.app Unit S) = B.app Unit ((A.act.hom g).app Unit S)) :
    A.SubSubgroupEquivTopPairData N (baseChangeHomImpl B Unit) b where
  logLeNatAbs := B.hSubGt Unit
  top := (B.app Unit).map_top'
  act := hb
  pair _ _ _ _ _ _ := (congrArg val ((B.app Unit).map_inf' _ _).symm).trans (B.hSubGt Unit _)
  power c _ κ _ _ v x a hx :=
    B.congr (fun i : κ => (A.F (c.pow (x i))).step (a i))
      (fun i => (A.F (PartitionPath.listSum (List.ofFn (x i)))).step (a i))
      (fun t j => A.power c t (fun i => x (j i)) (fun i => a (j i)) fun i => hx (j i)) v id

theorem appCard [Fintype K] {M : FiniteMassSubmoduleSystem.{0} K} {N : FiniteMassSubmoduleSystem.{0} K'}
    (B : FiniteMassSubmoduleSystem.BaseChange M N)
    {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K') (S : M.Sub ι) :
    FiniteMassSubmoduleSystem.rank (M := N) ((B.app ι S).map (t.map fun x => x ^ Fintype.card K)) =
        FiniteMassSubmoduleSystem.rank (M := N) ((B.app ι S).map t) := by
  obtain ⟨F, _, s, -, rfl⟩ := BasisTensorProductTheory.algebraMapEqZero_2 t (⊥ : IntermediateField K K')
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic K F
  let b := Module.finBasis K F
  have hs : (s.map F.val).map (fun x => x ^ Fintype.card K) = (s.map φ).map F.val := by
    ext k i
    simp [φ, FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
  rw [hs]
  refine mul_left_cancel₀ (BasisTensorProductTheory.cardPos b).ne' ?_
  rw [B.reg F (b.map φ.toLinearEquiv) (s.map φ) S, B.reg F b s S]
  congr 2
  ext k i
  simp only [Matrix.of_apply, Matrix.map_apply]
  rw [leftMulMatrixIdentity_3]

theorem existsMatrixSub_2 [Fintype K] {A : GaussianGeometry ℚ} {T : ClosedSubmoduleSystem} {b : ClosedSubPurePureData A.M T}
    (r : NumberFieldFinrankCondition A b K) :
    ∃ r' : NumberFieldFinrankCondition A b K', ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K')
        (S : A.M.Sub ι),
      FiniteMassSubmoduleSystem.rank (M := r'.res.M) ((r'.red S).map (t.map fun x => x ^ Fintype.card K)) =
        FiniteMassSubmoduleSystem.rank (M := r'.res.M) ((r'.red S).map t) := by
  obtain ⟨N, ⟨B⟩⟩ := r.res.M.existsBaseChange (K' := K')
  obtain ⟨a, ha⟩ := B.subEqApp ⟨r.res.act, r.res.rank_act⟩
  refine ⟨{ res := (valuationIdentity_51 r.res B fun g => ha g Unit).cardIdentity
            red := (baseChangeHomImpl B _).comp r.red
            finrankBoundPolynomialIdentity := fun S => (B.hSubGt _ _).trans (r.finrankBoundPolynomialIdentity S)
            polynomialIdentityMemResidueField := fun x c hx => congrArg (B.app Unit) (r.polynomialIdentityMemResidueField x c hx)
            polynomialIdentityEqFinrankBound := fun g ι _ S => (congrArg (B.app ι) (r.polynomialIdentityEqFinrankBound g ι S)).trans (ha g ι _).symm
            polynomialIdentityIdentity_3 := fun S S' => (congrArg (B.app _) (r.polynomialIdentityIdentity_3 S S')).trans (B.appIdentity_9 _ _)
            polynomialIdentityBound := fun t S => ?_ }, fun t S => appCard B t (r.red S)⟩
  obtain ⟨le, rel⟩ := r.polynomialIdentityBound t S
  have e := B.kroneckerMapApplyOneApplyEq (intMatrixCast K t) (r.red S)
  rw [algebraMapIdentity_161] at e
  exact ⟨e.symm.trans_le (OrderHomClass.mono (B.app _) le),
    (congrArg (N.rel _) e.symm).trans_le ((relIdentity_63 B _ _).trans_le rel)⟩

end Arithmetic.AllDegreesForm

end

end
