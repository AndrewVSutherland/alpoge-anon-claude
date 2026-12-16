module

public import P.Framework.SubmoduleSystems.FiniteMassSystems.ComapSubmodule

@[expose] public section

open scoped BigOperators TensorProduct ENNReal
noncomputable section
namespace ArithmeticProofFramework.BasisTensorProductTheory
open SubmoduleSystem FiniteMassSubmoduleSystem
universe u

variable {K K' : Type} [Field K] [Field K'] [Algebra K K'] {ι κ : Type}

theorem algebraMapEqZero_2 [Algebra.IsAlgebraic K K'] [Finite ι] [Finite κ] (t : Matrix κ ι K')
    (F₀ : IntermediateField K K') [FiniteDimensional K F₀] :
    ∃ (F : IntermediateField K K') (_ : FiniteDimensional K F) (s : Matrix κ ι F),
      F₀ ≤ F ∧ s.map F.val = t := by
  let E := IntermediateField.adjoin K (Set.range fun p : κ × ι => t p.1 p.2)
  have : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  refine ⟨F₀ ⊔ E, inferInstance, Matrix.of fun k i => ⟨t k i, (le_sup_right : E ≤ F₀ ⊔ E)
    (IntermediateField.subset_adjoin K _ ⟨(k, i), rfl⟩)⟩, le_sup_left, rfl⟩

def TendstoHeightPushCondition (M : SubmoduleSystem.{u} K) (S : Submodule K' (ι → K' ⊗[K] M.W)) : Prop :=
  ∃ (F : IntermediateField K K') (n : Type) (_ : Fintype n) (_ : DecidableEq n)
    (b : Module.Basis n K F) (X : M.Sub (ι × n)), SubmoduleSystemBasisSubmoduleRetData b S X

theorem SubmoduleSystemBasisSubmoduleRetData.ofBasisInProof {M : SubmoduleSystem.{u} K} {F : IntermediateField K K'} {n : Type} [Fintype n]
    [DecidableEq n] {b : Module.Basis n K F} {S : Submodule K' (ι → K' ⊗[K] M.W)}
    {X : M.Sub (ι × n)} (h : SubmoduleSystemBasisSubmoduleRetData b S X) :
    TendstoHeightPushCondition M S := ⟨F, n, inferInstance, inferInstance, b, X, h⟩

variable {M : FiniteMassSubmoduleSystem.{u} K} [Fintype ι] [Fintype κ]

theorem cardPos {F n : Type} [Field F] [Algebra K F] [Fintype n] (b : Module.Basis n K F) :
    (0 : ℝ) < Fintype.card n :=
  Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr b.index_nonempty)

private theorem cardIdentity_196 {S : Submodule K' (ι → K' ⊗[K] M.W)} {F E : IntermediateField K K'}
    {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {b : Module.Basis n K F}
    {c : Module.Basis m K E} {X : M.Sub (ι × n)} {Y : M.Sub (ι × m)} (hX : SubmoduleSystemBasisSubmoduleRetData b S X)
    (hY : SubmoduleSystemBasisSubmoduleRetData c S Y) : (Fintype.card m : ℝ) * rank X = Fintype.card n * rank Y := by
  have := Module.Finite.of_basis b
  have := Module.Finite.of_basis c
  have d := Module.finBasis K ↥(F ⊔ E)
  obtain ⟨Z, hZImpl, e₁⟩ := hX.up (IntermediateField.inclusion le_sup_left) (fun _ => rfl) d
  obtain ⟨Z', hZ', e₂⟩ := hY.up (IntermediateField.inclusion le_sup_right) (fun _ => rfl) d
  cases hZImpl.someInjectiveHcEq hZ'
  refine mul_left_cancel₀ (cardPos d).ne' ?_
  linear_combination (-(Fintype.card m : ℝ)) * e₁ + (Fintype.card n : ℝ) * e₂

theorem surjectiveEqRel (S : Submodule K' (ι → K' ⊗[K] M.W)) : ∃ r : ℝ,
    ∀ (F : IntermediateField K K') (n : Type) [Fintype n] [DecidableEq n] (b : Module.Basis n K F)
      (X : M.Sub (ι × n)), SubmoduleSystemBasisSubmoduleRetData b S X → rank X = Fintype.card n * r := by
  by_cases hS : TendstoHeightPushCondition M.toSubmoduleSystem S
  · obtain ⟨F₁, n₁, _, _, b₁, X₁, h₁⟩ := hS
    refine ⟨rank X₁ / Fintype.card n₁, fun F n _ _ b X h => ?_⟩
    rw [mul_div_assoc', eq_div_iff (cardPos b₁).ne']
    linear_combination -cardIdentity_196 h₁ h
  · exact ⟨0, fun F n _ _ b X h => (hS h.ofBasisInProof).elim⟩

def lengthInProof (S : Submodule K' (ι → K' ⊗[K] M.W)) : ℝ := (surjectiveEqRel S).choose

theorem SubmoduleSystemBasisSubmoduleRetData.relIdentity_11 {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n]
    {b : Module.Basis n K F}
    {S : Submodule K' (ι → K' ⊗[K] M.W)} {X : M.Sub (ι × n)} (h : SubmoduleSystemBasisSubmoduleRetData b S X) :
    rank X = Fintype.card n * lengthInProof S :=
  (surjectiveEqRel S).choose_spec F n b X h

private theorem submoduleInProof_537 {M : SubmoduleSystem.{u} K} : TendstoHeightPushCondition M (⊥ : Submodule K' (ι → K' ⊗[K] M.W)) :=
  (SubmoduleSystemBasisSubmoduleRetData.numberFieldEqOne (M := M) (ι := ι) (Module.finBasis K (⊥ : IntermediateField K K'))).ofBasisInProof

variable [Algebra.IsAlgebraic K K']

theorem polynomialNeNum {S : Submodule K' (ι → K' ⊗[K] M.W)} {T : Submodule K' (κ → K' ⊗[K] M.W)}
    (hS : TendstoHeightPushCondition M.toSubmoduleSystem S) (hT : TendstoHeightPushCondition M.toSubmoduleSystem T) (t : Matrix κ ι K') :
    ∃ (F : IntermediateField K K') (n : Type) (_ : Fintype n) (_ : DecidableEq n)
      (b : Module.Basis n K F) (X : M.Sub (ι × n)) (Y : M.Sub (κ × n)) (s : Matrix κ ι F),
      SubmoduleSystemBasisSubmoduleRetData b S X ∧ SubmoduleSystemBasisSubmoduleRetData b T Y ∧ s.map (algebraMap F K') = t := by
  obtain ⟨F₁, n₁, _, _, b₁, X₁, h₁⟩ := hS
  obtain ⟨F₂, n₂, _, _, b₂, Y₁, h₂⟩ := hT
  have := Module.Finite.of_basis b₁
  have := Module.Finite.of_basis b₂
  obtain ⟨F, hF, s, hle, hs⟩ := algebraMapEqZero_2 t (F₁ ⊔ F₂)
  have d := Module.finBasis K F
  obtain ⟨X, hX, -⟩ := h₁.up (IntermediateField.inclusion (le_sup_left.trans hle)) (fun _ => rfl) d
  obtain ⟨Y, hY, -⟩ := h₂.up (IntermediateField.inclusion (le_sup_right.trans hle)) (fun _ => rfl) d
  exact ⟨F, _, inferInstance, inferInstance, d, X, Y, s, hX, hY, hs⟩

omit [Algebra.IsAlgebraic K K'] in
theorem finBasisIntermediateField_2 {M : SubmoduleSystem.{u} K} (A : M.Sub ι) : TendstoHeightPushCondition M (toAffinePoint K' A.1) :=
  (SubmoduleSystemBasisSubmoduleRetData.toAffinePoint (Module.finBasis K (⊥ : IntermediateField K K')) A).ofBasisInProof

theorem botMemFinBasisGt (M : FiniteMassSubmoduleSystem.{u} K) : SubmoduleBotMemInfMemBotMemData K' (K' ⊗[K] M.W) fun _ => {S | TendstoHeightPushCondition M.toSubmoduleSystem S} where
  bot_mem _ := submoduleInProof_537
  inf_mem hA hB := by
    obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := polynomialNeNum (M := M) hA hB (0 : Matrix _ _ K')
    exact (hX.degreeOfLeN hY).ofBasisInProof
  sup_mem hA hB := by
    obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := polynomialNeNum (M := M) hA hB (0 : Matrix _ _ K')
    exact (hX.submoduleEqTop hY).ofBasisInProof
  map_mem t _ hA := by
    obtain ⟨F, n, _, _, b, X, Y, s, hX, -, rfl⟩ := polynomialNeNum (M := M) hA submoduleInProof_537 t
    exact (hX.map s).ofBasisInProof
  aMemComap t _ hB := by
    obtain ⟨F, n, _, _, b, X, Y, s, -, hY, rfl⟩ := polynomialNeNum (M := M) submoduleInProof_537 hB t
    exact (hY.comapSubmodule s).ofBasisInProof

variable (K') in
def submoduleSystem_20 (M : FiniteMassSubmoduleSystem.{u} K) : SubmoduleSystem.{u} K' :=
  SubmoduleSystem.subringLinearMap (K' ⊗[K] M.W) (fun _ => {S | TendstoHeightPushCondition M.toSubmoduleSystem S}) (botMemFinBasisGt M)

theorem relIdentityLeOfMulLeMulLeft {S T : (submoduleSystem_20 K' M).Sub ι} (h : S ≤ T) : lengthInProof (M := M) S.1 ≤ lengthInProof (M := M) T.1 := by
  obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := polynomialNeNum (M := M) S.2 T.2 (0 : Matrix ι ι K')
  have h' := strictMono_rank.monotone ((hX.valuationIffComap hY).mp h)
  rw [hX.relIdentity_11, hY.relIdentity_11] at h'
  exact le_of_mul_le_mul_left h' (cardPos b)

theorem comapSubmoduleENNReal (t : Matrix κ ι K') (S : (submoduleSystem_20 K' M).Sub ι) (T : (submoduleSystem_20 K' M).Sub κ) :
    lengthInProof (M := M) (S.map t ⊔ T).1 - lengthInProof (M := M) T.1 =
      lengthInProof (M := M) S.1 - lengthInProof (M := M) (S ⊓ T.comap t).1 := by
  obtain ⟨F, n, _, _, b, X, Y, s, hX, hY, rfl⟩ := polynomialNeNum (M := M) S.2 T.2 t
  have e₁ : rank (M := M) (X.map (matrixInProof_179 b s) ⊔ Y) =
      Fintype.card n * lengthInProof (M := M) (S.map (s.map (algebraMap F K')) ⊔ T).1 :=
    ((hX.map s).submoduleEqTop hY).relIdentity_11
  have e₄ : rank (M := M) (X ⊓ Y.comap (matrixInProof_179 b s)) =
      Fintype.card n * lengthInProof (M := M) (S ⊓ T.comap (s.map (algebraMap F K'))).1 :=
    (hX.degreeOfLeN (hY.comapSubmodule s)).relIdentity_11
  have key := congrArg ENNReal.toReal (M.rel_map (matrixInProof_179 b s) X Y)
  rw [relIdentity_4, relIdentity_4] at key
  simp only [RealValuedLattice.rel, subCardEq,
    inf_eq_right.mpr (le_sup_right : Y ≤ X.map (matrixInProof_179 b s) ⊔ Y)] at key
  refine mul_left_cancel₀ (cardPos b).ne' ?_
  linear_combination -e₁ + hY.relIdentity_11 + hX.relIdentity_11 - e₄ + key

theorem submoduleSystemGtENNReal (M : FiniteMassSubmoduleSystem.{u} K) : SubmoduleSystemRelSubRelMapData_2 (submoduleSystem_20 K' M)
    fun S T => ENNReal.ofReal (lengthInProof (M := M) S.1 - lengthInProof (M := M) (S ⊓ T).1) where
  relEqZero h := by simp only [inf_eq_left.mpr h, sub_self, ENNReal.ofReal_zero]
  hRelIdentity A B := by simp only [← inf_assoc, inf_idem]
  rel_add hCB hBA := by
    simp only [inf_eq_right.mpr (hCB.trans hBA), inf_eq_right.mpr hBA, inf_eq_right.mpr hCB]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr (relIdentityLeOfMulLeMulLeft hBA)) (sub_nonneg.mpr (relIdentityLeOfMulLeMulLeft hCB))]
    congr 1
    ring
  rel_map t A B := by
    simp only [inf_eq_right.mpr (le_sup_right : B ≤ A.map t ⊔ B)]
    rw [comapSubmoduleENNReal]

variable (K') in
def submoduleSystemENNReal (M : FiniteMassSubmoduleSystem.{u} K) : MeasuredSubmoduleSystem.{u} K' :=
  MeasuredSubmoduleSystem.subringLinearMap (submoduleSystem_20 K' M) (fun S T => ENNReal.ofReal (lengthInProof (M := M) S.1 - lengthInProof (M := M) (S ⊓ T).1))
    (submoduleSystemGtENNReal M)

variable (K') in
def boundedLatticeHomSub_4 (M : FiniteMassSubmoduleSystem.{u} K) (ι : Type) [Fintype ι] :
    BoundedLatticeHom (M.Sub ι) ((submoduleSystemENNReal K' M).toSubmoduleSystem.Sub ι) where
  toFun A := ⟨toAffinePoint K' A.1, finBasisIntermediateField_2 A⟩
  map_sup' A B := Subtype.ext (subEq_2 A B)
  map_inf' A B := Subtype.ext (submoduleForallAndEq A B)
  map_top' := Subtype.ext subEqTop_16
  map_bot' := Subtype.ext subEqBot_15

theorem algebraMapIdentity_119 (t : Matrix κ ι K) (A : M.Sub ι) :
    boundedLatticeHomSub_4 K' M κ (A.map t) = (boundedLatticeHomSub_4 K' M ι A).map (t.map (algebraMap K K')) :=
  Subtype.ext (arithmeticActionIdentity_57 t A)

theorem comapSubmoduleIdentity_39 (t : Matrix κ ι K) (B : M.Sub κ) :
    boundedLatticeHomSub_4 K' M ι (B.comap t) = (boundedLatticeHomSub_4 K' M κ B).comap (t.map (algebraMap K K')) :=
  Subtype.ext (comapSubmoduleEqComap_2 t B)

theorem cardIdentity_87 {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n]
    {b : Module.Basis n K F}
    {S : (submoduleSystemENNReal K' M).toSubmoduleSystem.Sub ι} {X : M.Sub (ι × n)} (h : SubmoduleSystemBasisSubmoduleRetData b S.1 X) :
    Fintype.card n * ((submoduleSystemENNReal K' M).rel S ⊥).toReal = rank X := by
  have d := Module.finBasis K (⊥ : IntermediateField K K')
  have h0 := (SubmoduleSystemBasisSubmoduleRetData.numberFieldEqOne (M := M.toSubmoduleSystem) (ι := ι) (K' := K') d).relIdentity_11
  rw [FiniteMassSubmoduleSystem.rank_bot, zero_eq_mul] at h0
  replace h0 := h0.resolve_left (cardPos d).ne'
  change _ * (ENNReal.ofReal (_ - lengthInProof (M := M) (S ⊓ ⊥).1)).toReal = _
  rw [inf_bot_eq, h.relIdentity_11, ENNReal.toReal_ofReal] <;> erw [h0]
  · ring
  · exact sub_nonneg.mpr (h0.ge.trans (relIdentityLeOfMulLeMulLeft bot_le))

theorem cardIdentity_51 {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n]
    (b : Module.Basis n K F)
    (t : Matrix κ ι F) (A : M.Sub ι) :
    Fintype.card n * ((submoduleSystemENNReal K' M).rel ((boundedLatticeHomSub_4 K' M ι A).map (t.map F.val)) ⊥).toReal =
      rank (M := M) ((Sub.pi fun _ : n => A).map (matrixInProof_179 b t)) :=
  cardIdentity_87 ((SubmoduleSystemBasisSubmoduleRetData.toAffinePoint b A).map t)

theorem relIdentity_50 (A : M.Sub ι) : ((submoduleSystemENNReal K' M).rel (boundedLatticeHomSub_4 K' M ι A) ⊥).toReal = rank A := by
  have b := Module.finBasis K (⊥ : IntermediateField K K')
  have h := cardIdentity_87 (S := boundedLatticeHomSub_4 K' M ι A) (SubmoduleSystemBasisSubmoduleRetData.toAffinePoint b A)
  rw [submoduleSystemEqSum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact mul_left_cancel₀ (cardPos b).ne' h

theorem sIdentity_24 (S : (submoduleSystemENNReal K' M).toSubmoduleSystem.Sub ι) :
    ∃ (κ : Type) (_ : Fintype κ) (A : M.Sub κ) (t : Matrix ι κ K'), S = (boundedLatticeHomSub_4 K' M κ A).map t := by
  classical
  obtain ⟨F, n, _, _, b, X, h⟩ : TendstoHeightPushCondition M.toSubmoduleSystem S.1 := S.2
  exact ⟨ι × n, inferInstance, X, (matrixInProof_255 b ι).map (algebraMap F K'), Subtype.ext h.uEqSubmodule⟩

theorem relDistinct (S T : (submoduleSystemENNReal K' M).toSubmoduleSystem.Sub ι) : (submoduleSystemENNReal K' M).rel S T ≠ ∞ :=
  ENNReal.ofReal_ne_top

end ArithmeticProofFramework.BasisTensorProductTheory
