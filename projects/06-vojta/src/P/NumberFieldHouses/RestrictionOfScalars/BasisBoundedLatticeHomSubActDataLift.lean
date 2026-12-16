import P.NumberFieldHouses.RestrictionOfScalars.NumberFieldBasisCondition2
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix
import P.Framework.GaussianModels.StepRankIntegrals.CardIdentity2

open scoped NNReal ENNReal BigOperators Kronecker
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework NumberField Module modularFormCard

section Stable
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] {b : Basis n ℚ 𝔽}
  {M : FiniteMassSubmoduleSystem.{0} ℚ} {N : FiniteMassSubmoduleSystem.{0} 𝔽}

private theorem matrixIdentity_207 {ι : Type} [DecidableEq ι] (a : 𝔽) :
    funcGtCardIdentity b (a • (1 : Matrix ι ι 𝔽)) = (1 : Matrix ι ι ℚ) ⊗ₖ Algebra.leftMulMatrix b a := by
  ext ⟨k, l⟩ ⟨i, l'⟩
  by_cases h : k = i
  · subst h
    simp [funcGtCardIdentity]
  · simp [funcGtCardIdentity, h]

private theorem selIdentity_3 {ι κ : Type} (f : κ → ι) :
    funcGtCardIdentity b (selImpl 𝔽 f) = selImpl ℚ fun p : κ × n => (f p.1, p.2) := by
  ext ⟨k, l⟩ ⟨i, l'⟩
  by_cases h : i = f k
  · subst h
    by_cases h' : l' = l
    · subst h'
      simp [funcGtCardIdentity, selImpl]
    · simp [funcGtCardIdentity, selImpl, h', Matrix.one_apply_ne (Ne.symm h')]
  · simp [funcGtCardIdentity, selImpl, h]

private theorem submoduleSystemBound_9 {ι : Type} [Fintype ι] [DecidableEq ι] (U : M.Sub ι) (a : 𝔽) :
    (SubmoduleSystem.Sub.pi fun _ : n => U).map (funcGtCardIdentity b (a • (1 : Matrix ι ι 𝔽))) ≤ SubmoduleSystem.Sub.pi fun _ : n => U := by
  rw [matrixIdentity_207]
  exact BasisTensorProductTheory.subBound_23 _ U

omit [Algebra ℚ 𝔽] in
private theorem matrixLeS_2 {ι : Type} [Fintype ι] [DecidableEq ι] (S : N.Sub ι) (a : 𝔽) :
    S.map (a • (1 : Matrix ι ι 𝔽)) ≤ S := by
  rintro _ ⟨x, hx, rfl⟩
  rw [actIdentity, arithmeticActionEqEval]
  exact S.1.smul_mem a hx

omit [DecidableEq n] in
private theorem cardNeZero_8 [Nonempty n] : (Fintype.card n : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.2 Fintype.card_ne_zero

namespace BasisBoundedLatticeHomSubActData
variable (st : BasisBoundedLatticeHomSubActData b M N) [Nonempty n]

omit [Nonempty n] in
private theorem matrixBound_17 {ι : Type} [Fintype ι] [DecidableEq ι] (S : N.Sub ι) (a : 𝔽) :
    (st.e ι S).map (funcGtCardIdentity b (a • (1 : Matrix ι ι 𝔽))) ≤ st.e ι S := by
  rw [← st.map]
  exact OrderHomClass.mono _ (matrixLeS_2 S a)

include st in
private theorem iffOrderHomClassMono {ι : Type} [Fintype ι] {S T : N.Sub ι} : st.e ι S ≤ st.e ι T ↔ S ≤ T := by
  refine ⟨fun h => ?_, fun h => OrderHomClass.mono _ h⟩
  have l : FiniteMassSubmoduleSystem.rank (S ⊓ T) = FiniteMassSubmoduleSystem.rank S := by
    have e := congrArg FiniteMassSubmoduleSystem.rank (show st.e ι (S ⊓ T) = st.e ι S by rw [map_inf, inf_eq_left.2 h])
    rw [st.logLeNatAbs, st.logLeNatAbs] at e
    exact mul_left_cancel₀ (cardNeZero_8 (n := n)) e
  rcases (inf_le_left : S ⊓ T ≤ S).lt_or_eq with lt | eq
  · exact absurd l (FiniteMassSubmoduleSystem.strictMono_rank lt).ne
  · exact inf_eq_left.1 eq

private theorem injectiveInProof_7 {ι : Type} [Fintype ι] : Function.Injective (st.e ι) := fun _ _ h =>
  le_antisymm (st.iffOrderHomClassMono.1 h.le) (st.iffOrderHomClassMono.1 h.ge)

open Classical in
private def lift {ι : Type} [Fintype ι] (S : M.Sub (ι × n)) : N.Sub ι :=
  if h : ∃ T, st.e ι T = S then h.choose else ⊥

omit [Nonempty n] in
private theorem subtypeEqP {ι : Type} [Fintype ι] {S : M.Sub (ι × n)} (h : ∃ T, st.e ι T = S) :
    st.e ι (st.lift S) = S := by
  simp only [lift, h, ↓reduceDIte]
  exact h.choose_spec

omit [Nonempty n] in
private theorem subEqSubmoduleSystem_2 {ι : Type} [Fintype ι] (U : M.Sub ι) : ∃ T, st.e ι T = SubmoduleSystem.Sub.pi fun _ : n => U := by
  classical exact st.gEqInl _ (submoduleSystemBound_9 U)

omit [Nonempty n] in
private theorem toRingHomEqAlgebraMap (φ : M.toSubmoduleSystem.Hom M.toSubmoduleSystem) {ι : Type} [Fintype ι] (S : N.Sub ι) :
    ∃ T, st.e ι T = φ.app _ (st.e ι S) := by
  classical
  refine st.gEqInl _ fun a => ?_
  rw [← φ.app_map]
  exact φ.mono (st.matrixBound_17 S a)

private def castSuccEqLast (ι : Type) [Fintype ι] : M.Sub ι →o N.Sub ι where
  toFun U := st.lift (SubmoduleSystem.Sub.pi fun _ : n => U)
  monotone' U V h := st.iffOrderHomClassMono.1 (by
    rw [st.subtypeEqP (st.subEqSubmoduleSystem_2 U), st.subtypeEqP (st.subEqSubmoduleSystem_2 V)]
    exact SubmoduleSystem.Sub.subBound_5 fun _ => h)

private theorem submoduleSystemIdentity_32 {ι : Type} [Fintype ι] (U : M.Sub ι) :
    st.e ι (st.castSuccEqLast ι U) = SubmoduleSystem.Sub.pi fun _ : n => U :=
  st.subtypeEqP (st.subEqSubmoduleSystem_2 U)

private def subInProof_141 (φ : M.toSubmoduleSystem.Hom M.toSubmoduleSystem) (ι : Type) [Fintype ι] (S : N.Sub ι) : N.Sub ι :=
  st.lift (φ.app _ (st.e ι S))

omit [Nonempty n] in
private theorem appIdentity_49 (φ : M.toSubmoduleSystem.Hom M.toSubmoduleSystem) {ι : Type} [Fintype ι] (S : N.Sub ι) :
    st.e ι (st.subInProof_141 φ ι S) = φ.app _ (st.e ι S) :=
  st.subtypeEqP (st.toRingHomEqAlgebraMap φ S)

private def injectiveIdentity_2 (φ : M.toSubmoduleSystem.Hom M.toSubmoduleSystem) : N.toSubmoduleSystem.Hom N.toSubmoduleSystem where
  app ι _ :=
    { toFun := st.subInProof_141 φ ι
      map_sup' := fun S T => st.injectiveInProof_7 (by simp only [map_sup, appIdentity_49])
      map_inf' := fun S T => st.injectiveInProof_7 (by simp only [map_inf, appIdentity_49])
      map_top' := st.injectiveInProof_7 (by simp only [map_top, appIdentity_49])
      map_bot' := st.injectiveInProof_7 (by simp only [map_bot, appIdentity_49]) }
  app_map t S := st.injectiveInProof_7 (by
    show st.e _ (st.subInProof_141 φ _ (S.map t)) = st.e _ ((st.subInProof_141 φ _ S).map t)
    simp only [st.map, appIdentity_49, φ.app_map])
  app_comap t S := st.injectiveInProof_7 (by
    show st.e _ (st.subInProof_141 φ _ (S.comap t)) = st.e _ ((st.subInProof_141 φ _ S).comap t)
    simp only [st.comap, appIdentity_49, φ.app_comap])

private theorem injectiveIdentityEqApp (φ : M.toSubmoduleSystem.Hom M.toSubmoduleSystem) {ι : Type} [Fintype ι] (S : N.Sub ι) :
    st.e ι ((st.injectiveIdentity_2 φ).app ι S) = φ.app _ (st.e ι S) :=
  st.appIdentity_49 φ S

private def mulActionQuotient {G : Type} [Group G] (a : SubmoduleSystem.Action G M.toSubmoduleSystem)
    (hlg : ∀ g ι [Fintype ι] (S : M.Sub ι), FiniteMassSubmoduleSystem.rank ((a.hom g).app ι S) = FiniteMassSubmoduleSystem.rank S) : FiniteMassSubmoduleSystem.ClosedAppSubAppData G N where
  hom g := st.injectiveIdentity_2 (a.hom g)
  one ι _ S := st.injectiveInProof_7 (by rw [injectiveIdentityEqApp, a.one])
  mul g h ι _ S := st.injectiveInProof_7 (by simp only [injectiveIdentityEqApp, a.mul])
  logLeNatAbs g ι _ S := mul_left_cancel₀ (cardNeZero_8 (n := n)) (by rw [← st.logLeNatAbs, ← st.logLeNatAbs, injectiveIdentityEqApp, hlg])

private theorem mulLeftCancelSumConstEq {ι : Type} [Fintype ι] (U : M.Sub ι) : FiniteMassSubmoduleSystem.rank (st.castSuccEqLast ι U) = FiniteMassSubmoduleSystem.rank U := by
  refine mul_left_cancel₀ (cardNeZero_8 (n := n)) ?_
  rw [← st.logLeNatAbs, submoduleSystemIdentity_32, FiniteMassSubmoduleSystem.submoduleSystemEqSum]
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem topIdentity_39 {ι : Type} [Fintype ι] : st.castSuccEqLast ι ⊤ = ⊤ :=
  st.injectiveInProof_7 (by rw [submoduleSystemIdentity_32, SubmoduleSystem.Sub.subEqTop_7, map_top])

private theorem injectiveMapInfEq {ι : Type} [Fintype ι] (U V : M.Sub ι) :
    st.castSuccEqLast ι (U ⊓ V) = st.castSuccEqLast ι U ⊓ st.castSuccEqLast ι V :=
  st.injectiveInProof_7 (by rw [map_inf (st.e ι), submoduleSystemIdentity_32, submoduleSystemIdentity_32, submoduleSystemIdentity_32]; exact SubmoduleSystem.Sub.subIdentity_8 (fun _ => U) fun _ => V)

private theorem submoduleSystemIdentity_43 {κ : Type} [Fintype κ] (U : κ → M.Sub Unit) :
    st.e (Unit × κ) (SubmoduleSystem.Sub.pi fun i => st.castSuccEqLast Unit (U i)) = SubmoduleSystem.Sub.pi fun _ : n => SubmoduleSystem.Sub.pi U := by
  rw [SubmoduleSystem.Sub.subEqUniv, map_finset_inf]
  simp only [Function.comp_def, st.comap, st.submoduleSystemIdentity_32, selIdentity_3]
  refine SubmoduleSystem.Sub.ext fun x => ?_
  simp only [SubmoduleSystem.Sub.infIdentity, Submodule.mem_finsetInf, Finset.mem_univ, forall_const,
    SubmoduleSystem.Sub.comapSubmoduleIff_2, SubmoduleSystem.Sub.submoduleSystemIff, Function.comp_apply]
  exact forall_comm

private theorem cardEqSubmoduleSystem_2 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ 𝔽) (U : κ → M.Sub Unit) :
    (Fintype.card n : ℝ) * FiniteMassSubmoduleSystem.rank (⨆ i, SubmoduleSystem.Sub.columnImage (fun r => v r i) (st.castSuccEqLast Unit (U i))) =
      FiniteMassSubmoduleSystem.rank (⨆ p : κ × n, SubmoduleSystem.Sub.columnImage (fun r => funcGtCardIdentity b v r p) (U p.1)) := by
  rw [FiniteMassSubmoduleSystem.submoduleSystemIdentity_2, ← st.logLeNatAbs, st.map, st.submoduleSystemIdentity_43]
  exact congrArg FiniteMassSubmoduleSystem.rank (BasisTensorProductTheory.subIdentity_38 b v U)

private theorem actInProof_4 (A : GaussianGeometry ℚ) (st : BasisBoundedLatticeHomSubActData b A.M N) :
    A.SubSubgroupEquivTopPairData N (st.castSuccEqLast Unit) (st.mulActionQuotient A.act A.rank_act) where
  logLeNatAbs := st.mulLeftCancelSumConstEq
  top := st.topIdentity_39
  act g S := st.injectiveInProof_7 (by
    show st.e _ ((st.injectiveIdentity_2 (A.act.hom g)).app Unit (st.castSuccEqLast Unit S)) = _
    rw [injectiveIdentityEqApp, submoduleSystemIdentity_32, submoduleSystemIdentity_32, SubmoduleSystem.Hom.appEqSub])
  pair _ _ _ _ a a' := by
    rw [← injectiveMapInfEq, FiniteMassSubmoduleSystem.subCardEq, FiniteMassSubmoduleSystem.subCardEq, mulLeftCancelSumConstEq]
  power := fun {_} c {_ _} _ _ v x a hx => mul_left_cancel₀ (cardNeZero_8 (n := n)) (by
    rw [st.cardEqSubmoduleSystem_2, st.cardEqSubmoduleSystem_2]
    exact A.power c (funcGtCardIdentity b v) (fun p => x p.1) (fun p => a p.1) fun p j => hx p.1 j)

end BasisBoundedLatticeHomSubActData
end Stable

theorem basisFinrank_3 : BasisConditionNumberFieldCondition := by
  intro intermediateFieldAlgebraicNumbers A 𝔽 _ _ ω
  let b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽 := Basis.localizationLocalization ℚ (nonZeroDivisors ℤ) 𝔽 ω
  have : Nonempty (Fin (finrank ℚ 𝔽)) := b.index_nonempty
  obtain ⟨N, ⟨st⟩⟩ := intermediateFieldAlgebraicNumbers 𝔽 _ b A.M
  exact ⟨{ b := b
           b_eq := fun j => Basis.localizationLocalization_apply ℚ (nonZeroDivisors ℤ) 𝔽 ω j
           B := (BasisBoundedLatticeHomSubActData.actInProof_4 A st).cardIdentity
           st := st
           act := fun g _ _ S => st.injectiveIdentityEqApp (A.act.hom g) S
           ext := st.castSuccEqLast
           zEqW := fun _ _ U => st.submoduleSystemIdentity_32 U
           step := fun _ _ => rfl }⟩

end Arithmetic.AllDegreesForm
