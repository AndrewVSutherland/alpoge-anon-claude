import P.CurvesOverFunctionFields.AdelicNormedSpaces.CutOutInWeight
import P.CurvesOverFunctionFields.AdelicNormedSpaces.ValuationIdentityIdentity

namespace Arithmetic.FunctionFieldCurves.Pair.RankKerCompTheory

open Module

section Rank
variable {k V V' : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']

theorem finrankIdentity_29 (f : V →ₗ[k] V') (S : Submodule k V) [FiniteDimensional k S] :
    finrank k (S.map f) + finrank k (LinearMap.ker f ⊓ S : Submodule k V) = finrank k S := by
  have h1 := (f.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at h1
  have h2 : (LinearMap.ker (f.domRestrict S)).map S.subtype = LinearMap.ker f ⊓ S := by
    rw [LinearMap.domRestrict, LinearMap.ker_comp, Submodule.map_comap_subtype, inf_comm]
  rw [← h2, Submodule.finrank_map_subtype_eq]
  exact h1

theorem finrankBound_73 (f : V →ₗ[k] V') {T W : Submodule k V} [FiniteDimensional k W]
    (h : T ≤ W) :
    finrank k (W.map f) + finrank k T ≤ finrank k W + finrank k (T.map f) := by
  have : FiniteDimensional k T := Submodule.finiteDimensional_of_le h
  have hW := finrankIdentity_29 f W
  have hT := finrankIdentity_29 f T
  have : FiniteDimensional k (LinearMap.ker f ⊓ W : Submodule k V) :=
    Submodule.finiteDimensional_of_le inf_le_right
  have hm := Submodule.finrank_mono (inf_le_inf_left (LinearMap.ker f) h)
  omega

end Rank

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']

theorem linearMapIdentity_24 (V : Submodule k (F × F')) (n : ℕ) :
    (V ^ n).map (LinearMap.fst k F F') = V.map (LinearMap.fst k F F') ^ n :=
  Submodule.map_pow V (AlgHom.fst k F F') n

theorem linearMapIdentity_18 (V : Submodule k (F × F')) (n : ℕ) :
    (V ^ n).map (LinearMap.snd k F F') = V.map (LinearMap.snd k F F') ^ n :=
  Submodule.map_pow V (AlgHom.snd k F F') n

theorem linearMapIdentity_16 (V W : Submodule k (F × F')) :
    (V * W).map (LinearMap.fst k F F') =
      V.map (LinearMap.fst k F F') * W.map (LinearMap.fst k F F') :=
  Submodule.map_mul V W (AlgHom.fst k F F')

theorem linearMapIdentity_17 (V W : Submodule k (F × F')) :
    (V * W).map (LinearMap.snd k F F') =
      V.map (LinearMap.snd k F F') * W.map (LinearMap.snd k F F') :=
  Submodule.map_mul V W (AlgHom.snd k F F')

theorem genusMatrix {X : Frame k F} {X' : Frame k F'} {g : ℕ} {U V : Submodule k (F × F')}
    (hJImpl : MeasureProdCondition X X' g U) (h : V ≤ U) : MeasureProdCondition X X' g V :=
  ⟨hJImpl.genusImpl, hJImpl.matrixInProof_15, h.trans hJImpl.le, fun u hu => hJImpl.inj u (h hu)⟩

theorem finiteDimensionalInProof_15 [IrreducibleSubmoduleCondition k F] (hL : CardInjectiveSupportMonomialPrimes) {X : Frame k F} {X' : Frame k F'} {g : ℕ}
    {U : Submodule k (F × F')} (hJImpl : MeasureProdCondition X X' g U) : FiniteDimensional k U := by
  have : FiniteDimensional k (X.R 2 0) := hL.ratFunc_5 k F _
  let f : U →ₗ[k] X.R 2 0 := ((LinearMap.fst k F F').domRestrict U).codRestrict (X.R 2 0)
    fun u => (hJImpl.le u.2).1
  refine Module.Finite.of_injective f ?_
  intro u v huv
  have h1 : (u : F × F').1 = (v : F × F').1 := congrArg Subtype.val huv
  have h2 := hJImpl.inj ((u : F × F') - v) (U.sub_mem u.2 v.2) (Or.inl (by simp [h1]))
  exact Subtype.ext (sub_eq_zero.mp h2)

theorem sizeBound (hS : MatrixTranslateIsSymmPhaseCases) [IrreducibleSubmoduleCondition k F] [IrreducibleSubmoduleCondition k F'] {X : Frame k F} {X' : Frame k F'} {g : ℕ} :
    ∀ (a : ℕ) (U : Submodule k (F × F')) (E : EqnLocallyOpensToBaseData k F) (E' : EqnLocallyOpensToBaseData k F'), MeasureProdCondition X X' g U →
      finrank k U = 2 * g + 1 + a → U.map (LinearMap.fst k F F') ≤ pImpl k E →
      LeadInlCarrier (U.map (LinearMap.snd k F F')) E' →
      ∃ V ≤ U, ∃ E₁ : EqnLocallyOpensToBaseData k F, finrank k V = 2 * g + 1 ∧ E₁.asIdealEqP + a = E.asIdealEqP ∧
        V.map (LinearMap.fst k F F') ≤ pImpl k E₁ ∧ LeadInlCarrier (V.map (LinearMap.snd k F F')) E' := by
  intro a
  induction a with
  | zero => exact fun U E E' _ hU hE hEImpl => ⟨U, le_rfl, E, by simpa using hU, by simp, hE, hEImpl⟩
  | succ a ih =>
    intro U E E' hJImpl hU hE hEImpl
    obtain ⟨U₁, hU₁, E₁, hd, hdegImpl, hCoeffMemExpBound, hHE⟩ := hS k F F' X X' g U hJImpl (by omega) E E' hE hEImpl
    obtain ⟨V, hV, E₂, h1, h2, h3, h4⟩ := ih U₁ E₁ E' (genusMatrix hJImpl hU₁) (by omega) hCoeffMemExpBound hHE
    exact ⟨V, hV.trans hU₁, E₂, h1, by push_cast; omega, h3, h4⟩

theorem mulLeAdd_25 [IrreducibleSubmoduleCondition k F] (hL : CardInjectiveSupportMonomialPrimes) (A B : EqnLocallyOpensToBaseData k F) :
    pImpl k A * pImpl k B ≤ pImpl k (A + B) := by
  rw [Submodule.mul_le]
  intro f hf h hh
  rw [hL.placeCondition k F] at hf hh ⊢
  intro P
  exact P.leTransInProof (by rw [Finsupp.add_apply]; omega) (P.algebraMapInProof_3 hL.unfoldVAdd (hf P) (hh P))

theorem nPowBound [IrreducibleSubmoduleCondition k F] (hL : CardInjectiveSupportMonomialPrimes) (A : EqnLocallyOpensToBaseData k F) (n : ℕ) :
    pImpl k A ^ n ≤ pImpl k ((n : ℤ) • A) := by
  induction n with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using algebraMapMembership_4 (F := F) hL.placeCondition hL.ratFunc (1 : k)
  | succ n ih =>
    rw [pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ((mulLeAdd_25 hL _ _).trans (le_of_eq ?_))
    congr 1
    push_cast
    rw [add_smul, one_smul]

theorem finrankLeMax [IrreducibleSubmoduleCondition k F] (hL : CardInjectiveSupportMonomialPrimes) (D : EqnLocallyOpensToBaseData k F) :
    (finrank k (pImpl k D) : ℤ) ≤ max (D.asIdealEqP + 1) 0 := by
  rcases lt_or_ge D.asIdealEqP 0 with h | h
  · rw [hL.arithmeticCondition_5 k F D h]
    simp
  · exact (hL.finrankCondition k F D h).trans (le_max_left _ _)

end Arithmetic.FunctionFieldCurves.Pair.RankKerCompTheory
