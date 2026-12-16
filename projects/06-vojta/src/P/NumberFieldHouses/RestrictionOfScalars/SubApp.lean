import P.NumberFieldHouses.RestrictionOfScalars.MatrixEqS

open scoped BigOperators ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework NumberField Module modularFormCard

variable {A : ArithmeticGaussianGeometry} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : NumberFieldBasisFinrankActData A.toGaussianGeometry 𝔽 ω) (ℓ : Nat.Primes) {T' : ClosedSubmoduleSystem}
  (h : ClosedSubMatrixActData (A.pl ℓ).T T' (Fin (finrank ℚ 𝔽))) {ι κ : Type} [Fintype ι] [Fintype κ]

def NumberFieldBasisFinrankActData.subInProof_84 (ι : Type) [Fintype ι] : E.B.M.Sub ι →o T'.Sub ι where
  toFun S := (h.e ι).symm (A.realize ℓ (E.st.e ι S))
  monotone' _ _ hS := (h.e ι).symm.monotone ((A.realize ℓ).monotone (OrderHomClass.mono (E.st.e ι) hS))

namespace NumberFieldBasisFinrankActData

@[simp] theorem grpOverIdentity_10 (S : E.B.M.Sub ι) : h.e ι (E.subInProof_84 ℓ h ι S) = A.realize ℓ (E.st.e ι S) :=
  (h.e ι).apply_symm_apply _

theorem keyCardEq (S : E.B.M.Sub ι) : T'.IsPure (E.subInProof_84 ℓ h ι S) ∧ T'.localRank (E.subInProof_84 ℓ h ι S) = FiniteMassSubmoduleSystem.rank S := by
  refine ⟨(h.iffUnfoldClosed _).2 (by rw [grpOverIdentity_10]; exact (A.isPure_and_localRank_eq_rank ℓ _).1), ?_⟩
  have key := h.cardIdentity_69 (E.subInProof_84 ℓ h ι S)
  rw [grpOverIdentity_10, (A.isPure_and_localRank_eq_rank ℓ _).2, E.st.logLeNatAbs] at key
  have hd : (Fintype.card (Fin (finrank ℚ 𝔽)) : ℝ) ≠ 0 := by
    rw [Fintype.card_fin]
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽)).ne'
  exact (mul_left_cancel₀ hd key).symm

theorem directSumSubmodulesIdentity_10 (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ) :
    E.subInProof_84 ℓ h (ι ⊕ κ) (S.directSum S') = (E.subInProof_84 ℓ h ι S).directSum (E.subInProof_84 ℓ h κ S') := by
  apply (h.e (ι ⊕ κ)).injective
  rw [h.directSumSubmodulesEqEquiv, grpOverIdentity_10, grpOverIdentity_10, grpOverIdentity_10, E.st.directSumSubmodulesEqEquiv, ← top_inf_eq ((E.st.e ι S).comap _),
    ← InfAssocFromRowsTheory.selIdentity_2 (R := ℚ), ← InfAssocFromRowsTheory.selIdentity_2 (R := ℚ), A.realize_inf_comap, A.realize_inf_comap,
    show A.realize ℓ ⊤ = _ from (A.grpOverPrimes_2 ℓ).subIdentity_2 A.mass, inf_assoc]
  refine inf_eq_right.2 ?_
  rw [SubmoduleSystem.Sub.iffIffConst]
  intro x hx
  have h1 := (SubmoduleSystem.Sub.comapSubmoduleIff_2.1 hx.1)
  have h2 := (SubmoduleSystem.Sub.comapSubmoduleIff_2.1 hx.2)
  rw [SubmoduleSystem.Sub.aevalMemSubmodule_3]
  rintro ⟨j | j, m⟩
  · exact SubmoduleSystem.Sub.aevalMemSubmodule_3.1 ((A.isPure_and_localRank_eq_rank ℓ (E.st.e ι S)).1.2.1 h1) (j, m)
  · exact SubmoduleSystem.Sub.aevalMemSubmodule_3.1 ((A.isPure_and_localRank_eq_rank ℓ (E.st.e κ S')).1.2.1 h2) (j, m)

theorem comapSubmoduleIdentity_26 (t : Matrix κ ι ℤ) (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ) :
    E.subInProof_84 ℓ h ι (S ⊓ S'.comap (intMatrixCast 𝔽 t)) = E.subInProof_84 ℓ h ι S ⊓ (E.subInProof_84 ℓ h κ S').comap t := by
  apply (h.e ι).injective
  rw [grpOverIdentity_10, map_inf, E.st.comapSubmoduleIdentity_49, A.realize_inf_comap, map_inf, h.comap, grpOverIdentity_10, grpOverIdentity_10]

theorem appEqAct (a : T'.Action (renamingGroup MixedAlphabetIndex))
    (ha : ∀ g ι [Fintype ι] (S : T'.Sub ι), h.e ι (a.app g S) = (A.localAct ℓ).app g (h.e ι S)) (g : renamingGroup MixedAlphabetIndex) (ι : Type)
    [Fintype ι] (S : E.B.M.Sub ι) : a.app g (E.subInProof_84 ℓ h ι S) = E.subInProof_84 ℓ h ι ((E.B.act.hom g).app ι S) := by
  apply (h.e ι).injective
  rw [ha, grpOverIdentity_10, grpOverIdentity_10, A.localAct_realize, E.act]

theorem finrankIdentity_15 (t : Matrix κ ι ℤ) (S : E.B.M.Sub ι) :
    (finrank ℚ 𝔽 : ℝ≥0∞) * T'.rel (E.subInProof_84 ℓ h κ (S.map (intMatrixCast 𝔽 t))) ((E.subInProof_84 ℓ h ι S).map t) =
      A.localImageDefectENNReal ℓ (matrixInProof_109 (Fin (finrank ℚ 𝔽)) t) (E.st.e ι S) := by
  have key := h.rel (E.subInProof_84 ℓ h κ (S.map (intMatrixCast 𝔽 t))) ((E.subInProof_84 ℓ h ι S).map t)
  rw [Fintype.card_fin, grpOverIdentity_10, h.map, grpOverIdentity_10, E.st.evalDistinctIdentity_9] at key
  exact key

end NumberFieldBasisFinrankActData
end Arithmetic.AllDegreesForm
