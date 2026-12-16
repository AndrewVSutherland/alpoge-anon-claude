import P.NumberFieldHouses.RestrictionOfScalars.NumberFieldBasisCondition2

open ArithmeticProofFramework
open scoped ENNReal

namespace Arithmetic.AllDegreesForm

private theorem selInProof {ι κ : Type} (n : Type) [DecidableEq n] (f : κ → ι) :
    matrixInProof_109 n (selImpl ℤ f) = selImpl ℤ (Prod.map f id : κ × n → ι × n) := by
  classical
  ext k i
  obtain ⟨k, j⟩ := k
  obtain ⟨i, j'⟩ := i
  by_cases hj : j = j' <;> by_cases hi : i = f k <;> simp [matrixInProof_109, selImpl, Prod.ext_iff, hj, hi, eq_comm]

private theorem comapSubmoduleEqDirectSum_2 {M : SubmoduleSystem ℤ} {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n]
    [DecidableEq n] (X : M.Sub (ι × n)) (Y : M.Sub (κ × n)) :
    X.comap (matrixInProof_109 n (selImpl ℤ Sum.inl)) ⊓ Y.comap (matrixInProof_109 n (selImpl ℤ Sum.inr)) =
      (X.directSum Y).map (selImpl ℤ (Equiv.sumProdDistrib ι κ n)) := by
  rw [selInProof, selInProof]
  ext y
  simp only [SubmoduleSystem.Sub.subMatrixEq, Submodule.mem_inf, SubmoduleSystem.Sub.comapSubmoduleIff_2, SubmoduleSystem.Sub.selIff, SubmoduleSystem.Sub.directSumSubmodulesIffInl]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨y ∘ (Equiv.sumProdDistrib ι κ n).symm, ⟨h1, h2⟩, funext fun p => by simp⟩
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact ⟨h1, h2⟩

section Power
variable {T T' : ClosedSubmoduleSystem} {n : Type} [Fintype n] [DecidableEq n] (h : ClosedSubMatrixActData T T' n) (a : T.Action (renamingGroup MixedAlphabetIndex))

private def subInProof_169 (g : renamingGroup MixedAlphabetIndex) {ι : Type} [Fintype ι] (S : T'.Sub ι) : T'.Sub ι :=
  (h.e ι).symm (a.app g (h.e ι S))

private theorem appIdentity_51 (g : renamingGroup MixedAlphabetIndex) {ι : Type} [Fintype ι] (S : T'.Sub ι) :
    h.e ι (subInProof_169 h a g S) = a.app g (h.e ι S) :=
  (h.e ι).apply_symm_apply _

private theorem directSumSubmodulesEqEquiv {ι κ : Type} [Fintype ι] [Fintype κ] (S : T'.Sub ι) (B : T'.Sub κ) :
    h.e (ι ⊕ κ) (S.directSum B) = ((h.e ι S).directSum (h.e κ B)).map (selImpl ℤ (Equiv.sumProdDistrib ι κ n)) := by
  rw [SubmoduleSystem.Sub.directSumSubmodulesEqComap, OrderIso.map_inf, h.comap, h.comap, comapSubmoduleEqDirectSum_2]

end Power

theorem cardCardNeZero : ClosedSubgroupEquivCondition := by
  intro T T' n _ _ _ h a
  have card : (Fintype.card n : ℝ≥0∞) ≠ 0 := by simp [Fintype.card_ne_zero]
  have hC : ∀ {ι : Type} [Fintype ι] {S : T'.Sub ι}, S ∈ T'.C ι → h.e ι S ∈ T.C (ι × n) :=
    fun hS => (h.mem _).1 hS
  refine ⟨{
    app := subInProof_169 h a
    mem := ?_, one := ?_, mul := ?_, rel := ?_, o := ?_, sup := ?_, map := ?_, inf_comap := ?_,
    directSum := ?_, scale := ?_ }, fun g ι _ S => appIdentity_51 h a g S⟩
  · intro g ι _ S hS
    exact (h.mem _).2 (by rw [appIdentity_51]; exact a.mem g _ (hC hS))
  · intro ι _ S hS
    apply (h.e ι).injective
    rw [appIdentity_51, a.one _ (hC hS)]
  · intro g k ι _ S hS
    apply (h.e ι).injective
    simp only [appIdentity_51]
    exact a.mul g k _ (hC hS)
  · intro g ι _ S hS S' hS'
    have e := h.rel (subInProof_169 h a g S) (subInProof_169 h a g S')
    rw [appIdentity_51, appIdentity_51, a.rel g _ (hC hS) _ (hC hS'), ← h.rel S S'] at e
    exact (ENNReal.mul_right_inj card (ENNReal.natCast_ne_top _)).1 e
  · intro g ι _
    apply (h.e ι).injective
    rw [appIdentity_51, h.o, a.o]
  · intro g ι _ S hS S' hS'
    apply (h.e ι).injective
    simp only [appIdentity_51, OrderIso.map_sup]
    exact a.sup g _ (hC hS) _ (hC hS')
  · intro g ι κ _ _ t S hS
    apply (h.e κ).injective
    simp only [appIdentity_51, h.map]
    exact a.map g _ _ (hC hS)
  · intro g ι κ _ _ t S hS B hB
    apply (h.e ι).injective
    simp only [appIdentity_51, OrderIso.map_inf, h.comap]
    exact a.inf_comap g _ _ (hC hS) _ (hC hB)
  · intro g ι κ _ _ S hS B hB
    apply (h.e (ι ⊕ κ)).injective
    simp only [appIdentity_51, directSumSubmodulesEqEquiv]
    rw [a.map g _ _ (T.directSum_mem_C _ (hC hS) _ (hC hB)), a.directSum g _ (hC hS) _ (hC hB)]
  · intro g t ι _ S hS
    apply (h.e ι).injective
    simp only [appIdentity_51, h.finrankEqSubmodule]
    exact a.scale g t _ (hC hS)

end Arithmetic.AllDegreesForm
