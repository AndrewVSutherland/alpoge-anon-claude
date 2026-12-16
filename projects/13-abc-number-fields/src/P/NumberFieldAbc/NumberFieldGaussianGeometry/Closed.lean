import P.NumberFieldAbc.NumberFieldGaussianGeometry.NumberFieldBasisFinrankActData
import P.GaloisGaussianGeometry.BaseGeometryExistence.BaseChangeHom
import P.NumberFieldAbc.NumberFieldGaussianGeometry.ExistsSubalgebraAlgebraicIndependent
import P.NumberFieldAbc.NumberFieldGaussianGeometry.PowIdentity
import P.NumberFieldAbc.NumberFieldGaussianGeometry.FinrankIdentity

namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework

theorem existsMatrixSub_3 (A : ArithmeticGaussianGeometry) (P : Nat.Primes) :
    ∃ r : NumberFieldFinrankCondition A.toGaussianGeometry (A.grpOverPrimes_2 P) (AlgebraicClosureZMod P), ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
      (t : Matrix κ ι (AlgebraicClosureZMod P)) (S : A.M.Sub ι),
      FiniteMassSubmoduleSystem.rank (M := r.res.M) ((r.red S).map (t.map fun x => x ^ (P : ℕ))) =
          FiniteMassSubmoduleSystem.rank (M := r.res.M) ((r.red S).map t) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨r, hr⟩ := existsMatrixSub_2 (K' := AlgebraicClosureZMod P)
      (resResMonotone (ZMod P) (resRed_3 A P))
  exact ⟨r, fun t S => by simpa only [ZMod.card] using hr t S⟩

noncomputable def arithmeticAllDegreesForm_60 (A : ArithmeticGaussianGeometry) (P : Nat.Primes) :
    NumberFieldFinrankCondition A.toGaussianGeometry (A.grpOverPrimes_2 P) (AlgebraicClosureZMod P) :=
  (existsMatrixSub_3 A P).choose

noncomputable def _root_.ArithmeticProofFramework.ArithmeticGaussianGeometry.resRed_7 (A : ArithmeticGaussianGeometry) : ArithmeticGaussianGeometry :=
  { A with
    res := fun P => (arithmeticAllDegreesForm_60 A P).res
    red := fun P => (arithmeticAllDegreesForm_60 A P).red
    rank_red := fun P => (arithmeticAllDegreesForm_60 A P).finrankBoundPolynomialIdentity
    red_step_F := fun P => (arithmeticAllDegreesForm_60 A P).polynomialIdentityMemResidueField
    red_act := fun P => (arithmeticAllDegreesForm_60 A P).polynomialIdentityEqFinrankBound
    red_directSum := fun P => (arithmeticAllDegreesForm_60 A P).polynomialIdentityIdentity_3
    map_red_le_and_rel_le := fun P => (arithmeticAllDegreesForm_60 A P).polynomialIdentityBound }

theorem resRed_6 (A : ArithmeticGaussianGeometry) : PrimesMatrixCondition A.resRed_7 :=
  fun P _ _ _ _ t S => (existsMatrixSub_3 A P).choose_spec t S

def _root_.ArithmeticProofFramework.ArakelovDegree.resRed_7 {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) : ArakelovDegree A.resRed_7 :=
  { d with }

theorem resRed_2 : DegCondition :=
  fun ⟨A⟩ => ⟨A.resRed_7, resRed_6 A⟩

end Arithmetic.AllDegreesForm

section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework SubmoduleSystem

section Closed
variable (T : ClosedSubmoduleSystem) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]

theorem ClosedImpl.comapSubmoduleMembership_2 {ι κ : Type} [Fintype ι] [Fintype κ] (e : κ ≃ ι) {X : T.Sub κ}
    (hX : X ∈ T.C κ) : X.comap (selImpl ℤ e) ∈ T.C ι := by
  classical
  rw [← Sub.comapSubmoduleIdentity (selEqOne e) (by simpa using selEqOne e.symm)]
  exact T.map_mem_C _ X hX

def sublatticeSub_10 (ι : Type) [Fintype ι] : Sublattice ((T.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent n).Sub ι) where
  carrier := {A | flat A ∈ T.C (ι × n)}
  supClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_sup]
    exact (T.C _).supClosed hA hB
  infClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_inf]
    exact (T.C _).infClosed hA hB

def subInProof_165 (t : ℝ) {ι : Type} [Fintype ι] (A : (T.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent n).Sub ι) : (T.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent n).Sub ι :=
  flat.symm (T.scale t (flat A))

variable {ι κ : Type} [Fintype ι] [Fintype κ]

omit [DecidableEq n] [Nonempty n] in
theorem sublatticeSubIffFlat_2 {A : (T.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent n).Sub ι} : A ∈ sublatticeSub_10 T n ι ↔ flat A ∈ T.C (ι × n) := Iff.rfl

omit [DecidableEq n] [Nonempty n] in
theorem flatIdentity_12 (t : ℝ) (A : (T.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent n).Sub ι) : flat (subInProof_165 T n t A) =
    T.scale t (flat A) :=
  flat.apply_symm_apply _

omit [DecidableEq n] [Nonempty n] in
theorem flatIdentity_16 (t : ℝ) (ι : Type) [Fintype ι] :
    flat (subInProof_165 T n t ((subInProof_106 n T.o).pow ι)) = T.scale t (T.o.pow (ι × n)) := by
  rw [flatIdentity_12, flatIdentity_8]

omit [DecidableEq n] [Nonempty n] in
theorem sublatticeSubBound_2 (ι : Type) [Fintype ι] : sublatticeSub_5 T.toLatticeSystem n ι ≤ sublatticeSub_10 T n ι :=
  fun _ hA => T.L_le_C _ hA

omit [DecidableEq n] [Nonempty n] in
theorem botMemSublatticeSub (ι : Type) [Fintype ι] : ⊥ ∈ sublatticeSub_10 T n ι := by
  rw [sublatticeSubIffFlat_2, OrderIso.map_bot]
  exact T.bot_mem' _

omit [DecidableEq n] [Nonempty n] in
theorem sublatticeSubMembership_4 (t : Matrix κ ι ℤ) (A : (T.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent n).Sub ι) (hA : A ∈ sublatticeSub_10 T n ι) :
    A.map t ∈ sublatticeSub_10 T n κ := by
  rw [sublatticeSubIffFlat_2, flat_map]
  exact T.map_mem_C _ _ hA

omit [DecidableEq n] [Nonempty n] in
theorem comapSubmoduleMemSublatticeSub_2 (t : Matrix κ ι ℤ) (A : (T.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent n).Sub ι) (hA : A ∈ sublatticeSub_10 T n ι)
    (B : (T.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent n).Sub κ) (hB : B ∈ sublatticeSub_10 T n κ) : A ⊓ B.comap t ∈ sublatticeSub_10 T n ι := by
  rw [sublatticeSubIffFlat_2, OrderIso.map_inf, flatIdentity_2]
  exact T.inf_comap_mem_C _ _ hA _ hB

omit [DecidableEq n] [Nonempty n] in
theorem directSumSubmodulesMemSublattice (A : (T.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent n).Sub ι) (hA : A ∈ sublatticeSub_10 T n ι)
    (B : (T.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent n).Sub κ)
    (hB : B ∈ sublatticeSub_10 T n κ) : A.directSum B ∈ sublatticeSub_10 T n (ι ⊕ κ) := by
  rw [sublatticeSubIffFlat_2, flatIdentity_4]
  exact ClosedImpl.comapSubmoduleMembership_2 T _ (T.directSum_mem_C _ hA _ hB)

omit [DecidableEq n] [Nonempty n] in
theorem sublatticeSubMembership_10 (t : ℝ) (A : (T.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent n).Sub ι) (hA : A ∈ sublatticeSub_10 T n ι) :
    subInProof_165 T n t A ∈ sublatticeSub_10 T n ι := by
  rw [sublatticeSubIffFlat_2, flatIdentity_12]
  exact T.scale_mem_C t _ hA

omit [DecidableEq n] [Nonempty n] in
theorem flatInjectiveEq (t : ℝ) (A : sublatticeSub_5 T.toLatticeSystem n ι) :
    subInProof_165 T n t A.1 = (sublatticeSub_7 T.toLatticeSystem n (-t) ι A).1 := flat.injective <| by
  rw [flatIdentity_12, flatEqShift]
  exact T.scale_eq_shift_neg t ⟨flat A.1, A.2⟩

omit [DecidableEq n] [Nonempty n] in
theorem aBound_12 (t : ℝ) (ht : 0 ≤ t) (A : (T.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent n).Sub ι) (hA : A ∈ sublatticeSub_10 T n ι) :
    subInProof_165 T n t A ≤ A := by
  rw [← flat.le_iff_le, flatIdentity_12]
  exact T.scale_le t ht _ hA

omit [DecidableEq n] [Nonempty n] in
theorem subIdentity_150 (t φ : ℝ) (A : (T.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent n).Sub ι) (hA : A ∈ sublatticeSub_10 T n ι) :
    subInProof_165 T n t A ⊔ subInProof_165 T n φ ((subInProof_106 n T.o).pow ι) =
      subInProof_165 T n t (A ⊔ subInProof_165 T n (φ - t) ((subInProof_106 n T.o).pow ι)) := flat.injective <| by
  rw [OrderIso.map_sup, flatIdentity_12, flatIdentity_16, flatIdentity_12, OrderIso.map_sup,
      flatIdentity_16]
  exact T.scale_sup_scale t φ _ hA

omit [DecidableEq n] [Nonempty n] in
theorem orderIsoMapSupMem (φ : ℝ) (A : (T.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent n).Sub ι) (hA : A ∈ sublatticeSub_10 T n ι) :
    A ⊔ subInProof_165 T n φ ((subInProof_106 n T.o).pow ι) ∈ sublatticeSub_5 T.toLatticeSystem n ι := by
  rw [sublatticeSubIffFlat, OrderIso.map_sup, flatIdentity_16]
  exact T.sup_scale_mem_L φ _ hA

omit [DecidableEq n] [Nonempty n] in
theorem orderIsoMapSupEq_2 (A : (T.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent n).Sub ι) (hA : A ∈ sublatticeSub_10 T n ι)
    (B : (T.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent n).Sub ι)
    (hB : B ∈ sublatticeSub_10 T n ι) : relFlat T.toCompleteMeasuredSubmoduleSystem n A B = ⨆ φ : ℕ, relFlat T.toCompleteMeasuredSubmoduleSystem n
      (A ⊔ B ⊔ subInProof_165 T n φ ((subInProof_106 n T.o).pow ι))
          (B ⊔ subInProof_165 T n φ ((subInProof_106 n T.o).pow ι)) := by
  simp only [relFlat, OrderIso.map_sup, flatIdentity_16]
  rw [← ENNReal.iSup_div, T.rel_eq_iSup_rel_sup_scale _ hA _ hB]

omit [DecidableEq n] [Nonempty n] in
theorem existsSublatticeSub (A : ℕ → (T.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent n).Sub ι) (hA : ∀ k, A k ∈ sublatticeSub_5 T.toLatticeSystem n ι)
    (h : ∀ k, A k = A (k + 1) ⊔ subInProof_165 T n k ((subInProof_106 n T.o).pow ι)) :
    ∃ B ∈ sublatticeSub_10 T n ι, ∀ k : ℕ, B ⊔ subInProof_165 T n k ((subInProof_106 n T.o).pow ι) = A k := by
  obtain ⟨B, hB, hk⟩ := T.limit (fun k => flat (A k)) hA fun k => by
    rw [h k, OrderIso.map_sup, flatIdentity_16]
  refine ⟨flat.symm B, by rw [sublatticeSubIffFlat_2, OrderIso.apply_symm_apply]; exact hB, fun k =>
      flat.injective ?_⟩
  rw [OrderIso.map_sup, OrderIso.apply_symm_apply, flatIdentity_16]
  exact hk k

omit [DecidableEq n] in
theorem tendstoGtAtTop_78 (A : (T.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent n).Sub ι) (hA : A ∈ sublatticeSub_5 T.toLatticeSystem n ι) :
    Tendsto (fun φ : ℝ => relFlat T.toCompleteMeasuredSubmoduleSystem n A (subInProof_165 T n (-φ) ((subInProof_106 n T.o).pow ι)) +
      relFlat T.toCompleteMeasuredSubmoduleSystem n (subInProof_165 T n φ ((subInProof_106 n T.o).pow ι)) A) atTop (𝓝 0) := by
  simp only [relFlat, flatIdentity_16, ← ENNReal.add_div]
  exact (tendstoIff (n := n)).2 (T.tails _ hA)

def ClosedImpl.existsSubalgebraAlgebraicIndependent : ClosedSubmoduleSystem where
  toLatticeSystem := SubSublatticeFinMapMemData.existsSubalgebraAlgebraicIndependent T.toLatticeSystem n
  C := sublatticeSub_10 T n
  L_le_C := sublatticeSubBound_2 T n
  bot_mem' := botMemSublatticeSub T n
  map_mem_C := fun {_ _} [_] [_] t A hA => sublatticeSubMembership_4 T n t A hA
  inf_comap_mem_C := fun {_ _} [_] [_] t A hA B hB => comapSubmoduleMemSublatticeSub_2 T n t A hA B hB
  directSum_mem_C := fun {_ _} [_] [_] A hA B hB => directSumSubmodulesMemSublattice T n A hA B hB
  scale := subInProof_165 T n
  scale_mem_C := fun t {_} [_] A hA => sublatticeSubMembership_10 T n t A hA
  scale_eq_shift_neg := fun t {_} [_] A => flatInjectiveEq T n t A
  scale_le := fun t ht {_} [_] A hA => aBound_12 T n t ht A hA
  scale_sup_scale := fun t φ {_} [_] A hA => subIdentity_150 T n t φ A hA
  sup_scale_mem_L := fun φ {_} [_] A hA => orderIsoMapSupMem T n φ A hA
  rel_eq_iSup_rel_sup_scale := fun {_} [_] A hA B hB => orderIsoMapSupEq_2 T n A hA B hB
  limit := fun {_} [_] A hA h => existsSublatticeSub T n A hA h
  tails := fun {_} [_] A hA => tendstoGtAtTop_78 T n A hA

def ClosedImpl.closedInProof_21 : ClosedSubMatrixActData T (ClosedImpl.existsSubalgebraAlgebraicIndependent T n) n where
  e _ _ := flat
  map t S := by rw [matrixIdentity_281]; exact flat_map t S
  comap t S := by rw [matrixIdentity_281]; exact flatIdentity_2 t S
  rel S S' := cardEqA_2 _
  o ι _ := flatIdentity_8 ι
  mem _ := Iff.rfl
  finrankEqSubmodule t _ _ S := flatIdentity_12 T n t S
end Closed

theorem closedClosed : ClosedCondition_3 := fun T n _ _ _ => ⟨ClosedImpl.existsSubalgebraAlgebraicIndependent T n, ⟨ClosedImpl.closedInProof_21 T n⟩⟩

end Arithmetic.AllDegreesForm

end

end

section

open ArithmeticProofFramework
open scoped ENNReal

namespace Arithmetic.AllDegreesForm

private theorem selInProof {ι κ : Type} (n : Type) [DecidableEq n] (f : κ → ι) :
    matrixInProof_109 n (selImpl ℤ f) = selImpl ℤ (Prod.map f id : κ × n → ι × n) := by
  classical
  ext k i
  obtain ⟨k, j⟩ := k
  obtain ⟨i, j'⟩ := i
  by_cases hj : j = j' <;> by_cases hi : i =
      f k <;> simp [matrixInProof_109, selImpl, Prod.ext_iff, hj, hi, eq_comm]

private theorem comapSubmoduleEqDirectSum_2 {M : SubmoduleSystem ℤ} {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n]
    [DecidableEq n] (X : M.Sub (ι × n)) (Y : M.Sub (κ × n)) :
    X.comap (matrixInProof_109 n (selImpl ℤ Sum.inl)) ⊓ Y.comap (matrixInProof_109 n (selImpl ℤ Sum.inr)) =
      (X.directSum Y).map (selImpl ℤ (Equiv.sumProdDistrib ι κ n)) := by
  rw [selInProof, selInProof]
  ext y
  simp only [SubmoduleSystem.Sub.subMatrixEq, Submodule.mem_inf, SubmoduleSystem.Sub.comapSubmoduleIff_2, SubmoduleSystem.Sub.selIff,
      SubmoduleSystem.Sub.directSumSubmodulesIffInl]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨y ∘ (Equiv.sumProdDistrib ι κ n).symm, ⟨h1, h2⟩, funext fun p => by simp⟩
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact ⟨h1, h2⟩

section Power
variable {T T' : ClosedSubmoduleSystem} {n : Type} [Fintype n] [DecidableEq n] (h : ClosedSubMatrixActData T T' n)
  (a : T.Action (renamingGroup MixedAlphabetIndex))

private def subInProof_169 (g : renamingGroup MixedAlphabetIndex) {ι : Type} [Fintype ι] (S : T'.Sub ι) : T'.Sub ι :=
  (h.e ι).symm (a.app g (h.e ι S))

private theorem appIdentity_51 (g : renamingGroup MixedAlphabetIndex) {ι : Type} [Fintype ι] (S : T'.Sub ι) :
    h.e ι (subInProof_169 h a g S) = a.app g (h.e ι S) :=
  (h.e ι).apply_symm_apply _

private theorem directSumSubmodulesEqEquiv {ι κ : Type} [Fintype ι] [Fintype κ] (S : T'.Sub ι) (B : T'.Sub κ) :
    h.e (ι ⊕ κ) (S.directSum B) = ((h.e ι S).directSum (h.e κ B)).map
        (selImpl ℤ (Equiv.sumProdDistrib ι κ n)) := by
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

end

namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework NumberField Module modularFormCard

section
variable {A : ArithmeticGaussianGeometry} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : NumberFieldBasisFinrankActData A.toGaussianGeometry 𝔽 ω) {ι : Type} [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι)

private theorem valueEqZero_787 (p : Nat.Primes) {x : 𝓞 𝔽} {m : ℤ} (hx : x ≠ 0) (hm : m ≠ 0)
    (hpmImpl : ¬ ((p : ℕ) : ℤ) ∣ m) (hxm : x ∣ (m : 𝓞 𝔽)) :
        A.localImageDefectENNReal p (matrixInProof_293 ω ι x) (E.st.e ι S) = 0 := by
  obtain ⟨y, hy⟩ := hxm
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [mul_zero, Int.cast_eq_zero] at hy
    exact hm hy
  have h := mulEqAdd_20 E S p hx hy0
  rw [← hy, eNNRealIdentity_6 E S p hm, padicValInt.eq_zero_of_not_dvd hpmImpl] at h
  simp only [Nat.cast_zero, zero_mul, ENNReal.ofReal_zero] at h
  exact (add_eq_zero.1 h.symm).1

private theorem powEqMul_36 (p : Nat.Primes) {x : 𝓞 𝔽} (hx : x ≠ 0) (k : ℕ) :
    A.localImageDefectENNReal p (matrixInProof_293 ω ι (x ^ k)) (E.st.e ι S) =
        k * A.localImageDefectENNReal p (matrixInProof_293 ω ι x) (E.st.e ι S) := by
  induction k with
  | zero =>
    have h := eNNRealIdentity_6 E S p (q := 1) one_ne_zero
    simpa using h
  | succ k ih =>
    rw [pow_succ, mulEqAdd_20 E S p (pow_ne_zero k hx) hx, ih]
    push_cast
    ring
end

theorem charPrime : ArithmeticAllDegreesFormCondition_48 := by
  intro char uniformMordellCountSharpEqRoot A 𝔽 _ _ ω E ℓ ι _ _ S a hS ha
  show A.localImageDefectENNReal ℓ (matrixInProof_293 ω ι a) (E.st.e ι S) = _
  have hw : A.IsStepGenerated (E.st.e ι S) := (uniformMordellCountSharpEqRoot A 𝔽 ω E).1 ι S hS
  have hℓ : (ℓ : ℕ).Prime := ℓ.2
  have : Fact (ℓ : ℕ).Prime := ⟨hℓ⟩
  have hd0Impl : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast Module.finrank_pos
  have hLogEqLogPos_8 : 0 < Real.log (ℓ : ℕ) := Real.log_pos (by exact_mod_cast hℓ.one_lt)
  obtain ⟨h, M, α, β, m, hh, hab, hα, hm, hMem_24, hβ⟩ := powIdentity_101 (ℓ : ℕ) hℓ ha
  have hα0 : α ≠ 0 := by
    rintro rfl
    exact pow_ne_zero h ha (by rw [hab, zero_mul])
  have filterInProof_54 : β ≠ 0 := by
    rintro rfl
    exact pow_ne_zero h ha (by rw [hab, mul_zero])
  have tβ := valueEqZero_787 E S ℓ filterInProof_54 hm hMem_24 hβ
  have hPowNePowNeZero_5 : ((ℓ : ℕ) : ℤ) ^ M ≠ 0 := pow_ne_zero _ (by exact_mod_cast hℓ.ne_zero)
  have hMMembership : α ∣ ((((ℓ : ℕ) : ℤ) ^ M : ℤ) : 𝓞 𝔽) := by
    push_cast
    exact hα
  have tα : ∀ p : Nat.Primes, p ≠ ℓ → A.localImageDefectENNReal p (matrixInProof_293 ω ι α) (E.st.e ι S) = 0 := by
    intro p hp
    refine valueEqZero_787 E S p hα0 hPowNePowNeZero_5 ?_ hMMembership
    intro hdvd
    have h' : (p : ℕ) ∣ (ℓ : ℕ) ^ M := by exact_mod_cast hdvd
    exact hp (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 hℓ).1 (p.2.dvd_of_dvd_pow h')))
  have hNormEqBy_20 : Algebra.norm ℤ α ∣ ((ℓ : ℕ) : ℤ) ^ (M * finrank ℚ 𝔽) := by
    obtain ⟨γ, hγ⟩ := hMMembership
    refine ⟨Algebra.norm ℤ γ, ?_⟩
    rw [← map_mul, ← hγ, ← eq_intCast (algebraMap ℤ (𝓞 𝔽)), Algebra.norm_algebraMap,
        RingOfIntegers.rank,
      pow_mul]
  have hNormEqBy_23 : (Algebra.norm ℤ α).natAbs ∣ (ℓ : ℕ) ^ (M * finrank ℚ 𝔽) := by
    have := Int.natAbs_dvd_natAbs.2 hNormEqBy_20
    rwa [Int.natAbs_pow, Int.natAbs_natCast] at this
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hℓ).1 hNormEqBy_23
  have hElimEqWithZero : padicValInt (ℓ : ℕ) (Algebra.norm ℤ α) = j := by
    rw [padicValInt, hj, padicValNat.prime_pow]
  have hNormEqPow_2 : |((Algebra.norm ℤ α : ℤ) : ℝ)| = ((ℓ : ℕ) : ℝ) ^ j := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, hj]
    push_cast
    rfl
  have hLogIdentity_40 : normFinrank α = j * Real.log (ℓ : ℕ) / finrank ℚ 𝔽 := by
    rw [normFinrank, intLogHeight, hNormEqPow_2, max_eq_right (one_le_pow₀ (by exact_mod_cast hℓ.one_lt.le)),
        Real.log_pow]
  have hτ := finrankIdentity_17 E S char hw hα0
  rw [ArithmeticGaussianGeometry.globalImageDefect, tsum_eq_single ℓ (fun p
      hp => by rw [ArithmeticGaussianGeometry.toRealIdentity, tα p hp, ENNReal.toReal_zero, mul_zero]),
    ArithmeticGaussianGeometry.toRealIdentity, hLogIdentity_40] at hτ
  have hα' : (A.localImageDefectENNReal ℓ (matrixInProof_293 ω ι α) (E.st.e ι S)).toReal = j * FiniteMassSubmoduleSystem.rank S := by
    field_simp at hτ
    nlinarith [hτ]
  have hpowImpl := powEqMul_36 E S ℓ ha h
  rw [hab, mulEqAdd_20 E S ℓ hα0 filterInProof_54, tβ, add_zero] at hpowImpl
  have hRealEqTrue : (h : ℝ) * (A.localImageDefectENNReal ℓ (matrixInProof_293 ω ι a) (E.st.e ι S)).toReal = j * FiniteMassSubmoduleSystem.rank S := by
    rw [← hα', hpowImpl, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have hMulMemO : ¬ ((ℓ : ℕ) : ℤ) ∣ Algebra.norm ℤ β := by
    intro hdvd
    obtain ⟨γ, hγ⟩ := hβ
    have h1 : Algebra.norm ℤ β ∣ m ^ finrank ℚ 𝔽 := by
      refine ⟨Algebra.norm ℤ γ, ?_⟩
      rw [← map_mul, ← hγ, ← eq_intCast (algebraMap ℤ (𝓞 𝔽)), Algebra.norm_algebraMap,
          RingOfIntegers.rank]
    exact hMem_24 ((Nat.prime_iff_prime_int.mp hℓ).dvd_of_dvd_pow (hdvd.trans h1))
  have hNormNeNormNeZeroIff : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have hvImpl : h * padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) = j := by
    have e := congrArg (fun z => padicValInt (ℓ : ℕ) (Algebra.norm ℤ z)) hab
    simp only [map_mul, map_pow] at e
    rw [padicValInt.mul (Algebra.norm_ne_zero_iff.2 hα0) (Algebra.norm_ne_zero_iff.2 filterInProof_54), hElimEqWithZero,
      padicValInt.eq_zero_of_not_dvd hMulMemO, add_zero, padicValInt, Int.natAbs_pow,
      padicValNat.pow] at e
    rw [← e]
    rfl
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have key : (A.localImageDefectENNReal ℓ (matrixInProof_293 ω ι a) (E.st.e ι S)).toReal =
      padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) * FiniteMassSubmoduleSystem.rank S := by
    have hv' : (h : ℝ) * padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) = j := by exact_mod_cast hvImpl
    apply mul_left_cancel₀ hh'.ne'
    rw [hRealEqTrue, ← hv']
    ring
  rw [← key, ENNReal.ofReal_toReal (topDistinct E S hw ℓ a)]

end Arithmetic.AllDegreesForm
