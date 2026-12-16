module
public import P.MetricUltralimits.UltraproductsAndIdempotents.FoundationsLemmas
import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.Length
import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SIdentity
import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.DirectSumSubmodules

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false
universe u

abbrev intMatrixCast (R : Type) [CommRing R] {ι κ : Type} (t : Matrix κ ι ℤ) : Matrix κ ι R := t.map (↑)

def ValuationSubringFintyCondition {R : Type} [CommRing R] {ρ κ : Type} [Fintype κ] (v : Matrix ρ κ R) : Prop :=
  ∃ s : Matrix κ ρ R, ∀ j j', (v * s) j j' = open Classical in if j = j' then 1 else 0

private theorem matrixIff_26 {R : Type} [CommRing R] {ρ κ : Type} [Fintype κ] [DecidableEq ρ]
    {v : Matrix ρ κ R} : ValuationSubringFintyCondition v ↔ ∃ s : Matrix κ ρ R, v * s = 1 := by
  refine exists_congr fun s => ⟨fun h => Matrix.ext fun j j' => ?_, fun h j j' => ?_⟩ <;>
    simp only [h, Matrix.one_apply] <;> split_ifs <;> rfl

private theorem surjectiveIff_4 {R : Type} [CommRing R] {ρ κ : Type} [Fintype ρ] [Fintype κ]
    {v : Matrix ρ κ R} : ValuationSubringFintyCondition v ↔ Function.Surjective (arithmeticAction R v) := by
  classical
  rw [matrixIff_26]
  refine ⟨fun ⟨s, hs⟩ y => ⟨arithmeticAction R s y, by rw [arithmeticActionIdentity_4, hs, arithmeticActionEqEval]⟩, fun h => ?_⟩
  choose x hx using fun j : ρ => h (Pi.single j 1)
  refine ⟨Matrix.of fun i j => x j i, Matrix.ext fun j j' => ?_⟩
  simpa [Matrix.mul_apply, arithmeticActionEqSum, Pi.single_apply, Matrix.one_apply] using congrFun (hx j') j

private theorem ValuationSubringFintyCondition.detNeZero_2 {R : Type} [CommRing R] {ρ κ : Type} [Fintype κ] {t : Matrix ρ (Unit × κ) R}
    (h : ValuationSubringFintyCondition t) : ValuationSubringFintyCondition (Matrix.of fun r j => t r ((), j)) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨Matrix.of fun j r => s ((), j) r, fun j j' => Eq.trans ?_ (hs j j')⟩
  change ∑ i, t j ((), i) * s ((), i) j' = ∑ q, t j q * s q j'
  rw [Fintype.sum_prod_type]; simp

private theorem ValuationSubringFintyCondition.logHeightLeFinrank_3 {R : Type} [CommRing R] {ρ ρ' κ : Type} [Fintype κ]
    {k : Matrix ρ κ R} {p : Matrix ρ' κ R} (h : ValuationSubringFintyCondition (Matrix.fromRows k p)) : ValuationSubringFintyCondition k := by
  obtain ⟨s, hs⟩ := h
  refine ⟨Matrix.of fun i j => s i (.inl j), fun j j' => (hs (.inl j) (.inl j')).trans ?_⟩
  by_cases h : j = j' <;> simp [h]

namespace SubmoduleSystem
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R}

def Sub.isUnitGtElim {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (U : κ → M.Sub Unit) : M.Sub ρ :=
  Finset.univ.sup fun i => Sub.columnImage (fun j => v j i) (U i)

theorem Sub.subIdentity_17 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (U : κ → M.Sub Unit) :
    Sub.isUnitGtElim v U = (Sub.pi U).map fun j (p : Unit × κ) => v j p.2 := Subtype.ext <| by
  rw [Sub.isUnitGtElim, Sub.supIdentity_2, Finset.sup_univ_eq_iSup]
  exact RelAddEdistTheory.submoduleSystemIdentity_2 v U
theorem Sub.algebraMapMemSubmodule_3 {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ] (p : Matrix ρ' ρ R)
    (v : Matrix ρ κ R) (U : κ → M.Sub Unit) : (Sub.isUnitGtElim v U).map p = Sub.isUnitGtElim (p * v) U := by
  rw [subIdentity_17, subIdentity_17]
  exact hIdentity p _ _

private theorem Sub.subIdentity_144 {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ (Unit × κ) R)
    (U : κ → M.Sub Unit) : (Sub.pi U).map t = Sub.isUnitGtElim (Matrix.of fun r j => t r ((), j)) U := by
  rw [subIdentity_17]; rfl
end SubmoduleSystem

theorem FiniteMassSubmoduleSystem.submoduleSystemIdentity_7 {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) (U : κ → M.Sub Unit) :
    (SubmoduleSystem.Sub.isUnitGtElim v U : M.Sub ρ) = ⨆ i, SubmoduleSystem.Sub.columnImage (fun j => v j i) (U i) := by
  rw [SubmoduleSystem.Sub.subIdentity_17]
  exact (FiniteMassSubmoduleSystem.submoduleSystemIdentity_2 v U).symm

inductive submoduleInProof_72 (R : Type) [CommRing R] (A : Type) : ∀ (ι : Type) [Fintype ι], Type 1
  | gen (a : A) : submoduleInProof_72 R A Unit
  | bot (ι : Type) [Fintype ι] : submoduleInProof_72 R A ι
  | inf {ι : Type} [Fintype ι] (w w' : submoduleInProof_72 R A ι) : submoduleInProof_72 R A ι
  | sup {ι : Type} [Fintype ι] (w w' : submoduleInProof_72 R A ι) : submoduleInProof_72 R A ι
  | map {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (w : submoduleInProof_72 R A ι) : submoduleInProof_72 R A κ
  | comap {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (w : submoduleInProof_72 R A κ) : submoduleInProof_72 R A ι

inductive GenDirectSumSubmodulesMatrixSubCases (R : Type) [CommRing R] (A : Type) : ∀ (ι : Type) [Fintype ι], Type 1
  | gen (a : A) : GenDirectSumSubmodulesMatrixSubCases R A Unit
  | directSumSubmodules {ι κ : Type} [Fintype ι] [Fintype κ] (e : GenDirectSumSubmodulesMatrixSubCases R A ι) (e' : GenDirectSumSubmodulesMatrixSubCases R A κ) : GenDirectSumSubmodulesMatrixSubCases R A (ι ⊕ κ)
  | map {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (h : ValuationSubringFintyCondition t) (e : GenDirectSumSubmodulesMatrixSubCases R A ι) : GenDirectSumSubmodulesMatrixSubCases R A κ
  | elimFromRows {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (e : GenDirectSumSubmodulesMatrixSubCases R A ι) (e' : GenDirectSumSubmodulesMatrixSubCases R A κ) :
      GenDirectSumSubmodulesMatrixSubCases R A ι

variable {R : Type} [CommRing R] {A : Type}

def submoduleInProof_72.eval {M : SubmoduleSystem.{u} R} (U : A → M.Sub Unit) : ∀ {ι : Type} [Fintype ι], submoduleInProof_72 R A ι → M.Sub ι
  | _, _, .gen a => U a
  | _, _, @submoduleInProof_72.bot _ _ _ _ _ => ⊥
  | _, _, @submoduleInProof_72.inf _ _ _ _ _ w w' => w.eval U ⊓ w'.eval U
  | _, _, @submoduleInProof_72.sup _ _ _ _ _ w w' => w.eval U ⊔ w'.eval U
  | _, _, @submoduleInProof_72.map _ _ _ _ _ _ _ t w => (w.eval U).map t
  | _, _, @submoduleInProof_72.comap _ _ _ _ _ _ _ t w => (w.eval U).comap t

def GenDirectSumSubmodulesMatrixSubCases.eval {M : SubmoduleSystem.{u} R} (U : A → M.Sub Unit) : ∀ {ι : Type} [Fintype ι], GenDirectSumSubmodulesMatrixSubCases R A ι → M.Sub ι
  | _, _, .gen a => U a
  | _, _, @GenDirectSumSubmodulesMatrixSubCases.directSumSubmodules _ _ _ _ _ _ _ e e' => (e.eval U).directSum (e'.eval U)
  | _, _, @GenDirectSumSubmodulesMatrixSubCases.map _ _ _ _ _ _ _ t _ e => (e.eval U).map t
  | _, _, @GenDirectSumSubmodulesMatrixSubCases.elimFromRows _ _ _ _ _ _ _ t e e' => e.eval U ⊓ (e'.eval U).comap t

theorem SubmoduleSystem.submoduleSystemIffSubmodule {M : SubmoduleSystem.{u} R} (U : A → M.Sub Unit) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    SubmoduleSystem.GeneratedBy (Set.range U) ι S ↔ ∃ w : submoduleInProof_72 R A ι, w.eval U = S := by
  refine ⟨fun h => ?_, ?_⟩
  · induction h with
    | gen hU => obtain ⟨a, rfl⟩ := hU; exact ⟨.gen a, rfl⟩
    | bot ι => exact ⟨.bot ι, rfl⟩
    | inf _ _ h h' => obtain ⟨w, rfl⟩ := h; obtain ⟨w', rfl⟩ := h'; exact ⟨.inf w w', rfl⟩
    | sup _ _ h h' => obtain ⟨w, rfl⟩ := h; obtain ⟨w', rfl⟩ := h'; exact ⟨.sup w w', rfl⟩
    | map t _ h => obtain ⟨w, rfl⟩ := h; exact ⟨.map t w, rfl⟩
    | comap t _ h => obtain ⟨w, rfl⟩ := h; exact ⟨.comap t w, rfl⟩
  · rintro ⟨w, rfl⟩
    induction w with
    | gen a => exact .gen ⟨a, rfl⟩
    | bot ι => exact .bot ι
    | inf _ _ h h' => exact .inf h h'
    | sup _ _ h h' => exact .sup h h'
    | map t _ h => exact .map t h
    | comap t _ h => exact .comap t h

open FromRowsMulFromColsEvalTheory in
private theorem submoduleInProof_72.subEqEval_5 {ι : Type} [Fintype ι] (w : submoduleInProof_72 R A ι) : ∃ d : MatrixAttributeFromColsData R (Option A) ι,
    ∀ (M : SubmoduleSystem.{u} R) (U : A → M.Sub Unit), w.eval U = d.eval fun o => o.elim ⊤ U := by
  classical
  induction w with
  | gen a => exact ⟨.gen (some a), fun M U => by simp [submoduleInProof_72.eval, MatrixAttributeFromColsData.genIdentity_9]⟩
  | bot ι => exact ⟨.numberFieldEqOne ι, fun M U => by simp [submoduleInProof_72.eval, MatrixAttributeFromColsData.evalEqBot]⟩
  | inf _ _ h h' =>
    obtain ⟨⟨d, hd⟩, ⟨d', hd'⟩⟩ := And.intro h h'
    exact ⟨d.elimFromRows 1 d', fun M U => by simp [submoduleInProof_72.eval, MatrixAttributeFromColsData.evalIdentity_123, hd, hd']⟩
  | sup _ _ h h' =>
    obtain ⟨⟨d, hd⟩, ⟨d', hd'⟩⟩ := And.intro h h'
    exact ⟨d.submoduleEqTop d', fun M U => by simp [submoduleInProof_72.eval, MatrixAttributeFromColsData.evalIdentity_23, hd, hd']⟩
  | map t _ h =>
    obtain ⟨d, hd⟩ := h
    exact ⟨d.map t, fun M U => by simp [submoduleInProof_72.eval, MatrixAttributeFromColsData.evalIdentity_17, hd]⟩
  | comap t _ h =>
    obtain ⟨d, hd⟩ := h
    exact ⟨(MatrixAttributeFromColsData.pow none _).elimFromRows t d, fun M U => by
      simp [submoduleInProof_72.eval, MatrixAttributeFromColsData.evalIdentity_123, MatrixAttributeFromColsData.evalIdentity_100, hd]⟩

open FromRowsMulFromColsEvalTheory in
private theorem GenDirectSumSubmodulesMatrixSubCases.subEqEval_5 {ι : Type} [Fintype ι] (e : GenDirectSumSubmodulesMatrixSubCases R A ι) : ∃ d : MatrixAttributeFromColsData R A ι, d.ValuationSubringFintyCondition ∧
    ∀ (M : SubmoduleSystem.{u} R) (U : A → M.Sub Unit), e.eval U = d.eval U := by
  induction e with
  | gen a => exact ⟨.gen a, MatrixAttributeFromColsData.genInProof_7 a, fun M U => by simp [GenDirectSumSubmodulesMatrixSubCases.eval, MatrixAttributeFromColsData.genIdentity_9]⟩
  | directSumSubmodules _ _ h h' =>
    obtain ⟨⟨d, o, hd⟩, ⟨d', o', hd'⟩⟩ := And.intro h h'
    exact ⟨d.directSumSubmodules d', o.directSumSubmodules o', fun M U => by simp [GenDirectSumSubmodulesMatrixSubCases.eval, MatrixAttributeFromColsData.directSumSubmodulesEqEval, hd, hd']⟩
  | map t ht _ h =>
    obtain ⟨d, o, hd⟩ := h
    exact ⟨d.map t, o.map (surjectiveIff_4.1 ht), fun M U => by
      simp [GenDirectSumSubmodulesMatrixSubCases.eval, MatrixAttributeFromColsData.evalIdentity_17, hd]⟩
  | elimFromRows t _ _ h h' =>
    obtain ⟨⟨d, o, hd⟩, ⟨d', o', hd'⟩⟩ := And.intro h h'
    exact ⟨d.elimFromRows t d', o.elimFromRows t o', fun M U => by
      simp [GenDirectSumSubmodulesMatrixSubCases.eval, MatrixAttributeFromColsData.evalIdentity_123, hd, hd']⟩

theorem submoduleInProof_72.subEqSubmoduleSystem {ι : Type} [Fintype ι] (w : submoduleInProof_72 R A ι) :
    ∃ (n m : ℕ) (a : Fin n → Option A) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      ∀ (M : SubmoduleSystem.{u} R) (U : A → M.Sub Unit),
        w.eval U = (SubmoduleSystem.Sub.pi (fun j => (a j).elim ⊤ U) ⊓ SubmoduleSystem.Sub.comap k ⊥).map p := by
  obtain ⟨d, hd⟩ := submoduleInProof_72.subEqEval_5.{u} w
  obtain ⟨n, m, a, k, p, -, h⟩ := FromRowsMulFromColsEvalTheory.MatrixAttributeFromColsData.subIdentity_9.{u} d
  exact ⟨n, m, a, k, p, fun M U => (hd M U).trans (h M _)⟩
theorem GenDirectSumSubmodulesMatrixSubCases.subEqSubmoduleSystem {ι : Type} [Fintype ι] (e : GenDirectSumSubmodulesMatrixSubCases R A ι) :
    ∃ (n m : ℕ) (a : Fin n → A) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      ValuationSubringFintyCondition (Matrix.fromRows k p) ∧ ∀ (M : SubmoduleSystem.{u} R) (U : A → M.Sub Unit),
        e.eval U = (SubmoduleSystem.Sub.pi (fun j => U (a j)) ⊓ SubmoduleSystem.Sub.comap k ⊥).map p := by
  obtain ⟨d, hd, he⟩ := GenDirectSumSubmodulesMatrixSubCases.subEqEval_5.{u} e
  obtain ⟨n, m, a, k, p, ho, h⟩ := FromRowsMulFromColsEvalTheory.MatrixAttributeFromColsData.subIdentity_9.{u} d
  exact ⟨n, m, a, k, p, surjectiveIff_4.2 (ho hd), fun M U => (he M U).trans (h M U)⟩

theorem submoduleInProof_72.existsMatrixSub {ι : Type} [Fintype ι] (w : submoduleInProof_72 R A ι) :
    ∃ (n m : ℕ) (a : Fin n → Option A) (v : Matrix (Fin m ⊕ ι) (Fin n) R) (v' : Matrix (Fin m) (Fin n) R),
      ∀ (M : FiniteMassSubmoduleSystem.{u} R) (U : A → M.Sub Unit), FiniteMassSubmoduleSystem.rank (M := M) (w.eval U) =
        FiniteMassSubmoduleSystem.rank (M := M) (SubmoduleSystem.Sub.isUnitGtElim v fun j => (a j).elim ⊤ U) -
          FiniteMassSubmoduleSystem.rank (M := M) (SubmoduleSystem.Sub.isUnitGtElim v' fun j => (a j).elim ⊤ U) := by
  obtain ⟨n, m, a, k, p, h⟩ := submoduleInProof_72.subEqSubmoduleSystem.{u} w
  refine ⟨n, m, a, Matrix.of fun r j => Matrix.fromRows k p r ((), j),
    Matrix.of fun r j => k r ((), j), fun M U => ?_⟩
  rw [h M.toSubmoduleSystem U, FromRowsMulFromColsEvalTheory.subEqMatrix, SubmoduleSystem.Sub.subIdentity_144, SubmoduleSystem.Sub.subIdentity_144]
theorem submoduleInProof_72.tendstoGt_9 {I : Type*} (l : Filter I) (M : I → FiniteMassSubmoduleSystem.{u} R) (U : ∀ i, A → (M i).Sub Unit)
    (N : FiniteMassSubmoduleSystem.{u} R) (V : A → N.Sub Unit)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (a : κ → Option A),
      Tendsto (fun i => FiniteMassSubmoduleSystem.rank (M := M i) (SubmoduleSystem.Sub.isUnitGtElim v fun j => (a j).elim ⊤ (U i))) l
        (𝓝 (FiniteMassSubmoduleSystem.rank (M := N) (SubmoduleSystem.Sub.isUnitGtElim v fun j => (a j).elim ⊤ V))))
    {ι : Type} [Fintype ι] (w : submoduleInProof_72 R A ι) :
    Tendsto (fun i => FiniteMassSubmoduleSystem.rank (M := M i) (w.eval (U i))) l (𝓝 (FiniteMassSubmoduleSystem.rank (M := N) (w.eval V))) := by
  obtain ⟨n, m, a, v, v', e⟩ := submoduleInProof_72.existsMatrixSub.{u} w
  simp only [e]
  exact (h v a).sub (h v' a)

private theorem addBound_156 {L : Type*} [Lattice L] [RealValuedLattice L] (a a' b b' : L) :
    RealValuedLattice.rankDistance (a ⊓ b) (a' ⊓ b') ≤ RealValuedLattice.rankDistance a a' + RealValuedLattice.rankDistance b b' := by
  have h := RealValuedLattice.relIdentityAddLeAddLe b b' a'
  rw [inf_comm b, inf_comm b'] at h
  linarith [RealValuedLattice.relBound_4 (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), RealValuedLattice.relIdentityAddLeAddLe a a' b]
private theorem addBound_200 {L : Type*} [Lattice L] [RealValuedLattice L] (a a' b b' : L) :
    RealValuedLattice.rankDistance (a ⊔ b) (a' ⊔ b') ≤ RealValuedLattice.rankDistance a a' + RealValuedLattice.rankDistance b b' := by
  have h := RealValuedLattice.relIdentityAddLeAddLe_2 b b' a'
  rw [sup_comm b, sup_comm b'] at h
  linarith [RealValuedLattice.relBound_4 (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), RealValuedLattice.relIdentityAddLeAddLe_2 a a' b]

theorem submoduleInProof_72.existsSub_6 {ι : Type} [Fintype ι] (w : submoduleInProof_72 R A ι) : ∃ (l : List A), ∀ (M : FiniteMassSubmoduleSystem.{u} R)
    (U V : A → M.Sub Unit), RealValuedLattice.rankDistance (L := M.Sub ι) (w.eval U) (w.eval V) ≤
      (l.map fun a => RealValuedLattice.rankDistance (U a) (V a)).sum := by
  induction w with
  | gen a => exact ⟨[a], fun M U V => by simp [submoduleInProof_72.eval]⟩
  | bot ι => exact ⟨[], fun M U V => by simp [submoduleInProof_72.eval, RealValuedLattice.valueEqZero_30]⟩
  | inf _ _ h h' =>
    obtain ⟨⟨l, hl⟩, ⟨l', hl'⟩⟩ := And.intro h h'
    exact ⟨l ++ l', fun M U V => by
      rw [List.map_append, List.sum_append]
      exact (addBound_156 _ _ _ _).trans (add_le_add (hl M U V) (hl' M U V))⟩
  | sup _ _ h h' =>
    obtain ⟨⟨l, hl⟩, ⟨l', hl'⟩⟩ := And.intro h h'
    exact ⟨l ++ l', fun M U V => by
      rw [List.map_append, List.sum_append]
      exact (addBound_200 _ _ _ _).trans (add_le_add (hl M U V) (hl' M U V))⟩
  | map t _ h =>
    obtain ⟨l, hl⟩ := h
    exact ⟨l, fun M U V => (FiniteMassSubmoduleSystem.subBound_7 t _ _).trans (hl M U V)⟩
  | comap t _ h =>
    obtain ⟨l, hl⟩ := h
    exact ⟨l, fun M U V => (FiniteMassSubmoduleSystem.comapSubmoduleBound t _ _).trans (hl M U V)⟩
theorem subEqSubmoduleSystem_3 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) :
    ∃ v' : Matrix ρ κ ℤ, ∀ (M : SubmoduleSystem.{u} ℚ) (U : κ → M.Sub Unit), SubmoduleSystem.Sub.isUnitGtElim v U = SubmoduleSystem.Sub.isUnitGtElim (intMatrixCast ℚ v') U := by
  have hz : ∀ j i, ∃ z : ℤ, (z : ℚ) = (∏ j', ((v j' i).den : ℚ)) * v j i := fun j i => by
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun j' => (v j' i).den) (Finset.mem_univ j)
    refine ⟨c * (v j i).num, ?_⟩
    rw [← Nat.cast_prod, hc]
    push_cast
    linear_combination (-(c : ℚ)) * Rat.mul_den_eq_num (v j i)
  choose z hz using hz
  refine ⟨Matrix.of z, fun M U => Finset.sup_congr rfl fun i _ => ?_⟩
  have hd : IsUnit (∏ j', ((v j' i).den : ℚ)) :=
    isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun j _ => Nat.cast_ne_zero.2 (v j i).den_nz)
  rw [SubmoduleSystem.Sub.columnImage, SubmoduleSystem.Sub.columnImage, ← SubmoduleSystem.Sub.smulMemMapSmulEq hd]
  congr 1; ext j u; simp [hz]

namespace LatticeSystem
variable (N : LatticeSystem.{u} R)
private theorem matrixIffMapMemMem {ι κ : Type} [Fintype ι] [Fintype κ] {t : Matrix κ ι R} (h : ValuationSubringFintyCondition t)
    {S : N.toSubmoduleSystem.Sub ι} (hS : S ∈ N.L ι) : S.map t ∈ N.L κ := by
  classical
  obtain ⟨s, hs⟩ := matrixIff_26.1 h
  exact (N.map_mem' t s hs).1 S hS
theorem evalBoundInProof_2 {U : A → N.toSubmoduleSystem.Sub Unit} (hU : ∀ a, U a ∈ N.L Unit) {ι : Type} [Fintype ι]
    (e : GenDirectSumSubmodulesMatrixSubCases R A ι) : e.eval U ∈ N.L ι := by
  induction e with
  | gen a => exact hU a
  | directSumSubmodules _ _ h h' => exact N.directSum_mem _ h _ h'
  | map t ht _ h => exact matrixIffMapMemMem N ht h
  | elimFromRows t _ _ h h' => exact N.inf_comap_mem t _ h _ h'
theorem submoduleSystemMembership {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ R} (hvImpl : ValuationSubringFintyCondition v)
    {U : κ → N.toSubmoduleSystem.Sub Unit} (hU : ∀ i, U i ∈ N.L Unit) : SubmoduleSystem.Sub.isUnitGtElim v U ∈ N.L ρ := by
  rw [SubmoduleSystem.Sub.subIdentity_17]
  refine matrixIffMapMemMem N ?_ (comapMembership hU)
  obtain ⟨s, hs⟩ := hvImpl
  refine ⟨fun p j => s p.2 j, fun j j' => Eq.trans ?_ (hs j j')⟩
  change ∑ p : Unit × κ, v j p.2 * s p.2 j' = ∑ i, v j i * s i j'
  rw [Fintype.sum_prod_type]; simp
def GeneralPositionImpl (U : A → N.toSubmoduleSystem.Sub Unit) : Prop :=
  (∀ a, U a ∈ N.L Unit) ∧ ∀ (ι : Type) [Fintype ι], ∀ S ∈ N.L ι, ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ e : GenDirectSumSubmodulesMatrixSubCases R A ι, N.rel S (e.eval U) + N.rel (e.eval U) S < ε
end LatticeSystem

theorem GenDirectSumSubmodulesMatrixSubCases.subEqIntegralIdentity {ι : Type} [Fintype ι] (e : GenDirectSumSubmodulesMatrixSubCases R A ι) :
    ∃ (n m : ℕ) (a : Fin n → A) (v : Matrix (Fin m ⊕ ι) (Fin n) R) (v' : Matrix (Fin m) (Fin n) R),
      ValuationSubringFintyCondition v ∧ ValuationSubringFintyCondition v' ∧ ∀ (N : LatticeSystem.{u} R) (U : A → N.toSubmoduleSystem.Sub Unit), (∀ a, U a ∈ N.L Unit) →
        N.logIndex (e.eval U) = N.logIndex (SubmoduleSystem.Sub.isUnitGtElim v fun j => U (a j)) - N.logIndex (SubmoduleSystem.Sub.isUnitGtElim v' fun j => U (a j)) := by
  obtain ⟨n, m, a, k, p, ho, h⟩ := GenDirectSumSubmodulesMatrixSubCases.subEqSubmoduleSystem.{u} e
  refine ⟨n, m, a, Matrix.of fun r j => Matrix.fromRows k p r ((), j),
    Matrix.of fun r j => k r ((), j), ho.detNeZero_2, ho.logHeightLeFinrank_3.detNeZero_2, fun N U hU => ?_⟩
  have hS := LatticeSystem.submoduleSystemMembership N ho.detNeZero_2 fun j => hU (a j)
  rw [← SubmoduleSystem.Sub.subIdentity_144] at hS
  rw [h N.toSubmoduleSystem U, FromRowsMulFromColsEvalTheory.integralIdentityIdentity_21 N _ k p hS, SubmoduleSystem.Sub.subIdentity_144,
    SubmoduleSystem.Sub.subIdentity_144]
theorem GenDirectSumSubmodulesMatrixSubCases.integralIdentityIdentity_7 (N N' : LatticeSystem.{u} R) (U : A → N.toSubmoduleSystem.Sub Unit) (U' : A → N'.toSubmoduleSystem.Sub Unit)
    (hU : ∀ a, U a ∈ N.L Unit) (hU' : ∀ a, U' a ∈ N'.L Unit) (c : ℝ≥0)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (a : κ → A), ValuationSubringFintyCondition v →
      N'.logIndex (SubmoduleSystem.Sub.isUnitGtElim v fun j => U' (a j)) = c * N.logIndex (SubmoduleSystem.Sub.isUnitGtElim v fun j => U (a j)))
    {ι : Type} [Fintype ι] (e e' : GenDirectSumSubmodulesMatrixSubCases R A ι) : N'.logIndex (e.eval U') = c * N.logIndex (e.eval U) ∧
      N'.rel (e.eval U') (e'.eval U') = c * N.rel (e.eval U) (e'.eval U) := by
  classical
  have key : ∀ f : GenDirectSumSubmodulesMatrixSubCases R A ι, N'.logIndex (f.eval U') = c * N.logIndex (f.eval U) := fun f => by
    obtain ⟨n, m, a, v, v', hvImpl, hv', hf⟩ := GenDirectSumSubmodulesMatrixSubCases.subEqIntegralIdentity.{u} f
    rw [hf N U hU, hf N' U' hU', h v a hvImpl, h v' a hv', mul_sub]
  have r : ∀ (N : LatticeSystem.{u} R) (V : A → N.toSubmoduleSystem.Sub Unit), (∀ a, V a ∈ N.L Unit) →
      N.rel (e.eval V) (e'.eval V) =
      ENNReal.ofReal (N.logIndex (e.eval V) - N.logIndex ((GenDirectSumSubmodulesMatrixSubCases.elimFromRows 1 e e').eval V)) := fun N V hV => by
    simp only [GenDirectSumSubmodulesMatrixSubCases.eval, SubmoduleSystem.Sub.comapIffValuation_4]
    exact LatticeSystem.relEqENNReal_2 ⟨_, N.evalBoundInProof_2 hV e⟩ ⟨_, N.evalBoundInProof_2 hV e'⟩
  refine ⟨key e, ?_⟩
  rw [r N' U' hU', r N U hU, key, key, ← mul_sub, ENNReal.ofReal_mul c.coe_nonneg,
    ENNReal.ofReal_coe_nnreal]

end ArithmeticProofFramework
