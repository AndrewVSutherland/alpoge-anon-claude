module

public import P.Framework.FlatPrimeFunctionals.UltrafilterLimits.UltrafilterFlat
import P.Framework.FlatPrimeFunctionals.UltrafilterLimits.SValid
import P.Framework.FlatPrimeFunctionals.UltrafilterLimits.Local

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.DensLeOneAbsLeMaxAbsAbsTheory
open AddSubmonoidBddBelowTheory

variable {ι ρ κ ρ' κ' : Type} {U : Ultrafilter ι} {I : ι → Finset BinaryIndex} {E : ι → Finset ℝ}

variable (U I E) in
structure NamesFilterLevelsValidData : Prop where
  names : ∀ I₀, ∀ᶠ a in (U : Filter ι), I₀ ⊆ I a
  levels : ∀ E₀ : Finset ℝ, (∀ e ∈ E₀, 0 < e) → ∀ᶠ a in (U : Filter ι), E₀ ⊆ E a
  pos : ∀ a, ∀ e ∈ E a, 0 < e

namespace NamesFilterLevelsValidData
variable (ex : NamesFilterLevelsValidData U I E)
include ex

theorem filterLocal {x : PartitionPath BinaryIndex} (hx : x.IsNonnegativeFiltration) : ∀ᶠ a in (U : Filter ι), LocalImpl (I a) (E a) x := by
  obtain ⟨I₀, hI⟩ := hx.1
  obtain ⟨E₀, hE⟩ := existsElimInrMatrix hx.1
  filter_upwards [ex.names I₀, ex.levels E₀ hE.1] with a h₁ h₂
  exact ⟨hx, ElimCondition.monoFinite hI h₁, hE.mono h₂ (ex.pos a)⟩

theorem valid [DecidableEq ρ] [Finite κ] {s : FilteredColumnSystem BinaryIndex ρ κ} (hs : s.IsAdmissible PartitionPath.IsNonnegativeFiltration) :
    ∀ᶠ a in (U : Filter ι), s.IsAdmissible (LocalImpl (I a) (E a)) := by
  filter_upwards [eventually_all.2 fun i => ex.filterLocal (hs.1 i)] with a ha using ⟨ha, hs.2⟩

theorem rename {g : Equiv.Perm (SampleSpace BinaryIndex)} (hg : IsRenaming g) :
    ∀ᶠ a in (U : Filter ι), Renaming g (I a) := by
  obtain ⟨I₀, hI⟩ := hg
  filter_upwards [ex.names I₀] with a ha using ElimCondition.renamingInProof hI ha

end NamesFilterLevelsValidData

def MetricSpaceCountablePolynomialDep (I : Finset BinaryIndex) (E : Finset ℝ) (f J : ColumnFunctional BinaryIndex) (ℓ : ℕ) : Prop :=
  MonoTriPrimeUltrafilterData I E f J ℓ ∧ IsAdmissibleLocalCondition I E f ∧ LocalWittVectorCondition I E f

variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
  {J : ColumnFunctional BinaryIndex} {ℓ : ℕ}

namespace MetricSpaceCountablePolynomialDep
variable {I : Finset BinaryIndex} {E : Finset ℝ} {f : ColumnFunctional BinaryIndex} (h : MetricSpaceCountablePolynomialDep I E f J ℓ) {s : FilteredColumnSystem BinaryIndex ρ κ}
  (hs : s.IsAdmissible (LocalImpl I E))
include h hs

theorem infinitePlaceLeLogHeight {c : ρ → κ} (hc : ∀ j j', s.v j' (c j) = if j' = j then 1 else 0) :
    ∑ j, s.β (c j) ≤ f s := by
  have hd : ∀ j, LocalImpl I E (s.x (c j)) := fun j => hs.1 (c j)
  rw [← h.2.2 (fun j => s.x (c j)) (fun j => s.β (c j)) hd]
  refine StepSubmoduleSystemCondition.le h.1.mono (isAdmissibleInProof hd _) hs (e := Equiv.refl ρ) ⟨fun j i => ?_, fun _ => rfl,
    fun _ => rfl⟩
  simp [FilteredColumnSystem.identitySystem, Matrix.one_apply, hc]

theorem equivEqZero {t : FilteredColumnSystem BinaryIndex ρ' κ'} (ht : t.IsAdmissible (LocalImpl I E)) {c : ℝ}
    (e : f (t.directSum s) = f (s.directSum s) + c) : f t = f s + c := by
  have h₁ := h.2.1 t s ht hs
  have h₂ := h.2.1 s s hs hs
  linarith

end MetricSpaceCountablePolynomialDep

def matrixInProof_519 (U : Ultrafilter ι) (f : ι → ColumnFunctional BinaryIndex) : ColumnFunctional BinaryIndex := fun s => ultralimit U fun a => f a s

variable {f : ι → ColumnFunctional BinaryIndex} (h : ∀ᶠ a in (U : Filter ι), MetricSpaceCountablePolynomialDep (I a) (E a) (f a) J ℓ)
include h

theorem tendstoGtMatrix_23 {s : FilteredColumnSystem BinaryIndex ρ κ}
    (hs : ∀ᶠ a in (U : Filter ι), s.IsAdmissible (LocalImpl (I a) (E a))) :
    Tendsto (fun a => f a s) U (𝓝 (matrixInProof_519 U f s)) := by
  obtain ⟨a₀, h₀⟩ := hs.exists
  choose c hc using h₀.2
  refine tendstoTendstoGt U (C := max |∑ j, s.β (c j)| |J s|) ?_
  filter_upwards [h, hs] with a ha hsa
  exact abs_le_max_abs_abs (ha.infinitePlaceLeLogHeight hsa hc) (ha.1.le s hsa)

omit [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] in
theorem matrixIdentity_649 {s : FilteredColumnSystem BinaryIndex ρ κ} {t : FilteredColumnSystem BinaryIndex ρ' κ'}
    (hs : ∀ᶠ a in (U : Filter ι), s.IsAdmissible (LocalImpl (I a) (E a)))
    {c : ℝ} (e : ∀ᶠ a in (U : Filter ι), f a t = f a s + c) : matrixInProof_519 U f t = matrixInProof_519 U f s + c :=
  subEqZeroAbsNonposIffGt (((tendstoGtMatrix_23 h hs).add_const c).congr' (e.mono fun _ => Eq.symm))

theorem matrixBound_130 {s : FilteredColumnSystem BinaryIndex ρ κ} {t : FilteredColumnSystem BinaryIndex ρ' κ'}
    (hs : ∀ᶠ a in (U : Filter ι), s.IsAdmissible (LocalImpl (I a) (E a)))
    (ht : ∀ᶠ a in (U : Filter ι), t.IsAdmissible (LocalImpl (I a) (E a)))
    (e : ∀ᶠ a in (U : Filter ι), f a s ≤ f a t) : matrixInProof_519 U f s ≤ matrixInProof_519 U f t :=
  le_of_tendsto_of_tendsto (tendstoGtMatrix_23 h hs) (tendstoGtMatrix_23 h ht) e

variable (ex : NamesFilterLevelsValidData U I E)
include ex

theorem matrixInProof_634 : ColumnFunctionalAxioms PartitionPath.IsNonnegativeFiltration (matrixInProof_519 U f) where
  add s s' hs hs' := by
    have v := ex.valid hs
    have v' := ex.valid hs'
    refine subEqZeroAbsNonposIffGt (((tendstoGtMatrix_23 h v).add (tendstoGtMatrix_23 h v')).congr' ?_)
    filter_upwards [h, v, v'] with a ha h₁ h₂ using (ha.2.1 s s' h₁ h₂).symm
  diag x β hx := by
    refine subEqZeroAbsNonposIffGt (tendsto_const_nhds.congr' ?_)
    filter_upwards [h, eventually_all.2 fun j => ex.filterLocal (hx j)] with a ha hl
    exact (ha.2.2 x β hl).symm
  mono s s' p p' q hs hs' hp hp' hvImpl hq := by
    refine matrixBound_130 h (ex.valid hs') (ex.valid hs) ?_
    filter_upwards [h, ex.valid hs, ex.valid hs'] with a ha h₁ h₂
    exact ha.1.mono s s' p p' q h₁ h₂ hp hp' hvImpl hq
  triangular s u s' hs hs' hb := by
    refine matrixBound_130 h (ex.valid (isAdmissibleInProof_3 hs hs')) (ex.valid hb) ?_
    filter_upwards [h, ex.valid hs, ex.valid hs', ex.valid hb] with a ha h₁ h₂ h₃
    exact ha.1.triImpl s u s' h₁ h₂ h₃
  move s g hs hg := by
    refine (matrixIdentity_649 h (ex.valid hs) (c := 0) ?_).trans (add_zero _)
    filter_upwards [h, ex.valid hs, ex.rename hg] with a ha h₁ hr
    refine ha.equivEqZero h₁ (t := s.mapLabels (PartitionPath.move g)) ⟨fun i => localMove (h₁.1 i) hr, h₁.2⟩ ?_
    rw [add_zero]
    exact ha.1.move s s g h₁ h₁ hr
  context s I₁ I₂ x' hs hI hx' hIccEqHx hd := by
    refine (matrixIdentity_649 h (ex.valid hs) (c := 0) ?_).trans (add_zero _)
    filter_upwards [h, ex.valid hs, ex.filterLocal hx', ex.names I₁, ex.names I₂] with a ha h₁ hl e₁ e₂
    refine ha.equivEqZero h₁ (t := s.mapLabels fun x => x.add x')
      ⟨fun i => localInProof (h₁.1 i) hl, h₁.2⟩ ?_
    rw [add_zero]
    exact ha.1.context s s I₁ I₂ x' h₁ h₁ hI hl hIccEqHx hd e₁ e₂
  raise s c hs := by
    refine matrixIdentity_649 h (ex.valid hs) ?_
    filter_upwards [h, ex.valid hs] with a ha h₁
    exact ha.equivEqZero h₁ (t := s.withShifts fun i => s.β i + c) h₁ (ha.1.raise s s c h₁ h₁)

omit h in
theorem matrixGt_23 {P : ι → Finset ℕ}
    (idealNeZero : ∀ ℓ : ℕ, ℓ.Prime → ∀ᶠ a in (U : Filter ι), ℓ ∈ P a)
    {Δ : ι → ℕ → ColumnFunctional BinaryIndex} (dataAt : ∀ a, ∀ ℓ ∈ P a, MetricSpaceCountablePolynomialDep (I a) (E a) (Δ a ℓ) J ℓ)
    (star : ∀ a, IsAdmissibleLocalCondition_2 (I a) (E a) J (P a) (Δ a)) :
    PrimeDefectAxioms PartitionPath.IsNonnegativeFiltration J fun ℓ => matrixInProof_519 U fun a => Δ a ℓ := by
  have hst (ℓ : ℕ) (hℓ : ℓ.Prime) : ∀ᶠ a in (U : Filter ι), MetricSpaceCountablePolynomialDep (I a) (E a) (Δ a ℓ) J ℓ :=
    (idealNeZero ℓ hℓ).mono fun a ha => dataAt a ℓ ha
  refine ⟨fun ℓ hℓ => matrixInProof_634 (hst ℓ hℓ) ex, fun ℓ hℓ => ?_, fun ℓ hℓ => ?_, ?_⟩
  · intro _ _ _ _ _ _ s i hs hs'
    refine (matrixIdentity_649 (hst ℓ hℓ) (ex.valid hs) (c := 0) ?_).trans (add_zero _)
    filter_upwards [hst ℓ hℓ, ex.valid hs, ex.valid hs'] with a ha h₁ h₂
    rw [add_zero]
    exact ha.1.prime s i h₁ h₂
  · intro _ _ _ _ _ s hs
    refine le_of_tendsto (tendstoGtMatrix_23 (hst ℓ hℓ) (ex.valid hs)) ?_
    filter_upwards [hst ℓ hℓ, ex.valid hs] with a ha h₁ using ha.1.le s h₁
  · intro _ _ _ _ _ s hs P₀ hP₀ ε hε
    beta_reduce
    have T := tendsto_finsetSum P₀ fun ℓ hℓ =>
      ((tendstoGtMatrix_23 (hst ℓ (hP₀ ℓ hℓ)) (ex.valid hs)).const_sub (J s)).const_mul (Real.log ℓ)
    obtain ⟨a, hlt, hsub, h₁⟩ := ((T.eventually (lt_mem_nhds (sub_lt_self _ (half_pos hε)))).and
      (((eventually_all_finset P₀).2 fun ℓ hℓ => idealNeZero ℓ (hP₀ ℓ hℓ)).and (ex.valid hs))).exists
    obtain ⟨sh, w, hsh, hw, hle⟩ := star a s h₁ (ε / 2) (half_pos hε)
    refine ⟨sh, w, hsh, hw, ?_⟩
    have := sum_le_sum_of_subset_of_nonneg hsub fun ℓ hℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg ℓ) (sub_nonneg.2 ((dataAt a ℓ hℓ).1.le s h₁))
    linarith

end ArithmeticProofFramework.FlatRealization.DensLeOneAbsLeMaxAbsAbsTheory
