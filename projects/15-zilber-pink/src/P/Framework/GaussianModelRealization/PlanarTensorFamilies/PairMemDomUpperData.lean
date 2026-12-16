module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.CardLeSubmodule
public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.IocEvalIffCondition
import P.Framework.GaussianModelRealization.PlanarTensorFamilies.AddIdentity

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.KroneckerMapTagTheory

section unique
variable {F : Flat} {S C R : Type} {𝒰 : Filter S} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)] {s s' : ℝ}
  {u : C → ∀ σ, mvPolynomialMatrix (𝒜 σ)} {t : R → ∀ σ, mvPolynomialMatrix (𝒜 σ)} {r r' : CardMonoCondition C R}

theorem tendstoNhdsUniqueEq_2 [𝒰.NeBot] (h : TagMatrixCondition_3 F 𝒰 s u t r) (h' : TagMatrixCondition_3 F 𝒰 s u t r') {ι κ : Type}
    [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) :
    (r.N b a m : ℝ) = r'.N b a m :=
  tendsto_nhds_unique (h b a m) (h' b a m)

theorem hUnique [𝒰.NeBot] (h : TagMatrixCondition_3 F 𝒰 s u t r) (h' : TagMatrixCondition_3 F 𝒰 s u t r')
    (h'' : TagMatrixCondition_3 F 𝒰 s' u t r') : TagMatrixCondition_3 F 𝒰 s' u t r := by
  intro ι κ _ _ b a m
  rw [tendstoNhdsUniqueEq_2 h h' b a m]
  exact h'' b a m
end unique

attribute [local irreducible] TagMatrixCondition_3

structure PairMemDomUpperData (F : Flat) {S C : Type} (𝒱 : Ultrafilter S) {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
    (u : C → ∀ σ, mvPolynomialMatrix (𝒜 σ)) (c₀ : C) (r : CardMonoCondition C Unit) : Prop where
  nonempty : ∀ᶠ σ in (𝒱 : Filter S), Nonempty (𝒜 σ)
  idealMembership : IdealMembershipCondition (𝒱 : Filter S) u
  mvPolynomialLeCard : IocEvalIffCondition F (𝒱 : Filter S) u fun (_ : Unit) σ => mvPolynomialMatrix.subInProof_9 (𝒜 σ)
  plain : ∀ᶠ σ in (𝒱 : Filter S), (u c₀ σ).MvPolynomialLenData
  hElimDistinctIdentity : TagMatrixCondition_3 F (A := fun z : ℕ × S => 𝒜 z.2) (isHomogeneousEqMatrix elimDistinct 𝒱 : Filter (ℕ × S)) 1 (injectiveEqAlgebraMap u)
    (fun _ z => mvPolynomialMatrix.subInProof_9 (𝒜 z.2)) r

section topIdentity
variable {A B : Type} [Fintype A] [Fintype B]

theorem idealMembershipEqZero : (mvPolynomialMatrix.subInProof_9 A).idealMembership = 0 := by
  simp [mvPolynomialMatrix.idealMembership, mvPolynomialMatrix.subInProof_9]

theorem evalIff_14 {e : mvPolynomialMatrix A} (h : e.MvPolynomialLenData) {t : ℝ} (ht : 0 ≤ t) : (e.evalIff t).MvPolynomialLenData :=
  ⟨(h.1.evalIff ht).trans (mvPolynomialMatrix.evalIff_14 t).1, (mvPolynomialMatrix.evalIff_14 t).2.trans (h.2.evalIff ht)⟩

theorem inlInr_58 {e : mvPolynomialMatrix A} {e' : mvPolynomialMatrix B} (h : e.MvPolynomialLenData) (h' : e'.MvPolynomialLenData) : (e.mul e').MvPolynomialLenData :=
  ⟨(h.1.mul h'.1).trans mvPolynomialMatrix.inlInr_58.1, mvPolynomialMatrix.inlInr_58.2.trans (h.2.mul h'.2)⟩

end topIdentity

variable {F : Flat} {S C : Type} {𝒱 : Ultrafilter S} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
  {u : C → ∀ σ, mvPolynomialMatrix (𝒜 σ)} {c₀ : C} {r : CardMonoCondition C Unit}

theorem existsTagMatrix (hF : F.IsPositivelyHomogeneous) (hu : IdealMembershipCondition (𝒱 : Filter S) u)
    (hb : IocEvalIffCondition F (𝒱 : Filter S) u fun (_ : Unit) σ => mvPolynomialMatrix.subInProof_9 (𝒜 σ)) :
    ∃ r : CardMonoCondition C Unit, r.LocSubmoduleCondition_2 ∧
      ∀ s > (0 : ℝ), TagMatrixCondition_3 F (A := fun z : ℕ × S => 𝒜 z.2) (isHomogeneousEqMatrix elimDistinct 𝒱 : Filter (ℕ × S)) s
        (injectiveEqAlgebraMap u) (fun _ z => mvPolynomialMatrix.subInProof_9 (𝒜 z.2)) r := by
  obtain ⟨r, hr, h⟩ := existsElimDistinctFilter hF hu (t := fun (_ : Unit) σ => mvPolynomialMatrix.subInProof_9 (𝒜 σ))
    (fun _ => ⟨0, .of_forall fun _ => idealMembershipEqZero.le⟩) hb
  exact ⟨r, hr, fun s hs => TagMatrixCondition_3.congr F hs (h s hs)
    (fun _ => .of_forall fun _ => ⟨.reflImpl _, .reflImpl _⟩)
    fun _ => .of_forall fun _ => mvPolynomialMatrix.evalIff_14 _⟩

namespace PairMemDomUpperData
variable (hF : F.IsPositivelyHomogeneous) (W : PairMemDomUpperData F 𝒱 u c₀ r)
include W

include hF in
theorem elimDistinctFilter_4 {s : ℝ} (hs : 0 < s) :
    TagMatrixCondition_3 F (A := fun z : ℕ × S => 𝒜 z.2) (isHomogeneousEqMatrix elimDistinct 𝒱 : Filter (ℕ × S)) s
      (injectiveEqAlgebraMap u) (fun _ z => mvPolynomialMatrix.subInProof_9 (𝒜 z.2)) r := by
  obtain ⟨_, _, h⟩ := existsTagMatrix hF W.idealMembership W.mvPolynomialLeCard
  exact hUnique W.hElimDistinctIdentity (h 1 one_pos) (h s hs)

include hF in
theorem expIdentity_55 {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag Unit) (a : ι → C)
    (m : Matrix κ ι ℚ) (c : ℝ) :
    (r.N b (fun i => ⟨a i, c⟩) m : ℝ) = Real.exp c * r.N b (fun i => ⟨a i, 0⟩) m := by
  obtain ⟨r', hr', h⟩ := existsTagMatrix hF W.idealMembership W.mvPolynomialLeCard
  simp only [tendstoNhdsUniqueEq_2 W.hElimDistinctIdentity (h 1 one_pos)]
  simpa [Function.comp_def, Tag.up] using hr'.col b (fun i => ⟨a i, 0⟩) m c

theorem elimDistinctFilter_2 : ∀ᶠ z in (isHomogeneousEqMatrix elimDistinct 𝒱 : Filter (ℕ × S)), Nonempty (𝒜 z.2) :=
  filterIff_3.2 (.of_forall fun _ => W.nonempty)

theorem elimDistinctFilter_3 : ∀ᶠ z in (isHomogeneousEqMatrix elimDistinct 𝒱 : Filter (ℕ × S)), (injectiveEqAlgebraMap u c₀ z).MvPolynomialLenData :=
  filterIff_3.2 <| .of_forall fun _ => W.plain.mono fun _ h => evalIff_14 h (by positivity)

theorem ackMembershipEqExp : r.ackMembership ⟨(), 0⟩ ⟨c₀, 0⟩ = 1 := by
  refine tendsto_nhds_unique (TagMatrixCondition_3.ackMembership F W.hElimDistinctIdentity c₀ ()) (tendsto_const_nhds.congr' ?_)
  filter_upwards [W.elimDistinctFilter_3, W.elimDistinctFilter_2] with z hp hn
  have := hn
  exact (oneIdentity_13 F zero_le_one 1).symm.trans (le_antisymm
    (kroneckerMapTraceEnd.ZXCondition.sumLeCard F (matrixInProof_132 (.reflImpl _) hp.2) one_pos)
    (kroneckerMapTraceEnd.ZXCondition.sumLeCard F (matrixInProof_132 (.reflImpl _) hp.1) one_pos))

include hF in
theorem cardLeMul_4 {l : ℝ} (h0 : 0 < l) (h1 : l < 1) {ι ρ : Type} [Fintype ι] [Fintype ρ]
    [DecidableEq ρ] (a : ι → Tag C) (v : Matrix ρ ι ℚ) :
    l * (r.N (fun _ : ρ => ⟨(), 0⟩) a v + Fintype.card ρ -
      r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1)) ≤
      r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, l * (a i).h⟩) v := by
  classical
  have hq : ∀ i i', Matrix.fromRows (1 : Matrix ι ι ℚ) (0 : Matrix ρ ι ℚ) i i' ≠ 0 →
      a i' ≤ Sum.elim a (fun _ : ρ => (⟨c₀, 0⟩ : Tag C)) i := by
    rintro (i | i) i' h <;> simp [Matrix.one_apply] at h
    subst h
    exact le_rfl
  have hD : (r.N (fun _ : ρ => ⟨(), 0⟩) a v : ℝ) ≤
      r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1) := by
    have h := r.col (fun _ : ρ => (⟨(), 0⟩ : Tag Unit)) _ a (Matrix.fromCols v 1) _ hq
    rw [Matrix.fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero] at h
    exact_mod_cast h
  have hf := cardLeSubmodule F W.elimDistinctFilter_2 W.idealMembership.arithmeticEffectiveForm_3 W.elimDistinctFilter_3 h0 h1 (W.elimDistinctFilter_4 hF h0)
    W.hElimDistinctIdentity a v
  simp only [div_one] at hf
  have hm := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 h1.le) h0.le
    (Nat.cast_nonneg (Fintype.card ρ)) (sub_nonneg.2 hD) (sub_add_cancel 1 l)
  linarith

include hF in
theorem tagEqMul : ∃ r₂ : CardMonoCondition (C × C) Unit,
    PairMemDomUpperData F 𝒱 (fun (c : C × C) σ => (u c.1 σ).mul (u c.2 σ)) (c₀, c₀) r₂ ∧
    ∀ {ι ρ ι' ρ' : Type} [Fintype ι] [Fintype ρ] [Fintype ι'] [Fintype ρ'] (a : ι → Tag C)
      (v : Matrix ρ ι ℚ) (a' : ι' → Tag C) (v' : Matrix ρ' ι' ℚ),
      r₂.N (fun _ : ρ × ρ' => ⟨(), 0⟩) (fun i : ι × ι' => (a i.1).mul (a' i.2))
          (Matrix.kroneckerMap (· * ·) v v') =
        r.N (fun _ => ⟨(), 0⟩) a v * r.N (fun _ => ⟨(), 0⟩) a' v' := by
  have hradImpl : IdealMembershipCondition (𝒱 : Filter S) fun (c : C × C) σ => (u c.1 σ).mul (u c.2 σ) := fun c => by
    obtain ⟨B, hB⟩ := W.idealMembership c.1
    obtain ⟨B', hB'⟩ := W.idealMembership c.2
    exact ⟨max B B', (hB.and hB').mono fun _ h => (mvPolynomialMatrix.maxIdentity_4 _ _).trans_le (max_le_max h.1 h.2)⟩
  have pairInProof_27 : IocEvalIffCondition F (𝒱 : Filter S) (fun (c : C × C) σ => (u c.1 σ).mul (u c.2 σ))
      fun (_ : Unit) σ => mvPolynomialMatrix.subInProof_9 (𝒜 σ × 𝒜 σ) := fun c _ => by
    obtain ⟨B, hB⟩ := W.mvPolynomialLeCard c.1 ()
    obtain ⟨B', hB'⟩ := W.mvPolynomialLeCard c.2 ()
    refine ⟨B * B', fun η hη => ((hB η hη).and (hB' η hη)).mono fun σ h => ?_⟩
    dsimp only
    rw [TagTransposeTransposeTheory.evalIffIdentity_2]
    refine (kroneckerMapTraceEnd.ZXCondition.sumLeCard F (matrixInProof_132 ((mvPolynomialMatrix.inlInr_58 (A := 𝒜 σ) (B := 𝒜 σ)).2.evalIff hη.1.le)
      (.reflImpl _)) one_pos).trans ?_
    rw [TagTransposeTransposeTheory.evalIffIdentity_2, mulIdentity_69 F]
    exact mul_le_mul h.1 h.2 (kroneckerMapTraceEnd.valueNonneg_16 ..) ((kroneckerMapTraceEnd.valueNonneg_16 ..).trans h.1)
  obtain ⟨r₂, -, hr₂⟩ := existsTagMatrix hF hradImpl pairInProof_27
  refine ⟨r₂, ⟨W.nonempty.mono fun _ ⟨x⟩ => ⟨(x, x)⟩, hradImpl, pairInProof_27,
    W.plain.mono fun _ h => inlInr_58 h h, hr₂ 1 one_pos⟩, fun {ι ρ ι' ρ'} _ _ _ _ a v a' v' => ?_⟩
  have hsh : TendstoIdealMembershipCondition (A := fun z : ℕ × S => 𝒜 z.2) (isHomogeneousEqMatrix elimDistinct 𝒱 : Filter (ℕ × S))
      fun (_ : Unit) z => mvPolynomialMatrix.subInProof_9 (𝒜 z.2) :=
    fun _ => tendsto_const_nhds.congr fun _ => idealMembershipEqZero.symm
  have h₂ := TagMatrixCondition_3.congr F one_pos (TagMatrixCondition_3.pull F (hr₂ 1 one_pos) id fun _ : Unit × Unit => ())
    (u' := fun c z => (injectiveEqAlgebraMap u c.1 z).mul (injectiveEqAlgebraMap u c.2 z))
    (t' := fun _ z => (mvPolynomialMatrix.subInProof_9 (𝒜 z.2)).mul (mvPolynomialMatrix.subInProof_9 (𝒜 z.2)))
    (fun _ => .of_forall fun _ => by
      simp only [Function.comp_apply, id, injectiveEqAlgebraMap, TagTransposeTransposeTheory.evalIffIdentity_2]
      exact ⟨.reflImpl _, .reflImpl _⟩)
    fun _ => .of_forall fun z => ⟨(mvPolynomialMatrix.inlInr_58 (A := 𝒜 z.2) (B := 𝒜 z.2)).2, mvPolynomialMatrix.inlInr_58.1⟩
  have hm := TagMatrixCondition_3.mul F one_pos W.hElimDistinctIdentity W.hElimDistinctIdentity h₂ W.idealMembership.arithmeticEffectiveForm_3 hsh W.idealMembership.arithmeticEffectiveForm_3 hsh
    (W.elimDistinctFilter_2.mono fun _ h => ⟨h, h⟩) (fun _ : ρ => (⟨(), 0⟩ : Tag Unit)) a v
    (fun _ : ρ' => (⟨(), 0⟩ : Tag Unit)) a' v'
  simp only [Tag.mul, add_zero] at hm ⊢
  exact hm
end PairMemDomUpperData

end ArithmeticProofFramework.FlatRealization.KroneckerMapTagTheory
