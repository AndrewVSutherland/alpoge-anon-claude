module
public import P.ResidueConePoints.ProfileSpans.ValuePos
public import P.ResidueConePoints.TransvectionCones.MinMax
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone.Order
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 ResidueGeometry.LevelLift

section Flat
variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {𝒦 : Set X}

theorem spanMemK (h : SmulBoxMatrixInfixlData 𝒦) {σ : Type} {s : Finset σ} {u : σ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    boxSum s u ∈ 𝒦 := by
  have key : ∀ l : List σ, (∀ i ∈ l, u i ∈ 𝒦) → (l.map u).foldr (· ⊞₂ ·) 0 ∈ 𝒦 := by
    intro l
    induction l with
    | nil => intro _; exact h.zero
    | cons x l ih =>
      intro hl
      exact h.box _ (hl x (List.mem_cons_self ..)) _ (ih fun i hi => hl i (List.mem_cons_of_mem _ hi))
  exact key s.toList fun i hi => hu i (Finset.mem_toList.1 hi)

theorem spanIdentity_25 (h : SmulBoxMatrixInfixlData 𝒦) {g : ℕ → X} (n : ℕ) (hg : ∀ i, i ≤ n → g i ∈ 𝒦) :
    boxSum (Finset.range (n + 1)) g = g 0 ⊞₂ boxSum (Finset.range n) fun m => g (m + 1) := by
  induction n with
  | zero => simp [boxSum]
  | succ n ih =>
    have hB : boxSum (Finset.range n) (fun m => g (m + 1)) ∈ 𝒦 :=
      spanMemK h fun i hi => hg _ (by simp at hi; omega)
    have h0 := hg 0 (by omega)
    have hn := hg (n + 1) le_rfl
    rw [Finset.range_add_one, spanIdentity_4 h (by simp) fun i hi => hg i (by simp at hi; omega),
      ih fun i hi => hg i (by omega), Finset.range_add_one,
      spanIdentity_4 h (by simp) fun i hi => hg _ (by simp at hi; omega), ← h.elimInProof hn h0 hB, boxMidIdentityEq (g (n + 1)) (g 0),
      h.elimInProof h0 hn hB]

theorem spanIdentity_48 (h : SmulBoxMatrixInfixlData 𝒦) {ι κ : Type} [DecidableEq ι] (s : Finset ι) (t : Finset κ)
    {f : ι → κ → X} (hf : ∀ i ∈ s, ∀ j ∈ t, f i j ∈ 𝒦) :
    (boxSum s fun i => boxSum t (f i)) = boxSum t fun j => boxSum s fun i => f i j := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [boxSum, Finset.toList_empty, List.map_nil, List.foldr_nil]
    exact (LevelLift.spanEqZero_4 fun _ _ => rfl).symm
  | insert a s ha ih =>
    have hf' : ∀ i ∈ s, ∀ j ∈ t, f i j ∈ 𝒦 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have ha' := hf a (Finset.mem_insert_self a s)
    rw [spanIdentity_4 h ha fun i hi => spanMemK h fun j hj => hf i hi j hj, ih hf',
      LevelLift.spanIdentity_5 h ha' fun j hj => spanMemK h fun i hi => hf' i hi j hj]
    exact ResidueGeometry.spanIdentity fun j hj => (spanIdentity_4 h ha fun i hi => hf i hi j hj).symm

end Flat

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}

theorem xMembership_7 {A B : MixedSampleSpace → ZMod (p ^ n)} (h : IsUniformLocal (pairVariables A B)) :
    ∃ ℒ : Set W.M.F, SmulBoxMatrixInfixlData ℒ ∧ (∀ x, Cone (S.rangeEqTop n A) x → x ∈ ℒ) ∧ ∀ x, Cone (S.rangeEqTop n B) x → x ∈ ℒ := by
  obtain ⟨ℒ, coneInProof_45, hmem, -⟩ := S.matrixEqZero_5 (IsUniformLocal.finTwoArrowEquivFinCasesGt h)
  exact ⟨ℒ, coneInProof_45, fun x hx => hmem 0 x hx, fun x hx => hmem 1 x hx⟩

theorem addIdentity_73 {κ : ZMod (p ^ n)} {x x' y y' : PrimePowerFiltrationRule W n} (hx : ∀ E, IsUniformLocal E → Cone (S.rangeEqTop n E) (x E))
    (hx' : ∀ E, IsUniformLocal E → Cone (S.rangeEqTop n E) (x' E)) (hy : ∀ E, IsUniformLocal E → Cone (S.rangeEqTop n E) (y E))
    (hy' : ∀ E, IsUniformLocal E → Cone (S.rangeEqTop n E) (y' E)) (h : IsDenseHjTheory.LeShift κ x y) (h' : IsDenseHjTheory.LeShift κ x' y') :
    IsDenseHjTheory.LeShift κ (fun E => x E ⊞₂ x' E) fun E => y E ⊞₂ y' E := by
  intro E E' hE
  have hK := IsDenseHjTheory.addGt_4 hE κ
  obtain ⟨ℒ, coneInProof_45, h₁, h₂⟩ := xMembership_7 S hK
  obtain ⟨ℒ', hHmemHF, h₁', h₂'⟩ := xMembership_7 S hE
  have hA := hK.computableGt
  have hB := hE.computableGt
  have hC := hE.snd
  simp only
  rw [LevelLift.SmulBoxMatrixInfixlData.elimBoxEq coneInProof_45 (h₁ _ (hx _ hA)) (h₁ _ (hx' _ hA)) (h₂ _ (hy _ hC)) (h₂ _ (hy' _ hC)), h E E' hE, h' E E' hE,
    LevelLift.SmulBoxMatrixInfixlData.elimBoxEq hHmemHF (h₁' _ (hx _ hB)) (h₂' _ (hy _ hC)) (h₁' _ (hx' _ hB)) (h₂' _ (hy' _ hC))]

theorem submoduleGtSpan {κ : ZMod (p ^ n)} {ι : Type} [DecidableEq ι] (s : Finset ι) {x y : ι → PrimePowerFiltrationRule W n}
    (hx : ∀ i ∈ s, ∀ E, IsUniformLocal E → Cone (S.rangeEqTop n E) (x i E)) (hy : ∀ i ∈ s, ∀ E, IsUniformLocal E → Cone (S.rangeEqTop n E) (y i E))
    (h : ∀ i ∈ s, IsDenseHjTheory.LeShift κ (x i) (y i)) :
    IsDenseHjTheory.LeShift κ (fun E => boxSum s fun i => x i E) fun E => boxSum s fun i => y i E := by
  induction s using Finset.induction_on with
  | empty => intro E E' _; simp [boxSum]
  | insert a s ha ih =>
    have hx₁ := fun i (hi : i ∈ s) => hx i (Finset.mem_insert_of_mem hi)
    have hy₁ := fun i (hi : i ∈ s) => hy i (Finset.mem_insert_of_mem hi)
    refine IsDenseHjTheory.LeShift.congr (addIdentity_73 S (hx a (Finset.mem_insert_self a s)) (fun E hE => spanMemK
      (S.coneMatrixCondition hE).1 fun i hi => hx₁ i hi E hE) (hy a (Finset.mem_insert_self a s)) (fun E hE => spanMemK
      (S.coneMatrixCondition hE).1 fun i hi => hy₁ i hi E hE) (h a (Finset.mem_insert_self a s))
      (ih hx₁ hy₁ fun i hi => h i (Finset.mem_insert_of_mem hi))) ?_ ?_
    · intro E hE
      exact spanIdentity_4 (S.coneMatrixCondition hE).1 ha fun i hi => hx i hi E hE
    · intro E hE
      exact spanIdentity_4 (S.coneMatrixCondition hE).1 ha fun i hi => hy i hi E hE

end ZeroFreeHalfPlane.Cone.Order
