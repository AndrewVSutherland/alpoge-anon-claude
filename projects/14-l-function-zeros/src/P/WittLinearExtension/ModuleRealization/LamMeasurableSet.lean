module

public import P.WittLinearExtension.ModuleRealization.SubmoduleZModCondition
public import P.WittLinearExtension.WittFrames.CombAddIdentityMatrixCombData
public import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.PrimePowerFiltrationSystem
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.TendstoNhdsUniqueLeAntisymm
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.LeShift
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.WindowRange
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.GramEqDet
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.BoxInner

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.ResidueGeometry

namespace SubmoduleZModCondition_16

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)
  {γ : ℝ → ℝ≥0} {n : ℕ}

theorem shiftElimEq {E E' : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal (pairVariables E E')) {x x' y y' : W.M.F}
    (hx : Cone (S.rangeEqTop n E) x) (hx' : Cone (S.rangeEqTop n E) x') (hy : Cone (S.rangeEqTop n E') y)
    (hy' : Cone (S.rangeEqTop n E') y') : (x ⊞₂ x') ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') := by
  obtain ⟨h₁, h₂, ind⟩ := indepIff.1 hE
  have sub := (S.coneMatrixCondition h₁).2
  have sub' := (S.coneMatrixCondition h₂).2
  exact (distIdentity_2 ind (sub _ hx).1 (sub _ hx').1 (sub _ (hx.box hx')).1 (sub _ hx).2 (sub _ hx').2
    (sub' _ hy).2 (sub' _ hy').2).2.2.symm

theorem addBound_27 (hγ : IsWindowRangeWeight p γ) {κ : ZMod (p ^ n)} {a b a' b' : Fin n → ℝ≥0}
    (s : IsDenseHjTheory.LeShift κ (S.aevalNeIdeal γ n a) (S.aevalNeIdeal γ n b)) (s' : IsDenseHjTheory.LeShift κ (S.aevalNeIdeal γ n a') (S.aevalNeIdeal γ n b')) :
    IsDenseHjTheory.LeShift κ (S.aevalNeIdeal γ n (a + a')) (S.aevalNeIdeal γ n (b + b')) := fun E E' hE => by
  have hEImpl := IsDenseHjTheory.addGt_4 hE κ
  obtain ⟨h₁, h₂, -⟩ := indepIff.1 hE
  have h₃ := (indepIff.1 hEImpl).1
  have m := fun {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) => S.coneInProof_12 hγ hE
  rw [S.addIdentity_119 hγ h₃, S.addIdentity_119 hγ h₁, S.addIdentity_119 hγ h₂, shiftElimEq S hEImpl (m h₃ _) (m h₃ _) (m h₂ _) (m h₂ _),
    shiftElimEq S hE (m h₁ _) (m h₁ _) (m h₂ _) (m h₂ _), s E E' hE, s' E E' hE]

theorem submoduleZMod_87 (hγ : IsWindowRangeWeight p γ) (i : ℕ) (χ : ZMod (p ^ n)) {a b : Fin n → ℝ≥0}
    (hab : ∀ k, subMembership a (k + i) ≤ subMembership b k) :
    IsDenseHjTheory.LeShift ((p : ZMod (p ^ n)) ^ i * χ) (S.aevalNeIdeal γ n a) (S.aevalNeIdeal γ n b) := by
  have single : ∀ (j : Fin n) t E, IsUniformLocal E →
      S.aevalNeIdeal γ n (fun k => (Pi.single ((), j) t : Unit × Fin n → ℝ≥0) ((), k)) E = t • S.G γ n (j + 1) E :=
    fun j t E hE => by rw [S.addIdentity_106 hγ hE j fun _ e => by simp [e], Pi.single_eq_same]
  refine IsDenseHjTheory.sizeStrongInductionOn (ι := Unit) i
    (P := fun A B => IsDenseHjTheory.LeShift ((p : ZMod (p ^ n)) ^ i * χ) (S.aevalNeIdeal γ n fun k => A ((), k))
      (S.aevalNeIdeal γ n fun k => B ((), k)))
    (fun A B A' B' s s' => addBound_27 S hγ s s') (fun B E E' _ => ?_) (fun _ j t hj => ?_)
    (fun _ j j' t hj => ?_) (A := fun q => a q.2) (B := fun q => b q.2) fun _ k => hab k
  · exact congrArg (· ⊞₂ _) ((S.valueEqZero_95 γ _).trans (S.valueEqZero_95 γ _).symm)
  · have gen := (S.submoduleZMod_25 hγ j.2 (Nat.zero_le n) (by omega : (j : ℕ) + 1 ≤ 0 + i) χ).smul t
    refine gen.congr (single j t) fun E hE => ?_
    rw [S.valueEqZero_21 hγ hE]
    exact (S.valueEqZero_95 γ E).trans (RadialMetricAction.valueEqZero_10 t).symm
  · exact ((S.submoduleZMod_25 hγ j.2 j'.2 (by omega) χ).smul t).congr (single j t) (single j' t)

theorem spanIdentity_52 (hγ : IsWindowRangeWeight p γ) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → MixedSampleSpace → ZMod (p ^ n)}
    (hE : IsUniformLocal fun ω α => E α ω) {α β : σ} (e : α ≠ β) (a : σ × Fin n → ℝ≥0) :
    S.gramEqDet γ n E a = (S.aevalNeIdeal γ n (fun j => a (α, j)) (E α) ⊞₂ S.aevalNeIdeal γ n (fun j => a (β, j)) (E β)) ⊞₂
      boxSum ((Finset.univ.erase α).erase β) fun δ => S.aevalNeIdeal γ n (fun j => a (δ, j)) (E δ) :=
  let ⟨_, flat, mem, _⟩ := S.matrixEqZero_5 hE
  flat.spanIdentity_6 (u := fun δ => S.aevalNeIdeal γ n (fun j => a (δ, j)) (E δ)) e fun δ =>
    mem δ _ (S.coneInProof_12 hγ ((iffCardSubmoduleIndep.1 hE).1 δ) _)

end SubmoduleZModCondition_16

theorem lamMeasurableSet : SubmoduleZModCondition_16 := by
  intro p _ _ W _ D S U lam m hU hI _ σ _ _ E a α γ i χ e hE hl
  have hγ := filterGam (p := p) hU.measurableSet hI
  have valuationEqOne_6 : IsUniformLocal fun ω δ => Function.update E α (fun ω => E α ω + (p : ZMod (p ^ (m + 1))) ^ i * χ * E γ ω) δ ω := by
    simpa using IsDenseHjTheory.updateGt_2 hE e 1 ((p : ZMod (p ^ (m + 1))) ^ i * χ)
  rw [SubmoduleZModCondition_16.spanIdentity_52 S hγ valuationEqOne_6 e, SubmoduleZModCondition_16.spanIdentity_52 S hγ hE e, Function.update_self,
    Function.update_of_ne e.symm, SubmoduleZModCondition_16.submoduleZMod_87 S hγ i χ hl _ _ (IsDenseHjTheory.coordGt_2 hE e)]
  refine congrArg _ (spanIdentity fun δ hδ => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hδ))]

end ArtinLSeries.WittLinearExtension.ModuleRealization
