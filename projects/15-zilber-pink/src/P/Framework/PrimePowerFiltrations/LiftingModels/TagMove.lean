module

public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.WeightedProjectiveModel
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.GenEqUniv

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.SupportedEqSpanSingleSupportSingleTheory
open RadialMetricAction IsCompleteCAT0 FiniteMassSubmoduleSystem

section Action
variable {K : Type} [Field K] {N : FiniteMassSubmoduleSystem.{0} K} {Γ T : Type}

def subInProof_85 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (x : ι → N.F) (α : ι → ℝ) :
    N.Sub κ :=
  ⨆ i, SubmoduleSystem.Sub.columnImage (fun k => t k i) ((x i).step (α i))

theorem appMatrix_2 {N' : FiniteMassSubmoduleSystem.{0} K} (φ : N.toSubmoduleSystem.Hom N'.toSubmoduleSystem)
    (h : ∀ A : N.Sub Unit, rank (M := N') (φ.app Unit A) = rank A) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι K) (x : ι → N.F) (α : ι → ℝ) :
    φ.app κ (subInProof_85 t x α) = subInProof_85 t (fun i => mapFiltration φ h (x i)) α := by
  simp only [subInProof_85, FiniteMassSubmoduleSystem.appIdentity_14, SubmoduleSystem.Hom.appIdentity_6, FiniteMassSubmoduleSystem.coneEqApp]
def MatrixCondition_17 (x : T → N.F) (σ : Γ → T → T) : Prop :=
  ∀ (g : Γ) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (a : ι → T) (α : ι → ℝ),
    rank (subInProof_85 t (fun i => x (σ g (a i))) α) = rank (subInProof_85 t (fun i => x (a i)) α)

private theorem elimIdentity_18 {x : T → N.F} {o : T} (ho : x o = 0) (c : Option (T × ℝ)) :
    c.elim ⊤ (fun q => (x q.1).step q.2) = (x (c.elim o Prod.fst)).step (c.elim 0 Prod.snd) := by
  cases c with
  | none => simp [ho, L2Filtration.stepEqBot]
  | some q => rfl

theorem appEqStep_2 {x : T → N.F} {σ : Γ → T → T} (inv : MatrixCondition_17 x σ) {o : T} (ho : x o = 0)
    (hσ : ∀ g, x (σ g o) = 0)
    (gen : ∀ (ι : Type) [Fintype ι],
      N.genClosure (Set.range fun q : T × ℝ => (x q.1).step q.2) ι = Set.univ) (g : Γ) :
    ∃ ψ : N.toSubmoduleSystem.Hom N.toSubmoduleSystem, (∀ τ α, ψ.app Unit ((x τ).step α) = (x (σ g τ)).step α) ∧
      ∀ (ι : Type) [Fintype ι] (A : N.Sub ι), rank (M := N) (ψ.app ι A) = rank A := by
  refine (FiniteMassSubmoduleSystem.toRingHomEqAlgebraMap N N (fun c => c.elim ⊤ fun q => (x q.1).step q.2)
    (fun c => c.elim ⊤ fun q => (x (σ g q.1)).step q.2) rfl rfl
    (fun ι _ => Set.eq_univ_of_univ_subset ((gen ι).ge.trans (FiniteMassSubmoduleSystem.genClosure.mono
      (Set.range_subset_iff.2 fun q => FiniteMassSubmoduleSystem.aMembership_7 (.gen ⟨some q, rfl⟩)))))
    fun a t => ?_).imp fun ψ h => ⟨fun τ α => h.1 (some (τ, α)), h.2⟩
  simp only [elimIdentity_18 ho, elimIdentity_18 (x := fun τ => x (σ g τ)) (hσ g)]
  exact (inv g t _ _).symm
theorem existsSub_5 [Group Γ] {x : T → N.F} {σ : Γ → T → T} (one : ∀ τ, σ 1 τ = τ)
    (mul : ∀ g h τ, σ (g * h) τ = σ g (σ h τ)) (inv : MatrixCondition_17 x σ) {o : T}
    (ho : ∀ g, x (σ g o) = 0) :
    ∃ (M₀ : FiniteMassSubmoduleSystem.{0} K) (φ : M₀.toSubmoduleSystem.Hom N.toSubmoduleSystem)
      (hφ : ∀ (ι : Type) [Fintype ι] (S : M₀.Sub ι), rank (M := N) (φ.app ι S) = rank S)
      (a : Action Γ M₀) (x₀ : T → M₀.F),
      M₀.mass = N.mass ∧ (∀ τ, mapFiltration φ (hφ Unit) (x₀ τ) = x τ) ∧
        ∀ g τ, a.smul g (x₀ τ) = x₀ (σ g τ) := by
  let 𝒰 : Set (N.Sub Unit) := Set.range fun q : T × ℝ => (x q.1).step q.2
  have hx : ∀ τ, x τ ∈ Set.range (mapFiltration (N.genInProof_3 𝒰) (genInProof_4 Unit)) := fun τ => by
    rw [FiniteMassSubmoduleSystem.rangeEqStep]
    exact fun α => FiniteMassSubmoduleSystem.aMembership_7 (.gen ⟨(τ, α), rfl⟩)
  choose x₀ hx₀ using hx
  have inv₀ : MatrixCondition_17 x₀ σ := by
    intro g ι κ _ _ t b α
    rw [← genInProof_4 κ, ← genInProof_4 κ,
      appMatrix_2 _ (genInProof_4 Unit), appMatrix_2 _ (genInProof_4 Unit)]
    simpa only [hx₀] using inv g t b α
  have hTag : ∀ (ι : Type) [Fintype ι],
      (N.gen 𝒰).genClosure (Set.range fun q : T × ℝ => (x₀ q.1).step q.2) ι = Set.univ := fun ι _ =>
    FiniteMassSubmoduleSystem.genEqUniv (Set.forall_mem_range.2 fun q =>
      ⟨_, ⟨q, rfl⟩, congrArg (L2Filtration.step · q.2) (hx₀ q.1)⟩)
  have hValuationGt : ∀ g, x₀ (σ g o) = 0 := fun g =>
    (FiniteMassSubmoduleSystem.isometryCone _ _).injective (by rw [hx₀, ho, FiniteMassSubmoduleSystem.coneEqZero])
  have hONonneg_3 : x₀ o = 0 := by simpa only [one] using hValuationGt 1
  choose ψ hψ comapBound using fun g => appEqStep_2 inv₀ hONonneg_3 hValuationGt hTag g
  have honeImpl : ψ 1 = SubmoduleSystem.Hom.idImpl _ := FiniteMassSubmoduleSystem.submoduleSystemAppIdentityEq hTag (comapBound 1) (FiniteMassSubmoduleSystem.SubAppCondition.idImpl _)
    (Set.forall_mem_range.2 fun q => by simp only [hψ, one, SubmoduleSystem.Hom.appEqA])
  have hmul : ∀ g h, ψ (g * h) = (ψ g).comp (ψ h) := fun g h =>
    FiniteMassSubmoduleSystem.submoduleSystemAppIdentityEq hTag (comapBound _) (FiniteMassSubmoduleSystem.SubAppCondition.comp (comapBound h) (comapBound g))
      (Set.forall_mem_range.2 fun q => by simp only [SubmoduleSystem.Hom.appIdentity_10, hψ, mul])
  exact ⟨N.gen 𝒰, N.genInProof_3 𝒰, genInProof_4,
    ⟨⟨ψ, fun _ _ _ => by rw [honeImpl, SubmoduleSystem.Hom.appEqA], fun _ _ _ _ _ => by rw [hmul, SubmoduleSystem.Hom.appIdentity_10]⟩,
      comapBound⟩, x₀, genInProof_4.eNNRealLeMetric.symm, hx₀,
    fun g τ => L2Filtration.ext (funext fun α => hψ g τ α)⟩
end Action

variable {p : ℕ} [Fact p.Prime]
abbrev Tag (p : ℕ) [Fact p.Prime] : Type := FpSpace p ⊕ {φ : FpDual p // IsNonzeroFinitelySupported p φ}

theorem toLinearMapInProof (g : eventuallyFixingGL p) {φ : FpDual p} (h : IsNonzeroFinitelySupported p φ) :
    IsNonzeroFinitelySupported p (φ ∘ₗ g.1.symm.toLinearMap) := by
  have hg : ∀ᶠ n in atTop, g.1 (e p n) = e p n := g.2
  refine ⟨fun h0 => h.1 (LinearMap.ext fun v => ?_), ?_⟩
  · simpa using LinearMap.congr_fun h0 (g.1 v)
  · filter_upwards [h.2, hg] with n hn hn'
    simp [g.1.symm_apply_eq.2 hn'.symm, hn]
theorem iffNeEqSmulEqZero {c : ZMod p} (hc : c ≠ 0) {φ : FpDual p} :
    IsNonzeroFinitelySupported p (c • φ) ↔ IsNonzeroFinitelySupported p φ := by
  simp [IsNonzeroFinitelySupported, hc]
theorem eventuallyGtAtTopMono (i : ℕ) : IsNonzeroFinitelySupported p (coordFunctional p i) := by
  refine ⟨fun h => by simpa [coordFunctional, e] using LinearMap.congr_fun h (e p i),
    eventually_atTop.2 ⟨i + 1, fun n hn => by
      simp [coordFunctional, e, Finsupp.single_apply, show n ≠ i by omega]⟩⟩
theorem addIdentityZMod : IsNonzeroFinitelySupported p (coordFunctional p 0 + coordFunctional p 1) := by
  refine ⟨fun h => by simpa [coordFunctional, e, Finsupp.single_apply] using LinearMap.congr_fun h (e p 0),
    eventually_atTop.2 ⟨2, fun n hn => by
      simp [coordFunctional, e, Finsupp.single_apply, show n ≠ 0 by omega, show n ≠ 1 by omega]⟩⟩
def Tag.move (g : eventuallyFixingGL p) : Tag p → Tag p
  | .inl d => .inl (g.1 d)
  | .inr φ => .inr ⟨φ.1 ∘ₗ g.1.symm.toLinearMap, toLinearMapInProof g φ.2⟩

private theorem tagIdentity_3 (τ : Tag p) : Tag.move 1 τ = τ := by
  cases τ <;> rfl

private theorem move_mul (g h : eventuallyFixingGL p) (τ : Tag p) :
    Tag.move (g * h) τ = Tag.move g (Tag.move h τ) := by
  cases τ <;> rfl

structure SubfieldMatrixConditionElimTagData {N : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (F : FpSpace p → N.F) (H : FpDual p → N.F) : Prop where
  valueEqZero_25 : F 0 = 0
  inv : MatrixCondition_17 (Sum.elim F fun φ => H φ.1) Tag.move
  smulEq : ∀ (c : ZMod p) d, c ≠ 0 → F (c • d) = F d
  smulTopEq : ∀ (c : ZMod p) φ, c ≠ 0 → IsNonzeroFinitelySupported p φ → H (c • φ) = H φ
  mean : (F (e p 0)).firstMoment = 0
  topInProof : L2Filtration.IsOpposite (F (e p 0)) (H (coordFunctional p 0))
  hMatrixEqZero : conePairing (F (e p 0)) (F (e p 1)) = 0
  hMatrixEqZero_3 : conePairing (F (e p 0)) (H (coordFunctional p 1)) = 0
  hMatrixEqZero_2 : conePairing (H (coordFunctional p 0)) (H (coordFunctional p 1)) = 0
  addIdentity_9 : F (e p 0 + e p 1) ⊞₂ F (e p 1) = F (e p 0) ⊞₂ F (e p 1)
  hFinsuppLapplyIdentity : H (coordFunctional p 0 + coordFunctional p 1) ⊞₂ H (coordFunctional p 1) = H (coordFunctional p 0) ⊞₂ H (coordFunctional p 1)

open Classical in
theorem SubfieldMatrixConditionElimTagData.measurableSetEqIoc {N : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (hN : N.mass = 1) {F : FpSpace p → N.F}
    {H : FpDual p → N.F} (h : SubfieldMatrixConditionElimTagData F H) :
    ∃ Z : WeightedProjectiveModel p N, (∀ d, d ≠ 0 → Z.F 1 d = F d) ∧ ∀ φ, IsNonzeroFinitelySupported p φ → Z.H 1 φ = H φ := by
  obtain ⟨M₀, j, hj, a, x₀, hm, hx, ha⟩ :=
    @existsSub_5 (PrimeFieldClosure p) _ N (eventuallyFixingGL p) (Tag p) _ (Sum.elim F fun φ => H φ.1) Tag.move
      tagIdentity_3 move_mul       h.inv (.inl 0) fun g => by simp [Tag.move, h.valueEqZero_25]
  have inj := (FiniteMassSubmoduleSystem.isometryCone j (hj Unit)).injective
  have I : ∀ τ τ', conePairing (x₀ τ) (x₀ τ') =
      conePairing (Sum.elim F (fun φ => H φ.1) τ) (Sum.elim F (fun φ => H φ.1) τ') :=
    fun τ τ' => by rw [← FiniteMassSubmoduleSystem.matrixIdentity_20 j (hj Unit), hx, hx]
  let X : PointHyperplaneModel a :=
    { F := fun d => x₀ (.inl d)
      H := fun ψ => if hψ : IsNonzeroFinitelySupported p ψ then x₀ (.inr ⟨ψ, hψ⟩) else 0
      smul_F := fun g d _ => ha g (.inl d)
      smul_H := fun g ψ hψ => by simp only [dif_pos hψ, dif_pos (toLinearMapInProof g hψ)]; exact ha g _
      F_smul := fun c d hc => inj (by rw [hx, hx]; exact h.smulEq c d hc)
      H_smul := fun c ψ hc => by
        by_cases hψ : IsNonzeroFinitelySupported p ψ
        · simp only [dif_pos hψ, dif_pos ((iffNeEqSmulEqZero hc).2 hψ)]
          exact inj (by rw [hx, hx]; exact h.smulTopEq c ψ hc hψ)
        · simp only [dif_neg hψ, dif_neg (mt (iffNeEqSmulEqZero hc).1 hψ)]
      mean := by rw [← FiniteMassSubmoduleSystem.coneIdentity_5 j (hj Unit), hx]; exact h.mean
      antipodal := by
        simp only [dif_pos (eventuallyGtAtTopMono 0)]
        rw [← FiniteMassSubmoduleSystem.coneIff j (hj Unit), hx, hx]; exact h.topInProof
      conePairing_F_F_eq_zero := (I _ _).trans h.hMatrixEqZero
      conePairing_F_H_eq_zero := by simp only [dif_pos (eventuallyGtAtTopMono 1)]; exact (I _ _).trans h.hMatrixEqZero_3
      conePairing_H_H_eq_zero := by
        simp only [dif_pos (eventuallyGtAtTopMono 0), dif_pos (eventuallyGtAtTopMono 1)]
        exact (I _ _).trans h.hMatrixEqZero_2
      box_F_add_self_left := inj (by simp only [FiniteMassSubmoduleSystem.coneIdentity, hx]; exact h.addIdentity_9)
      box_H_add_self_left := by
        simp only [dif_pos addIdentityZMod, dif_pos (eventuallyGtAtTopMono 0), dif_pos (eventuallyGtAtTopMono 1)]
        exact inj (by simp only [FiniteMassSubmoduleSystem.coneIdentity, hx]; exact h.hFinsuppLapplyIdentity) }
  have hm₀ : M₀.mass = 1 := hm.trans hN
  obtain ⟨B⟩ := ResidueGeometry.measurableSetEqIoc hm₀ X
  exact ⟨⟨M₀, hm₀, a, X, B, j, hj⟩, fun d hd => (WeightedProjectiveModel.allIdentity _ hd).trans (hx (.inl d)),
    fun ψ hψ => (WeightedProjectiveModel.rangeIdentity_17 _ hψ).trans ((congrArg _ (dif_pos hψ)).trans (hx _))⟩
end ArithmeticProofFramework.ResidueGeometry.SupportedEqSpanSingleSupportSingleTheory
