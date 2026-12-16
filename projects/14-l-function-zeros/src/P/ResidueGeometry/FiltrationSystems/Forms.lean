module
public import P.ResidueGeometry.FiltrationSystems.WittVectorLow
public import P.ResidueGeometry.FiltrationSystems.GramEqDet
public import P.ResidueGeometry.FiltrationSystems.Shift

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ResidueGeometry

theorem Cone.coneGen {L : Type} [CompleteRankLattice L] (gen : Set (L2Filtration L)) : SmulBoxSpanDisjointUnionRightData {y | Cone gen y} :=
  ⟨.zero, fun c _ h => .smul c h, fun _ h _ h' => .box h h'⟩

theorem Cone.zModIff {L : Type} [CompleteRankLattice L] {gen 𝒦 : Set (L2Filtration L)} (h : SmulBoxSpanDisjointUnionRightData 𝒦) (sub : gen ⊆ 𝒦)
    {y : L2Filtration L} (hy : Cone gen y) : y ∈ 𝒦 := by
  induction hy with
  | gen hy => exact sub hy
  | zero => exact h.zero
  | box _ _ ih ih' => exact h.box _ ih _ ih'
  | smul c _ ih => exact h.smul c _ ih

variable {p m : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {γ : ℝ → ℝ≥0}
  {lam : ℝ≥0} {ι : ℕ ↪ ℕ} {g : stableGLModPow p m} {d : ℕ}

def SignIdentityWittVectorCondition (g : stableGLModPow p m) (d : ℕ) : Prop :=
  signIdentity g d = signIdentity 1 d ∧ (wittVector_3 g fun _ : Fin d => m + 1) = low p m d

theorem atTopInProof_13 (g : stableGLModPow p m) : ∀ᶠ d in atTop, SignIdentityWittVectorCondition g d :=
  (lowIdentity_7 g).mono fun _ h => h.2

theorem SignIdentityWittVectorCondition.finrankLeMinpoly_2 (mulEqCard : SignIdentityWittVectorCondition g d) (l : Fin d) {j : ℕ} (hj : j ≤ m + 1) :
    isHomogeneousMemAlgebraMap (ResidueGeometry.column g l) j ≤ low p m d := by
  rw [← mulEqCard.2]
  exact (powDvdPowZModLe _ hj).trans (le_iSup (fun k : Fin d => isHomogeneousMemAlgebraMap (ResidueGeometry.column g k) (m + 1)) l)

omit [Fact p.Prime] in
theorem SignIdentityWittVectorCondition.signIdentityMembership (mulEqCard : SignIdentityWittVectorCondition g d) {l : ℕ} (hl : d ≤ l) : basisVec l ∈ signIdentity g d := by
  rw [mulEqCard.1]
  exact Submodule.subset_span ⟨l, hl, rfl⟩

namespace PrimePowerFiltrationSystem

def matrixNeZero (γ : ℝ → ℝ≥0) (ι : ℕ ↪ ℕ) (g : stableGLModPow p m) (d : ℕ) : Set W.M.F :=
  {x | Cone {y | ∃ (l : Fin d) (j : ℕ), j ≤ m + 1 ∧
    y = S.G γ (m + 1) j (isHomogeneousIdentity ι (ResidueGeometry.column g l))} x}

def formsImpl (γ : ℝ → ℝ≥0) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (g : stableGLModPow p m) (d : ℕ) : Set W.M.F :=
  {y | ∃ z ∈ S.matrixNeZero γ ι g d, ∃ b : ℝ≥0, y = z ⊞₂ b • S.spanRange_6 γ lam ι m d}

variable [W.IsDense] (ok : SubringLamCondition p γ lam)
include ok

theorem wittVectorMembership_5 {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) :
    S.wittVector_4 γ ι (wittVector_3 g j) ∈ S.matrixNeZero γ ι g d := by
  rw [S.wittVectorIdentity_6 ok.pf hj, fderivEqZero_2]
  exact (Cone.coneGen _).spanInProof fun l _ => Cone.gen ⟨l, j l, hj l, rfl⟩

theorem flatMem_2 : SmulBoxMatrixInfixlData (S.matrixNeZero γ ι g d) := by
  obtain ⟨ℒ, flat, sub, -⟩ :=
    S.matrixEqZero_5 (n := m + 1) (E := fun l : Fin d => isHomogeneousIdentity ι (ResidueGeometry.column g l)) (matrixZModZModGt g d)
  have le : S.matrixNeZero γ ι g d ⊆ ℒ := fun x => Cone.zModIff ⟨flat.zero, flat.smul, flat.box⟩
    (by rintro _ ⟨l, j, hj, rfl⟩; exact sub l _ (.gen (.inl ⟨γ, j, ok.pf, hj, rfl⟩)))
  exact ⟨Cone.zero, fun c _ h => Cone.smul c h, fun _ h _ h' => Cone.box h h',
    fun x hx y hy z hz => flat.add x (le hx) y (le hy) z (le hz)⟩

theorem xIdentity_102 {z : W.M.F} (hz : z ∈ S.matrixNeZero γ ι g d) : SubMatrixLowRelEqCases z := by
  obtain ⟨a, rfl⟩ :=
    S.xIdentity_46 (E := fun l : Fin d => isHomogeneousIdentity ι (ResidueGeometry.column g l)) ok.pf (matrixZModZModGt g d) hz
  exact S.spanGeDigits ok.pf (matrixZModZModGt g d) a

theorem lowLam (mulEqCard : SignIdentityWittVectorCondition g d) {z : W.M.F} (hz : z ∈ S.matrixNeZero γ ι g d) :
    L2Filtration.PairingsCancelOnSteps (S.wittVector_4 γ ι (low p m d)) (S.spanRange_6 γ lam ι m d) z := by
  have o := (S.wittVectorLow_2 (ι := ι) ok m d).1
  refine o.iffStepAddComm.2 (Cone.zModIff (𝒦 := {z | RadialMetricAction.IdealIndRenameBindData _ _ z})
    ⟨by simp [RadialMetricAction.IdealIndRenameBindData], fun c _ h => h.smul c, fun _ h _ h' => IdealIndRenameBindData.box o h h'⟩ ?_ hz)
  rintro _ ⟨l, j, hj, rfl⟩
  rw [← S.wittVectorEqAdd ok.pf (finrankIdentity_4 g l) hj]
  exact o.iffStepAddComm.1 (S.wittVectorLow_3 ok (mulEqCard.finrankLeMinpoly_2 l hj))

theorem formsLam (mulEqCard : SignIdentityWittVectorCondition g d) : SmulBoxMatrixInfixlData (S.formsImpl γ lam ι g d) := by
  have topInProof := (S.wittVectorLow_2 (ι := ι) ok m d).1
  exact (S.flatMem_2 ok).shift topInProof.symm fun x hx =>
    (add_comm _ _).trans (topInProof.iffStepAddComm.1 (S.lowLam ok mulEqCard hx))

theorem topLow (mulEqCard : SignIdentityWittVectorCondition g d) {y : W.M.F} (hy : y ∈ S.formsImpl γ lam ι g d) : SubMatrixLowRelEqCases y := by
  obtain ⟨z, hz, b, rfl⟩ := hy
  have top : S.wittVector_4 γ ι (low p m d) ∈ S.matrixNeZero γ ι g d := mulEqCard.2 ▸ S.wittVectorMembership_5 ok fun _ => le_rfl
  refine commConstSmul (S.wittVectorLow_2 ok m d).1 (S.lowLam ok mulEqCard hz) (fun a a' => ?_) b
  exact S.xIdentity_102 ok (Cone.box (Cone.smul a hz) (Cone.smul a' top))

theorem lamMemForms {N : subringInProof_5 p m} (h : ArithmeticCondition g N) :
    ∀ᶠ d in atTop, S.wittVectorLow γ lam ι N ∈ S.formsImpl γ lam ι g d := by
  obtain ⟨d₀, j, hj, h⟩ := h
  have hj' {c d} (hc : c ≤ m + 1) (l : Fin d) :
      (if hl : (l : ℕ) < d₀ then j ⟨l, hl⟩ else c) ≤ m + 1 := by
    split_ifs; exacts [hj _, hc]
  rcases h with rfl | rfl
  · filter_upwards [eventually_ge_atTop d₀] with d hd
    rw [S.lamEqWittVector (submoduleFgISup g j), transLeLt hd]
    exact ⟨_, S.wittVectorMembership_5 ok (hj' (Nat.zero_le _)), 0, by simp⟩
  · filter_upwards [atTopInProof_13 g, eventually_ge_atTop d₀] with d mulEqCard hd
    rw [addIdentity_208 hd, S.lamEqWittVector_2 ok fun l hl => le_sup_right (a := wittVector_3 g _) (mulEqCard.signIdentityMembership hl),
      ← mulEqCard.2, addIdentity_229 (hj' le_rfl)]
    exact ⟨_, S.wittVectorMembership_5 ok (hj' le_rfl), 1, by rw [one_smul]⟩

theorem yMemForms {y : W.M.F} (h : Cone (S.wittVectorLow γ lam ι '' {N | ArithmeticCondition g N}) y) :
    ∀ᶠ d in atTop, y ∈ S.formsImpl γ lam ι g d := by
  induction h with
  | gen hy =>
    obtain ⟨N, hN, rfl⟩ := hy
    exact S.lamMemForms ok hN
  | zero => exact (atTopInProof_13 g).mono fun d mulEqCard => (S.formsLam ok mulEqCard).zero
  | box _ _ ih ih' =>
    filter_upwards [ih, ih', atTopInProof_13 g] with d a b mulEqCard
    exact (S.formsLam ok mulEqCard).box _ a _ b
  | smul c _ ih =>
    filter_upwards [ih, atTopInProof_13 g] with d a mulEqCard
    exact (S.formsLam ok mulEqCard).smul c _ a

end PrimePowerFiltrationSystem
end ArithmeticProofFramework.PrimePowerModules
