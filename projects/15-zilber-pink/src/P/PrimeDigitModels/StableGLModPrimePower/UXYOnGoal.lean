module
public import P.PrimeDigitModels.StableGLModPrimePower.Cone
public import P.PrimeDigitModels.GoodRuleTowers.HGToNNReal
import P.PrimeDigitModels.StableGLModPrimePower.OnePointEqv

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.PrimePowerModules
open _root_.ArithmeticProofFramework
open RadialMetricAction ResidueGeometry
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W} [W.IsDense] {η l : ℝ}

def onePointSubfield_7 {n : ℕ} (x y : PrimePowerFiltrationRule W n) (X Y : MixedSampleSpace → ZMod (p ^ n)) : OnePoint (PrimeFieldClosure p) → W.M.F :=
  onePointZMod_8 (x X) (x (fun ω => X ω + Y ω) ⊞₂ y Y) (x Y)
def onePointSubfield_6 {n : ℕ} (x y : PrimePowerFiltrationRule W n) (X Y : MixedSampleSpace → ZMod (p ^ n)) : OnePoint (PrimeFieldClosure p) → W.M.F :=
  onePointZMod_8 (x X ⊞₂ y Y) (x fun ω => X ω + Y ω) (x Y)
def zMod_38 {n : ℕ} (x y : PrimePowerFiltrationRule W n) (X Y : MixedSampleSpace → ZMod (p ^ n)) (s : ZMod p) : W.M.F :=
  (x X ⊞₂ x Y) ⊞₂ (x (fun ω => X ω + (s.val : ZMod (p ^ n)) * Y ω) ⊞₂ y Y)

omit [W.IsDense] in
private theorem unfoldEqInProof_9 (σ : mixedRenamingGroup) (a b c : W.M.F) (v : OnePoint (PrimeFieldClosure p)) :
    σ • onePointZMod_8 a b c v = onePointZMod_8 (σ • a) (σ • b) (σ • c) v := by
  unfold onePointZMod_8; split_ifs <;> rfl
theorem toNNRealZMod (h : ResidueGeometry.IsAdmissibleWindow p η l) (L : GoodRuleTower D η l) (j : ℕ)
    {X Y : MixedSampleSpace → ZMod (p ^ (j + 1))}
    (hE : IsUniformLocal (pairVariables X Y)) :
    let x := PrimePowerFiltrationRule.mul (lo η l).toNNReal (L.G (j + 1))
    let y := PrimePowerFiltrationRule.mul (lo η l).toNNReal ((L.G j).up (j + 1))
    submoduleInProof_34 p (onePointZMod_3 p) (onePointSubfield_7 x y X Y) = submoduleInProof_34 p (onePointZMod_3 p) (onePointSubfield_6 x y X Y) ∧
      ∀ s : ZMod p, dist (frobeniusLimit p (onePointZMod_3 p) (onePointSubfield_7 x y X Y) (onePointEmbedding p s)) (zMod_38 x y X Y s) ^ 2 ≤
        2 * (η * l) ^ 2 * windowMass η := by
  intro x y
  obtain ⟨O, hG1Impl, -⟩ := L.step j
  have hG := L.good j
  have hq := hG1Impl.smul h hG (lo η l).toNNReal
  rw [mul_one] at hq
  have hP := LevelLift.submoduleZModFinrankIdentity (1 : stableGLModPow p j) zero_ne_one
  obtain ⟨σ, rfl, rfl⟩ := IsUniformLocal.residualByPowEqDecayLog hP hE
  have hy (E) (hEImpl : IsUniformLocal E) :
      σ • ((lo η l).toNNReal • (L.G j).up (j + 1) E) = y (moveVar σ E) := by
    rw [smul_comm, OnePointIcoTheory.eqvInProof_17 h hG σ E hEImpl]
  have uS (s) := (zModInfty (p := p) hP s).1
  have uXY : IsUniformLocal fun ω => InftyIsDenseTheory.eXImpl p j ω + InftyIsDenseTheory.mvPolynomialInProof_12 p j ω := (hP.addGt id).computableGt
  refine ⟨InftyIsDenseTheory.submoduleIdentity_37 fun s hs => ?_, fun s => ?_⟩
  on_goal 2 =>
    have := InftyIsDenseTheory.toNNRealDist_2 h hG hq s
    dsimp only at this
    rw [← _root_.dist_smul σ] at this
  on_goal 1 =>
    obtain ⟨a1, a2⟩ := InftyIsDenseTheory.mvPolynomialMid h hG hq (Or.inl hs)
    obtain ⟨b1Impl, b2Impl⟩ := InftyIsDenseTheory.mvPolynomialSubgroupZMod h hG hq (Or.inl hs)
    have := congrArg (σ • ·) (O.uIdentity_3 h hG a1 b1Impl (a2.trans b2Impl.symm))
  all_goals
    simp only [InftyIsDenseTheory.actGt_5, unfoldEqInProof_9, isometrySmulLipschitzWithEq, OnePointIcoTheory.onePointZMod_11, lab, hq.isCenteredEquivariant.eqv σ _ hP.computableGt,
      hq.isCenteredEquivariant.eqv σ _ hP.snd, hy _ hP.snd, hq.isCenteredEquivariant.eqv σ _ uXY, hq.isCenteredEquivariant.eqv σ _ (uS _).computableGt,
      hy _ (uS _).snd] at this
    exact this
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.PrimePowerModules
