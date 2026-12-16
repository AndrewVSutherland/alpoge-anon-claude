module

public import P.PrimeDigitModels.WeightApproximation.StarIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.PrimePowerModules.AddEquivToEquivTheory
open _root_.ArithmeticProofFramework
open RadialMetricAction ResidueGeometry
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {Γ : Type} [Fintype Γ] {n : ℕ}

omit [Fintype Γ] in
theorem submoduleMatrix_48 {Z : MixedSampleSpace → Γ} {C : Finset (OnePoint (ZMod p))} {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ C, IsFixedByStabilizer Z (y v)) (s) : IsFixedByStabilizer Z (fibZMod p C y s) :=
  (submoduleMatrix_36 Z).fib C y s hy

def finsuppEqAdd (x y : PrimePowerFiltrationRule W n) (s : OnePoint (ZMod p)) (E : MixedSampleSpace → ZMod (p ^ n) × ZMod (p ^ n)) : W.M.F :=
  lab x y (fun ω => (E ω).1) (fun ω => (E ω).2) s

theorem natDegreeEqAlgebraMap (n : ℕ) (s : OnePoint (ZMod p)) :
    ∃ e : ZMod (p ^ n) × ZMod (p ^ n) ≃+ ZMod (p ^ n) × ZMod (p ^ n),
      ∀ x y : PrimePowerFiltrationRule W n, finsuppEqAdd x y s = fun E => starIdentity x y (e ∘ E) := by
  cases s with
  | infty => exact ⟨AddEquiv.prodComm, fun _ _ => rfl⟩
  | coe t =>
    let c : ZMod (p ^ n) := t.val
    refine ⟨⟨⟨fun a => (a.1 + c * a.2, a.2), fun a => (a.1 - c * a.2, a.2), fun a => by simp,
      fun a => by simp⟩, fun a b => by ext <;> simp only [Prod.fst_add, Prod.snd_add]; ring⟩,
      fun _ _ => rfl⟩

variable {x y x' y' : PrimePowerFiltrationRule W n}
theorem eqvInProof_14 (hx : Eqv x) (hy : Eqv y) (s) : Eqv (finsuppEqAdd x y s) := fun g E hE => by
  obtain ⟨e, he⟩ := natDegreeEqAlgebraMap (W := W) n s
  rw [he]
  exact eqvStarIdentity hx hy g _ (hE.comp (uniqueApplySymmApply e.toEquiv))

variable [W.IsDense]
theorem matrixCondition_17 (hx : IsCenteredEquivariant x) (hy : IsCenteredEquivariant y) (s) {E} (hE : IsUniformLocal E) : IsPolarToInvariants (finsuppEqAdd x y s E) := by
  obtain ⟨e, he⟩ := natDegreeEqAlgebraMap (W := W) n s
  rw [he]
  exact (starIdentity_8 hx hy).isCentered _ (hE.comp (uniqueApplySymmApply e.toEquiv))

theorem starIdentityHx (hx : IsCenteredEquivariant x) (hy : IsCenteredEquivariant y) (hx' : Eqv x') (hy' : Eqv y') (h₁ : Le x x')
    (h₂ : Le y y') (s) : Le (finsuppEqAdd x y s) (finsuppEqAdd x' y' s) := by
  obtain ⟨e, he⟩ := natDegreeEqAlgebraMap (W := W) n s
  rw [he, he]
  exact compDefMapAddGt e (starIdentity_6 hx hy hx' hy' h₁ h₂)

theorem indAllHx (hx : IsCenteredEquivariant x) (hy : IsCenteredEquivariant y) (hx' : Eqv x') (hy' : IsCenteredEquivariant y') {s}
    (h : Le (finsuppEqAdd x y s) (finsuppEqAdd x' y' s)) : Le x x' := by
  obtain ⟨e, he⟩ := natDegreeEqAlgebraMap (W := W) n s
  rw [he, he] at h
  exact indAllInProof hx hy hx' hy' (compDefAddEquiv e h)

theorem traceEqZero_2 [AddCommGroup Γ] {θ : ℝ≥0} {C : Finset (OnePoint (ZMod p))} {s}
    {X Y : OnePoint (ZMod p) → (MixedSampleSpace → Γ) → W.M.F} (hX : ∀ v, Eqv (X v)) (hY : ∀ v, Eqv (Y v))
    (add : ∀ E E', IsUniformLocal (pairVariables E E') →
      fibZMod p C (fun v => X v E ⊞₂ Y v E') s = fibZMod p C (fun v => X v E) s ⊞₂ fibZMod p C (fun v => Y v E') s)
    {Φ Ψ : (MixedSampleSpace → Γ) → W.M.F} (resInProof_6 : ∀ E, IsUniformLocal E → IsPolarToInvariants (Φ E)) (matrixCondition_99 : ∀ E, IsUniformLocal E → IsPolarToInvariants (Ψ E))
    (mvPolynomialBound_4 : ∀ E, IsUniformLocal E → IsPolarToInvariants (fibZMod p C (fun v => X v E) s) ∧ aevalEqRange W θ (fibZMod p C (fun v => X v E) s) = Φ E)
    (ratFunc_6 : ∀ E, IsUniformLocal E → aevalEqRange W θ (fibZMod p C (fun v => Y v E) s) = Ψ E) (le : ∀ v, Le (X v) (Y v)) :
    Le Φ Ψ := by
  have key : ∀ A B, IsUniformLocal (pairVariables A B) →
      aevalEqRange W θ (fibZMod p C (fun v => X v A ⊞₂ Y v B) s) = Φ A ⊞₂ Ψ B := by
    intro A B h
    obtain ⟨n₁, c₁⟩ := mvPolynomialBound_4 A h.computableGt
    have sq := distLeLamSubmodule h.computableGt h.pEqZero (submoduleMatrix_48 (C := C) (fun v _ => (hX v).aevalEqU h.computableGt) s)
      (submoduleMatrix_48 (C := C) (fun v _ => (hY v).aevalEqU h.snd) s) θ n₁ (c₁ ▸ resInProof_6 A h.computableGt)
    rw [ratFunc_6 B h.snd, (matrixConditionIffPolynomialIff _).1 (matrixCondition_99 B h.snd), valueEqZero_8, mul_zero] at sq
    rw [add A B h, ← c₁]
    exact dist_le_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm sq (sq_nonneg _))).le
  intro E E' hE
  rw [← key E E' hE, ← key (fun ω => E ω + E' ω) E' (hE.addGt id)]
  exact congrArg (fun z => aevalEqRange W θ (fibZMod p C z s)) (funext fun v => le v E E' hE)

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.PrimePowerModules.AddEquivToEquivTheory
