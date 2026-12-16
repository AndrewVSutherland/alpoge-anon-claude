module
public import P.GaloisPrimeEstimates.ResidueCoordinates.Lam
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.BasisLamTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : BasisPrimesNeZeroData b c)


namespace PrimeCharPCondition_13

theorem subIdentity_91 (q : ℕ) (x y : 𝓞 L) : expIdentity_2 b q (x - y) = expIdentity_2 b q x - expIdentity_2 b q y := by
  simpa [expIdentityIdentity_2 b] using (expIdentity_38 b q).map_sub x y

theorem idealIff_7 (q : ℕ) (x y : 𝓞 L) :
    expIdentity_2 b q x = expIdentity_2 b q y ↔ x - y ∈ Ideal.span {((q : ℕ) : 𝓞 L)} := by
  rw [← idealIff b, subIdentity_91, sub_eq_zero]

theorem addMemIdeal (q : ℕ) [NeZero q] (r : expIdentity D q) (ρ : 𝓞 L) :
    lieLeNorm b r + ρ - lieLeNorm b (r + expIdentity_2 b q ρ) ∈ Ideal.span {((q : ℕ) : 𝓞 L)} := by
  rw [← idealIff b, subIdentity_91, expIdentityIdentity b, zModIdentity_2 b, zModIdentity_2 b, sub_self]

def aMemT (b : Module.Basis D ℤ (𝓞 L)) (q : ℕ) [NeZero q] (ρ : 𝓞 L) (r : expIdentity D q) : 𝓞 L :=
  (Ideal.mem_span_singleton'.1 (addMemIdeal (b := b) q r ρ)).choose

theorem mulEqAdd_181 (q : ℕ) [NeZero q] (ρ : 𝓞 L) (r : expIdentity D q) :
    aMemT b q ρ r * (q : 𝓞 L) = lieLeNorm b r + ρ - lieLeNorm b (r + expIdentity_2 b q ρ) :=
  (Ideal.mem_span_singleton'.1 (addMemIdeal (b := b) q r ρ)).choose_spec

def expIdentity_279 (ρ ζ : 𝓞 L) : expIdentity D G.MatrixTraceCondition × expIdentity D G.B₀ ≃ expIdentity D G.MatrixTraceCondition × expIdentity D G.B₀ :=
  Equiv.prodShear (Equiv.addRight (expIdentity_2 b G.MatrixTraceCondition ρ))
    fun r => Equiv.addRight (expIdentity_2 b G.B₀ (ζ + (G.R' : 𝓞 L) * G.equivPerm_2 * aMemT b G.MatrixTraceCondition ρ r))

theorem equivPermIdentity_34 (ρ ζ l : 𝓞 L) (p : expIdentity D G.MatrixTraceCondition × expIdentity D G.B₀) :
    expIdentity_2 b (G.M 0) (l + G.equivPerm_2 * lieLeNorm b (expIdentity_279 G ρ ζ p).1 + (G.S : 𝓞 L) * lieLeNorm b (expIdentity_279 G ρ ζ p).2) =
      expIdentity_2 b (G.M 0) (l + G.equivPerm_2 * lieLeNorm b p.1 + (G.S : 𝓞 L) * lieLeNorm b p.2) +
        expIdentity_2 b (G.M 0) (ρ * G.equivPerm_2 + ζ * (G.S : 𝓞 L)) := by
  obtain ⟨r, z⟩ := p
  simp only [expIdentity_279, Equiv.prodShear_apply, Equiv.coe_addRight]
  set κ := aMemT b G.MatrixTraceCondition ρ r
  set w := ζ + (G.R' : 𝓞 L) * G.equivPerm_2 * κ
  have h1 := mulEqAdd_181 (b := b) G.MatrixTraceCondition ρ r
  have h2 : lieLeNorm b (z + expIdentity_2 b G.B₀ w) - (lieLeNorm b z + w) ∈ Ideal.span {((G.B₀ : ℕ) : 𝓞 L)} := by
    rw [← idealIff_7 (b := b), zModIdentity_2 b, expIdentityIdentity b _ (lieLeNorm b z) w, zModIdentity_2 b]
  obtain ⟨μ, hμ⟩ := Ideal.mem_span_singleton'.1 h2
  have hQ : ((G.MatrixTraceCondition : ℕ) : 𝓞 L) = (G.S : 𝓞 L) * (G.R' : 𝓞 L) := by
    simp only [BasisPrimesNeZeroData.MatrixTraceCondition, BasisPrimesNeZeroData.S]; push_cast; ring
  have hM : ((G.M 0 : ℕ) : 𝓞 L) = (G.S : 𝓞 L) * (G.B₀ : 𝓞 L) := by
    simp only [BasisPrimesNeZeroData.M, BasisPrimesNeZeroData.S, Nat.sub_zero]; push_cast; ring
  rw [hQ] at h1
  rw [← expIdentityIdentity b, idealIff_7 (b := b), Ideal.mem_span_singleton']
  refine ⟨μ, ?_⟩
  rw [hM]
  linear_combination (G.S : 𝓞 L) * hμ - G.equivPerm_2 * h1

end PrimeCharPCondition_13

open PrimeCharPCondition_13 in
theorem topIdentity_57 {t : Fin G.N → 𝓞 L} (ht : ∀ j, t j ∈ Ideal.span {G.equivPerm_2, (G.S : 𝓞 L)})
    (S' : Set (Fin G.N → expIdentity D (G.M 0))) :
    eventProbability (fun ω => (fun j : Fin G.N => top G j ω) ∈ S') =
      eventProbability (fun ω => (fun j : Fin G.N => top G j ω + expIdentity_2 b (G.M 0) (t j)) ∈ S') := by
  classical
  choose ρ ζ hNormEqBy_8 using fun j => Ideal.mem_span_pair.1 (ht j)
  let Y := fun ω => ((fun k : Fin G.n => G.X k ω), G.Z ω, G.R ω,
    fun j : Fin G.N => (G.unpairPair j ω, G.ZcImpl j ω))
  let Φ := (Equiv.refl ((k : Fin G.n) → expIdentity D (G.submoduleInProof_18 k))).prodCongr
    ((Equiv.refl (expIdentity D G.B₀)).prodCongr ((Equiv.refl (expIdentity D G.MatrixTraceCondition)).prodCongr
      (Equiv.piCongrRight fun j : Fin G.N => expIdentity_279 G (ρ j) (ζ j))))
  let F : ((k : Fin G.n) → expIdentity D (G.submoduleInProof_18 k)) × expIdentity D G.B₀ × expIdentity D G.MatrixTraceCondition ×
      (Fin G.N → expIdentity D G.MatrixTraceCondition × expIdentity D G.B₀) → Fin G.N → expIdentity D (G.M 0) := fun y j =>
    expIdentity_2 b (G.M 0) ((∑ k : Fin G.n, (G.s : 𝓞 L) ^ (k : ℕ) * lieLeNorm b (y.1 k)) +
      G.equivPerm_2 * lieLeNorm b (y.2.2.2 j).1 + (G.S : 𝓞 L) * lieLeNorm b (y.2.2.2 j).2)
  have hF : ∀ ω, (fun j : Fin G.N => top G j ω) = F (Y ω) := by
    intro ω; funext j
    simp only [top, lam, F, Y, Finset.sum_range]
  have hEvalIdentity_27 : ∀ y, F (Φ y) = fun j => F y j + expIdentity_2 b (G.M 0) (t j) := by
    intro y; funext j
    rw [← hNormEqBy_8 j]
    exact equivPermIdentity_34 G _ _ _ _
  have hU : IsUniformLocal Y := G.valuationIdentity_2
  have hU' : IsUniformLocal fun ω => Φ (Y ω) := ExportDependsOnTheory.submoduleIndep hU Φ
  have e1 := AbsSubLeExpectEqSumDivCardTheory.indepGtExpectCongrGt hU (fun y => F y ∈ S')
  have e2 := AbsSubLeExpectEqSumDivCardTheory.indepGtExpectCongrGt hU' (fun y => F y ∈ S')
  have l1 : eventProbability (fun ω => (fun j : Fin G.N => top G j ω) ∈ S') = eventProbability (fun ω => F (Y ω) ∈ S') := by
    congr 1; funext ω; rw [hF]
  have l2Impl : eventProbability (fun ω => (fun j : Fin G.N => top G j ω + expIdentity_2 b (G.M 0) (t j)) ∈ S') =
      eventProbability (fun ω => F (Φ (Y ω)) ∈ S') := by
    have hF' : ∀ ω (j : Fin G.N), top G j ω = F (Y ω) j := fun ω j => congrFun (hF ω) j
    congr 1; funext ω; rw [hEvalIdentity_27]; simp only [hF']
  exact l1.trans (e1.trans (e2.symm.trans l2Impl.symm))

end ZeroFreeHalfPlane.Field.BasisLamTheory
