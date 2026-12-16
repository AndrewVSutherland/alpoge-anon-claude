module
public import P.GaloisPrimeEstimates.ResidueCoordinates.Lam
public import P.GaloisPrimeEstimates.ResidueCoordinates.FactorialBoundEqLam
public import P.GaloisPrimeEstimates.PrimeDigitElements.SmallBound

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.BasisLamTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : BasisPrimesNeZeroData b c)

theorem topInProof_16 {j : ℕ} (hj : j < G.N) : IsUniformLocal (top G j) := by
  classical
  let jjImpl : Fin G.N := ⟨j, hj⟩
  have h1 := (indepIff (E := fun ω (k : Fin G.n) => G.X k ω)
    (E' := fun ω => (G.Z ω, G.R ω, fun i : Fin G.N => (G.unpairPair i ω, G.ZcImpl i ω)))).mp G.valuationIdentity_2
  have h2 := (indepIff (E := G.Z)
    (E' := fun ω => (G.R ω, fun i : Fin G.N => (G.unpairPair i ω, G.ZcImpl i ω)))).mp h1.2.1
  have h3 := (indepIff (E := G.R) (E' := fun ω (i : Fin G.N) => (G.unpairPair i ω, G.ZcImpl i ω))).mp h2.2.1
  have hW : IsUniformLocal fun ω => (G.unpairPair j ω, G.ZcImpl j ω) :=
    ((iffCardSubmoduleIndep (E := fun (i : Fin G.N) ω => (G.unpairPair i ω, G.ZcImpl i ω))).mp h3.2.1).1 jjImpl
  have indepInProof_38 : Indep (fun ω (k : Fin G.n) => G.X k ω) (fun ω => (G.unpairPair j ω, G.ZcImpl j ω)) :=
    h1.2.2.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule _) (fun ω ω' h => congrArg (fun p => p.2.2 jjImpl) h)
  have hP : IsUniformLocal fun ω => ((fun k : Fin G.n => G.X k ω), (G.unpairPair j ω, G.ZcImpl j ω)) :=
    indepIff.mpr ⟨h1.1, hW, indepInProof_38⟩
  have hQ : IsUniformLocal fun ω => (((fun k : Fin G.n => G.X k ω), G.ZcImpl j ω), G.unpairPair j ω) :=
    ExportDependsOnTheory.submoduleIndep hP
      ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm)
  obtain ⟨hIndepIff_73, -, overIndep_2⟩ := indepIff.mp hQ
  have hXZ : IsUniformLocal fun ω => ((fun k : Fin G.n => G.X k ω), G.Z ω) :=
    indepIff.mpr ⟨h1.1, h2.1, h1.2.2.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule _) (fun ω ω' h => congrArg Prod.fst h)⟩
  obtain ⟨g, hg⟩ := conj' hXZ.1 hIndepIff_73.1 (ExportDependsOnTheory.bothInProof hXZ hIndepIff_73)
  have hSubmoduleSubfieldIdentity_2 : ∀ ω, ∀ k < G.n, G.X k (g.1.symm ω) = G.X k ω := fun ω k hk =>
    congrFun (congrArg Prod.fst (congrFun hg ω)) ⟨k, hk⟩
  have hValueEqZero_21 : ∀ ω, G.Z (g.1.symm ω) = G.ZcImpl j ω := fun ω => congrArg Prod.snd (congrFun hg ω)
  have hlam : ∀ ω, lam G (g.1.symm ω) = lam G ω := fun ω =>
    Finset.sum_congr rfl fun k hk => by rw [hSubmoduleSubfieldIdentity_2 ω k (Finset.mem_range.mp hk)]
  have hB := G.factorialBoundGt (Nat.zero_le _)
  have hB' : (fun ω => expIdentity_2 b (G.M 0) (G.factorialBound 0 ω)) =
      fun ω => expIdentity_2 b (G.M 0) (lam G ω + (G.S : 𝓞 L) * lieLeNorm b (G.Z ω)) :=
    funext fun ω => by rw [factorialBoundEqLam G ω, zModIdentity_2]
  rw [hB'] at hB
  have hT : IsUniformLocal fun ω => expIdentity_2 b (G.M 0) (lam G ω + (G.S : 𝓞 L) * lieLeNorm b (G.ZcImpl j ω)) := by
    have h := hB.locInProof g
    have he : moveVar g (fun ω => expIdentity_2 b (G.M 0) (lam G ω + (G.S : 𝓞 L) * lieLeNorm b (G.Z ω))) =
        fun ω => expIdentity_2 b (G.M 0) (lam G ω + (G.S : 𝓞 L) * lieLeNorm b (G.ZcImpl j ω)) := by
      funext ω
      show expIdentity_2 b (G.M 0) (lam G (g.1.symm ω) + (G.S : 𝓞 L) * lieLeNorm b (G.Z (g.1.symm ω))) = _
      rw [hlam, hValueEqZero_21]
    rwa [he] at h
  have adicAbvInProof : Indep (fun ω => expIdentity_2 b (G.M 0) (lam G ω + (G.S : 𝓞 L) * lieLeNorm b (G.ZcImpl j ω))) (G.unpairPair j) :=
    overIndep_2.mono (fun ω ω' h => by
      have hx : ∀ k < G.n, G.X k ω = G.X k ω' := fun k hk => congrFun (congrArg Prod.fst h) ⟨k, hk⟩
      have hz : G.ZcImpl j ω = G.ZcImpl j ω' := congrArg Prod.snd h
      have hl : lam G ω = lam G ω' :=
        Finset.sum_congr rfl fun k hk => by rw [hx k (Finset.mem_range.mp hk)]
      show expIdentity_2 b _ (lam G ω + _ * lieLeNorm b (G.ZcImpl j ω)) = expIdentity_2 b _ (lam G ω' + _ * lieLeNorm b (G.ZcImpl j ω'))
      rw [hl, hz]) (ExportDependsOnTheory.submoduleInjectiveSubmodule _)
  have hS := (Indep.mvPolynomialDvdAeval hT adicAbvInProof fun r => Equiv.addRight (expIdentity_2 b (G.M 0) (G.equivPerm_2 * lieLeNorm b r))).1
  have htop : top G j = fun ω => Equiv.addRight (expIdentity_2 b (G.M 0) (G.equivPerm_2 * lieLeNorm b (G.unpairPair j ω)))
      (expIdentity_2 b (G.M 0) (lam G ω + (G.S : 𝓞 L) * lieLeNorm b (G.ZcImpl j ω))) := by
    funext ω
    simp only [top, Equiv.coe_addRight, expIdentityIdentity]
    abel
  rw [htop]
  exact hS

end ZeroFreeHalfPlane.Field.BasisLamTheory
