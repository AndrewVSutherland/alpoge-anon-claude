module
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleZMod
public import P.GaloisReductionEstimates.PrimeDigitCones.ZModBound
public import P.GaloisReductionEstimates.PrimeDigitCones.LocLocGt

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory

def elimZMod {σ : Type} (P n : ℕ) (v : σ → ℕ) : (Fin n × σ) ⊕ σ → Type := Sum.elim (fun _ => ZMod P) fun α => ZMod (v α)

instance instElimZMod {σ : Type} (P n : ℕ) (v : σ → ℕ) [NeZero P] [∀ α, NeZero (v α)] :
    ∀ i, Fintype (elimZMod P n v i)
  | .inl _ => (inferInstance : Fintype (ZMod P))
  | .inr α => (inferInstance : Fintype (ZMod (v α)))

def submoduleElimZMod {σ : Type} {q : σ → ℕ} (P n : ℕ) (Ω v : σ → ℕ) (X : ∀ α, MixedSampleSpace → ZMod (q α))
    (submoduleInProof_3 : MixedSampleSpace → Fin n → σ → ZMod P) : ∀ i, MixedSampleSpace → elimZMod P n v i
  | .inl (k, α) => fun ω => submoduleInProof_2 P (lieLeNorm (X α)) ω + submoduleInProof_3 ω k α
  | .inr α => submoduleZMod_21 (Ω α) (v α) (X α)

theorem zMod_54 {q Ω v : ℕ} [NeZero q] [NeZero v] (hq : q = Ω * v) {X : MixedSampleSpace → ZMod q} (hX : IsUniformLocal X) :
    IsUniformLocal (submoduleZMod_21 Ω v X) := by
  show IsUniformLocal ((fun x : ZMod q => (((x.val / Ω : ℕ)) : ZMod v)) ∘ X)
  exact hX.comp (zModGt_13 hq)

theorem zModGt_43 {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (v α)] (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, MixedSampleSpace → ZMod (q α)} (hX : IsUniformLocal fun ω α => X α ω) :
    IsUniformLocal fun ω α => submoduleZMod_21 (Ω α) (v α) (X α) ω := by
  show IsUniformLocal ((fun (x : ∀ α, ZMod (q α)) α => ((((x α).val / Ω α : ℕ)) : ZMod (v α))) ∘ fun ω α => X α ω)
  exact hX.comp (equivSubtypeEquivRightGt (f := fun α (x : ZMod (q α)) => (((x.val / Ω α : ℕ)) : ZMod (v α)))
    fun α => zModGt_13 (hq α))

theorem submoduleBound_31 {q P : ℕ} [NeZero q] {X : MixedSampleSpace → ZMod q} (hX : IsUniformLocal X) {arithmeticRoth : MixedSampleSpace → ℤ}
    (hW : ∀ ω, 0 ≤ arithmeticRoth ω ∧ arithmeticRoth ω < P) :
    eventProbability (fun ω => submoduleInProof_2 P (lieLeNorm (mvPolynomialPolynomial_2 X arithmeticRoth)) ω ≠ submoduleInProof_2 P (lieLeNorm X) ω + (arithmeticRoth ω : ZMod P)) ≤ (P : ℝ) / q := by
  have key : ∀ ω, ¬ (q < (X ω).val + P) → submoduleInProof_2 P (lieLeNorm (mvPolynomialPolynomial_2 X arithmeticRoth)) ω = submoduleInProof_2 P (lieLeNorm X) ω + (arithmeticRoth ω : ZMod P) := by
    intro ω hω
    obtain ⟨h0, h1⟩ := hW ω
    obtain ⟨w, hw⟩ := Int.eq_ofNat_of_zero_le h0
    have hwP : w < P := by rw [hw] at h1; exact_mod_cast h1
    have hlt : (X ω).val + w < q := by omega
    have hvalImpl : (X ω + ((w : ℤ) : ZMod q)).val = (X ω).val + w := by
      rw [Int.cast_natCast, ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : w < q),
        Nat.mod_eq_of_lt hlt]
    simp only [submoduleInProof_2, lieLeNorm, mvPolynomialPolynomial_2, hw, hvalImpl]
    push_cast
    try ring
  have hcard : (Finset.univ.filter (fun c : ZMod q => q < c.val + P)).card ≤ P := by
    have h := Finset.card_le_card_of_injOn (s := Finset.univ.filter (fun c : ZMod q => q < c.val + P))
      (t := Finset.Ico (q - P) q) (fun c => c.val) (fun c hc => by
        simp at hc ⊢
        exact ⟨by omega, ZMod.val_lt c⟩) (fun a _ b _ h => ZMod.val_injective q h)
    rw [Nat.card_Ico] at h
    exact h.trans (by omega)
  calc eventProbability (fun ω => submoduleInProof_2 P (lieLeNorm (mvPolynomialPolynomial_2 X arithmeticRoth)) ω ≠ submoduleInProof_2 P (lieLeNorm X) ω + (arithmeticRoth ω : ZMod P))
      ≤ eventProbability (fun ω => q < (X ω).val + P) := AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe fun ω hω => by
        by_contra h
        exact hω (key ω h)
    _ = ∑ c ∈ Finset.univ.filter (fun c : ZMod q => q < c.val + P), eventProbability (fun ω => X ω = c) := by
        convert filterIdentity_3 hX.1 (fun c : ZMod q => q < c.val + P) (fun ω => Finset.mem_univ _) using 2
        ext c
        simp
    _ = (Finset.univ.filter (fun c : ZMod q => q < c.val + P)).card * (1 / (q : ℝ)) := by
        rw [Finset.sum_congr rfl (fun c _ => hX.2 c), Finset.sum_const, nsmul_eq_mul, ZMod.card]
    _ ≤ P * (1 / (q : ℝ)) := by
        gcongr
    _ = P / q := by ring

theorem locEqSubmodule {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)] {P n : ℕ}
    [NeZero P] {X : ∀ α, MixedSampleSpace → ZMod (q α)} (hX : IsUniformLocal fun ω α => X α ω) {submoduleInProof_3 : MixedSampleSpace → Fin n → σ → ZMod P}
    (hi : Indep (fun ω α => X α ω) submoduleInProof_3) (k : Fin n) :
    ∃ g : mixedRenamingGroup, (∀ α, moveVar g (X α) = mvPolynomialPolynomial_2 (X α) fun ω => ((submoduleInProof_3 ω k α).val : ℤ)) ∧ moveVar g submoduleInProof_3 = submoduleInProof_3 := by
  obtain ⟨g, hg1, hg2⟩ := locIdentity_5 hX hi
    (fun w => Equiv.addRight (fun α => ((((w k α).val : ℤ)) : ZMod (q α))))
  refine ⟨g, fun α => ?_, hg2⟩
  funext ω
  exact congrFun (congrFun hg1 ω) α

theorem submoduleGt_12 {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)] {P n : ℕ}
    [NeZero P] {X : ∀ α, MixedSampleSpace → ZMod (q α)} {submoduleInProof_3 : MixedSampleSpace → Fin n → σ → ZMod P}
    (h : IsUniformLocal (pairVariables (fun ω α => X α ω) submoduleInProof_3)) : MutuallyIndependent fun α => pairVariables (X α) fun ω k => submoduleInProof_3 ω k α := by
  let e : ((∀ α, ZMod (q α)) × (Fin n → σ → ZMod P)) ≃ ∀ α, ZMod (q α) × (Fin n → ZMod P) :=
    { toFun := fun p α => (p.1 α, fun k => p.2 k α)
      invFun := fun y => (fun α => (y α).1, fun k α => (y α).2 k)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hu : IsUniformLocal fun ω α => (X α ω, fun k => submoduleInProof_3 ω k α) := submoduleIndep h e
  exact (iffCardSubmoduleIndep.mp hu).2

theorem submoduleGt_18 {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)] (P : ℕ)
    {X : ∀ α, MixedSampleSpace → ZMod (q α)} (hX : IsUniformLocal fun ω α => X α ω) :
    MutuallyIndependent fun α => pairVariables (submoduleInProof_2 P (lieLeNorm (X α))) (submoduleZMod_21 (Ω α) (v α) (X α)) := by
  exact locLocGt (iffCardSubmoduleIndep.mp hX).2
    (fun α (x : ZMod (q α)) => ((((x.val : ℤ)) : ZMod P), (((x.val / Ω α : ℕ)) : ZMod (v α))))

theorem submoduleInl {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (v α)] (hq : ∀ α, q α = Ω α * v α) {P n : ℕ} [NeZero P] {X : ∀ α, MixedSampleSpace → ZMod (q α)}
    {submoduleInProof_3 : MixedSampleSpace → Fin n → σ → ZMod P} (h : IsUniformLocal (pairVariables (fun ω α => X α ω) submoduleInProof_3)) :
    MutuallyIndependent (submoduleElimZMod P n Ω v X submoduleInProof_3) ∧ (∀ k α, IsUniformLocal (submoduleElimZMod P n Ω v X submoduleInProof_3 (.inl (k, α)))) ∧
      ∀ α, IsUniformLocal (submoduleElimZMod P n Ω v X submoduleInProof_3 (.inr α)) := by
  have hXLeExp : IsUniformLocal fun ω α => X α ω := submoduleSubmoduleHA h
  let S : ((∀ α, ZMod (q α)) × (Fin n → σ → ZMod P)) ≃ ((∀ α, ZMod (q α)) × (Fin n → σ → ZMod P)) :=
    { toFun := fun p => (p.1, fun k α => (((p.1 α).val : ℤ) : ZMod P) + p.2 k α)
      invFun := fun p => (p.1, fun k α => p.2 k α - (((p.1 α).val : ℤ) : ZMod P))
      left_inv := fun p => Prod.ext rfl (funext fun k => funext fun α => by simp)
      right_inv := fun p => Prod.ext rfl (funext fun k => funext fun α => by simp) }
  have h1 : IsUniformLocal (pairVariables (fun ω α => X α ω) fun ω k α => submoduleInProof_2 P (lieLeNorm (X α)) ω + submoduleInProof_3 ω k α) := submoduleIndep h S
  obtain ⟨-, hU, overIndep_2⟩ := indepIff.mp h1
  have hD := zModGt_43 hq hXLeExp
  have hIndepGt_4 : Indep (fun ω α => submoduleZMod_21 (Ω α) (v α) (X α) ω)
      (fun ω k α => submoduleInProof_2 P (lieLeNorm (X α)) ω + submoduleInProof_3 ω k α) :=
    overIndep_2.mono (fun ω ω' hω => funext fun α => by
      have hα := congrFun hω α
      simp only at hα
      simp only [submoduleZMod_21, hα]) (submoduleInjectiveSubmodule _)
  have h2 := indepIff.mpr ⟨hD, hU, hIndepGt_4⟩
  let R : ((∀ α, ZMod (v α)) × (Fin n → σ → ZMod P)) ≃ ∀ i, elimZMod P n v i :=
    { toFun := fun p i => match i with
        | .inl (k, α) => p.2 k α
        | .inr α => p.1 α
      invFun := fun y => (fun α => y (.inr α), fun k α => y (.inl (k, α)))
      left_inv := fun _ => rfl
      right_inv := fun y => by
        funext i
        rcases i with ⟨k, α⟩ | α <;> rfl }
  have h3 := submoduleIndep h2 R
  have e : (fun ω i => submoduleElimZMod P n Ω v X submoduleInProof_3 i ω) = fun ω => R (pairVariables (fun ω α => submoduleZMod_21 (Ω α) (v α) (X α) ω)
      (fun ω k α => submoduleInProof_2 P (lieLeNorm (X α)) ω + submoduleInProof_3 ω k α) ω) := by
    funext ω i
    rcases i with ⟨k, α⟩ | α <;> rfl
  have h4 : IsUniformLocal fun ω i => submoduleElimZMod P n Ω v X submoduleInProof_3 i ω := by
    rw [e]
    exact h3
  obtain ⟨hu, hind⟩ := iffCardSubmoduleIndep.mp h4
  exact ⟨hind, fun k α => hu (.inl (k, α)), fun α => hu (.inr α)⟩

theorem LocSubmoduleCondition.locLoc {σ : Type} [Fintype σ] {Γ Δ : σ → Type} {Z : ∀ α, MixedSampleSpace → Γ α} {Y : ∀ α, MixedSampleSpace → Δ α}
    (h : MutuallyIndependent Z) (hY : ∀ α, IsDeterminedBy (Y α) (Z α)) : MutuallyIndependent Y := by
  obtain ⟨g, I, hd, hI⟩ := h.pairwiseGtDisjoint
  have hloc : ∀ α, Loc (Y α) := fun α => (h.1 α).rootSharpMordellConjecture (hY α)
  have h1 : MutuallyIndependent fun α => moveVar g (Y α) := by
    refine keyInductionOn (I := I) (fun α => ?_) hd
    exact dependsOnInProof_3 (hI α) (fun ω ω' hω => hY α _ _ hω)
  refine ⟨hloc, fun c => ?_⟩
  have key := h1.2 c
  have logHeightLeFinrank : Loc fun ω => ∀ α, Y α ω = c α := (Loc.productSubmodules hloc).comp (fun y : ∀ α, Δ α => ∀ α, y α = c α)
  rw [show (fun ω => ∀ α, moveVar g (Y α) ω = c α) = moveVar g (fun ω => ∀ α, Y α ω = c α) from rfl,
    locIdentity_2 g logHeightLeFinrank] at key
  rw [key]
  refine Finset.prod_congr rfl fun α _ => ?_
  rw [show (fun ω => moveVar g (Y α) ω = c α) = moveVar g (fun ω => Y α ω = c α) from rfl]
  exact locIdentity_2 g (show Loc fun ω => Y α ω = c α from (hloc α).comp (fun y => y = c α))

theorem logBound_3 {Γ : Type} [Fintype Γ] {Z : MixedSampleSpace → Γ} (h : Loc Z) : H Z ≤ Real.log (Fintype.card Γ) := by
  obtain ⟨I, hI⟩ := h
  rw [sizeCarrierIdentity hI]
  exact ContinuousDifferentiableCondition.logBound_3 _

theorem logLeMatrix {K : Type} [Field K] (W : GaussianGeometry K) {P n : ℕ} [NeZero P] {submoduleInProof_6 : MixedSampleSpace → Fin n → ZMod P}
    (hW : IsUniformLocal submoduleInProof_6) {E : MixedSampleSpace → ZMod P} (hE : Loc E) (hi : Indep submoduleInProof_6 E) :
    ((n : ℝ) - 2) * Real.log P ≤ conePairing (entropyFiltration W submoduleInProof_6) (entropyFiltration W fun ω k => E ω + submoduleInProof_6 ω k) := by
  have hLogLeS : 0 ≤ Real.log P :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne P))
  have hYLePow : IsUniformLocal fun ω k => E ω + submoduleInProof_6 ω k := (Indep.mvPolynomialDvdAeval hW hi fun z => Equiv.addLeft fun _ : Fin n => z).1
  have subringMembership_2 : Loc submoduleInProof_6 := hW.1
  have hLogBound_48 : Loc fun ω k => E ω + submoduleInProof_6 ω k := hYLePow.1
  have hHW : H submoduleInProof_6 = n * Real.log P := by rw [hW.H]; simp [Real.log_pow]
  have hAevalEqZero_4 : H (fun ω k => E ω + submoduleInProof_6 ω k) = n * Real.log P := by rw [hYLePow.H]; simp [Real.log_pow]
  have familyInProof_3 : H E ≤ Real.log P := by simpa [ZMod.card] using logBound_3 hE
  have hHp : H (pairVariables submoduleInProof_6 fun ω k => E ω + submoduleInProof_6 ω k) ≤ n * Real.log P + Real.log P := by
    calc H (pairVariables submoduleInProof_6 fun ω k => E ω + submoduleInProof_6 ω k) ≤ H (pairVariables submoduleInProof_6 E) :=
          logIdentityCardBoundLe (subringMembership_2.evalEqZero hE) (fun ω ω' hω => by
            simp only [pairVariables, Prod.mk.injEq] at hω ⊢
            refine ⟨hω.1, ?_⟩
            rw [hω.1, hω.2])
      _ = H submoduleInProof_6 + H E := hi.H
      _ ≤ n * Real.log P + Real.log P := by rw [hHW]; linarith
  have hd := dist_entropyFiltration_le_sqrt_condEntropy_add (W := W) subringMembership_2 hLogBound_48
  have hd2Impl : dist (entropyFiltration W submoduleInProof_6) (entropyFiltration W fun ω k => E ω + submoduleInProof_6 ω k) ≤ 2 * √(Real.log P) := by
    refine hd.trans ?_
    have a1 := Real.sqrt_le_sqrt (show H (pairVariables submoduleInProof_6 fun ω k => E ω + submoduleInProof_6 ω k) - H (fun ω k => E ω + submoduleInProof_6 ω k) ≤
      Real.log P by linarith)
    have a2 := Real.sqrt_le_sqrt (show H (pairVariables submoduleInProof_6 fun ω k => E ω + submoduleInProof_6 ω k) - H submoduleInProof_6 ≤ Real.log P by linarith)
    linarith
  have hsq : dist (entropyFiltration W submoduleInProof_6) (entropyFiltration W fun ω k => E ω + submoduleInProof_6 ω k) ^ 2 ≤ 4 * Real.log P := by
    calc _ ≤ (2 * √(Real.log P)) ^ 2 := pow_le_pow_left₀ dist_nonneg hd2Impl 2
      _ = 4 * Real.log P := by rw [mul_pow, Real.sq_sqrt hLogLeS]; ring
  have hip : conePairing (entropyFiltration W submoduleInProof_6) (entropyFiltration W fun ω k => E ω + submoduleInProof_6 ω k) = (radius (entropyFiltration W submoduleInProof_6) ^ 2 +
      radius (entropyFiltration W fun ω k => E ω + submoduleInProof_6 ω k) ^ 2 - dist (entropyFiltration W submoduleInProof_6) (entropyFiltration W fun ω k => E ω + submoduleInProof_6 ω k) ^ 2) / 2 := rfl
  rw [hip, radius_sq_entropyFiltration_eq_entropy subringMembership_2, radius_sq_entropyFiltration_eq_entropy hLogBound_48, hHW, hAevalEqZero_4]
  linarith

end ZeroFreeHalfPlane
