module

public import P.EntropyEstimates.ScaleWindowEstimates.NeZeroIco
public import P.BoxTileEstimates.ModulusFrames.HexDifNeg
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones

structure padicAlgCl (c : ℕ) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) : Prop where
  logBound : ParWidthFactorialBoundTestData c sc g
  factorialBound : (g.β * sc.T) ^ c ≤ sc.G
  hPowBound : sc.G ^ c ≤ sc.ω.Λ
  subfieldIdentity_2 : ResidueFamilyEstimates.TendstoNhdsCondition sc

def matrixInProof_253 {κ m : ℕ} (E : Finset (Fin κ → Fin (m + 1) → ℤ)) : Finset (matrixInProof_2 κ m → ℤ) :=
  E.map (Equiv.curry (Fin κ) (Fin (m + 1)) ℤ).symm.toEmbedding

abbrev AffineHeightSubfieldCondition {κ m : ℕ} (Q : Fin (m + 1) → ℕ) : Type := ∀ α : matrixInProof_2 κ m, ZMod (Q α.2)

def UnivFilterCondition_2 {m : ℕ} (K : ℝ) (Q : Fin (m + 1) → ℕ) : Prop :=
  ∀ i : Fin (m + 1), ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => i < l),
    ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l * K ≤ Q i

def existsEquivPerm {κ m : ℕ} {Q : Fin (m + 1) → ℕ} (a : ℤ) (B : AffineHeightSubfieldCondition (κ := κ) Q) : AffineHeightSubfieldCondition (κ := κ) Q := fun α =>
  B α + (((∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => α.2 < l),
    ((l : ℕ).choose α.2 : ℤ) * a ^ ((l : ℕ) - α.2) * ((B (α.1, l)).val : ℤ)) : ℤ) : ZMod (Q α.2))

theorem bijectiveInProof {κ m : ℕ} {Q : Fin (m + 1) → ℕ} (a : ℤ) :
    Function.Bijective (existsEquivPerm (κ := κ) (Q := Q) a) := by
  have hS : ∀ (B B' : AffineHeightSubfieldCondition (κ := κ) Q) (α : matrixInProof_2 κ m), (∀ β : matrixInProof_2 κ m, α.2 < β.2 → B β = B' β) →
      existsEquivPerm a B α - B α = existsEquivPerm a B' α - B' α := by
    intro B B' α h
    simp only [existsEquivPerm, add_sub_cancel_left]
    refine congrArg (fun z : ℤ => (z : ZMod (Q α.2))) (Finset.sum_congr rfl fun l hl => ?_)
    rw [h (α.1, l) (Finset.mem_filter.mp hl).2]
  have inj : Function.Injective (existsEquivPerm (κ := κ) (Q := Q) a) := by
    intro B B' h
    have key : ∀ k : ℕ, ∀ α : matrixInProof_2 κ m, m + 1 ≤ (α.2 : ℕ) + k → B α = B' α := by
      intro k
      induction k with
      | zero => intro α hα; have := α.2.isLt; omega
      | succ k ih =>
        intro α hα
        have e := hS B B' α fun β hβ => ih β (by have : (α.2 : ℕ) < β.2 := hβ; omega)
        rw [h] at e
        exact sub_right_injective e
    funext α
    exact key (m + 1) α (by omega)
  have surj : Function.Surjective (existsEquivPerm (κ := κ) (Q := Q) a) := by
    intro C
    let T : AffineHeightSubfieldCondition (κ := κ) Q → AffineHeightSubfieldCondition (κ := κ) Q := fun B α => C α - (existsEquivPerm a B α - B α)
    have hT : ∀ k : ℕ, ∀ α : matrixInProof_2 κ m, m + 1 ≤ (α.2 : ℕ) + k →
        T^[k] (T 0) α = T^[k] (0 : AffineHeightSubfieldCondition (κ := κ) Q) α := by
      intro k
      induction k with
      | zero => intro α hα; have := α.2.isLt; omega
      | succ k ih =>
        intro α hα
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact congrArg (C α - ·) (hS (T^[k] (T 0)) (T^[k] 0) α fun β hβ =>
          ih β (by have : (α.2 : ℕ) < β.2 := hβ; omega))
    have hfix : T (T^[m + 1] 0) = T^[m + 1] 0 := by
      rw [(Function.iterate_succ_apply' T (m + 1) 0).symm.trans (Function.iterate_succ_apply T (m + 1) 0)]
      funext α
      exact hT (m + 1) α (by omega)
    obtain ⟨X, hX⟩ : ∃ X, T X = X := ⟨_, hfix⟩
    refine ⟨X, funext fun α => ?_⟩
    have h1 : C α - (existsEquivPerm a X α - X α) = X α := congrFun hX α
    linear_combination -h1
  exact ⟨inj, surj⟩

def matrixZMod_12 {κ m : ℕ} {Q : Fin (m + 1) → ℕ} (B : AffineHeightSubfieldCondition (κ := κ) Q) : ∀ α : matrixInProof_2 κ m, ZMod (Q (Fin.rev α.2)) :=
  fun α => B (α.1, Fin.rev α.2)

theorem bijectiveMatrixZMod {κ m : ℕ} {Q : Fin (m + 1) → ℕ} : Function.Bijective (matrixZMod_12 (κ := κ) (Q := Q)) := by
  exact (Equiv.piCongrLeft' (fun α : matrixInProof_2 κ m => ZMod (Q α.2))
    ((Equiv.refl (Fin κ)).prodCongr Fin.revPerm)).bijective

theorem cardOfBijectiveCardCongrGt {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] {f : Γ' → Γ} (hf : Function.Bijective f) :
    SubmoduleCondition_3 f := by
  intro c
  have h1 : Nat.card {a // f a = c} = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨⟨fun x y => Subtype.ext (hf.1 (x.2.trans y.2.symm))⟩,
      ⟨⟨_, (hf.2 c).choose_spec⟩⟩⟩
  rw [h1, one_mul]
  exact (Fintype.card_of_bijective hf).symm

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

def famInProof_7 {sc : UltrafilterTendstoAtTopRepData} {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] {a : ℕ → ℝ → ℝ≥0}
    (J : ∀ i, w.AtTopMeasureCondition sc (Q i) a) : SpecAlgebraicClosureCarrier → FamImpl w (AffineHeightSubfieldCondition (κ := κ) Q)
  | some b => FamilyOperations.comapSubmodule (existsEquivPerm b) (cardOfBijectiveCardCongrGt (bijectiveInProof b))
      (FamImpl.productSubmodules fun α : matrixInProof_2 κ m => FamImpl.smul ((m : ℝ≥0) - (α.2 : ℕ)) (J α.2).toNeZeroSubmoduleZModDigitsData.toFamImpl)
  | none => FamilyOperations.comapSubmodule matrixZMod_12 (cardOfBijectiveCardCongrGt bijectiveMatrixZMod)
      (FamImpl.productSubmodules fun α : matrixInProof_2 κ m => FamImpl.smul ((m : ℝ≥0) - (α.2 : ℕ)) (J (Fin.rev α.2)).toNeZeroSubmoduleZModDigitsData.toFamImpl)

def zMod_19 {κ m N : ℕ} {𝓔 : Finset (matrixInProof_2 κ m → ℤ)} {Q : Fin (m + 1) → ℕ} (c : ℤ) (B : AffineHeightSubfieldCondition (κ := κ) Q)
    (x : CoeffEvalCondition 𝓔 N) : AffineHeightSubfieldCondition (κ := κ) Q :=
  fun α => B α + ((c * matrixInProof_47 𝓔 N x α : ℤ) : ZMod (Q α.2))

theorem zModToFun {κ m N : ℕ} [NeZero N] {𝓔 : Finset (matrixInProof_2 κ m → ℤ)} {Q : Fin (m + 1) → ℕ}
    [∀ i, NeZero (Q i)] :
    SubmoduleCondition_3 fun p : AffineHeightSubfieldCondition (κ := κ) Q × CoeffEvalCondition 𝓔 N => zMod_19 1 p.1 p.2 := by
  intro c
  have e : {p : AffineHeightSubfieldCondition (κ := κ) Q × CoeffEvalCondition 𝓔 N // zMod_19 1 p.1 p.2 = c} ≃ CoeffEvalCondition 𝓔 N :=
    { toFun := fun p => p.1.2
      invFun := fun x => ⟨(fun α => c α - ((1 * matrixInProof_47 𝓔 N x α : ℤ) : ZMod (Q α.2)), x), by
        funext α
        exact sub_add_cancel (c α) _⟩
      left_inv := fun p => by
        obtain ⟨⟨B, x⟩, hp⟩ := p
        subst hp
        apply Subtype.ext
        refine Prod.ext ?_ rfl
        funext α
        exact add_sub_cancel_right (B α) _
      right_inv := fun x => rfl }
  have h1 : Nat.card {p : AffineHeightSubfieldCondition (κ := κ) Q × CoeffEvalCondition 𝓔 N // zMod_19 1 p.1 p.2 = c} = Fintype.card (CoeffEvalCondition 𝓔 N) :=
    (Nat.card_congr e).trans Nat.card_eq_fintype_card
  exact (congrArg (· * Fintype.card (AffineHeightSubfieldCondition (κ := κ) Q)) h1).trans
    ((mul_comm _ _).trans (Fintype.card_prod (AffineHeightSubfieldCondition (κ := κ) Q) (CoeffEvalCondition 𝓔 N)).symm)

def arithmeticSearchHeights {κ m N : ℕ} [NeZero N] (𝓔 : Finset (matrixInProof_2 κ m → ℤ)) {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)]
    (J : ∀ α : matrixInProof_2 κ m, FamImpl w (ZMod (Q α.2))) : FamImpl w (CoeffEvalCondition 𝓔 N) :=
  FamImpl.proj (FamilyOperations.distDistBound 1 Prod.fst
    (FamilyOperations.comapSubmodule (fun p : AffineHeightSubfieldCondition (κ := κ) Q × CoeffEvalCondition 𝓔 N => zMod_19 1 p.1 p.2) zModToFun (FamImpl.productSubmodules J)))

structure PairFilterLogUpdateCommData (C c : ℕ) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (ε Θ : ℝ) (r κ m N : ℕ) (ϖ : ℝ≥0) (i₀ kl hMap : ℕ) :
    Prop where
  ε_pos : 0 < ε
  cardDepLe : ε ≤ 1 / 10
  hLe_3 : g.η ≤ 1 / 10
  hPowIdentity : κ = ⌈ε⁻¹ ^ 2⌉₊
  r_le_n : r ≤ sc.n
  hOneLeM : 1 ≤ m
  hMLeR : m ≤ r
  r_le : (r : ℝ) ≤ Θ
  realInProof_6 : (κ : ℝ) ≤ Θ
  hLe_36 : ε⁻¹ ≤ Θ
  hLogBound_13 : Real.log sc.Y ≤ Θ
  leTransLe : 100 ≤ Θ
  sizeLePow_2 : (C : ℝ) ≤ Θ
  hPowBound_7 : Θ ^ c ≤ sc.T
  nBound_2 : kl ≤ i₀
  hAddBound_4 : i₀ + hMap ≤ g.K
  hExpIdentity : (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η))
  hLogIdentity : hMap = ⌈Real.log 2 / g.η⌉₊
  finCasesEq : kl = ⌈Real.log ε⁻¹ / g.η⌉₊
  posCardLe : ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N
  hLogBound_19 : Real.log N ≤ Θ

end ArtinLSeries.Filter
