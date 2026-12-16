module
public import P.ResidueBoxFamilies.FamilyOperations.Box
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.BoxTileEstimates.ModulusFrames.HexDifNeg
public import P.BoxTileEstimates.ModulusFrames.Frame
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Pl rInProof_4 σ : Type} [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)

theorem boxGtZMod {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)] :
    SubmoduleCondition_3 fun V : Box Q × Box N => zMod_2 V.1 V.2 := by
  intro c
  let f : {V : Box Q × Box N // zMod_2 V.1 V.2 = c} ≃ Box N :=
    { toFun := fun V => V.1.2
      invFun := fun d => ⟨(fun α => c α - ((d α).val : ZMod (Q α)), d), by
        funext α; simp [zMod_2]⟩
      left_inv := by
        rintro ⟨⟨a, d⟩, h⟩
        subst h
        apply Subtype.ext
        refine Prod.ext ?_ rfl
        funext α
        simp [zMod_2]
      right_inv := fun d => rfl }
  rw [Nat.card_congr f, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

def famBox {Q : σ → ℕ} [∀ α, NeZero (Q α)] (J : ∀ α, FamImpl w (ZMod (Q α))) (u : ℤ) : FamImpl w (Box Q) :=
  FamilyOperations.comapSubmodule (e.mvPolynomialDvdAeval u) (e.submoduleCondition_3 u) (FamImpl.productSubmodules J)

def subInProof_30 {Q : σ → ℕ} [∀ α, NeZero (Q α)] (J : ∀ α, FamImpl w (ZMod (Q α))) (u : ℤ) (N : σ → ℕ)
    [∀ α, NeZero (N α)] : FamImpl w (Box N) :=
  FamImpl.proj (FamilyOperations.distDistBound 1 Prod.fst (FamilyOperations.comapSubmodule (fun V : Box Q × Box N => zMod_2 V.1 V.2) boxGtZMod
    (famBox e J u)))

def ArtinLSeriesCondition_2 (N : σ → ℕ) (H J : ℝ) : Prop := ∀ π, H * J * N (e.lo π) ≤ N (e.up π)

def rangeIoi_4 (n : ℕ) (st : σ → ℕ → ℝ → ℝ≥0) : ℝ := ∑ α, rangeIoi n (st α) (st α)

def rangeIoi_10 [Fintype Pl] (n : ℕ) (st : σ → ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ π, (rangeIoi_8 n (st (e.up π)) - rangeIoi_8 n (st (e.lo π)))

def rangeIoi_13 [Fintype Pl] (n : ℕ) (st : σ → ℕ → ℝ → ℝ≥0) : ℝ := ∑ π, rangeIoi_2 n (st (e.up π))

def rangeIoiInr_2 [Fintype Pl] [Fintype rInProof_4] (n : ℕ) (st : σ → ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ π, rangeIoi_2 n (st (e.lo π)) + ∑ i, rangeIoi_2 n (st (e (Sum.inr i)))

def ArtinLSeriesCondition_5 (st : σ → ℕ → ℝ → ℝ≥0) : Prop :=
  ∀ π m μ, st (e.lo π) m μ ≤ st (e.up π) m μ ∧ st (e.up π) (m + 1) μ ≤ st (e.lo π) m μ ∧
    st (e.up π) m μ ≤ 1 ∧ (st (e.up π) m μ = st (e.lo π) m μ ∨ 1 / 2 ≤ (st (e.up π) m μ : ℝ) - st (e.lo π) m μ)

def elimInr_18 : Pl ⊕ rInProof_4 → σ := Sum.elim e.lo fun i => e (Sum.inr i)

def submoduleZMod_36 {N : σ → ℕ} (v : ℤ) (Z : MixedSampleSpace → Box N) : MixedSampleSpace → ∀ π, ZMod (N (e.up π)) :=
  fun o π => e.mvPolynomialDvdAeval v (Z o) (e.up π)

def submoduleZMod_34 {N : σ → ℕ} (Z : MixedSampleSpace → Box N) : MixedSampleSpace → ∀ x, ZMod (N (elimInr_18 e x)) := fun o x => Z o (elimInr_18 e x)

end ArtinLSeries.BoxTileEstimates
