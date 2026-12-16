module
public import P.BoxTileEstimates.RationalApproximation.FilterIndicator
public import P.ResidueBoxProfiles.ShiftedFamilyCores.MulVec
public import P.ResidueConePoints.ProfileSpans.IntermediateFieldGt
public import P.ResidueBoxFamilies.CoefficientNets.ArtinLSeries

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FullImpl
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

open Classical in
def rangeInProof_7 (g : TendstoFinsetSumCondition) (f : ℕ → ℕ) : ℝ → ℕ := fun μ =>
  ∑ i ∈ Finset.range g.K, if μ ∈ g.tendstoGtElimDistinct i then f i else 0

def artinLSeriesFull (k : ℕ) : SpecAlgebraicClosureCarrier → ℝ≥0
  | none => k
  | some _ => 0

def famZMod_6 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {a : ℕ → ℝ → ℝ≥0} {q : ℕ} [NeZero q] (m k : ℕ)
    (J : w.AtTopMeasureCondition sc q a) (q' : ℕ) [NeZero q'] (ϖ : ℝ≥0) (R : ℕ) : FamImpl w (Unit × Fin (m + 1) → ZMod q') :=
  famInProof_3 ϖ R fun v => ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : Unit × Fin (m + 1) => q') v (artinLSeriesFull k v)
    (ShiftedCoefficientFamilies.famZMod (Q := fun _ : Unit × Fin (m + 1) => q) (artinLSeriesFull k v) fun _ => J)

def coreInProof {w : ZeroFreeHalfPlane.PairMemDomUpperData} (n : ℕ) (ϖ : ℝ≥0) (m k : ℕ) (g : TendstoFinsetSumCondition) (f : ℕ → ℕ) (P : Nat.Primes)
    (E : MixedSampleSpace → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)) : (w.core P).W'.M.F :=
  if h : 7 ≤ (P : ℕ) then IsSaturatedImpl.existsDetNatAbs (w.sys P h) n ϖ m k (rangeInProof_7 g f) fun o i => E o ((), i) else 0

def bkImpl (r m k n : ℕ) (g : TendstoFinsetSumCondition) (i₀ kl hMap : ℕ) : FinSignTypeAttributeData m := fun i j μ =>
  (if j < n then ((5 * r - k : ℕ) : ℝ≥0) else 0) + (5 * m : ℝ≥0) * CoefficientNets.icoIndicator_3 g (κ := 1) i₀ kl hMap ((0 : Fin 1), i) j μ

def coreInProof_21 {w : ZeroFreeHalfPlane.PairMemDomUpperData} (r m k n : ℕ) (g : TendstoFinsetSumCondition) (i₀ kl hMap : ℕ) (P : Nat.Primes)
    (E : MixedSampleSpace → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)) : (w.core P).W'.M.F :=
  if h : 7 ≤ (P : ℕ) then ZeroFreeHalfPlane.Cone.lNeCard (w.sys P h) n (bkImpl r m k n g i₀ kl hMap) fun o i => E o ((), i) else 0

def rangeIndicator_4 (g : TendstoFinsetSumCondition) (f : ℕ → ℕ) (r k : ℕ) (α : Unit × Fin (r + 1)) : ℕ → ℝ → ℝ≥0 :=
  if (α.2 : ℕ) < k then 0 else rangeIndicator_2 g f

def rangeIndicator_6 (g : TendstoFinsetSumCondition) (f : ℕ → ℕ) (r m : ℕ) (α : Unit × Fin (r + 1)) : ℕ → ℝ → ℝ≥0 :=
  if m < (α.2 : ℕ) then 0 else rangeIndicator_2 g f

def famZMod_15 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {f : ℕ → ℕ} {Q : ℕ} [NeZero Q] (r k m : ℕ)
    (J₁ : ∀ α, w.AtTopMeasureCondition sc Q (rangeIndicator_4 g f r k α)) (fromBlocksInProof : ∀ α, w.AtTopMeasureCondition sc Q (rangeIndicator_6 g f r m α)) (q' : ℕ) [NeZero q']
    (ϖ : ℝ≥0) (R : ℕ) : FamImpl w (Unit × Fin (r + 1) → ZMod q') :=
  famInProof_3 ϖ R fun v => match v with
    | none => ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : Unit × Fin (r + 1) => q') none 0 (ShiftedCoefficientFamilies.famZMod (Q := fun _ => Q) 0 fromBlocksInProof)
    | some u => ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : Unit × Fin (r + 1) => q') (some u) 0 (ShiftedCoefficientFamilies.famZMod (Q := fun _ => Q) 0 J₁)

def coreInProof_17 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {r : ℕ} (n : ℕ) (a : FinSignTypeAttributeData r) (P : Nat.Primes)
    (E : MixedSampleSpace → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) : (w.core P).W'.M.F :=
  if h : 7 ≤ (P : ℕ) then ZeroFreeHalfPlane.Cone.lNeCard (w.sys P h) n a fun o i => E o ((), i) else 0

def submoduleZMod_63 {P : Nat.Primes} {n r : ℕ} (k m : ℕ) (E : MixedSampleSpace → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :
    MixedSampleSpace → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n) :=
  fun o α => IsSaturatedImpl.intermediateFieldGt r k m (fun l => E o ((), l)) α.2

end ArtinLSeries.FullImpl
